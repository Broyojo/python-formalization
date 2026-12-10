import PyLean.ImportSys.MetaDist2
import PyLean.ImportSys.MetaTextProps2

/-!
Properties of the remaining `importlib.metadata` bodies (`MetaDist2.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

theorem dictUpdate_fresh : ∀ (acc kw : List (String × V O)),
    (kw.map (·.1)).Nodup → (∀ p ∈ kw, acc.any (·.1 == p.1) = false) → dictUpdate acc kw = acc ++ kw
  | acc, [], _, _ => by simp [dictUpdate]
  | acc, (k, v) :: r, hn, hd => by
    have h1 : acc.any (·.1 == k) = false := hd (k, v) (by simp)
    simp only [dictUpdate, List.foldl_cons] at *
    have : dictSet acc k v = acc ++ [(k, v)] := by simp [dictSet, h1]
    rw [this]
    have hn' : (r.map (·.1)).Nodup := (List.nodup_cons.mp hn).2
    have hk : k ∉ r.map (·.1) := (List.nodup_cons.mp hn).1
    have := dictUpdate_fresh (acc ++ [(k, v)]) r hn' (by
      intro p hp
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff]
      refine ⟨hd p (by simp [hp]), ?_⟩
      have : p.1 ≠ k := by
        intro he; apply hk; rw [← he]; exact List.mem_map_of_mem hp
      exact beq_false_of_ne (fun he => this he.symm))
    unfold dictUpdate at this
    rw [this]; simp

/-- `DistributionFinder.Context.__init__` (`:779-780`) and `PathDistribution.__init__`
(`:1013-1018`). `Context(**kwargs)`: the instance dictionary updated with the keywords, an
existing name replaced in place (1); on a new context (empty dictionary) the dictionary is
exactly the keywords (distinct, as a call's keywords are), so `Context.path` afterwards is the
`path` keyword or `sys.path` (2). `PathDistribution(path)`: `_path` stored (3), so a later
`read_text(filename)` reads `path.joinpath(filename)` (4); without `_path` that read is
`AttributeError` (5). An `__init__` that skips the store fails 2-4. -/
def CtxPdRules : Prop :=
  ∀ (d : D S O) (CD : V O → Lens S (List (String × V O))) (PD : V O → Lens S (Option (V O))),
  (∀ o, (CD o).Lawful) → (∀ o, (PD o).Lawful) →
  (∀ (s : S) self kw, ctxInit CD self kw s = ((CD self).set s (dictUpdate ((CD self).get s) kw), .ok .none)) ∧
  (∀ (s s1 : S) self kw sp r, (CD self).get s = [] → (kw.map (·.1)).Nodup → ctxInit CD self kw s = (s1, r) →
    (CD self).get s1 = kw ∧ ctxPath ((CD self).get s1) sp = ctxPath kw sp) ∧
  (∀ (s s1 : S) self path r, pdInit PD self path s = (s1, r) → (PD self).get s1 = some path ∧ r = .ok .none) ∧
  (∀ (s s1 : S) self path f r, pdInit PD self path s = (s1, r) →
    pdReadTextSelf d PD self f s1 = pdReadText d path f s1) ∧
  (∀ (s : S) self f, (PD self).get s = none →
    pdReadTextSelf d PD self f s = (s, .error (mkE "AttributeError" "'PathDistribution' object has no attribute '_path'")))

theorem ctxPdRules_proven : CtxPdRules (S := S) (O := O) := by
  intro d CD PD hCD hPD
  refine ⟨fun s self kw => by simp [ctxInit, rdL, wrL],
    fun s s1 self kw sp r h0 hn h => ?_,
    fun s s1 self path r h => ?_,
    fun s s1 self path f r h => ?_,
    fun s self f h => by simp [pdReadTextSelf, rdL, h]⟩
  · obtain ⟨gs, ss⟩ := hCD self
    simp [ctxInit, rdL, wrL, h0] at h
    obtain ⟨rfl, -⟩ := h
    have hu := dictUpdate_fresh [] kw hn (by simp)
    simp [gs, hu]
  · obtain ⟨gs, ss⟩ := hPD self
    simp [pdInit, wrL] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [gs]
  · obtain ⟨gs, ss⟩ := hPD self
    simp [pdInit, wrL] at h
    obtain ⟨rfl, -⟩ := h
    simp [pdReadTextSelf, rdL, gs]

theorem condenseV_str (d : D S O) (T : Ext S O) :
    ∀ f (v : UStr) (s : S), v.length < f → condenseV d T (f + 1) (.str v) s = (s, .ok (.str (collapseU v)))
  | 0, v, s, h => by simp at h
  | f + 1, v, s, h => by
    unfold condenseV
    cases hu : hasUU v with
    | true =>
      have hl := (replUU_len v).2 hu
      have ih := condenseV_str d T f (replUU v) s (by omega)
      simp [hu, ih, (collapse_repl _ v (Nat.le_refl _)).1]
    | false =>
      simp [hu, collapse_id v hu]

/-- `Distribution._normalized_name` (`:563-566`) and `PathDistribution._normalized_name`
(`:1037-1047`). `self.name` raising propagates (1); a `str` name gives `Prepared.normalize` of it
(2, for a fuel past the lower-cased length: the model's loop bound). `PathDistribution`:
`self._path` raising (3) or `str()` of it raising (4) propagate; a stem naming a `.dist-info` or
`.egg-info` directory gives the normalized name from the path, `self.name` never read (5); a
stem that names nothing (or normalizes to `''`) falls back to `Distribution._normalized_name`
(6). An `_normalized_name` that always reads the metadata fails 5; one ignoring the fallback
fails 6. -/
def NormNameRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (fuel : Nat) (self : V O),
  (∀ (s s1 : S) e, d.getattr self "name" s = (s1, .error e) → distNormName d T fuel self s = (s1, .error e)) ∧
  (∀ (s s1 : S) n, d.getattr self "name" s = (s1, .ok (.str n)) → (lowerS n).length + 2 ≤ fuel →
    distNormName d T fuel self s = (s1, .ok (.str (normalize n)))) ∧
  (∀ (s s1 : S) e, d.getattr self "_path" s = (s1, .error e) → pdNormName d T fuel self s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) p e, d.getattr self "_path" s = (s1, .ok p) → T.strOf p s1 = (s2, .error e) →
    pdNormName d T fuel self s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) p t n, d.getattr self "_path" s = (s1, .ok p) → T.strOf p s1 = (s2, .ok t) →
    nameFromStem (basename t) = some n → normalize n ≠ [] →
    pdNormName d T fuel self s = (s2, .ok (.str (normalize n)))) ∧
  (∀ (s s1 s2 : S) p t, d.getattr self "_path" s = (s1, .ok p) → T.strOf p s1 = (s2, .ok t) →
    (nameFromStem (basename t) = none ∨ ∃ n, nameFromStem (basename t) = some n ∧ normalize n = []) →
    pdNormName d T fuel self s = distNormName d T fuel self s2)

theorem normNameRules_proven : NormNameRules (S := S) (O := O) := by
  intro d T fuel self
  refine ⟨fun s s1 e h => by simp [distNormName, h],
    fun s s1 n h hf => ?_,
    fun s s1 e h => by simp [pdNormName, h],
    fun s s1 s2 p e h h2 => by simp [pdNormName, h, h2],
    fun s s1 s2 p t n h h2 h3 h4 => by simp [pdNormName, h, h2, h3, h4],
    fun s s1 s2 p t h h2 h3 => ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlen : (replaceCh 46 95 (replaceCh 45 95 (lowerS n))).length < f := by
      simp [replaceCh]; omega
    simp only [distNormName, normalizeV, RE.bind_apply, h, RE.pure_apply]
    rw [condenseV_str d T f _ s1 hlen]
    simp only [normalize]
    rw [condense_eq _ _ (by omega)]
  · rcases h3 with h3 | ⟨n, h3, h4⟩
    · simp [pdNormName, h, h2, h3]
    · simp [pdNormName, h, h2, h3, h4]

/-- `Distribution.files` (`:583-624`) and `_read_files_egginfo_installed` (`:633-659`), every
branch. `_read_files_egginfo_installed`: `read_text('installed-files.txt')` raising (1), the
`getattr(self, '_path', None)` raising (2) propagate (the `_path` is read before the test); a
false text gives `None` (3), a false `_path` `None` (4); else the lazy map over the text's lines
(5). Its items: `(subdir / name).resolve().relative_to(self.locate_file('').resolve(),
walk_up=True).as_posix()` between quotes (6); any step raising propagates, a `StopIteration`
as `RuntimeError` (7). `files`: a non-empty RECORD gives its lines (8); a false RECORD result
moves on to installed-files.txt's map (9), then SOURCES.txt's result (10); a `None` from the last
is `None` with nothing else run (11): no file listing at all; an empty SOURCES.txt (`''`) is
read character by character by `csv.reader`, i.e. `[]` (12). The reading: `csv.reader`'s next
pulls lines until a record completes (13-14), its end gives the pending record (15), a non-`str`
line is `csv.Error` (16); `make_file(*record)`: a record of 0 or more than 3 fields is the
binding `TypeError` (17); a file whose `locate().exists()` is false is skipped (18), a true one
kept (19); `list()` ends at a `StopIteration` from any stage (20) and propagates anything else
(21). `make_file`: `PackagePath(name)`, an empty hash `None` and a non-empty one
`FileHash(hash)` (`partition('=')`), an empty size `None` and a non-empty one `int(size)`, then
`dist` (22-23). -/
def FilesRules : Prop :=
  ∀ {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O) (fuel : Nat),
  (∀ (s s1 : S) e, readText d self "installed-files.txt" s = (s1, .error e) →
    egginfoInstalled d M self s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) t e, readText d self "installed-files.txt" s = (s1, .ok t) →
    getattrDflt d self "_path" s1 = (s2, .error e) → egginfoInstalled d M self s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) t sub, readText d self "installed-files.txt" s = (s1, .ok t) →
    getattrDflt d self "_path" s1 = (s2, .ok sub) → d.truth t s2 = (s3, .ok false) →
    egginfoInstalled d M self s = (s3, .ok none)) ∧
  (∀ (s s1 s2 s3 s4 : S) t sub, readText d self "installed-files.txt" s = (s1, .ok t) →
    getattrDflt d self "_path" s1 = (s2, .ok sub) → d.truth t s2 = (s3, .ok true) → d.truth sub s3 = (s4, .ok false) →
    egginfoInstalled d M self s = (s4, .ok none)) ∧
  (∀ (s s1 s2 s3 s4 : S) t sub, readText d self "installed-files.txt" s = (s1, .ok (.str t)) →
    getattrDflt d self "_path" s1 = (s2, .ok sub) → d.truth (.str t) s2 = (s3, .ok true) → d.truth sub s3 = (s4, .ok true) →
    egginfoInstalled d M self s = (s4, .ok (some (sub, splitlinesS t)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 s8 : S) sub n r p1 p2 rt lf lr p3 p4 q,
    T.binop "/" sub (.str n) s = (s1, .ok p1) → callm d p1 "resolve" [] [] s1 = (s2, .ok p2) →
    d.getattr p2 "relative_to" s2 = (s3, .ok rt) → callm d self "locate_file" [.str []] [] s3 = (s4, .ok lf) →
    callm d lf "resolve" [] [] s4 = (s5, .ok lr) → d.call rt [lr] [("walk_up", .bool true)] s5 = (s6, .ok p3) →
    callm d p3 "as_posix" [] [] s6 = (s7, .ok p4) → fmtS d p4 s7 = (s8, .ok q) →
    srcPull d T (.egg self sub (n :: r)) s = (s8, .ok (some (.str ([34] ++ q ++ [34]), .egg self sub r)))) ∧
  (∀ (s s1 : S) sub n r e, eggPath d T self sub n s = (s1, .error e) →
    srcPull d T (.egg self sub (n :: r)) s = (s1, .error e)) ∧
  (∀ (s s1 : S) ls, readFilesDistinfo d M self s = (s1, .ok (.inr ls)) → ls ≠ [] →
    distFiles d M T X C self fuel s = (do
      X.impCsv
      let xs ← filesDrain d M T X C self fuel fuel (.lines ls) C.start []
      pure (V.tup xs)) s1) ∧
  (∀ (s s1 s2 s3 : S) a sub ls, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok (some (sub, ls))) →
    distFiles d M T X C self fuel s = (do
      X.impCsv
      let xs ← filesDrain d M T X C self fuel fuel (.egg self sub ls) C.start []
      pure (V.tup xs)) s3) ∧
  (∀ (s s1 s2 s3 s4 : S) a ls, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inr ls)) →
    distFiles d M T X C self fuel s = (do
      X.impCsv
      let xs ← filesDrain d M T X C self fuel fuel (.lines ls) C.start []
      pure (V.tup xs)) s4) ∧
  (∀ (s s1 s2 s3 s4 : S) a, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inl .none)) →
    distFiles d M T X C self fuel s = (s4, .ok .none)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) a, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inl (.str []))) →
    X.impCsv s4 = (s5, .ok ()) → 0 < fuel → C.eof C.start = none →
    distFiles d M T X C self fuel s = (s5, .ok (.tup []))) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs : σ) x l cs', srcPull d T src s = (s1, .ok (some (x, src'))) → strCodes M x = some l →
    C.feed cs l = .ok (cs', none) → csvRow d M T C (n + 1) src cs s = csvRow d M T C n src' cs' s1) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs : σ) x l cs' row, srcPull d T src s = (s1, .ok (some (x, src'))) →
    strCodes M x = some l → C.feed cs l = .ok (cs', some row) → csvRow d M T C (n + 1) src cs s = (s1, .ok (some row, src', cs'))) ∧
  (∀ {n : Nat} (s s1 : S) src (cs : σ), srcPull d T src s = (s1, .ok none) →
    csvRow d M T C (n + 1) src cs s = (s1, .ok (C.eof cs, src, C.start))) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs : σ) x, srcPull d T src s = (s1, .ok (some (x, src'))) → strCodes M x = none →
    csvRow d M T C (n + 1) src cs s = (s1, .error (C.notStr x))) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs cs' : σ), csvRow d M T C fuel src cs s = (s1, .ok (some [], src', cs')) →
    filesStep d M T X C self fuel (n + 1) src cs s =
      (s1, .error (missingE "Distribution.files.<locals>.make_file" "positional" ["name"]))) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs cs' : σ) a b c e r,
    csvRow d M T C fuel src cs s = (s1, .ok (some (a :: b :: c :: e :: r), src', cs')) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s1, .error (tooManyE (sigMakeFile (O := O)) (r.length + 4) 0))) ∧
  (∀ {n : Nat} (s s1 s2 s3 s4 s5 : S) src src' (cs cs' : σ) fields r loc ex,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .ok r) →
    ppLocate d r s2 = (s3, .ok loc) → callm d loc "exists" [] [] s3 = (s4, .ok ex) → d.truth ex s4 = (s5, .ok false) →
    filesStep d M T X C self fuel (n + 1) src cs s = filesStep d M T X C self fuel n src' cs' s5) ∧
  (∀ {n : Nat} (s s1 s2 s3 s4 s5 : S) src src' (cs cs' : σ) fields r loc ex,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .ok r) →
    ppLocate d r s2 = (s3, .ok loc) → callm d loc "exists" [] [] s3 = (s4, .ok ex) → d.truth ex s4 = (s5, .ok true) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s5, .ok (some r, src', cs'))) ∧
  (∀ {n : Nat} (s s1 : S) src (cs : σ) acc e, filesStep d M T X C self fuel fuel src cs s = (s1, .error e) →
    e.isA "StopIteration" = true → filesDrain d M T X C self fuel (n + 1) src cs acc s = (s1, .ok acc)) ∧
  (∀ {n : Nat} (s s1 : S) src (cs : σ) acc e, filesStep d M T X C self fuel fuel src cs s = (s1, .error e) →
    e.isA "StopIteration" = false → filesDrain d M T X C self fuel (n + 1) src cs acc s = (s1, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) name h sz r fh iv, X.mkPP (.str name) s = (s1, .ok r) → h ≠ [] →
    X.mkFH (fileHash h).1 (fileHash h).2 s1 = (s2, .ok fh) → X.setattr r "hash" fh s2 = (s3, .ok ()) → sz ≠ [] →
    X.intOf (.str sz) s3 = (s4, .ok iv) → X.setattr r "size" iv s4 = (s5, .ok ()) → X.setattr r "dist" self s5 = (s6, .ok ()) →
    makeFile d X self (.str name) (.str h) (.str sz) s = (s6, .ok r)) ∧
  (∀ (s s1 s2 s3 s4 : S) name r, X.mkPP (.str name) s = (s1, .ok r) → X.setattr r "hash" .none s1 = (s2, .ok ()) →
    X.setattr r "size" .none s2 = (s3, .ok ()) → X.setattr r "dist" self s3 = (s4, .ok ()) →
    makeFile d X self (.str name) (.str []) .none s = (s4, .ok r))

theorem filesRules_proven : FilesRules (S := S) (O := O) := by
  intro σ d M T X C self fuel
  refine ⟨fun s s1 e h => by simp [egginfoInstalled, h],
    fun s s1 s2 t e h h2 => by simp [egginfoInstalled, h, h2],
    fun s s1 s2 s3 t sub h h2 h3 => by simp [egginfoInstalled, h, h2, h3],
    fun s s1 s2 s3 s4 t sub h h2 h3 h4 => by simp [egginfoInstalled, h, h2, h3, h4],
    fun s s1 s2 s3 s4 t sub h h2 h3 h4 => by simp [egginfoInstalled, h, h2, h3, h4],
    fun s s1 s2 s3 s4 s5 s6 s7 s8 sub n r p1 p2 rt lf lr p3 p4 q h h2 h3 h4 h5 h6 h7 h8 => ?_,
    fun s s1 sub n r e h => by simp [srcPull, h],
    fun s s1 ls h hl => by simp [distFiles, srcTruth, h, hl, ofSum],
    fun s s1 s2 s3 a sub ls h h2 h3 => by simp [distFiles, h, h2, h3],
    fun s s1 s2 s3 s4 a ls h h2 h3 h4 => by simp [distFiles, h, h2, h3, h4, ofSum],
    fun s s1 s2 s3 s4 a h h2 h3 h4 => by simp [distFiles, h, h2, h3, h4, ofSum],
    fun s s1 s2 s3 s4 s5 a h h2 h3 h4 h5 hf hE => ?_,
    fun s s1 src src' cs x l cs' h h2 h3 => by simp [csvRow, h, h2, h3],
    fun s s1 src src' cs x l cs' row h h2 h3 => by simp [csvRow, h, h2, h3],
    fun s s1 src cs h => by simp [csvRow, h],
    fun s s1 src src' cs x h h2 => by simp [csvRow, h, h2],
    fun s s1 src src' cs cs' h => by
      simp [filesStep, h, callBound, bindArgs, sigMakeFile, kwLoop, posOf],
    fun s s1 src src' cs cs' a b c e r h => by
      simp [filesStep, h, callBound, bindArgs, sigMakeFile, kwLoop, posOf],
    fun s s1 s2 s3 s4 s5 src src' cs cs' fields r loc ex h h2 h3 h4 h5 => by
      simp at h2; simp [filesStep, h, h2, h3, h4, h5],
    fun s s1 s2 s3 s4 s5 src src' cs cs' fields r loc ex h h2 h3 h4 h5 => by
      simp at h2; simp [filesStep, h, h2, h3, h4, h5],
    fun s s1 src cs acc e h he => by simp [filesDrain, catchC, h, he],
    fun s s1 src cs acc e h he => by simp [filesDrain, catchC, h, he],
    fun s s1 s2 s3 s4 s5 s6 name h sz r fh iv h1 hh h2 h3 hs h4 h5 h6 => by
      simp [makeFile, truthV, h1, hh, h2, h3, hs, h4, h5, h6],
    fun s s1 s2 s3 s4 name r h1 h2 h3 h4 => by simp [makeFile, truthV, h1, h2, h3, h4]⟩
  · have hg : eggPath d T self sub n s = (s7, .ok p4) := by
      simp [eggPath, genGuard, catchC, h, h2, h3, h4, h5, h6, h7]
    simp [srcPull, hg, h8]
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [distFiles, h, h2, h3, h4, h5, ofSum, filesDrain, filesStep, csvRow, srcPull, catchC, hE]

end PyLean.ImportSys.Meta
