import PyLean.CoreLibs.Idl.Laws

/-! The functions of Idl do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Idl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Info Cls)

section
variable {O S : Type} {W : World O S}
theorem drops_iff : ∀ {l : List (Option O)} {s r : St O S}, Drops W l s r ↔ r = l.foldl (fun s o => dropped W o s) s
  | [], _, _ => Iff.rfl
  | none :: l, s, r => by unfold Drops; rw [drops_iff]; rfl
  | some o :: l, s, r => by unfold Drops; rw [drops_iff]; rfl
theorem replaced_iff {e : O} {b : Bool} {s : St O S} {r} : Replaced W e b s r ↔ r = (((W.call (.replace e '-' '_') s).1, some b), (W.call (.replace e '-' '_') s).2) := by
  obtain ⟨⟨a, c⟩, d⟩ := r
  simp [Replaced, and_assoc]
/-- The part of get_encoded_name() from the short name on -/
def short_ (W : World O S) (name : O) (s : St O S) : (Option O × Option Bool) × St O S :=
  let rep (e : O) (b : Bool) (s : St O S) : (Option O × Option Bool) × St O S := let r := W.call (.replace e '-' '_') s; ((r.1, some b), r.2)
  match W.call (.encode name (cs "ascii")) s with
    | (some e, s) => rep e false s
    | (none, s) => if s.exc.any W.isEncodeError then (match W.call (.encode name (cs "punycode")) { s with exc := none } with
        | (none, s) => ((none, none), s)
        | (some e, s) => rep e true s) else ((none, none), s)
theorem short_iff {name : O} {s : St O S} {r} : ShortSays W name s r ↔ r = short_ W name s := by
  unfold ShortSays short_ Then
  simp only [replaced_iff]
  rcases W.call (.encode name (cs "ascii")) s with ⟨_ | e, s⟩
  · by_cases h : s.exc.any W.isEncodeError = true
    · rcases h2 : W.call (.encode name (cs "punycode")) { s with exc := none } with ⟨_ | e, u⟩ <;> simp [h, h2]
    · simp [h]
  · simp
theorem encoded_eq {name : O} {s : St O S} : encoded_ W name s =
    (let n := W.num (.length name) s
    if n.1 < 0 then ((none, none), n.2) else
    let d := W.num (.findChar name '.' 0 n.1 (-1)) n.2
    if d.1 < -1 then ((none, none), d.2) else if 0 ≤ d.1 then (match W.call (.substring name (d.1 + 1) n.1) d.2 with | (none, s) => ((none, none), s) | (some x, s) => short_ W x s) else short_ W name d.2) := by
  unfold encoded_
  simp only
  split
  · rfl
  split
  · rfl
  by_cases h : 0 ≤ (W.num (.findChar name '.' 0 (W.num (.length name) s).1 (-1)) (W.num (.length name) s).2).1
  · simp only [h, ite_true]
    generalize W.call (.substring name _ _) _ = c
    obtain ⟨_ | x, s⟩ := c <;> rfl
  · simp only [h, ite_false]; rfl
theorem encoded_iff {name : O} {s : St O S} {r} : EncodedSays W name s r ↔ r = encoded_ W name s := by
  rw [encoded_eq]
  unfold EncodedSays Then
  simp only [short_iff]
  by_cases h : (W.num (.length name) s).1 < 0
  · have : ¬0 ≤ (W.num (.length name) s).1 := by omega
    simp [h, this]
  have h' : 0 ≤ (W.num (.length name) s).1 := by omega
  simp only [h, h', false_imp_iff, true_and, forall_const, ite_false]
  generalize W.num (.findChar name '.' 0 (W.num (.length name) s).1 (-1)) (W.num (.length name) s).2 = d
  obtain ⟨d, u⟩ := d
  by_cases a : d < -1
  · have b : ¬d = -1 := by omega
    have c : ¬0 ≤ d := by omega
    simp [a, b, c]
  by_cases b : d = -1
  · subst b; simp
  · have c : 0 ≤ d := by omega
    simp only [a, b, c, false_imp_iff, true_and, forall_const, ite_false, ite_true]
    rcases W.call (.substring name (d + 1) (W.num (.length name) s).1) u with ⟨_ | x, w⟩ <;> simp
theorem clear_iff {i : Part O} {s : St O S} {r : Part O × St O S} : (r.1 = ⟨none, none, none, none, i.path, i.origin, i.nonascii, i.newcontext⟩ ∧ Drops W [i.filename, i.filenameEncoded, i.name, i.nameEncoded] s r.2) ↔ r = clear_ W i s := by
  obtain ⟨a, b⟩ := r
  simp [drops_iff, clear_]
theorem info_iff {name : O} {filename : Option O} {origin : Nat} {s : St O S} {r} : InfoSays fns W name filename origin s r ↔ r = info_ W name filename origin s := by
  obtain ⟨r1, r2⟩ := r
  unfold InfoSays info_ Then
  simp only [drops_iff, fns, clear_]
  by_cases h : W.isStr name = true
  · simp only [h, true_imp_iff, Bool.true_eq_false, false_imp_iff, true_and, ite_false]
    obtain ⟨c, hc⟩ : ∃ c, encoded_ W name s = c := ⟨_, rfl⟩
    rcases c with ⟨⟨_ | e, p⟩, s⟩
    · simp [hc, dropped]
    · rcases hu : W.utf8 name s with ⟨_ | c, u⟩
      · simp [hc, hu, dropped]
      · rcases filename with _ | f
        · simp [hc, hu]
        · by_cases k : W.isStr f = true
          · rcases hf : W.call (.encodeFs f) u with ⟨_ | y, v⟩ <;> simp [hc, hu, k, hf, dropped]
          · simp [hc, hu, k, dropped]
  · simp [h, dropped]
theorem open_iff {path name short : T} {s : St O S} {r} : OpenSays W path name short s r ↔ r = open_ W path name short s := by
  unfold OpenSays open_ Then
  rcases W.dlopen path (W.flags s.out) s with ⟨_ | h, s⟩
  · simp only [reduceCtorEq, false_imp_iff, implies_true, true_and, true_imp_iff]
    have e : ∀ (P : T → Prop) (o : Option T) (d : T), ((∀ t, o = some t → P t) ∧ (o = none → P d)) ↔ P (o.getD d) := by rintro P (_ | o) d <;> simp
    rw [e (fun t => _)]
    generalize (W.dlerror s).1.getD (cs "unknown dlopen() error") = t
    rcases W.call (.decodeLocale t (cs "surrogateescape")) (W.dlerror s).2 with ⟨_ | m, u⟩
    · simp
    rcases h1 : W.call (.str short) u with ⟨_ | n, v⟩
    · simp [h1]
    rcases h2 : W.call (.decodeFs path) v with ⟨_ | n, v⟩ <;> simp [h1, h2]
  · simp
theorem shared_iff {pre short path : T} {fp : Option Nat} {s : St O S} {r} : SharedSays W pre short path fp s r ↔ r = shared_ W pre short path fp s := by
  have e : ∀ (P : T → Prop), (∀ p, ('/' ∈ path → p = path) → ('/' ∉ path → p = cs "./" ++ path.take 255) → P p) ↔ P (if '/' ∈ path then path else cs "./" ++ path.take 255) := by
    intro P; by_cases h : '/' ∈ path <;> simp [h]
  unfold SharedSays shared_
  rw [e]
  simp only [open_iff]
  rcases fp with _ | f
  · simp
  · by_cases h : (W.num (.fstat f) s).1 = -1 <;> simp [h]
theorem hooks_iff {i : Info O} {fp : Option Nat} {s : St O S} {r} : HooksSays W i fp (find_ W) s r ↔ r = hooks_ W i fp s := by
  have e : (if i.nonascii then (cs "PyModExportU", cs "PyInitU") else (cs "PyModExport", cs "PyInit")) = (exportPrefix i, initPrefix i) := by
    unfold exportPrefix initPrefix; cases i.nonascii <;> rfl
  unfold HooksSays hooks_ Then
  rw [e]
  simp only
  rcases find_ W (exportPrefix i) (W.bytes i.nameEncoded) i fp s with _ | ⟨_ | f, u⟩
  · simp
  · by_cases h : u.exc = none
    · rcases h1 : find_ W (initPrefix i) (W.bytes i.nameEncoded) i fp u with _ | ⟨_ | f, v⟩
      · simp [h, h1]
      · by_cases k : v.exc = none
        · rcases h2 : W.call (.text (cs "dynamic module does not define module export function (%s_%s or %s_%s)") [exportPrefix i, W.bytes i.nameEncoded, initPrefix i, W.bytes i.nameEncoded]) v with ⟨_ | m, w⟩ <;> simp [h, h1, k, h2]
        · simp [h, h1, k]
      · simp [h, h1]
    · simp [h]
  · simp
theorem fails_iff {kind : Nat} {m : Option O} {error : Nat} {s : St O S} {r} : Fails W kind m error s r ↔ r = ((-1, ⟨none, none, kind, some (error, s.exc)⟩), dropped W m { s with exc := none }) := by
  obtain ⟨a, b⟩ := r
  unfold Fails dropped
  rcases m with _ | m <;> simp
theorem run_iff {p0 : Nat} {i : Info O} {s : St O S} {r} : RunSays W p0 i s r ↔ r = run_ W p0 i s := by
  unfold RunSays run_
  simp only [fails_iff, setError_]
  rcases W.init p0 (W.swap i.newcontext s).2 with ⟨_ | m, u⟩
  · by_cases h : (W.swap (W.swap i.newcontext s).1 u).2.exc = none <;> simp [h]
  · simp only
    generalize (W.swap (W.swap i.newcontext s).1 u).2 = s
    by_cases h : s.exc = none
    · by_cases a : W.typeNull m s.out = true
      · simp [h, a]
      by_cases b : W.isDef m s.out = true
      · simp [h, a, b]
      by_cases c : i.nonascii = true
      · simp [h, a, b, c]
      by_cases d : W.isModule m s.out = true
      · rcases k : W.call (.defOf m) s with ⟨_ | x, v⟩ <;> simp [h, a, b, c, d, k]
      · simp [h, a, b, c, d]
    · simp [h]
end

theorem law : Law fns where
  encoded _ _ _ := encoded_iff.2 rfl
  clear _ _ _ := clear_iff.2 rfl
  info _ _ _ _ _ := info_iff.2 rfl
  builtin W name s := by
    simp only [fns, builtin_]; unfold Then
    rcases W.call (.encode name (cs "ascii")) s with ⟨_ | e, s⟩ <;> simp
  core W name s := by
    simp only [fns, core_, builtin_]; unfold Then
    obtain ⟨c, h⟩ : ∃ c, W.call (.encode name (cs "ascii")) s = c := ⟨_, rfl⟩
    rcases c with ⟨_ | e, s⟩ <;> simp [h]
  spec W o s := by
    simp only [fns, spec_]; unfold Then
    rcases W.call (.attr o (cs "name")) s with ⟨_ | e, s⟩
    · simp
    · rcases h : W.call (.attr o (cs "origin")) s with ⟨_ | f, u⟩ <;> simp [h]
  resClear _ := rfl
  setError _ _ _ := rfl
  apply W r name s := by
    simp only [fns, apply_, resClear_]
    refine ⟨fun h => by simp [h], fun h => by simp [h, message], fun e h => by simp [h, message], ?_, ?_⟩
    · intro k m h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun h => by simp [h, message], fun e h => by simp [h, message]⟩
    · intro k e hk h
      have : message k = none := by
        match k, hk with
        | k + 7, _ => rfl
      simp [h, this]
  shared _ _ _ _ _ _ := shared_iff.2 rfl
  find W pre name i fp s := by
    simp only [fns, find_]
    exact ⟨fun h => by simp [h], fun f h => by simp [h]⟩
  hooks _ _ _ _ := hooks_iff.2 rfl
  run _ _ _ _ := run_iff.2 rfl

/-! A function with the laws gives the same answers. -/
section
variable {F : Fns} {O S : Type} (q : Law F) (W : World O S)
include q
theorem encoded_det (name : O) (s : St O S) : F.encoded W name s = encoded_ W name s := encoded_iff.1 (q.encoded W name s)
theorem clear_det (i : Part O) (s : St O S) : F.clear W i s = clear_ W i s := clear_iff.1 (q.clear W i s)
theorem info_det (name : O) (filename : Option O) (origin : Nat) (s : St O S) : F.info W name filename origin s = info_ W name filename origin s := by
  have h := q.info W name filename origin s
  unfold InfoSays at h; simp only [encoded_det q W] at h
  exact info_iff.1 h
theorem builtin_det (name : O) (s : St O S) : F.builtin W name s = builtin_ W name s := by
  have a := q.builtin W name s
  unfold Then at a; unfold builtin_
  rcases h : W.call (.encode name (cs "ascii")) s with ⟨_ | e, u⟩ <;> simp only [h] at a ⊢
  · exact a.1 trivial
  · exact a.2 e rfl
theorem core_det (name : O) (s : St O S) : F.core W name s = core_ W name s := by
  have a := q.core W name s
  unfold Then at a; unfold core_ builtin_
  obtain ⟨c, h⟩ : ∃ c, W.call (.encode name (cs "ascii")) s = c := ⟨_, rfl⟩
  rcases c with ⟨_ | e, u⟩ <;> simp only [h] at a ⊢
  · simpa using a.1 trivial
  · simpa using a.2 e rfl
theorem spec_det (o : O) (s : St O S) : F.spec W o s = spec_ W o s := by
  have a := q.spec W o s
  unfold Then at a; simp only [info_det q W] at a; unfold spec_
  rcases h : W.call (.attr o (cs "name")) s with ⟨_ | e, u⟩ <;> simp only [h] at a ⊢
  · exact a.1 trivial
  · have b := a.2 e rfl
    rcases k : W.call (.attr o (cs "origin")) u with ⟨_ | f, v⟩ <;> simp only [k] at b ⊢
    · exact b.1 trivial
    · exact b.2 f rfl
omit W in
theorem resClear_det (r : Res O) : F.resClear r = resClear_ r := q.resClear r
omit W in
theorem setError_det (r : Res O) (kind : Nat) (s : St O S) : F.setError r kind s = setError_ r kind s := q.setError r kind s
theorem apply_det (r : Res O) (name : T) (s : St O S) : F.apply W r name s = apply_ W r name s := by
  have a := q.apply W r name s
  have b := law.apply W r name s
  simp only [q.resClear] at a
  rcases h : r.err with _ | ⟨k, e⟩
  · rw [a.1 h]; exact (b.1 h).symm
  by_cases hk : 7 ≤ k
  · rw [a.2.2.2.2 k e hk h]; exact (b.2.2.2.2 k e hk h).symm
  by_cases h0 : k = 0
  · subst h0
    rcases e with _ | e
    · rw [a.2.1 h]; exact (b.2.1 h).symm
    · rw [a.2.2.1 e h]; exact (b.2.2.1 e h).symm
  · have : ∃ m, (k, m) ∈ [(1, cs "initialization of %s failed without raising an exception"), (2, cs "initialization of %s raised unreported exception"), (3, cs "init function of %s returned uninitialized object"),
        (4, cs "initialization of %s did not return PyModuleDef"), (5, cs "initialization of %s did not return an extension module"), (6, cs "initialization of %s did not return a valid extension module")] := by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨m, hm⟩ := this
    rcases e with _ | e
    · rw [(a.2.2.2.1 k m hm).1 h]; exact ((b.2.2.2.1 k m hm).1 h).symm
    · rw [(a.2.2.2.1 k m hm).2 e h]; exact ((b.2.2.2.1 k m hm).2 e h).symm
theorem shared_det (pre short path : T) (fp : Option Nat) (s : St O S) : F.shared W pre short path fp s = shared_ W pre short path fp s := shared_iff.1 (q.shared W pre short path fp s)
theorem find_det (pre name : T) (i : Info O) (fp : Option Nat) (s : St O S) : F.find W pre name i fp s = find_ W pre name i fp s := by
  have a := q.find W pre name i fp s
  unfold find_
  rcases h : i.filenameEncoded with _ | f
  · exact a.1 h
  · rw [a.2 f h, shared_det q W]; rfl
theorem hooks_det (i : Info O) (fp : Option Nat) (s : St O S) : F.hooks W i fp s = hooks_ W i fp s := by
  have h := q.hooks W i fp s
  have e : F.find W = find_ W := by funext a b c d e; exact find_det q W a b c d e
  rw [e] at h; exact hooks_iff.1 h
theorem run_det (p0 : Nat) (i : Info O) (s : St O S) : F.run W p0 i s = run_ W p0 i s := run_iff.1 (q.run W p0 i s)
end
end PyLean.CoreLibs.Idl
