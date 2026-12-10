import PyLean.ImportSys.ExtRest
import PyLean.ImportSys.ExtFinder

/-!
Properties of the rows in `ImportSys/ExtRest.lean`.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-! ### `_get_supported_file_loaders` -/

theorem replSo_nodot : ∀ s : UStr, DOT ∉ s → replSo s = s
  | [] => fun _ => by rw [replSo]
  | c :: rest => fun h => by
    have hc : c ≠ DOT := fun e => h (by simp [e])
    have ih := replSo_nodot rest (fun hm => h (by simp [hm]))
    rw [replSo]; simp [hc, ih]

theorem replSo_so : ∀ pre : UStr, DOT ∉ pre → replSo (pre ++ u ".so") = pre ++ u ".fwork"
  | [] => fun _ => by
    have h1 : u ".so" = [46, 115, 111] := by decide
    have h2 : u ".fwork" = [46, 102, 119, 111, 114, 107] := by decide
    rw [h1, h2, List.nil_append, replSo]
    simp [DOT, replSo, h2]
  | c :: rest => fun h => by
    have hc : c ≠ DOT := fun e => h (by simp [e])
    have ih := replSo_so rest (fun hm => h (by simp [hm]))
    rw [List.cons_append, replSo]; simp [hc, ih]

/-- `_get_supported_file_loaders()` (`:1563-1578`), for every platform, `_imp.extension_suffixes`
behaviour (the `k`-th call's result) and suffix lists. Branches: without `_imp.create_dynamic`
only the source and bytecode pairs, in that order (clause 1); off iOS/tvOS/watchOS the
extension pair takes the first call's suffixes, whose exception propagates (clause 2); on them
the first call's exception propagates (clause 3), then the second call's (clause 4), and the
list is the `AppleFrameworkLoader` pair with each first-call suffix's `.so` replaced by `.fwork`,
then the extension pair with the second call's suffixes, then source and bytecode (clause 5).
The replacement (`str.replace`): a suffix without a dot is unchanged (clause 6), and `.so` after a
dot-free prefix becomes `.fwork` (clause 7). -/
def GslRules : Prop :=
  ∀ (plat : String) (extSfx : Nat → PyE (List UStr)) (src bc : List UStr),
    getSupportedFileLoaders false plat extSfx src bc = .ok [(.source, src), (.sourceless, bc)] ∧
    (isAppleMobile plat = false →
      (∀ e, extSfx 0 = .error e → getSupportedFileLoaders true plat extSfx src bc = .error e) ∧
      (∀ s, extSfx 0 = .ok s → getSupportedFileLoaders true plat extSfx src bc =
        .ok [(.ext, s), (.source, src), (.sourceless, bc)])) ∧
    (isAppleMobile plat = true →
      ∀ e, extSfx 0 = .error e → getSupportedFileLoaders true plat extSfx src bc = .error e) ∧
    (isAppleMobile plat = true →
      ∀ s e, extSfx 0 = .ok s → extSfx 1 = .error e →
        getSupportedFileLoaders true plat extSfx src bc = .error e) ∧
    (isAppleMobile plat = true →
      ∀ s s', extSfx 0 = .ok s → extSfx 1 = .ok s' →
        getSupportedFileLoaders true plat extSfx src bc =
          .ok [(.apple, s.map replSo), (.ext, s'), (.source, src), (.sourceless, bc)]) ∧
    (∀ s : UStr, DOT ∉ s → replSo s = s) ∧
    (∀ pre : UStr, DOT ∉ pre → replSo (pre ++ u ".so") = pre ++ u ".fwork")

theorem gslRules_proven : GslRules := by
  intro plat extSfx src bc
  refine ⟨rfl, fun hp => ⟨fun e h => ?_, fun s h => ?_⟩, fun hp e h => ?_,
    fun hp s e h h1 => ?_, fun hp s s' h h1 => ?_, replSo_nodot, replSo_so⟩
  · simp [getSupportedFileLoaders, hp, h, bind, Except.bind, pure, Except.pure]
  · simp [getSupportedFileLoaders, hp, h, bind, Except.bind, pure, Except.pure]
  · simp [getSupportedFileLoaders, hp, h, bind, Except.bind, pure, Except.pure]
  · simp [getSupportedFileLoaders, hp, h, h1, bind, Except.bind, pure, Except.pure]
  · simp [getSupportedFileLoaders, hp, h, h1, bind, Except.bind, pure, Except.pure]

/-! ### `decode_source` -/

theorem univNL_cr (r : List Nat) : univNL (13 :: r) =
    10 :: univNL (if r.head? = some 10 then r.drop 1 else r) := by
  rw [univNL]; simp

theorem univNL_other (c : Nat) (r : List Nat) (h : c ≠ 13) : univNL (c :: r) = c :: univNL r := by
  rw [univNL]; simp [h]

theorem univNL_no_cr_aux : ∀ n (s : List Nat), s.length ≤ n → 13 ∉ univNL s
  | 0, s, h => by
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [univNL]; simp
  | n + 1, [], _ => by rw [univNL]; simp
  | n + 1, c :: r, h => by
    by_cases hc : c = 13
    · subst hc
      rw [univNL_cr]
      have hl : (if r.head? = some 10 then r.drop 1 else r).length ≤ n := by
        split <;> simp at h ⊢ <;> omega
      simpa using univNL_no_cr_aux n _ hl
    · rw [univNL_other c r hc]
      have := univNL_no_cr_aux n r (by simp at h; omega)
      simp [this, Ne.symm hc]

theorem univNL_id : ∀ s : List Nat, 13 ∉ s → univNL s = s
  | [] => fun _ => by rw [univNL]
  | c :: r => fun h => by
    have hc : c ≠ 13 := fun e => h (by simp [e])
    rw [univNL_other c r hc, univNL_id r (fun hm => h (by simp [hm]))]

theorem univNL_append : ∀ a b : List Nat, 13 ∉ a → univNL (a ++ b) = a ++ univNL b
  | [], b, _ => rfl
  | c :: r, b, h => by
    have hc : c ≠ 13 := fun e => h (by simp [e])
    rw [List.cons_append, univNL_other c _ hc, univNL_append r b (fun hm => h (by simp [hm]))]
    rfl

/-- `decode_source(source_bytes)` (`:532-540`), for every `detect_encoding` and codec behaviour.
Branches: `detect_encoding`'s exception propagates (clause 1); the decoder's exception, with the
detected encoding, propagates (clause 2); otherwise the decoded text with universal newlines
(clause 3). The translation: the result never contains `\r` (clause 4); text without `\r` is
unchanged (clause 5); `\r\n` becomes `\n` (clause 6); a `\r` not followed by `\n` becomes `\n`,
also at the very end (clause 7); a `\r`-free prefix is kept as it is (clause 8). -/
def DecodeSourceRules : Prop :=
  ∀ (detect : List Nat → PyE String) (decode : String → List Nat → PyE (List Nat))
    (b : List Nat),
    (∀ e, detect b = .error e → decodeSource detect decode b = .error e) ∧
    (∀ enc e, detect b = .ok enc → decode enc b = .error e →
      decodeSource detect decode b = .error e) ∧
    (∀ enc s, detect b = .ok enc → decode enc b = .ok s →
      decodeSource detect decode b = .ok (univNL s)) ∧
    (∀ s, 13 ∉ univNL s) ∧
    (∀ s, 13 ∉ s → univNL s = s) ∧
    (∀ r, univNL (13 :: 10 :: r) = 10 :: univNL r) ∧
    (∀ r, r.head? ≠ some 10 → univNL (13 :: r) = 10 :: univNL r) ∧
    (∀ a c, 13 ∉ a → univNL (a ++ c) = a ++ univNL c)

theorem decodeSourceRules_proven : DecodeSourceRules := by
  intro detect decode b
  refine ⟨fun e h => ?_, fun enc e h h1 => ?_, fun enc s h h1 => ?_,
    fun s => univNL_no_cr_aux s.length s (Nat.le_refl _), univNL_id, fun r => ?_,
    fun r h => ?_, univNL_append⟩
  · simp [decodeSource, h, bind, Except.bind]
  · simp [decodeSource, h, h1, bind, Except.bind]
  · simp [decodeSource, h, h1, bind, Except.bind, pure, Except.pure]
  · rw [univNL_cr]; simp
  · rw [univNL_cr]; simp [h]

/-! ### `get_resource_reader`, `NamespaceLoader.__init__`, `find_distributions` -/

/-- `FileLoader.get_resource_reader(module)` (`:932-935`) through `_check_name` (`:388-394`),
for every `self.name` read and `FileReader` behaviour. Branches: `module` `None` or omitted:
`self.name`'s exception propagates (clause 1), else `FileReader(self)` (clause 2); a name:
`self.name`'s exception propagates (clause 3); a different name raises `ImportError('loader for
%s cannot handle %s' % (self.name, name), name=name)` after the second `self.name` read, whose
own exception propagates (clauses 4-5); the same name gives `FileReader(self)` (clause 6). The
reader is built from the loader itself, never from `module`. -/
def FlGrrRules : Prop :=
  ∀ {α : Type} (selfName selfName2 : PyE Val) (fileReader : Nat → PyE α) (self : Nat),
    (∀ e, selfName = .error e →
      flGetResourceReader selfName selfName2 fileReader self none = .error e) ∧
    (∀ v, selfName = .ok v →
      flGetResourceReader selfName selfName2 fileReader self none = fileReader self) ∧
    (∀ n e, selfName = .error e →
      flGetResourceReader selfName selfName2 fileReader self (some n) = .error e) ∧
    (∀ n sn e, selfName = .ok sn → sn.pyEq (.str n) = false → selfName2 = .error e →
      flGetResourceReader selfName selfName2 fileReader self (some n) = .error e) ∧
    (∀ n sn sn2, selfName = .ok sn → sn.pyEq (.str n) = false → selfName2 = .ok sn2 →
      flGetResourceReader selfName selfName2 fileReader self (some n) =
        .error (Exc.importError (checkNameMsg sn2 n) (some n))) ∧
    (∀ n sn, selfName = .ok sn → sn.pyEq (.str n) = true →
      flGetResourceReader selfName selfName2 fileReader self (some n) = fileReader self)

theorem flGrrRules_proven : FlGrrRules := by
  intro α selfName selfName2 fileReader self
  refine ⟨fun e h => ?_, fun v h => ?_, fun n e h => ?_, fun n sn e h hq h2 => ?_,
    fun n sn sn2 h hq h2 => ?_, fun n sn h hq => ?_⟩ <;>
    simp [flGetResourceReader, checkName, h, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure, *]

/-- `NamespaceLoader(name, path, path_finder)` (`:1151-1152`) and its `get_resource_reader`
(`:1169-1171`), for every state and parent-path read. Branches of `__init__` (through
`NamespacePath.__init__`, `:1078-1083`): `_get_parent_path()`'s exception propagates with its
effects (clause 1); otherwise `_path` is the `NamespacePath` with `_name = name`, `_path = path`,
the parent path read, the epoch read after it, and the given path finder (clause 2).
`get_resource_reader(module)` builds `NamespaceReader` from that `NamespacePath` (not from `path`
or `module`), its exception or result being the call's (clause 3). -/
def NsLoaderRules : Prop :=
  ∀ {α β : Type} (E : Env) (name : String) (path : List PEntry) (pf : Option Nat) (s : St),
    (∀ e s', getParentPath E name s = (.error e, s') →
      nsLoaderInit E name path pf s = (.error e, s')) ∧
    (∀ lp s', getParentPath E name s = (.ok lp, s') →
      nsLoaderInit E name path pf s =
        (.ok { name, path, lastParent := lp, lastEpoch := s'.epoch, finder := pf }, s')) ∧
    (∀ (reader : NP → PyE α) (module : β) lp s', getParentPath E name s = (.ok lp, s') →
      (nsLoaderInit E name path pf s).1.bind (fun np => nsLoaderGetResourceReader reader np module) =
        reader { name, path, lastParent := lp, lastEpoch := s'.epoch, finder := pf })

theorem nsLoaderRules_proven : NsLoaderRules := by
  intro α β E name path pf s
  refine ⟨fun e s' h => ?_, fun lp s' h => ?_, fun reader module lp s' h => ?_⟩
  · simp [nsLoaderInit, npInit, h, bind, M.bind]
  · simp [nsLoaderInit, npInit, h, bind, M.bind, pure, M.pure, M.get]
  · simp [nsLoaderInit, npInit, nsLoaderGetResourceReader, h, bind, M.bind, pure, M.pure, M.get,
      Except.bind]

/-- `PathFinder.find_distributions(*args, **kwargs)` (`:1307-1318`): for every
`MetadataPathFinder.find_distributions` behaviour, the result or exception of that call with the
same positional and keyword arguments (clause 1), and different arguments reach it as different
calls (clause 2). -/
def FindDistRules : Prop :=
  ∀ {α β γ : Type} (mpf : α → β → PyE γ) (args : α) (kwargs : β),
    pfFindDistributions mpf args kwargs = mpf args kwargs ∧
    (∀ args' kwargs', (∀ (m : α → β → PyE (α × β)), pfFindDistributions m args kwargs =
      pfFindDistributions m args' kwargs') → args = args' ∧ kwargs = kwargs')

theorem findDistRules_proven : FindDistRules := by
  intro α β γ mpf args kwargs
  refine ⟨rfl, fun args' kwargs' h => ?_⟩
  have := h (fun a k => .ok (a, k))
  simp [pfFindDistributions] at this
  exact this

/-! ### `FileFinder._find_children`, `discover`, `__repr__` -/

/-- `FileFinder._find_children()` (`:1456-1476`), for every `scandir` behaviour, loader list and
set order. Branches: `_os.scandir(self.path)`'s exception propagates before anything is yielded
(clause 1); the iterator ending stops the loop (clause 2); `next()`'s `OSError` is skipped and
the loop goes on (clause 3), another exception stops it (clause 4); `__pycache__` is skipped
(clause 5); `is_dir()`'s `OSError` skips the entry (`is_file()` not called), another exception
stops the loop (clause 6); a directory without a dot in its name is yielded, then `is_file()`
is asked: its `OSError` ends the entry after that name (clause 7), another exception stops the
loop after it (clause 8); a file yields the set of its names with each matching suffix removed,
in set order (clause 9); each entry's values come before the next entry's (clause 10). With a
set order that keeps exactly the members, a file's children are its name with some loader suffix
it ends with removed (clause 11). -/
def FfChildrenRules : Prop :=
  ∀ (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat)),
    (∀ e, (ffFindChildren setOrd loaders (.error e)).items = [] ∧
      (ffFindChildren setOrd loaders (.error e)).fin = .error e) ∧
    (∀ steps, ffFindChildren setOrd loaders (.ok steps) = childLoop setOrd loaders steps) ∧
    (childLoop setOrd loaders [] = ⟨[], .ok ()⟩) ∧
    (∀ e rest, isOSError e = true →
      childLoop setOrd loaders (.err e :: rest) = childLoop setOrd loaders rest) ∧
    (∀ e rest, isOSError e = false →
      (childLoop setOrd loaders (.err e :: rest)).fin = .error e ∧
      (childLoop setOrd loaders (.err e :: rest)).items = []) ∧
    (∀ d f, childEntry setOrd loaders (u "__pycache__") d f = ⟨[], .ok ()⟩) ∧
    (∀ name f e, name ≠ u "__pycache__" → childEntry setOrd loaders name (.error e) f =
      ⟨[], if isOSError e then .ok () else .error e⟩) ∧
    (∀ name d e, name ≠ u "__pycache__" → childEntry setOrd loaders name (.ok d) (.error e) =
      ⟨if d && !name.contains DOT then [name] else [], if isOSError e then .ok () else .error e⟩) ∧
    (∀ name d e, name ≠ u "__pycache__" → isOSError e = false →
      (childEntry setOrd loaders name (.ok d) (.error e)).fin = .error e) ∧
    (∀ name d f, name ≠ u "__pycache__" → childEntry setOrd loaders name (.ok d) (.ok f) =
      ⟨(if d && !name.contains DOT then [name] else []) ++
        (if f then fileChildren setOrd loaders name else []), .ok ()⟩) ∧
    (∀ name d f rest, (childEntry setOrd loaders name d f).fin = .ok () →
      childLoop setOrd loaders (.ent name d f :: rest) =
        ⟨(childEntry setOrd loaders name d f).items ++ (childLoop setOrd loaders rest).items,
          (childLoop setOrd loaders rest).fin⟩) ∧
    ((∀ l x, x ∈ setOrd l ↔ x ∈ l) → ∀ name x, x ∈ fileChildren setOrd loaders name ↔
      ∃ l ∈ loaders, l.1.isSuffixOf name = true ∧ x = name.take (name.length - l.1.length))

theorem ffChildrenRules_proven : FfChildrenRules := by
  intro setOrd loaders
  refine ⟨fun e => ⟨rfl, rfl⟩, fun steps => rfl, by rw [childLoop], fun e rest h => ?_,
    fun e rest h => ?_, fun d f => ?_, fun name f e hn => ?_, fun name d e hn => ?_,
    fun name d e hn ho => ?_, fun name d f hn => ?_, fun name d f rest h => ?_,
    fun hs name x => ?_⟩
  · rw [childLoop]; simp [h]
  · rw [childLoop]; simp [h]
  · simp [childEntry]
  · simp [childEntry, hn]
  · simp [childEntry, hn]
  · simp [childEntry, hn, ho]
  · simp [childEntry, hn]
  · rw [childLoop]; simp only [h]
  · simp [fileChildren, hs]
    constructor
    · rintro ⟨a, ⟨hb, hsfx⟩, he⟩; exact ⟨a, hb, hsfx, he.symm⟩
    · rintro ⟨a, hb, hsfx, he⟩; exact ⟨a, ⟨hb, hsfx⟩, he.symm⟩

/-- `FileFinder.discover(parent=None)` (`:1478-1485`), for every parent behaviour, child run,
`find_spec` and spec truth value. Branches: `parent` `None` gives prefix `''` and every child's
`find_spec(child)` (clause 1); `bool(parent)` raising propagates (clause 2); a true parent whose
`submodule_search_locations` read raises propagates (clause 3); a true parent whose locations are
`None` raises `ValueError(f'{parent} is not a package module')`, `format(parent)`'s exception
propagating (clauses 4-5); otherwise `bool(parent)` is asked again: true reads `parent.name`
(its exception propagating, clause 6) and prefixes children with `f'{parent.name}.'` (clause 7);
false gives prefix `''` (clause 8). The loop: `find_spec`'s exception stops the generator
(clause 9); `None` is skipped (clause 10); a spec's `bool()` raising stops it (clause 11); a true
spec is yielded, a false one skipped (clause 12); after the last child the children's own end
(e.g. `scandir`'s exception) is the generator's (clause 13), and a `find_spec` exception comes
first (clause 14). -/
def FfDiscoverRules : Prop :=
  ∀ (kids : Strm UStr) (findSpec : String → PyE (Option Nat)) (specTrue : Nat → PyE Bool),
    ffDiscover none kids findSpec specTrue =
      (let r := ffDiscLoop findSpec specTrue "" kids.items
       match r.fin with
       | .error e => ⟨r.items, .error e⟩
       | .ok () => ⟨r.items, kids.fin⟩) ∧
    (∀ p e, p.truthy 0 = .error e →
      ffDiscover (some p) kids findSpec specTrue = ⟨[], .error e⟩) ∧
    (∀ p e, p.truthy 0 = .ok true → p.sslIsNone = .error e →
      ffDiscover (some p) kids findSpec specTrue = ⟨[], .error e⟩) ∧
    (∀ p e, p.truthy 0 = .ok true → p.sslIsNone = .ok true → p.str = .error e →
      ffDiscover (some p) kids findSpec specTrue = ⟨[], .error e⟩) ∧
    (∀ p st, p.truthy 0 = .ok true → p.sslIsNone = .ok true → p.str = .ok st →
      ffDiscover (some p) kids findSpec specTrue =
        ⟨[], .error (Exc.valueError s!"{st} is not a package module")⟩) ∧
    (∀ p e, (p.truthy 0 = .ok false ∨ (p.truthy 0 = .ok true ∧ p.sslIsNone = .ok false)) →
      p.truthy 1 = .ok true → p.nameStr = .error e →
      ffDiscover (some p) kids findSpec specTrue = ⟨[], .error e⟩) ∧
    (∀ p n, (p.truthy 0 = .ok false ∨ (p.truthy 0 = .ok true ∧ p.sslIsNone = .ok false)) →
      p.truthy 1 = .ok true → p.nameStr = .ok n →
      ffDiscover (some p) kids findSpec specTrue =
        (let r := ffDiscLoop findSpec specTrue s!"{n}." kids.items
         match r.fin with
         | .error e => ⟨r.items, .error e⟩
         | .ok () => ⟨r.items, kids.fin⟩)) ∧
    (∀ p, (p.truthy 0 = .ok false ∨ (p.truthy 0 = .ok true ∧ p.sslIsNone = .ok false)) →
      p.truthy 1 = .ok false →
      ffDiscover (some p) kids findSpec specTrue = ffDiscover none kids findSpec specTrue) ∧
    (∀ pfx c rest e, findSpec (pfx ++ sOf c) = .error e →
      ffDiscLoop findSpec specTrue pfx (c :: rest) = ⟨[], .error e⟩) ∧
    (∀ pfx c rest, findSpec (pfx ++ sOf c) = .ok none →
      ffDiscLoop findSpec specTrue pfx (c :: rest) = ffDiscLoop findSpec specTrue pfx rest) ∧
    (∀ pfx c rest sp e, findSpec (pfx ++ sOf c) = .ok (some sp) → specTrue sp = .error e →
      ffDiscLoop findSpec specTrue pfx (c :: rest) = ⟨[], .error e⟩) ∧
    (∀ pfx c rest sp b, findSpec (pfx ++ sOf c) = .ok (some sp) → specTrue sp = .ok b →
      ffDiscLoop findSpec specTrue pfx (c :: rest) =
        ⟨(if b then [sp] else []) ++ (ffDiscLoop findSpec specTrue pfx rest).items,
          (ffDiscLoop findSpec specTrue pfx rest).fin⟩) ∧
    ((ffDiscLoop findSpec specTrue "" kids.items).fin = .ok () →
      ffDiscover none kids findSpec specTrue =
        ⟨(ffDiscLoop findSpec specTrue "" kids.items).items, kids.fin⟩) ∧
    (∀ e, (ffDiscLoop findSpec specTrue "" kids.items).fin = .error e →
      (ffDiscover none kids findSpec specTrue).fin = .error e)

theorem ffDiscoverRules_proven : FfDiscoverRules := by
  intro kids findSpec specTrue
  refine ⟨rfl, fun p e h => ?_, fun p e h h1 => ?_, fun p e h h1 h2 => ?_,
    fun p st h h1 h2 => ?_, fun p e h0 h h1 => ?_, fun p n h0 h h1 => ?_, fun p h0 h => ?_,
    fun pfx c rest e h => ?_, fun pfx c rest h => ?_, fun pfx c rest sp e h h1 => ?_,
    fun pfx c rest sp b h h1 => ?_, fun h => ?_, fun e h => ?_⟩
  · simp [ffDiscover, h, bind, Except.bind]
  · simp [ffDiscover, h, h1, bind, Except.bind]
  · simp [ffDiscover, h, h1, h2, bind, Except.bind]
  · simp [ffDiscover, h, h1, h2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure]
  · rcases h0 with h0 | ⟨h0, h0'⟩ <;>
      simp [ffDiscover, h0, h, h1, bind, Except.bind, pure, Except.pure, *]
  · rcases h0 with h0 | ⟨h0, h0'⟩ <;>
      simp [ffDiscover, h0, h, h1, bind, Except.bind, pure, Except.pure, *] <;> rfl
  · rcases h0 with h0 | ⟨h0, h0'⟩ <;>
      simp [ffDiscover, h0, h, bind, Except.bind, pure, Except.pure, *]
  · simp [ffDiscLoop, h]
  · simp [ffDiscLoop, h]
  · simp [ffDiscLoop, h, h1]
  · simp [ffDiscLoop, h, h1]
  · simp [ffDiscover, pure, Except.pure, h]
  · simp [ffDiscover, pure, Except.pure, h]

theorem unicodeRepr_plain_aux : ∀ (s : List Nat) (a : UnicodeObj.ReprScan),
    (∀ c ∈ s, 32 ≤ c ∧ c < 127 ∧ c ≠ 39 ∧ c ≠ 92) →
    (s.foldl UnicodeObj.reprScanStep a).osize = a.osize + s.length ∧
      (s.foldl UnicodeObj.reprScanStep a).squote = a.squote
  | [], a, _ => by simp
  | c :: s, a, h => by
    have hc := h c (by simp)
    have ih := fun b => unicodeRepr_plain_aux s b (fun x hx => h x (by simp [hx]))
    simp only [List.foldl_cons, List.length_cons]
    by_cases h34 : c = 34
    · subst h34
      have := ih (UnicodeObj.reprScanStep a 34)
      simp [UnicodeObj.reprScanStep] at this ⊢
      omega
    · have hs : UnicodeObj.reprScanStep a c = { a with osize := a.osize + 1 } := by
        unfold UnicodeObj.reprScanStep
        rw [if_neg hc.2.2.1, if_neg h34, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hs]
      have := ih { a with osize := a.osize + 1 }
      simp at this ⊢
      omega

/-- `FileFinder.__repr__` (`:1487-1488`): `'FileFinder(' + repr(self.path) + ')'` for every
finder (clause 1), so a path of printable ASCII without `'` or `\` appears in single quotes
unescaped (clause 2), and one containing `'` but no `"` in double quotes (clause 3,
example). -/
def FfReprRules : Prop :=
  (∀ ff : FF, ffRepr ff = ffReprOf ff.path ∧ ffReprOf ff.path = u "FileFinder(" ++ reprU ff.path ++ u ")") ∧
  (∀ path : UStr, (∀ c ∈ path, 32 ≤ c ∧ c < 127 ∧ c ≠ 39 ∧ c ≠ 92) →
    ffReprOf path = u "FileFinder('" ++ path ++ u "')") ∧
  ffReprOf (u "/a'b") = u "FileFinder(\"/a'b\")"

theorem ffReprRules_proven : FfReprRules := by
  refine ⟨fun ff => ⟨rfl, rfl⟩, fun path h => ?_, by decide⟩
  have hs := unicodeRepr_plain_aux path {} h
  simp only [ffReprOf, reprU, UnicodeObj.unicodeRepr, UnicodeObj.unicodeReprFull,
    UnicodeObj.reprFinish, UnicodeObj.reprScan]
  simp only [hs.1, hs.2]
  simp [UnicodeObj.reprQuote, u]

/-! ### `PathFinder.discover` -/

/-- `PathFinder.discover(parent=None)` (`:1290-1305`), for every state, path hooks and finders,
finder `discover` behaviour, set order and parent. Branches: `None` iterates `set(sys.path)`
(clause 1); a parent's first `submodule_search_locations` read raising propagates (clause 2);
`None` raises `ValueError(f'{parent} is not a package module')`, `format(parent)`'s exception
propagating (clauses 3-4); otherwise the second read is iterated: its exception propagates
(clause 5), `None` is `TypeError` from `set()` (clause 6), a list gives the loop over its set with
the parent passed on (clause 7). The loop: it ends with the entries (clause 8); a non-`str` entry
is skipped (clause 9); `_path_importer_cache(entry)`'s exception stops it with its effects
(clause 10); a `None` finder (clause 11) and a finder without a true `discover` (clause 12) are
skipped; reading `discover` raising stops it (clause 13); `discover(parent)`'s values are yielded
and its exception stops the loop after them (clause 14), else the loop goes on (clause 15). -/
def PfDiscoverRules : Prop :=
  ∀ (E : Env) (attr : Nat → DiscAttr) (setOrd : List PEntry → List PEntry) (s : St),
    pfDiscover E attr setOrd none s = pfDiscLoop E attr none (setOrd s.sysPath) s ∧
    (∀ p e, p.ssl 0 = .error e → pfDiscover E attr setOrd (some p) s = (⟨[], .error e⟩, s)) ∧
    (∀ p e, p.ssl 0 = .ok none → p.str = .error e →
      pfDiscover E attr setOrd (some p) s = (⟨[], .error e⟩, s)) ∧
    (∀ p st, p.ssl 0 = .ok none → p.str = .ok st →
      pfDiscover E attr setOrd (some p) s =
        (⟨[], .error (Exc.valueError s!"{st} is not a package module")⟩, s)) ∧
    (∀ p l0 e, p.ssl 0 = .ok (some l0) → p.ssl 1 = .error e →
      pfDiscover E attr setOrd (some p) s = (⟨[], .error e⟩, s)) ∧
    (∀ p l0, p.ssl 0 = .ok (some l0) → p.ssl 1 = .ok none →
      pfDiscover E attr setOrd (some p) s =
        (⟨[], .error { cls := "TypeError", msg := "'NoneType' object is not iterable" }⟩, s)) ∧
    (∀ p l0 l, p.ssl 0 = .ok (some l0) → p.ssl 1 = .ok (some l) →
      pfDiscover E attr setOrd (some p) s = pfDiscLoop E attr (some p.id) (setOrd l) s) ∧
    (∀ par, pfDiscLoop E attr par [] s = (⟨[], .ok ()⟩, s)) ∧
    (∀ par n rest, pfDiscLoop E attr par (.int n :: rest) s = pfDiscLoop E attr par rest s) ∧
    (∀ par p rest e s', pathImporterCache E p s = (.error e, s') →
      pfDiscLoop E attr par (.str p :: rest) s = (⟨[], .error e⟩, s')) ∧
    (∀ par p rest s', pathImporterCache E p s = (.ok none, s') →
      pfDiscLoop E attr par (.str p :: rest) s = pfDiscLoop E attr par rest s') ∧
    (∀ par p rest f s', pathImporterCache E p s = (.ok (some f), s') → attr f = .skip →
      pfDiscLoop E attr par (.str p :: rest) s = pfDiscLoop E attr par rest s') ∧
    (∀ par p rest f s' e, pathImporterCache E p s = (.ok (some f), s') → attr f = .raises e →
      pfDiscLoop E attr par (.str p :: rest) s = (⟨[], .error e⟩, s')) ∧
    (∀ par p rest f s' g e, pathImporterCache E p s = (.ok (some f), s') → attr f = .gen g →
      (g par).fin = .error e →
      pfDiscLoop E attr par (.str p :: rest) s = (⟨(g par).items, .error e⟩, s')) ∧
    (∀ par p rest f s' g, pathImporterCache E p s = (.ok (some f), s') → attr f = .gen g →
      (g par).fin = .ok () →
      pfDiscLoop E attr par (.str p :: rest) s =
        (⟨(g par).items ++ (pfDiscLoop E attr par rest s').1.items,
          (pfDiscLoop E attr par rest s').1.fin⟩, (pfDiscLoop E attr par rest s').2))

theorem pfDiscoverRules_proven : PfDiscoverRules := by
  intro E attr setOrd s
  refine ⟨rfl, fun p e h => ?_, fun p e h h1 => ?_, fun p st h h1 => ?_, fun p l0 e h h1 => ?_,
    fun p l0 h h1 => ?_, fun p l0 l h h1 => ?_, fun par => by rw [pfDiscLoop],
    fun par n rest => by rw [pfDiscLoop], fun par p rest e s' h => ?_,
    fun par p rest s' h => ?_, fun par p rest f s' h ha => ?_, fun par p rest f s' e h ha => ?_,
    fun par p rest f s' g e h ha hg => ?_, fun par p rest f s' g h ha hg => ?_⟩
  · simp [pfDiscover, h, bind, Except.bind]
  · simp [pfDiscover, h, h1, bind, Except.bind]
  · simp [pfDiscover, h, h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [pfDiscover, h, h1, bind, Except.bind]
  · simp [pfDiscover, h, h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [pfDiscover, h, h1, bind, Except.bind, pure, Except.pure]
  · rw [pfDiscLoop]; simp [h]
  · rw [pfDiscLoop]; simp [h]
  · rw [pfDiscLoop]; simp [h, ha]
  · rw [pfDiscLoop]; simp [h, ha]
  · rw [pfDiscLoop]; simp [h, ha, hg]
  · rw [pfDiscLoop]; simp only [h, ha, hg]

/-! ### `_fix_up_module` -/

/-- `_fix_up_module(ns, name, pathname, cpathname)` (`:1539-1560`), for every value found in
`ns`, truth value, `spec.loader` read and `spec_from_file_location` behaviour. Branches, in
source order: `bool(loader)` raising propagates (clause 1); with a false loader, `bool(spec)`
at `:1544` raising propagates (clause 2) and `spec.loader` raising propagates (clause 3); the
loader is the one found when true (clause 4), the spec's when the spec is true (clause 5), else a
new `SourcelessFileLoader(name, pathname)` when `pathname == cpathname` (clause 6) and
`SourceFileLoader(name, pathname)` otherwise (clause 7); `bool(spec)` at `:1550` raising
propagates (clause 8); a true spec is kept (clause 9); a false one is replaced by
`spec_from_file_location(name, pathname, loader=loader)` (clause 10), whose exception
propagates (clause 11); with no `cpathname` or `''` that spec is stored as it is (clause 12);
otherwise `_path_abspath(cpathname)` is evaluated first, its exception propagating (clause 13),
then set as `spec.cached` (clause 14), or `AttributeError` when the spec is `None` (clause 15).
The stored `__file__` is `pathname` (every clause), and the loader passed on is the object found
(possibly `None`) or the new loader (clauses 16-18). -/
def FixUpRules : Prop :=
  ∀ (F : FixEnv) (name : String) (pathname : UStr) (cp : Option UStr) (l0 sp0 : Option Nat),
    (∀ l e, l0 = some l → F.loaderTrue l = .error e →
      fixUpModule F l0 sp0 name pathname cp = .error e) ∧
    (∀ e, fixTruth F.loaderTrue l0 = .ok false → fixTruth (F.specTrue · 0) sp0 = .error e →
      fixUpModule F l0 sp0 name pathname cp = .error e) ∧
    (∀ sp e, sp0 = some sp → fixTruth F.loaderTrue l0 = .ok false → F.specTrue sp 0 = .ok true →
      F.specLoader sp = .error e → fixUpModule F l0 sp0 name pathname cp = .error e) ∧
    (fixTruth F.loaderTrue l0 = .ok true →
      fixLoader F l0 sp0 name pathname cp = .ok (.obj l0)) ∧
    (∀ sp lo, sp0 = some sp → fixTruth F.loaderTrue l0 = .ok false → F.specTrue sp 0 = .ok true →
      F.specLoader sp = .ok lo → fixLoader F l0 sp0 name pathname cp = .ok (.obj lo)) ∧
    (fixTruth F.loaderTrue l0 = .ok false → fixTruth (F.specTrue · 0) sp0 = .ok false →
      some pathname = cp → fixLoader F l0 sp0 name pathname cp = .ok (.sourceless name pathname)) ∧
    (fixTruth F.loaderTrue l0 = .ok false → fixTruth (F.specTrue · 0) sp0 = .ok false →
      some pathname ≠ cp → fixLoader F l0 sp0 name pathname cp = .ok (.source name pathname)) ∧
    (∀ ldr e, fixLoader F l0 sp0 name pathname cp = .ok ldr →
      fixTruth (F.specTrue · 1) sp0 = .error e → fixUpModule F l0 sp0 name pathname cp = .error e) ∧
    (∀ ldr, fixLoader F l0 sp0 name pathname cp = .ok ldr →
      fixTruth (F.specTrue · 1) sp0 = .ok true →
      fixUpModule F l0 sp0 name pathname cp = .ok (.obj (sp0.getD 0), ldr, pathname)) ∧
    (∀ ldr, fixLoader F l0 sp0 name pathname cp = .ok ldr →
      fixTruth (F.specTrue · 1) sp0 = .ok false →
      fixUpModule F l0 sp0 name pathname cp =
        (fixBuild F name pathname cp ldr).map (·, ldr, pathname)) ∧
    (∀ ldr e, sffl F.sffl name (some (.str pathname)) (fixLid F ldr) .populate = .error e →
      fixBuild F name pathname cp ldr = .error e) ∧
    (∀ ldr r, sffl F.sffl name (some (.str pathname)) (fixLid F ldr) .populate = .ok r →
      (cp = none ∨ cp = some []) → fixBuild F name pathname cp ldr = .ok (fixSpecOf r none)) ∧
    (∀ ldr r c e, sffl F.sffl name (some (.str pathname)) (fixLid F ldr) .populate = .ok r →
      cp = some c → c ≠ [] → pathAbspathFs F.sffl.fs c = .error e →
      fixBuild F name pathname cp ldr = .error e) ∧
    (∀ ldr sp c a, sffl F.sffl name (some (.str pathname)) (fixLid F ldr) .populate = .ok (some sp) →
      cp = some c → c ≠ [] → pathAbspathFs F.sffl.fs c = .ok a →
      fixBuild F name pathname cp ldr = .ok (.built sp (some a))) ∧
    (∀ ldr c a, sffl F.sffl name (some (.str pathname)) (fixLid F ldr) .populate = .ok none →
      cp = some c → c ≠ [] → pathAbspathFs F.sffl.fs c = .ok a →
      fixBuild F name pathname cp ldr = .error setCachedOnNone) ∧
    (∀ l, fixLid F (.obj l) = l) ∧ (fixLid F (.sourceless name pathname) =
      some (F.ldrId (.sourceless name pathname))) ∧
    (fixLid F (.source name pathname) = some (F.ldrId (.source name pathname)))

theorem fixUpRules_proven : FixUpRules := by
  intro F name pathname cp l0 sp0
  refine ⟨fun l e hl h => ?_, fun e h h1 => ?_, fun sp e hs h h1 h2 => ?_, fun h => ?_,
    fun sp lo hs h h1 h2 => ?_, fun h h1 h2 => ?_, fun h h1 h2 => ?_, fun ldr e hl h => ?_,
    fun ldr hl h => ?_, fun ldr hl h => ?_, fun ldr e h => ?_, fun ldr r h hc => ?_,
    fun ldr r c e h hc hn ha => ?_, fun ldr sp c a h hc hn ha => ?_,
    fun ldr c a h hc hn ha => ?_, fun l => rfl, rfl, rfl⟩
  · subst hl; simp [fixUpModule, fixLoader, fixTruth, h, bind, Except.bind]
  · simp [fixUpModule, fixLoader, h, h1, bind, Except.bind]
  · subst hs
    have h1' : fixTruth (F.specTrue · 0) (some sp) = .ok true := h1
    simp [fixUpModule, fixLoader, h, h1', h2, bind, Except.bind]
  · simp [fixLoader, h, bind, Except.bind, pure, Except.pure]
  · subst hs
    have h1' : fixTruth (F.specTrue · 0) (some sp) = .ok true := h1
    simp [fixLoader, h, h1', h2, bind, Except.bind, pure, Except.pure]
  · simp [fixLoader, h, h1, h2, bind, Except.bind, pure, Except.pure]
  · simp [fixLoader, h, h1, h2, bind, Except.bind, pure, Except.pure]
  · simp [fixUpModule, hl, h, bind, Except.bind]
  · simp [fixUpModule, hl, h, bind, Except.bind, pure, Except.pure]
  · cases hb : fixBuild F name pathname cp ldr <;>
      simp [fixUpModule, hl, h, hb, bind, Except.bind, pure, Except.pure, Except.map]
  · simp [fixBuild, h, bind, Except.bind]
  · rcases hc with rfl | rfl <;> simp [fixBuild, h, bind, Except.bind, pure, Except.pure]
  · subst hc; simp [fixBuild, h, hn, ha, bind, Except.bind]
  · subst hc; simp [fixBuild, h, hn, ha, bind, Except.bind, pure, Except.pure]
  · subst hc; simp [fixBuild, h, hn, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-! ### Refutation: `FileFinder.discover(None)` and dotted file names -/

/-- "If *parent* is *None*, `discover` will search for top-level modules" (the
`PathEntryFinder.discover` documentation): every spec `FileFinder.discover(None)` yields comes
from a `find_spec` call on a name without a dot. Refuted: `_find_children` strips a suffix from
any file name (`:1467-1472`), so `a.b.py` gives the child `a.b`, and `find_spec('a.b')` looks up
`b` in the directory (`rpartition`, `:1359`); with `b.py` present the yielded spec is named
`'a.b'` and points at `b.py`. -/
def FfDiscoverTopLevel : Prop :=
  ∀ (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat)) (steps : List ScanStep)
    (findSpec : String → PyE (Option Nat)) (specTrue : Nat → PyE Bool),
    (∀ l x, x ∈ setOrd l ↔ x ∈ l) →
    ∀ sp ∈ (ffDiscover none (ffFindChildren setOrd loaders (.ok steps)) findSpec specTrue).items,
      ∃ c : String, '.' ∉ c.toList ∧ findSpec c = .ok (some sp)

theorem ffDiscoverTopLevel_refuted : ¬FfDiscoverTopLevel := by
  intro h
  have hr := h id [(u ".py", 1)] [.ent (u "a.b.py") (.ok false) (.ok true)]
    (fun n => if n = "a.b" then .ok (some 7) else .ok none) (fun _ => .ok true)
    (fun _ _ => Iff.rfl) 7 (by decide)
  obtain ⟨c, hc, hf⟩ := hr
  by_cases he : c = "a.b"
  · subst he; exact hc (by decide)
  · simp [he] at hf

end PyLean.ImportSys.Ext
