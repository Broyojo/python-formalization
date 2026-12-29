import PyLean.TextLibs.Pyd.TopicsWrong

/-! Lib/pydoc.py: ModuleScanner.run and apropos (:2214-2296), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ModuleScanner.run (:2217-2280) -/
/-- `t.lower()`; a text that is too long for it is outside -/
def lowerM (t : T) : M T := match UnicodeObj.unicodeLower t with | .ok u => return u | _ => raise badShape
def Lower (t : T) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ u, UnicodeObj.unicodeLower t = .ok u → K u) ∧ ((∀ u, UnicodeObj.unicodeLower t ≠ .ok u) → y = (.error badShape, s))
theorem lower_iff {t s w} {y : R V} {K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Lower t s y K ↔ y = Then (lowerM t w s) k := by
  unfold Lower lowerM
  cases UnicodeObj.unicodeLower t with
  | ok u => exact ⟨fun q => (h u).1 (q.1 u rfl), fun q => ⟨fun _ e => (by cases e; exact (h _).2 q), fun n => absurd rfl (n u)⟩⟩
  | error e => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def noFind (v : V) : X := typeX (cs "find() argument 1 must be str, not " ++ (if v = .none then cs "None" else typeName v))
/-- `if name.lower().find(key) >= 0: callback(path, modname, desc)`, for the line modname - desc -/
def offer (callback key path : V) (modname : T) (desc : V) : M V := do
  let d ← textOr desc concatX
  let line ← lowerM (modname ++ (cs " - " ++ d))
  let k ← textOr key noFind
  if k <:+: line then call "call" [callback, path, .str modname, desc] else return .none
def OfferAt (callback key path : V) (modname : T) (desc : V) (w : World) (s : S) (y : R V) : Prop := TextOr desc concatX s y fun d => Lower (modname ++ (cs " - " ++ d)) s y fun line => TextOr key noFind s y fun k =>
  (k <:+: line → y = w.ask "call" [callback, path, .str modname, desc] s) ∧ (¬k <:+: line → y = (.ok .none, s))
theorem offer_iff {c k p m d w s y} : OfferAt c k p m d w s y ↔ y = offer c k p m d w s := by
  unfold offer; simp only [bind_run, ite_run]; exact textOr_iff fun _ => lower_iff fun _ => textOr_iff fun _ => if_iff Iff.rfl Iff.rfl
def builtinStep (callback key x : V) : M V := do
  let m ← text x
  if m = cs "__main__" then return .none else
  if key = .none then call "call" [callback, .none, x, st ""] else
  let d ← readDoc (← call "__import__" [x])
  let d ← asText (if d.truth = true then d else st "") "split"
  offer callback key .none m (.str ((splitC 10 d).headD []))
/-- A module of the interpreter, but not __main__: its name for each key None, and else the first line of its docstring -/
def BuiltinStep (callback key x : V) (w : World) (s : S) (y : R V) : Prop := IsText x s y fun m => (m = cs "__main__" → y = (.ok .none, s)) ∧ (¬m = cs "__main__" →
  (key = .none → y = w.ask "call" [callback, .none, x, .str []] s) ∧ (¬key = .none → On (w.ask "__import__" [x] s) y fun q s => ReadDoc q w s y fun d s =>
    ∀ e, (d.truth = true → e = d) → (¬d.truth = true → e = .str []) → AsText e "split" s y fun d => ∀ l r, Parts 10 d (l :: r) → OfferAt callback key .none m (.str l) w s y))
theorem head_parts {c t} {P : T → Prop} : (∀ l r, Parts c t (l :: r) → P l) ↔ P ((splitC c t).headD []) := by
  constructor
  · intro h
    cases e : splitC c t with
    | nil => exact absurd e (splitC_ne _ _)
    | cons l r => exact h l r (parts_iff.2 e.symm)
  · intro h l r p; rw [← parts_iff.1 p] at h; exact h
theorem builtinStep_iff {c k x w s y} : BuiltinStep c k x w s y ↔ y = builtinStep c k x w s := by
  unfold builtinStep BuiltinStep; simp only [bind_run, ite_run, ask_run, or_other, head_parts]
  exact isText_iff fun _ => if_iff Iff.rfl (if_iff Iff.rfl (on_iff fun _ _ => readDoc_iff fun _ _ => asText_iff fun _ => offer_iff))
/-- `if onerror: onerror(modname)` -/
def failing (onerror m : V) : M V := if onerror.truth = true then call "call" [onerror, m] else return .none
def Failing (onerror m : V) (w : World) (s : S) (y : R V) : Prop := (onerror.truth = true → y = w.ask "call" [onerror, m] s) ∧ (¬onerror.truth = true → y = (.ok .none, s))
theorem failing_iff {o m w s y} : Failing o m w s y ↔ y = failing o m w s := by unfold failing; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `f(m)` for the method f of loader -/
def method (loader : V) (n : String) (m : V) : M V := do call "call" [← readP loader n, m]
def Method (loader : V) (n : String) (m : V) (w : World) (s : S) (y : R V) : Prop := ReadP loader n w s y fun f s => y = w.ask "call" [f, m] s
theorem method_iff {l n m w s y} : Method l n m w s y ↔ y = method l n m w s := by unfold method; simp only [bind_run]; exact readP_iff fun _ _ => Iff.rfl
/-- A loader that has the source: the description is its synopsis. -/
def bySource (callback key onerror loader m : V) (t : T) : M V := fun w s => Else (method loader "get_source" m w s) ["Exception"] (fun _ s => Then (failing onerror m w s) fun _ s => (.ok .none, s)) fun source s => (do
  let d ← call "source_synopsis" [← call "io.StringIO" [source]]
  if (← call "hasattr" [loader, st "get_filename"]).truth = true then do offer callback key (← method loader "get_filename" m) t (if d.truth = true then d else st "")
  else offer callback key .none t (if d.truth = true then d else st "") : M V) w s
def BySource (callback key onerror loader m : V) (t : T) (w : World) (s : S) (y : R V) : Prop := Tried (Method loader "get_source" m w s) ["Exception"] y (fun _ s => Step (Failing onerror m w s) y fun _ s => y = (.ok .none, s)) fun source s =>
  On (w.ask "io.StringIO" [source] s) y fun f s => On (w.ask "source_synopsis" [f] s) y fun d s => On (w.ask "hasattr" [loader, .str (cs "get_filename")] s) y fun b s => ∀ desc, (d.truth = true → desc = d) → (¬d.truth = true → desc = .str []) →
    (b.truth = true → Step (Method loader "get_filename" m w s) y fun path s => OfferAt callback key path t desc w s y) ∧ (¬b.truth = true → OfferAt callback key .none t desc w s y)
theorem bySource_iff {c k o l m t w s y} : BySource c k o l m t w s y ↔ y = bySource c k o l m t w s := by
  unfold bySource BySource; simp only [bind_run, ite_run, ask_run, or_other]
  exact tried_iff (fun _ => method_iff) (fun _ _ => step_iff (fun _ => failing_iff) fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => if_iff (step_iff (fun _ => method_iff) fun _ _ => offer_iff) offer_iff
/-- Any other module is loaded: the description is the first line of its docstring. -/
def byLoad (callback key onerror spec m : V) (t : T) : M V := fun w s => Else (w.ask "importlib._bootstrap._load" [spec] s) ["ImportError"] (fun _ s => Then (failing onerror m w s) fun _ s => (.ok .none, s)) fun module s => (do
  let d ← docLine module
  let path ← call "getattr" [module, st "__file__", .none]
  offer callback key path t (if d = .none then st "" else d) : M V) w s
def ByLoad (callback key onerror spec m : V) (t : T) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "importlib._bootstrap._load" [spec] s) ["ImportError"] y (fun _ s => Step (Failing onerror m w s) y fun _ s => y = (.ok .none, s)) fun module s =>
  DocLineAt module w s y fun d s => On (w.ask "getattr" [module, .str (cs "__file__"), .none] s) y fun path s => ∀ desc, (d = .none → desc = .str []) → (¬d = .none → desc = d) → OfferAt callback key path t desc w s y
theorem choose {P : V → Prop} {c : Prop} [Decidable c] {a b : V} : (∀ x, (c → x = a) → (¬c → x = b) → P x) ↔ P (if c then a else b) := by
  constructor
  · intro h; exact h _ (fun q => if_pos q) fun q => if_neg q
  · intro h x p q; split at h
    · rename_i c; rw [p c]; exact h
    · rename_i c; rw [q c]; exact h
theorem byLoad_iff {c k o l m t w s y} : ByLoad c k o l m t w s y ↔ y = byLoad c k o l m t w s := by
  unfold byLoad ByLoad; simp only [bind_run, ask_run, choose]
  exact or_iff (fun _ _ => step_iff (fun _ => failing_iff) fun _ _ => Iff.rfl) fun _ _ => docLine_iff fun _ _ => on_iff fun _ _ => offer_iff
/-- One module of the path -/
def walkStep (callback key onerror importer m : V) : M V := do
  if key = .none then call "call" [callback, .none, m, st ""] else
  fun w s => Else (method importer "find_spec" m w s) ["SyntaxError"] (fun _ s => (.ok .none, s)) fun spec s => (do
    let loader ← readP spec "loader"
    let b ← call "hasattr" [loader, st "get_source"]
    let t ← text m
    if b.truth = true then bySource callback key onerror loader m t else byLoad callback key onerror spec m t : M V) w s
/-- Its name for a key that is None; else it is passed over for a SyntaxError of find_spec, and its source or the module itself says what it is about. -/
def WalkStep (callback key onerror importer m : V) (w : World) (s : S) (y : R V) : Prop := (key = .none → y = w.ask "call" [callback, .none, m, .str []] s) ∧ (¬key = .none →
  Tried (Method importer "find_spec" m w s) ["SyntaxError"] y (fun _ s => y = (.ok .none, s)) fun spec s => ReadP spec "loader" w s y fun loader s => On (w.ask "hasattr" [loader, .str (cs "get_source")] s) y fun b s => IsText m s y fun t =>
    (b.truth = true → BySource callback key onerror loader m t w s y) ∧ (¬b.truth = true → ByLoad callback key onerror spec m t w s y))
theorem walkStep_iff {c k o i m w s y} : WalkStep c k o i m w s y ↔ y = walkStep c k o i m w s := by
  unfold walkStep WalkStep; simp only [bind_run, ite_run, ask_run]
  exact if_iff Iff.rfl (tried_iff (fun _ => method_iff) (fun _ _ => Iff.rfl) fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => if_iff bySource_iff byLoad_iff)
/-- The modules of the path, until self.quit is true -/
def walkAll (callback key onerror last : V) : List V → M V
  | [] => if last = .none then return .none else raiseV last
  | x :: l => do
    let (importer, m, _) ← triple x
    if (← getA (cs "self.quit") "ModuleScanner").truth = true then return .none else
    let _ ← walkStep callback key onerror importer m
    walkAll callback key onerror last l
def WalkAll (callback key onerror last : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => (last = .none → y = (.ok .none, s)) ∧ (¬last = .none → Raised last s y)
  | x :: l, s => IsTriple x s y fun importer m _ => Get s "self.quit" "ModuleScanner" y fun q => (q.truth = true → y = (.ok .none, s)) ∧ (¬q.truth = true → Step (WalkStep callback key onerror importer m w s) y fun _ s => WalkAll callback key onerror last w y l s)
theorem walkAll_iff {c k o last w y} : ∀ l s, WalkAll c k o last w y l s ↔ y = walkAll c k o last l w s
  | [], _ => by unfold WalkAll walkAll; rw [ite_run]; exact if_iff Iff.rfl raised_v
  | x :: l, s => by
    unfold WalkAll walkAll; simp only [bind_run, ite_run]
    exact isTriple_iff (k := fun x s => Then (getA (cs "self.quit") "ModuleScanner" w s) fun q s => if q.truth = true then (.ok .none, s) else Then (walkStep c k o x.1 x.2.1 w s) fun _ s => walkAll c k o last l w s)
      fun _ _ _ => get_iff fun _ => if_iff Iff.rfl (step_iff (fun _ => walkStep_iff) fun _ _ => walkAll_iff l _)
/-- `if key: key = key.lower()` -/
def lowKey (key : V) : M V := if key.truth = true then do return .str (← lowerM (← asText key "lower")) else return key
def LowKey (key : V) (s : S) (y : R V) (K : V → Prop) : Prop := (key.truth = true → AsText key "lower" s y fun t => Lower t s y fun u => K (.str u)) ∧ (¬key.truth = true → K key)
theorem lowKey_iff {v s w} {y : R V} {K} {k : V → S → R V} (h : ∀ t, K t ↔ y = k t s) : LowKey v s y K ↔ y = Then (lowKey v w s) k := by
  unfold lowKey LowKey; simp only [ite_run, bind_run, then_ite, then_assoc, pure_run, then_ok]
  exact if_iff (asText_iff fun _ => lower_iff fun _ => h _) (h _)
def scanRun (callback key completer onerror : V) : M V := do
  let key ← lowKey key
  puts [(cs "self.quit", .bool false)]
  let _ ← eachP (builtinStep callback key) (← listM (← modA "sys" "builtin_module_names"))
  let (l, last) ← pair (← call "pkgutil.walk_packages" [] [(cs "onerror", onerror)])
  let _ ← walkAll callback key onerror last (← listM l)
  if completer.truth = true then do let _ ← call "call" [completer]; return .none else return .none
def scanRunA (callback : V) (key completer onerror : Option V) : M V := scanRun callback (dflt key .none) (dflt completer .none) (dflt onerror .none)
/-- The word in small letters; quit is false; the modules of the interpreter, then those of the path, and at last the completer, also when the scan was made to quit. -/
def ScanRunAt (callback key completer onerror : V) (w : World) (s : S) (y : R V) : Prop := LowKey key s y fun key => ∀ s1, s1 = s.put [(cs "self.quit", .bool false)] → OfMod s1 "sys" "builtin_module_names" y fun v => IsList v s1 y fun names =>
  Step (Every (fun x s z => BuiltinStep callback key x w s z) · names s1) y fun _ s => On (w.ask "pkgutil.walk_packages" [] s [(cs "onerror", onerror)]) y fun p s => IsPair p s y fun l last => IsList l s y fun l =>
    Step (WalkAll callback key onerror last w · l s) y fun _ s => (completer.truth = true → On (w.ask "call" [completer] s) y fun _ s => y = (.ok .none, s)) ∧ (¬completer.truth = true → y = (.ok .none, s))
theorem scanRun_iff {c k d o w s y} : ScanRunAt c k d o w s y ↔ y = scanRun c k d o w s := by
  unfold scanRun ScanRunAt; simp only [bind_run, ite_run, ask_run, puts_run, then_ok, forall_eq]
  exact lowKey_iff fun _ => ofMod_iff fun _ => isList_iff fun _ => step_iff (fun _ => every_iff (f := builtinStep c _) (fun x _ _ => builtinStep_iff (x := x)) _ _) fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ =>
    step_iff (fun _ => walkAll_iff _ _) fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl

/-! ### apropos (:2275-2285) -/
/-- What the scanner calls: k gets the name and the description of a module that is found, and an error is passed over. -/
def foundStep (k : T → V → M V) (x : V) : M V := match x with
  | .cons (.meth c) (.cons _ (.cons n (.cons d .nil))) => if c = cs "callback" then do
      let t ← textOr n noItem
      let d ← (if d.truth = true then do return .str (cs "- " ++ (← textOr d concatX)) else return d : M V)
      k (packaged t) d else raise badShape
  | .cons (.meth c) (.cons _ .nil) => if c = cs "onerror" then return .none else raise badShape
  | _ => raise badShape
def Dashed (d : V) (s : S) (y : R V) (K : V → Prop) : Prop := (d.truth = true → TextOr d concatX s y fun t => K (.str (cs "- " ++ t))) ∧ (¬d.truth = true → K d)
def FoundStep (P : T → V → S → R V → Prop) (x : V) (s : S) (y : R V) : Prop := (∀ p n d, x = V.list [.meth (cs "callback"), p, n, d] → TextOr n noItem s y fun t => Dashed d s y fun d => ∀ u, Packaged t u → P u d s y) ∧
  (∀ n, x = V.list [.meth (cs "onerror"), n] → y = (.ok .none, s)) ∧ ((∀ p n d, x ≠ V.list [.meth (cs "callback"), p, n, d]) → (∀ n, x ≠ V.list [.meth (cs "onerror"), n]) → y = (.error badShape, s))
theorem foundStep_iff {P : T → V → S → R V → Prop} {f : T → V → M V} {x w s y} (h : ∀ t d s, P t d s y ↔ y = f t d w s) : FoundStep P x s y ↔ y = foundStep f x w s := by
  by_cases a : ∃ p n d, x = V.list [.meth (cs "callback"), p, n, d]
  · obtain ⟨p, n, d, rfl⟩ := a
    have k : (TextOr n noItem s y fun t => Dashed d s y fun d => ∀ u, Packaged t u → P u d s y) ↔ y = foundStep f (V.list [.meth (cs "callback"), p, n, d]) w s := by
      show _ ↔ y = (if cs "callback" = cs "callback" then _ else _ : M V) w s
      rw [if_pos rfl]; unfold Dashed; simp only [bind_run, ite_run, then_ite, then_assoc, pure_run, then_ok, the_iff fun _ => packaged_iff]
      exact textOr_iff fun _ => if_iff (textOr_iff fun _ => h _ _ _) (h _ _ _)
    exact ⟨fun q => k.1 (q.1 p n d rfl), fun q => ⟨fun _ _ _ e => (by cases e; exact k.2 q), fun _ e => (by cases e), fun e => absurd rfl (e p n d)⟩⟩
  · by_cases b : ∃ n, x = V.list [.meth (cs "onerror"), n]
    · obtain ⟨n, rfl⟩ := b
      exact ⟨fun q => q.2.1 n rfl, fun q => ⟨fun _ _ _ e => (by cases e), fun _ e => (by cases e; exact q), fun _ e => absurd rfl (e n)⟩⟩
    · have a : ∀ p n d, x ≠ V.list [.meth (cs "callback"), p, n, d] := fun p n d e => a ⟨p, n, d, e⟩
      have b : ∀ n, x ≠ V.list [.meth (cs "onerror"), n] := fun n e => b ⟨n, e⟩
      have e : foundStep f x = raise badShape := by
        unfold foundStep; split
        · split
          · rename_i c; subst c; exact absurd rfl (a _ _ _)
          · rfl
        · split
          · rename_i c; subst c; exact absurd rfl (b _)
          · rfl
        · rfl
      rw [e]
      exact ⟨fun q => q.2.2 a b, fun q => ⟨fun p n d e => absurd e (a p n d), fun n e => absurd e (b n), fun _ _ => q⟩⟩
def apropos (key : V) : M V := do
  let _ ← withM (← call "warnings.catch_warnings") fun _ => do
    let _ ← call "warnings.filterwarnings" [st "ignore"]
    let f ← readP (← call "ModuleScanner") "run"
    let (l, last) ← pair (← call "call" [f, .meth (cs "callback"), key] [(cs "onerror", .meth (cs "onerror"))])
    eachOf (foundStep fun t d => call "print" [.str t, d]) last (← listM l)
  return .none
/-- Inside of catch_warnings, with all warnings ignored, a scanner looks for the key; each module that it finds is printed with its description behind a dash. -/
def AproposAt (key : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.catch_warnings" [] s) y fun c s => Step (Within c (fun _ s z => On (w.ask "warnings.filterwarnings" [.str (cs "ignore")] s) z fun _ s =>
    On (w.ask "ModuleScanner" [] s) z fun m s => ReadP m "run" w s z fun f s => On (w.ask "call" [f, .meth (cs "callback"), key] s [(cs "onerror", .meth (cs "onerror"))]) z fun p s => IsPair p s z fun l last => IsList l s z fun l =>
      EachOf (FoundStep fun t d s z => z = w.ask "print" [.str t, d] s) last z l s) w s) y fun _ s => y = (.ok .none, s)
theorem apropos_iff {k w s y} : AproposAt k w s y ↔ y = apropos k w s := by
  unfold apropos; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => step_iff (fun _ => within_iff fun _ _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => eachOf_iff (f := foundStep fun t d => call "print" [.str t, d]) (fun x _ _ => foundStep_iff (x := x) fun _ _ _ => Iff.rfl) _ _) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
