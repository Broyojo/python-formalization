import PyLean.TextLibs.Mf.Base

/-! Lib/modulefinder.py: running a script, import_hook and the search for the parts of a dotted name, add_module, find_module, the bad modules and any_missing, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `self.msgin(level, t, ...)` and the like, by the name of the method: 4 "text" and the rest -/
def tell (o : V) (n : String) (i : Int) (t : String) (l : List V) : M Unit := do let _ ← meth o n (.int i :: st t :: l); return ()
def Tell {β : Type} (o : V) (n : String) (i : Int) (t : String) (l : List V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Meth o n (.int i :: .str (cs t) :: l) w s y fun _ s => K s
theorem tell_iff {β : Type} {o n i t l w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Tell o n i t l w s y K ↔ y = Then (tell o n i t l w s) k := by unfold Tell tell; rw [bind_run, then_then]; exact meth_iff fun _ _ => h _

/-! ### run_script, load_file (:159-170) -/
/-- `with io.open_code(p) as fp: self.load_module(name, fp, p, (ext, "rb", _PY_SOURCE))`; _PY_SOURCE is 1. -/
def loadOpen (o p name ext : V) : M V := do let f ← call "io.open_code" [p]; let _ ← within f (fun g => meth o "load_module" [name, g, p, V.list [ext, st "rb", .int 1]]); return .none
def LoadOpen (o p name ext : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "io.open_code" [p] s) y fun f s => Within f (fun g s r => Meth o "load_module" [name, g, p, V.list [ext, .str (cs "rb"), .int 1]] w s r fun v s => r = (.ok v, s)) w s y fun _ s => y = (.ok .none, s)
theorem loadOpen_iff {o p n x w s y} : LoadOpen o p n x w s y ↔ y = loadOpen o p n x w s := by unfold LoadOpen loadOpen; simp only [bind_run]; exact on_iff fun _ _ => within_iff (fun _ _ _ => meth_last) fun _ _ => Iff.rfl
/-- a is self and pathname. -/
def runScript (a : V × V) : M V := do tell a.1 "msg" 2 "run_script" [a.2]; loadOpen a.1 a.2 (st "__main__") (st "")
def RunScriptAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Tell a.1 "msg" 2 "run_script" [a.2] w s y fun s => LoadOpen a.1 a.2 (.str (cs "__main__")) (.str []) w s y
theorem runScript_iff {a w s y} : RunScriptAt a w s y ↔ y = runScript a w s := by unfold RunScriptAt runScript; simp only [bind_run]; exact tell_iff fun _ => loadOpen_iff
def loadFile (a : V × V) : M V := do let (_, n) ← unpackTwo (← call "os.path.split" [a.2]); let (n, x) ← unpackTwo (← call "os.path.splitext" [n]); loadOpen a.1 a.2 n x
def LoadFileAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.split" [a.2] s) y fun v s => UnpackTwo v w s y fun _ n s => On (w.ask "os.path.splitext" [n] s) y fun v s => UnpackTwo v w s y fun n x s => LoadOpen a.1 a.2 n x w s y
theorem loadFile_iff {a w s y} : LoadFileAt a w s y ↔ y = loadFile a w s := by unfold LoadFileAt loadFile; simp only [bind_run]; exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => on_iff fun _ _ => unpackTwo_iff fun _ _ _ => loadOpen_iff

/-! ### import_hook (:172-181) -/
structure HookArgs where
  caller : Option V := none
  fromlist : Option V := none
  level : Option V := none
/-- a is self and name. -/
def importHook (a : (V × V) × HookArgs) : M V := do
  let o := a.1.1; let c := dflt a.2.caller .none; let f := dflt a.2.fromlist .none; let l := dflt a.2.level (.int (-1))
  tell o "msg" 3 "import_hook" [a.1.2, c, f, l]
  let p ← methK o "determine_parent" [c] [(cs "level", l)]; let (q, t) ← unpackTwo (← meth o "find_head_package" [p, a.1.2]); let m ← meth o "load_tail" [q, t]
  if (← truthM f) = true then do if (← truthM (← readP m "__path__")) = true then do let _ ← meth o "ensure_fromlist" [m, f]; return .none else return .none
  else return q
def ImportHookAt (a : (V × V) × HookArgs) (w : World) (s : S) (y : R V) : Prop := ∀ c f l, Arg a.2.caller .none c → Arg a.2.fromlist .none f → Arg a.2.level (.int (-1)) l → Tell a.1.1 "msg" 3 "import_hook" [a.1.2, c, f, l] w s y fun s =>
  MethK a.1.1 "determine_parent" [c] [(cs "level", l)] w s y fun p s => Meth a.1.1 "find_head_package" [p, a.1.2] w s y fun v s => UnpackTwo v w s y fun q t s => Meth a.1.1 "load_tail" [q, t] w s y fun m s => Truth f w s y fun b s =>
    (b = true → ReadP m "__path__" w s y fun v s => Truth v w s y fun b s => (b = true → Meth a.1.1 "ensure_fromlist" [m, f] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → y = (.ok q, s))
theorem importHook_iff {a w s y} : ImportHookAt a w s y ↔ y = importHook a w s := by
  unfold ImportHookAt importHook
  refine Iff.trans ⟨fun h => h _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl), fun h c f l hc hf hl => by rw [arg_iff.1 hc, arg_iff.1 hf, arg_iff.1 hl]; exact h⟩ ?_
  simp only [bind_run, ite_run]
  exact tell_iff fun _ => methK_iff' fun _ _ => meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl

/-! ### find_head_package, load_tail (:218-258) -/
def importX (t : T) : X := builtinX "ImportError" [] (cs "No module named " ++ t)
/-- `"%s.%s" % (m.__name__, t)` -/
def under (m : V) (t : T) : M T := do let n ← strA (← readP m "__name__"); return n ++ (46 :: t)
def Under {β : Type} (m : V) (t : T) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP m "__name__" w s y fun v s => StrA v w s y fun n s => K (n ++ (46 :: t)) s
theorem under_iff {β : Type} {m t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Under m t w s y K ↔ y = Then (under m t w s) k := by unfold Under under; simp only [bind_run, then_then]; exact readP_iff fun _ _ => strA_iff fun _ _ => h _ _
/-- `v` in the place of a dotted name that is no text: an object is outside of the law. -/
def noName (v : V) : X := if (rawIn v).isSome = true then typeX (cs "a bytes-like object is required, not 'str'") else if plain v = true ∨ (fltOf v).isSome = true then typeX (cs "argument of type '" ++ (kindName v ++ cs "' is not a container or iterable")) else badShape
/-- What is before and behind the first '.' -/
def headOf (t : T) : T × T := if (46 : Nat) ∈ t then (t.takeWhile (· ≠ 46), (t.dropWhile (· ≠ 46)).drop 1) else (t, [])
/-- a is self, parent and name. -/
def findHead (a : V × V × V) : M V := do
  let o := a.1; let p := a.2.1
  tell o "msgin" 4 "find_head_package" [p, a.2.2]
  textOr a.2.2 (fun t => do
    let h := (headOf t).1; let found : V → M V := fun q => do let r := V.list [q, .str (headOf t).2]; tell o "msgout" 4 "find_head_package ->" [r]; return r
    let fail : T → M V := fun n => do tell o "msgout" 4 "raise ImportError: No module named" [.str n]; raise (importX n)
    let n ← (do if (← truthM p) = true then under p h else return h)
    let q ← meth o "import_module" [.str h, .str n, p]
    if (← truthM q) = true then found q else do
      if (← truthM p) = true then do let q ← meth o "import_module" [.str h, .str h, .none]; if (← truthM q) = true then found q else fail h
      else fail n) (raise (noName a.2.2))
def FindHeadAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Tell a.1 "msgin" 4 "find_head_package" [a.2.1, a.2.2] w s y fun s => TextOr a.2.2 (fun t => ∀ h u, (t = h ++ 46 :: u ∧ ¬(46 : Nat) ∈ h) ∨ (¬(46 : Nat) ∈ t ∧ h = t ∧ u = []) →
  let Found : V → S → Prop := fun q s => Tell a.1 "msgout" 4 "find_head_package ->" [V.list [q, .str u]] w s y fun s => y = (.ok (V.list [q, .str u]), s)
  let Fail : T → S → Prop := fun n s => Tell a.1 "msgout" 4 "raise ImportError: No module named" [.str n] w s y fun s => y = (.error (builtinX "ImportError" [] (cs "No module named " ++ n)), s)
  let Go : T → S → Prop := fun n s => Meth a.1 "import_module" [.str h, .str n, a.2.1] w s y fun q s => Truth q w s y fun b s => (b = true → Found q s) ∧ (¬b = true → Truth a.2.1 w s y fun b s =>
    (b = true → Meth a.1 "import_module" [.str h, .str h, .none] w s y fun q s => Truth q w s y fun b s => (b = true → Found q s) ∧ (¬b = true → Fail h s)) ∧ (¬b = true → Fail n s))
  Truth a.2.1 w s y fun b s => (b = true → Under a.2.1 h w s y Go) ∧ (¬b = true → Go h s)) (y = (.error (noName a.2.2), s))
theorem head_iff {t : T} {P : T → T → Prop} : (∀ h u, (t = h ++ 46 :: u ∧ ¬(46 : Nat) ∈ h) ∨ (¬(46 : Nat) ∈ t ∧ h = t ∧ u = []) → P h u) ↔ P (headOf t).1 (headOf t).2 := by
  have key : ∀ h u, ((t = h ++ 46 :: u ∧ ¬(46 : Nat) ∈ h) ∨ (¬(46 : Nat) ∈ t ∧ h = t ∧ u = [])) ↔ (h, u) = headOf t := by
    intro h u; unfold headOf; by_cases m : (46 : Nat) ∈ t
    · rw [if_pos m]
      constructor
      · rintro (⟨e, n⟩ | ⟨n, _⟩)
        · have := cut_unique (b := u) n; rw [← e] at this; rw [← this.1, ← this.2]
        · exact absurd m n
      · intro e; cases e; left; refine ⟨?_, fun q => by simpa using List.all_eq_true.1 (List.all_takeWhile (p := (· ≠ (46 : Nat))) (l := t)) _ q⟩
        clear P; induction t with
        | nil => cases m
        | cons c t ih =>
          by_cases q : c = 46
          · subst q; simp
          · have : (46 : Nat) ∈ t := by rcases List.mem_cons.1 m with r | r; exact absurd r.symm q; exact r
            rw [List.takeWhile_cons_of_pos (by simpa using q), List.dropWhile_cons_of_pos (by simpa using q), List.cons_append, ← ih this]
    · rw [if_neg m]
      constructor
      · rintro (⟨e, _⟩ | ⟨_, e, f⟩)
        · exact absurd (by rw [e]; simp) m
        · rw [e, f]
      · intro e; cases e; exact .inr ⟨m, rfl, rfl⟩
  exact ⟨fun g => g _ _ ((key _ _).2 rfl), fun g h u e => by have := (key h u).1 e; rw [← this] at g; exact g⟩
theorem findHead_iff {a w s y} : FindHeadAt a w s y ↔ y = findHead a w s := by
  unfold FindHeadAt findHead; dsimp only; rw [bind_run]; refine tell_iff fun s => textOr_iff (fun t => ?_) Iff.rfl
  rw [head_iff]; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have found : ∀ q s, (Tell a.1 "msgout" 4 "find_head_package ->" [V.list [q, .str (headOf t).2]] w s y fun s => y = (.ok (V.list [q, .str (headOf t).2]), s)) ↔ y = Then (tell a.1 "msgout" 4 "find_head_package ->" [V.list [q, .str (headOf t).2]] w s) fun _ s => (.ok (V.list [q, .str (headOf t).2]), s) := fun q s => tell_iff fun _ => Iff.rfl
  have fail : ∀ n s, (Tell a.1 "msgout" 4 "raise ImportError: No module named" [.str n] w s y fun s => y = (.error (builtinX "ImportError" [] (cs "No module named " ++ n)), s)) ↔ y = Then (tell a.1 "msgout" 4 "raise ImportError: No module named" [.str n] w s) fun _ s => (.error (importX n), s) := fun n s => tell_iff fun _ => Iff.rfl
  exact truth_iff fun _ _ => if_iff
    (under_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (found _ _) (truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (found _ _) (fail _ _)) (fail _ _)))
    (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (found _ _) (truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (found _ _) (fail _ _)) (fail _ _)))

/-- The parts of a tail, one after the other: nothing for the empty text, and nothing behind a '.' at its end -/
inductive PartsOf : T → List T → Prop
  | nil : PartsOf [] []
  | last (h : T) : h ≠ [] → ¬(46 : Nat) ∈ h → PartsOf h [h]
  | more (h r : T) (l : List T) : ¬(46 : Nat) ∈ h → PartsOf r l → PartsOf (h ++ 46 :: r) (h :: l)
def partsOf : T → List T
  | [] => []
  | c :: r => if c = 46 then [] :: partsOf r else if r = [] then [[c]] else match partsOf r with | h :: l => (c :: h) :: l | [] => [[c]]
theorem partsOf_dot {r : T} : partsOf (46 :: r) = [] :: partsOf r := by simp only [partsOf, if_true]
theorem partsOf_one {c : Nat} (q : ¬c = 46) : partsOf [c] = [[c]] := by simp only [partsOf, if_neg q, if_true]
theorem partsOf_cons {c : Nat} {r h : T} {l : List T} (q : ¬c = 46) (e : ¬r = []) (g : partsOf r = h :: l) : partsOf (c :: r) = (c :: h) :: l := by simp only [partsOf, if_neg q, if_neg e, g]
theorem partsOf_more {h r : T} (n : ¬(46 : Nat) ∈ h) : partsOf (h ++ 46 :: r) = h :: partsOf r := by
  induction h with
  | nil => exact partsOf_dot
  | cons c h ih => exact partsOf_cons (fun e => n (by rw [e]; simp)) (by simp) (ih fun m => n (List.mem_cons_of_mem _ m))
theorem partsOf_last {h : T} (e : h ≠ []) (n : ¬(46 : Nat) ∈ h) : partsOf h = [h] := by
  induction h with
  | nil => exact absurd rfl e
  | cons c h ih =>
    have q : ¬c = 46 := fun e => n (by rw [e]; simp)
    cases h with
    | nil => exact partsOf_one q
    | cons d h => exact partsOf_cons q (by simp) (ih (by simp) fun m => n (List.mem_cons_of_mem _ m))
theorem partsOf_push {c : Nat} (q : ¬c = 46) {u : T} {m : List T} (p : PartsOf u m) (e : u ≠ []) : ∃ h l, m = h :: l ∧ PartsOf (c :: u) ((c :: h) :: l) := by
  cases p with
  | nil => exact absurd rfl e
  | last h e n => exact ⟨_, _, rfl, .last _ (by simp) (by simp only [List.mem_cons, not_or]; exact ⟨fun e => q e.symm, n⟩)⟩
  | more h r l n p => exact ⟨_, _, rfl, .more (c :: h) r l (by simp only [List.mem_cons, not_or]; exact ⟨fun e => q e.symm, n⟩) p⟩
theorem partsOf_iff {t l} : PartsOf t l ↔ l = partsOf t := by
  constructor
  · intro h; induction h with
    | nil => rfl
    | last h e n => rw [partsOf_last e n]
    | more h r l n _ ih => rw [partsOf_more n, ih]
  · rintro rfl; induction t with
    | nil => exact .nil
    | cons c r ih =>
      by_cases q : c = 46
      · subst q; rw [partsOf_dot]; exact PartsOf.more [] r _ (by simp) ih
      · by_cases e : r = []
        · subst e; rw [partsOf_one q]; exact .last [c] (by simp) (by simp only [List.mem_singleton]; exact fun e => q e.symm)
        · obtain ⟨h, l, g, p⟩ := partsOf_push q ih e
          rw [partsOf_cons q e g]; exact p
def tailLoop (o : V) : V → List T → M V
  | m, [] => do tell o "msgout" 4 "load_tail ->" [m]; return m
  | m, h :: l => do
    let n ← under m h; let m ← meth o "import_module" [.str h, .str n, m]
    if (← truthM m) = true then tailLoop o m l else do tell o "msgout" 4 "raise ImportError: No module named" [.str n]; raise (importX n)
def TailLoop (o : V) (w : World) (y : R V) : V → List T → S → Prop
  | m, [], s => Tell o "msgout" 4 "load_tail ->" [m] w s y fun s => y = (.ok m, s)
  | m, h :: l, s => Under m h w s y fun n s => Meth o "import_module" [.str h, .str n, m] w s y fun m s => Truth m w s y fun b s => (b = true → TailLoop o w y m l s) ∧
    (¬b = true → Tell o "msgout" 4 "raise ImportError: No module named" [.str n] w s y fun s => y = (.error (builtinX "ImportError" [] (cs "No module named " ++ n)), s))
theorem tailLoop_iff {o w y} : ∀ {m l s}, TailLoop o w y m l s ↔ y = tailLoop o m l w s
  | _, [], _ => by unfold TailLoop tailLoop; simp only [bind_run]; exact tell_iff fun _ => Iff.rfl
  | _, _ :: _, _ => by unfold TailLoop tailLoop; simp only [bind_run, ite_run]; exact under_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff tailLoop_iff (tell_iff fun _ => Iff.rfl)
/-- A tail that is true and no text has no find; an object is outside of the law. -/
def noFind (v : V) : X := if (rawIn v).isSome = true then typeX (cs "argument should be integer or bytes-like object, not 'str'") else if ¬isObj v = true then builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'find'")) else badShape
/-- a is self, q and tail. -/
def loadTail (a : V × V × V) : M V := do
  tell a.1 "msgin" 4 "load_tail" [a.2.1, a.2.2]
  textOr a.2.2 (fun t => tailLoop a.1 a.2.1 (partsOf t)) (do if (← truthM a.2.2) = true then raise (noFind a.2.2) else tailLoop a.1 a.2.1 [])
def LoadTailAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Tell a.1 "msgin" 4 "load_tail" [a.2.1, a.2.2] w s y fun s => TextOr a.2.2 (fun t => ∀ l, PartsOf t l → TailLoop a.1 w y a.2.1 l s)
  (Truth a.2.2 w s y fun b s => (b = true → y = (.error (noFind a.2.2), s)) ∧ (¬b = true → TailLoop a.1 w y a.2.1 [] s))
theorem loadTail_iff {a w s y} : LoadTailAt a w s y ↔ y = loadTail a w s := by
  unfold LoadTailAt loadTail; rw [bind_run]; refine tell_iff fun _ => textOr_iff (fun t => ?_) ?_
  · rw [one_iff fun _ => partsOf_iff]; exact tailLoop_iff
  · simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff Iff.rfl tailLoop_iff

/-! ### _add_badmodule, add_module, find_module, any_missing (:363-369, 481-503, 539-545) -/
/-- a is self, name and caller. -/
def addBad (a : V × V × V) : M V := do
  (if (← inM a.2.1 (← readP a.1 "badmodules")) = true then return () else do let d ← readP a.1 "badmodules"; let _ ← itemSet d a.2.1 (← newM 0 noItems); return ())
  if (← truthM a.2.2) = true then do let d ← itemGet (← readP a.1 "badmodules") a.2.1; let k ← readP a.2.2 "__name__"; let _ ← itemSet d k (.int 1); return .none
  else do let d ← itemGet (← readP a.1 "badmodules") a.2.1; let _ ← itemSet d (st "-") (.int 1); return .none
def AddBadAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => Truth a.2.2 w s y fun b s => (b = true → ReadP a.1 "badmodules" w s y fun d s => ItemGet d a.2.1 w s y fun d s => ReadP a.2.2 "__name__" w s y fun k s => ItemSet d k (.int 1) w s y fun s => y = (.ok .none, s)) ∧
    (¬b = true → ReadP a.1 "badmodules" w s y fun d s => ItemGet d a.2.1 w s y fun d s => ItemSet d (.str (cs "-")) (.int 1) w s y fun s => y = (.ok .none, s))
  ReadP a.1 "badmodules" w s y fun d s => InAt a.2.1 d w s y fun b s => (b = true → Go s) ∧ (¬b = true → ReadP a.1 "badmodules" w s y fun d s => ItemSet d a.2.1 (newV s 0 (.dict .nil)) w s y Go)
theorem addBad_iff {a w s y} : AddBadAt a w s y ↔ y = addBad a w s := by
  unfold AddBadAt addBad; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, newM_run]
  refine readP_iff fun _ _ => in_iff fun _ _ => if_iff ?_ (readP_iff fun _ _ => itemSet_iff fun _ _ => ?_) <;>
    exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => itemGet_iff fun _ _ => readP_iff fun _ _ => itemSet_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => itemGet_iff fun _ _ => itemSet_iff fun _ _ => Iff.rfl)
/-- a is self and fqname. -/
def addModule (a : V × V) : M V := do if (← inM a.2 (← readP a.1 "modules")) = true then itemGet (← readP a.1 "modules") a.2 else do let m ← call "Module" [a.2]; let _ ← itemSet (← readP a.1 "modules") a.2 m; return m
def AddModuleAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "modules" w s y fun d s => InAt a.2 d w s y fun b s => (b = true → ReadP a.1 "modules" w s y fun d s => ItemGet d a.2 w s y fun m s => y = (.ok m, s)) ∧
  (¬b = true → On (w.ask "Module" [a.2] s) y fun m s => ReadP a.1 "modules" w s y fun d s => ItemSet d a.2 m w s y fun s => y = (.ok m, s))
theorem addModule_iff {a w s y} : AddModuleAt a w s y ↔ y = addModule a w s := by
  unfold AddModuleAt addModule; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (readP_iff fun _ _ => (itemGet_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (on_iff fun _ _ => readP_iff fun _ _ => itemSet_iff fun _ _ => Iff.rfl)
/-- The members of a list or a tuple, when they are None, numbers and texts, and for such an x also tuples, lists, dicts and bytes, and x is one of the first, bytes or a float -/
def flat (x v : V) : Option (List V) := if plain x = true ∨ (rawIn x).isSome = true ∨ (fltOf x).isSome = true then (match kdOf v with | .tup l | .lst l => if l.all (fun m => plain m || (plain x && !isObj m && (fltOf m).isNone)) = true then some l else none | _ => none) else none
/-- `x == m` for such an x and None, a number or a text m; a float and an int are compared exactly. -/
def eqC (x m : V) : Bool := match fltOf x, numOf m with | some f, some j => decide (Binary64.float_richcompare f (.int j) .eq = some true) | _, _ => sameV x m
def EqC (x m : V) : Prop := (∀ f j, fltOf x = some f → numOf m = some j → Binary64.float_richcompare f (.int j) .eq = some true) ∧ (fltOf x = none ∨ numOf m = none → Same x m)
theorem eqC_iff {x m} : EqC x m ↔ eqC x m = true := by
  unfold EqC eqC; cases fltOf x <;> cases numOf m <;> simp [same_v]
/-- `x in v`: in a list or a tuple of values it is found here; every other container is asked, as in inM. -/
def inC (x v : V) : M Bool := match flat x v with | some l => return l.any (eqC x) | none => inM x v
def InC {β : Type} (x v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ l, flat x v = some l → ((∃ m ∈ l, EqC x m) → K true s) ∧ (¬(∃ m ∈ l, EqC x m) → K false s)) ∧ (flat x v = none → InAt x v w s y K)
theorem inC_iff {β : Type} {x v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : InC x v w s y K ↔ y = Then (inC x v w s) k := by
  unfold InC inC; cases flat x v with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ (in_iff h)
  | some l =>
    have e : (∃ m ∈ l, EqC x m) ↔ l.any (eqC x) = true := by rw [List.any_eq_true]; exact ⟨fun ⟨m, a, b⟩ => ⟨m, a, eqC_iff.1 b⟩, fun ⟨m, a, b⟩ => ⟨m, a, eqC_iff.2 b⟩⟩
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    rw [e]; dsimp only; rw [pure_run, then_ok]; cases l.any (eqC x) with
    | true => exact ⟨fun g => (h _ _).1 (g.1 rfl), fun g => ⟨fun _ => (h _ _).2 g, fun q => absurd rfl q⟩⟩
    | false => exact ⟨fun g => (h _ _).1 (g.2 (by decide)), fun g => ⟨fun q => (by cases q), fun _ => (h _ _).2 g⟩⟩
/-- `raise ImportError(name)`; a name that is an object is outside of the law. -/
def nameX (v : V) : M V := if plain v = true ∨ (rawIn v).isSome = true then do let t ← strA v; raise (builtinX "ImportError" [] t) else match (fltOf v).bind Binary64.float_repr with | some t => raise (builtinX "ImportError" [] t) | none => raise badShape
/-- a is self, name, path and parent. -/
def findModule (a : V × V × V × Option V) : M V := do
  let o := a.1; let n := a.2.1; let p := dflt a.2.2.2 .none
  let rest : V → M V := fun full => do
    if (← inC full (← readP o "excludes")) = true then do tell o "msgout" 3 "find_module -> Excluded" [full]; nameX n
    else if a.2.2.1 = .none then do if (← inC n (← readP sysV "builtin_module_names")) = true then return V.list [.none, .none, V.list [st "", st "", .int 6]] else do let q ← readP o "path"; call "_find_module" [n, q]
    else call "_find_module" [n, a.2.2.1]
  if p = .none then rest n else do rest (← plusM "+" (← plusM "+" (← readP p "__name__") (st ".")) n)
def FindModuleAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2.2.2 .none p →
  let End : V → S → Prop := fun q s => On (w.ask "_find_module" [a.2.1, q] s) y fun v s => y = (.ok v, s)
  let Rest : V → S → Prop := fun full s => ReadP a.1 "excludes" w s y fun e s => InC full e w s y fun b s =>
    (b = true → Tell a.1 "msgout" 3 "find_module -> Excluded" [full] w s y fun s => (plain a.2.1 = true ∨ (rawIn a.2.1).isSome = true → StrA a.2.1 w s y fun t s => y = (.error (builtinX "ImportError" [] t), s)) ∧ (¬(plain a.2.1 = true ∨ (rawIn a.2.1).isSome = true) → (∀ x t, fltOf a.2.1 = some x → Binary64.float_repr x = some t → y = (.error (builtinX "ImportError" [] t), s)) ∧ ((¬∃ x t, fltOf a.2.1 = some x ∧ Binary64.float_repr x = some t) → y = (.error badShape, s)))) ∧
    (¬b = true → (a.2.2.1 = .none → ReadP (.meth (cs "sys")) "builtin_module_names" w s y fun l s => InC a.2.1 l w s y fun b s => (b = true → y = (.ok (V.list [.none, .none, V.list [.str [], .str [], .int 6]]), s)) ∧ (¬b = true → ReadP a.1 "path" w s y End)) ∧ (¬a.2.2.1 = .none → End a.2.2.1 s))
  (p = .none → Rest a.2.1 s) ∧ (¬p = .none → ReadP p "__name__" w s y fun v s => PlusAt "+" v (.str (cs ".")) w s y fun v s => PlusAt "+" v a.2.1 w s y Rest)
theorem flt_text {v : V} {w s} {y : R V} : ((∀ x t, fltOf v = some x → Binary64.float_repr x = some t → y = (.error (builtinX "ImportError" [] t), s)) ∧ ((¬∃ x t, fltOf v = some x ∧ Binary64.float_repr x = some t) → y = (.error badShape, s))) ↔
    y = (match (fltOf v).bind Binary64.float_repr with | some t => raise (builtinX "ImportError" [] t) | none => raise badShape : M V) w s := by
  cases p : fltOf v with
  | none => exact ⟨fun g => g.2 fun ⟨x, t, h, _⟩ => (by cases h), fun g => ⟨fun _ _ h => (by cases h), fun _ => g⟩⟩
  | some x =>
    simp only [Option.bind_some]
    cases q : Binary64.float_repr x with
    | none => exact ⟨fun g => g.2 fun ⟨x, t, h, k⟩ => (by cases h; rw [q] at k; cases k), fun g => ⟨fun _ _ h k => (by cases h; rw [q] at k; cases k), fun _ => g⟩⟩
    | some t => exact ⟨fun g => g.1 x t rfl q, fun g => ⟨fun _ _ h k => (by cases h; rw [q] at k; cases k; exact g), fun n => absurd ⟨x, t, rfl, q⟩ n⟩⟩
theorem findModule_iff {a w s y} : FindModuleAt a w s y ↔ y = findModule a w s := by
  unfold FindModuleAt findModule nameX; rw [arg_all]; dsimp only; rw [ite_run]; simp only [bind_run, ite_run]
  refine if_iff ?_ (readP_iff fun _ _ => plusAt_iff fun _ _ => plusAt_iff fun _ _ => ?_) <;>
    exact readP_iff fun _ _ => inC_iff fun _ _ => if_iff (tell_iff fun _ => if_iff (strA_iff fun _ _ => Iff.rfl) flt_text) (if_iff (readP_iff fun _ _ => inC_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => ask_end)) ask_end)
def anyMissing (o : V) : M V := do let (a, b) ← unpackTwo (← meth o "any_missing_maybe"); plusM "+" a b
def AnyMissingAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "any_missing_maybe" [] w s y fun v s => UnpackTwo v w s y fun a b s => PlusAt "+" a b w s y fun v s => y = (.ok v, s)
theorem anyMissing_iff {o w s y} : AnyMissingAt o w s y ↔ y = anyMissing o w s := by unfold AnyMissingAt anyMissing; simp only [bind_run]; exact meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => plus_end
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
