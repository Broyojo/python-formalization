import PyLean.TextLibs.Fc.Body

/-! What the functions of Lib/filecmp.py do, on every path. Each statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Fc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U O α : Type} (W : World U O)

/-- For each item of `o`, the step. -/
def ForAll (n : Nat) (R : Res U α) (o : O) (step : O → U → (U → Prop) → Prop) (s : U) (k : U → Prop) : Prop := Each W n R o (fun (_ : Unit) x s k => step x s (k ())) () s fun _ s => k s
theorem forAll_iff (n : Nat) (R : Res U α) (o : O) {step : O → U → (U → Prop) → Prop} {body : O → M U Unit} (h : ∀ x s k, step x s k ↔ Then (body x s) R fun _ s => k s) (s : U) (k : U → Prop) :
    ForAll W n R o step s k ↔ Then (loop W n o body s) R fun _ s => k s := by
  unfold ForAll loop; rw [then_bind]; exact each_iff W n R o (fun _ x s k => h x s (k ())) () s _

def ClearSteps (_ : Unit) (s : U) (R : Res U Unit) : Prop := Then (W.call "_cache.clear()" [] s) R fun _ s => Ret R () s
theorem clear_only : Only (ClearSteps W) fun _ => clearCache W := by intro a s R; rw [then_run]; unfold ClearSteps clearCache; steps [Ret]
/-- `s[i]` -/
def Item (R : Res U α) (o : O) (i : Int) (s : U) (k : O → U → Prop) : Prop := Then (W.call "_[_]" [o, W.int i] s) R k
/-- The signatures of both files are taken first. False if one is no regular file; True if `shallow` is true and they are the same; False if the sizes differ. Else the outcome in the
cache for the names and the signatures, if there is one; else the files are compared, the cache is cleared if it has more than 100 outcomes, and the outcome is put there. -/
def CmpSteps (a : O × O × Opt O) (s : U) (R : Res U O) : Prop :=
  let no (s : U) : Prop := Ret R (W.bool false) s
  let sign (f : O) (s : U) (k : O → U → Prop) : Prop := Then (W.call "os.stat(_)" [f] s) R fun x s => Then (W.call "_sig(_)" [x] s) R k
  sign a.1 s fun p s => sign a.2.1 s fun q s =>
    let search (s : U) : Prop := Item W R p 1 s fun x s => Item W R q 1 s fun y s => Then (W.test "_ != _" [x, y] s) R fun d s => if d = true then no s else
      Then (W.call "_cache.get(_)" [W.tup [a.1, a.2.1, p, q]] s) R fun old s => if W.isNone old = false then Ret R old s else Then (W.call "_do_cmp(_, _)" [a.1, a.2.1] s) R fun r s =>
        let put (s : U) : Prop := Then (W.call "_cache[_] = _" [W.tup [a.1, a.2.1, p, q], r] s) R fun _ s => Ret R r s
        Then (W.num "len(_cache)" [] s) R fun k s => if k > 100 then Then (W.call "clear_cache()" [] s) R fun _ s => put s else put s
    Item W R p 0 s fun x s => Then (W.test "_ != _" [x, W.int 32768] s) R fun d s => if d = true then no s else
    Item W R q 0 s fun x s => Then (W.test "_ != _" [x, W.int 32768] s) R fun d s => if d = true then no s else
      Then (W.truth (a.2.2.getD (W.bool true)) s) R fun t s => if t = true then Then (W.test "_ == _" [p, q] s) R fun e s => if e = true then Ret R (W.bool true) s else search s else search s
theorem cmp_only : Only (CmpSteps W) fun a => cmp W a.1 a.2.1 a.2.2 := by
  intro ⟨f, g, sh⟩ s R; rw [then_run]; unfold CmpSteps cmp irregular Item; dsimp only
  steps [Ret, Bool.false_eq_true, if_false, if_true]
  walk
def SigSteps (st : O) (s : U) (R : Res U O) : Prop := Then (W.attr "st_mode" st s) R fun m s => Then (W.call "stat.S_IFMT(_)" [m] s) R fun m s => Then (W.attr "st_size" st s) R fun z s =>
  Then (W.attr "st_mtime" st s) R fun t s => Ret R (W.tup [m, z, t]) s
theorem sig_only : Only (SigSteps W) (sig W) := by intro a s R; rw [then_run]; unfold SigSteps sig; steps [Ret]
/-- What is entered is left again, after a value and after an exception. A true answer of `__exit__` drops the exception, and the function gives None. -/
def With (R : Res U O) (m : O) (body : O → M U O) (s : U) (k : O → U → Prop) : Prop :=
  Then (W.call "_.__enter__()" [m] s) R fun f s => Tries (body f s) (fun v s => Then (W.call "_.__exit__()" [m] s) R fun _ s => k v s)
    fun e s => Then (W.call "_.__exit__(error)" [m] s) R fun t s => Then (W.truth t s) R fun t s => if t = true then k W.none s else Err R e s
theorem with_iff (R : Res U O) (m : O) (body : O → M U O) (s : U) (k : O → U → Prop) : With W R m body s k ↔ Then (withX W m body s) R k := by
  unfold With withX; rw [then_bind]
  refine then_congr fun f s => ?_
  rw [then_bind, then_try, tries_bind]
  refine tries_congr (fun v s => ?_) fun e s => ?_
  · rw [tries_pure]; steps []
  · steps []
/-- Blocks of 8192 bytes are read from both by turns: False at the first pair that differs, True at a pair of empty ones. -/
def BothSteps (n : Nat) (p q : O) (s : U) (R : Res U O) : Prop :=
  WhileThen R (fun (_ : Unit) s k => Then (W.call "_.read(_)" [p, W.int 8192] s) R fun a s => Then (W.call "_.read(_)" [q, W.int 8192] s) R fun b s =>
    Then (W.test "_ != _" [a, b] s) R fun d s => if d = true then k (.inr (W.bool false)) s else Then (W.truth a s) R fun t s => k (if t = true then .inl () else .inr (W.bool true)) s) (Ret R) n () s
theorem both_iff (n : Nat) (p q : O) (s : U) (R : Res U O) : BothSteps W n p q s R ↔ R = readBoth W n p q s := by
  rw [then_run]; unfold BothSteps readBoth
  refine (while_iff R (fun _ s k => ?_) _ n () s).symm
  steps []
  refine then_congr fun a s => then_congr fun b s => then_congr fun d s => ite_iff Iff.rfl (then_congr fun t s => ?_)
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
/-- The first file is opened and entered, then the second, and they are left in the other order. -/
def DoCmpSteps (n : Nat) (a : O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "open(_, _)" [a.1, W.str (cs "rb")] s) R fun m s => With W R m (fun p s => (do
    let m ← W.call "open(_, _)" [a.2, W.str (cs "rb")]
    withX W m fun q => readBoth W n p q : M U O) s) s (Ret R)
theorem doCmp_only (n : Nat) : Only (DoCmpSteps W n) fun a => doCmp W n a.1 a.2 := by
  intro a s R; rw [then_run]; unfold DoCmpSteps doCmp; rw [then_bind]; exact then_congr fun m s => with_iff W R m _ s _

structure InitArgs (O : Type) where
  self : O
  a : O
  b : O
  ignore : Opt O := none
  hide : Opt O := none
  shallow : Opt O := none
def InitSteps (a : InitArgs O) (s : U) (R : Res U Unit) : Prop :=
  Stores W a.self R [("left", a.a), ("right", a.b), ("hide", if W.isNone (a.hide.getD W.none) = true then W.lst [W.str (cs "."), W.str (cs "..")] else a.hide.getD W.none),
    ("ignore", if W.isNone (a.ignore.getD W.none) = true then W.lst (ignores.map W.str) else a.ignore.getD W.none), ("shallow", a.shallow.getD (W.bool true))] s (Ret R ())
theorem init_only : Only (InitSteps W) fun a => init W a.self a.a a.b a.ignore a.hide a.shallow := by
  intro a s R; rw [then_run]; unfold InitSteps init; simp only [Stores]; steps [Ret]
/-- `left_list` and then `right_list`: the names in the directory without those in `hide` and `ignore`; then both are sorted. -/
def Phase0Steps (x : O) (s : U) (R : Res U Unit) : Prop :=
  let side (a l : String) (s : U) (k : U → Prop) : Prop := Then (W.attr a x s) R fun d s => Then (W.call "os.listdir(_)" [d] s) R fun d s => Then (W.attr "hide" x s) R fun h s =>
    Then (W.attr "ignore" x s) R fun i s => Then (W.call "_ + _" [h, i] s) R fun j s => Then (W.call "_filter(_, _)" [d, j] s) R fun r s => Then (W.setattr l x r s) R fun _ s => k s
  let sort (l : String) (s : U) (k : U → Prop) : Prop := Then (W.attr l x s) R fun r s => Then (W.call "_.sort()" [r] s) R fun _ s => k s
  side "left" "left_list" s fun s => side "right" "right_list" s fun s => sort "left_list" s fun s => sort "right_list" s (Ret R ())
theorem phase0_only : Only (Phase0Steps W) (phase0 W) := by
  intro x s R; rw [then_run]; unfold Phase0Steps phase0 listSide; dsimp only
  have e1 : "left" ++ "_list" = "left_list" := by decide
  have e2 : "right" ++ "_list" = "right_list" := by decide
  rw [e1, e2]; steps [Ret]
def Join (R : Res U α) (d : O) (side : String) (x : O) (s : U) (k : O → U → Prop) : Prop := Then (W.attr side d s) R fun a s => Then (W.call "os.path.join(_, _)" [a, x] s) R k
theorem join_iff (R : Res U α) (d : O) (side : String) (x : O) (s : U) (k : O → U → Prop) : Join W R d side x s k ↔ Then (joined W d side x s) R k := by unfold Join joined; steps []
def Append (R : Res U α) (d : O) (name : String) (x : O) (s : U) (k : U → Prop) : Prop := Then (W.attr name d s) R fun l s => Then (W.call "_.append(_)" [l, x] s) R fun _ s => k s
theorem append_iff (R : Res U α) (d : O) (name : String) (x : O) (s : U) (k : U → Prop) : Append W R d name x s k ↔ Then (app W d name x s) R fun _ s => k s := by unfold Append app; steps []
def StatThen (R : Res U α) (p : O) (s : U) (k : Option O → U → Prop) : Prop :=
  Tries (W.call "os.stat(_)" [p] s) (fun a s => k (some a) s) fun e s => if W.isExc "OSError" e = true ∨ W.isExc "ValueError" e = true then k none s else Err R e s
theorem stat_iff (R : Res U α) (p : O) (s : U) (k : Option O → U → Prop) : StatThen W R p s k ↔ Then (statOf W p s) R k := by
  unfold StatThen statOf; rw [then_try, tries_bind]
  refine tries_congr (fun a s => (tries_pure _ _ _ _).symm) fun e s => ?_
  split <;> simp only [then_pure, Err]
/-- Both paths are asked for, also if the first has failed. A name goes to `common_funny` if one cannot be asked, the types differ, or it is neither directory nor regular file; else to
`common_dirs` or `common_files`. -/
def NameThen (R : Res U α) (d x : O) (s : U) (k : U → Prop) : Prop :=
  let to (l : String) (s : U) : Prop := Append W R d l x s k
  let type (a : O) (s : U) (k : O → U → Prop) : Prop := Then (W.attr "st_mode" a s) R fun m s => Then (W.call "stat.S_IFMT(_)" [m] s) R k
  Join W R d "left" x s fun p s => Join W R d "right" x s fun q s => StatThen W R p s fun a s => StatThen W R q s fun b s => match a, b with
    | some a, some b => type a s fun ta s => type b s fun tb s => Then (W.test "_ != _" [ta, tb] s) R fun ne s => if ne = true then to "common_funny" s else
        Then (W.test "stat.S_ISDIR(_)" [ta] s) R fun t s => if t = true then to "common_dirs" s else Then (W.test "stat.S_ISREG(_)" [ta] s) R fun t s => to (if t = true then "common_files" else "common_funny") s
    | _, _ => to "common_funny" s
theorem name_iff (R : Res U α) (d x : O) (s : U) (k : U → Prop) : NameThen W R d x s k ↔ Then (sortName W d x s) R fun _ s => k s := by
  unfold NameThen sortName; dsimp only
  simp only [join_iff, append_iff, stat_iff]
  steps []
  refine then_congr fun p s => then_congr fun q s => then_congr fun a s => then_congr fun b s => ?_
  cases a <;> cases b <;> steps []
  walk
def Phase2Steps (n : Nat) (d : O) (s : U) (R : Res U Unit) : Prop :=
  Stores W d R [("common_dirs", W.lst []), ("common_files", W.lst []), ("common_funny", W.lst [])] s fun s => Then (W.attr "common" d s) R fun l s => ForAll W n R l (NameThen W R d) s (Ret R ())
theorem phase2_only (n : Nat) : Only (Phase2Steps W n) (phase2 W n) := by
  intro d s R; rw [then_run]; unfold Phase2Steps phase2; simp only [Stores]
  simp only [fun o s k => forAll_iff W n R o (name_iff W R d) s k]; steps [Ret]
def Phase3Steps (d : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.attr "left" d s) R fun l s => Then (W.attr "right" d s) R fun r s => Then (W.attr "common_files" d s) R fun c s => Then (W.attr "shallow" d s) R fun h s =>
    Then (W.call "cmpfiles(_, _, _, _)" [l, r, c, h] s) R fun x s => Then (W.triple x s) R fun t s => Stores W d R [("same_files", t.1), ("diff_files", t.2.1), ("funny_files", t.2.2)] s (Ret R ())
theorem phase3_only : Only (Phase3Steps W) (phase3 W) := by intro d s R; rw [then_run]; unfold Phase3Steps phase3; simp only [Stores]; steps [Ret]
/-- `subdirs` is a new dict with an object of the same class for each common directory, with the same `ignore`, `hide` and `shallow`. -/
def Phase4Steps (n : Nat) (d : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "{}" [] s) R fun e s => Then (W.setattr "subdirs" d e s) R fun _ s => Then (W.attr "common_dirs" d s) R fun l s => ForAll W n R l (fun x s k =>
    Join W R d "left" x s fun a s => Join W R d "right" x s fun b s => Then (W.attr "ignore" d s) R fun i s => Then (W.attr "hide" d s) R fun h s => Then (W.attr "shallow" d s) R fun w s =>
      Then (W.call "_.__class__(_, _, _, _, shallow=_)" [d, a, b, i, h, w] s) R fun v s => Then (W.attr "subdirs" d s) R fun m s => Then (W.call "_[_] = _" [m, x, v] s) R fun _ s => k s) s (Ret R ())
theorem phase4_only (n : Nat) : Only (Phase4Steps W n) (phase4 W n) := by
  intro d s R; rw [then_run]; unfold Phase4Steps phase4
  steps [Ret]
  refine then_congr fun e s => then_congr fun _ s => then_congr fun l s => forAll_iff W n R l (fun x s k => ?_) s _
  steps [join_iff]
/-- A step for each value of `subdirs`. -/
def SubsThen (n : Nat) (R : Res U α) (d : O) (step : O → U → (U → Prop) → Prop) (s : U) (k : U → Prop) : Prop :=
  Then (W.attr "subdirs" d s) R fun m s => Then (W.call "_.values()" [m] s) R fun v s => ForAll W n R v step s k
def ClosureSteps (n : Nat) (d : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "_.phase4()" [d] s) R fun _ s => SubsThen W n R d (fun x s k => Then (W.call "_.phase4_closure()" [x] s) R fun _ s => k s) s (Ret R ())
theorem closure_only (n : Nat) : Only (ClosureSteps W n) (phase4Closure W n) := by
  intro d s R; rw [then_run]; unfold ClosureSteps phase4Closure SubsThen subs
  steps [Ret]
  exact then_congr fun e s => then_congr fun _ s => then_congr fun l s => forAll_iff W n R l (fun x s k => by steps []) s _
def ReportSteps (d : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.attr "left" d s) R fun l s => Then (W.attr "right" d s) R fun r s => Then (W.call "print(_, _, _)" [W.str (cs "diff"), l, r] s) R fun _ s =>
    Every (fun (_ : Unit) p s k => Then (W.attr p.1 d s) R fun l s => Then (W.truth l s) R fun t s => if t = false then k () s else Then (W.attr p.1 d s) R fun l s => Then (W.call "_.sort()" [l] s) R fun _ s =>
      match p.2.1 with
      | some side => Then (W.attr side d s) R fun x s => Then (W.attr p.1 d s) R fun l s => Then (W.call "print(_, _, _, _)" [W.str (cs p.2.2), x, W.str (cs ":"), l] s) R fun _ s => k () s
      | none => Then (W.attr p.1 d s) R fun l s => Then (W.call "print(_, _)" [W.str (cs p.2.2), l] s) R fun _ s => k () s) sections () s (Ret R)
theorem report_only : Only (ReportSteps W) (report W) := by
  intro d s R; rw [then_run]; unfold ReportSteps report
  steps [Ret]
  refine then_congr fun l s => then_congr fun r s => then_congr fun _ s => every_iff R (fun _ p s k => ?_) sections () s _
  obtain ⟨a, side, t⟩ := p
  unfold section_
  cases side <;> steps [] <;> walk
def PartsSteps (n : Nat) (method : String) (d : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "_.report()" [d] s) R fun _ s => SubsThen W n R d (fun x s k => Then (W.call "print()" [] s) R fun _ s => Then (W.call method [x] s) R fun _ s => k s) s (Ret R ())
theorem parts_only (n : Nat) (method : String) : Only (PartsSteps W n method) (reportSubs W n method) := by
  intro d s R; rw [then_run]; unfold PartsSteps reportSubs SubsThen subs
  steps [Ret]
  exact then_congr fun e s => then_congr fun _ s => then_congr fun l s => forAll_iff W n R l (fun x s k => by steps []) s _
/-- The phase that computes the attribute is run, and then the attribute is read again; AttributeError with the name for another name. -/
def GetSteps (a : O × String) (s : U) (R : Res U O) : Prop :=
  let run (p : String) : Prop := Then (W.call p [a.1] s) R fun _ s => R = W.attr a.2 a.1 s
  (a.2 = "subdirs" → run "dircmp.phase4(_)") ∧ (a.2 ∈ ["same_files", "diff_files", "funny_files"] → run "dircmp.phase3(_)") ∧
  (a.2 ∈ ["common_dirs", "common_files", "common_funny"] → run "dircmp.phase2(_)") ∧ (a.2 ∈ ["common", "left_only", "right_only"] → run "dircmp.phase1(_)") ∧
  (a.2 ∈ ["left_list", "right_list"] → run "dircmp.phase0(_)") ∧
  (a.2 ∉ ["subdirs", "same_files", "diff_files", "funny_files", "common_dirs", "common_files", "common_funny", "common", "left_only", "right_only", "left_list", "right_list"] → Err R (.named "AttributeError" a.2) s)
theorem get_only : Only (GetSteps W) fun a => getAttr W a.1 a.2 := by
  intro ⟨d, name⟩ s R; unfold GetSteps getAttr; dsimp only
  by_cases h : name ∈ ["subdirs", "same_files", "diff_files", "funny_files", "common_dirs", "common_files", "common_funny", "common", "left_only", "right_only", "left_list", "right_list"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [methodmap, List.lookup]
        rw [then_run, then_bind]
        exact then_congr fun _ s => then_run
  · have : methodmap.lookup name = none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
      simp only [methodmap, List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h4, beq_eq_false_iff_ne.2 h5, beq_eq_false_iff_ne.2 h6, beq_eq_false_iff_ne.2 h7,
        beq_eq_false_iff_ne.2 h8, beq_eq_false_iff_ne.2 h9, beq_eq_false_iff_ne.2 h10, beq_eq_false_iff_ne.2 h11, beq_eq_false_iff_ne.2 h12]
    rw [this]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    simp [h, Err, raise]
/-- Each name goes to the first, second or third list, as `_cmp` gives 0, 1 or 2 for the paths; -1, -2 and -3 count from the end, and another number is an IndexError. -/
def CmpfilesSteps (n : Nat) (a : O × O × O × Opt O) (s : U) (R : Res U O) : Prop :=
  Each W n R a.2.2.1 (fun (l : List O × List O × List O) x s k => Then (W.call "os.path.join(_, _)" [a.1, x] s) R fun p s => Then (W.call "os.path.join(_, _)" [a.2.1, x] s) R fun q s =>
    Then (W.num "_cmp(_, _, _)" [p, q, a.2.2.2.getD (W.bool true)] s) R fun i s => match putAt l i x with | some l => k l s | none => Err R (.indexError "tuple index out of range") s) ([], [], []) s
    fun l s => Ret R (W.tup [W.lst l.1, W.lst l.2.1, W.lst l.2.2]) s
theorem cmpfiles_only (n : Nat) : Only (CmpfilesSteps W n) fun a => cmpfiles W n a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨a, b, c, sh⟩ s R; rw [then_run]; unfold CmpfilesSteps cmpfiles; dsimp only
  steps [Ret]
  refine (each_iff W n R c (fun l x s k => ?_) _ s _)
  steps []
  refine then_congr fun p s => then_congr fun q s => then_congr fun i s => ?_
  cases putAt l i x <;> simp only [then_pure, then_raise, Err]
/-- False for a true outcome of `cmp`, True for a false one; 2 after an OSError or ValueError of any step. -/
def Cmp_Steps (a : O × O × O) (s : U) (R : Res U O) : Prop :=
  let bad (e : PyExc) (s : U) : Prop := if W.isExc "OSError" e = true ∨ W.isExc "ValueError" e = true then Ret R (W.int 2) s else Err R e s
  Tries (W.call "cmp(_, _, _)" [a.1, a.2.1, a.2.2] s) (fun x s => Tries (W.call "abs(_)" [x] s) (fun x s => Tries (W.truth x s) (fun t s => Ret R (W.bool !t) s) bad) bad) bad
theorem cmp__only : Only (Cmp_Steps W) fun a => cmp_ W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold Cmp_Steps cmp_; dsimp only
  rw [then_try, tries_bind]
  refine tries_congr (fun x s => ?_) (fun e s => by split <;> simp only [then_pure, Err, Ret])
  rw [tries_bind]; refine tries_congr (fun x s => ?_) (fun e s => by split <;> simp only [then_pure, Err, Ret])
  rw [tries_bind]; exact tries_congr (fun x s => by rw [tries_pure, Ret]) (fun e s => by split <;> simp only [then_pure, Err, Ret])
/-- The items that are not in `skip`, in their order. -/
def FilterSteps (n : Nat) (a : O × O) (s : U) (R : Res U O) : Prop :=
  Each W n R a.1 (fun r x s k => Then (W.test "_ in _" [x, a.2] s) R fun t s => k (if t = true then r else r ++ [x]) s) [] s fun r s => Ret R (W.lst r) s
theorem filter_only (n : Nat) : Only (FilterSteps W n) fun a => filter_ W n a.1 a.2 := by
  intro ⟨a, b⟩ s R; rw [then_run]; unfold FilterSteps filter_; dsimp only
  steps [Ret]
  exact each_iff W n R a (fun l x s k => by steps []) _ s _
def DemoSteps (_ : Unit) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "sys.argv[1:]" [] s) R fun v s => Then (W.call "getopt.getopt(_, _)" [v, W.str (cs "r")] s) R fun p s => Then (W.pair p s) R fun p s => Then (W.num "len(_)" [p.2] s) R fun k s =>
    if k ≠ 2 then Err R (.named "GetoptError" "need exactly two args") s else Item W R p.2 0 s fun a s => Item W R p.2 1 s fun b s => Then (W.call "dircmp(_, _)" [a, b] s) R fun d s =>
      Then (W.test "_ in _" [W.tup [W.str (cs "-r"), W.str []], p.1] s) R fun r s => Then (W.call (if r = true then "_.report_full_closure()" else "_.report()") [d] s) R fun _ s => Ret R () s
theorem demo_only : Only (DemoSteps W) fun _ => demo W := by
  intro a s R; rw [then_run]; unfold DemoSteps demo Item; steps [Ret, Err]
end

/-! ### `phase1` -/

section
variable {κ β : Type} [DecidableEq κ]

/-- The different items of a list, in the order in which they first occur -/
def firsts : List κ → List κ
  | [] => []
  | x :: r => x :: (firsts r).filter fun y => y ≠ x
/-- The dict for a list: its keys are the different values of `norm`, in the order in which they first occur, and the value of a key is the last name with it. -/
def DictOf (norm : β → κ) (l : List β) (d : List (κ × β)) : Prop :=
  d.map (·.1) = firsts (l.map norm) ∧ (∀ k v, (k, v) ∈ d ↔ ∃ a b, l = a ++ v :: b ∧ norm v = k ∧ ∀ x ∈ b, norm x ≠ k)
theorem dict_keys (norm : β → κ) : ∀ (l : List β) (d : List (κ × β)), (l.foldl (fun d x => if d.any (·.1 == norm x) = true then d.map (fun p => if p.1 = norm x then (p.1, x) else p) else d ++ [(norm x, x)]) d).map (·.1) =
    d.map (·.1) ++ (firsts (l.map norm)).filter fun y => y ∉ d.map (·.1)
  | [], d => by simp [firsts]
  | x :: l, d => by
    rw [List.foldl_cons, dict_keys norm l, List.map_cons, firsts]
    by_cases hx : d.any (·.1 == norm x) = true
    · have e : (d.map fun p => if p.1 = norm x then (p.1, x) else p).map (·.1) = d.map (·.1) := by
        rw [List.map_map]; exact List.map_congr_left fun p _ => by by_cases h : p.1 = norm x <;> simp [h]
      have hm : norm x ∈ d.map (·.1) := by
        simp only [List.any_eq_true, beq_iff_eq] at hx; obtain ⟨p, hp, e⟩ := hx; exact List.mem_map.2 ⟨p, hp, e⟩
      rw [if_pos hx, e, List.filter_cons_of_neg (by simpa using hm), List.filter_filter]
      congr 1
      refine List.filter_congr fun y _ => ?_
      by_cases hy : y = norm x
      · subst hy; simp only [hm, not_true, decide_false, Bool.false_and]
      · simp only [ne_eq, hy, not_false_eq_true, decide_true, Bool.and_true]
    · have hm : norm x ∉ d.map (·.1) := fun h => hx (by
        obtain ⟨p, hp, e⟩ := List.mem_map.1 h; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨p, hp, e⟩)
      rw [if_neg hx, List.filter_cons_of_pos (by simpa using hm), List.filter_filter, List.map_append, List.append_assoc]
      congr 1
      rw [List.map_singleton, List.singleton_append]
      congr 1
      refine List.filter_congr fun y _ => ?_
      simp only [List.mem_append, List.mem_singleton, not_or, Bool.decide_and, ne_eq]
def DictSome (norm : β → κ) (l : List β) (d : List (κ × β)) : Prop :=
  (d.map (·.1)).Nodup ∧ (∀ k v, (k, v) ∈ d ↔ ∃ a b, l = a ++ v :: b ∧ norm v = k ∧ ∀ x ∈ b, norm x ≠ k)
theorem dict_some (norm : β → κ) (l : List β) : DictSome norm l (toDict norm l) := by
  suffices h : ∀ (l pre : List β) (d : List (κ × β)), DictSome norm pre d → DictSome norm (pre ++ l) (l.foldl (fun d x => if d.any (·.1 == norm x) = true then d.map (fun p => if p.1 = norm x then (p.1, x) else p) else d ++ [(norm x, x)]) d) by
    have := h l [] [] ⟨by simp, by simp⟩
    simpa [toDict] using this
  intro l
  induction l with
  | nil => intro pre d h; simpa using h
  | cons x l ih =>
    intro pre d h
    rw [List.foldl_cons, show pre ++ x :: l = (pre ++ [x]) ++ l by simp]
    apply ih
    have key : ∀ k v, (∃ a b, pre ++ [x] = a ++ v :: b ∧ norm v = k ∧ ∀ y ∈ b, norm y ≠ k) ↔ (norm x = k ∧ v = x) ∨ (norm x ≠ k ∧ (k, v) ∈ d) := by
      intro k v
      rw [h.2 k v]
      constructor
      · rintro ⟨a, b, e, hv, hb⟩
        rcases List.eq_nil_or_concat b with rfl | ⟨b, y, rfl⟩
        · have := List.append_inj' e rfl; simp at this; exact .inl ⟨this.2 ▸ hv, this.2.symm⟩
        · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
          have := List.append_inj' e rfl; simp at this
          obtain ⟨e1, rfl⟩ := this
          exact .inr ⟨hb x (by simp), a, b, e1, hv, fun y hy => hb y (by simp [hy])⟩
      · rintro (⟨hk, rfl⟩ | ⟨hk, a, b, e, hv, hb⟩)
        · exact ⟨pre, [], rfl, hk, by simp⟩
        · exact ⟨a, b ++ [x], by simp [e], hv, fun y hy => by rcases List.mem_append.1 hy with hy | hy; · exact hb y hy
                                                              · simp at hy; subst hy; exact hk⟩
    by_cases hx : d.any (·.1 == norm x) = true
    · rw [if_pos hx]
      have e : (d.map fun p => if p.1 = norm x then (p.1, x) else p).map (·.1) = d.map (·.1) := by
        rw [List.map_map]; exact List.map_congr_left fun p _ => by by_cases h : p.1 = norm x <;> simp [h]
      refine ⟨by rw [e]; exact h.1, fun k v => ?_⟩
      rw [key]
      simp only [List.any_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨k0, v0⟩, hp, rfl⟩ := hx
      simp only [List.mem_map]
      constructor
      · rintro ⟨⟨k1, v1⟩, h1, h2⟩
        by_cases hk : k1 = norm x
        · simp [hk] at h2; exact .inl ⟨h2.1, h2.2.symm⟩
        · simp [hk] at h2; obtain ⟨rfl, rfl⟩ := h2; exact .inr ⟨fun h => hk h.symm, h1⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hk, h1⟩)
        · exact ⟨_, hp, by simp⟩
        · exact ⟨_, h1, by rw [if_neg fun h : k = norm x => hk h.symm]⟩
    · rw [if_neg hx]
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hx
      refine ⟨?_, fun k v => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨h.1, by simp, fun a ha b hb => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        simp at hb; subst hb; exact hx p hp
      · rw [key]
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (h1 | ⟨rfl, rfl⟩)
          · exact .inr ⟨fun h => hx _ h1 h.symm, h1⟩
          · exact .inl ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨_, h1⟩)
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl h1
/-- With the dicts for both lists: the items of the left one whose key the right one has, those whose key it has not, and those of the right one whose key the left one has not. -/
def SplitOf (norm : β → κ) (l r : List β) (t : List β × List β × List β) : Prop := ∃ a b, DictOf norm l a ∧ DictOf norm r b ∧
  t = ((a.filter fun p => p.1 ∈ b.map (·.1)).map (·.2), (a.filter fun p => p.1 ∉ b.map (·.1)).map (·.2), (b.filter fun p => p.1 ∉ a.map (·.1)).map (·.2))
theorem dict_ok (norm : β → κ) (l : List β) : DictOf norm l (toDict norm l) := ⟨by
  unfold toDict; rw [dict_keys, List.map_nil, List.nil_append]; exact List.filter_eq_self.2 (by simp), (dict_some norm l).2⟩
/-- There is only one such dict. -/
theorem dict_unique (norm : β → κ) (l : List β) {d d' : List (κ × β)} (h : DictOf norm l d) (h' : DictOf norm l d') : d = d' := by
  have hv : ∀ k v v', (k, v) ∈ d → (k, v') ∈ d' → v = v' := by
    intro k v v' m m'
    obtain ⟨a, b, e, hk, hb⟩ := (h.2 k v).1 m
    obtain ⟨a', b', e', hk', hb'⟩ := (h'.2 k v').1 m'
    rw [e] at e'
    rcases List.append_eq_append_iff.1 e' with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil => simp at h2; exact h2.1
      | cons y c => simp at h2; exact absurd hk' (hb v' (by rw [h2.2]; simp))
    · cases c with
      | nil => simp at h2; exact h2.1.symm
      | cons y c => simp at h2; exact absurd hk (hb' v (by rw [h2.2]; simp))
  have he : d.map (·.1) = d'.map (·.1) := h.1.trans h'.1.symm
  clear h h'
  induction d generalizing d' with
  | nil => cases d' with | nil => rfl | cons p d' => simp at he
  | cons p d ih => cases d' with
    | nil => simp at he
    | cons p' d' =>
      obtain ⟨k, v⟩ := p; obtain ⟨k', v'⟩ := p'
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [hv k v v' (by simp) (by simp), ih (fun k v v' m m' => hv k v v' (by simp [m]) (by simp [m'])) he]
theorem dict_nodup (norm : β → κ) : ∀ (l : List β), (l.map norm).Nodup → toDict norm l = l.map fun x => (norm x, x) := by
  intro l
  suffices h : ∀ (l pre : List β), ((pre ++ l).map norm).Nodup → l.foldl (fun d x => if d.any (·.1 == norm x) = true then d.map (fun p => if p.1 = norm x then (p.1, x) else p) else d ++ [(norm x, x)])
      (pre.map fun x => (norm x, x)) = (pre ++ l).map fun x => (norm x, x) from h l []
  intro l
  induction l with
  | nil => intro pre _; simp
  | cons x l ih =>
    intro pre h
    have hx : (pre.map fun x => (norm x, x)).any (·.1 == norm x) = false := by
      rw [Bool.eq_false_iff]; intro hh
      simp only [List.any_eq_true, List.mem_map, beq_iff_eq] at hh
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hh
      rw [List.map_append, List.nodup_append] at h
      exact h.2.2 (norm y) (List.mem_map.2 ⟨y, hy, rfl⟩) (norm x) (by simp) e
    rw [List.foldl_cons, if_neg (by rw [hx]; decide)]
    have := ih (pre ++ [x]) (by simpa using h)
    simpa using this
theorem split_iff (norm : β → κ) (l r : List β) (t) : SplitOf norm l r t ↔ t = split1 norm l r := by
  have hm : ∀ (l : List (κ × β)) k, l.any (·.1 == k) = decide (k ∈ l.map (·.1)) := by
    intro l k; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [dict_unique norm l ha (dict_ok norm l), dict_unique norm r hb (dict_ok norm r)]
    simp only [split1, hm, decide_not]
  · rintro rfl
    exact ⟨_, _, dict_ok norm l, dict_ok norm r, by simp only [split1, hm, decide_not]⟩
/-- If the keys tell all items of a list apart, as for the names in a directory with the identity of posix, there is no need for dicts. -/
theorem split_plain (norm : β → κ) (l r : List β) (h1 : (l.map norm).Nodup) (h2 : (r.map norm).Nodup) :
    split1 norm l r = (l.filter fun x => norm x ∈ r.map norm, l.filter fun x => norm x ∉ r.map norm, r.filter fun x => norm x ∉ l.map norm) := by
  unfold split1
  dsimp only
  rw [dict_nodup norm l h1, dict_nodup norm r h2]
  have hm : ∀ (l : List β) k, (l.map fun x => (norm x, x)).any (·.1 == k) = decide (k ∈ l.map norm) := by
    intro l k; rw [Bool.eq_iff_iff]; simp only [List.any_map, List.any_eq_true, Function.comp_apply, beq_iff_eq, decide_eq_true_eq, List.mem_map]
  simp only [hm, List.filter_map, List.map_map]
  simp only [Function.comp_def, List.map_id', decide_not]
end

section
variable {U O α : Type} (W : World U O)

/-- The attribute is read and iterated twice. From the first iterator comes a name, of which `normcase` gives the key, and from the second the name that the key stands for; the first
iterator that ends, ends it. -/
def PairsThen (n : Nat) (R : Res U α) (d : O) (name : String) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  Then (W.attr name d s) R fun x s => Then (W.call "iter(_)" [x] s) R fun i s => Then (W.attr name d s) R fun x s => Then (W.call "iter(_)" [x] s) R fun j s =>
    WhileThen R (fun l s k => Then (W.next i s) R fun x s => match x with
      | none => k (.inr l) s
      | some x => Then (W.call "os.path.normcase(_)" [x] s) R fun c s => Then (W.next j s) R fun y s => match y with
        | none => k (.inr l) s
        | some y => k (.inl (l ++ [(c, y)])) s) k n [] s
theorem pairs_iff (n : Nat) (R : Res U α) (d : O) (name : String) (s : U) (k : List (O × O) → U → Prop) : PairsThen W n R d name s k ↔ Then (pairs W n d name s) R k := by
  unfold PairsThen pairs
  steps []
  refine then_congr fun x s => then_congr fun i s => then_congr fun x s => then_congr fun j s => (while_iff R (fun l s k => ?_) k n [] s).symm
  steps []
  refine then_congr fun x s => ?_
  cases x with
  | none => steps []
  | some x =>
    steps []
    refine then_congr fun x s => then_congr fun y s => ?_
    cases y <;> steps []
def Phase1Steps (n : Nat) (d : O) (s : U) (R : Res U Unit) : Prop :=
  let _ := eqO W
  PairsThen W n R d "left_list" s fun l s => PairsThen W n R d "right_list" s fun r s => ∃ c a b, SplitOf (·.1) l r (c, a, b) ∧
    Stores W d R [("common", W.lst (c.map (·.2))), ("left_only", W.lst (a.map (·.2))), ("right_only", W.lst (b.map (·.2)))] s (Ret R ())
theorem phase1_only (n : Nat) : Only (Phase1Steps W n) (phase1 W n) := by
  intro d s R; rw [then_run]; unfold Phase1Steps phase1; dsimp only
  let _ := eqO W
  simp only [pairs_iff]
  steps [Ret]
  refine then_congr fun l s => then_congr fun r s => ?_
  constructor
  · rintro ⟨c, a, b, h, h'⟩
    rw [split_iff] at h
    rw [← h]; exact h'
  · intro h
    exact ⟨_, _, _, (split_iff _ _ _ _).2 rfl, h⟩
/-- Attributes with all names apart, from two lists whose iterators give their items: the three lists are made of the lists themselves. -/
def Phase1Law : Prop := ∀ (κ β : Type) [DecidableEq κ] (norm : β → κ) (l r : List β), (l.map norm).Nodup → (r.map norm).Nodup →
  ∀ t, SplitOf norm l r t ↔ t = (l.filter fun x => norm x ∈ r.map norm, l.filter fun x => norm x ∉ r.map norm, r.filter fun x => norm x ∉ l.map norm)
theorem phase1_law : Phase1Law := fun _ _ _ norm l r h1 h2 t => by rw [split_iff, split_plain norm l r h1 h2]
end
end PyLean.TextLibs.Fc
