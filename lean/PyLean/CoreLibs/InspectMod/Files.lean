import PyLean.CoreLibs.InspectMod.Text
import PyLean.CoreLibs.InspectMod.ObjWrong

/-! Lib/inspect.py, CPython 3.15.2: `getfile`, `getsourcefile`, `getabsfile`, :849-924, `findsource`, `getcomments`, :981-1083, `getsourcelines`, `getsource`, :1165-1193. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- More questions, to `sys.modules`, `linecache`, `os.path` and the functions of inspect that are asked here. -/
structure F (ω U : Type) extends I ω U where
  modGet : U → M ω U U
  /-- `o == '__main__'`, `o == '<module>'`, as conditions; `type(o).__name__`; the text of a str. -/
  isMain : U → M ω U Bool
  isModule : U → M ω U Bool
  typeName : U → PStr
  text : U → PStr
  /-- `os.path.splitext(p)[0]`; the suffixes of importlib.machinery. -/
  root : PStr → PStr
  bytecode : List PStr
  source0 : PStr
  extension : List PStr
  /-- `p in linecache.cache`, `os.path.exists(p)`, `getmodule(o, p)`, `os.path.normcase(os.path.abspath(p))`. -/
  inCache : PStr → M ω U Bool
  exist : PStr → M ω U Bool
  module : U → PStr → M ω U U
  normal : PStr → M ω U PStr
  /-- `linecache.checkcache(p)`, `linecache.getlines(p, d)` or without `d`, `linecache._getlines_from_code(c)`. -/
  check : PStr → M ω U Unit
  getlines : PStr → Option U → M ω U (List PStr)
  codeLines : U → M ω U (List PStr)
  /-- `vars(o)['__firstlineno__'] - 1`; `o - 1`; whether an exception is a TypeError or a KeyError; an OSError or a TypeError. -/
  first : U → M ω U Int
  less : U → M ω U Int
  isTK : Exc U → Bool
  isOT : Exc U → Bool
  /-- `getblock`; which characters are white space. -/
  block : List PStr → M ω U (List PStr)
  space : Nat → Bool

def endsAny (p : PStr) (l : List PStr) : Bool := l.any fun s => s.isSuffixOf p

section
variable {ω U β : Type} [DecidableEq U] (W : F ω U)

/-- `if isX(object): object = object.a`. -/
def step (c : Cls) (a : String) (o : U) : M ω U U := do if ← isA W.toI c o then W.get o a else pure o
def toCode (o : U) : M ω U U := do step W .frame "f_code" (← step W .traceback "tb_frame" (← step W .function "__code__" (← step W .method "__func__" o)))
/-- `getfile`, :849-875. -/
def getfile (o : U) : M ω U U := do
  if ← isA W.toI .module o then
    if ← W.truth (← getD W.toI o "__file__" W.none) then W.get o "__file__" else err "TypeError" ((← W.repr o) ++ cs " is a built-in module")
  else if ← isA W.toI .type o then
    if ← hasA W.toI o "__module__" then
      let m ← W.modGet (← W.get o "__module__")
      if ← W.truth (← getD W.toI m "__file__" W.none) then W.get m "__file__"
      else if ← W.isMain (← W.get o "__module__") then err "OSError" (cs "source code not available") else err "TypeError" ((← W.repr o) ++ cs " is a built-in class")
    else err "TypeError" ((← W.repr o) ++ cs " is a built-in class")
  else
    let o ← toCode W o
    if ← isA W.toI .code o then W.get o "co_filename"
    else err "TypeError" (cs "module, class, method, function, traceback, frame, or code object was expected, got " ++ W.typeName o)
/-- :894-904. -/
def sourceName (p : PStr) : Option PStr :=
  if endsAny p W.bytecode then some (W.root p ++ W.source0) else if endsAny p W.extension then none else if (cs ".fwork").isSuffixOf p then none else some p
def lookUp (o : U) (p : PStr) : M ω U (Option PStr) := do
  if ← W.inCache p then pure (some p) else if ← W.exist p then pure (some p) else
    let m ← W.module o p
    if (← getD W.toI m "__loader__" W.none) ≠ W.none then pure (some p)
    else if (← getD W.toI (← getD W.toI m "__spec__" W.none) "loader" W.none) ≠ W.none then pure (some p) else pure none
/-- `getsourcefile`, :889-915. -/
def getsourcefile (o : U) : M ω U (Option PStr) := do
  match sourceName W (W.text (← getfile W o)) with
  | none => pure none
  | some p => lookUp W o p
/-- `getabsfile`, :917-924. -/
def getabsfile (i : U × Option PStr) : M ω U PStr := do
  match i.2 with
  | some p => W.normal p
  | none => do
    let p ← getsourcefile W i.1
    if p.getD [] ≠ [] then W.normal (p.getD []) else W.normal (W.text (← getfile W i.1))
/-- `findsource`, :981-1038: the name, :990-1002; the lines, :1004-1012; the number of the line, :1014-1038. -/
def nameOf (o : U) : M ω U PStr := do
  let p ← getsourcefile W o
  if p.getD [] ≠ [] then do W.check (p.getD []); pure (p.getD [])
  else
    let p := W.text (← getfile W o)
    if ¬ ((cs "<").isPrefixOf p ∧ (cs ">").isSuffixOf p) ∨ (cs ".fwork").isSuffixOf p then err "OSError" (cs "source code not available") else pure p
def linesOf (o : U) (p : PStr) : M ω U (List PStr) := do
  let m ← W.module o p
  if ← W.truth m then
    let l ← W.getlines p (some (← W.get m "__dict__"))
    if ← and_ (pure (decide (l = [] ∧ (cs "<").isPrefixOf p))) (hasA W.toI o "__code__") then W.codeLines (← W.get o "__code__") else pure l
  else W.getlines p none
def lineOf (o : U) (l : List PStr) : M ω U (List PStr × Int) := do
  if l = [] then err "OSError" (cs "could not get source code")
  else if ← isA W.toI .module o then pure (l, 0)
  else if ← isA W.toI .type o then
    let n ← tryX (W.first o) fun e => if W.isTK e then some (err "OSError" (cs "source code not available")) else none
    if n ≥ l.length then err "OSError" (cs "lineno is out of bounds") else pure (l, n)
  else
    let o ← toCode W o
    if ← isA W.toI .code o then
      if ← not_ (hasA W.toI o "co_firstlineno") then err "OSError" (cs "could not find function definition") else
      let n ← W.less (← W.get o "co_firstlineno")
      if n ≥ l.length then err "OSError" (cs "lineno is out of bounds") else pure (l, n)
    else err "OSError" (cs "could not find code object")
def findsource (o : U) : M ω U (List PStr × Int) := do lineOf W o (← linesOf W o (← nameOf W o))
/-- `l[n:]`. -/
def from_ (l : List PStr) (n : Int) : List PStr := if n < 0 then l.drop (l.length + n).toNat else l.drop n.toNat
/-- `getsourcelines`, :1165-1184, and `getsource`, :1186-1193; `rec` is the recursion limit of `unwrap`. -/
def getsourcelines (rec : Nat) (o : U) : M ω U (List PStr × Int) := do
  let o ← unwrap W.toI rec (o, none)
  let r ← findsource W o
  let o ← step W .traceback "tb_frame" o
  if ← or_ (isA W.toI .module o) (and_ (isA W.toI .frame o) (do W.isModule (← W.get (← W.get o "f_code") "co_name"))) then pure (r.1, 0)
  else do pure (← W.block (from_ r.1 r.2), r.2 + 1)
def getsource (rec : Nat) (o : U) : M ω U PStr := do let r ← getsourcelines W rec o; pure (join [] r.1)

/-! ### The outcomes -/

/-- `object.a` if the object is one of `C`, else itself. -/
def Step (R : Out (Exc U) ω β) (c : Cls) (a : String) (k : U → ω → Prop) (o : U) (s : ω) : Prop := Inst W.toI R o c (fun b s => if b then Then (W.get o a s) R k else k o s) s
/-- The function of a method, the code of a function, the frame of a traceback, the code of a frame, in this order, each if the object is one. -/
def ToCode (R : Out (Exc U) ω β) (k : U → ω → Prop) : U → ω → Prop := Step W R .method "__func__" <| Step W R .function "__code__" <| Step W R .traceback "tb_frame" <| Step W R .frame "f_code" k
/-- A true `__file__` of `m`, read twice; without one `no`. -/
def FileOf (R : Out (Exc U) ω β) (m : U) (k : U → ω → Prop) (no : ω → Prop) (s : ω) : Prop :=
  Get W.toI R m "__file__" W.none (fun f s => Then (W.truth f s) R fun b s => if b then Then (W.get m "__file__" s) R k else no s) s
def BuiltIn (R : Out (Exc U) ω β) (o : U) (what : String) (s : ω) : Prop := Then (W.repr o s) R fun r s => R = (.error (.py "TypeError" (r ++ cs what)), s)
/-- A module has its `__file__`, a class that of its module, everything else the file of its code. -/
def GetfileIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  Inst W.toI R o .module (fun b s => if b then FileOf W R o k (BuiltIn W R o " is a built-in module") s else
    Inst W.toI R o .type (fun b s => if b then Has W.toI R o "__module__" (fun b s => if b then Then (W.get o "__module__" s) R fun n s => Then (W.modGet n s) R fun m s =>
        FileOf W R m k (fun s => Then (W.get o "__module__" s) R fun n s => Then (W.isMain n s) R fun b s => if b then R = (.error (.py "OSError" (cs "source code not available")), s) else BuiltIn W R o " is a built-in class" s) s
        else BuiltIn W R o " is a built-in class" s) s
      else ToCode W R (fun o s => Inst W.toI R o .code (fun b s => if b then Then (W.get o "co_filename" s) R k else
        R = (.error (.py "TypeError" (cs "module, class, method, function, traceback, frame, or code object was expected, got " ++ W.typeName o)), s)) s) o s) s) s
def LookUp (R : Out (Exc U) ω β) (o : U) (k : Option PStr → ω → Prop) (p : PStr) (s : ω) : Prop :=
  Then (W.inCache p s) R fun b s => if b then k (some p) s else Then (W.exist p s) R fun b s => if b then k (some p) s else Then (W.module o p s) R fun m s =>
    Get W.toI R m "__loader__" W.none (fun l s => if l ≠ W.none then k (some p) s else Get W.toI R m "__spec__" W.none (fun c s => Get W.toI R c "loader" W.none (fun l s => k (if l ≠ W.none then some p else none) s) s) s) s
/-- The name that `getfile` gives, where a bytecode suffix becomes that of a source file; None for the name of an extension or of a `.fwork`. That name, if linecache has it, if the file exists, or if the module of the object has a loader;
else None. -/
def SourcefileIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Option PStr → ω → Prop) : Prop :=
  GetfileIs W o s R fun f s =>
    let p := W.text f
    if ∃ x ∈ W.bytecode, x <:+ p then LookUp W R o k (W.root p ++ W.source0) s else if (∃ x ∈ W.extension, x <:+ p) ∨ cs ".fwork" <:+ p then k none s else LookUp W R o k p s
/-- The given name, or the source file, or, if there is none or its name is empty, the file; made absolute. -/
def AbsfileIs (i : U × Option PStr) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop := match i.2 with
  | some p => Then (W.normal p s) R k
  | none => SourcefileIs W i.1 s R fun p s => if p = none ∨ p = some [] then GetfileIs W i.1 s R fun f s => Then (W.normal (W.text f) s) R k else Then (W.normal (p.getD []) s) R k
def Fail (R : Out (Exc U) ω β) (msg : String) (s : ω) : Prop := R = (.error (.py "OSError" (cs msg)), s)
def NameIs (R : Out (Exc U) ω β) (o : U) (k : PStr → ω → Prop) (s : ω) : Prop :=
  SourcefileIs W o s R fun p s => if p = none ∨ p = some [] then GetfileIs W o s R fun f s => if (cs "<" <+: W.text f ∧ cs ">" <:+ W.text f) ∧ ¬ cs ".fwork" <:+ W.text f then k (W.text f) s else Fail R "source code not available" s
    else Then (W.check (p.getD []) s) R fun _ s => k (p.getD []) s
def LinesIs (R : Out (Exc U) ω β) (o : U) (k : List PStr → ω → Prop) (p : PStr) (s : ω) : Prop :=
  Then (W.module o p s) R fun m s => Then (W.truth m s) R fun b s => if b then Then (W.get m "__dict__" s) R fun d s => Then (W.getlines p (some d) s) R fun l s =>
      if l = [] ∧ cs "<" <+: p then Has W.toI R o "__code__" (fun b s => if b then Then (W.get o "__code__" s) R fun c s => Then (W.codeLines c s) R k else k l s) s else k l s
    else Then (W.getlines p none s) R k
def LineIs (R : Out (Exc U) ω β) (o : U) (k : List PStr × Int → ω → Prop) (l : List PStr) (s : ω) : Prop :=
  let at_ (n : Int) (s : ω) : Prop := if n < l.length then k (l, n) s else Fail R "lineno is out of bounds" s
  if l = [] then Fail R "could not get source code" s else Inst W.toI R o .module (fun b s => if b then k (l, 0) s else Inst W.toI R o .type (fun b s => if b then
      Tries (W.first o s) at_ fun e s => if W.isTK e then Fail R "source code not available" s else R = (.error e, s)
    else ToCode W R (fun o s => Inst W.toI R o .code (fun b s => if b then Has W.toI R o "co_firstlineno" (fun b s => if b then Then (W.get o "co_firstlineno" s) R fun n s => Then (W.less n s) R at_ else Fail R "could not find function definition" s) s
      else Fail R "could not find code object" s) s) o s) s) s
/-- The name of the source file, checked in linecache, or the name of the file, if that is like `<name>`; then its lines from linecache, or for such a name from the code; then 0 for a module, and for a class or a code its first line, which must be in the file. -/
def FindIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : List PStr × Int → ω → Prop) : Prop := NameIs W R o (LinesIs W R o (LineIs W R o k)) s
/-- All lines for a module and for the frame of one; else the block that starts at the first line, and the number of that line. -/
def SourcelinesIs (rec : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : List PStr × Int → ω → Prop) : Prop :=
  UnwrapIs' W.toI rec (o, none) s R fun o s => FindIs W o s R fun r s => Step W R .traceback "tb_frame" (fun o s =>
    Either (Inst W.toI R o .module) (Both (Inst W.toI R o .frame) fun k s => Then (W.get o "f_code" s) R fun c s => Then (W.get c "co_name" s) R fun n s => Then (W.isModule n s) R k)
      (fun b s => if b then k (r.1, 0) s else Then (W.block (from_ r.1 r.2) s) R fun l s => k (l, r.2 + 1) s) s) o s
def SourceIs (rec : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop := SourcelinesIs W rec o s R fun r s => k r.1.flatten s

theorem iteC {p : Prop} [Decidable p] {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (if p then a else b) ↔ if p then c else d := by split <;> assumption
theorem step_iff (c : Cls) (a : String) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Then (step W c a o s) R k ↔ Step W R c a k o s := by unfold step Step Inst isA; simp only [then_bind, then_ite, then_pure]
theorem toCode_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Then (toCode W o s) R k ↔ ToCode W R k o s := by
  unfold toCode ToCode; simp only [then_bind, step_iff]
theorem getfile_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : GetfileIs W o s R k ↔ Then (getfile W o s) R k := by
  unfold GetfileIs getfile FileOf BuiltIn Inst isA
  simp only [then_bind, then_ite, then_err, getD_iff, has_iff, toCode_iff]
theorem ends_iff (p : PStr) (l : List PStr) : endsAny p l = true ↔ ∃ x ∈ l, x <:+ p := by simp [endsAny, List.any_eq_true]
theorem sourcefile_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Option PStr → ω → Prop) : SourcefileIs W o s R k ↔ Then (getsourcefile W o s) R k := by
  unfold SourcefileIs getsourcefile
  rw [getfile_iff, then_bind]
  refine then_congr fun f s => ?_
  have look : ∀ p s, LookUp W R o k p s ↔ Then (lookUp W o p s) R k := fun p s => by
    unfold LookUp lookUp
    have e : (fun (l : U) s => k (if l ≠ W.none then some p else none) s) = fun l s => if l ≠ W.none then k (some p) s else k none s := by funext l s; split <;> rfl
    simp only [then_bind, then_ite, then_pure, getD_iff, e]
  have fw : (cs ".fwork").isSuffixOf (W.text f) = true ↔ cs ".fwork" <:+ W.text f := by simp
  dsimp only
  simp only [← ends_iff, ← fw]
  by_cases h1 : endsAny (W.text f) W.bytecode = true
  · have e : sourceName W (W.text f) = some (W.root (W.text f) ++ W.source0) := by simp [sourceName, h1]
    rw [e, if_pos h1]; exact look _ _
  · rw [if_neg h1]
    by_cases h2 : endsAny (W.text f) W.extension = true ∨ (cs ".fwork").isSuffixOf (W.text f) = true
    · have e : sourceName W (W.text f) = none := by unfold sourceName; rw [if_neg h1]; rcases h2 with h2 | h2 <;> split <;> simp_all
      rw [e, if_pos h2]; exact (then_pure ..).symm
    · have e : sourceName W (W.text f) = some (W.text f) := by unfold sourceName; rw [if_neg h1, if_neg fun h => h2 (.inl h), if_neg fun h => h2 (.inr h)]
      rw [e, if_neg h2]; exact look _ _
theorem none_or (p : Option PStr) : (p = none ∨ p = some []) ↔ ¬ p.getD [] ≠ [] := by cases p <;> simp
theorem absfile_iff (i : U × Option PStr) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : AbsfileIs W i s R k ↔ Then (getabsfile W i s) R k := by
  unfold AbsfileIs getabsfile
  cases i.2 with
  | some p => exact Iff.rfl
  | none =>
    dsimp only
    rw [sourcefile_iff, then_bind]
    refine then_congr fun p s => ?_
    simp only [none_or, getfile_iff, then_ite, then_bind, ite_not]
theorem name_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : NameIs W R o k s ↔ Then (nameOf W o s) R k := by
  unfold NameIs nameOf Fail
  rw [sourcefile_iff, then_bind]
  refine then_congr fun p s => ?_
  simp only [none_or, getfile_iff, then_ite, then_bind, then_pure, then_err, ite_not]
  refine iteC (then_congr fun f s => ?_) Iff.rfl
  by_cases h1 : cs "<" <+: W.text f <;> by_cases h2 : cs ">" <:+ W.text f <;> by_cases h3 : cs ".fwork" <:+ W.text f <;> simp [h1, h2, h3]
theorem lines_iff (o : U) (p : PStr) (s : ω) (R : Out (Exc U) ω β) (k : List PStr → ω → Prop) : LinesIs W R o k p s ↔ Then (linesOf W o p s) R k := by
  unfold LinesIs linesOf
  simp only [then_bind, then_ite, then_pure, and_iff', has_iff, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  refine then_congr fun _ _ => then_congr fun _ _ => iteC (then_congr fun _ _ => then_congr fun _ _ => iteC Iff.rfl (by simp)) Iff.rfl
theorem line_iff (o : U) (l : List PStr) (s : ω) (R : Out (Exc U) ω β) (k : List PStr × Int → ω → Prop) : LineIs W R o k l s ↔ Then (lineOf W o l s) R k := by
  unfold LineIs lineOf Fail Inst isA
  have at_ : ∀ (n : Int) s, Then ((if n ≥ l.length then err "OSError" (cs "lineno is out of bounds") else pure (l, n) : M ω U (List PStr × Int)) s) R k ↔ if n < l.length then k (l, n) s else R = (.error (.py "OSError" (cs "lineno is out of bounds")), s) := fun n s => by
    rw [then_ite, then_err, then_pure]
    by_cases h : n < l.length
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  have catch_ : ∀ s, Then ((tryX (W.first o) fun e => if W.isTK e then some (err "OSError" (cs "source code not available")) else none) s) R (fun n s => if n < l.length then k (l, n) s else R = (.error (.py "OSError" (cs "lineno is out of bounds")), s)) ↔
      Tries (W.first o s) (fun n s => if n < l.length then k (l, n) s else R = (.error (.py "OSError" (cs "lineno is out of bounds")), s)) fun e s => if W.isTK e then R = (.error (.py "OSError" (cs "source code not available")), s) else R = (.error e, s) := fun s => by
    rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    cases W.isTK e <;> simp [then_err]
  simp only [then_bind, then_ite, then_err, then_pure, toCode_iff, at_, catch_, not_iff', has_iff]
  refine iteC Iff.rfl (then_congr fun _ _ => iteC Iff.rfl (then_congr fun _ _ => iteC Iff.rfl ?_))
  have : ∀ {k k' : U → ω → Prop}, (∀ b s, k b s ↔ k' b s) → (ToCode W R k o ‹_› ↔ ToCode W R k' o ‹_›) := fun {k k'} h => by
    have : k = k' := by funext b s; exact propext (h b s)
    rw [this]
  refine this fun o s => then_congr fun _ _ => iteC ?_ Iff.rfl
  refine tries_congr (fun _ _ => by simp) fun _ _ => ?_
  simp
theorem find_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : List PStr × Int → ω → Prop) : FindIs W o s R k ↔ Then (findsource W o s) R k := by
  unfold FindIs findsource
  rw [name_iff, then_bind]; refine then_congr fun p s => ?_
  rw [lines_iff, then_bind]; refine then_congr fun l s => ?_
  rw [line_iff]
theorem sourcelines_iff (rec : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : List PStr × Int → ω → Prop) : SourcelinesIs W rec o s R k ↔ Then (getsourcelines W rec o s) R k := by
  unfold SourcelinesIs getsourcelines UnwrapIs' unwrap Either Both Inst isA
  rw [unwrap_iff, then_bind]; refine then_congr fun o s => ?_
  rw [find_iff, then_bind]; refine then_congr fun r s => ?_
  simp only [then_bind, step_iff, or_iff', and_iff', then_ite, then_pure]
theorem flat_join : ∀ l : List PStr, join [] l = l.flatten
  | [] => rfl
  | [a] => by simp [join]
  | a :: b :: l => by simp [join, flat_join (b :: l)]
theorem source_iff (rec : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : SourceIs W rec o s R k ↔ Then (getsource W rec o s) R k := by
  unfold SourceIs getsource; rw [sourcelines_iff, then_bind]; simp only [then_pure, flat_join]
end
end PyLean.CoreLibs.InspectMod
