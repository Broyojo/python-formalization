import PyLean.CoreLibs.Cnw.Model

/-! What the constructors of a code object give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cnw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- The place of the first variable with the name c -/
def place (vars : List O) (c : O) : Option Nat := vars.findIdx? fun v => W.same v c
/-- The cells that are no variables -/
def own (vars cells : List O) : List O := cells.filter fun c => (place W vars c).isNone
/-- co_localsplusnames: the variables, the cells that are no variables, the free names -/
def plusNames (vars cells free : List O) : List O := vars ++ own W vars cells ++ free
/-- co_localspluskinds: 32 for a variable, 96 for one that is a cell too, 64 for the other cells, 128 for a free name -/
def plusKinds (vars cells free : List O) : List Nat :=
  ((List.range vars.length).map fun i => if i ∈ cells.filterMap (place W vars) then 96 else 32) ++ (own W vars cells).map (fun _ => 64) ++ free.map fun _ => 128
/-- The exceptions of the comparisons for the cell c: it is compared with the variables one after the other, up to the one that is the same -/
def errors (vars : List O) (c : O) : List Err := (vars.takeWhile fun v => !W.same v c).filterMap fun v => W.unlike v c
/-- The exception that is set after all comparisons: the last one -/
def pending (vars cells : List O) : Option Err := (cells.flatMap (errors W vars)).getLast?
def int32 (n : Int) : Int := (n + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
/-- l has the arguments of the instructions LOAD_FAST_AND_CLEAR (84) from unit i on, each with the EXTENDED_ARG (67) in front of it, as C ints; ext is what those in front of unit i say. -/
inductive Clears (caches : Nat → Nat) (units : List Unit2) : Nat → Int → List Int → Prop
  | fin {i : Nat} {ext : Int} : units.length ≤ i → Clears caches units i ext []
  | extended {i a : Nat} {ext : Int} {l : List Int} : units[i]? = some (67, a) → Clears caches units (i + 1 + caches 67) (int32 (int32 (ext * 256) + a)) l → Clears caches units i ext l
  | clear {i a : Nat} {ext : Int} {l : List Int} : units[i]? = some (84, a) → Clears caches units (i + 1 + caches 84) 0 l → Clears caches units i ext (int32 (int32 (ext * 256) + a) :: l)
  | other {i op a : Nat} {ext : Int} {l : List Int} : units[i]? = some (op, a) → op ≠ 67 → op ≠ 84 → Clears caches units (i + 1 + caches op) 0 l → Clears caches units i ext l
/-- The kinds of which those in l are hidden ones too: 16 -/
def hide (kinds : List Nat) (l : List Int) : List Nat := kinds.zipIdx.map fun (k, i) => if (i : Int) ∈ l then k ||| 16 else k
/-- r is what comes when the tuple tn has the names and the bytes object tk the kinds, and the exception exc is set: the checks, and then _PyCode_New(). -/
def Ends (a : Args O) (nvars : Nat) (tn tk : O) (exc : Option Err) (s : St O S) (r : Option (Except Err O × St O S)) : Prop :=
  let con : Con (Option O) := ⟨a.filename, a.name, a.qualname, a.flags, a.code, a.firstlineno, a.linetable, a.consts, a.names, some tn, some tk, a.argcount, a.posonly, a.kwonly, a.stacksize, a.exctable⟩
  (∀ e, W.validate exc con s = .error e → r = some (.error e, s)) ∧
  (W.validate exc con s = .ok () → (a.nlocals ≠ nvars → r = some (.error ("ValueError", cs "code: co_nlocals != len(co_varnames)"), s)) ∧ (a.nlocals = nvars → r = W.new exc con s))
/-- What the tuple o and the bytes object b hold from now on -/
def holding_ (s : St O S) (o : O) (names : List O) (b : O) (kinds : List Nat) (x : S) : St O S := { s with tup := fun t => if t = o then names.map some else s.tup t, byt := fun t => if t = b then kinds else s.byt t, out := x }
/-- r is what comes with these names and kinds, where `total` places were made for them: they are cut when a cell was a variable. -/
def Sized (a : Args O) (nvars total : Nat) (names : List O) (kinds : List Nat) (tn tk : O) (exc : Option Err) (s : St O S) (x : S) (r : Option (Except Err O × St O S)) : Prop :=
  (names.length = total → Ends W a nvars tn tk exc (holding_ s tn names tk kinds x) r) ∧
  (names.length ≠ total →
    (∀ e y, W.cutTuple exc tn names.length x = (.error e, y) → r = some (.error e, { s with out := y })) ∧
    ∀ tn' y, W.cutTuple exc tn names.length x = (.ok tn', y) →
      (∀ e z, W.cutBytes exc tk names.length y = (.error e, z) → r = some (.error e, { s with out := z })) ∧
      ∀ tk' z, W.cutBytes exc tk names.length y = (.ok tk', z) → Ends W a nvars tn' tk' exc (holding_ s tn' names tk' kinds z) r)
def IsTuple (t : Option O) : Prop := ∃ o, t = some o ∧ W.isTuple o = true
/-- The items of the tuple t, none of them NULL -/
def Items (s : St O S) (t : Option O) (l : List O) : Prop := ∃ o, t = some o ∧ W.isTuple o = true ∧ s.tup o = l.map some
/-- An argument that is given, or what the call gives for it -/
def given (o : Option O) (call : Except Err O × St O S) (s : St O S) : Except Err O × St O S := match o with | some b => (.ok b, s) | none => call
/-- A new empty tuple, or no memory for it -/
def newEmpty (s : St O S) : Except Err O × St O S := match W.newTuple 0 s.out with
  | (none, x) => (.error ("MemoryError", []), { s with out := x })
  | (some t, x) => (.ok t, { s with tup := fun o => if o = t then [] else s.tup o, out := x })
/-- The copy of a tuple of names, or an empty tuple when it is left out -/
def copied (t : Option O) (s : St O S) : Except Err O × St O S := match t with | some t => W.copy t s | none => newEmpty W s
/-- The first number of the list that is negative gives this error. -/
def FirstNegative (l : List (String × Int)) (error : String → Prop) : Prop := ∀ pre w v post, l = pre ++ (w, v) :: post → (∀ x ∈ pre, 0 ≤ x.2) → v < 0 → error w
end

structure Fns where
  pos : ∀ {O S : Type} [DecidableEq O], World O S → T → Args O → St O S → Option (Except Err O × St O S)
  plain : ∀ {O S : Type} [DecidableEq O], World O S → T → Args O → St O S → Option (Except Err O × St O S)
  init : ∀ {O S : Type} [DecidableEq O], World O S → T → Args O → St O S → Option (Except Err O × St O S)
  replace : ∀ {O S : Type} [DecidableEq O], World O S → T → O → Code O → Changes O → St O S → Option (Except Err O × St O S)
def fns : Fns := ⟨fun W => pos_ W, fun W => plain_ W, fun W => init_ W, fun W => replace_ W⟩

structure Law (F : Fns) : Prop where
  pos : ∀ {O S : Type} [DecidableEq O] (W : World O S) file (a : Args O) s, let r := F.pos W file a s
    (¬(IsTuple W a.varnames ∧ IsTuple W a.cellvars ∧ IsTuple W a.freevars) → r = some (.error ("SystemError", file ++ cs ":787: bad argument to internal function"), s)) ∧
    ∀ vars cells free, Items W s a.varnames vars → Items W s a.cellvars cells → Items W s a.freevars free →
      let total := vars.length + cells.length + free.length
      let names := plusNames W vars cells free
      let kinds := plusKinds W vars cells free
      let exc := pending W vars cells
      (∀ x, W.newTuple total s.out = (none, x) → r = some (.error ("MemoryError", []), { s with out := x })) ∧
      ∀ tn x1, W.newTuple total s.out = (some tn, x1) →
      (∀ x, W.newBytes total x1 = (none, x) → r = some (.error ("MemoryError", []), { s with out := x })) ∧
      ∀ tk x2, W.newBytes total x1 = (some tk, x2) →
      (a.flags % 2 = 1 → Sized W a vars.length total names kinds tn tk exc s x2 r) ∧
      (a.flags % 2 = 0 →
        (a.code = none ∨ (∃ c, a.code = some c ∧ W.isBytes c = false) → r = none) ∧
        ∀ c l, a.code = some c → W.isBytes c = true → Clears W.caches (unitsOf (s.byt c)) 0 0 l →
          ((∀ p : Int, p ∈ l → 0 ≤ p ∧ p < names.length) → Sized W a vars.length total names (hide kinds l) tn tk exc s x2 r) ∧
          ∀ pre p post, l = pre ++ p :: post → (∀ p : Int, p ∈ pre → 0 ≤ p ∧ p < names.length) →
            ((names.length : Int) ≤ p → r = some (.error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg " ++ cs (toString p) ++ cs " out of range"), { s with out := x2 })) ∧ (p < 0 → r = none))
  plain : ∀ {O S : Type} [DecidableEq O] (W : World O S) file (a : Args O) s, F.plain W file a s = F.pos W file { a with posonly := 0 } s
  init : ∀ {O S : Type} [DecidableEq O] (W : World O S) file (a : Args O) s names varnames, a.names = some names → a.varnames = some varnames → let r := F.init W file a s
    let audited := W.audit (cs "code.__new__") [.obj a.code, .obj a.filename, .obj a.name, .int a.argcount, .int a.posonly, .int a.kwonly, .int a.nlocals, .int a.stacksize, .int a.flags] s
    (∀ e s1, audited = (.error e, s1) → r = some (.error e, s1)) ∧
    ∀ s1, audited = (.ok (), s1) →
      let counts := [("argcount", a.argcount), ("posonlyargcount", a.posonly), ("kwonlyargcount", a.kwonly), ("nlocals", a.nlocals)]
      FirstNegative counts (fun w => r = some (.error ("ValueError", cs ("code: " ++ w ++ " must not be negative")), s1)) ∧
      ((∀ x ∈ counts, 0 ≤ x.2) →
        (∀ e s2, W.copy names s1 = (.error e, s2) → r = some (.error e, s2)) ∧
        ∀ names' s2, W.copy names s1 = (.ok names', s2) →
        (∀ e s3, W.copy varnames s2 = (.error e, s3) → r = some (.error e, s3)) ∧
        ∀ varnames' s3, W.copy varnames s2 = (.ok varnames', s3) →
        (∀ e s4, copied W a.freevars s3 = (.error e, s4) → r = some (.error e, s4)) ∧
        ∀ freevars' s4, copied W a.freevars s3 = (.ok freevars', s4) →
        (∀ e s5, copied W a.cellvars s4 = (.error e, s5) → r = some (.error e, s5)) ∧
        ∀ cellvars' s5, copied W a.cellvars s4 = (.ok cellvars', s5) →
          r = F.pos W file ⟨a.argcount, a.posonly, a.kwonly, a.nlocals, a.stacksize, a.flags, a.code, a.consts, some names', some varnames', some freevars', some cellvars', a.filename, a.name, a.qualname, a.firstlineno, a.linetable, a.exctable⟩ s5)
  replace : ∀ {O S : Type} [DecidableEq O] (W : World O S) file self (co : Code O) (c : Changes O) s, let r := F.replace W file self co c s
    let argcount := c.argcount.getD co.argcount
    let posonly := c.posonly.getD co.posonly
    let kwonly := c.kwonly.getD co.kwonly
    let nlocals := c.nlocals.getD co.nlocals
    let stacksize := c.stacksize.getD co.stacksize
    let flags := c.flags.getD co.flags
    let line := c.firstlineno.getD co.firstlineno
    let filename := c.filename.getD co.filename
    let name := c.name.getD co.name
    let numbers := [("co_argcount", argcount), ("co_posonlyargcount", posonly), ("co_kwonlyargcount", kwonly), ("co_nlocals", nlocals), ("co_stacksize", stacksize), ("co_flags", flags), ("co_firstlineno", line)]
    FirstNegative numbers (fun w => r = some (.error ("ValueError", cs (w ++ " must be a positive integer")), s)) ∧
    ((∀ x ∈ numbers, 0 ≤ x.2) →
      (∀ e s1, given c.code (W.getCode self s) s = (.error e, s1) → r = some (.error e, s1)) ∧
      ∀ code s1, given c.code (W.getCode self s) s = (.ok code, s1) →
      let audited := W.audit (cs "code.__new__") [.obj (some code), .obj (some filename), .obj (some name), .int argcount, .int posonly, .int kwonly, .int nlocals, .int stacksize, .int flags] s1
      (∀ e s2, audited = (.error e, s2) → r = some (.error e, s2)) ∧
      ∀ s2, audited = (.ok (), s2) →
      (∀ e s3, given c.varnames (W.localNames self 32 co.nlocals s2) s2 = (.error e, s3) → r = some (.error e, s3)) ∧
      ∀ varnames s3, given c.varnames (W.localNames self 32 co.nlocals s2) s2 = (.ok varnames, s3) →
      (∀ e s4, given c.cellvars (W.localNames self 64 co.ncellvars s3) s3 = (.error e, s4) → r = some (.error e, s4)) ∧
      ∀ cellvars s4, given c.cellvars (W.localNames self 64 co.ncellvars s3) s3 = (.ok cellvars, s4) →
      (∀ e s5, given c.freevars (W.localNames self 128 co.nfreevars s4) s4 = (.error e, s5) → r = some (.error e, s5)) ∧
      ∀ freevars s5, given c.freevars (W.localNames self 128 co.nfreevars s4) s4 = (.ok freevars, s5) →
        r = F.pos W file ⟨argcount, posonly, kwonly, nlocals, stacksize, flags, some code, some (c.consts.getD co.consts), some (c.names.getD co.names), some varnames, some freevars, some cellvars
          , some filename, some name, some (c.qualname.getD co.qualname), line, some (c.linetable.getD co.linetable), some (c.exctable.getD co.exctable)⟩ s5)
end PyLean.CoreLibs.Cnw
