import PyLean.CoreLibs.Mdf.Model

/-! Watchers of code objects, their extra data and __sizeof__: Objects/codeobject.c:26-95, 97-108, 1501-1515, 1550-1655, 2700-2711, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cwx
open PyLean.CoreLibs.Flp (T cs)
export PyLean.CoreLibs.Mdf (int)

/-- An exception: its class and text -/
abbrev Err := String × T
inductive Event | create | destroy
  deriving DecidableEq
/-- code_event_name() (:26-38) with PY_FOREACH_CODE_EVENT (Include/cpython/code.h:226-228) -/
def eventName_ : Event → T
  | .create => cs "PY_CODE_EVENT_CREATE"
  | .destroy => cs "PY_CODE_EVENT_DESTROY"
/-- interp->code_watchers, read below 8 = CODE_MAX_WATCHERS, and active_code_watchers, a uint8_t -/
structure Interp (C : Type) where
  watchers : Nat → Option C
  active : Fin 256
def Interp.put {C : Type} (t : Interp C) (i : Nat) (c : Option C) : Nat → Option C := fun j => if j = i then c else t.watchers j

/-- What is outside: the state is the interpreter's table and the rest, X. -/
structure World (C O X : Type) where
  /-- A callback; true when it answers a negative int -/
  call : C → Event → O → Interp C × X → Bool × (Interp C × X)
  /-- PyErr_FormatUnraisable(format, name, co) -/
  unraisable : T → T → O → Interp C × X → Interp C × X
/-- The loop of notify_code_watchers() (:47-62): n is how many bits of the uint8_t are left. `none`: a NULL pointer is called. -/
def notifyLoop_ {C O X : Type} (W : World C O X) (event : Event) (co : O) : Nat → Nat → Nat → Interp C × X → Option (Interp C × X)
  | 0, _, _, s => some s
  | n + 1, bits, i, s =>
    if bits = 0 then some s else
    if bits &&& 1 ≠ 0 then
      match s.1.watchers i with
      | none => none
      | some cb =>
        let r := W.call cb event co s
        let s := if r.1 = true then W.unraisable (cs "Exception ignored in %s watcher callback for %R") (eventName_ event) co r.2 else r.2
        notifyLoop_ W event co n (bits >>> 1) (i + 1) s
    else notifyLoop_ W event co n (bits >>> 1) (i + 1) s
/-- notify_code_watchers() (:40-63) -/
def notify_ {C O X : Type} (W : World C O X) (event : Event) (co : O) (s : Interp C × X) : Option (Interp C × X) := notifyLoop_ W event co 8 s.1.active.val 0 s

/-- The loop of PyCode_AddWatcher() (:71-77), for the last n places -/
def addLoop_ {C : Type} (cb : C) (t : Interp C) : Nat → Except Err Int × Interp C
  | 0 => (.error ("RuntimeError", cs "no more code watcher IDs available"), t)
  | n + 1 =>
    let i := 7 - n
    match t.watchers i with
    | none => (.ok i, { watchers := t.put i (some cb), active := Fin.ofNat 256 (t.active.val ||| (1 <<< i)) })
    | some _ => addLoop_ cb t n
/-- PyCode_AddWatcher() (:65-81) -/
def add_ {C : Type} (cb : C) (t : Interp C) : Except Err Int × Interp C := addLoop_ cb t 8
/-- validate_watcher_id() (:83-95) -/
def validate_ {C : Type} (t : Interp C) (id : Int) : Except Err Int :=
  if id < 0 ∨ id ≥ 8 then .error ("ValueError", cs "Invalid code watcher ID " ++ int id) else
  match t.watchers id.toNat with
  | none => .error ("ValueError", cs "No code watcher set for ID " ++ int id)
  | some _ => .ok 0
/-- PyCode_ClearWatcher() (:97-108) -/
def clear_ {C : Type} (id : Int) (t : Interp C) : Except Err Int × Interp C :=
  match validate_ t id with
  | .error e => (.error e, t)
  | .ok _ => (.ok 0, { watchers := t.put id.toNat none, active := Fin.ofNat 256 (t.active.val &&& (255 ^^^ (1 <<< id.toNat))) })

/-- PyStatus (Include/cpython/initconfig.h:10-19): _type (0 OK, 1 an error, 2 an exit), func, err_msg, exitcode -/
structure Status where
  type : Nat
  func : Option T
  msg : Option T
  exitcode : Int
  deriving DecidableEq
/-- _PyCode_Init() (:3254-3266) and _PyCode_Fini() (:3268-3281) without Py_GIL_DISABLED -/
def codeInit_ {C X : Type} (s : Interp C × X) : Status × (Interp C × X) := (⟨0, none, none, 0⟩, s)
def codeFini_ {C X : Type} (s : Interp C × X) : Interp C × X := s

/-- co_extra: NULL, or ce_extras with ce_size as its length; a pointer is `none` for NULL. -/
abbrev Extra (V : Type) := Option (List (Option V))
/-- code_extra_size() (:1511-1515) as a size_t -/
def extraSize_ (n : Int) : Nat := ((16 + (n - 1) * 8) % 2 ^ 64).toNat
/-- PyErr_BadInternalCall() at a line of this file -/
def bad (line : String) : Err := ("SystemError", cs "Objects/codeobject.c:" ++ cs line ++ cs ": bad argument to internal function")
/-- PyUnstable_Code_GetExtra() (:1572-1594); out is *extra. co is `none` when it is no code object. -/
def getExtra_ {V : Type} (co : Option (Extra V)) (index : Int) (out : Option V) : Except Err Int × Option V :=
  match co with
  | none => (.error (bad "1576"), out)
  | some x =>
    if index < 0 then (.ok 0, none) else
    match x with
    | none => (.ok 0, none)
    | some l => if index < l.length then (.ok 0, l.getD index.toNat none) else (.ok 0, none)
/-- code_extra_grow_gil() (:1550-1569); mem says whether PyMem_Realloc() has so many bytes. -/
def grow_ {V : Type} (mem : Nat → Bool) (old : Extra V) (oldSize newSize index : Nat) (extra : Option V) : Except Err Int × Extra V :=
  if mem (extraSize_ newSize) = false then (.error ("MemoryError", []), old) else
  (.ok 0, some ((((old.getD []).take oldSize) ++ List.replicate (newSize - oldSize) none).set index extra))
/-- What the interpreter holds for extra data: co_extra_user_count and co_extra_freefuncs; free is the call of a freefunc, which may change all. -/
structure Users (F V X : Type) where
  count : Nat
  freefuncs : Nat → Option F
  mem : Nat → Bool
  free : F → V → Extra V × X → Extra V × X
/-- PyUnstable_Code_SetExtra() (:1597-1655) -/
def setExtra_ {F V X : Type} (U : Users F V X) (isCode : Bool) (index : Int) (extra : Option V) (s : Extra V × X) : Except Err Int × (Extra V × X) :=
  if isCode = false ∨ index < 0 ∨ index ≥ U.count then (.error (bad "1609"), s) else
  let i := index.toNat
  let oldSize := match s.1 with | none => 0 | some l => l.length
  let r : (Except Err Int × Extra V) × Option V :=
    if i < oldSize then ((.ok 0, s.1.map fun l => l.set i extra), (s.1.getD []).getD i none)
    else (grow_ U.mem s.1 oldSize U.count i extra, none)
  let t := (r.1.2, s.2)
  match r.2 with
  | none => (r.1.1, t)
  | some old => match U.freefuncs i with
    | none => (r.1.1, t)
    | some f => (r.1.1, U.free f old t)
/-- code_sizeof() (:2700-2711) with _PyObject_VAR_SIZE(), which rounds up to 8 bytes; a code unit has 2. -/
def sizeof_ {V : Type} (basicsize units : Nat) (x : Extra V) : Nat :=
  let res := (basicsize + units * 2 + 7) / 8 * 8
  match x with
  | none => res
  | some l => ((res + 16 + ((l.length : Int) - 1) * 8) % 2 ^ 64).toNat
end PyLean.CoreLibs.Cwx
