import PyLean.CoreLibs.Flp.Model

/-! What becomes of the frame of a generator that is cleared or closed: gen_clear_frame(), _PyGen_ClearFrame(), gen_close() (Objects/genobject.c) and take_ownership(), _PyFrame_ClearLocals(), _PyFrame_ClearExceptCode() (Python/frame.c), CPython 3.15.2, as they are written. The rest of a generator is in Bytecode/GenObj, the methods of a frame object in Frm. -/

namespace PyLean.CoreLibs.Gcl
open PyLean.CoreLibs.Flp (Exc T cs)

/-- _PyInterpreterFrame. owner: 0 a thread, 1 a generator, 2 the frame object, 3 the interpreter. fast: the memory localsplus, the variables and behind them the value stack; sp: stackpointer as a distance from its first place, `none` for NULL; lasti: the number of the code unit at instr_ptr; func: f_funcobj; prev: the frames that `previous` leads to, [] for NULL. -/
structure IFr (O : Type) where
  owner : Nat
  code : O
  func : Option O
  globals : Option O
  builtins : Option O
  locals : Option O
  fast : List (Option O)
  sp : Option Nat
  lasti : Int
  obj : Option O
  prev : List O
  deriving DecidableEq
/-- PyFrameObject: f_frame, f_back, and whether the garbage collector tracks it. No function here touches another field. -/
structure FObj (O : Type) where
  frame : O
  back : Option O
  tracked : Bool
  deriving DecidableEq
/-- PyGenObject: gi_frame_state (0 created, 1 suspended, 2 suspended in `yield from`, 3 only without the GIL, 4 executing, 5 cleared) and gi_exc_state.exc_value -/
structure Gen (O : Type) where
  state : Nat
  exc : Option O
  deriving DecidableEq
/-- prof, seq: last_profiled_frame and last_profiled_frame_seq of the thread. dropped: the references that the variables, the value stack, f_locals and the function of a frame have given up, one after the other; the references that are given up elsewhere are not noted. -/
structure St (O S : Type) where
  ifr : O → IFr O
  objs : O → FObj O
  gens : O → Gen O
  prof : Option O
  seq : UInt64
  out : S
  dropped : List O := []
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S
/-- What gen_send_ex2() gives: PYGEN_RETURN with a value, PYGEN_NEXT with a value, or PYGEN_ERROR with the exception that is set, if there is one -/
inductive Send (O : Type) | ret (v : O) | next (v : O) | err (e : Option (Exc O))
  deriving DecidableEq
/-- What gen_close() gives: an object, with the exception that is still set beside it, or NULL with the exception that is set -/
inductive Ans (O : Type) | value (v : O) (left : Option (Exc O)) | null (e : Option (Exc O))
  deriving DecidableEq

structure World (O S : Type) where
  none : O
  /-- &gen->gi_iframe; f->_f_frame_data, the room for a frame in a frame object -/
  frameOf : O → O
  data : O → O
  /-- of a code object: _co_firsttraceable, CO_COROUTINE -/
  first : O → Nat
  coroutine : O → Bool
  /-- 0 a generator, 1 a coroutine, 2 an asynchronous generator -/
  kind : O → Nat
  /-- !_PyObject_IsUniquelyReferenced(): someone else than its interpreter frame refers to the frame object -/
  shared : S → O → Bool
  /-- the opcode and the oparg of a code unit of a code object, as they are now -/
  unit : S → O → Int → Nat × Nat
  /-- _PyEval_NoToolsForUnwind() for a frame -/
  noTools : S → O → Bool
  /-- _PyFrame_MakeAndSetFrameObject() -/
  makeObject : O → Op O S O
  /-- _PyErr_WarnUnawaitedCoroutine(), which lets no exception out -/
  warn : O → St O S → St O S
  /-- gen_close_iter() -/
  closeIter : Option O → Op O S Unit
  /-- gen_send_ex2(gen, None, &retval, 1) with the exception that is set -/
  send : O → Option (Exc O) → St O S → Send O × St O S
  /-- PyErr_ExceptionMatches(PyExc_GeneratorExit) -/
  isExit : Exc O → Bool

variable {O S : Type} [DecidableEq O]
def St.onFrame (s : St O S) (f : O) (g : IFr O → IFr O) : St O S := { s with ifr := fun x => if x = f then g (s.ifr f) else s.ifr x }
def St.onObj (s : St O S) (o : O) (g : FObj O → FObj O) : St O S := { s with objs := fun x => if x = o then g (s.objs o) else s.objs x }
def St.onGen (s : St O S) (o : O) (g : Gen O → Gen O) : St O S := { s with gens := fun x => if x = o then g (s.gens o) else s.gens x }

section
variable (W : World O S)
/-- _PyFrame_ClearLocals() (Python/frame.c:92-104): the loop gives up the references of the places below stackpointer, from the top on. PyStackRef_XCLOSE() does nothing for NULL, and it writes nothing: the old pointers stay in the memory. Py_CLEAR() gives up f_locals and writes NULL. -/
def dropLoop_ (l : List (Option O)) : Nat → List O → List O
  | 0, d => d
  | n + 1, d => dropLoop_ l n (d ++ (l.getD n none).toList)
def clearLocals_ (f : O) (s : St O S) : St O S :=
  let r := s.ifr f
  { s.onFrame f (fun r => { r with sp := some 0, locals := none }) with dropped := dropLoop_ r.fast (r.sp.getD 0) s.dropped ++ r.locals.toList }
/-- PyStackRef_CLEAR(frame->f_funcobj) (:127) -/
def dropFunc_ (f : O) (s : St O S) : St O S := { s.onFrame f (fun r => { r with func := none }) with dropped := s.dropped ++ (s.ifr f).func.toList }

/-- _PyFrame_Copy() (Include/internal/pycore_interpframe.h:133-160): the loop over the places below stackpointer, from i on -/
def copyLoop_ (src : List (Option O)) : Nat → Nat → List (Option O) → List (Option O)
  | 0, _, l => l
  | n + 1, i, l => copyLoop_ src n (i + 1) (l.set i (src.getD i none))
/-- _PyFrame_IsIncomplete() and _PyFrame_GetFirstComplete() (pycore_interpframe.h:259-277) -/
def incomplete_ (r : IFr O) : Bool := if r.owner ≥ 3 then true else decide (r.owner ≠ 1 ∧ r.lasti < W.first r.code)
def firstComplete_ (s : St O S) : List O → Option O
  | [] => none
  | f :: l => if incomplete_ W (s.ifr f) = true then firstComplete_ s l else some f
/-- _PyFrame_GetFrameObject() (pycore_interpframe.h:310-320) -/
def frameObject_ (f : O) (s : St O S) : Except (Exc O) O × St O S := match (s.ifr f).obj with | some o => (.ok o, s) | none => W.makeObject f s
/-- take_ownership() (Python/frame.c:47-90): the copy, the owner and the instruction (:53-67), then f_back and the tracking (:69-88) -/
def copyIn_ (o f : O) (s : St O S) : St O S :=
  let d := W.data o
  let r := s.ifr f
  let s := s.onFrame d fun old => { owner := r.owner, code := r.code, func := r.func, globals := r.globals, builtins := r.builtins, locals := r.locals, fast := copyLoop_ r.fast (r.sp.getD 0) 0 old.fast, sp := some (r.sp.getD 0), lasti := r.lasti, obj := r.obj, prev := [] }
  let s := s.onObj o fun q => { q with frame := d }
  let s := s.onFrame d fun n => { n with owner := 2 }
  if incomplete_ W (s.ifr d) = true then s.onFrame d fun n => { n with lasti := (W.first n.code : Int) + 1 } else s
def link_ (o : O) (prev : List O) (s : St O S) : St O S :=
  let s := match firstComplete_ W s prev with
    | none => s
    | some p => match frameObject_ W p s with
      | (.error _, s) => s
      | (.ok b, s) => s.onObj o fun q => { q with back := some b }
  s.onObj o fun q => { q with tracked := true }
def takeOwnership_ (o f : O) (s : St O S) : St O S := let s := copyIn_ W o f s; link_ W o (s.ifr f).prev s
/-- _PyFrame_ClearExceptCode() (Python/frame.c:106-128) -/
def clearExceptCode_ (f : O) (s : St O S) : St O S := match (s.ifr f).obj with
  | some o =>
    let s := s.onFrame f fun r => { r with obj := none }
    if W.shared s.out o = true then takeOwnership_ W o f s
    else dropFunc_ f (clearLocals_ f s)
  | none => dropFunc_ f (clearLocals_ f s)

/-- gen_clear_frame() (Objects/genobject.c:166-175) -/
def clearFrame_ (g : O) (s : St O S) : St O S :=
  let f := W.frameOf g
  let s := if s.prof = some f then { s with prof := (s.ifr f).prev.head?, seq := s.seq + 1 } else s
  let s := s.onFrame f fun r => { r with prev := [] }
  let s := clearExceptCode_ W f s
  s.onGen g fun q => { q with exc := none }
/-- _PyGen_ClearFrame() (Objects/genobject.c:177-203); the loop runs once, as the state is set without a race. -/
def genClear_ (g : O) (s : St O S) : Except (Exc O) Unit × St O S :=
  let st := (s.gens g).state
  if st = 5 then (.ok (), s)
  else if st = 4 then (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s)
  else if st ≥ 1 ∧ st ≤ 3 then (.error (.msg "RuntimeError" (cs "cannot clear an suspended frame")), s)
  else
    let s := s.onGen g fun q => { q with state := 5 }
    let s := if W.coroutine (s.ifr (W.frameOf g)).code = true then W.warn g s else s
    (.ok (), clearFrame_ W g s)

/-- is_resume() (Objects/genobject.c:451-461): RESUME, RESUME_CHECK, RESUME_CHECK_JIT, INSTRUMENTED_RESUME (Include/opcode_ids.h) -/
def isResume_ (op : Nat) : Bool := op = 128 ∨ op = 200 ∨ op = 201 ∨ op = 244
/-- gen_raise_already_executing_error() (:241-252) and the texts of gen_close() (:524-529) -/
def runningText_ (k : Nat) : String := if k = 1 then "coroutine already executing" else if k = 2 then "async generator already executing" else "generator already executing"
def ignoredText_ (k : Nat) : String := if k = 1 then "coroutine ignored GeneratorExit" else if k = 2 then "async generator ignored GeneratorExit" else "generator ignored GeneratorExit"
def genExit : Exc O := .msg "GeneratorExit" []
/-- `if (err == 0) PyErr_SetNone(PyExc_GeneratorExit)` (:513-515) -/
def pending_ : Option (Exc O) → Option (Exc O) | none => some genExit | some e => some e
/-- gen_close() (Objects/genobject.c:463-541). closeRest_: from the test of the instruction on (:499-541), with the exception that gen_close_iter() has left. _PyFrame_StackPeek(frame, 2) is stackpointer[-2]. -/
def closeRest_ (g : O) (err : Option (Exc O)) (s : St O S) : Ans O × St O S :=
  let f := W.frameOf g
  let u := W.unit s.out (s.ifr f).code (s.ifr f).lasti
  if isResume_ u.1 = true ∧ u.2 &&& 8 ≠ 0 ∧ W.noTools s.out f = true then (.value W.none err, clearFrame_ W g (s.onGen g fun q => { q with state := 5 }))
  else match W.send g (pending_ err) s with
    | (.ret v, s) => (.value v none, s)
    | (.next _, s) => (.null (some (.msg "RuntimeError" (cs (ignoredText_ (W.kind g))))), s)
    | (.err none, s) => (.null none, s)
    | (.err (some e), s) => if W.isExit e = true then (.value W.none none, s) else (.null (some e), s)
def close_ (g : O) (s : St O S) : Ans O × St O S :=
  let st := (s.gens g).state
  let r := s.ifr (W.frameOf g)
  if st = 0 then (.value W.none none, clearFrame_ W g (s.onGen g fun q => { q with state := 5 }))
  else if st = 5 then (.value W.none none, s)
  else if st = 4 then (.null (some (.msg "ValueError" (cs (runningText_ (W.kind g))))), s)
  else
    let s := s.onGen g fun q => { q with state := 4 }
    if st = 2 then (match W.closeIter (r.fast.getD (r.sp.getD 0 - 2) none) s with
      | (.error e, s) => closeRest_ W g (some e) s
      | (.ok (), s) => closeRest_ W g none s)
    else closeRest_ W g none s
end
end PyLean.CoreLibs.Gcl
