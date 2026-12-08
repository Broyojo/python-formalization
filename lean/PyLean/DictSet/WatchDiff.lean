import PyLean.DiffCore
import PyLean.DictSet.Watch315

/-! Differential-testing harness for `"fn": "watchers"` cases: a script of `_testcapi`
`add_dict_watcher`, `clear_dict_watcher`, `watch_dict`, `unwatch_dict` calls and mutations of two
dicts, with the events the `_testcapi` callbacks log and what reaches `sys.unraisablehook`.

The callbacks are those of `Modules/_testcapi/watchers.c:31-98`: kind 0 logs the event, kind 1
raises `RuntimeError("boom!")`, kind 2 logs `"second"`; kind 9 stands for a watcher CPython
installed before the test (never watched by it). Which event a mutation sends is harness
bookkeeping (`insertdict` sends `MODIFIED` only for a new value object, `clear` nothing on the
empty keys); what the send does is the model `pyDictSendEvent`. -/

namespace PyLean.DictSet

open Lean PyLean PyLean.Diff

structure WSt where
  w : WTable Nat
  tags : Array Nat := #[0, 0]
  ds : Array (List (Nat × Nat)) := #[[], []]
  nonEmpty : Array Bool := #[false, false]
  events : Array String := #[]
  count : Int := 0
  unr : Array Json := #[]

/-- The `_testcapi` callbacks. -/
def wCall (key value : Nat) (cb : Nat) (ev : DictEvent) : M WSt Unit := fun s =>
  let log (m : String) : Py Unit × WSt := (.ok (), { s with events := s.events.push m })
  match cb with
  | 0 => match ev with
    | .added => log s!"new:{key}:{value}"
    | .modified => log s!"mod:{key}:{value}"
    | .deleted => log s!"del:{key}"
    | .cleared => log "clear"
    | .cloned => log "clone"
    | .deallocated => log "dealloc"
  | 1 => (.error (runtimeError "boom!"), s)
  | 2 => log "second"
  | _ => (.ok (), s)

def wReport (msg : String) (e : PyExc) (s : WSt) : WSt :=
  { s with unr := s.unr.push (Json.arr #[toJson msg, toJson e.className, toJson e.message]) }

/-- `_PyDict_NotifyEvent` (`Include/internal/pycore_dict.h:310-322`). -/
def wNotify (di : Nat) (ev : DictEvent) (key value : Nat) (s : WSt) : WSt :=
  let bits := s.tags[di]! &&& 255
  if bits != 0 then pyDictSendEvent (fun s => s.w) (wCall key value) wReport bits ev s else s

def wOp (op : List Json) (s : WSt) : Except String (Py Json × WSt) := do
  let name ← (op.headD Json.null).getStr?
  let n (i : Nat) : Except String Int := (op.getD i Json.null).getInt?
  match name with
  | "add" =>
    let kind ← n 1
    match pyDictAddWatcher (if kind == 1 then 1 else if kind == 2 then 2 else 0) s.w with
    | (.ok i, w) => return (.ok (toJson i), { s with w, count := s.count + 1 })
    | (.error e, w) => return (.error e, { s with w })
  | "clear" =>
    let i ← n 1
    match pyDictClearWatcher i s.w with
    | (.ok (), w) =>
      let s := { s with w, count := s.count - 1 }
      let s := if s.count == 0 then { s with events := #[] } else s
      return (.ok Json.null, s)
    | (.error e, w) => return (.error e, { s with w })
  | "watch" | "unwatch" =>
    let i ← n 1
    let tgt := (← n 2).toNat
    let isDict := tgt < 2
    let tag := if isDict then s.tags[tgt]! else 0
    let r := if name == "watch" then pyDictWatch s.w isDict i tag else pyDictUnwatch s.w isDict i tag
    match r with
    | .ok t =>
      let tags := s.tags.set! tgt t
      return (.ok Json.null, { s with tags := tags })
    | .error e => return (.error e, s)
  | "set" =>
    let di := (← n 1).toNat
    let k := (← n 2).toNat
    let v := (← n 3).toNat
    let d := s.ds[di]!
    match d.lookup k with
    | none =>
      let s := wNotify di .added k v s
      let ds := s.ds.set! di (d ++ [(k, v)])
      let ne := s.nonEmpty.set! di true
      return (.ok Json.null, { s with ds := ds, nonEmpty := ne })
    | some old =>
      let s := if old != v then wNotify di .modified k v s else s
      let ds := s.ds.set! di (d.map fun p => if p.1 == k then (k, v) else p)
      return (.ok Json.null, { s with ds := ds })
  | "del" =>
    let di := (← n 1).toNat
    let k := (← n 2).toNat
    let d := s.ds[di]!
    match d.lookup k with
    | none => return (.error (.keyError s!"{k}"), s)
    | some _ =>
      let s := wNotify di .deleted k 0 s
      let ds := s.ds.set! di (d.filter fun p => p.1 != k)
      return (.ok Json.null, { s with ds := ds })
  | "dclear" =>
    let di := (← n 1).toNat
    if s.nonEmpty[di]! then
      let s := wNotify di .cleared 0 0 s
      let ds := s.ds.set! di []
      let ne := s.nonEmpty.set! di false
      return (.ok Json.null, { s with ds := ds, nonEmpty := ne })
    else return (.ok Json.null, s)
  | _ => throw s!"unknown watcher op {name}"

def watchRun (j : Json) : Except String Json := do
  let preset ← (← (← field j "preset").getArr?).toList.mapM (·.getBool?)
  let w : WTable Nat := fun i => if preset.getD i false then some 9 else none
  let ops ← (← (← field j "ops").getArr?).toList.mapM (fun o => do return (← o.getArr?).toList)
  let mut s : WSt := { w }
  let mut out : Array Json := #[]
  for op in ops do
    let (r, s') ← wOp op s
    s := s'
    let ev := if s.count > 0 then Json.arr (s.events.map toJson) else Json.null
    out := out.push (Json.arr #[encPy id r, ev, Json.arr s.unr])
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.DictSet
