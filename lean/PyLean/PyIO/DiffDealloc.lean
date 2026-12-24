import PyLean.PyIO.DiffBuffered
import PyLean.PyIO.BufDealloc

/-! Difftest handler for the deallocation of the C buffered objects (`buffered_dealloc`,
`bufferedrwpair_dealloc`, `PyIO/BufDealloc.lean`): `buf_cdel` and `rwpair_del` cases of
`difftest/pyio_dealloc_diff.py`. -/

namespace PyLean.PyIO

open Lean PyLean PyLean.Diff PyLean.PyIO.Share

def encDelEv : DelEv → Json
  | .rep (.fin k msg) => Json.arr #[toJson "unr", toJson k.e.className, toJson k.e.message,
      (match k.ctx with
        | none => Json.null
        | some c => Json.arr #[toJson c.className, toJson c.message]),
      (match msg with
        | none => Json.null
        | some t => toJson (String.ofList (t.map Char.ofNat)))]
  | .rep (.wr e) => Json.arr #[toJson "unrw", toJson e.className, toJson e.message]
  | .cb i a => Json.arr #[toJson "wr", toJson i, toJson a]
  | .mark 100 => Json.arr #[toJson "kept"]
  | .mark 101 => Json.arr #[toJson "released"]
  | .mark n => Json.arr #[toJson "mark", toJson n]

/-- The harness's hooks: `sys.unraisablehook` logs; the raw, the dict and the type are still
referenced elsewhere (the harness holds the raw; the dict holds nothing with a finalizer; the
type is static), so dropping them runs nothing. -/
def delHooksD : BufDelHooks (List DelEv) := ⟨fun d w => w ++ [.rep d], id, id, id⟩

/-- The weak references the harness makes, in creation order `i, i+1, ...` (a flag: the callback
raises `RuntimeError('cb<i>')`), as the newest-first list `PyObject_ClearWeakRefs` walks. -/
def wrList {W : Type} (mk : Nat → Option PyExc → BWRef W) : Nat → List Bool → List (BWRef W)
  | _, [] => []
  | i, b :: t => wrList mk (i + 1) t ++ [mk i (if b then some (.named "RuntimeError" s!"cb{i}") else none)]

def countDW (l : List RCall) : Nat := (l.filter (· == .deallocWarn none)).length

def encLog (r : Raw) : Json := Json.arr (r.log.map (encRCall false)).toArray

def runDealloc (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "buf_cdel" => some do
    let raw ← getRaw j
    let kind ← getNat j "kind"
    let size ← getInt j "size"
    let ops ← (← (← field j "ops").getArr?).toList.mapM getBfOp
    let wrs ← (← (← field j "wrs").getArr?).toList.mapM Json.getBool?
    let keep ← getBool j "keep"
    match runC kind raw size ops with
    | .done s rs =>
      -- the harness drops its own reference to the object before deleting it, which disarms
      -- the hooks
      let s := { s with raw := { s.raw with hooks := [] } }
      let R := stepC (reFuel raw + 1)
      let wl := wrList cbW 1 wrs
      let n0 := countDW s.raw.log
      -- the harness raw keeps the `source` its `_dealloc_warn` receives during the deletion
      let kept : BufS → Bool := fun s1 => keep && decide (countDW s1.raw.log > n0)
      let o := bufferedDealloc delHooksD false kept wl R s []
      let (sF, ev) :=
        if o.s.crashed || o.freed then (o.s, o.w) else
          -- resurrected: the harness notes it and releases the object, which is now finalized
          let o2 := bufferedDealloc delHooksD true kept wl R o.s (o.w ++ [.mark 100])
          (o2.s, o2.w ++ [.mark 101])
      if sF.crashed then return Json.mkObj [("ok", Json.null), ("crash", Json.bool true)]
      return Json.mkObj [("ok", Json.arr (rs.map (encPy bVal)).toArray), ("log", encLog sF.raw),
        ("data", toJson sF.raw.data), ("pos", toJson sF.raw.pos), ("ev", Json.arr (ev.map encDelEv).toArray)]
    | other => return encOutcome false (·.raw) other
  | "rwpair_del" => some do
    let rr ← getRaw (← field j "r")
    let rw ← getRaw (← field j "w")
    let size ← getInt j "size"
    let ops ← (← (← field j "ops").getArr?).toList.mapM (fun o => do
      let side ← getStr o "side"
      let op ← getBfOp o
      pure (side == "r", op))
    let wrs ← (← (← field j "wrs").getArr?).toList.mapM Json.getBool?
    let R := stepC 2
    let failed := Json.mkObj [("initfail", Json.bool true)]
    let s0r : BufS := { (default : BufS) with raw := rr, readable := true, writable := false, allocLimit := testAllocLimit }
    let s0w : BufS := { (default : BufS) with raw := rw, readable := false, writable := true, allocLimit := testAllocLimit }
    -- `_io_BufferedRWPair___init___impl`, bufferedio.c:2279-2298: the two checks, then the two
    -- constructors (after the `buffer_size` converter)
    let (s1r, a) := (do let a ← BC2.inquiryObj .readable Raw.canRead; BC2.checkInq a "File or stream is not readable." : BM Unit) R s0r
    if a matches .error _ then return failed
    let (s1w, b) := (do let a ← BC2.inquiryObj .writable Raw.canWrite; BC2.checkInq a "File or stream is not writable." : BM Unit) R s0w
    if b matches .error _ then return failed
    if (argSsize size) matches .error _ then return failed
    let (s2r, c) := BC2.init 0 size R s1r
    if c matches .error _ then return failed
    let (s2w, d) := BC2.init 1 size R s1w
    if d matches .error _ then return failed
    let (sr, sw, rs) := ops.foldl (fun (acc : BufS × BufS × List (Py Val)) (o : Bool × BfOp) =>
      let (sr, sw, rs) := acc
      if o.1 then let (sr, r) := R o.2 sr; (sr, sw, rs ++ [r])
      else let (sw, r) := R o.2 sw; (sr, sw, rs ++ [r])) (s2r, s2w, [])
    let (fr, fw, ev) := rwpairDealloc (pairSidesHooks R) (wrList cbP 1 wrs) (sr, sw, [])
    return Json.mkObj [("ok", Json.arr (rs.map (encPy bVal)).toArray), ("logr", encLog fr.raw),
      ("logw", encLog fw.raw), ("ev", Json.arr (ev.map encDelEv).toArray)]
  | _ => none

end PyLean.PyIO
