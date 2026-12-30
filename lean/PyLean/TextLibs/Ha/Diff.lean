import PyLean.TextLibs.Ha.Rest
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases `mpheap.run` of difftest/textlibs_mpheap.py: a heap with any tables, and a list of calls of its methods, one after the other on the same heap. After each call come its outcome and all tables. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Dom (ix)

def gi (j : Json) : Except String Int := fromJson? j
def gl {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
def gp (j : Json) : Except String (Int × Int) := do return (← gi (← ix j 0), ← gi (← ix j 1))
/-- A value; {"p": [a, k, b]} is the int a * 10 ** k + b. -/
def gv (j : Json) : Except String V := match j.getObjVal? "p" with
  | .ok p => do return .int ((← gi (← ix p 0)) * 10 ^ (← gi (← ix p 1)).toNat + (← gi (← ix p 2)))
  | _ => rv j
def ga (j : Json) : Except String Arena := do return ⟨(← gi (← ix j 0)).toNat, ← gi (← ix j 1)⟩
def gb (j : Json) : Except String Blk := do return ⟨← ga (← ix j 0), ← gi (← ix j 1), ← gi (← ix j 2)⟩
def gitem (j : Json) : Except String Item := match j.getObjVal? "b" with | .ok b => .blk <$> gb b | _ => .other <$> gv j
def tabOf {α β : Type} [DecidableEq α] (l : List (α × β)) : Tab α β := l.foldl (fun t p => t.set p.1 p.2) fun _ => none
/-- A pair of a key and what stands for it -/
def gk {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do return (← f (← ix j 0), ← g (← ix j 1))
def gend (j : Json) : Except String (Arena × Int) := do return (← ga (← ix j 0), ← gi (← ix j 1))

/-- The keys at which the tables are looked at: the arenas, numbers and lengths that came up so far -/
structure Keys where
  as : List Arena := []
  ns : List Int := []
  ls : List Int := []
def Keys.blk (k : Keys) (b : Blk) : Keys := ⟨k.as.insert b.arena, (k.ns.insert b.start).insert b.stop, k.ls.insert (b.stop - b.start)⟩
def Keys.more (k : Keys) (h : Heap) : Keys :=
  let k := { k with as := h.arenas.foldl (fun l a => l.insert a) k.as, ls := h.lengths.foldl (fun l a => l.insert a) k.ls }
  let k := k.ls.foldl (fun k n => ((h.lenToSeq n).getD []).foldl Keys.blk k) k
  k.as.foldl (fun k a => ((h.allocated a).getD []).foldl (fun k p => k.blk ⟨a, p.1, p.2⟩) k) k

def ja (a : Arena) : Json := toJson [toJson a.id, toJson a.size]
def jb (b : Blk) : Json := toJson [ja b.arena, toJson b.start, toJson b.stop]
def jp (p : Int × Int) : Json := toJson [p.1, p.2]
def jitem : Item → Json | .blk b => Json.mkObj [("b", jb b)] | .other v => jv v
def jexc : Exc → Json
  | .block a x => toJson [toJson "block", ja a, toJson x] | .len l => toJson [toJson "len", toJson l] | .pair s e => toJson [toJson "pair", toJson s, toJson e]
  | .arena a => toJson [toJson "arena", ja a] | .notInList => toJson ["ValueError", "list.remove(x): x not in list"] | .assertion => toJson ["AssertionError", ""]
  | .x e => toJson [jt (e.mro.headD []), jt e.text]
def jasked : Asked → Json | .info n => toJson [toJson "info", toJson n] | .arena n => toJson [toJson "arena", toJson n]
/-- All of a heap -/
def dump (k : Keys) (h : Heap) : Json := Json.mkObj [("last", toJson h.lastpid), ("locked", toJson h.locked), ("size", toJson h.size), ("lengths", toJson h.lengths), ("arenas", toJson (h.arenas.map ja)), ("pending", toJson (h.pending.map jitem)), ("mallocs", toJson h.mallocs), ("frees", toJson h.frees),
  ("asked", toJson (h.asked.map jasked)),
  ("seqs", toJson (((k.ls.mergeSort (· ≤ ·)).filterMap fun n => (h.lenToSeq n).map fun l => toJson [toJson n, toJson (l.map jb)]))),
  ("starts", toJson (sorted k.as |>.flatMap fun a => (k.ns.mergeSort (· ≤ ·)).filterMap fun n => (h.startTo (a, n)).map fun b => toJson [ja a, toJson n, jb b])),
  ("stops", toJson (sorted k.as |>.flatMap fun a => (k.ns.mergeSort (· ≤ ·)).filterMap fun n => (h.stopTo (a, n)).map fun b => toJson [ja a, toJson n, jb b])),
  ("used", toJson ((sorted k.as).filterMap fun a => (h.allocated a).map fun l => toJson [ja a, toJson ((l.mergeSort fun p q => p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)).map jp)]))]
where sorted (l : List Arena) : List Arena := l.mergeSort fun a b => a.id < b.id || (a.id == b.id && a.size ≤ b.size)

def gx (j : Json) : Except String X := do return builtinX (← (← ix j 0).getStr?) (← gl (·.getStr?) (← ix j 1)) (cs (← (← ix j 2).getStr?))
def genv (j : Json) : Except String Env := do
  let info ← match j.getObjVal? "info" with | .ok e => some <$> gx e | _ => pure none
  let make ← match j.getObjVal? "make" with | .ok (.arr a) => Except.error <$> gx (.arr a) | .ok i => (fun i => Except.ok i.toNat) <$> gi i | _ => throw "no answer of Arena()"
  let t ← match j.getObjVal? "fmt" with | .ok t => cs <$> t.getStr? | _ => pure []
  return { pid := ← gi (← j.getObjVal? "pid"), info, make, fmt := fun _ => t }
def ok1 {α : Type} (f : α → Json) (r : Rz α) : Json × Heap := (match r.1 with | .ok a => Json.mkObj [("ok", f a)] | .error e => Json.mkObj [("exc", jexc e)], r.2)
def unit : Unit → Json := fun _ => .null
/-- One call -/
def call1 (h : Heap) (j : Json) : Except String (Option (Json × Heap) × List Blk) := do
  let env ← genv j
  let a := j.getObjVal? "a"
  match ← (← j.getObjVal? "f").getStr? with
  | "init" => let n ← (match a with | .ok n => some <$> gi n | _ => pure none : Except String (Option Int)); return (some (.null, { init env n with asked := h.asked }), [])
  | "roundup" => let p ← gp (← a); return (some (toJson (roundup p.1 p.2), h), [])
  | "newArena" => let r := newArena env (← gi (← a)) h; return (some (ok1 jb r), r.1.toOption.toList)
  | "discardArena" => return (some (ok1 unit (discardArena (← ga (← a)) h)), [])
  | "mallocIn" => return (some (ok1 jb (mallocIn env (← gi (← a)) h)), [])
  | "addFree" => let b ← gb (← a); return (some (ok1 unit (addFree b h)), [b])
  | "absorb" => let b ← gb (← a); return (some (ok1 jp (absorb b h)), [b])
  | "removeAllocated" => let b ← gb (← a); return (some (ok1 unit (removeAllocated b h)), [b])
  | "freePending" => return (some (ok1 unit (freePending h)), h.pending.filterMap fun | .blk b => some b | _ => none)
  | "free" => let i ← gitem (← a); return (some (ok1 unit (free env i h)), match i with | .blk b => [b] | _ => [])
  | "malloc" => let r := malloc env (← gv (← a)) h; return (r.map (ok1 jb), match r with | some (.ok b, _) => [b, ⟨b.arena, 0, b.arena.size⟩] | _ => [])
  | s => throw s!"no function {s}"
def calls : Heap → Keys → List Json → List Json → Except String (List Json)
  | _, _, [], out => return out.reverse
  | h, k, j :: l, out => do
    -- the lock is taken or given back between two calls
    match (← j.getObjVal? "f").getStr? with
    | .ok "lock" => return ← calls { h with locked := true } k l out
    | .ok "unlock" => return ← calls { h with locked := false } k l out
    | _ => pure ()
    let (r, bs) ← call1 h j
    match r with
    | none => return (toJson "waits" :: out).reverse
    | some (a, h') =>
      let k := ((bs.foldl Keys.blk k).more h).more h'
      calls h' k l (toJson (dump k h').compress :: a :: out)
def run (j : Json) : Except String Json := do
  let s ← j.getObjVal? "h"
  let g := fun n => s.getObjVal? n
  let seqs ← gl (gk gi (gl gb)) (← g "seqs"); let starts ← gl (gk gend gb) (← g "starts"); let stops ← gl (gk gend gb) (← g "stops")
  let h : Heap := { lastpid := ← gi (← g "last"), locked := ← fromJson? (← g "locked"), size := ← gi (← g "size"), lengths := ← gl gi (← g "lengths"), lenToSeq := tabOf seqs, startTo := tabOf starts, stopTo := tabOf stops, allocated := tabOf (← gl (gk ga (gl gp)) (← g "used")), arenas := ← gl ga (← g "arenas"), pending := ← gl gitem (← g "pending"), mallocs := ← gi (← g "mallocs"), frees := ← gi (← g "frees") }
  let k : Keys := { as := ← gl ga (← g "as"), ns := ((starts ++ stops).map (·.1.2)).eraseDups, ls := (seqs.map (·.1)).eraseDups }
  let k := ((seqs.flatMap (·.2)) ++ (starts ++ stops).map (·.2)).foldl Keys.blk k
  return Json.mkObj [("ok", toJson (← calls h (k.more h) (← gl pure (← j.getObjVal? "calls")) []))]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
