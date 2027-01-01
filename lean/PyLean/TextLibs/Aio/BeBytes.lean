import PyLean.TextLibs.Aio.WrongBind

/-! Lib/asyncio/base_events.py:1301-1324, CPython 3.15.2: what the peer gets from _sendfile_fallback() when the transport holds the views that it was given -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A file with the bytes F of which readinto() gives at most k at a time, one buffer, whose first n bytes are the view `.obj (100 + n)`, and a transport whose write() puts the view that it is given into its queue, as `_SelectorSocketTransport.write()` does with what it cannot send at once (Lib/asyncio/selector_events.py:1089-1096). In the state: the buffer, the number of the bytes that were read, and the queue. drain() does not wait. -/
def viewBytesW (F : List Nat) (k : Nat) : World := ⟨fun c s =>
  let held := fun n => ((s.attrs (cs n)).bind V.members).getD []
  let now := fun (v : V) (l : List (String × V)) => ((.ok v : Except X V), (s.put (l.map fun x => (cs x.1, x.2))).attrs)
  if c.fn = cs "getattr" then (match c.args with | [_, .str n] => now (V.list [.str n]) [] | _ => now .none [])
  else if c.fn = cs "bytearray" then now (.obj 7) [("buffer", .nil)]
  else if c.fn = cs "memoryview" then now (.obj 8) []
  else if c.fn = cs "_SendfileFallbackProtocol" then now (.obj 2) []
  else if c.fn = cs "[]" then (match c.args with | [_, .cons _ (.cons _ (.cons (.int n) _))] => now (.obj (100 + n.toNat)) [] | _ => now .none [])
  else if target c = cs "run_in_executor" then now (.obj 4) []
  else if target c = cs "write" then now .none [("queue", V.list (held "queue" ++ c.args.drop 1))]
  else if target c = cs "drain" ∨ target c = cs "restore" then now (.obj 5) []
  else if c.fn = cs "await" ∧ c.args = [.obj 4] then
    let pos := (held "read").length
    let new := ((F.drop pos).take k).map fun (b : Nat) => V.int b
    now (.int new.length) [("buffer", V.list (new ++ (held "buffer").drop new.length)), ("read", V.list (held "read" ++ new))]
  else now .none [], fun _ _ => ([], none)⟩
/-- What the peer gets when the transport sends its queue behind the run: for each view what stands in the buffer by then -/
def peerGets (s : S) : List V := (((s.attrs (cs "queue")).bind V.members).getD []).flatMap fun v => match v with | .obj n => ((((s.attrs (cs "buffer")).bind V.members).getD []).take (n - 100)) | _ => []
/-- `_sendfile_fallback(transp, file, 0, None)` sends the bytes of the file: for each file that is not longer than the high-water mark of a transport (64 KiB), so that drain() does not wait, and each amount of bytes that readinto() gives at a time. -/
def FallbackSends : Prop := ∀ (F : List Nat) (k : Nat) (v : V) (s : S), 0 < k → k ≤ 16384 → F.length ≤ 65536 → Gives (ckWire ⟨me1, .obj 11, .obj 12, .int 0, .none⟩) (viewBytesW F k) s0 (.ok v, s) → peerGets s = F.map fun (b : Nat) => V.int b
/-- Two blocks, of the bytes 1 and 2: the peer gets 2 and 2. -/
theorem fallbackSends_refuted : ¬FallbackSends := fun h => by
  have e : ((ckWire ⟨me1, .obj 11, .obj 12, .int 0, .none⟩).run 40 (viewBytesW [1, 2] 1) s0).map (fun y => ((match y.1 with | .ok v => some v | .error _ => none), peerGets y.2)) = some (some (.int 2), [.int 2, .int 2]) := by decide +kernel
  cases r : (ckWire ⟨me1, .obj 11, .obj 12, .int 0, .none⟩).run 40 (viewBytesW [1, 2] 1) s0 with
  | none => rw [r] at e; cases e
  | some y =>
    rw [r] at e; obtain ⟨x | v, s⟩ := y
    · cases e
    · have g := h [1, 2] 1 v s (by decide) (by decide) (by decide) ⟨40, r⟩
      have q : peerGets s = [.int 2, .int 2] := congrArg Prod.snd (Option.some.inj e)
      rw [q] at g; revert g; decide
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
