import PyLean.TextLibs.Aio.SelSock
import PyLean.TextLibs.Aio.WrongEvents

/-! Lib/asyncio/selector_events.py, CPython 3.15.2: sock_sendall() (:533-585) with a memoryview whose items have more than one byte -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The data 69 is a memoryview of N items with k bytes each, and 8 is memoryview(data). Its len() is N, and `view[i:]` has the N - i items behind the first i, none for a larger i: the object 70, whose number of bytes is the attribute "part" of the state. The socket 60 takes all that it is given: send() answers with the number of bytes. The list 65 is `pos`, whose one member is the attribute "pos" of the state, and "done" is there after fut.set_result(). `await fut` is an exception Waits: the coroutine has to wait. -/
def itemsW (N k : Nat) : World := ⟨fun c s =>
  let now := fun (v : V) (l : List (String × V)) => ((.ok v : Except X V), (s.put (l.map fun x => (cs x.1, x.2))).attrs)
  if c.fn = cs "getattr" then (match c.args with | [_, .str n] => now (V.list [.str n]) [] | _ => now .none [])
  else if c.fn = cs "len" then now (.int N) []
  else if c.fn = cs "memoryview" then now (.obj 8) []
  else if c.fn = cs "[]" then (match c.args with | [_, .cons _ (.cons (.int i) _)] => now (.obj 70) [("part", .int (((N - i.toNat) * k : Nat) : Int))] | _ => now ((s.attrs (cs "pos")).getD .none) [])
  else if c.fn = cs "[]=" then (match c.args with | [_, _, v] => now .none [("pos", v)] | _ => now .none [])
  else if c.fn = cs "await" then (.error (builtinX "Waits" [] []), s.attrs)
  else if target c = cs "send" then (match c.args with | [_, .obj 69] => now (.int ((N * k : Nat) : Int)) [] | [_, .obj 70] => now ((s.attrs (cs "part")).getD .none) [] | _ => now .none [])
  else if target c = cs "gettimeout" then now (.int 0) []
  else if target c = cs "done" then now (.bool false) []
  else if target c = cs "set_result" then now .none [("done", .bool true)]
  else if target c = cs "create_future" then now (.obj 61) []
  else if target c = cs "fileno" then now (.int 5) []
  else now .none [], fun _ _ => ([], none)⟩
/-- `await loop.sock_sendall(sock, data)` ends, with None, when the first send() has taken all bytes of data: for each number N of items and each number k of bytes in an item. -/
def SendAllEnds : Prop := ∀ (N k : Nat) (r : Except X V) (s : S), 0 < k → Gives (ssSendAll (me1, .obj 60, .obj 69)) (itemsW N k) s0 (r, s) → r = .ok .none
/-- 4 items of 4 bytes: send() says 16, len() says 4, and the coroutine waits for its future. -/
theorem sendAllEnds_refuted : ¬SendAllEnds := fun h => by
  have e : ((ssSendAll (me1, .obj 60, .obj 69)).run 40 (itemsW 4 4) s0).map (fun y => match y.1 with | .ok _ => true | .error _ => false) = some false := by decide +kernel
  cases r : (ssSendAll (me1, .obj 60, .obj 69)).run 40 (itemsW 4 4) s0 with
  | none => rw [r] at e; cases e
  | some y =>
    rw [r] at e; obtain ⟨x | v, s⟩ := y
    · cases h 4 4 _ s (by decide) ⟨40, r⟩
    · cases e
theorem next_ok {α β : Type} {m : L α} {k : α → L β} {w s v t y} (h : Gives m w s (.ok v, t)) : Gives (m >>= k) w s y ↔ Gives (k v) w t y := by
  rw [gives_bind]; exact ⟨fun ⟨r, a, b⟩ => by cases gives_one a h; exact b, fun b => ⟨_, h, b⟩⟩
theorem try_ok {α : Type} {m : L α} {c w s v t} (h : Gives m w s (.ok v, t)) : Gives (tryL m c) w s (.ok (.inr v), t) := by
  obtain ⟨n, h⟩ := h; exact ⟨n, by show (m.run n w s).map _ = _; rw [h]; rfl⟩
/-- And it waits for ever. In any world, a call of _sock_sendall(fut, sock, view, pos) after all bytes were sent, for a view of N > 0 items with k > 1 bytes each: fut is not done, pos[0] is N * k, the part view[N * k:] is x, send(x) takes 0 bytes (there are none), and len(view) is N. Then the call stores N * k in pos[0] once more and gives None; the future gets no result. s1 to s6 are the states between these calls. -/
def SendAllSpins : Prop := ∀ (a : SockSendBy) (N k : Nat) (w : World) (g x : V) (s s1 s2 s3 s4 s5 s6 : S) (y : R V), 0 < N → 1 < k → Gives (askB a.fut "done" [] []) w s (.ok false, s1) → itemGet a.pos (.int 0) w s1 = (.ok (.int ((N * k : Nat) : Int)), s2) →
  Gives (rd a.sock "send") w s2 (.ok g, s3) → cutM a.view (.int ((N * k : Nat) : Int)) w s3 = (.ok x, s4) → Gives (app g [x] []) w s4 (.ok (.int 0), s5) → lenZ a.view w s5 = (.ok (N : Int), s6) →
  (Gives (ssSendMore a) w s y ↔ ItemSet a.pos (.int 0) (.int ((N * k : Nat) : Int)) w s6 y fun s => y = (.ok .none, s))
theorem sendAllSpins : SendAllSpins := fun a N k w g x s s1 s2 s3 s4 s5 s6 y hN hk h1 h2 h3 h4 h5 h6 => by
  have ne : ¬((N * k : Nat) : Int) = (N : Int) := by have : N * 2 ≤ N * k := Nat.mul_le_mul_left N hk; omega
  have q : sameVal (.int ((N * k : Nat) : Int)) (.int (N : Int)) = false := by
    cases r : sameVal (.int ((N * k : Nat) : Int)) (.int (N : Int)) with
    | false => rfl
    | true =>
      refine absurd ?_ ne
      rcases sameVal_iff.2 r with ⟨t, h, _⟩ | ⟨h, _⟩ | ⟨q, a, b⟩
      · exact nomatch (show (none : Option T) = some t from h)
      · exact V.int.inj h
      · exact Rat.intCast_inj.1 (show (((N * k : Nat) : Int) : Rat) = ((N : Int) : Rat) from Option.some.inj (a.trans b.symm))
  have sent : Gives (do let g ← rd a.sock "send"; let x ← lift (cutM a.view (.int ((N * k : Nat) : Int))); app g [x] [] >>= fun n => return n) w s2 (.ok (.int 0), s5) :=
    (next_ok h3).2 ((next_ok (gives_lift.1 h4.symm)).2 ((next_ok h5).2 (gives_pure.1 rfl)))
  have plus : plusM "+=" (.int ((N * k : Nat) : Int)) (.int 0) w s5 = (.ok (.int ((N * k : Nat) : Int)), s5) := by
    show (_, _) = (_, _); exact congrArg (fun i => ((.ok (.int i) : Except X V), s5)) (Int.add_zero _)
  have eq : eqNum (.int ((N * k : Nat) : Int)) (N : Int) w s6 = (.ok (.bool false), s6) := by
    show ((.ok (.bool (sameVal _ _)) : Except X V), s6) = _; rw [q]
  unfold ssSendMore
  rw [next_ok h1, ite_eq_right Bool.false_ne_true, next_ok (gives_lift.1 h2.symm), next_ok (try_ok sent)]
  dsimp only
  rw [next_ok (gives_lift.1 plus.symm), next_ok (gives_lift.1 h6.symm), next_ok (gives_lift.1 eq.symm), next_ok (v := false) (t := s6) (gives_lift.1 rfl), ite_eq_right Bool.false_ne_true]
  refine Iff.symm ?_
  exact step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
