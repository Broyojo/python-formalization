import PyLean.CoreLibs.HttpMod.StateLaws
import PyLean.CoreLibs.HttpMod.Small

/-! An outside that has all that the laws about bodies ask of one: a file in memory, and a socket that keeps what it is sent. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- What is still in the file; what the socket has got; the items of the iterator. -/
def inFile (e : Sm) : Bytes := e.inp.flatten
def gotten (e : Sm) : Bytes := e.log.map Prod.fst
def itemsLeft (e : Sm) : List Bytes := e.items.map fun v => match v with | .bytes b => b | _ => []
def keepFrom (n : Nat) (e : Sm) : Sm := { e with inp := [(inFile e).drop n] }
def F (fuel : Nat) : World Sm Nat := { T with
  maxLine := 65536, maxHeaders := 100, minBuf := 1048576, fuel := fuel
  readline := fun _ n e => let l := (upto (inFile e)).take n.toNat; (.ok l, keepFrom l.length e)
  read := fun _ n e => match n with
    | some n => (.ok ((inFile e).take n.toNat), keepFrom n.toNat e)
    | none => (.ok (inFile e), { e with inp := [] })
  read1 := fun _ n e => (.ok ((inFile e).take n.toNat), keepFrom n.toNat e)
  peek := fun _ _ e => (.ok (inFile e), e)
  readinto := fun _ n e => (.ok ((inFile e).take n, ((inFile e).take n).length), keepFrom n e)
  close := fun _ e => (.ok (), e)
  auditSend := fun _ e => (.ok (), e)
  sendall := fun _ v e => match v with
    | .bytes b => (.ok (), { e with log := e.log ++ b.map fun c => (c, []) })
    | _ => (.ok (), e)
  iter := fun _ e => (.ok 95, e)
  next := fun _ e => (.ok ((itemsLeft e).head?.map V.bytes), { e with items := e.items.tail }) }
theorem inFile_keep (n : Nat) (e : Sm) : inFile (keepFrom n e) = (inFile e).drop n := by simp [inFile, keepFrom]
theorem stream_F (fuel u : Nat) : Stream (F fuel) u inFile where
  readline n e := ⟨_, rfl, inFile_keep _ _⟩
  read n e := ⟨_, rfl, inFile_keep _ _⟩
  readAll e := ⟨_, rfl, rfl⟩
  read1 n e := ⟨_, _, rfl, by rw [List.length_take]; exact Nat.min_le_left _ _, by rw [inFile_keep]; exact (List.take_append_drop _ _).symm, fun h => List.take_eq_nil_iff.1 h⟩
  peek n e := ⟨_, [], _, rfl, rfl, by simp, id⟩
  readinto n e := ⟨_, rfl, inFile_keep _ _⟩
  close e := ⟨_, rfl, rfl⟩
theorem sink_F (fuel u it : Nat) : Sink (F fuel) u it gotten itemsLeft where
  send b e := ⟨_, rfl, by simp [gotten, Function.comp_def], rfl⟩
  audit v e := ⟨_, rfl, rfl, rfl⟩
  next e := ⟨_, rfl, rfl, by simp [itemsLeft]⟩
/-- The laws about bodies are about something: there is a file, with any bytes in it, and a socket, with any items for a body, for which what they ask holds. -/
def LawsApply : Prop := ∀ (w : Bytes) (l : List Bytes), ∃ (W : World Sm Nat) (rest out : Sm → Bytes) (items : Sm → List Bytes) (e : Sm),
  Stream W 70 rest ∧ Sane W ∧ rest e = w ∧ w.length < W.fuel ∧ Sink W 60 95 out items ∧ items e = l ∧ l.length < W.fuel ∧ W.hasRead 23 = false ∧ W.nbytes 23 = none ∧ ∀ e, W.iter (.other 23) e = (.ok 95, e)
theorem lawsApply : LawsApply := fun w l => ⟨F (w.length + l.length + 1), inFile, gotten, itemsLeft, { inp := [w], items := l.map V.bytes }, stream_F _ _, ⟨(by decide : 2 ≤ 65536), (by decide : 0 < 1048576)⟩, by simp [inFile], by show w.length < w.length + l.length + 1; omega,
  sink_F _ _ _, by simp [itemsLeft, Function.comp_def], by show l.length < w.length + l.length + 1; omega, (by decide : T.hasRead 23 = false), (by decide : T.nbytes 23 = none), fun _ => rfl⟩

end PyLean.CoreLibs.HttpMod
