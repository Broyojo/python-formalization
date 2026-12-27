import PyLean.TextLibs.Ta.StreamLaws

/-! The statement of `_Stream` for a gzip file. It has no proof. -/

namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B)

/-- An inflater: a new one, and what `decompress` with these bytes and this limit gives: data, `unconsumed_tail`, and the object after it -/
structure Infl (D : Type) where
  new : D
  run : D → B → Nat → B × B × D
/-- `z` is a whole raw deflate stream of `c`. `R d i o` says that the object has used `i` bytes of `z` and given `o` of `c`. For bytes, at least one, that go on with `z` and then with anything, and a limit from 1 on: a first part of the bytes is used and the others are the tail; the data go on with `c` and are not more than the limit; with
no byte used there are data; and bytes behind `z` are used only if all of `c` has been given then. -/
def Inflates {D : Type} (I : Infl D) (z c : B) : Prop := ∃ R : D → Nat → Nat → Prop, R I.new 0 0 ∧ ∀ d i o, R d i o → i ≤ z.length ∧ ∀ (b : B) (n : Nat), b ≠ [] → 0 < n → b.take (z.length - i) = (z.drop i).take b.length →
  ∃ j x d', I.run d b n = (x, b.drop j, d') ∧ j ≤ b.length ∧ x = (c.drop o).take x.length ∧ x.length ≤ n ∧ (j = 0 → x ≠ []) ∧ R d' (min (i + j) z.length) (o + x.length) ∧ (z.length < i + j → o + x.length = c.length)
/-- The file of the laws for "tar", and the inflater with its last tail -/
def gzW {D : Type} (I : Infl D) (fuel : Nat) : StW (Dev × D × B) Unit Unit Unit where
  read _ n := fun s => let k := min (match s.1.short with | k :: _ => k + 1 | [] => n.toNat) n.toNat; (.ok (s.1.rest.take k), ({ s.1 with rest := s.1.rest.drop k, short := s.1.short.tail }, s.2))
  close _ := pure ()
  openF _ _ := raise .modelFuel
  write _ _ := raise .modelFuel
  fspath _ := raise .modelFuel
  imp _ := pure ()
  make _ _ := fun s => (.ok (), (s.1, I.new, []))
  decompress _ b n := fun s => let r := I.run s.2.1 b n.toNat; (.ok r.1, (s.1, r.2.2, r.2.1))
  tail _ := fun s => (.ok s.2.2, s)
  needs _ := raise .modelFuel
  compress _ _ := raise .modelFuel
  flush _ := raise .modelFuel
  crc32 _ _ := 0
  isA _ _ := false
  time := raise .modelFuel
  fuel := fuel
def zstep {D : Type} (W : StW (Dev × D × B) Unit Unit Unit) (s : Stm Unit Unit Unit × Dev × D × B) (o : SOp) : Got × (Stm Unit Unit Unit × Dev × D × B) :=
  let g {α : Type} (f : α → Got) (r : Except PyExc α × (Stm Unit Unit Unit × Dev × D × B)) : Got × (Stm Unit Unit Unit × Dev × D × B) := match r with | (.ok a, s) => (f a, s) | (.error e, s) => (.exc e, s)
  match o with
  | .read n => g .bytes (stRead W (some n) s)
  | .seek p => g .num (stSeek W p s)
  | .tell => g .num (stTell s)
/-- The file has a header of ten bytes without flags, `z`, and at least one byte more (the checksum and the length are eight). For every size of a block from 1 on, all numbers of bytes that the reads give, and every list of `read`, `seek` and `tell`, the results are those of the data in memory. -/
def StreamGzLaw : Prop := ∀ (D : Type) (I : Infl D) (z c more six : B) (short : List Nat) (size fuel : Nat) (ops : List SOp), Inflates I z c → more ≠ [] → six.length = 6 → 0 < size → 20 + z.length + more.length + c.length < fuel →
  ∃ s, stInit (gzW I fuel) { tarArgs (cs "r") size with comptype := cs "gz" } ({}, { rest := [31, 139, 8, 0] ++ six ++ z ++ more, short }, I.new, []) = (.ok (), s) ∧ srun (zstep (gzW I fuel)) s ops = srun (Fwd c) 0 ops
end PyLean.TextLibs.Ta
