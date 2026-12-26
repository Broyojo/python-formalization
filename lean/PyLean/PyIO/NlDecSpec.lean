import PyLean.PyIO.NlDecObj
import PyLean.PyIO.NewlineProps

/-! What `_PyIncrementalNewlineDecoder_decode` gives, for every wrapped decoder, input, `final` and state. -/

namespace PyLean.PyIO.NlC

open PyLean

/-- The text that is looked at: `t` with a pending `\r` in front. -/
def joined (pending final : Bool) (t : List Nat) : List Nat := if pending && (final || !t.isEmpty) then 13 :: t else t

/-- Whether its last `\r` is held back. -/
def holds (final : Bool) (u : List Nat) : Bool := !final && u.getLast? == some 13

/-- A text with a `\r`, as far as this function looks: a byte 13 in it (which a character such as U+010D has too), or any
newline but `\n` seen before. Only such a text is translated, and then into a new string. -/
def looksCr (seen : NlKinds) (v : List Nat) : Bool :=
  !v.isEmpty && (seen.cr || seen.crlf || memHas v 13)

/-- What it does to the state and what it returns once the wrapped decoder has given the string `o` with the text `t`. -/
def Given {σ : Type} (W : NW σ) (final : Bool) (o : Ref) (t : List Nat) (s : NSt σ) (r : Py Out × NSt σ) : Prop :=
  let u := joined s.pendingcr final t
  let v := if holds final u then u.dropLast else u
  let pendingcr := holds final u || (s.pendingcr && !(final || !t.isEmpty))
  let s1 := { s with pendingcr := s.pendingcr && !(final || !t.isEmpty) }
  let s2 := { s with pendingcr := pendingcr }
  -- an allocation fails: a `MemoryError`, and what was done to `pendingcr` before stays
  if u ≠ t ∧ W.alloc .prefixed s = false then r = (.error memoryError, s)
  else if holds final u ∧ W.alloc .held s1 = false then r = (.error memoryError, s1)
  else if s.translate ∧ looksCr s.seennl v ∧ (W.alloc .buffer s2 = false ∨ W.alloc .translated s2 = false) then
    r = (.error memoryError, s2)
  else
    -- the newlines of `v` are recorded, and `v` comes back, translated if asked for
    r.2 = { s2 with seennl := s.seennl.union (nlKinds v) } ∧
    ∃ out, r.1 = .ok out ∧ out.text W = (if s.translate then translateNl v else v) ∧
      -- the very object, when nothing was put in front, held back or translated
      out = if s.translate ∧ looksCr s.seennl v then .made (translateNl v) else if u = t ∧ holds final u = false then .same o else .made v

/-- `_PyIncrementalNewlineDecoder_decode`: before `__init__` a `ValueError`; then the wrapped decoder's `decode(input, final)`,
or the input itself when it is `None`; its exception goes out; anything but a string is a `TypeError`. The state is the one that
call left. -/
def DecodeIs (f : ∀ {σ : Type}, NW σ → Ref → Int → NSt σ → Res σ) : Prop :=
  ∀ (σ : Type) (W : NW σ) (input : Ref) (final : Int) (s : NSt σ), ∃ r, f W input final s = some r ∧
    if s.inited = false then r = (.error uninitErr, s)
    else
      let c : Py Ref × NSt σ := match s.decoder with
        | none => (.ok input, s)
        | some d => W.decode d input (final != 0) s
      match c with
      | (.error e, s) => r = (.error e, s)
      | (.ok o, s) =>
        match W.text o with
        | none => r = (.error (notStrErr (W.typeName o)), s)
        | some t => Given W (final != 0) o t s r

/-- With a wrapped decoder that is `None` and enough memory, `io.IncrementalNewlineDecoder` and the one of `_pyio` give the same
text and leave the same `pendingcr` and `seennl`. -/
def DecodeTwins : Prop :=
  ∀ (σ : Type) (W : NW σ) (input : Ref) (t : List Nat) (final : Int) (s : NSt σ),
    s.inited = true → s.decoder = none → W.text input = some t → (∀ x s, W.alloc x s = true) →
    ∃ o s' d', nlDecode W input final s = some (.ok o, s') ∧
      NP.decode ⟨none, s.translate, s.pendingcr, s.seennl⟩ t (final != 0) =
        .ok (d', o.text W) ∧
      s' = { s with pendingcr := d'.pendingcr, seennl := d'.seennl }

end PyLean.PyIO.NlC
