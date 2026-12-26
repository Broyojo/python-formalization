import PyLean.PyIO.NlTape

/-!
Wrong functions that the statements about the newline code of `Modules/_io/textio.c` reject, at least three for each function,
most of them ones that an earlier statement let through.
-/

namespace PyLean.PyIO.NlC

open PyLean

theorem wrongFindControlChar :
    -- always `NULL`; the last one; the start not looked at; the end for a character that is not there; `\n` for any character
    ¬FindControlCharIs (fun _ _ _ _ => some none) ∧
    ¬FindControlCharIs (fun k s i ch => (findControlChar k s i ch).map fun
      | some p => some (s.length - 1 - ((s.reverse.findIdx? (· == ch)).getD p))
      | none => none) ∧
    ¬FindControlCharIs (fun k s _ ch => findControlChar k s 0 ch) ∧
    ¬FindControlCharIs (fun k s i ch => (findControlChar k s i ch).map fun r => some (r.getD s.length)) ∧
    ¬FindControlCharIs (fun k s i _ => findControlChar k s i 10) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (findControlChar_unique h 1 [10] 0 10 (by decide) (by decide)) (by decide)
  · exact absurd (findControlChar_unique h 1 [10, 10] 0 10 (by decide) (by decide)) (by decide)
  · exact absurd (findControlChar_unique h 2 [10, 300] 1 10 (by decide) (by decide)) (by decide)
  · exact absurd (findControlChar_unique h 1 [97] 0 10 (by decide) (by decide)) (by decide)
  · exact absurd (findControlChar_unique h 1 [13, 10] 0 13 (by decide) (by decide)) (by decide)

theorem crlfOk : NlOk [13, 10] := ⟨by decide, by decide⟩

theorem wrongFindLineEnding :
    -- never found; `*consumed` always the length; `*consumed` one short whenever `readnl` has two characters; `*consumed`
    -- written on success too; a `\r\n` cut in two in universal mode; only the first character of `readnl` looked at; the end
    -- without the line ending
    ¬FindLineEndingIs (fun _ _ _ _ s _ => some ⟨-1, s.length⟩) ∧
    ¬FindLineEndingIs (fun t u nl k s c => (findLineEnding t u nl k s c).map fun r => if r.ret = -1 then ⟨-1, s.length⟩ else r) ∧
    ¬FindLineEndingIs (fun t u nl k s c => (findLineEnding t u nl k s c).map fun r =>
      if r.ret = -1 then ⟨-1, s.length - (nl.length - 1)⟩ else r) ∧
    ¬FindLineEndingIs (fun t u nl k s c => (findLineEnding t u nl k s c).map fun r => ⟨r.ret, r.ret⟩) ∧
    ¬FindLineEndingIs (fun t u nl k s c => (findLineEnding t u nl k s c).map fun r =>
      if u ∧ r.ret ≥ 2 ∧ s[(r.ret - 2).toNat]? = some 13 then ⟨r.ret - 1, r.consumed⟩ else r) ∧
    ¬FindLineEndingIs (fun t u nl k s c => findLineEnding t u (nl.take 1) k s c) ∧
    ¬FindLineEndingIs (fun t u nl k s c => (findLineEnding t u nl k s c).map fun r => if r.ret > 0 then ⟨r.ret - 1, r.consumed⟩ else r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (findLineEnding_unique h true false [10] 1 [10] 0 (by simp)) (by decide)
  · exact absurd (findLineEnding_unique h false false [13, 10] 1 [97, 13] 0 fun _ _ => crlfOk) (by decide)
  · exact absurd (findLineEnding_unique h false false [13, 10] 1 [97, 97] 0 fun _ _ => crlfOk) (by decide)
  · exact absurd (findLineEnding_unique h true false [10] 1 [10] 0 (by simp)) (by decide)
  · exact absurd (findLineEnding_unique h false true [10] 1 [13, 10] 0 (by simp)) (by decide)
  · exact absurd (findLineEnding_unique h false false [13, 10] 1 [13, 97] 0 fun _ _ => crlfOk) (by decide)
  · exact absurd (findLineEnding_unique h true false [10] 1 [10] 0 (by simp)) (by decide)

/-- A state before a call, with this script. -/
def at0 (script : List Turn := []) (pending : Bool := false) (seen : NlKinds := sawNone) (translate : Bool := true)
    (inited : Bool := true) : NSt TT :=
  ⟨inited, if script.isEmpty then none else some 0, translate, pending, seen, (script, [])⟩

/-- Objects: `a\r`, `\nb`, the empty string, U+010D, no string, `a`. -/
def six : List TObj := [.text [97, 13], .text [10, 98], .text [], .text [269], .other "int", .text [97]]

theorem wrongNlDecode :
    -- the input itself; no `ValueError` before `__init__`; anything taken for a string; a pending `\r` lost; a last `\r` let
    -- out; `seennl` not recorded; no translation; `final` not given to the decoder; the state from before the call; a new string
    -- each time; the result of a failed allocation returned
    ¬DecodeIs (fun {_} _ i _ s => some (.ok (.same i), s)) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode W i f { s with inited := true }) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode { W with text := fun o => some ((W.text o).getD []) } i f s) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode W i f { s with pendingcr := false }) ∧
    ¬DecodeIs (fun {_} W i f s => (nlDecode W i (if f = 0 then 1 else f) s)) ∧
    ¬DecodeIs (fun {_} W i f s => (nlDecode W i f s).map fun r => (r.1, { r.2 with seennl := s.seennl })) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode W i f { s with translate := false }) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode { W with decode := fun d i _ => W.decode d i false } i f s) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode { W with decode := fun d i f s => ((W.decode d i f s).1, { s with rest := (W.decode d i f s).2.rest }) } i f s) ∧
    ¬DecodeIs (fun {_} W i f s => (nlDecode W i f s).map fun r => (r.1.map fun o => .made (o.text W), r.2)) ∧
    ¬DecodeIs (fun {_} W i f s => nlDecode { W with alloc := fun _ _ => true } i f s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · exact absurd (nlDecode_unique h (world six [] 0) 0 0 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 0 0 (at0 (inited := false))) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 4 0 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 1 0 (at0 (pending := true))) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 0 0 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 1 0 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 0 1 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 5 1 (at0 [{ out := some 5 }])) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 5 0 (at0 [{ effs := [.setstate true], out := some 5 }])) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [] 0) 5 0 (at0)) (by decide +kernel)
  · exact absurd (nlDecode_unique h (world six [.held] 0) 0 0 (at0)) (by decide +kernel)

/-- A character with a byte 13, U+010D, sends the text through the translation, so it comes back as another string. -/
theorem lowByte : nlDecode (world six [] 0) 3 0 at0 = (some (.ok (.made [269]), at0) : Res TT) ∧
    nlDecode (world six [] 0) 5 0 at0 = (some (.ok (.same 5), at0) : Res TT) := ⟨by rfl, by rfl⟩

end PyLean.PyIO.NlC
