import PyLean.CoreLibs.ValMod.HdVal
import PyLean.CoreLibs.EmailRest.Small
import PyLean.TextLibs.QuopriProps

/-! `_qencode` on actual bytes: Lib/email/encoders.py:19-22. `quopri.encodestring` is `binascii.b2a_qp`, the body in TextLibs. -/

namespace PyLean.CoreLibs.ValMod.Qe

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.TextLibs.Binascii
open PyLean.TextLibs.Quopri (encodestringC)
open PyLean.TextLibs.Em (Oct)

/-- `b.replace(b' ', b'=20')` -/
def repl20 (b : T) : T := b.flatMap fun c => if c = 32 then cs "=20" else [c]
def Wqe : World Unit V := vW (fun n a => match n, a with
  | "_encodestring(_, quotetabs=_)", [.byt b, .bool q] => some (pure (.byt (encodestringC b q false)))
  | "_.replace(_, _)", [.byt b, .name "b' '", .name "b'=20'"] => some (pure (.byt (repl20 b)))
  | _, _ => none) cmps
def qencodeF (b : T) : Except V V := (EmailRest.qencode Wqe (.byt b) ()).1
/-- The result has no blank and no tab, and `binascii.a2b_qp` takes it back to the bytes, unless they have a `\r\n`, which the encoder writes as the line end that it found first. -/
def QencodeLaw (f : T → Except V V) : Prop := ∀ b, Oct b → ∃ e, f b = .ok (.byt e) ∧ (∀ c ∈ e, c ≠ 32 ∧ c ≠ 9) ∧ (noCL b = true → a2bQp (.bytes e) false = .ok b)

def Dark (l : T) : Prop := ∀ c ∈ l, c ≠ 32 ∧ c ≠ 9
theorem dark_app {a b : T} (ha : Dark a) (hb : Dark b) : Dark (a ++ b) := fun c hc => by rcases List.mem_append.1 hc with h | h; exact ha c h; exact hb c h
theorem dark_hex (b : Nat) : Dark (toHex b) := by
  intro c hc; unfold toHex at hc; simp at hc
  rcases hc with rfl | rfl <;> split <;> omega
theorem dark_rev {a : T} (h : Dark a) : Dark a.reverse := fun c hc => h c (List.mem_reverse.1 hc)
theorem dark_loop (crlf : Bool) : ∀ (n : Nat) (d : T) (ll : Nat) (out : T), Dark out → Dark (b2aQpLoop ⟨true, true, false⟩ crlf n d ll out)
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | n + 1, b :: r, ll, out, h => by
    have soft : Dark (qpSoft crlf).reverse := by cases crlf <;> unfold Dark <;> decide
    have eol : Dark (qpEol crlf).reverse := by cases crlf <;> unfold Dark <;> decide
    unfold b2aQpLoop; dsimp only
    split
    · split
      · exact dark_loop crlf n r _ _ (dark_app (dark_app (dark_rev (dark_hex b)) (by unfold Dark; decide)) (dark_app soft h))
      · exact dark_loop crlf n r _ _ (dark_app (dark_app (dark_rev (dark_hex b)) (by unfold Dark; decide)) h)
    · rename_i hm
      have hb : b ≠ 32 ∧ b ≠ 9 := by
        constructor <;> rintro rfl <;> exact hm (by simp [qpMustEncode])
      split
      · refine dark_loop crlf n _ _ _ (dark_app eol ?_)
        unfold qpProtect; split
        · exact h
        · split
          · rename_i ch t _
            exact dark_app (dark_app (dark_rev (dark_hex ch)) (by unfold Dark; decide)) fun c hc => h c (by simp [hc])
          · exact h
      · have : Dark [b] := fun c hc => by simp at hc; subst hc; exact hb
        split
        · exact dark_loop crlf n r _ _ (dark_app (a := [b]) this (dark_app soft h))
        · exact dark_loop crlf n r _ _ (dark_app (a := [b]) this h)
theorem repl_dark : ∀ {l : T}, Dark l → repl20 l = l
  | [], _ => rfl
  | c :: l, h => by
    have := repl_dark (l := l) fun x hx => h x (by simp [hx])
    unfold repl20 at this ⊢
    rw [List.flatMap_cons, this, if_neg (h c (by simp)).1]; rfl
theorem qencodeLaw_proven : QencodeLaw qencodeF := by
  intro b hb
  have hd : Dark (encodestringC b true false) := dark_rev (dark_loop _ _ _ _ _ fun c hc => by cases hc)
  refine ⟨encodestringC b true false, ?_, hd, fun h => qpRoundTripNarrow_proven b ⟨true, true, false⟩ hb (.inr h)⟩
  show Except.ok (V.byt (repl20 (encodestringC b true false))) = _
  rw [repl_dark hd]

/-- does not ask for the tabs to be quoted: they stay -/
def qe_w1 (b : T) : Except V V := .ok (.byt (repl20 (encodestringC b false false)))
/-- leaves the blanks -/
def qe_w2 (b : T) : Except V V := .ok (.byt (encodestringC b false false))
/-- writes `_` for a blank, as in a header -/
def qe_w3 (b : T) : Except V V := .ok (.byt ((encodestringC b false false).map fun c => if c = 32 then 95 else c))
/-- puts `=20` before the encoding -/
def qe_w4 (b : T) : Except V V := .ok (.byt (encodestringC (repl20 b) true false))
def bytesV : Except V V → T | .ok (.byt b) => b | _ => []
theorem qe_no (f : T → Except V V) (b : T) (hb : Oct b) (h : ¬(∀ c ∈ bytesV (f b), c ≠ 32 ∧ c ≠ 9) ∨ (noCL b = true ∧ a2bQp (.bytes (bytesV (f b))) false ≠ .ok b)) : ¬QencodeLaw f := by
  intro hf; obtain ⟨e, h1, h2, h3⟩ := hf b hb
  rw [h1] at h; rcases h with h | ⟨h4, h5⟩
  · exact h h2
  · exact h5 (h3 h4)
theorem qe_w1_no : ¬QencodeLaw qe_w1 := qe_no _ [97, 9, 98] (by unfold Oct; decide) (.inl (by decide +kernel))
theorem qe_w2_no : ¬QencodeLaw qe_w2 := qe_no _ (cs "a b") (by unfold Oct; decide) (.inl (by decide +kernel))
theorem qe_w3_no : ¬QencodeLaw qe_w3 := qe_no _ (cs "a b") (by unfold Oct; decide) (.inr (by decide +kernel))
theorem qe_w4_no : ¬QencodeLaw qe_w4 := qe_no _ (cs "a b") (by unfold Oct; decide) (.inr (by decide +kernel))
/-- The law of the body itself -/
def QencodeReal : Prop := QencodeLaw qencodeF
theorem qencodeReal_proven : QencodeReal := qencodeLaw_proven
end PyLean.CoreLibs.ValMod.Qe
