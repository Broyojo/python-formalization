import PyLean.CoreLibs.EmailRest.TextLaw

/-! `set_bytes_content` can be undone, if the policy has a limit that is not None. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The world of ContentLaw.lean with `b2a_qp`, which is any function `qpB`, and loses `\r` with `istext`; `limit` is the policy's `max_line_length`. -/
def bytesOut (b64 : T → T) (qpB : T → T) (limit : Int) : Out' T :=
  let K : Enc := { tinyEnc (some limit) with b64 := fun t _ => b64 t }
  { encOut K with call := fun n a s => match n, a with
    | "binascii.b2a_qp(_, istext=_, header=_, quotetabs=_)", [.str t, .bool isText, .bool false, .bool true] => (.ok (.str (qpB (if isText = true then noCr t else t))), s)
    | n, a => (encOut K).call n a s }
/-- For all bytes, a policy with any `max_line_length` but None, and `cte` left out or one of the five names: `set_bytes_content` sets a payload that, decoded by the encoding (base64 if it is left out), is the bytes. Only for `7bit` and bytes that are not ascii it is a UnicodeDecodeError. Base64 and `b2a_qp` write ascii and can be read. -/
def BytesBackOf (f : ∀ {U O : Type}, World U O → O × O × O × O × Option O × SetRest O → M U O Unit) : Prop := ∀ (b64 qpB unqp unb64 : T → T) (limit : Int) (data maintype subtype s : T) (cte : Option String),
  (∀ t, (b64 t).any (· ≥ 128) = false ∧ unb64 (b64 t) = t) → (∀ t, (qpB t).any (· ≥ 128) = false ∧ unqp (qpB t) = t) →
  (∀ c, cte = some c → c = "base64" ∨ c = "quoted-printable" ∨ c = "7bit" ∨ c = "8bit" ∨ c = "binary") →
  let r := f (bytesOut b64 qpB limit).W (.obj "msg", .str data, .str maintype, .str subtype, cte.map fun c => .str (cs c), ⟨none, none, none, none, none⟩) ⟨s, []⟩
  if cte = some "7bit" ∧ data.any (· ≥ 128) = true then r.1 = .error (.exc "UnicodeDecodeError" [])
  else r.1 = .ok () ∧ undo unqp unb64 (cte.getD "base64") r.2.s = data
def BytesBackLaw : Prop := BytesBackOf setBytes
section
variable (b64 qpB : T → T) (limit : Int)
theorem bdec_ok {b : T} (h : b.any (· ≥ 128) = false) (u : Store T) : (bytesOut b64 qpB limit).W.call "_.decode(_)" [.str b, .str (cs "ascii")] u = (.ok (.str b), u) := dec_ok ({ tinyEnc (some limit) with b64 := fun t _ => b64 t }) h u
theorem bdec_err {b : T} (h : b.any (· ≥ 128) = true) (u : Store T) : (bytesOut b64 qpB limit).W.call "_.decode(_)" [.str b, .str (cs "ascii")] u = (.error (.exc "UnicodeDecodeError" []), u) := dec_err ({ tinyEnc (some limit) with b64 := fun t _ => b64 t }) h u
end
/-- The steps after the payload is made -/
theorem setBytes_run (b64 qpB : T → T) (limit : Int) (data a b s : T) (cte : Option String) : setBytes (bytesOut b64 qpB limit).W (.obj "msg", .str data, .str a, .str b, cte.map fun c => .str (cs c), ⟨none, none, none, none, none⟩) ⟨s, []⟩ =
    (do let d ← bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs (cte.getD "base64"))); do_ (bytesOut b64 qpB limit).W "_.set_payload(_)" [.obj "msg", d] : LM T Unit) ⟨s, []⟩ := by
  have e : setBytes (bytesOut b64 qpB limit).W (.obj "msg", .str data, .str a, .str b, cte.map fun c => .str (cs c), ⟨none, none, none, none, none⟩) ⟨s, []⟩ = (do
      let d ← bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs (cte.getD "base64")))
      do_ (bytesOut b64 qpB limit).W "_.set_payload(_)" [.obj "msg", d]
      putItem (bytesOut b64 qpB limit).W (.obj "msg") (.str (cs "Content-Transfer-Encoding")) (.str (cs (cte.getD "base64")))
      finish (bytesOut b64 qpB limit).W (.obj "msg") ⟨none, none, none, none, none⟩ : LM T Unit) ⟨s, []⟩ := by cases cte <;> rfl
  rw [e, bind_run, bind_run]
  generalize bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs (cte.getD "base64"))) ⟨s, []⟩ = x
  obtain ⟨x, u⟩ := x
  cases x with
  | error x => rfl
  | ok d => cases d <;> rfl
theorem bytesBackLaw_proven : BytesBackLaw := by
  intro b64 qpB unqp unb64 limit data a b s cte h64 hqp hc r
  have hr : r = _ := setBytes_run b64 qpB limit data a b s cte
  have k64 : bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs "base64")) ⟨s, []⟩ = (.ok (.str (b64 data)), ⟨s, []⟩) := by
    show ((bytesOut b64 qpB limit).W.call "_.decode(_)" [.str (b64 data), .str (cs "ascii")] : LM T Val) ⟨s, []⟩ = _
    exact bdec_ok _ _ _ (h64 data).1 _
  have kqp : bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs "quoted-printable")) ⟨s, []⟩ = (.ok (.str (qpB data)), ⟨s, []⟩) := by
    show ((bytesOut b64 qpB limit).W.call "_.decode(_)" [.str (qpB data), .str (cs "ascii")] : LM T Val) ⟨s, []⟩ = _
    exact bdec_ok _ _ _ (hqp data).1 _
  have e7 : bytesBy (bytesOut b64 qpB limit).W (.obj "msg") (.str data) (.str (cs "7bit")) ⟨s, []⟩ = ((bytesOut b64 qpB limit).W.call "_.decode(_)" [.str data, .str (cs "ascii")] : LM T Val) ⟨s, []⟩ := rfl
  cases cte with
  | none =>
    rw [ite_eq_right (by rintro ⟨h, -⟩; cases h), hr, bind_run, show (cs ((none : Option String).getD "base64")) = cs "base64" from rfl, k64]
    exact ⟨rfl, (h64 data).2⟩
  | some c =>
    rcases hc c rfl with rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)), hr, bind_run, show (cs ((some "base64" : Option String).getD "base64")) = cs "base64" from rfl, k64]
      exact ⟨rfl, (h64 data).2⟩
    · rw [ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)), hr, bind_run, show (cs ((some "quoted-printable" : Option String).getD "base64")) = cs "quoted-printable" from rfl, kqp]
      exact ⟨rfl, (hqp data).2⟩
    · by_cases h : data.any (· ≥ 128) = true
      · rw [ite_eq_left ⟨rfl, h⟩, hr, bind_run, show (cs ((some "7bit" : Option String).getD "base64")) = cs "7bit" from rfl, e7, bdec_err _ _ _ h]
      · rw [ite_eq_right (fun x => h x.2), hr, bind_run, show (cs ((some "7bit" : Option String).getD "base64")) = cs "7bit" from rfl, e7, bdec_ok _ _ _ (by simpa using h)]
        exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)), hr]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide)), hr]; exact ⟨rfl, rfl⟩
/-- The law is false for a function that takes the data for a text, whose line ends may be changed. -/
theorem sbText_law_wrong : ¬BytesBackOf @sbText := by
  intro h
  have := h wr wr (rd 0) (rd 0) 9 [13] [] [] [] (some "quoted-printable") (fun t => ⟨wr_ascii t, rd_wr t⟩) (fun t => ⟨wr_ascii t, rd_wr t⟩) (by intro c hc; cases hc; simp)
  rw [ite_eq_right (by rintro ⟨h, -⟩; exact absurd h (by decide))] at this
  have e : (sbText (bytesOut wr wr 9).W (.obj "msg", .str [13], .str [], .str [], (some "quoted-printable").map fun c => .str (cs c), ⟨none, none, none, none, none⟩) ⟨[], []⟩).2.s = [] := by decide +kernel
  have h2 := this.2
  rw [e] at h2; exact absurd h2 (by decide)
end PyLean.CoreLibs.EmailRest
