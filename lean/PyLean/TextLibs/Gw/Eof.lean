import PyLean.TextLibs.Gw.KeysWrong

/-! The end of the file in _PasswordLineEditor.readline -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone)

/-- Where each read gives the empty text, as at the end of a file, readline ends after some number of turns, with an answer or an exception. -/
def EndsAtEof : Prop := ∀ (i : V) (w : World) (s : S), (∀ c s, c.fn = cs "read" → (w.run c s).1 = .ok (st "")) → ∃ n, (readLine n i w s).1 ≠ .error fuelX
/-- The end of a file. The answers for the empty text are those of is_eol, is_eof and handle: it is no line end, not the character EOF, and no key. -/
def eofW : World where
  run := fun c s => (if c.fn = cs "read" then .ok (st "") else if c.fn = cs "self.is_eol" ∨ c.fn = cs "self.is_eof" ∨ c.fn = cs "self.handle" then .ok (.bool false) else .ok .none, s.attrs)
def eofS (l : List Call) : S := ⟨fun n => if n = cs "self.eof_pressed" then some (.bool false) else if n = cs "self.literal_next" then some (.bool false) else if n = cs "self.cursor_pos" then some (.int 0) else none, l⟩
/-- One turn leaves the state as it was, but for the log. -/
theorem eof_turn (l : List Call) : ∃ l', turnOf (.obj 4) eofW (eofS l) = (.ok false, eofS l') := by
  refine ⟨(turnOf (.obj 4) eofW (eofS l)).2.log, ?_⟩
  have h1 : (turnOf (.obj 4) eofW (eofS l)) = (.ok false, (turnOf (.obj 4) eofW (eofS l)).2) := rfl
  rw [h1]
  refine congrArg (Prod.mk _) ?_
  have h2 : (turnOf (.obj 4) eofW (eofS l)).2.attrs = (eofS l).attrs := by
    funext n
    show (if n = cs "self.eof_pressed" then some (V.bool false) else (eofS l).attrs n) = (eofS l).attrs n
    by_cases h : n = cs "self.eof_pressed"
    · rw [if_pos h]; exact (if_pos h).symm
    · rw [if_neg h]
  show _ = (⟨(eofS l).attrs, (turnOf (.obj 4) eofW (eofS l)).2.log⟩ : S)
  rw [← h2]
/-- The loop has no end there: the empty text is put into the password in each turn. -/
theorem endsAtEof_refuted : ¬EndsAtEof := fun h => by
  obtain ⟨n, k⟩ := h (.obj 4) eofW (eofS []) fun c s e => by show (if c.fn = cs "read" then _ else _) = _; rw [if_pos e]
  refine k ?_
  have all : ∀ n l, (lines_ (.obj 4) n eofW (eofS l)).1 = .error fuelX := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro l
      obtain ⟨l', t⟩ := eof_turn l
      unfold lines_; rw [bind_run, t]; exact ih l'
  exact all n []
/-- That is_eol, is_eof and handle say so of the empty text, with the usual characters, and that handle calls nothing -/
theorem eof_answers : (isEol (st "") (tell []) sg).1 = .ok (.bool false) ∧ (isEof (st "") (tell []) sg).1 = .ok (.bool false) ∧ (handle (st "") (tell []) sg).1 = .ok (.bool false) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw
