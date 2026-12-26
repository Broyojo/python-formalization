import PyLean.PyIO.StringObj

/-!
`SXY.step` with an allocator that never fails does what `SLY.step` says, one call at a time.
-/

namespace PyLean.PyIO

open PyLean

namespace SXY

open SX SL SLY

/-- Two outcomes agree: the same result, and streams that hold the same. -/
def Agree {β : Type} (r : St × Py β) (q : L × Py β) : Prop := r.2 = q.2 ∧ Coh r.1 q.1

def CohY (y : Y) (l : LY) : Prop := Coh y.x l.a ∧ y.tp = l.tp ∧ y.dict = l.dict

def AgreeY (r : Y × Py YVal) (q : LY × Py YVal) : Prop := r.2 = q.2 ∧ CohY r.1 q.1

theorem lift_agree {y : Y} {l : LY} (h : CohY y l) {r : St × Py Val} {q : L × Py Val} (hr : Agree r q) :
    AgreeY (liftX y r) (liftL l q) :=
  ⟨by simp only [liftX, liftL, hr.1], hr.2, h.2⟩

theorem whenOpen_eq {α β : Type} (a : β) (ok closed : Bool) (k : β × Py α) :
    whenOpen a ok closed k =
      if (!ok) = true then (a, .error uninitErr) else if closed = true then (a, .error SC.closedErr) else k := by
  cases ok <;> cases closed <;> rfl

theorem checked_agree {x : St} {a : L} (h : Coh x a) {k : St × Py Val} {q : L × Py Val}
    (hk : x.ok = true → x.closed = false → Agree k q) : Agree (checked x k) (whenOpen a a.ok a.closed q) := by
  rw [whenOpen_eq]
  exact sim_checks x a h k q hk

/-! ## The converters -/

theorem index_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (i : IArg) (hf : ArgFits a i) :
    Agree (numberIndex noFail x i) (index a i) ∧ (index a i).1.text.length < 2 ^ 53 := by
  cases i with
  | none => exact ⟨⟨rfl, h⟩, hs⟩
  | int t v => exact ⟨⟨rfl, h⟩, hs⟩
  | noIndex t => exact ⟨⟨rfl, h⟩, hs⟩
  | index t tt hook r =>
    obtain ⟨h1, h2⟩ := hook_sim hook x a h hf
    cases r <;> exact ⟨⟨rfl, h1⟩, h2⟩

theorem convert_agree {conv : Int → Py Int} {lo hi : Int} {msg : String}
    (hc : ∀ v, conv v = if lo ≤ v ∧ v ≤ hi then .ok v else .error (.overflowError msg)) {x : St} {a : L} (h : Coh x a)
    (hs : a.text.length < 2 ^ 53) (i : IArg) (hf : ArgFits a i) :
    Agree (convert conv noFail x i) (ranged lo hi msg (index a i)) ∧ (ranged lo hi msg (index a i)).1 = (index a i).1 ∧
      (index a i).1.text.length < 2 ^ 53 ∧ ∀ v, (ranged lo hi msg (index a i)).2 = .ok v → lo ≤ v ∧ v ≤ hi := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := index_agree h hs i hf
  unfold convert ranged
  generalize numberIndex noFail x i = R at h1 h2 ⊢
  generalize index a i = Q at h1 h2 h3 ⊢
  obtain ⟨x', r⟩ := R
  obtain ⟨a', q⟩ := Q
  simp only at h1 h2 h3
  subst h1
  cases r with
  | error e => exact ⟨⟨rfl, h2⟩, rfl, h3, fun v hv => by cases hv⟩
  | ok v =>
    refine ⟨⟨hc v, h2⟩, rfl, h3, fun w hw => ?_⟩
    simp only at hw
    split at hw
    · cases hw; assumption
    · cases hw

theorem fit_spec (t : String) (v : Int) : fitSsize t v =
    if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
    else .error (.overflowError ("cannot fit '" ++ IOProto.cut200 t ++ "' into an index-sized integer")) := rfl
theorem long_spec (v : Int) : asLong v = if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
    else .error (.overflowError "Python int too large to convert to C long") := rfl
theorem ssize_spec (v : Int) : argSsize v = if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
    else .error (.overflowError "Python int too large to convert to C ssize_t") := rfl
theorem cint_spec (v : Int) : argCInt v = if intMin ≤ v ∧ v ≤ intMax then .ok v
    else .error (.overflowError "Python int too large to convert to C int") := rfl

theorem size_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (i : IArg) (hf : ArgFits a i) :
    Agree (convOpt noFail x i) (size a i) ∧ (size a i).1.text.length < 2 ^ 53 ∧
      ∀ v, (size a i).2 = .ok v → ssizeMin ≤ v ∧ v ≤ ssizeMax := by
  cases i with
  | none => exact ⟨⟨rfl, h⟩, hs, fun v hv => by cases hv; decide⟩
  | noIndex t => exact ⟨⟨rfl, h⟩, hs, fun v hv => by cases hv⟩
  | int t v =>
    obtain ⟨h1, h2, h3, h4⟩ := convert_agree (fit_spec t) h hs (.int t v) hf
    exact ⟨h1, by rw [size, h2]; exact h3, h4⟩
  | index t tt hook r =>
    obtain ⟨h1, h2, h3, h4⟩ := convert_agree (fit_spec t) h hs (.index t tt hook r) hf
    exact ⟨h1, by rw [size, h2]; exact h3, h4⟩

/-! ## The calls -/

theorem read_body (a : L) (n : Int) (hn : ssizeMin ≤ n ∧ n ≤ ssizeMax) :
    SL.step a (.read (some n)) = whenOpen a a.ok a.closed
      (let m := if n < 0 then a.text.length - a.pos else min n.toNat (a.text.length - a.pos)
       ({ a with pos := a.pos + m }, .ok (.str (slice a.text a.pos m)))) := by
  rw [whenOpen_eq]
  simp only [SL.step, SL.stepWith, optSsize, InSsize, hn, and_self, ↓reduceIte]
  have : (if n < 0 ∨ n > (a.text.length : Int) - a.pos then
      if (a.text.length : Int) - a.pos < 0 then 0 else (a.text.length : Int) - a.pos else n).toNat =
      if n < 0 then a.text.length - a.pos else min n.toNat (a.text.length - a.pos) := by
    split <;> split <;> (try split) <;> omega
  rw [this]

theorem read_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (i : IArg) (hf : ArgFits a i) :
    Agree (match convOpt noFail x i with
      | (x, .error e) => (x, .error e)
      | (x, .ok n) => SX.step noFail x (.read (some n)))
      (match size a i with
      | (a, .error e) => (a, .error e)
      | (a, .ok n) => whenOpen a a.ok a.closed
        (let m := if n < 0 then a.text.length - a.pos else min n.toNat (a.text.length - a.pos)
         ({ a with pos := a.pos + m }, .ok (.str (slice a.text a.pos m))))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := size_agree h hs i hf
  generalize convOpt noFail x i = R at h1 h2 ⊢
  generalize size a i = Q at h1 h2 h3 h4 ⊢
  obtain ⟨x', r⟩ := R
  obtain ⟨a', q⟩ := Q
  simp only at h1 h2 h3 h4
  subst h1
  cases r with
  | error e => exact ⟨rfl, h2⟩
  | ok n =>
    simp only
    rw [← read_body a' n (h4 n rfl)]
    exact sim_read x' a' h2 h3 (some n)

theorem seek_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (p : IArg) (w : Option IArg) (hp : ArgFits a p)
    (hw : ∀ w', w = some w' → ArgFits (index a p).1 w') :
    Agree (match convert argSsize noFail x p with
      | (x, .error e) => (x, .error e)
      | (x, .ok p) =>
        match w with
        | none => SX.step noFail x (.seek p 0)
        | some w =>
          match convert argCInt noFail x w with
          | (x, .error e) => (x, .error e)
          | (x, .ok w) => SX.step noFail x (.seek p w))
      (match ranged ssizeMin ssizeMax "Python int too large to convert to C ssize_t" (index a p) with
      | (a, .error e) => (a, .error e)
      | (a, .ok p) =>
        match ranged intMin intMax "Python int too large to convert to C int" (index a (w.getD (.int "int" 0))) with
        | (a, .error e) => (a, .error e)
        | (a, .ok w) => SL.step a (.seek p w)) := by
  obtain ⟨⟨h1, h2⟩, h0, h3, _⟩ := convert_agree ssize_spec h hs p hp
  rw [← h0] at hw h3
  generalize convert argSsize noFail x p = R at h1 h2 ⊢
  generalize ranged ssizeMin ssizeMax "Python int too large to convert to C ssize_t" (index a p) = Q at h1 h2 h3 hw ⊢
  obtain ⟨x', r⟩ := R
  obtain ⟨a', q⟩ := Q
  simp only at h1 h2 h3 hw
  subst h1
  cases r with
  | error e => exact ⟨rfl, h2⟩
  | ok n =>
    cases w with
    | none => exact sim_seek x' a' h2 n 0
    | some w =>
      simp only [Option.getD_some]
      obtain ⟨⟨g1, g2⟩, _, _, _⟩ := convert_agree cint_spec h2 h3 w (hw w rfl)
      generalize convert argCInt noFail x' w = R at g1 g2 ⊢
      generalize ranged intMin intMax "Python int too large to convert to C int" (index a' w) = Q at g1 g2 ⊢
      obtain ⟨x2, r⟩ := R
      obtain ⟨a2, q⟩ := Q
      simp only at g1 g2
      subst g1
      cases r with
      | error e => exact ⟨rfl, g2⟩
      | ok w => exact sim_seek x2 a2 g2 n w

theorem trunc_step (A : Alloc) (x : St) (n : Int) (hn : ssizeMin ≤ n ∧ n ≤ ssizeMax) (ho : x.ok = true) (hc : x.closed = false) :
    SX.step A x (.truncate (some n)) = truncRest A x n := by
  simp only [SX.step, SX.stepWith, ho, hc, asLong, InSsize, hn, and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true, truncRest]
  rfl

theorem trunc_stepL (a : L) (n : Int) (hn : ssizeMin ≤ n ∧ n ≤ ssizeMax) (ho : a.ok = true) (hc : a.closed = false) :
    SL.step a (.truncate (some n)) =
      if n < 0 then (a, .error (.valueError ("negative pos value " ++ toString n)))
      else ({ a with text := a.text.take n.toNat }, .ok (.int n)) := by
  simp only [SL.step, SL.stepWith, ho, hc, asLong, InSsize, hn, and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  rfl

theorem trunc_none (A : Alloc) (x : St) (ho : x.ok = true) (hc : x.closed = false) :
    SX.step A x (.truncate none) = truncRest A x x.pos := by
  simp only [SX.step, SX.stepWith, ho, hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true, truncRest]
  rfl

theorem trunc_noneL (a : L) (ho : a.ok = true) (hc : a.closed = false) :
    SL.step a (.truncate none) =
      if (a.pos : Int) < 0 then (a, .error (.valueError ("negative pos value " ++ toString (a.pos : Int))))
      else ({ a with text := a.text.take (a.pos : Int).toNat }, .ok (.int a.pos)) := by
  simp only [SL.step, SL.stepWith, ho, hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  rfl

theorem truncate_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (i : IArg) (hf : ArgFits a i)
    (hopen : a.ok = true → a.closed = false → (index a i).1.ok = true ∧ (index a i).1.closed = false) :
    Agree (truncateY noFail x i) (SLY.truncate a i) := by
  unfold truncateY SLY.truncate
  refine checked_agree h (fun ho hc => ?_)
  have ho' : a.ok = true := by rw [← h.2.1]; exact ho
  have hc' : a.closed = false := by rw [← h.2.2.1]; exact hc
  have main : ∀ i, i ≠ .none → ArgFits a i → (index a i).1.ok = true ∧ (index a i).1.closed = false →
      Agree (match convert asLong noFail x i with
        | (x, .error e) => (x, .error e)
        | (x, .ok size) => truncRest noFail x size)
        (match ranged ssizeMin ssizeMax "Python int too large to convert to C long" (index a i) with
        | (a, .error e) => (a, .error e)
        | (a, .ok n) =>
          if n < 0 then (a, .error (.valueError ("negative pos value " ++ toString n)))
          else ({ a with text := a.text.take n.toNat }, .ok (.int n))) := by
    intro i _ hf hop
    obtain ⟨⟨h1, h2⟩, h0, h3, h4⟩ := convert_agree long_spec h hs i hf
    rw [← h0] at h3 hop
    generalize convert asLong noFail x i = R at h1 h2 ⊢
    generalize ranged ssizeMin ssizeMax "Python int too large to convert to C long" (index a i) = Q at h1 h2 h3 h4 hop ⊢
    obtain ⟨x', r⟩ := R
    obtain ⟨a', q⟩ := Q
    simp only at h1 h2 h3 h4 hop
    subst h1
    cases r with
    | error e => exact ⟨rfl, h2⟩
    | ok n =>
      simp only
      rw [← trunc_stepL a' n (h4 n rfl) hop.1 hop.2, ← trunc_step noFail x' n (h4 n rfl) (h2.2.1.trans hop.1) (h2.2.2.1.trans hop.2)]
      exact sim_truncate x' a' h2 h3 (some n)
  cases i with
  | none =>
    have g := sim_truncate x a h hs none
    unfold Sim at g
    rw [trunc_none noFail x ho hc, trunc_noneL a ho' hc'] at g
    exact g
  | int t v => exact main _ (by simp) hf (hopen ho' hc')
  | noIndex t => exact main _ (by simp) hf (hopen ho' hc')
  | index t tt hook r => exact main _ (by simp) hf (hopen ho' hc')

theorem init_agree {x : St} {a : L} (h : Coh x a) (v nl : Option Itm) : Agree (initY noFail x v nl) (SLY.init a v nl) := by
  have body : ∀ n : Option (List Nat), Agree (match newlineCStr n with
      | .error e => (x, .error e)
      | .ok cstr =>
        if badNewline cstr then (x, .error (illegalNewline (n.getD []))) else
        match v with
        | .none | some .none => SX.init noFail x .none n
        | some (.str s) => SX.init noFail x (some s) n
        | some v => (x, .error (.typeError s!"initial_value must be str or None, not {IOProto.cut200 v.tp}")))
      (match newlineCStr n, strOrNone none v with
      | .error e, _ => (a, .error e)
      | .ok c, .error t =>
        if badNewline c then (a, .error (illegalNewline (n.getD [])))
        else (a, .error (.typeError ("initial_value must be str or None, not " ++ IOProto.cut200 t)))
      | .ok _, .ok v => SL.step a (.init v n)) := by
    intro n
    have hi : ∀ w, Agree (SX.init noFail x w n) (SL.step a (.init w n)) := fun w => sim_init x a h w n
    cases hn : newlineCStr n with
    | error e => exact ⟨rfl, h⟩
    | ok c =>
      by_cases hb : badNewline c = true
      · have hbad : ∀ w, SL.step a (.init w n) = (a, .error (illegalNewline (n.getD []))) := by
          intro w; simp only [SL.step, SL.stepWith, hn, hb, ↓reduceIte]
        rcases v with _ | v
        · simp only [strOrNone, hb, ↓reduceIte, hbad]; exact ⟨rfl, h⟩
        · cases v <;> simp only [strOrNone, hb, ↓reduceIte, hbad] <;> exact ⟨rfl, h⟩
      · rcases v with _ | v
        · simp only [strOrNone, hb]; exact hi none
        · cases v <;> simp only [strOrNone, hb] <;> first | exact hi _ | exact ⟨rfl, h⟩
  unfold initY SLY.init
  rcases nl with _ | nl
  · exact body (some [10])
  · cases nl with
    | none => exact body none
    | str s => exact body (some s)
    | int t v => exact ⟨rfl, h⟩
    | dict t d f => exact ⟨rfl, h⟩
    | other t => exact ⟨rfl, h⟩

theorem end_agree {x : St} {a : L} {r : Py Val} (h : Coh x a) : Agree (endOfNext x r) (orStop (a, r)) := by
  cases r with
  | error e => exact ⟨rfl, h⟩
  | ok v =>
    simp only [endOfNext, orStop]
    split <;> exact ⟨rfl, h⟩

theorem next_agree {x : St} {a : L} (h : Coh x a) (hs : a.text.length < 2 ^ 53) (hook : List HOp) (ret : LRet)
    (hf : HookFits a hook) : Agree (nextY noFail x hook ret) (SLY.next a hook ret) := by
  unfold nextY SLY.next
  refine checked_agree h (fun ho hc => ?_)
  obtain ⟨y, hy, hry, hye, hyo, hyc, hyp, hycfg⟩ := realize_coh x a.text (h.2.2.2.2.2 ho hc) hs
  rw [hy]
  dsimp only
  have Hy := coh_of y a x h hye hyo hyc hyp hycfg (Or.inr hry)
  rw [show a.exact = y.exact from Hy.1.symm]
  by_cases he : y.exact = true
  · rw [if_pos he, if_pos he]
    obtain ⟨h1, h2⟩ := readlineRaw_real y a hry Hy.2.2.2.1 Hy.2.2.2.2.1 (-1)
    have Hc : Coh (readlineRaw noFail y (-1)).1 (readlineL a (-1)).1 := by
      rw [readlineRaw_shape, readlineL_shape, h2]; exact coh_pos y a Hy _
    rw [h1]
    exact end_agree Hc
  · rw [if_neg he, if_neg he]
    obtain ⟨hc1, hl⟩ := hook_sim hook y a Hy hf
    cases ret with
    | str s => cases s <;> exact ⟨rfl, hc1⟩
    | raise e => exact ⟨rfl, hc1⟩
    | other t => exact ⟨rfl, hc1⟩
    | super =>
      have := sim_readline _ _ hc1 .none ⟨⟨hl, fun s h => by cases h⟩, fun hook r h => by cases h⟩
      obtain ⟨g1, g2⟩ := this
      simp only
      rw [show SX.readline (runHook noFail) noFail (runHook noFail y hook) .none =
        SX.step noFail (runHook noFail y hook) (.readline .none) from rfl, g1]
      exact end_agree g2

theorem getstate_agree {y : Y} {l : LY} (h : CohY y l) :
    AgreeY (getstateY noFail y)
      (whenOpen l l.a.ok l.a.closed (l, .ok (.state l.a.text l.a.cfg.readnl l.a.pos (l.dict.map (·.items))))) := by
  obtain ⟨g1, g2⟩ := sim_getvalue y.x l.a h.1
  unfold getstateY
  have hL : SL.step l.a .getvalue = whenOpen l.a l.a.ok l.a.closed (l.a, .ok (.str l.a.text)) := by
    rw [whenOpen_eq]; rfl
  rw [hL] at g1 g2
  generalize SX.step noFail y.x .getvalue = R at g1 g2 ⊢
  obtain ⟨x', r⟩ := R
  cases ho : l.a.ok <;> cases hc : l.a.closed <;> simp only [ho, hc, whenOpen] at g1 g2 ⊢ <;> subst g1
  · exact ⟨rfl, g2, h.2⟩
  · exact ⟨rfl, g2, h.2⟩
  · refine ⟨?_, g2, h.2⟩
    simp only [noFail, Bool.false_eq_true, ↓reduceIte, Val.strOf]
    rw [g2.2.2.2.1, g2.2.2.2.2.1, h.2.2]
  · exact ⟨rfl, g2, h.2⟩

theorem setDict_agree {y : Y} {l : LY} (h : CohY y l) (i : Itm) : AgreeY (setDictY y i) (setDict l i) := by
  cases i with
  | none => exact ⟨rfl, h⟩
  | str s => exact ⟨rfl, h⟩
  | int t v => exact ⟨rfl, h⟩
  | other t => exact ⟨rfl, h⟩
  | dict t d f =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [setDictY, setDict, h3]
    cases l.dict with
    | none => exact ⟨rfl, h1, h2, rfl⟩
    | some old =>
      simp only
      generalize dictUpdate old d f = R
      obtain ⟨d', r⟩ := R
      cases r <;> exact ⟨rfl, h1, h2, rfl⟩

/-- After an `__init__` that succeeds the stream is initialized and open, at 0. -/
theorem init_open {a : L} {v nl : Option Itm} {w : Val} (h : (SLY.init a v nl).2 = .ok w) :
    (SLY.init a v nl).1.ok = true ∧ (SLY.init a v nl).1.closed = false := by
  revert h
  unfold SLY.init
  cases strOrNone (some [10]) nl with
  | error t => intro h; cases h
  | ok n =>
    simp only
    cases hn : newlineCStr n with
    | error e => intro h; cases h
    | ok c =>
      cases strOrNone none v with
      | error t => simp only; split <;> intro h <;> cases h
      | ok v =>
        simp only [SL.step, SL.stepWith, hn]
        repeat' split
        all_goals first
          | (intro h; exact ⟨rfl, rfl⟩)
          | (intro h; cases h)

theorem init_none {a : L} {nl : Option Itm} {w : Val} (h : (SLY.init a (some .none) nl).2 = .ok w) :
    (SLY.init a (some .none) nl).1.text = [] := by
  revert h
  unfold SLY.init
  cases strOrNone (some [10]) nl with
  | error t => intro h; cases h
  | ok n =>
    simp only [strOrNone]
    cases hn : newlineCStr n with
    | error e => intro h; cases h
    | ok c =>
      simp only [SL.step, SL.stepWith, hn]
      split
      · intro h; cases h
      · intro _; rfl

/-- A value of a wrong type never gets past `__init__`. -/
theorem init_kind {a : L} {i : Itm} {nl : Option Itm} {w : Val} (h : (SLY.init a (some i) nl).2 = .ok w) :
    i = .none ∨ ∃ s, i = .str s := by
  revert h
  unfold SLY.init
  cases strOrNone (some [10]) nl with
  | error t => intro h; cases h
  | ok n =>
    cases i with
    | none => intro _; exact Or.inl rfl
    | str s => intro _; exact Or.inr ⟨s, rfl⟩
    | _ =>
      simp only [strOrNone]
      cases newlineCStr n with
      | error e => intro h; cases h
      | ok c => simp only; split <;> intro h <;> cases h

theorem resize_mode (A : Alloc) (x : St) (n : Nat) : (resizeBuffer A x n).1.mode = x.mode := by
  unfold resizeBuffer realloc
  dsimp only
  repeat' split
  all_goals rfl

theorem writeStr_mode (A : Alloc) (x : St) (o : List Nat) (h : x.mode = .realized) : (writeStr A x o).1.mode = .realized := by
  unfold writeStr
  generalize decode x.cfg o = p
  obtain ⟨c, d⟩ := p
  dsimp only
  split
  · exact h
  · simp only [h, reduceCtorEq, ↓reduceIte]
    unfold writeRealized
    dsimp only
    split
    · rename_i y e hy
      split at hy
      · have := resize_mode A { x with cfg := c, mode := .realized } (x.pos + d.length)
        rw [hy] at this; exact this
      · cases hy
    · rename_i y hy
      have hm : y.mode = .realized := by
        split at hy
        · have := resize_mode A { x with cfg := c, mode := .realized } (x.pos + d.length)
          rw [hy] at this; exact this
        · cases hy; rfl
      simp only [advance]
      repeat' split
      all_goals exact hm

/-- An `__init__` with a text leaves a realized stream. -/
theorem init_mode (x : St) (s : List Nat) (n : Option (List Nat)) (hs : s ≠ []) {v : Val}
    (h : (SX.init noFail x (some s) n).2 = .ok v) : (SX.init noFail x (some s) n).1.mode = .realized := by
  cases hn : newlineCStr n with
  | error e => unfold SX.init at h; rw [hn] at h; cases h
  | ok c =>
    by_cases hb : badNewline c = true
    · unfold SX.init at h; rw [hn] at h; simp only [hb, ↓reduceIte] at h; cases h
    · obtain ⟨z, _, _, _, _, _, _, _, hi⟩ := init_noFail x (some s) n c hn hb
      have hl : s.length > 0 := List.length_pos_iff.2 hs
      rw [hi] at h ⊢
      simp only [Option.getD_some, hl, ↓reduceIte] at h ⊢
      have := writeStr_mode noFail { z with mode := .realized, pos := 0 } s rfl
      generalize writeStr noFail { z with mode := .realized, pos := 0 } s = W at this h ⊢
      obtain ⟨y, r⟩ := W
      cases r with
      | error e => exact this
      | ok u => exact this

theorem initY_mode (x : St) (s : List Nat) (nl : Option Itm) (hs : s ≠ []) {v : Val}
    (h : (initY noFail x (some (.str s)) nl).2 = .ok v) : (initY noFail x (some (.str s)) nl).1.mode = .realized := by
  revert h
  unfold initY
  have body : ∀ n, (match newlineCStr n with
      | .error e => (x, .error e)
      | .ok cstr =>
        if badNewline cstr then (x, .error (illegalNewline (n.getD []))) else SX.init noFail x (some s) n : St × Py Val).2 = .ok v →
      (match newlineCStr n with
      | .error e => (x, .error e)
      | .ok cstr =>
        if badNewline cstr then (x, .error (illegalNewline (n.getD []))) else SX.init noFail x (some s) n : St × Py Val).1.mode
        = .realized := by
    intro n
    cases newlineCStr n with
    | error e => intro h; cases h
    | ok c =>
      dsimp only
      split
      · intro h; cases h
      · exact init_mode x s n hs
  rcases nl with _ | nl
  · exact body (some [10])
  · cases nl with
    | none => exact body none
    | str t => exact body (some t)
    | _ => intro h; cases h

/-- After an `__init__` with no text the stream is empty. -/
theorem init_nil {a : L} {i : Itm} {nl : Option Itm} {w : Val} (hi : i.text = []) (h : (SLY.init a (some i) nl).2 = .ok w) :
    (SLY.init a (some i) nl).1.text = [] := by
  rcases init_kind h with rfl | ⟨s, rfl⟩
  · exact init_none h
  · obtain rfl : s = [] := hi
    revert h
    unfold SLY.init
    cases strOrNone (some [10]) nl with
    | error t => intro h; cases h
    | ok n =>
      simp only [strOrNone]
      cases hn : newlineCStr n with
      | error e => intro h; cases h
      | ok c =>
        simp only [SL.step, SL.stepWith, hn]
        split
        · intro h; cases h
        · intro _; rfl

/-- The buffer after `__setstate__` replaced the text of an `__init__` that succeeded. -/
theorem replace_coh {x : St} {a : L} (h : Coh x a) (ho : a.ok = true) (hc : a.closed = false) (i : Itm)
    (hi : i = .none ∨ ∃ s, i = .str s) (ha : a.text.length < 2 ^ 53) (hs : i.text.length < 2 ^ 53)
    (hm : i.text ≠ [] → x.mode = .realized) (h0 : i.text = [] → a.text = []) :
    ∃ x', replaceText noFail x i = (x', .ok ()) ∧ x'.pos = a.pos ∧
      ∀ p, Coh { x' with pos := p } { a with text := i.text, pos := p } := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have g6 := g6 (g2.trans ho) (g3.trans hc)
  rcases hi with rfl | ⟨s, rfl⟩
  · refine ⟨_, rfl, g4, fun p => ⟨g1, g2, g3, rfl, g5, fun _ _ => ?_⟩⟩
    rw [h0 rfl] at g6
    rcases g6 with g | g
    · exact Or.inl ⟨g.1, g.2.1, rfl, g.2.2.2⟩
    · obtain ⟨m, sz, c1, c2, _⟩ := g
      simp only [List.length_nil] at sz
      exact Or.inr ⟨m, rfl, by simpa [sz] using c1, by simpa [sz] using c2, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · simp only [Itm.text] at hs hm h0 ⊢
    have hcap : x.cap < 2 ^ 55 := by
      rcases g6 with g | g
      · have := g.2.2.2; omega
      · exact real_cap _ _ g ha
    obtain ⟨_, hok⟩ := resize_noFail x s.length hcap
    obtain ⟨c, b, hres, h1, h2, h3⟩ := hok (not_big _ (by omega))
    have e : replaceText noFail x (.str s) =
        ({ x with cap := c, size := s.length, buf := fun i => if i < s.length then s[i]? else b i }, .ok ()) := by
      simp only [replaceText, noFail, Bool.false_eq_true, ↓reduceIte]
      rw [hres]
    refine ⟨_, e, g4, fun p => ⟨g1, g2, g3, rfl, g5, fun _ _ => ?_⟩⟩
    by_cases hz : s = []
    · subst hz
      rw [h0 rfl] at g6
      rcases g6 with g | g
      · exact Or.inl ⟨g.1, g.2.1, rfl, by simpa using h2⟩
      · exact Or.inr ⟨g.1, rfl, h1, h2, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · exact Or.inr ⟨hm hz, rfl, h1, h2, fun i hi => ite_eq_left hi⟩

theorem setstate_agree {y : Y} {l : LY} (h : CohY y l) (s : StateArg) (hs : SLY.Small l (.setstate s)) :
    AgreeY (setstateY noFail y s) (setstate l s) := by
  obtain ⟨yx, yt, yd⟩ := y
  obtain ⟨la, lt, ld⟩ := l
  obtain ⟨hx, ht, hd⟩ := h
  simp only at hx ht hd
  subst ht hd
  have keep : ∀ {x a} {e : PyExc}, Coh x a → AgreeY (⟨x, yt, yd⟩, .error e) (⟨a, yt, yd⟩, .error e) := fun h => ⟨rfl, h, rfl, rfl⟩
  unfold setstateY setstate
  simp only [hx.2.2.1]
  by_cases hc : la.closed = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact keep hx
  rw [ite_eq_right hc, ite_eq_right hc]
  match s, hs with
  | .obj t, _ => exact keep hx
  | .tuple t [], _ => exact keep hx
  | .tuple t [_], _ => exact keep hx
  | .tuple t [_, _], _ => exact keep hx
  | .tuple t [_, _, _], _ => exact keep hx
  | .tuple t (i0 :: i1 :: i2 :: i3 :: r), hs =>
    obtain ⟨hs1, hs2⟩ := hs
    simp only at hs1
    simp only
    have hi := init_agree hx (some i0) (some i1)
    have ho := @init_open la (some i0) (some i1)
    have hk := @init_kind la i0 (some i1)
    have hz := @init_nil la i0 (some i1)
    have hm := fun s => @initY_mode yx s (some i1)
    revert hm
    generalize hR : initY noFail yx (some i0) (some i1) = R at hi ⊢
    generalize SLY.init la (some i0) (some i1) = Q at hi ho hk hz hs1 ⊢
    intro hm
    obtain ⟨x, rx⟩ := R
    obtain ⟨a, ra⟩ := Q
    obtain ⟨e, ha⟩ := hi
    simp only at e ha ho hk hz hs1
    subst e
    cases rx with
    | error e => exact keep ha
    | ok v =>
      obtain ⟨ho, hcl⟩ := ho rfl
      obtain ⟨x', e1, hp, e2⟩ := replace_coh ha ho hcl i0 (hk rfl) hs1 hs2 (fun hne => by
        rcases hk rfl with rfl | ⟨s, rfl⟩
        · exact absurd rfl hne
        · have := @hm s hne v (by rw [hR])
          rw [hR] at this; exact this) (fun h0 => hz h0 rfl)
      have e3 : Coh x' { a with text := i0.text } := by
        have := e2 x'.pos
        rw [show ({ a with text := i0.text } : L) = { a with text := i0.text, pos := x'.pos } by rw [hp]]
        exact this
      simp only
      rw [e1]
      simp only
      cases i2 with
      | int t v =>
        simp only
        rw [ssize_spec]
        by_cases g : ssizeMin ≤ v ∧ v ≤ ssizeMax
        · rw [ite_eq_left g, ite_eq_right (show ¬(v < ssizeMin ∨ ssizeMax < v) by omega)]
          simp only
          split
          · exact keep e3
          · exact setDict_agree (l := ⟨{ a with text := i0.text, pos := v.toNat }, yt, yd⟩) ⟨e2 v.toNat, rfl, rfl⟩ i3
        · rw [ite_eq_right g, ite_eq_left (show v < ssizeMin ∨ ssizeMax < v by omega)]
          exact keep e3
      | none => exact keep e3
      | str s => exact keep e3
      | dict t d f => exact keep e3
      | other t => exact keep e3

/-- One call. -/
theorem step_agree {y : Y} {l : LY} (h : CohY y l) (o : YOp) (hs : SLY.Small l o) :
    AgreeY (step noFail y o) (SLY.step l o) := by
  obtain ⟨hx, ht, hd⟩ := h
  have flags : ∀ v : Val, AgreeY (liftX y (checked y.x (y.x, .ok v))) (whenOpen l l.a.ok l.a.closed (l, .ok (.val v))) := by
    intro v
    unfold checked whenOpen
    rw [hx.2.1, hx.2.2.1]
    cases l.a.ok <;> cases l.a.closed <;> exact ⟨rfl, hx, ht, hd⟩
  cases o with
  | base o => exact lift_agree ⟨hx, ht, hd⟩ (step_sim _ _ o hx hs)
  | init v nl => exact lift_agree ⟨hx, ht, hd⟩ (init_agree hx v nl)
  | read i => exact lift_agree ⟨hx, ht, hd⟩ (read_agree hx hs.1 i hs.2)
  | seek p w => exact lift_agree ⟨hx, ht, hd⟩ (seek_agree hx hs.1 p w hs.2.1 hs.2.2)
  | truncate p => exact lift_agree ⟨hx, ht, hd⟩ (truncate_agree hx hs.1 p hs.2.1 hs.2.2)
  | writeObj t =>
    simp only [step, SLY.step, hx.2.1]
    cases l.a.ok <;> exact ⟨rfl, hx, ht, hd⟩
  | next hook ret => exact lift_agree ⟨hx, ht, hd⟩ (next_agree hx hs.1 hook ret hs.2)
  | readable => exact flags _
  | writable => exact flags _
  | seekable => exact flags _
  | setattr k v => simp only [step, SLY.step, hd]; exact ⟨rfl, hx, ht, rfl⟩
  | vars => simp only [step, SLY.step, hd]; exact ⟨rfl, hx, ht, rfl⟩
  | getstate => exact getstate_agree ⟨hx, ht, hd⟩
  | setstate s => exact setstate_agree ⟨hx, ht, hd⟩ s hs

/-- Any number of calls. -/
theorem runOps_agree (ops : List YOp) : ∀ (y : Y) (l : LY), CohY y l → SLY.Fits l ops →
    runOps (step noFail) y ops = SLY.runOps l ops := by
  induction ops with
  | nil => intros; rfl
  | cons o os ih =>
    intro y l h hf
    obtain ⟨h1, h2⟩ := step_agree h o hf.1
    simp only [runOps, SLY.runOps, h1, ih _ _ h2 hf.2]

end SXY

end PyLean.PyIO
