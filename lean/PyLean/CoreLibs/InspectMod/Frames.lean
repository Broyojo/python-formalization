import PyLean.CoreLibs.InspectMod.ObjWrong

/-! Lib/inspect.py, CPython 3.15.2: the records of frames, :1577-1700. The attributes of frames, tracebacks and code objects have the types that the interpreter gives them; each read may raise. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- Four numbers or None: line, end line, column, end column. -/
abbrev Pos := Option Int × Option Int × Option Int × Option Int
structure TB where
  filename : PStr
  lineno : Option Int
  function : PStr
  context : Option (List PStr)
  index : Option Int
  positions : Pos
  deriving DecidableEq, Repr
/-- What `getframeinfo` asks. `fileOf` is `getsourcefile(frame) or getfile(frame)`, and `source` is `findsource(frame)`. -/
structure FQ (ω U : Type) where
  isTb : U → M ω U Bool
  isFrame : U → M ω U Bool
  tbFrame : U → M ω U U
  tbLasti : U → M ω U Int
  tbLineno : U → M ω U (Option Int)
  fLineno : U → M ω U (Option Int)
  fLasti : U → M ω U Int
  fCode : U → M ω U U
  coName : U → M ω U PStr
  coPositions : U → M ω U (List Pos)
  repr : U → M ω U PStr
  fileOf : U → M ω U PStr
  source : U → M ω U (List PStr)
  isOSError : Exc U → Bool

section
variable {ω U β : Type} [DecidableEq U] (Q : FQ ω U)

/-- `_get_code_position`, :1596-1600; `next` without a default is a StopIteration at the end. -/
def codePos (i : U × Int) : M ω U Pos := do
  if i.2 < 0 then pure (none, none, none, none)
  else
    let l ← Q.coPositions i.1
    match l[(i.2 / 2).toNat]? with
    | some p => pure p
    | none => err "StopIteration" []
/-- `_get_code_position_from_tb`, :1592-1593. -/
def codePosTb (tb : U) : M ω U Pos := do
  let f ← Q.tbFrame tb
  let c ← Q.fCode f
  let i ← Q.tbLasti tb
  codePos Q (c, i)
/-- `lines[a:b]` for `0 ≤ a`, where a negative `b` counts from the end. -/
def slice {A : Type} (l : List A) (a b : Int) : List A := let e := if b < 0 then max 0 (l.length + b) else b; (l.take e.toNat).drop a.toNat
/-- The lines, and the index of the line `lineno`, :1630-1638. -/
def window (l : List PStr) (n ctx : Int) : List PStr × Int :=
  let start := max 0 (min (n - 1 - ctx / 2) (l.length - ctx))
  (slice l start (start + ctx), n - 1 - start)
def noInt : PStr := cs "unsupported operand type(s) for -: 'NoneType' and 'int'"
/-- `getframeinfo`, :1610-1623: the frame and its positions. -/
def place (o : U) : M ω U (U × Pos) := do
  let r : U × Option Int × Pos ← (do
    if ← Q.isTb o then
      let p ← codePosTb Q o
      let n ← Q.tbLineno o
      let f ← Q.tbFrame o
      pure (f, n, p)
    else
      let n ← Q.fLineno o
      let c ← Q.fCode o
      let i ← Q.fLasti o
      let p ← codePos Q (c, i)
      pure (o, n, p))
  pure (r.1, if r.2.2.1 = none then (r.2.1, r.2.2.2) else r.2.2)
def context (f : U) (ctx : Int) (lineno : Option Int) : M ω U (Option (List PStr × Int)) := do
  if ctx > 0 then
    match lineno with
    | none => err "TypeError" noInt
    | some n => do
      let l ← tryX (do pure (some (← Q.source f))) fun e => if Q.isOSError e then some (pure none) else none
      pure (l.map fun l => window l n ctx)
  else pure none
def frameInfo (i : U × Int) : M ω U TB := do
  let r ← place Q i.1
  if ← Q.isFrame r.1 then
    let file ← Q.fileOf r.1
    let w ← context Q r.1 i.2 r.2.1
    let c ← Q.fCode r.1
    let name ← Q.coName c
    pure ⟨file, r.2.1, name, w.map (·.1), w.map (·.2), r.2⟩
  else
    let t ← Q.repr r.1
    err "TypeError" (t ++ cs " is not a frame or traceback object")

/-! ### What the lines are -/

/-- For a line of the source: the lines are `min ctx (length)` neighbours in the source, one of them is that line, at the index; and it is in the middle, except at the ends of the source. -/
def WindowIs (l : List PStr) (n ctx : Int) (r : List PStr × Int) : Prop :=
  ∃ pre post, l = pre ++ r.1 ++ post ∧ (r.1.length : Int) = min ctx l.length ∧ r.2 = n - 1 - pre.length ∧ 0 ≤ r.2 ∧ r.2 < r.1.length ∧
    (r.2 = ctx / 2 ∨ (r.2 < ctx / 2 ∧ pre = []) ∨ (r.2 > ctx / 2 ∧ post = []))
theorem window_is (l : List PStr) (n ctx : Int) (h1 : 0 < ctx) (h2 : 1 ≤ n) (h3 : n ≤ l.length) : WindowIs l n ctx (window l n ctx) := by
  unfold window slice
  dsimp only
  generalize hs : max 0 (min (n - 1 - ctx / 2) ((l.length : Int) - ctx)) = s
  have h0 : 0 ≤ s := by omega
  have hd : 0 ≤ ctx / 2 ∧ ctx / 2 < ctx := by omega
  rw [if_neg (by omega)]
  refine ⟨l.take s.toNat, l.drop (s + ctx).toNat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : l.take s.toNat = (l.take (s + ctx).toNat).take s.toNat := by rw [List.take_take]; congr 1; omega
    rw [e, List.take_append_drop, List.take_append_drop]
  · simp only [List.length_drop, List.length_take]; omega
  · simp only [List.length_take]; omega
  · dsimp only; omega
  · simp only [List.length_drop, List.length_take]; omega
  · dsimp only
    by_cases a : n - 1 - s = ctx / 2
    · exact .inl a
    · by_cases b : n - 1 - s < ctx / 2
      · exact .inr (.inl ⟨b, by have : s = 0 := by omega
                                rw [this]; rfl⟩)
      · exact .inr (.inr ⟨by omega, List.drop_eq_nil_of_le (by omega)⟩)
/-- There is only one such window. -/
theorem window_only (l : List PStr) (n ctx : Int) (h1 : 0 < ctx) (r r' : List PStr × Int) (h : WindowIs l n ctx r) (h' : WindowIs l n ctx r') : r = r' := by
  obtain ⟨a, i⟩ := r
  obtain ⟨b, j⟩ := r'
  obtain ⟨p, q, e, le, ie, i0, i1, m⟩ := h
  obtain ⟨p', q', e', le', ie', j0, j1, m'⟩ := h'
  dsimp only at *
  have ll : l.length = p.length + a.length + q.length := by rw [e]; simp; omega
  have ll' : l.length = p'.length + b.length + q'.length := by rw [e']; simp; omega
  have hp : p.length = p'.length := by
    have c1 : i = ctx / 2 ∨ (i < ctx / 2 ∧ p.length = 0) ∨ (i > ctx / 2 ∧ q.length = 0) := m.imp id (Or.imp (fun h => ⟨h.1, by rw [h.2]; rfl⟩) fun h => ⟨h.1, by rw [h.2]; rfl⟩)
    have c2 : j = ctx / 2 ∨ (j < ctx / 2 ∧ p'.length = 0) ∨ (j > ctx / 2 ∧ q'.length = 0) := m'.imp id (Or.imp (fun h => ⟨h.1, by rw [h.2]; rfl⟩) fun h => ⟨h.1, by rw [h.2]; rfl⟩)
    omega
  have hab : a.length = b.length := by omega
  have e2 : (p ++ a) ++ q = (p' ++ b) ++ q' := by rw [← e, ← e']
  have t1 := List.append_inj_left e2 (by simp; omega)
  have t2 := List.append_inj_right t1 hp
  rw [t2, ie, ie', hp]

/-! ### What the functions do -/

def CodePosIs (i : U × Int) (s : ω) (R : Out (Exc U) ω β) (k : Pos → ω → Prop) : Prop :=
  (i.2 < 0 → k (none, none, none, none) s) ∧ (0 ≤ i.2 → Then (Q.coPositions i.1 s) R fun l s => (∀ p, l[(i.2 / 2).toNat]? = some p → k p s) ∧ (l[(i.2 / 2).toNat]? = none → R = (.error (.py "StopIteration" []), s)))
theorem codePos_iff (i : U × Int) (s : ω) (R : Out (Exc U) ω β) (k : Pos → ω → Prop) : CodePosIs Q i s R k ↔ Then (codePos Q i s) R k := by
  unfold CodePosIs codePos
  rw [then_ite]
  by_cases h : i.2 < 0
  · rw [if_pos h, then_pure]; exact ⟨fun H => H.1 h, fun H => ⟨fun _ => H, fun h' => absurd h (by omega)⟩⟩
  · rw [if_neg h, then_bind]
    have h' : 0 ≤ i.2 := by omega
    refine ⟨fun H => ?_, fun H => ⟨fun a => absurd a h, fun _ => ?_⟩⟩
    · refine (then_congr fun l s => ?_).1 (H.2 h')
      cases l[(i.2 / 2).toNat]? <;> simp [then_pure, then_err]
    · refine (then_congr fun l s => ?_).2 H
      cases l[(i.2 / 2).toNat]? <;> simp [then_pure, then_err]
def CodePosTbIs (tb : U) (s : ω) (R : Out (Exc U) ω β) (k : Pos → ω → Prop) : Prop :=
  Then (Q.tbFrame tb s) R fun f s => Then (Q.fCode f s) R fun c s => Then (Q.tbLasti tb s) R fun i s => CodePosIs Q (c, i) s R k
theorem codePosTb_iff (tb : U) (s : ω) (R : Out (Exc U) ω β) (k : Pos → ω → Prop) : CodePosTbIs Q tb s R k ↔ Then (codePosTb Q tb s) R k := by unfold CodePosTbIs codePosTb; simp only [then_bind, codePos_iff]
/-- The frame, and the positions; without a line the positions have the line number of the frame or traceback, and keep the other three. -/
def PlaceIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U × Pos → ω → Prop) : Prop :=
  let fin (f : U) (n : Option Int) (p : Pos) (s : ω) := k (f, if p.1 = none then (n, p.2) else p) s
  Then (Q.isTb o s) R fun b s =>
    if b then CodePosTbIs Q o s R fun p s => Then (Q.tbLineno o s) R fun n s => Then (Q.tbFrame o s) R fun f s => fin f n p s
    else Then (Q.fLineno o s) R fun n s => Then (Q.fCode o s) R fun c s => Then (Q.fLasti o s) R fun i s => CodePosIs Q (c, i) s R fun p s => fin o n p s
/-- The lines around the line; None if there is no context to give or no source. A frame without a line number has no lines, which is a TypeError. -/
def ContextIs (f : U) (ctx : Int) (n : Option Int) (s : ω) (R : Out (Exc U) ω β) (k : Option (List PStr × Int) → ω → Prop) : Prop :=
  if ctx > 0 then match n with
    | none => R = (.error (.py "TypeError" noInt), s)
    | some n => Tries (Q.source f s) (fun l s => k (some (window l n ctx)) s) fun e s => if Q.isOSError e then k none s else R = (.error e, s)
  else k none s
def FrameInfoIs (i : U × Int) (s : ω) (R : Out (Exc U) ω β) (k : TB → ω → Prop) : Prop :=
  PlaceIs Q i.1 s R fun r s => Then (Q.isFrame r.1 s) R fun b s =>
    if b then Then (Q.fileOf r.1 s) R fun file s => ContextIs Q r.1 i.2 r.2.1 s R fun w s => Then (Q.fCode r.1 s) R fun c s => Then (Q.coName c s) R fun name s => k ⟨file, r.2.1, name, w.map (·.1), w.map (·.2), r.2⟩ s
    else Then (Q.repr r.1 s) R fun t s => R = (.error (.py "TypeError" (t ++ cs " is not a frame or traceback object")), s)
theorem place_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U × Pos → ω → Prop) : PlaceIs Q o s R k ↔ Then (place Q o s) R k := by
  unfold PlaceIs place
  simp only [then_bind, then_ite, then_pure, codePosTb_iff, codePos_iff]
theorem context_iff (f : U) (ctx : Int) (n : Option Int) (s : ω) (R : Out (Exc U) ω β) (k : Option (List PStr × Int) → ω → Prop) : ContextIs Q f ctx n s R k ↔ Then (context Q f ctx n s) R k := by
  unfold ContextIs context
  rw [then_ite]
  by_cases h : ctx > 0
  · rw [if_pos h, if_pos h]
    cases n with
    | none => dsimp only; rw [then_err]
    | some n =>
      dsimp only
      rw [then_bind, then_caught]
      simp only [then_pure, Option.map_some, Option.map_none]
  · rw [if_neg h, if_neg h, then_pure]
theorem frameInfoE : Only (FrameInfoIs Q) (frameInfo Q) := only fun i s R k => by
  unfold FrameInfoIs frameInfo
  simp only [then_bind, then_ite, then_pure, then_err, place_iff, context_iff]
theorem codePosE : Only (CodePosIs Q) (codePos Q) := only (codePos_iff Q)
theorem codePosTbE : Only (CodePosTbIs Q) (codePosTb Q) := only (codePosTb_iff Q)
end
end PyLean.CoreLibs.InspectMod
