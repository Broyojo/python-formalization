import PyLean.TextLibs.Wv.Write

/-! What the methods of `Wave_write` and `open` do on every path, Lib/wave.py:426-704. Each statement holds of exactly one function. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U : Type}

/-! ### The parameters -/

/-- A method that sets parameters: Error, and nothing changed, once audio has been written, for whatever arguments. -/
def Setter {α : Type} (rule : α → Wr × U → Res (Wr × U) Unit → Prop) (a : α) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  (s.1.dataW ≠ 0 → Err R (werr "cannot change parameters after starting to write") s) ∧ (s.1.dataW = 0 → rule a s R)
theorem setter_iff {α : Type} {rule : α → Wr × U → Res (Wr × U) Unit → Prop} {f : α → Wr → M (Wr × U) Unit}
    (h : ∀ a s R, rule a s R ↔ Then (f a s.1 s) R fun _ s => R = (.ok (), s)) : Only (Setter rule) fun a => unlessStarted (f a) := by
  intro a s R; rw [then_run]; unfold Setter unlessStarted started; ways []
  by_cases h0 : s.1.dataW = 0
  · simp [h0, h]
  · simp [h0]
def Stored (f : Wr → Wr) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := Ret R () (f s.1, s.2)
def ChannelsRule (n : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := if 1 ≤ n then Stored (fun w => { w with nch := n }) s R else Err R (werr "bad # of channels") s
/-- 4 or 8 bytes for floats, 1 to 4 for PCM -/
def WidthRule (n : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  (s.1.format = 3 → if n ∈ [4, 8] then Stored (fun w => { w with width := n }) s R else Err R (werr "unsupported sample width for IEEE float format") s) ∧
  (s.1.format ≠ 3 → if n ∈ [1, 2, 3, 4] then Stored (fun w => { w with width := n }) s R else Err R (werr "bad sample width") s)
/-- An exception of `int(round(framerate))` goes out; the outcome of that must be positive. -/
def RateRule (n : Py Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  match n with
  | .error e => Err R e s
  | .ok n => if 0 < n then Stored (fun w => { w with rate := n }) s R else Err R (werr "bad frame rate") s
def NframesRule (n : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := Stored (fun w => { w with nframes := n }) s R
def ComptypeRule (a : T × T) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  if a.1 = cs "NONE" then Stored (fun w => { w with comptype := some a.1, compname := some a.2 }) s R else Err R (werr "unsupported compression type") s
/-- 1 (PCM) or 3 (float). For floats, a sample width that is already set must be 4 or 8. -/
def FormatRule (f : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  if f ∉ [1, 3] then Err R (werr "unsupported wave format") s else if f = 3 ∧ s.1.width ∉ [0, 4, 8] then Err R (werr "unsupported sample width for IEEE float format") s else
    Stored (fun w => { w with format := f }) s R
theorem setnchannels_only : Only (Setter (U := U) ChannelsRule) setnchannels := setter_iff (f := fun n _ => _) fun n s R => by
  unfold ChannelsRule Stored; ways []
  by_cases h : 1 ≤ n
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
theorem setsampwidth_only : Only (Setter (U := U) WidthRule) setsampwidth := setter_iff fun n s R => by
  unfold WidthRule Stored; ways []
  by_cases h : s.1.format = 3
  · simp only [h, true_implies, ne_eq, not_true, false_implies, and_true, if_true]
    by_cases h1 : n = 4 ∨ n = 8
    · rw [if_pos (by simp; exact h1), if_neg (by simp [h1])]
    · rw [if_neg (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h1), if_pos h1]
  · simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and, if_false]
    by_cases h1 : 1 ≤ n ∧ n ≤ 4
    · rw [if_pos (by simp; omega), if_neg (by omega)]
    · rw [if_neg (by simp; omega), if_pos (by omega)]
theorem setframerate_only : Only (Setter (U := U) RateRule) setframerate := setter_iff (f := fun n _ => _) fun n s R => by
  unfold RateRule Stored; ways [lift_iff]
  cases n with
  | error e => simp
  | ok n =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
    by_cases h : 0 < n
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
theorem setnframes_only : Only (Setter (U := U) NframesRule) setnframes := setter_iff (f := fun n _ => _) fun n s R => by unfold NframesRule Stored; ways []
theorem setcomptype_only : Only (Setter (U := U) ComptypeRule) fun a => setcomptype a.1 a.2 := setter_iff (f := fun a _ => _) fun a s R => by
  unfold ComptypeRule Stored; ways []
  by_cases h : a.1 = cs "NONE" <;> simp [h]
theorem setformat_only : Only (Setter (U := U) FormatRule) setformat := setter_iff fun f s R => by
  unfold FormatRule Stored; ways []
  refine ite_congr_iff (by simp; omega) Iff.rfl (ite_congr_iff (by simp) Iff.rfl Iff.rfl)
/-- Six items are the parameters of PCM, seven end with the format; another number is ValueError. The items are checked and stored one after the other, so that an Error leaves those before it stored:
the channels, the format, the sample width, the rate, the frames, the compression. The format is checked against the sample width that was set before this call. -/
def ParamsRule (a : PArg) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  let go (p : Params) (f : Int) : Prop :=
    if p.nch < 1 then Err R (werr "bad # of channels") s else
    let w := { s.1 with nch := p.nch }
    if f ∉ [1, 3] then Err R (werr "unsupported wave format") (w, s.2) else
    if f = 3 ∧ s.1.width ∉ [0, 4, 8] then Err R (werr "unsupported sample width for IEEE float format") (w, s.2) else
    let w := { w with format := f }
    if p.width ∉ (if f = 3 then [4, 8] else [1, 2, 3, 4]) then Err R (werr (if f = 3 then "unsupported sample width for IEEE float format" else "bad sample width")) (w, s.2) else
    let w := { w with width := p.width }
    if p.rate ≤ 0 then Err R (werr "bad frame rate") (w, s.2) else
    let w := { w with rate := p.rate, nframes := p.nframes }
    if p.comptype ≠ cs "NONE" then Err R (werr "unsupported compression type") (w, s.2) else
    Ret R () ({ w with comptype := some (cs "NONE"), compname := some p.compname }, s.2)
  match a with
  | .six p => go p 1
  | .seven p f => go p f
  | .other n => Err R (.valueError (if n < 7 then "not enough values to unpack (expected 7, got " ++ toString n ++ ")" else "too many values to unpack (expected 7, got " ++ toString n ++ ")")) s
theorem set_then {α β : Type} {rule : α → Wr × U → Res (Wr × U) Unit → Prop} {f : α → M (Wr × U) Unit} (h : Only (Setter rule) f) (a : α) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) :
    Then (f a s) R k ↔ ∀ R1, Setter rule a s R1 → Then R1 R k := by
  simp only [h a s, forall_eq]
theorem params_go (p : Params) (f : Int) (s : Wr × U) (h0 : s.1.dataW = 0) (R : Res (Wr × U) Unit) :
    ParamsRule (.seven p f) s R ↔ Then ((do
      setnchannels p.nch; setformat f; setsampwidth p.width; setframerate (.ok p.rate); setnframes p.nframes; setcomptype p.comptype p.compname : M (Wr × U) Unit) s) R fun _ s => R = (.ok (), s) := by
  obtain ⟨w, u⟩ := s
  dsimp only at h0
  unfold ParamsRule setnchannels setformat setsampwidth setframerate setnframes setcomptype unlessStarted; dsimp only
  ways [lift_iff, h0, ne_eq, not_true, if_false, reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
  refine ite_iff Iff.rfl (ite_congr_iff (by simp; omega) Iff.rfl (ite_congr_iff (by simp) Iff.rfl ?_))
  by_cases h3 : f = 3
  · simp only [h3, if_true]
    refine ite_congr_iff (by simp) Iff.rfl (ite_iff Iff.rfl ?_)
    by_cases h : p.comptype = cs "NONE" <;> simp [h]
  · simp only [h3, if_false]
    refine ite_congr_iff (by simp; omega) Iff.rfl (ite_iff Iff.rfl ?_)
    by_cases h : p.comptype = cs "NONE" <;> simp [h]
theorem setparams_only : Only (Setter (U := U) ParamsRule) setparams := by
  intro a s R; rw [then_run]; unfold Setter setparams unlessStarted; ways []
  by_cases h0 : s.1.dataW = 0
  · simp only [h0, ne_eq, not_true, false_implies, true_implies, true_and, if_false]
    cases a with
    | seven p f =>
      rw [lift_iff]; simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
      have := params_go p f s h0 R; simp only [then_bind] at this; exact this
    | six p =>
      rw [lift_iff]; simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
      have := params_go p 1 s h0 R; simp only [then_bind] at this; exact this
    | other n =>
      rw [lift_iff]; simp only [reduceCtorEq, false_implies, implies_true, and_true, Except.error.injEq, forall_eq']
      unfold ParamsRule; dsimp only
      split <;> simp only [Err, toString, String.append_assoc] <;> exact Iff.rfl
  · simp [h0, started, Err]

/-- Error if the attribute is 0, that is, has not been set -/
def Needs (f : Wr → Int) (m : String) (_ : Unit) (s : Wr × U) (R : Res (Wr × U) Int) : Prop := (f s.1 = 0 → Err R (werr m) s) ∧ (f s.1 ≠ 0 → Ret R (f s.1) s)
theorem getSet_only (f : Wr → Int) (m : String) : Only (Needs (U := U) f m) fun _ => getSet f m := by
  intro a s R; rw [then_run]; unfold Needs getSet; ways []
  by_cases h : f s.1 = 0 <;> simp [h]
/-- AttributeError before `setcomptype` -/
def Has (f : Wr → Option T) (a : String) (_ : Unit) (s : Wr × U) (R : Res (Wr × U) T) : Prop :=
  match f s.1 with
  | some t => Ret R t s
  | none => Err R (.named "AttributeError" ("'Wave_write' object has no attribute '" ++ a ++ "'")) s
theorem noAttr_eq (a : String) : noAttr a = .named "AttributeError" ("'Wave_write' object has no attribute '" ++ a ++ "'") := by simp [noAttr, toString]
theorem attrOr_iff {β : Type} (a : String) (o : Option T) (s : Wr × U) (R : Res (Wr × U) β) (k : T → Wr × U → Prop) :
    Then (attrOr a o s) R k ↔ match o with | some t => k t s | none => R = (.error (noAttr a), s) := by
  cases o <;> simp only [attrOr, then_pure, then_raise]
theorem wGetcomptype_only : Only (Has (U := U) Wr.comptype "_comptype") fun _ => wGetcomptype := by
  intro a s R; rw [then_run]; unfold Has wGetcomptype; ways [attrOr_iff, noAttr_eq]
theorem wGetcompname_only : Only (Has (U := U) Wr.compname "_compname") fun _ => wGetcompname := by
  intro a s R; rw [then_run]; unfold Has wGetcompname; ways [attrOr_iff, noAttr_eq]
/-- Error unless channels, width and rate are set; then AttributeError before `setcomptype`. -/
def WParamsSteps (_ : Unit) (s : Wr × U) (R : Res (Wr × U) Params) : Prop :=
  if s.1.nch = 0 ∨ s.1.width = 0 ∨ s.1.rate = 0 then Err R (werr "not all parameters set") s else
  match s.1.comptype, s.1.compname with
  | none, _ => Err R (.named "AttributeError" "'Wave_write' object has no attribute '_comptype'") s
  | some _, none => Err R (.named "AttributeError" "'Wave_write' object has no attribute '_compname'") s
  | some t, some n => Ret R ⟨s.1.nch, s.1.width, s.1.rate, s.1.nframes, t, n⟩ s
theorem wGetparams_only : Only (WParamsSteps (U := U)) fun _ => wGetparams := by
  intro a s R; rw [then_run]; unfold WParamsSteps wGetparams; ways [attrOr_iff]
  refine ite_iff Iff.rfl ?_
  rcases s.1.comptype with _ | t <;> rcases s.1.compname with _ | n <;> exact Iff.rfl
/-- What is given is made of the attributes, and nothing is changed. -/
def WGives {α : Type} (f : Wr → α) (_ : Unit) (s : Wr × U) (R : Res (Wr × U) α) : Prop := Ret R (f s.1) s
def WGivesOne : Prop := ∀ U : Type, Only (WGives (U := U) id) (fun _ => writeEnter) ∧ Only (WGives (U := U) Wr.written) (fun _ => wGetnframes) ∧ Only (WGives (U := U) Wr.format) (fun _ => wGetformat) ∧
  Only (WGives (U := U) Wr.written) (fun _ => writeTell) ∧ Only (WGives (U := U) fun w => decide (w.format = 3)) (fun _ => needsFact)
theorem wGivesOne : WGivesOne := fun U => by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a s R <;> rfl

/-! ### Making the object -/

/-- Everything is as in a new object, but `_comptype`, `_compname`, the two positions and whether the file was opened here, which are left as they are. -/
def WInitSteps (_ : Unit) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  Ret R () ({ opened := s.1.opened, comptype := s.1.comptype, compname := s.1.compname, formPos := s.1.formPos, dataPos := s.1.dataPos }, s.2)
theorem writeInit_only : Only (WInitSteps (U := U)) fun _ => writeInit := by intro a s R; rw [then_run]; unfold WInitSteps writeInit; ways []
/-- A name is opened for writing bytes, and then belongs to the object. Nothing is written yet. -/
def WNewSteps (F : Fl U) (isPath : Bool) (u : U) (R : Res U Wr) : Prop :=
  if isPath = true then Then (F.openF "wb" u) R fun _ u => Ret R { opened := true } u else Ret R {} u
theorem writeNew_only (F : Fl U) : Only (WNewSteps F) (writeNew F) := by
  intro isPath u R; rw [then_run]; unfold WNewSteps writeNew
  have h : ∀ u, Then (orClose F isPath (do let (_, w) ← within { opened := isPath } writeInit; return w) u) R (fun a s => R = (.ok a, s)) ↔ Ret R { opened := isPath } u := by
    intro u; rw [← orClose_iff]; unfold OrClose
    have : (do let (_, w) ← within ({ opened := isPath } : Wr) (writeInit (U := U)); return w : M U Wr) u = (.ok { opened := isPath }, u) := rfl
    rw [this, tries_ok]; exact Iff.rfl
  cases isPath with
  | true => simp only [if_true, then_bind, h]
  | false => simp only [Bool.false_eq_true, if_false, then_bind, then_pure, h]
/-- `mode` is that of the argument, or else `f.mode` if there is one, or else 'rb'. -/
def OpenSteps (n : Nat) (F : Fl U) (a : Bool × Option (Option T)) (u : U) (R : Res U (Rd ⊕ Wr)) : Prop :=
  let go (m : Option T) (u : U) : Prop :=
    if m = some (cs "r") ∨ m = some (cs "rb") then Then (readNew n F a.1 u) R fun r u => Ret R (.inl r) u else
    if m = some (cs "w") ∨ m = some (cs "wb") then Then (writeNew F a.1 u) R fun w u => Ret R (.inr w) u else Err R (werr "mode must be 'r', 'rb', 'w', or 'wb'") u
  match a.2 with
  | some m => go m u
  | none => Then (F.hasMode u) R fun h u => if h = true then Then (F.mode u) R go else go (some (cs "rb")) u
theorem waveOpen_only (n : Nat) (F : Fl U) : Only (OpenSteps n F) fun a => waveOpen n F a.1 a.2 := by
  intro ⟨p, m⟩ u R; rw [then_run]; unfold OpenSteps waveOpen; dsimp only
  cases m with
  | some m => ways []
  | none => ways []

/-! ### Writing -/

/-- `write(struct.pack(...))`: struct.error for a number that does not fit, and then nothing is written; else one write of all of them -/
def Puts {β : Type} (F : Fl U) (l : List Fld) (s : Wr × U) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Prop :=
  match pack l with
  | .error e => Err R e s
  | .ok b => Sub (F.write b) s.1 s.2 R fun _ u => k (s.1, u)
theorem puts_iff {β : Type} (F : Fl U) (l : List Fld) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (putF F l s) R k ↔ Puts F l s R (k ()) := by
  unfold putF put Puts; ways [lift_iff]
  cases pack l <;> simp
theorem put_iff {β : Type} (F : Fl U) (b : B) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (put F b s) R k ↔ Sub (F.write b) s.1 s.2 R fun _ u => k () (s.1, u) := by
  unfold put; ways []
/-- The place where the file is, or none after AttributeError or OSError -/
def Place {β : Type} (F : Fl U) (s : Wr × U) (R : Res (Wr × U) β) (k : Option Int → U → Prop) : Prop :=
  Tries (F.tell s.2) (fun p u => k (some p) u) fun e u => if F.isAttr e = true ∨ F.isOS e = true then k none u else Err R e (s.1, u)
theorem place_iff {β : Type} (F : Fl U) (s : Wr × U) (R : Res (Wr × U) β) (k : Option Int → Wr × U → Prop) : Then (tellOr F s) R k ↔ Place F s R fun p u => k p (s.1, u) := by
  unfold tellOr Place; rw [low_iff', sub_try, tries_bind]; simp only [tries_pure]
  refine tries_congr (fun _ _ => Iff.rfl) fun e u => ?_
  by_cases h : F.isAttr e = true ∨ F.isOS e = true
  · simp only [if_pos h, sub_pure]
  · simp only [if_neg h, Err]
theorem quot_iff {β : Type} (a b : Int) (s : Wr × U) (R : Res (Wr × U) β) (k : Int → Wr × U → Prop) : Then (quot a b s) R k ↔ if b = 0 then Err R zeroDiv s else k (a.fdiv b) s := by
  unfold quot; ways []
def noFile (a : String) : PyExc := .named "AttributeError" ("'NoneType' object has no attribute '" ++ a ++ "'")
theorem alive_iff {β : Type} (a : String) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (alive a s) R k ↔ if s.1.gone = true then Err R (noFile a) s else k () s := by
  unfold alive noFile; ways []; simp [toString]
/-- The header, for `init` bytes of audio if no number of frames was set. AssertionError if it is there already, AttributeError after `close`. In this order: RIFF is written; the frames are counted; the file is asked where it is; one
write has the size of all that follows, WAVE and the format; for floats a chunk `fact` with the number of frames, and its place; `data`; its place, if there was a first one; the size of the audio. A
number that does not fit is struct.error, after what is already written. -/
def HeaderThen {β : Type} (F : Fl U) (init : Int) (s : Wr × U) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Prop :=
  let w := s.1
  if w.header = true then Err R (.assertionError "") s else if w.gone = true then Err R (noFile "write") s else
  Sub (F.write (cs "RIFF")) w s.2 R fun _ u =>
  if w.nframes = 0 ∧ w.nch * w.width = 0 then Err R zeroDiv (w, u) else
  let frames := if w.nframes = 0 then init.fdiv (w.nch * w.width) else w.nframes
  let size := frames * w.nch * w.width
  Place F ({ w with nframes := frames, dataL := size }, u) R fun form u =>
  let isF : Bool := decide (w.format = 3)
  let w1 := { w with nframes := frames, dataL := size, formPos := form }
  Puts F [.L ((36 + if isF = true then 12 else 0) + size + size % 2), .S (cs "WAVE"), .S (cs "fmt "), .L 16, .H w.format, .H w.nch, .L w.rate, .L (w.nch * w.rate * w.width), .H (w.nch * w.width), .H (w.width * 8)] (w1, u) R fun s =>
  let audio (w2 : Wr) (u : U) : Prop := Sub (F.write (cs "data")) w2 u R fun _ u =>
    let last (w3 : Wr) (u : U) : Prop := Puts F [.L size] (w3, u) R fun s => k ({ w3 with header := true }, s.2)
    if form.isSome = true then Sub F.tell w2 u R fun p u => last { w2 with dataPos := some p } u else last w2 u
  if isF = true then Sub (F.write (cs "fact")) w1 s.2 R fun _ u => Puts F [.L 4] (w1, u) R fun s => Place F (w1, s.2) R fun p u => Puts F [.L frames] ({ w1 with factPos := p }, u) R fun s => audio { w1 with factPos := p } s.2
  else audio w1 s.2
theorem puts_congr {β : Type} {F : Fl U} {l : List Fld} {s : Wr × U} {R : Res (Wr × U) β} {k k' : Wr × U → Prop} (h : ∀ u, k (s.1, u) ↔ k' (s.1, u)) : Puts F l s R k ↔ Puts F l s R k' := by
  unfold Puts; split
  · exact Iff.rfl
  · exact sub_congr fun _ u => h u
theorem place_congr {β : Type} {F : Fl U} {s : Wr × U} {R : Res (Wr × U) β} {k k' : Option Int → U → Prop} (h : ∀ p u, k p u ↔ k' p u) : Place F s R k ↔ Place F s R k' := by
  have : k = k' := by funext p u; exact propext (h p u)
  rw [this]
theorem header_iff {β : Type} (F : Fl U) (init : Int) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (writeHeader F init s) R k ↔ HeaderThen F init s R (k ()) := by
  obtain ⟨w, u⟩ := s
  unfold writeHeader HeaderThen needsFact; dsimp only
  ways [put_iff, puts_iff, place_iff, quot_iff, alive_iff]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl (sub_congr fun _ u => ?_))
  by_cases h0 : w.nframes = 0
  · simp only [h0, if_true, true_and]
    refine ite_iff Iff.rfl (place_congr fun p u => puts_congr fun u => ite_iff ?_ ?_)
    · exact Iff.rfl
    · exact Iff.rfl
  · simp only [h0, if_false, false_and]
    refine (place_congr fun p u => puts_congr fun u => ite_iff ?_ ?_)
    · exact Iff.rfl
    · exact Iff.rfl
def HeaderSteps (F : Fl U) (init : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := HeaderThen F init s R (Ret R ())
theorem writeHeader_only (F : Fl U) : Only (HeaderSteps F) (writeHeader F) := by intro a s R; rw [then_run]; exact (header_iff F a s R _).symm
/-- Nothing if the header is there; else Error for the first of channels, width and rate that is not set, and then the header. -/
def EnsureThen {β : Type} (F : Fl U) (n : Int) (s : Wr × U) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Prop :=
  if s.1.header = true then k s else
  if s.1.nch = 0 then Err R (werr "# channels not specified") s else if s.1.width = 0 then Err R (werr "sample width not specified") s else
  if s.1.rate = 0 then Err R (werr "sampling rate not specified") s else HeaderThen F n s R k
theorem ensure_iff {β : Type} (F : Fl U) (n : Int) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (ensureHeader F n s) R k ↔ EnsureThen F n s R (k ()) := by
  unfold ensureHeader EnsureThen; ways [header_iff]
  cases s.1.header <;> simp
def EnsureSteps (F : Fl U) (n : Int) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := EnsureThen F n s R (Ret R ())
theorem ensureHeader_only (F : Fl U) : Only (EnsureSteps F) (ensureHeader F) := by intro a s R; rw [then_run]; exact (ensure_iff F a s R _).symm
/-- AssertionError without a header; nothing if it has the right size; AttributeError after `close`. Else: where the file is; to the first place, and the size of all; to the place in `fact`, if there is one, and the number of whole
frames; to the place in `data`, and the size of the audio; and back. AttributeError if there is no place in `data`. -/
def PatchThen {β : Type} (F : Fl U) (s : Wr × U) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Prop :=
  let w := s.1
  if w.header = false then Err R (.assertionError "") s else if w.dataW = w.dataL then k s else if w.gone = true then Err R (noFile "tell") s else
  Sub F.tell w s.2 R fun cur u => Sub (F.seek w.formPos 0) w u R fun _ u => Puts F [.L ((if w.format = 3 then 48 else 36) + w.dataW + w.dataW % 2)] (w, u) R fun s =>
  let last (u : U) : Prop := match w.dataPos with
    | none => Err R (.named "AttributeError" "'Wave_write' object has no attribute '_data_length_pos'") (w, u)
    | some p => Sub (F.seek (some p) 0) w u R fun _ u => Puts F [.L w.dataW] (w, u) R fun s => Sub (F.seek (some cur) 0) w s.2 R fun _ u => k ({ w with dataL := w.dataW }, u)
  match w.factPos with
  | none => last s.2
  | some p => Sub (F.seek (some p) 0) w s.2 R fun _ u => if w.nch * w.width = 0 then Err R zeroDiv (w, u) else Puts F [.L (w.dataW.fdiv (w.nch * w.width))] (w, u) R fun s => last s.2
theorem patchEnd_iff {β : Type} (F : Fl U) (w : Wr) (cur : Int) (u : U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (patchHeader.end_ F w cur (w, u)) R k ↔ (match w.dataPos with
      | none => Err R (.named "AttributeError" "'Wave_write' object has no attribute '_data_length_pos'") (w, u)
      | some p => Sub (F.seek (some p) 0) w u R fun _ u => Puts F [.L w.dataW] (w, u) R fun s => Sub (F.seek (some cur) 0) w s.2 R fun _ u => k () ({ w with dataL := w.dataW }, u)) := by
  obtain ⟨g, o, nc, fo, wi, ra, nf, wr, dw, dl, fp, he, ct, cn, fop, dp⟩ := w
  unfold patchHeader.end_
  cases dp with
  | none => ways [noAttr_eq]; exact Iff.rfl
  | some p => ways [puts_iff]; exact sub_congr fun _ u => puts_congr fun u => Iff.rfl
theorem patch_iff {β : Type} (F : Fl U) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (patchHeader F s) R k ↔ PatchThen F s R (k ()) := by
  obtain ⟨⟨g, o, nc, fo, wi, ra, nf, wr, dw, dl, fp, he, ct, cn, fop, dp⟩, u⟩ := s
  unfold patchHeader PatchThen needsFact; dsimp only
  ways [alive_iff]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff Iff.rfl (sub_congr fun cur u => ?_)))
  have e : (36 + if decide (fo = 3) = true then 12 else 0 : Int) = if fo = 3 then 48 else 36 := by by_cases h : fo = 3 <;> simp [h]
  rw [e]
  refine sub_congr fun _ u => ?_
  rw [puts_iff]
  refine puts_congr fun u => ?_
  cases fp with
  | none => exact patchEnd_iff F _ cur u R k
  | some p =>
    dsimp only
    ways [quot_iff, puts_iff]
    refine sub_congr fun _ u => ite_iff Iff.rfl (puts_congr fun u => patchEnd_iff F _ cur u R k)
def PatchSteps (F : Fl U) (_ : Unit) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := PatchThen F s R (Ret R ())
theorem patchHeader_only (F : Fl U) : Only (PatchSteps F) fun _ => patchHeader F := by intro a s R; rw [then_run]; exact (patch_iff F s R _).symm
/-- The bytes of the data, or the exception of making them; the header, for that many bytes; then one write of all of them, with the bytes of each sample turned around on a big-endian machine; AttributeError in the place of the write after `close`. The bytes and
the whole frames are counted then, however much the file took. -/
def RawThen {β : Type} (big : Bool) (F : Fl U) (data : Data U) (s : Wr × U) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Prop :=
  Sub data.get s.1 s.2 R fun d u => EnsureThen F d.length (s.1, u) R fun s =>
    if s.1.width * s.1.nch = 0 then Err R zeroDiv s else
    match (if s.1.width ≠ 1 ∧ big = true then byteswap d s.1.width.toNat else .ok d) with
    | .error e => Err R e s
    | .ok o => if s.1.gone = true then Err R (noFile "write") s else Sub (F.write o) s.1 s.2 R fun _ u => k ({ s.1 with dataW := s.1.dataW + o.length, written := s.1.written + (d.length : Int).fdiv (s.1.width * s.1.nch) }, u)
theorem raw_iff {β : Type} (big : Bool) (F : Fl U) (data : Data U) (s : Wr × U) (R : Res (Wr × U) β) (k : Unit → Wr × U → Prop) : Then (writeRaw big F data s) R k ↔ RawThen big F data s R (k ()) := by
  unfold writeRaw RawThen; ways [ensure_iff, quot_iff, lift_iff, put_iff, alive_iff]
  refine sub_congr fun d u => iff_of_eq (congrArg _ (funext fun s => propext (ite_iff Iff.rfl ?_)))
  cases (if s.1.width ≠ 1 ∧ big = true then byteswap d s.1.width.toNat else .ok d) <;> simp [Err]
def RawSteps (big : Bool) (F : Fl U) (data : Data U) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop := RawThen big F data s R (Ret R ())
theorem writeRaw_only (big : Bool) (F : Fl U) : Only (RawSteps big F) (writeRaw big F) := by intro a s R; rw [then_run]; exact (raw_iff big F a s R _).symm
/-- The same, and then the header is corrected if its size is not what has been written -/
def FramesWSteps (big : Bool) (F : Fl U) (data : Data U) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  RawThen big F data s R fun s => if s.1.dataL = s.1.dataW then Ret R () s else PatchThen F s R (Ret R ())
theorem writeframes_only (big : Bool) (F : Fl U) : Only (FramesWSteps big F) (writeframes big F) := by
  intro a s R; rw [then_run]; unfold FramesWSteps writeframes; ways [raw_iff, patch_iff]
  refine iff_of_eq (congrArg _ (funext fun s => propext ?_))
  by_cases h : s.1.dataL = s.1.dataW
  · simp [h, Ret]
  · simp only [h, ne_eq, not_false_eq_true, if_true, if_false]; exact Iff.rfl
/-- With a file that is true: the header, if there is none yet; one byte 0 after an odd number of bytes; the header is corrected if its size is not what has been written; `flush`. In any case, after an
exception too, `_file` is None then, and a file that was opened here is closed, once. An exception of that replaces the first. -/
def WCloseSteps (F : Fl U) (_ : Unit) (s : Wr × U) (R : Res (Wr × U) Unit) : Prop :=
  ∃ R1 : Res (Wr × U) Unit, (if s.1.gone = true then Ret R1 () s else Sub F.truth s.1 s.2 R1 fun t u => if t = false then Ret R1 () (s.1, u) else
      EnsureThen F 0 (s.1, u) R1 fun s =>
        let fix (s : Wr × U) : Prop :=
          let done (s : Wr × U) : Prop := Sub F.flush s.1 s.2 R1 fun _ u => Ret R1 () (s.1, u)
          if s.1.dataL = s.1.dataW then done s else PatchThen F s R1 done
        if s.1.dataW % 2 = 1 then Sub (F.write [0]) s.1 s.2 R1 fun _ u => fix (s.1, u) else fix s) ∧
    if R1.2.1.opened = true then Sub F.close { R1.2.1 with gone := true, opened := false } R1.2.2 R fun _ u => R = (R1.1, { R1.2.1 with gone := true, opened := false }, u)
    else R = (R1.1, { R1.2.1 with gone := true }, R1.2.2)
def closeBody (F : Fl U) : M (Wr × U) Unit := do
  let w ← self_
  if w.gone = false then
    let t ← low F.truth
    if t = true then
      ensureHeader F 0
      if (← self_).dataW % 2 = 1 then put F [0]
      let w ← self_
      if w.dataL ≠ w.dataW then patchHeader F
      low F.flush
    else return ()
  else return ()
theorem closeBody_only (F : Fl U) (s : Wr × U) (R1 : Res (Wr × U) Unit) : (if s.1.gone = true then Ret R1 () s else Sub F.truth s.1 s.2 R1 fun t u => if t = false then Ret R1 () (s.1, u) else
      EnsureThen F 0 (s.1, u) R1 fun s =>
        let fix (s : Wr × U) : Prop :=
          let done (s : Wr × U) : Prop := Sub F.flush s.1 s.2 R1 fun _ u => Ret R1 () (s.1, u)
          if s.1.dataL = s.1.dataW then done s else PatchThen F s R1 done
        if s.1.dataW % 2 = 1 then Sub (F.write [0]) s.1 s.2 R1 fun _ u => fix (s.1, u) else fix s) ↔ R1 = closeBody F s := by
  rw [then_run]; unfold closeBody; ways [ensure_iff, put_iff, patch_iff]
  cases s.1.gone with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, if_false, if_true]
    refine sub_congr fun t u => ?_
    cases t with
    | false => simp
    | true =>
      simp only [Bool.true_eq_false, if_false, if_true, ne_eq, ite_not]
theorem writeClose_only (F : Fl U) : Only (WCloseSteps F) fun _ => writeClose F := by
  intro a s R; unfold WCloseSteps
  simp only [closeBody_only, exists_eq_left]
  rw [then_run]
  show _ ↔ Then (finallyX (closeBody F) _ s) R _
  rw [then_finally]; ways []
  rcases closeBody F s with ⟨r, w, u⟩
  dsimp only
  have h : ∀ x : Wr × U, Then (r, x) R (fun a s => R = (.ok a, s)) ↔ R = (r, x) := fun x => (then_run (m := fun _ => (r, x)) (s := x)).symm
  simp only [h]
end
end PyLean.TextLibs.Wv
