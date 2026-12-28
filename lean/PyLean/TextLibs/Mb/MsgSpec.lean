import PyLean.TextLibs.Mb.Msg
import PyLean.TextLibs.Mb.FileSpec

/-!
The statements about the message classes: what each method leaves, and in which order it asks for something outside.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U D C R : Type} {W : MsgW U D C R} {h : PyExc → Msg D R × U → Prop} {s : Msg D R × U}

/-! ### Small steps -/

/-- The first header of the name gets the value; if there is none, the name goes to the end with it. -/
def StoreIs (W : MsgW U D C R) (name v : T) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  match replaceB W s.1.base name (.s v) with
  | .ok b => k () ({ s.1 with base := b }, s.2)
  | .error e => if W.isA "KeyError" e = true then Val h (putB W s.1.base name (.s v)) s fun b s => k () ({ s.1 with base := b }, s.2) else h e s
theorem store_iff {name v : T} {k : Unit → Msg D R × U → Prop} : Tries (store W name v s) k h ↔ StoreIs W name v h s k := by
  unfold store StoreIs; rw [tries_bind, tries_self, tries_bind, tries_catch, tries_lift]
  cases replaceB W s.1.base name (.s v) with
  | ok b => exact tries_set
  | error e =>
    dsimp only [Val]; refine ite_iff ?_ Iff.rfl
    rw [tries_lift]; exact val_congr (fun _ _ => tries_set) fun _ _ => Iff.rfl
/-- `Status` has those of the letters R and O that are among the flags, `X-Status` those of D, F and A, and then all others, each once, in the order of their code points. -/
def MbSetIs (W : MsgW U D C R) (f : T) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  StoreIs W (cs "Status") (pick (cs "RO") f) h s fun _ s => StoreIs W (cs "X-Status") (pick (cs "DFA") f ++ sortN ((uniq f).filter fun c => c ∉ cs "RODFA")) h s k
theorem storeIs_congr {name v : T} {k k' : Unit → Msg D R × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : StoreIs W name v h s k ↔ StoreIs W name v h s k' := by
  have : k = k' := by funext a s; exact propext (H a s)
  rw [this]
theorem mbSet_iff {f : T} {k : Unit → Msg D R × U → Prop} : Tries (mbSet W f s) k h ↔ MbSetIs W f h s k := by
  unfold mbSet MbSetIs; rw [tries_bind, store_iff]; exact storeIs_congr fun _ _ => store_iff
/-- The flags that are there and the new ones -/
def MbAddIs (W : MsgW U D C R) (f : T) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop := Val h (mbFlags W s.1) s fun l s => MbSetIs W (uniq (l ++ f)) h s k
theorem mbAdd_iff {f : T} {k : Unit → Msg D R × U → Prop} : Tries (mbAdd W f s) k h ↔ MbAddIs W f h s k := by
  unfold mbAdd MbAddIs; rw [tries_bind, tries_self, tries_bind]; exact tries_lift.trans (val_congr (fun _ _ => mbSet_iff) fun _ _ => Iff.rfl)
/-- Nothing for a message with neither of the two headers; else the flags without those -/
def MbRemoveIs (W : MsgW U D C R) (f : T) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  if hasB W s.1.base (cs "Status") = true ∨ hasB W s.1.base (cs "X-Status") = true then Val h (mbFlags W s.1) s fun l s => MbSetIs W ((uniq l).filter fun c => c ∉ f) h s k else k () s
theorem mbRemove_iff {f : T} {k : Unit → Msg D R × U → Prop} : Tries (mbRemove W f s) k h ↔ MbRemoveIs W f h s k := by
  unfold mbRemove MbRemoveIs; rw [tries_bind, tries_self, tries_ite]; refine ite_iff ?_ tries_pure
  rw [tries_bind, tries_lift]; exact val_congr (fun _ _ => mbSet_iff) fun _ _ => Iff.rfl
/-- The text; with a time a space and what asctime gives, for True of what gmtime gives now -/
def FromIs (W : MsgW U D C R) (f : T) (t : Time C) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  let fin := fun f s => k () ({ s.1 with from_ := f }, s.2)
  let at_ := fun c s => Ta.Out h (W.asctime c) s fun a s => fin (f ++ 32 :: a) s
  match t with | .none_ => fin f s | .now => Ta.Out h (W.gmtime none) s at_ | .at_ c => at_ c s
theorem from_iff {f : T} {t : Time C} {k : Unit → Msg D R × U → Prop} : Tries (setFrom W f t s) k h ↔ FromIs W f t h s k := by
  unfold setFrom FromIs; rw [tries_bind]; cases t with
  | none_ => exact tries_pure.trans tries_set
  | now => pushO []
  | at_ c => pushO []
/-- What `float` gives; a ValueError of it is a TypeError. -/
def DateIs (W : MsgW U D C R) (d : D) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  Tries (W.float d s.2) (fun x u => k () ({ s.1 with date := some x }, u)) fun e u => h (if W.isA "ValueError" e = true then .typeError (Zf.str (cs "can't convert to float: " ++ W.dateText d)) else e) (s.1, u)
theorem date_iff {d : D} {k : Unit → Msg D R × U → Prop} : Tries (setDate W d s) k h ↔ DateIs W d h s k := by
  unfold setDate DateIs; rw [tries_bind, tries_catch, tries_low]; refine tries_congr (fun _ _ => tries_set) fun e u => ?_
  dsimp only
  by_cases c : W.isA "ValueError" e = true
  · rw [ite_eq_left c, ite_eq_left c]; exact tries_raise
  · rw [ite_eq_right c, ite_eq_right c]
end

/-! ### The methods as functions of the message, where nothing outside is asked -/

/-- A method that changes the message or raises, and does nothing else -/
def Plain {A : Type} (g : ∀ {U D R : Type}, A → MM U D R Unit) (what : ∀ {D R : Type}, A → Msg D R → Py (Msg D R)) : Prop := ∀ (U D R : Type) (a : A) (m : Msg D R) (u : U), g a (m, u) = match what a m with | .ok m' => (.ok (), m', u) | .error e => (.error e, m, u)
/-- The part behind "2,", or nothing -/
def MdGetSpec (g : ∀ {D R : Type}, Msg D R → T) : Prop := ∀ (D R : Type) (m : Msg D R), (∀ f, m.info = cs "2," ++ f → g m = f) ∧ ((¬∃ f, m.info = cs "2," ++ f) → g m = [])
theorem mdGet_spec : MdGetSpec mdFlags := by
  intro D R m; refine ⟨fun f h => by show mdFlags m = f; unfold mdFlags; rw [h]; rfl, fun h => ?_⟩
  show mdFlags m = []; unfold mdFlags; rw [ite_eq_right]; intro p; obtain ⟨t, p⟩ := List.isPrefixOf_iff_prefix.1 p; exact h ⟨t, p.symm⟩
/-- What `''.join(sorted(f))` is: the same characters, each as often, in the order of their code points -/
def Sorted (f r : T) : Prop := r.Perm f ∧ r.Pairwise (· ≤ ·)
theorem insertN_perm (x : Nat) : ∀ l : T, (insertN x l).Perm (x :: l)
  | [] => .refl _
  | y :: r => by unfold insertN; split; exact .refl _; exact ((insertN_perm x r).cons y).trans (.swap x y r)
theorem insertN_sorted (x : Nat) : ∀ l : T, l.Pairwise (· ≤ ·) → (insertN x l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertN]
  | y :: r, h => by
    unfold insertN; split
    · rename_i c; refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact c
      · exact Nat.le_trans c ((List.pairwise_cons.1 h).1 z hz)
    · rename_i c; refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertN_sorted x r (List.pairwise_cons.1 h).2⟩
      rcases List.mem_cons.1 ((insertN_perm x r).mem_iff.1 hz) with rfl | hz
      · omega
      · exact (List.pairwise_cons.1 h).1 z hz
theorem sortN_sorted : ∀ l : T, Sorted l (sortN l)
  | [] => ⟨.refl _, .nil⟩
  | x :: r => let ih := sortN_sorted r; ⟨(insertN_perm x _).trans (ih.1.cons x), insertN_sorted x _ ih.2⟩
theorem uniq_mem {f : T} {c : Nat} : c ∈ uniq f ↔ c ∈ f := by unfold uniq; exact List.mem_eraseDups
theorem dedup_nodup : ∀ (n : Nat) (f : T), f.length ≤ n → (List.eraseDups f).Nodup
  | _, [], _ => by simp
  | n + 1, x :: r, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun c => ?_, dedup_nodup n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))⟩
    have := List.mem_filter.1 (List.mem_eraseDups.1 c); simp at this
theorem uniq_nodup (f : T) : (uniq f).Nodup := dedup_nodup _ f (Nat.le_refl _)
/-- set_flags: `_info` is "2," with the flags sorted, also those that come more than once. add_flag: with all flags that are there or in the text, each once. remove_flag: nothing if there are none; else with those that are there and not in the text, each once. Nothing else changes. -/
def MdFlagsSpec (set add remove : ∀ {U D R : Type}, T → MM U D R Unit) : Prop :=
  (∀ (U D R : Type) (f : T) (m : Msg D R) (u : U), ∃ r, Sorted f r ∧ set f (m, u) = (.ok (), { m with info := cs "2," ++ r }, u)) ∧
  (∀ (U D R : Type) (f : T) (m : Msg D R) (u : U), ∃ r, r.Nodup ∧ r.Pairwise (· ≤ ·) ∧ (∀ c, c ∈ r ↔ c ∈ mdFlags m ∨ c ∈ f) ∧ add f (m, u) = (.ok (), { m with info := cs "2," ++ r }, u)) ∧
  ∀ (U D R : Type) (f : T) (m : Msg D R) (u : U), if mdFlags m = [] then remove f (m, u) = (.ok (), m, u) else ∃ r, r.Nodup ∧ r.Pairwise (· ≤ ·) ∧ (∀ c, c ∈ r ↔ c ∈ mdFlags m ∧ c ∉ f) ∧ remove f (m, u) = (.ok (), { m with info := cs "2," ++ r }, u)
theorem mdFlags_spec : MdFlagsSpec mdSet mdAdd mdRemove := by
  refine ⟨fun U D R f m u => ⟨sortN f, sortN_sorted f, rfl⟩, fun U D R f m u => ?_, fun U D R f m u => ?_⟩
  · have g := sortN_sorted (uniq (mdFlags m ++ f))
    exact ⟨_, g.1.nodup_iff.2 (uniq_nodup _), g.2, fun c => by rw [g.1.mem_iff, uniq_mem, List.mem_append], rfl⟩
  · split
    · rename_i c; show mdRemove f (m, u) = _; unfold mdRemove; rw [bind_run]; show (if mdFlags m ≠ [] then _ else _ : MM U D R Unit) (m, u) = _; rw [ite_eq_right (by simp [c])]; rfl
    · rename_i c
      have g := sortN_sorted ((uniq (mdFlags m)).filter fun c => c ∉ f)
      refine ⟨_, g.1.nodup_iff.2 ((uniq_nodup _).filter _), g.2, fun x => by rw [g.1.mem_iff, List.mem_filter, uniq_mem]; simp, ?_⟩
      show mdRemove f (m, u) = _; unfold mdRemove; rw [bind_run]; show (if mdFlags m ≠ [] then _ else _ : MM U D R Unit) (m, u) = _; rw [ite_eq_left c]; rfl
def SubdirSpec (g : ∀ {U D R : Type}, T → MM U D R Unit) : Prop := Plain g fun t m => if t = cs "new" ∨ t = cs "cur" then .ok { m with subdir := t } else .error (.valueError (Zf.str (cs "subdir must be 'new' or 'cur': " ++ t)))
theorem subdir_spec : SubdirSpec setSubdir := by intro U D R a m u; show setSubdir a (m, u) = _; unfold setSubdir; dsimp only; split <;> rfl
def InfoSpec (g : ∀ {U D R : Type}, T ⊕ T → MM U D R Unit) : Prop := Plain g fun i m => match i with | .inl t => .ok { m with info := t } | .inr ty => .error (.typeError (Zf.str (cs "info must be a string: " ++ ty)))
theorem info_spec : InfoSpec setInfo := by intro U D R a m u; cases a <;> rfl
def DateSpec (g : ∀ {U D C R : Type}, MsgW U D C R → D → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun a s X => DateIs W a (Err X) s (Ret X)) (g W)
theorem date_spec : DateSpec setDate := by intro _ _ _ _ _ _ _ _; rw [run_iff]; exact date_iff.symm
def FromSpec (g : ∀ {U D C R : Type}, MsgW U D C R → T × Time C → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun a s X => FromIs W a.1 a.2 (Err X) s (Ret X)) (g W)
theorem from_spec : FromSpec fun W a => setFrom W a.1 a.2 := by intro _ _ _ _ _ _ _ _; rw [run_iff]; exact from_iff.symm
/-- The value of the first header Status and then of the first X-Status, '' for one that is not there; a value with surrogates is a Header, and then it is the TypeError of `+`. -/
def MbGetSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Msg D R → Py T) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R) (m : Msg D R),
  g W m = match (getB W m.base (cs "Status")).getD (.s []), (getB W m.base (cs "X-Status")).getD (.s []) with
    | .s a, .s b => .ok (a ++ b)
    | .s _, .h _ _ => .error (.typeError "can only concatenate str (not \"Header\") to str")
    | .h _ _, .s _ => .error (.typeError "unsupported operand type(s) for +: 'Header' and 'str'")
    | .h _ _, .h _ _ => .error (.typeError "unsupported operand type(s) for +: 'Header' and 'Header'")
theorem mbGet_spec : MbGetSpec mbFlags := by intro U D C R W m; show mbFlags W m = _; unfold mbFlags; cases (getB W m.base (cs "Status")).getD (.s []) <;> cases (getB W m.base (cs "X-Status")).getD (.s []) <;> rfl
def MbSpec (Steps : ∀ {U D C R : Type}, MsgW U D C R → T → (PyExc → Msg D R × U → Prop) → Msg D R × U → (Unit → Msg D R × U → Prop) → Prop) (g : ∀ {U D C R : Type}, MsgW U D C R → T → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun a s X => Steps W a (Err X) s (Ret X)) (g W)
def MbFlagsSpec (set add remove : ∀ {U D C R : Type}, MsgW U D C R → T → MM U D R Unit) : Prop := MbSpec (fun W => MbSetIs W) set ∧ MbSpec (fun W => MbAddIs W) add ∧ MbSpec (fun W => MbRemoveIs W) remove
theorem mbFlags_spec : MbFlagsSpec mbSet mbAdd mbRemove := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ _ _ <;> rw [run_iff]
  · exact mbSet_iff.symm
  · exact mbAdd_iff.symm
  · exact mbRemove_iff.symm

/-! ### Lists of sequences and labels -/

/-- add: a str goes to the end if it is not there; something else is a TypeError. remove: the first that is equal, if there is one. set: the items as they are, or the exception of the iterable. Nothing else changes. `text` is that of the TypeError. -/
def ListSpec (get : ∀ {D R : Type}, Msg D R → List Item) (put : ∀ {D R : Type}, Msg D R → List Item → Msg D R) (text : T) (add remove : ∀ {U D R : Type}, Item → MM U D R Unit) (set : ∀ {U D R : Type}, Py (List Item) → MM U D R Unit) : Prop :=
  (Plain add fun x m => match x with | .s t => .ok (if .s t ∈ get m then m else put m (get m ++ [.s t])) | .o ty _ => .error (.typeError (Zf.str (text ++ ty)))) ∧
  (Plain remove fun x m => .ok (match (get m).findIdx? (· = x) with | none => m | some i => put m ((get m).take i ++ (get m).drop (i + 1)))) ∧
  Plain set fun l m => match l with | .ok l => .ok (put m l) | .error e => .error e
theorem erase_take (x : Item) : ∀ l : List Item, l.erase x = match l.findIdx? (· = x) with | none => l | some i => l.take i ++ l.drop (i + 1)
  | [] => rfl
  | y :: r => by
    rw [List.erase_cons, List.findIdx?_cons]; by_cases c : y = x
    · simp [c]
    · simp only [c, beq_iff_eq, decide_false, Bool.false_eq_true, if_false]; rw [erase_take x r]; cases r.findIdx? (· = x) <;> simp
theorem seqs_spec : ListSpec (·.seqs) (fun m l => { m with seqs := l }) (cs "sequence type must be str: ") addSeq removeSeq setSeqs := by
  refine ⟨fun U D R x m u => ?_, fun U D R x m u => ?_, fun U D R l m u => by cases l <;> rfl⟩
  · cases x with
    | s t => show (Except.ok (), { m with seqs := if Item.s t ∈ m.seqs then m.seqs else m.seqs ++ [Item.s t] }, u) = _; dsimp only; split <;> rfl
    | o => rfl
  · show (Except.ok (), { m with seqs := m.seqs.erase x }, u) = _; rw [erase_take]; dsimp only; cases m.seqs.findIdx? (· = x) <;> rfl
theorem labels_spec : ListSpec (·.labels) (fun m l => { m with labels := l }) (cs "label must be a string: ") addLabel removeLabel setLabels := by
  refine ⟨fun U D R x m u => ?_, fun U D R x m u => ?_, fun U D R l m u => by cases l <;> rfl⟩
  · cases x with
    | s t => show (Except.ok (), { m with labels := if Item.s t ∈ m.labels then m.labels else m.labels ++ [Item.s t] }, u) = _; dsimp only; split <;> rfl
    | o => rfl
  · show (Except.ok (), { m with labels := m.labels.erase x }, u) = _; rw [erase_take]; dsimp only; cases m.labels.findIdx? (· = x) <;> rfl
/-- The getters give the attribute; the lists and `_visible` as new objects -/
def getters {D R : Type} (m : Msg D R) : T × T × Option D × T × List Item × List Item × Base R := (m.subdir, m.info, m.date, m.from_, m.seqs, m.labels, m.visible)
def GetSpec (g : ∀ {D R : Type}, Msg D R → T × T × Option D × T × List Item × List Item × Base R) : Prop := ∀ (D R : Type) (m : Msg D R), g m = (m.subdir, m.info, m.date, m.from_, m.seqs, m.labels, m.visible)
theorem get_spec : GetSpec getters := fun _ _ _ => rfl
end PyLean.TextLibs.Mb
