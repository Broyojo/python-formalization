import PyLean.TextLibs.Mb.MsgSpec

/-!
The conversions between the message classes, the visible headers and the constructors.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-- What is done to the told message, one after the other; the first exception ends it. -/
inductive Act (D C : Type) | mdSet (f : T) | mdAdd (f : T) | subdir (t : T) | date (d : D) | mbSet (f : T) | mbAdd (f : T) | from_ (f : T) (t : Time C) | seq (x : Item) | label (x : Item)
section
variable {U D C R : Type} (W : MsgW U D C R)
def Act.run : Act D C → MM U D R Unit
  | .mdSet f => Mb.mdSet f | .mdAdd f => Mb.mdAdd f | .subdir t => setSubdir t | .date d => setDate W d | .mbSet f => Mb.mbSet W f | .mbAdd f => Mb.mbAdd W f
  | .from_ f t => setFrom W f t | .seq x => addSeq x | .label x => addLabel x
def acts : List (Act D C) → MM U D R Unit | [] => return () | a :: l => do a.run W; acts l
end
/-- `a` if the condition holds -/
def on {α : Type} (c : Prop) [Decidable c] (a : α) : List α := if c then [a] else []
section
variable {U D C R : Type} {W : MsgW U D C R} {h : PyExc → Msg D R × U → Prop} {s : Msg D R × U}
theorem acts_append {l r : List (Act D C)} {k : Unit → Msg D R × U → Prop} : ∀ {s}, Tries (acts W (l ++ r) s) k h ↔ Tries (acts W l s) (fun _ s => Tries (acts W r s) k h) h := by
  induction l with
  | nil => intro s; show Tries (acts W r s) k h ↔ Tries ((pure () : MM U D R Unit) s) _ h; rw [tries_pure]
  | cons a l ih => intro s; show Tries ((a.run W >>= fun _ => acts W (l ++ r)) s) k h ↔ Tries ((a.run W >>= fun _ => acts W l) s) _ h; rw [tries_bind, tries_bind]; exact tries_congr (fun _ _ => ih) fun _ _ => Iff.rfl
theorem acts_one {a : Act D C} {k : Unit → Msg D R × U → Prop} : Tries (acts W [a] s) k h ↔ Tries (a.run W s) k h := by
  show Tries ((a.run W >>= fun _ => return ()) s) k h ↔ _; rw [tries_bind]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
theorem when_iff {c : Prop} [Decidable c] {a : Act D C} {k : Unit → Msg D R × U → Prop} : Tries (when (decide c) (a.run W) s) k h ↔ Tries (acts W (on c a) s) k h := by
  unfold when on; by_cases c' : c
  · simp only [c', decide_true, ite_true]; exact acts_one.symm
  · simp only [c', decide_false, Bool.false_eq_true, ite_false]; exact Iff.rfl
theorem seq_iff {c : Prop} [Decidable c] {x : Item} {k : Unit → Msg D R × U → Prop} : Tries (when (decide c) (addSeq x) s) k h ↔ Tries (acts W (on c (.seq x)) s) k h := when_iff (W := W) (a := .seq x)
theorem label_iff {c : Prop} [Decidable c] {x : Item} {k : Unit → Msg D R × U → Prop} : Tries (when (decide c) (addLabel x) s) k h ↔ Tries (acts W (on c (.label x)) s) k h := when_iff (W := W) (a := .label x)
theorem each_acts {α : Type} {f : α → MM U D R Unit} {g : α → Act D C} (H : ∀ a, f a = (g a).run W) : ∀ {l : List α}, eachM f l = acts W (l.map g)
  | [] => rfl
  | a :: l => by show (f a >>= fun _ => eachM f l) = ((g a).run W >>= fun _ => acts W (l.map g)); rw [H, each_acts H]
end

/-- What a message that needs nothing from the headers of the teller does: the letters S, T, F, R, P of a Maildir message mean seen, trashed, flagged, replied, passed. -/
def maildirActs {U D C R : Type} (W : MsgW U D C R) (m : Msg D R) (d : D) : Kind → List (Act D C)
  | .maildir => [.mdSet (mdFlags m), .subdir m.subdir, .date d]
  | .mbox => on (83 ∈ mdFlags m) (.mbAdd (cs "R")) ++ on (m.subdir = cs "cur") (.mbAdd (cs "O")) ++ on (84 ∈ mdFlags m) (.mbAdd (cs "D")) ++ on (70 ∈ mdFlags m) (.mbAdd (cs "F")) ++ on (82 ∈ mdFlags m) (.mbAdd (cs "A"))
  | .mh => on (83 ∉ mdFlags m) (.seq (item "unseen")) ++ on (82 ∈ mdFlags m) (.seq (item "replied")) ++ on (70 ∈ mdFlags m) (.seq (item "flagged"))
  | .babyl => on (83 ∉ mdFlags m) (.label (item "unseen")) ++ on (84 ∈ mdFlags m) (.label (item "deleted")) ++ on (82 ∈ mdFlags m) (.label (item "answered")) ++ on (80 ∈ mdFlags m) (.label (item "forwarded"))
  | .plain => []
/-- The flags of an mbox message: O and R for old and read, D, F, A for deleted, flagged, answered -/
def mboxActs {D C R : Type} (m : Msg D R) (f : T) : Kind → List (Act D C)
  | .maildir => on (79 ∈ f) (.subdir (cs "cur")) ++ on (70 ∈ f) (.mdAdd (cs "F")) ++ on (65 ∈ f) (.mdAdd (cs "R")) ++ on (82 ∈ f) (.mdAdd (cs "S")) ++ on (68 ∈ f) (.mdAdd (cs "T"))
  | .mbox => [.mbSet f, .from_ m.from_ .none_]
  | .mh => on (82 ∉ f) (.seq (item "unseen")) ++ on (65 ∈ f) (.seq (item "replied")) ++ on (70 ∈ f) (.seq (item "flagged"))
  | .babyl => on (82 ∉ f) (.label (item "unseen")) ++ on (68 ∈ f) (.label (item "deleted")) ++ on (65 ∈ f) (.label (item "answered"))
  | .plain => []
def mhActs {D C R : Type} (m : Msg D R) : Kind → List (Act D C)
  | .maildir => [.subdir (cs "cur")] ++ on (item "unseen" ∉ m.seqs) (.mdAdd (cs "S")) ++ on (item "flagged" ∈ m.seqs) (.mdAdd (cs "F")) ++ on (item "replied" ∈ m.seqs) (.mdAdd (cs "R"))
  | .mbox => [.mbAdd (if item "unseen" ∉ m.seqs then cs "RO" else cs "O")] ++ on (item "flagged" ∈ m.seqs) (.mbAdd (cs "F")) ++ on (item "replied" ∈ m.seqs) (.mbAdd (cs "A"))
  | .mh => m.seqs.map .seq
  | .babyl => on (item "unseen" ∈ m.seqs) (.label (item "unseen")) ++ on (item "replied" ∈ m.seqs) (.label (item "answered"))
  | .plain => []
def babylActs {D C R : Type} (m : Msg D R) : Kind → List (Act D C)
  | .maildir => [.subdir (cs "cur")] ++ on (item "unseen" ∉ m.labels) (.mdAdd (cs "S")) ++ on (item "forwarded" ∈ m.labels ∨ item "resent" ∈ m.labels) (.mdAdd (cs "P")) ++ on (item "answered" ∈ m.labels) (.mdAdd (cs "R")) ++ on (item "deleted" ∈ m.labels) (.mdAdd (cs "T"))
  | .mbox => [.mbAdd (if item "unseen" ∉ m.labels then cs "RO" else cs "O")] ++ on (item "deleted" ∈ m.labels) (.mbAdd (cs "D")) ++ on (item "answered" ∈ m.labels) (.mbAdd (cs "A"))
  | .mh => on (item "unseen" ∈ m.labels) (.seq (item "unseen")) ++ on (item "answered" ∈ m.labels) (.seq (item "replied"))
  | .babyl => m.labels.map .label
  | .plain => []

/-- The told message loses all headers of the names status and x-status. -/
def bare {U D C R : Type} (W : MsgW U D C R) (m : Msg D R) : Msg D R := { m with base := delB W (delB W m.base (cs "status")) (cs "x-status") }
/-- The five last words of the "From " line are the date, if strptime with the format "%a %b %d %H:%M:%S %Y" and timegm take them; a ValueError or OverflowError of these or of the setting of the date is dropped, and then the date stays. -/
def DateOf {U D C R : Type} (W : MsgW U D C R) (m : Msg D R) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  let h' := fun e s => if (W.isA "ValueError" e || W.isA "OverflowError" e) = true then k () s else h e s
  Ta.Out h' (W.strptime (lastFive W m) (cs "%a %b %d %H:%M:%S %Y")) s fun c s => Ta.Out h' (W.timegm c) s fun d s => DateIs W d h' s k
/-- `_explain_to` of a message `m`, by the class of the told one. -/
def ExplainIs {U D C R : Type} (W : MsgW U D C R) (m : Msg D R) (other : Option T) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  match other with
  | some ty => h (.typeError (Zf.str (if m.kind = .plain then cs "Cannot convert to specified type" else cs "Cannot convert to specified type: " ++ ty))) s
  | none =>
    let Do := fun (l : List (Act D C)) s k => Tries (acts W l s) k h
    match m.kind with
    | .plain => k () s
    | .maildir => match m.date with
      | none => h .modelFuel s
      | some d => Do (maildirActs W m d s.1.kind) s fun _ s' => if s.1.kind = .mbox then Ta.Out h (W.gmtime (some d)) s' fun c s => FromIs W (cs "MAILER-DAEMON") (.at_ c) h s k else k () s'
    | .mbox => if s.1.kind = .plain then k () s else Val h (mbFlags W m) s fun f s => Do (mboxActs m f s.1.kind) s fun _ s' => match s.1.kind with
      | .maildir => DateOf W m h (bare W s'.1, s'.2) k
      | .mbox => k () s'
      | _ => k () (bare W s'.1, s'.2)
    | .mh => Do (mhActs m s.1.kind) s k
    | .babyl => Do (babylActs m s.1.kind) (if s.1.kind = .babyl then ({ s.1 with visible := m.visible }, s.2) else s) k

section
variable {U D C R : Type} {W : MsgW U D C R} {h : PyExc → Msg D R × U → Prop} {s : Msg D R × U}
theorem kIff {α σ : Type} {k k' : α → σ → Prop} {r : Except PyExc α × σ} {h : PyExc → σ → Prop} (H : ∀ a s, k a s ↔ k' a s) : Tries r k h ↔ Tries r k' h := tries_congr H fun _ _ => Iff.rfl
theorem drop_iff {k : Unit → Msg D R × U → Prop} : Tries (dropStatus W s) k h ↔ k () (bare W s.1, s.2) := tries_set
theorem dateOf_iff {m : Msg D R} {k : Unit → Msg D R × U → Prop} :
    Tries (catch_ (fun e => W.isA "ValueError" e || W.isA "OverflowError" e) (do let c ← low (W.strptime (lastFive W m) (cs "%a %b %d %H:%M:%S %Y")); setDate W (← low (W.timegm c)) : MM U D R Unit) (fun _ => return ()) s) k h ↔ DateOf W m h s k := by
  unfold DateOf; rw [tries_catch, tries_bind, tries_low]
  refine tries_congr (fun c u => ?_) fun e u => ite_iff tries_pure Iff.rfl
  dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun d u => ?_) fun e u => ite_iff tries_pure Iff.rfl
  dsimp only; rw [← date_iff]; exact tries_congr (fun _ _ => Iff.rfl) fun e u => ite_iff tries_pure Iff.rfl
theorem maildir_iff {m : Msg D R} {d : D} {t : Kind} {k : Unit → Msg D R × U → Prop} : Tries (fromMaildir W m d t s) k h ↔ Tries (acts W (maildirActs W m d t) s) (fun _ s' => if t = .mbox then Ta.Out h (W.gmtime (some d)) s' fun c s => FromIs W (cs "MAILER-DAEMON") (.at_ c) h s k else k () s') h := by
  cases t with
  | plain => exact tries_pure.trans tries_pure.symm
  | maildir => show Tries (fromMaildir W m d .maildir s) k h ↔ Tries (acts W ([.mdSet (mdFlags m)] ++ ([.subdir m.subdir] ++ [.date d])) s) k h; rw [acts_append, acts_one]; unfold fromMaildir; rw [tries_bind]; refine kIff fun _ _ => ?_; rw [acts_append, acts_one, tries_bind]; exact kIff fun _ _ => (acts_one (W := W) (a := .date d)).symm
  | mbox =>
    simp only [ite_true]; unfold fromMaildir maildirActs; dsimp only; rw [acts_append, acts_append, acts_append, acts_append, tries_bind]
    refine (when_iff (W := W) (a := .mbAdd (cs "R"))).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd (cs "O"))).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd (cs "D"))).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd (cs "F"))).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd (cs "A"))).trans (kIff fun _ _ => ?_); rw [tries_bind, tries_low]
    exact kIff fun _ _ => from_iff
  | mh =>
    simp only [reduceCtorEq, ite_false]; unfold fromMaildir maildirActs; dsimp only; rw [acts_append, acts_append, tries_bind]
    refine seq_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine seq_iff.trans (kIff fun _ _ => ?_)
    exact seq_iff
  | babyl =>
    simp only [reduceCtorEq, ite_false]; unfold fromMaildir maildirActs; dsimp only; rw [acts_append, acts_append, acts_append, tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_)
    exact label_iff
theorem mbox_iff {m : Msg D R} {k : Unit → Msg D R × U → Prop} : ∀ {t : Kind}, Tries (fromMbox W m t s) k h ↔ if t = .plain then k () s else Val h (mbFlags W m) s fun f s => Tries (acts W (mboxActs m f t) s) (fun _ s' => match t with
      | .maildir => DateOf W m h (bare W s'.1, s'.2) k
      | .mbox => k () s'
      | _ => k () (bare W s'.1, s'.2)) h
  | .plain => tries_pure
  | .maildir => by
    simp only [reduceCtorEq, ite_false]; unfold fromMbox mboxActs; dsimp only; rw [tries_bind, tries_lift]; refine val_congr (fun f _ => ?_) fun _ _ => Iff.rfl
    rw [acts_append, acts_append, acts_append, acts_append, tries_bind]
    refine (when_iff (W := W) (a := .subdir _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind, drop_iff]
    exact dateOf_iff
  | .mbox => by
    simp only [reduceCtorEq, ite_false]; unfold fromMbox; dsimp only; rw [tries_bind, tries_lift]; refine val_congr (fun f _ => ?_) fun _ _ => Iff.rfl
    show _ ↔ Tries (acts W ([.mbSet f] ++ [.from_ m.from_ .none_]) _) k h; rw [acts_append, acts_one, tries_bind]; exact kIff fun _ _ => (acts_one (W := W) (a := .from_ m.from_ .none_)).symm
  | .mh => by
    simp only [reduceCtorEq, ite_false]; unfold fromMbox mboxActs; dsimp only; rw [tries_bind, tries_lift]; refine val_congr (fun f _ => ?_) fun _ _ => Iff.rfl
    rw [acts_append, acts_append, tries_bind]
    refine seq_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine seq_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    exact seq_iff.trans (kIff fun _ _ => drop_iff)
  | .babyl => by
    simp only [reduceCtorEq, ite_false]; unfold fromMbox mboxActs; dsimp only; rw [tries_bind, tries_lift]; refine val_congr (fun f _ => ?_) fun _ _ => Iff.rfl
    rw [acts_append, acts_append, tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_); rw [tries_bind]
    exact label_iff.trans (kIff fun _ _ => drop_iff)
theorem mh_iff {m : Msg D R} {k : Unit → Msg D R × U → Prop} : ∀ {t : Kind}, Tries (fromMh W m t s) k h ↔ Tries (acts W (mhActs m t) s) k h
  | .plain => Iff.rfl
  | .mh => by
    have E : (eachM addSeq m.seqs : MM U D R Unit) = acts W (m.seqs.map .seq) := each_acts (g := .seq) fun _ => rfl
    unfold fromMh mhActs; dsimp only; rw [E]
  | .maildir => by
    unfold fromMh mhActs; dsimp only; rw [acts_append, acts_append, acts_append, acts_one, tries_bind]; refine kIff fun _ _ => ?_; rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_)
    exact when_iff (W := W) (a := .mdAdd _)
  | .mbox => by
    unfold fromMh mhActs; dsimp only; rw [acts_append, acts_append, acts_one, tries_bind]; refine kIff fun _ _ => ?_; rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd _)).trans (kIff fun _ _ => ?_)
    exact when_iff (W := W) (a := .mbAdd _)
  | .babyl => by
    unfold fromMh mhActs; dsimp only; rw [acts_append, tries_bind]
    refine label_iff.trans (kIff fun _ _ => ?_)
    exact label_iff
theorem babyl_iff {m : Msg D R} {k : Unit → Msg D R × U → Prop} : ∀ {t : Kind}, Tries (fromBabyl W m t s) k h ↔ Tries (acts W (babylActs m t) (if t = .babyl then ({ s.1 with visible := m.visible }, s.2) else s)) k h
  | .plain => Iff.rfl
  | .babyl => by
    have E : (eachM addLabel m.labels : MM U D R Unit) = acts W (m.labels.map .label) := each_acts (g := .label) fun _ => rfl
    unfold fromBabyl babylActs; dsimp only; rw [E, tries_bind, tries_set]; exact Iff.rfl
  | .maildir => by
    simp only [reduceCtorEq, ite_false]; unfold fromBabyl babylActs; dsimp only; rw [acts_append, acts_append, acts_append, acts_append, acts_one, tries_bind]; refine kIff fun _ _ => ?_; rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_); rw [tries_bind]
    refine (when_iff (W := W) (a := .mdAdd _)).trans (kIff fun _ _ => ?_)
    exact when_iff (W := W) (a := .mdAdd _)
  | .mbox => by
    simp only [reduceCtorEq, ite_false]; unfold fromBabyl babylActs; dsimp only; rw [acts_append, acts_append, acts_one, tries_bind]; refine kIff fun _ _ => ?_; rw [tries_bind]
    refine (when_iff (W := W) (a := .mbAdd _)).trans (kIff fun _ _ => ?_)
    exact when_iff (W := W) (a := .mbAdd _)
  | .mh => by
    simp only [reduceCtorEq, ite_false]; unfold fromBabyl babylActs; dsimp only; rw [acts_append, tries_bind]
    refine seq_iff.trans (kIff fun _ _ => ?_)
    exact seq_iff
theorem explain_iff {m : Msg D R} {o : Option T} {k : Unit → Msg D R × U → Prop} : Tries (explain W m o s) k h ↔ ExplainIs W m o h s k := by
  unfold explain ExplainIs; cases o with
  | some ty => exact tries_raise
  | none =>
    rw [tries_bind, tries_self]; dsimp only
    cases m.kind with
    | plain => exact tries_pure
    | maildir => cases m.date with | none => exact tries_raise | some d => exact maildir_iff
    | mbox =>
      refine mbox_iff.trans (ite_iff Iff.rfl ?_); cases mbFlags W m with | error e => exact Iff.rfl | ok f => exact Iff.rfl
    | mh => exact mh_iff
    | babyl => exact babyl_iff
end
def ExplainSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Msg D R × Option T → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun a s X => ExplainIs W a.1 a.2 (Err X) s (Ret X)) (g W)
theorem explain_spec : ExplainSpec fun W a => explain W a.1 a.2 := by intro _ _ _ _ _ _ _ _; rw [run_iff]; exact explain_iff.symm

/-! ### The constructors -/

/-- All attributes of an `email.message.Message` are those of the given one; those of the class stay. -/
def BecomeSpec (g : ∀ {U D R : Type}, Base R → MM U D R Unit) : Prop := ∀ (U D R : Type) (b : Base R) (m : Msg D R) (u : U), g b (m, u) = (.ok (), { m with base := b }, u)
theorem become_spec : BecomeSpec become := fun _ _ _ _ _ _ => rfl
/-- What `Message.__init__` does with what it is given: bytes go to `message_from_bytes`, a str to `message_from_string`, a text file to `message_from_file`; None is an empty message; any other object is asked whether it has `read`, and goes to `message_from_binary_file` or is a TypeError. -/
def FillIs {U D C R : Type} (W : MsgW U D C R) (x : Src D R) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  let to := fun b (s : Msg D R × U) => k () ({ s.1 with base := b }, s.2)
  match x with
  | .email b => to b s
  | .msg m => ExplainIs W m none h ({ s.1 with base := m.base }, s.2) k
  | .bytes b => Ta.Out h (W.fromBytes b) s to
  | .str t => Ta.Out h (W.fromString t) s to
  | .text f => Ta.Out h (W.fromFile f) s to
  | .none_ => to W.fresh s
  | .obj n ty => Ta.Out h (W.hasRead n) s fun b s => if b = true then Ta.Out h (W.fromBinary n) s to else h (.typeError (Zf.str (cs "Invalid message type: " ++ ty))) s
/-- First what the class does: `new`, "" and the time now; the line "MAILER-DAEMON" with the time now, and then what follows "From " in the line of a message that has one; no sequences; no labels and an empty message. -/
def MakeIs {U D C R : Type} (W : MsgW U D C R) (kd : Kind) (x : Src D R) (h : PyExc → Msg D R × U → Prop) (u : U) (k : Unit → Msg D R × U → Prop) : Prop :=
  let s : Msg D R × U := (⟨kd, W.fresh, cs "new", [], none, [], [], [], W.fresh⟩, u)
  let go := fun s => FillIs W x h s k
  match kd with
  | .maildir => Ta.Out h W.now s fun d s => go ({ s.1 with date := some d }, s.2)
  | .mbox => FromIs W (cs "MAILER-DAEMON") .now h s fun _ s => match unixOf x with
    | some t => if t.take 5 = cs "From " then go ({ s.1 with from_ := t.drop 5 }, s.2) else go s
    | none => go s
  | _ => go s
section
variable {U D C R : Type} {W : MsgW U D C R} {h : PyExc → Msg D R × U → Prop} {s : Msg D R × U}
theorem fill_iff {x : Src D R} {k : Unit → Msg D R × U → Prop} : Tries (fill W x s) k h ↔ FillIs W x h s k := by
  unfold fill FillIs become; cases x with
  | email b => exact tries_set
  | msg m => dsimp only; rw [tries_bind, tries_set]; exact explain_iff
  | bytes b => dsimp only; rw [tries_bind, tries_low]; exact kIff fun _ _ => tries_set
  | str t => dsimp only; rw [tries_bind, tries_low]; exact kIff fun _ _ => tries_set
  | text f => dsimp only; rw [tries_bind, tries_low]; exact kIff fun _ _ => tries_set
  | none_ => exact tries_set
  | obj n ty =>
    dsimp only; rw [tries_bind, tries_low]; refine kIff fun b _ => ?_; dsimp only; rw [tries_ite]; refine ite_iff ?_ tries_raise
    rw [tries_bind, tries_low]; exact kIff fun _ _ => tries_set
theorem outIff {α : Type} {m : M U α} {k k' : α → Msg D R × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : Ta.Out h m s k ↔ Ta.Out h m s k' := tries_congr (fun _ _ => H _ _) fun _ _ => Iff.rfl
theorem make_iff {kd : Kind} {x : Src D R} {u : U} {k : Unit → Msg D R × U → Prop} : Tries ((do begin_ W kd x; fill W x : MM U D R Unit) (blank W kd, u)) k h ↔ MakeIs W kd x h u k := by
  unfold MakeIs begin_ blank; rw [tries_bind]; cases kd with
  | plain => exact tries_pure.trans fill_iff
  | mh => exact tries_pure.trans fill_iff
  | babyl => exact tries_pure.trans fill_iff
  | maildir => dsimp only; rw [tries_bind, tries_low]; exact kIff fun _ _ => tries_set.trans fill_iff
  | mbox =>
    dsimp only; rw [tries_bind, from_iff]; unfold FromIs; dsimp only; refine outIff fun c s => outIff fun a s => ?_
    cases unixOf x with
    | none => exact tries_pure.trans fill_iff
    | some t =>
      dsimp only; rw [tries_ite]
      refine ite_iff' (p := (cs "From ").isPrefixOf t = true) (by rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]; exact eq_comm) ?_ ?_
      · exact from_iff.trans fill_iff
      · exact tries_pure.trans fill_iff
end
def MakeSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Kind × Src D R → M U (Msg D R)) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R) (a : Kind × Src D R) (u : U) (X : Except PyExc (Msg D R) × U),
  MakeIs W a.1 a.2 (fun e s => X = (.error e, s.2)) u (fun _ s => X = (.ok s.1, s.2)) ↔ X = g W a u
theorem make_tries {U D C R : Type} {W : MsgW U D C R} {kd : Kind} {x : Src D R} {u : U} {k : Msg D R → U → Prop} {h : PyExc → U → Prop} : Tries (make W kd x u) k h ↔ MakeIs W kd x (fun e s => h e s.2) u fun _ s => k s.1 s.2 := by
  rw [← make_iff]; unfold make; generalize (do begin_ W kd x; fill W x : MM U D R Unit) (blank W kd, u) = r
  obtain ⟨r, s⟩ := r; cases r with
  | ok _ => dsimp only; rw [tries_ok, tries_ok]
  | error _ => dsimp only; rw [tries_error, tries_error]
theorem make_spec : MakeSpec fun W a => make W a.1 a.2 := by
  intro U D C R W a u X; rw [run_iff]; exact (make_tries (k := Ret X) (h := Err X)).symm

/-! ### Visible headers -/

/-- For each header of the visible ones, in the order they had at the start: the first header of the message of that name takes its place there, or all of that name go. Then each of Date, From, Reply-To, To, CC, Subject that the message has and the visible ones do not goes to the end. -/
def VisibleIs {U D C R : Type} (W : MsgW U D C R) (h : PyExc → Msg D R × U → Prop) (s : Msg D R × U) (k : Unit → Msg D R × U → Prop) : Prop :=
  let old : T → Base R → Py (Base R) := fun n v => match getB W s.1.base n with | some x => replaceB W v n x | none => .ok (delB W v n)
  let new : T → Base R → Py (Base R) := fun n v => match getB W s.1.base n with | some x => if hasB W v n = true then .ok v else putB W v n x | none => .ok v
  let rec all (f : T → Base R → Py (Base R)) (l : List T) (v : Base R) (k : Base R → Prop) : Prop := match l with
    | [] => k v
    | n :: l => match f n v with | .ok v => all f l v k | .error e => h e ({ s.1 with visible := v }, s.2)
  all old (s.1.visible.headers.map (·.1)) s.1.visible fun v => all new [cs "Date", cs "From", cs "Reply-To", cs "To", cs "CC", cs "Subject"] v fun v => k () ({ s.1 with visible := v }, s.2)
section
variable {U D C R : Type} {W : MsgW U D C R} {h : PyExc → Msg D R × U → Prop} {s : Msg D R × U}
theorem all_iff {f : T → MM U D R Unit} {g : T → Base R → Py (Base R)}
    (H : ∀ n v (k : Unit → Msg D R × U → Prop), Tries (f n ({ s.1 with visible := v }, s.2)) k h ↔ match g n v with | .ok v => k () ({ s.1 with visible := v }, s.2) | .error e => h e ({ s.1 with visible := v }, s.2)) {k : Unit → Msg D R × U → Prop} :
    ∀ {l : List T} {v : Base R}, Tries (eachM f l ({ s.1 with visible := v }, s.2)) k h ↔ VisibleIs.all h s g l v fun v => k () ({ s.1 with visible := v }, s.2)
  | [], v => tries_pure
  | n :: l, v => by
    unfold eachM VisibleIs.all; rw [tries_bind, H]; cases g n v with
    | ok v => exact all_iff H
    | error e => exact Iff.rfl
theorem visible_iff {k : Unit → Msg D R × U → Prop} : Tries (updateVisible W s) k h ↔ VisibleIs W h s k := by
  unfold updateVisible VisibleIs; rw [tries_bind, tries_self, tries_bind]; dsimp only
  have old : ∀ n v (k : Unit → Msg D R × U → Prop), Tries (renew W n ({ s.1 with visible := v }, s.2)) k h ↔ match (match getB W s.1.base n with | some x => replaceB W v n x | none => (.ok (delB W v n) : Py (Base R))) with | .ok v => k () ({ s.1 with visible := v }, s.2) | .error e => h e ({ s.1 with visible := v }, s.2) := by
    intro n v k; unfold renew; rw [tries_bind, tries_self]; dsimp only; cases getB W s.1.base n with
    | none => exact tries_set
    | some x => dsimp only; rw [tries_bind, tries_lift]; cases replaceB W v n x with | ok b => exact tries_set | error e => exact Iff.rfl
  have new : ∀ n v (k : Unit → Msg D R × U → Prop), Tries (show_ W n ({ s.1 with visible := v }, s.2)) k h ↔ match (match getB W s.1.base n with | some x => if hasB W v n = true then (.ok v : Py (Base R)) else putB W v n x | none => .ok v) with | .ok v => k () ({ s.1 with visible := v }, s.2) | .error e => h e ({ s.1 with visible := v }, s.2) := by
    intro n v k; unfold show_; rw [tries_bind, tries_self]; dsimp only; cases getB W s.1.base n with
    | none => exact tries_pure
    | some x =>
      dsimp only; rw [tries_ite]; by_cases c : hasB W v n = true
      · simp only [c, ite_true]; exact tries_pure
      · simp only [c, ite_false]; rw [tries_bind, tries_lift]; cases putB W v n x with | ok b => exact tries_set | error e => exact Iff.rfl
  refine (all_iff (s := s) old (v := s.1.visible)).trans ?_
  have E : ∀ v, Tries (eachM (show_ W) shown ({ s.1 with visible := v }, s.2)) k h ↔ _ := fun v => all_iff (s := s) new (v := v)
  have F := funext fun v => propext (E v); rw [F]; exact Iff.rfl
end
def VisibleSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Unit → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun _ s X => VisibleIs W (Err X) s (Ret X)) (g W)
theorem visible_spec : VisibleSpec fun W _ => updateVisible W := by intro _ _ _ _ _ _ _ _; rw [run_iff]; exact visible_iff.symm
/-- `set_visible`: a plain `Message` is made of the value, and only then it takes the place of the old one. -/
def setVisible {U D C R : Type} (W : MsgW U D C R) (x : Src D R) : MM U D R Unit := do let v ← low (make W .plain x); set_ fun s => { s with visible := v.base }
def SetVisibleSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Src D R → MM U D R Unit) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R) (x : Src D R) (s : Msg D R × U) (X : Except PyExc Unit × (Msg D R × U)),
  FillIs W x (fun e t => X = (.error e, (s.1, t.2))) (⟨.plain, W.fresh, cs "new", [], none, [], [], [], W.fresh⟩, s.2) (fun _ t => X = (.ok (), ({ s.1 with visible := t.1.base }, t.2))) ↔ X = g W x s
theorem setVisible_spec : SetVisibleSpec setVisible := by
  intro U D C R W x s X; show _ ↔ X = setVisible W x s
  rw [run_iff]; unfold setVisible; rw [tries_bind, tries_low]; unfold Ta.Out; rw [make_tries]
  have E : ∀ (v : Msg D R) (u : U), Tries (set_ (fun s => { s with visible := v.base }) (s.1, u)) (Ret X) (Err X) ↔ X = (.ok (), ({ s.1 with visible := v.base }, u)) := fun _ _ => tries_set
  simp only [E]; exact Iff.rfl
/-- The object `_visible`, which is always a plain `Message` -/
def plainOf {U D C R : Type} (W : MsgW U D C R) (v : Base R) : Msg D R := { blank W .plain with base := v }
/-- `get_visible`, :1941-1943: `Message(self._visible)`, a new object `new` with what `Message.__init__` gives it -/
def getVisible {U D C R : Type} (W : MsgW U D C R) : MM U D R (Nat × Msg D R) := do
  let s ← self_
  let i ← low W.new
  return (i, ← low (make W .plain (.msg (plainOf W s.visible))))
def GetVisibleSpec (g : ∀ {U D C R : Type}, MsgW U D C R → Unit → MM U D R (Nat × Msg D R)) : Prop := ∀ (U D C R : Type) (W : MsgW U D C R), Only (fun _ s X => Ta.Out (Err X) W.new s fun i s =>
  Ret X (i, { kind := .plain, base := s.1.visible, subdir := cs "new", info := [], date := none, from_ := [], seqs := [], labels := [], visible := W.fresh }) s) (g W)
/-- `Message(v)` of a plain message `v` is an equal one, and no step is made for it. -/
theorem make_plain {U D C R : Type} (W : MsgW U D C R) (v : Base R) (u : U) : make (D := D) W .plain (.msg (plainOf W v)) u = (.ok (plainOf W v), u) := rfl
theorem getVisible_spec : GetVisibleSpec fun W _ => getVisible W := by
  intro U D C R W a s X; rw [run_iff]; unfold getVisible; rw [tries_bind, tries_self, tries_bind, tries_low]
  refine tries_congr (fun i u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_low]; unfold Ta.Out; dsimp only; rw [make_plain, tries_ok]; exact tries_pure.symm
/-- A Babyl message tells a Babyl message its visible headers by `message.set_visible(self.get_visible())` (:1994), two calls of `Message`; as the identity of the first is not kept, it is left out here. -/
def Told : Prop := ∀ (U D C R : Type) (W : MsgW U D C R) (m : Msg D R) (s : Msg D R × U), m.kind = .babyl → s.1.kind = .babyl →
  explain W m none s = (do let v ← low (make W .plain (.msg (plainOf W m.visible))); setVisible W (.msg v); eachM addLabel m.labels : MM U D R Unit) s
theorem told_visible : Told := by
  intro U D C R W m s h h'; unfold explain; rw [bind_run]; show (match m.kind with | .plain => _ | .maildir => _ | .mbox => _ | .mh => _ | .babyl => _ : MM U D R Unit) s = _
  rw [h]; show fromBabyl W m s.1.kind s = _; rw [h']; rfl
end PyLean.TextLibs.Mb
