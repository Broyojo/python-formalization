import PyLean.TextLibs.Mb.ToLaw
import PyLean.TextLibs.Tar.ReadWrong

/-! Wrong functions for the message classes: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.W

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)

abbrev M0 := Msg Int Nat
/-- Lower case of the ASCII letters -/
def low1 (t : T) : T := t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def split1 : T → List T
  | [] => [[]]
  | c :: r => if c = 32 then [] :: split1 r else match split1 r with | [] => [[c]] | w :: l => (c :: w) :: l
/-- The steps are noted, and those of the list raise. -/
def mw (bad : List (String × PyExc) := []) : MsgW Wd Int Int Nat where
  fresh := ⟨[], none, 0⟩
  lower := low1
  words t := split1 t
  valid t := if t = [] then .error (.valueError "name") else .ok ()
  fromBytes b := note bad "from_bytes" [b] ⟨[(cs "To", .s (cs "you"))], some (cs "From x"), 1⟩
  fromString t := note bad "from_string" [t] ⟨[(cs "To", .s (cs "you"))], some (cs "From x"), 2⟩
  fromFile n := note bad "from_file" [[n]] ⟨[(cs "To", .s (cs "you"))], some (cs "From x"), 3⟩
  fromBinary n := note bad "from_binary_file" [[n]] ⟨[(cs "To", .s (cs "you"))], some (cs "From x"), 4⟩
  hasRead n := note bad "read" [[n]] (n ≠ 0)
  new := note bad "new" [] 1
  now := note bad "now" [] 5
  float d := note bad "float" [nn d] (d + 1)
  dateText d := nn d
  gmtime d := note bad "gmtime" [nn (d.getD (-1))] 7
  asctime c := note bad "asctime" [nn c] (cs "Thu")
  strptime t f := note bad "strptime" [t, f] 8
  timegm c := note bad "timegm" [nn c] 9
  isA c e := e.className == c
def b0 (l : List (String × String) := []) (x : Option T := none) : Base Nat := ⟨l.map fun p => (cs p.1, .s (cs p.2)), x, 1⟩
def m0 (k : Kind) (b : Base Nat := b0) : M0 := ⟨k, b, cs "new", [], if k = .maildir then some 3 else none, cs "me Thu", [], [], b0⟩
def md (f : String) : M0 := { m0 .maildir with info := cs "2," ++ cs f }
def mb (st x : String) : M0 := m0 .mbox (b0 [("Subject", "s"), ("Status", st), ("X-Status", x)])
def sq (l : List String) : M0 := { m0 .mh with seqs := l.map item }
def lb (l : List String) : M0 := { m0 .babyl with labels := l.map item }
def w0 : Wd := {}

theorem no_two {i : T} (h : i.take 2 ≠ [50, 44]) : ¬∃ f, i = cs "2," ++ f := by rintro ⟨f, rfl⟩; exact h rfl
/-- Any info; without the comma; always nothing -/
theorem mdGet_wrong : (¬MdGetSpec fun m => m.info.drop 2) ∧ (¬MdGetSpec fun m => if m.info.take 1 = cs "2" then m.info.drop 2 else []) ∧ ¬MdGetSpec fun _ => [] :=
  ⟨fun H => absurd ((H Int Nat { m0 .maildir with info := cs "1,x" }).2 (no_two (by decide))) (by decide), fun H => absurd ((H Int Nat { m0 .maildir with info := cs "2xF" }).2 (no_two (by decide))) (by decide),
   fun H => absurd ((H Int Nat (md "F")).1 (cs "F") rfl) (by decide)⟩
/-- set: each flag once; add: those of the text only; remove: also "2," where there are no flags; the text as it is -/
theorem mdFlags_wrong : (¬MdFlagsSpec (fun f => mdSet (uniq f)) mdAdd mdRemove) ∧ (¬MdFlagsSpec mdSet mdSet mdRemove) ∧
    (¬MdFlagsSpec mdSet mdAdd fun f => (do let l := mdFlags (← self_); mdSet ((uniq l).filter fun c => c ∉ f))) ∧ ¬MdFlagsSpec (fun f => set_ fun s => { s with info := cs "2," ++ f }) mdAdd mdRemove := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨r, h, e⟩ := H.1 Unit Int Nat (cs "FF") (md "") ()
    have e' : cs "2," ++ sortN (uniq (cs "FF")) = cs "2," ++ r := congrArg (fun x => x.2.1.info) e
    have := h.1.length_eq; rw [← List.append_cancel_left e'] at this; exact absurd this (by decide)
  · obtain ⟨r, _, _, h, e⟩ := H.2.1 Unit Int Nat (cs "F") (md "S") ()
    have e' : cs "2," ++ sortN (cs "F") = cs "2," ++ r := congrArg (fun x => x.2.1.info) e
    have := (h 83).2 (.inl (by decide)); rw [← List.append_cancel_left e'] at this; exact absurd this (by decide)
  · have := H.2.2 Unit Int Nat [] (m0 .maildir) (); rw [ite_eq_left (by decide)] at this
    exact absurd (congrArg (fun x => x.2.1.info) this) (by decide)
  · obtain ⟨r, h, e⟩ := H.1 Unit Int Nat (cs "SF") (md "") ()
    have e' : cs "2," ++ cs "SF" = cs "2," ++ r := congrArg (fun x => x.2.1.info) e
    have := h.2; rw [← List.append_cancel_left e'] at this; exact absurd this (by decide)
theorem plain_wrong {A : Type} {g g' : ∀ {U D R : Type}, A → MM U D R Unit} {what : ∀ {D R : Type}, A → Msg D R → Py (Msg D R)} (h : Plain (fun {U D R} => g) (fun {D R} => what)) (a : A) (m : M0) (n : (g' a (m, w0) : Except PyExc Unit × M0 × Wd) ≠ g a (m, w0)) : ¬Plain (fun {U D R} => g') (fun {D R} => what) :=
  fun H => n ((H Wd Int Nat a m w0).trans (h Wd Int Nat a m w0).symm)
/-- Any text; the name tmp too; no exception but nothing changes -/
theorem subdir_wrong : (¬SubdirSpec fun t => set_ fun s => { s with subdir := t }) ∧ (¬SubdirSpec fun t => if t = cs "tmp" then set_ fun s => { s with subdir := t } else setSubdir t) ∧ ¬SubdirSpec fun t => if t = cs "new" ∨ t = cs "cur" then setSubdir t else return () :=
  ⟨plain_wrong subdir_spec (cs "x") (m0 .maildir) (by decide +kernel), plain_wrong subdir_spec (cs "tmp") (m0 .maildir) (by decide +kernel), plain_wrong subdir_spec (cs "tmp") (m0 .maildir) (by decide +kernel)⟩
/-- "2," added; an object of another type is dropped; ValueError -/
theorem info_wrong : (¬InfoSpec fun i => match i with | .inl t => set_ fun s => { s with info := cs "2," ++ t } | i => setInfo i) ∧ (¬InfoSpec fun i => match i with | .inr _ => return () | i => setInfo i) ∧
    ¬InfoSpec fun i => match i with | .inr ty => raise (.valueError (Zf.str (cs "info must be a string: " ++ ty))) | i => setInfo i :=
  ⟨plain_wrong info_spec (.inl (cs "x")) (m0 .maildir) (by decide +kernel), plain_wrong info_spec (.inr (cs "int")) (m0 .maildir) (by decide +kernel), plain_wrong info_spec (.inr (cs "int")) (m0 .maildir) (by decide +kernel)⟩
def badF (e : PyExc) := mw [("float", e)]
/-- The date without `float`; the ValueError itself; every exception as a TypeError -/
theorem date_wrong : (¬DateSpec fun W d => (do let _ ← low (W.float d); set_ fun s => { s with date := some d })) ∧ (¬DateSpec fun W d => (do let x ← low (W.float d); set_ fun s => { s with date := some x })) ∧
    ¬DateSpec fun W d => (do let x ← catch_ (fun _ => true) (low (W.float d)) fun _ => raise (.typeError (Zf.str (cs "can't convert to float: " ++ W.dateText d))); set_ fun s => { s with date := some x }) :=
  ⟨fun H => (ko (date_spec _ _ _ _ (mw)), 3, (m0 .maildir, w0)) (H _ _ _ _ (mw)), fun H => (ko (date_spec _ _ _ _ (badF (.valueError "v"))), 3, (m0 .maildir, w0)) (H _ _ _ _ (badF (.valueError "v"))), fun H => (ko (date_spec _ _ _ _ (badF (.named "OverflowError" "o"))), 3, (m0 .maildir, w0)) (H _ _ _ _ (badF (.named "OverflowError" "o")))⟩
/-- No space; the time now for a given one; no time for True; "From " before it -/
theorem from_wrong : (¬FromSpec fun W a => (do setFrom W a.1 a.2; set_ fun s => { s with from_ := s.from_.filter (· ≠ 32) })) ∧ (¬FromSpec fun W a => setFrom W a.1 (match a.2 with | .none_ => .none_ | _ => .now)) ∧
    (¬FromSpec fun W a => setFrom W a.1 (match a.2 with | .now => .none_ | t => t)) ∧ ¬FromSpec fun W a => setFrom W (cs "From " ++ a.1) a.2 :=
  ⟨fun H => (ko (from_spec _ _ _ _ (mw)), (cs "me", .at_ 2), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (from_spec _ _ _ _ (mw)), (cs "me", .at_ 2), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (from_spec _ _ _ _ (mw)), (cs "me", .now), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (from_spec _ _ _ _ (mw)), (cs "me", .none_), (m0 .mbox, w0)) (H _ _ _ _ (mw))⟩
/-- Status alone; the other order; a Header as text -/
theorem mbGet_wrong : (¬MbGetSpec fun W m => addHV ((getB W m.base (cs "Status")).getD (.s [])) (.s [])) ∧ (¬MbGetSpec fun W m => addHV ((getB W m.base (cs "X-Status")).getD (.s [])) ((getB W m.base (cs "Status")).getD (.s []))) ∧
    ¬MbGetSpec fun W m => match (getB W m.base (cs "Status")).getD (.s []) with | .h _ t => .ok t | _ => mbFlags W m :=
  ⟨fun H => absurd (H Wd Int Int Nat (mw) (mb "R" "D")) (by decide +kernel), fun H => absurd (H Wd Int Int Nat (mw) (mb "R" "D")) (by decide +kernel), fun H => absurd (H Wd Int Int Nat (mw) (m0 .mbox ⟨[(cs "Status", .s [0xDC80])], none, 0⟩)) (by decide +kernel)⟩
/-- set: the letters of Status in the order of the text; X-Status without the other letters; add as set; add: a flag that is there comes twice; remove: headers for a message without them; remove: only from Status -/
theorem mbFlags_wrong : (¬MbFlagsSpec (fun W f => (do store W (cs "Status") (f.filter fun c => c ∈ cs "RO"); store W (cs "X-Status") (pick (cs "DFA") f ++ sortN ((uniq f).filter fun c => c ∉ cs "RODFA")))) mbAdd mbRemove) ∧
    (¬MbFlagsSpec (fun W f => (do store W (cs "Status") (pick (cs "RO") f); store W (cs "X-Status") (pick (cs "DFA") f))) mbAdd mbRemove) ∧
    (¬MbFlagsSpec mbSet mbSet mbRemove) ∧
    (¬MbFlagsSpec mbSet (fun W f => (do let l ← lift (mbFlags W (← self_)); mbSet W (l.filter fun c => c ∉ f))) mbRemove) ∧
    (¬MbFlagsSpec mbSet mbAdd fun W f => (do let l ← lift (mbFlags W (← self_)); mbSet W ((uniq l).filter fun c => c ∉ f))) ∧
    ¬MbFlagsSpec mbSet mbAdd fun W f => mbRemove W (f.filter fun c => c ∈ cs "RO") :=
  ⟨fun H => (ko (mbFlags_spec.1 _ _ _ _ (mw)), cs "OR", (m0 .mbox, w0)) (H.1 _ _ _ _ (mw)), fun H => (ko (mbFlags_spec.1 _ _ _ _ (mw)), cs "Z", (m0 .mbox, w0)) (H.1 _ _ _ _ (mw)), fun H => (ko (mbFlags_spec.2.1 _ _ _ _ (mw)), cs "D", (mb "R" "", w0)) (H.2.1 _ _ _ _ (mw)),
   fun H => (ko (mbFlags_spec.2.1 _ _ _ _ (mw)), cs "R", (mb "R" "", w0)) (H.2.1 _ _ _ _ (mw)), fun H => (ko (mbFlags_spec.2.2 _ _ _ _ (mw)), cs "R", (m0 .mbox, w0)) (H.2.2 _ _ _ _ (mw)), fun H => (ko (mbFlags_spec.2.2 _ _ _ _ (mw)), cs "D", (mb "R" "D", w0)) (H.2.2 _ _ _ _ (mw))⟩
abbrev Seqs (a r : ∀ {U D R : Type}, Item → MM U D R Unit) (s : ∀ {U D R : Type}, Py (List Item) → MM U D R Unit) := ListSpec (·.seqs) (fun m l => { m with seqs := l }) (cs "sequence type must be str: ") a r s
abbrev Labels (a r : ∀ {U D R : Type}, Item → MM U D R Unit) (s : ∀ {U D R : Type}, Py (List Item) → MM U D R Unit) := ListSpec (·.labels) (fun m l => { m with labels := l }) (cs "label must be a string: ") a r s
/-- add: twice; at the front; any object; remove: all that are equal; set: each once; added to the old ones; None is no sequence -/
theorem seqs_wrong : (¬Seqs (fun x => set_ fun s => { s with seqs := s.seqs ++ [x] }) removeSeq setSeqs) ∧ (¬Seqs (fun x => match x with | .s _ => set_ fun s => { s with seqs := if x ∈ s.seqs then s.seqs else x :: s.seqs } | x => addSeq x) removeSeq setSeqs) ∧
    (¬Seqs (fun x => set_ fun s => { s with seqs := if x ∈ s.seqs then s.seqs else s.seqs ++ [x] }) removeSeq setSeqs) ∧ (¬Seqs addSeq (fun x => set_ fun s => { s with seqs := s.seqs.filter (· ≠ x) }) setSeqs) ∧
    (¬Seqs addSeq (fun x => set_ fun s => { s with seqs := s.seqs.drop 1 }) setSeqs) ∧ (¬Seqs addSeq (fun _ => return ()) setSeqs) ∧
    (¬Seqs addSeq removeSeq fun l => setSeqs (l.map List.eraseDups)) ∧ (¬Seqs addSeq removeSeq fun l => (do let l ← lift l; set_ fun s => { s with seqs := s.seqs ++ l })) ∧ ¬Seqs addSeq removeSeq fun l => match l with | .error _ => return () | l => setSeqs l :=
  ⟨fun H => plain_wrong seqs_spec.1 (item "a") (sq ["a"]) (by decide +kernel) H.1, fun H => plain_wrong seqs_spec.1 (item "b") (sq ["a"]) (by decide +kernel) H.1, fun H => plain_wrong seqs_spec.1 (.o (cs "int") 1) (sq ["a"]) (by decide +kernel) H.1,
   fun H => plain_wrong seqs_spec.2.1 (item "a") (sq ["a", "a"]) (by decide +kernel) H.2.1, fun H => plain_wrong seqs_spec.2.1 (item "b") (sq ["a", "b"]) (by decide +kernel) H.2.1, fun H => plain_wrong seqs_spec.2.1 (item "a") (sq ["a"]) (by decide +kernel) H.2.1,
   fun H => plain_wrong seqs_spec.2.2 (.ok [item "a", item "a"]) (sq []) (by decide +kernel) H.2.2, fun H => plain_wrong seqs_spec.2.2 (.ok [item "a"]) (sq ["b"]) (by decide +kernel) H.2.2, fun H => plain_wrong seqs_spec.2.2 (.error (.typeError "n")) (sq ["b"]) (by decide +kernel) H.2.2⟩
theorem labels_wrong : (¬Labels (fun x => set_ fun s => { s with labels := s.labels ++ [x] }) removeLabel setLabels) ∧ (¬Labels addSeq removeLabel setLabels) ∧
    (¬Labels (fun x => set_ fun s => { s with labels := if x ∈ s.labels then s.labels else s.labels ++ [x] }) removeLabel setLabels) ∧ (¬Labels addLabel (fun x => set_ fun s => { s with labels := s.labels.filter (· ≠ x) }) setLabels) ∧
    (¬Labels addLabel (fun x => set_ fun s => { s with labels := s.labels.drop 1 }) setLabels) ∧ (¬Labels addLabel (fun _ => return ()) setLabels) ∧
    (¬Labels addLabel removeLabel fun l => setLabels (l.map List.eraseDups)) ∧ (¬Labels addLabel removeLabel fun l => (do let l ← lift l; set_ fun s => { s with labels := s.labels ++ l })) ∧ ¬Labels addLabel removeLabel setSeqs :=
  ⟨fun H => plain_wrong labels_spec.1 (item "a") (lb ["a"]) (by decide +kernel) H.1, fun H => plain_wrong labels_spec.1 (item "b") (lb ["a"]) (by decide +kernel) H.1, fun H => plain_wrong labels_spec.1 (.o (cs "int") 1) (lb ["a"]) (by decide +kernel) H.1,
   fun H => plain_wrong labels_spec.2.1 (item "a") (lb ["a", "a"]) (by decide +kernel) H.2.1, fun H => plain_wrong labels_spec.2.1 (item "b") (lb ["a", "b"]) (by decide +kernel) H.2.1, fun H => plain_wrong labels_spec.2.1 (item "a") (lb ["a"]) (by decide +kernel) H.2.1,
   fun H => plain_wrong labels_spec.2.2 (.ok [item "a", item "a"]) (lb []) (by decide +kernel) H.2.2, fun H => plain_wrong labels_spec.2.2 (.ok [item "a"]) (lb ["b"]) (by decide +kernel) H.2.2, fun H => plain_wrong labels_spec.2.2 (.ok [item "a"]) (lb ["b"]) (by decide +kernel) H.2.2⟩
theorem get_no {g : ∀ {D R : Type}, Msg D R → T × T × Option D × T × List Item × List Item} (m : M0) (n : g m ≠ (m.subdir, m.info, m.date, m.from_, m.seqs, m.labels)) : ¬GetSpec g := fun H => n (H Int Nat m)
/-- Each getter gives another field or a constant -/
theorem get_wrong : (¬GetSpec fun m => (cs "new", (getters m).2)) ∧ (¬GetSpec fun m => (m.subdir, [], (getters m).2.2)) ∧ (¬GetSpec fun m => (m.subdir, m.info, none, (getters m).2.2.2)) ∧ (¬GetSpec fun m => (m.subdir, m.info, m.date, [], m.seqs, m.labels)) ∧
    (¬GetSpec fun m => (m.subdir, m.info, m.date, m.from_, m.labels, m.labels)) ∧ ¬GetSpec fun m => (m.subdir, m.info, m.date, m.from_, m.seqs, m.seqs) := by
  exact ⟨get_no { m0 .maildir with subdir := cs "cur" } (fun e => absurd (congrArg (fun x => x.1) e) (by decide +kernel)), get_no (md "F") (fun e => absurd (congrArg (fun x => x.2.1) e) (by decide +kernel)), get_no (md "F") (fun e => absurd (congrArg (fun x => x.2.2.1) e) (by decide +kernel)), get_no (m0 .mbox) (fun e => absurd (congrArg (fun x => x.2.2.2.1) e) (by decide +kernel)),
    get_no (sq ["a"]) (fun e => absurd (congrArg (fun x => x.2.2.2.2.1) e) (by decide +kernel)), get_no (lb ["a"]) (fun e => absurd (congrArg (fun x => x.2.2.2.2.2) e) (by decide +kernel))⟩
/-- `get_visible`: the object itself, without a call of `Message`; the headers of the message; an exception of the call as None's empty message; the visible headers forgotten afterwards -/
theorem getVisible_wrong : (¬GetVisibleSpec fun W _ => (do return (0, plainOf W (← self_).visible))) ∧ (¬GetVisibleSpec fun W _ => (do let i ← low W.new; return (i, plainOf W (← self_).base))) ∧
    (¬GetVisibleSpec fun W _ => catch_ (fun _ => true) (getVisible W) fun _ => return (0, plainOf W W.fresh)) ∧ ¬GetVisibleSpec fun W _ => (do let r ← getVisible W; set_ fun s => { s with visible := W.fresh }; return r) :=
  ⟨fun H => (ko (getVisible_spec _ _ _ _ (mw)), (), (mb "R" "D", w0)) (H _ _ _ _ (mw)), fun H => (ko (getVisible_spec _ _ _ _ (mw)), (), (mb "R" "D", w0)) (H _ _ _ _ (mw)), fun H => (ko (getVisible_spec _ _ _ _ (mw [("new", E1)])), (), (m0 .babyl, w0)) (H _ _ _ _ (mw [("new", E1)])),
   fun H => (ko (getVisible_spec _ _ _ _ (mw)), (), (m0 .babyl, w0)) (H _ _ _ _ (mw))⟩
theorem become_no {g : ∀ {U D R : Type}, Base R → MM U D R Unit} (n : (g ⟨[], some (cs "x"), 9⟩ (mb "R" "D", w0) : Except PyExc Unit × M0 × Wd) ≠ (.ok (), { mb "R" "D" with base := ⟨[], some (cs "x"), 9⟩ }, w0)) : ¬BecomeSpec g := fun H => n (H Wd Int Nat _ _ _)
/-- `_become_message`: only the headers; nothing; the visible headers too -/
theorem become_wrong : (¬BecomeSpec fun b => set_ fun s => { s with base := { s.base with headers := b.headers } }) ∧ (¬BecomeSpec fun _ => return ()) ∧ ¬BecomeSpec fun b => set_ fun s => { s with base := b, visible := b } :=
  ⟨become_no (by decide +kernel), become_no (by decide +kernel), become_no (by decide +kernel)⟩
/-- The conversions of one class of teller, the others as they are -/
def swap {U D C R : Type} (W : MsgW U D C R) (kd : Kind) (g : Msg D R → MM U D R Unit) (a : Msg D R × Option T) : MM U D R Unit := if a.1.kind = kd ∧ a.2 = none then g a.1 else explain W a.1 a.2
/-- Of a plain message: something is told; no exception for another object; the text of the other classes -/
theorem explainPlain_wrong : (¬ExplainSpec fun W => swap W .plain fun _ => mbAdd W (cs "O")) ∧ (¬ExplainSpec fun W a => if a.1.kind = .plain then return () else explain W a.1 a.2) ∧
    ¬ExplainSpec fun W a => match a.2 with | some ty => raise (.typeError (Zf.str (cs "Cannot convert to specified type: " ++ ty))) | none => explain W a.1 none :=
  ⟨fun H => (ko (explain_spec _ _ _ _ (mw)), (m0 .plain, none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (m0 .plain, some (cs "int")), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (m0 .plain, some (cs "int")), (m0 .mbox, w0)) (H _ _ _ _ (mw))⟩
/-- Of a Maildir message: seen is flagged; the subdirectory is lost; no "From " line; unseen for a seen one -/
theorem explainMaildir_wrong : (¬ExplainSpec fun W => swap W .maildir fun m => explain W { m with info := m.info.map fun c => if c = 83 then 70 else c } none) ∧
    (¬ExplainSpec fun W => swap W .maildir fun m => explain W { m with subdir := cs "new" } none) ∧
    (¬ExplainSpec fun W => swap W .maildir fun m => (do let f := (← self_).from_; explain W m none; set_ fun s => { s with from_ := f })) ∧
    ¬ExplainSpec fun W => swap W .maildir fun m => (do explain W m none; if (← self_).kind = .mh then addSeq (item "unseen") else return ()) :=
  ⟨fun H => (ko (explain_spec _ _ _ _ (mw)), (md "S", none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), ({ md "S" with subdir := cs "cur" }, none), (m0 .maildir, w0)) (H _ _ _ _ (mw)),
   fun H => (ko (explain_spec _ _ _ _ (mw)), (md "S", none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (md "S", none), (m0 .mh, w0)) (H _ _ _ _ (mw))⟩
/-- Of an mbox message: the headers stay; answered is lost; an OverflowError of the date goes out; the headers go from an mbox message too; another format for strptime -/
theorem explainMbox_wrong : (¬ExplainSpec fun W => swap W .mbox fun m => (do let b := (← self_).base; explain W m none; if (← self_).kind = .mh then set_ fun s => { s with base := b } else return ())) ∧
    (¬ExplainSpec fun W => swap W .mbox fun m => (do explain W m none; set_ fun s => { s with seqs := s.seqs.filter (· ≠ item "replied") })) ∧
    (¬ExplainSpec fun W => swap W .mbox fun m => explain { W with isA := fun c e => c != "OverflowError" && W.isA c e } m none) ∧
    (¬ExplainSpec fun W => swap W .mbox fun m => (do explain W m none; dropStatus W)) ∧ ¬ExplainSpec fun W => swap W .mbox fun m => explain { W with strptime := fun t _ => W.strptime t (cs "%a %b %d %H:%M:%S") } m none :=
  ⟨fun H => (ko (explain_spec _ _ _ _ (mw)), (mb "R" "", none), (mb "R" "" |> fun m => { m with kind := .mh }, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (mb "R" "A", none), (m0 .mh, w0)) (H _ _ _ _ (mw)),
   fun H => (ko (explain_spec _ _ _ _ (mw [("timegm", .named "OverflowError" "o")])), (mb "R" "", none), (m0 .maildir, w0)) (H _ _ _ _ (mw [("timegm", .named "OverflowError" "o")])), fun H => (ko (explain_spec _ _ _ _ (mw)), (mb "R" "", none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (mb "R" "", none), (m0 .maildir, w0)) (H _ _ _ _ (mw))⟩
/-- Of an MH message: always read; new instead of cur; the sequences take the place of the old ones; replied is lost -/
theorem explainMh_wrong : (¬ExplainSpec fun W => swap W .mh fun m => explain W { m with seqs := m.seqs.filter (· ≠ item "unseen") } none) ∧ (¬ExplainSpec fun W => swap W .mh fun m => (do let t := (← self_).subdir; explain W m none; set_ fun s => { s with subdir := t })) ∧
    (¬ExplainSpec fun W => swap W .mh fun m => (do explain W m none; if (← self_).kind = .mh then set_ fun s => { s with seqs := m.seqs } else return ())) ∧ ¬ExplainSpec fun W => swap W .mh fun m => explain W { m with seqs := m.seqs.filter (· ≠ item "replied") } none :=
  ⟨fun H => (ko (explain_spec _ _ _ _ (mw)), (sq ["unseen"], none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (sq [], none), (m0 .maildir, w0)) (H _ _ _ _ (mw)),
   fun H => (ko (explain_spec _ _ _ _ (mw)), (sq ["a"], none), (sq ["b"], w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (sq ["replied"], none), (m0 .babyl, w0)) (H _ _ _ _ (mw))⟩
/-- Of a Babyl message: resent is not passed; the visible headers stay; deleted is lost; forwarded is flagged -/
theorem explainBabyl_wrong : (¬ExplainSpec fun W => swap W .babyl fun m => explain W { m with labels := m.labels.filter (· ≠ item "resent") } none) ∧ (¬ExplainSpec fun W => swap W .babyl fun m => (do let v := (← self_).visible; explain W m none; set_ fun s => { s with visible := v })) ∧
    (¬ExplainSpec fun W => swap W .babyl fun m => explain W { m with labels := m.labels.filter (· ≠ item "deleted") } none) ∧ ¬ExplainSpec fun W => swap W .babyl fun m => (do explain W m none; if item "forwarded" ∈ m.labels ∧ (← self_).kind = .mh then addSeq (item "flagged") else return ()) :=
  ⟨fun H => (ko (explain_spec _ _ _ _ (mw)), (lb ["resent"], none), (m0 .maildir, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), ({ lb [] with visible := b0 [("To", "x")] }, none), (m0 .babyl, w0)) (H _ _ _ _ (mw)),
   fun H => (ko (explain_spec _ _ _ _ (mw)), (lb ["deleted"], none), (m0 .mbox, w0)) (H _ _ _ _ (mw)), fun H => (ko (explain_spec _ _ _ _ (mw)), (lb ["forwarded"], none), (m0 .mh, w0)) (H _ _ _ _ (mw))⟩

theorem mk_wrong {g : ∀ {U D C R : Type}, MsgW U D C R → Kind × Src D R → M U (Msg D R)} (W : MsgW Wd Int Int Nat) (a : Kind × Src Int Nat) (n : g W a w0 ≠ make W a.1 a.2 w0) : ¬MakeSpec g :=
  fun H => n ((make_spec Wd Int Int Nat W a w0 _).1 ((H Wd Int Int Nat W a w0 _).2 rfl)).symm.symm
/-- A new message, changed after it is made -/
def after {U D C R : Type} (W : MsgW U D C R) (a : Kind × Src D R) (f : Msg D R → Msg D R) : M U (Msg D R) := do let m ← make W a.1 a.2; return f m
/-- `Message`: another object gives an empty message; the message is not told; what is parsed is dropped; the parser of a str for bytes, that of a text file for a binary one and the other way round, that of bytes for a str; `read` is not asked for; every object that has no `read` is parsed too. `MaildirMessage`: cur; info "2,"; no date. `_mboxMMDFMessage`: the line of the message is not taken; "From " stays in it; the time is not asked. `MHMessage`: unseen; `BabylMessage`: unseen; the headers visible; and for these two each time also that no message is told. -/
theorem make_wrong : (¬MakeSpec fun W a => make W a.1 (match a.2 with | .obj _ _ => .none_ | x => x)) ∧ (¬MakeSpec fun W a => make W a.1 (match a.2 with | .msg m => .email m.base | x => x)) ∧ (¬MakeSpec fun W a => after W a fun m => match a.2 with | .bytes _ => { m with base := W.fresh } | _ => m) ∧
    (¬MakeSpec fun W a => make { W with fromBytes := fun b => W.fromString b } a.1 a.2) ∧ (¬MakeSpec fun W a => make { W with fromBinary := fun n => W.fromFile n } a.1 a.2) ∧ (¬MakeSpec fun W a => make { W with fromFile := fun n => W.fromBinary n } a.1 a.2) ∧ (¬MakeSpec fun W a => make { W with fromString := fun t => W.fromBytes t } a.1 a.2) ∧
    (¬MakeSpec fun W a => make { W with hasRead := fun _ => return true } a.1 a.2) ∧ (¬MakeSpec fun W a => make { W with hasRead := fun n => do let _ ← W.hasRead n; return true } a.1 a.2) ∧
    (¬MakeSpec fun W a => after W a fun m => if a.1 = .maildir then { m with subdir := cs "cur" } else m) ∧ (¬MakeSpec fun W a => after W a fun m => if a.1 = .maildir then { m with info := cs "2," } else m) ∧ (¬MakeSpec fun W a => after W a fun m => { m with date := none }) ∧
    (¬MakeSpec fun W a => make W a.1 (match a.2 with | .email b => .email { b with unixfrom := none } | x => x)) ∧ (¬MakeSpec fun W a => after W a fun m => if a.1 = .mbox then { m with from_ := cs "From " ++ m.from_ } else m) ∧
    (¬MakeSpec fun W a u => match make W a.1 a.2 u with | (r, _) => (r, u)) ∧
    (¬MakeSpec fun W a => after W a fun m => if a.1 = .mh then { m with seqs := m.seqs ++ [item "unseen"] } else m) ∧ (¬MakeSpec fun W a => after W a fun m => if a.1 = .mh then { m with seqs := [] } else m) ∧
    (¬MakeSpec fun W a => after W a fun m => if a.1 = .babyl then { m with labels := m.labels ++ [item "unseen"] } else m) ∧ (¬MakeSpec fun W a => after W a fun m => if a.1 = .babyl then { m with visible := m.base } else m) ∧ ¬MakeSpec fun W a => after W a fun m => if a.1 = .babyl then { m with labels := [] } else m :=
  ⟨mk_wrong (mw) (.plain, .obj 0 (cs "int")) (by decide +kernel), mk_wrong (mw) (.mh, .msg (sq ["a"])) (by decide +kernel), mk_wrong (mw) (.plain, .bytes [1]) (by decide +kernel),
   mk_wrong (mw) (.plain, .bytes [1]) (by decide +kernel), mk_wrong (mw) (.plain, .obj 1 (cs "f")) (by decide +kernel), mk_wrong (mw) (.plain, .text 1) (by decide +kernel), mk_wrong (mw) (.plain, .str [97]) (by decide +kernel), mk_wrong (mw) (.plain, .obj 1 (cs "f")) (by decide +kernel), mk_wrong (mw) (.plain, .obj 0 (cs "int")) (by decide +kernel),
   mk_wrong (mw) (.maildir, .none_) (by decide +kernel), mk_wrong (mw) (.maildir, .none_) (by decide +kernel), mk_wrong (mw) (.maildir, .none_) (by decide +kernel),
   mk_wrong (mw) (.mbox, .email (b0 [] (some (cs "From me")))) (by decide +kernel), mk_wrong (mw) (.mbox, .none_) (by decide +kernel), mk_wrong (mw) (.mbox, .none_) (by decide +kernel),
   mk_wrong (mw) (.mh, .none_) (by decide +kernel), mk_wrong (mw) (.mh, .msg (sq ["a"])) (by decide +kernel), mk_wrong (mw) (.babyl, .none_) (by decide +kernel), mk_wrong (mw) (.babyl, .email (b0 [("To", "x")])) (by decide +kernel), mk_wrong (mw) (.babyl, .msg (lb ["a"])) (by decide +kernel)⟩
def vis (v : List (String × String)) (l : List (String × String)) : M0 := { m0 .babyl (b0 l) with visible := b0 v }
/-- The old ones only; the new ones only; all headers of the message; To is forgotten -/
theorem visible_wrong : (¬VisibleSpec fun W _ => (do eachM (renew W) ((← self_).visible.headers.map (·.1)))) ∧ (¬VisibleSpec fun W _ => eachM (show_ W) shown) ∧ (¬VisibleSpec fun W _ => set_ fun s => { s with visible := s.base }) ∧
    ¬VisibleSpec fun W _ => (do eachM (renew W) ((← self_).visible.headers.map (·.1)); eachM (show_ W) (shown.filter (· ≠ cs "To"))) :=
  ⟨fun H => (ko (visible_spec _ _ _ _ (mw)), (), (vis [] [("To", "x")], w0)) (H _ _ _ _ (mw)), fun H => (ko (visible_spec _ _ _ _ (mw)), (), (vis [("A", "x")] [], w0)) (H _ _ _ _ (mw)),
   fun H => (ko (visible_spec _ _ _ _ (mw)), (), (vis [] [("A", "x")], w0)) (H _ _ _ _ (mw)), fun H => (ko (visible_spec _ _ _ _ (mw)), (), (vis [] [("To", "x")], w0)) (H _ _ _ _ (mw))⟩
theorem sv_wrong {g : ∀ {U D C R : Type}, MsgW U D C R → Src D R → MM U D R Unit} (W : MsgW Wd Int Int Nat) (x : Src Int Nat) (m : M0) (n : g W x (m, w0) ≠ setVisible W x (m, w0)) : ¬SetVisibleSpec g :=
  fun H => n ((setVisible_spec Wd Int Int Nat W x (m, w0) _).1 ((H Wd Int Int Nat W x (m, w0) _).2 rfl))
/-- The message itself; an exception leaves an empty one; None changes nothing -/
theorem setVisible_wrong : (¬SetVisibleSpec fun W x => (do let v ← low (make W .plain x); set_ fun s => { s with visible := v.base, base := v.base })) ∧ (¬SetVisibleSpec fun W x => (do set_ fun s => { s with visible := W.fresh }; setVisible W x)) ∧
    ¬SetVisibleSpec fun W x => match x with | .none_ => return () | x => setVisible W x :=
  ⟨sv_wrong (mw) (.email (b0 [("A", "x")])) (vis [] []) (by decide +kernel), sv_wrong (mw) (.obj 0 (cs "int")) (vis [("A", "x")] []) (by decide +kernel), sv_wrong (mw) .none_ (vis [("A", "x")] []) (by decide +kernel)⟩

/-! ### The law of the conversions -/

theorem low1_two : low1 (cs "Status") ≠ low1 (cs "X-Status") := by decide
theorem mw_names (bad : List (String × PyExc)) : Names (mw bad) := ⟨low1_two, fun n e h => by
  show (e.className == "KeyError") = false; change (if n = [] then _ else _) = _ at h; split at h <;> cases h; rfl⟩
/-- A message of a message, changed after it is made -/
theorem conv_no {g : ∀ {U D C R : Type}, MsgW U D C R → Kind → Src D R → M U (Msg D R)} (k : Kind) (m m' : M0) (u : Wd) (f : Flag) (h : g (mw) k (.msg m) w0 = (.ok m', u)) (hb : k = .mbox → m.kind ≠ .mbox → hasB (mw) m.base (cs "Status") = false ∧ hasB (mw) m.base (cs "X-Status") = false)
    (h1 : Has m.kind f = true) (h2 : Has k f = true) (n : ¬(Says (mw) m' f ↔ Says (mw) m f)) : ¬ConvLaw g := fun H => n (H _ _ _ _ (mw) (mw_names []) k m m' w0 u h hb f h1 h2)
/-- An MH message is always read; a Maildir message loses the flag F; nothing is told -/
theorem convLaw_wrong : (¬ConvLaw fun W k x => after W (k, x) fun m => if k = .mh then { m with seqs := [] } else m) ∧ (¬ConvLaw fun W k x => after W (k, x) fun m => if k = .maildir then { m with info := m.info.filter (· ≠ 70) } else m) ∧
    ¬ConvLaw fun W k x => make W k (match x with | .msg m => .email m.base | x => x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine conv_no .mh (sq ["unseen"]) (sq [] |> fun m => { m with from_ := [], visible := ⟨[], none, 0⟩ }) w0 .seen (by decide +kernel) (by decide) rfl rfl ?_
    show ¬(item "unseen" ∉ ([] : List Item) ↔ item "unseen" ∉ [item "unseen"]); decide
  · refine conv_no .maildir (md "F") { md "" with date := some 4, from_ := [], visible := ⟨[], none, 0⟩ } { log := [[cs "now"], [cs "float", nn 3]] } .flagged (by decide +kernel) (by decide) rfl rfl ?_
    show ¬(70 ∈ mdFlags _ ↔ 70 ∈ mdFlags _); decide
  · refine conv_no .mh (sq ["unseen"]) (sq [] |> fun m => { m with from_ := [], visible := ⟨[], none, 0⟩ }) w0 .seen (by decide +kernel) (by decide) rfl rfl ?_
    show ¬(item "unseen" ∉ ([] : List Item) ↔ item "unseen" ∉ [item "unseen"]); decide
/-- Without the condition the law is false: a Maildir message that is not seen, with a header "Status: R", gives an mbox message that is read. -/
theorem convAll_refuted : ¬ConvAll make := by
  intro H
  have h := H Wd Int Int Nat (mw) (mw_names []) .mbox { m0 .maildir (b0 [("Status", "R")]) with info := [] } _ w0 _ (by rfl) .seen rfl rfl
  have h1 := h.1 (by refine ⟨cs "R", ?_, by decide⟩; decide +kernel)
  exact absurd (show 83 ∈ mdFlags _ from h1) (by decide)
end PyLean.TextLibs.Mb.W
