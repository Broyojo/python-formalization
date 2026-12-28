import PyLean.TextLibs.Dom.ExpatFrag

/-!
`Skipper` (Lib/xml/dom/expatbuilder.py:553-571) and `InternalSubsetExtractor.parseFile` (:863-867)
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### Skipper -/
/-- Start and end tags for the handlers p and q, as `on` gives them to `onStart` and `onStop` -/
def runT (p : Opt → T → List (T × T) → List (Bool × Nat) → B → S) (q : Opt → T → List (Bool × Nat) → B → S) (o : Opt) : List Ev → B → S
  | .start n a :: r, s => andThen (p o n a s.crut s) (runT p q o r)
  | .stop n :: r, s => andThen (q o n s.crut s) (runT p q o r)
  | _, s => ok s
/-- The builder's own handlers take the tags one by one from s to s', and no element is rejected or skipped. l is how deep the first tag is, l' how deep it is after the last. -/
inductive Walk (o : Opt) : Nat → List Ev → B → Nat → B → Prop
  | nil {l s} : s.crut = [] → Walk o l [] s l s
  | start {l l' n a r s t s'} : s.crut = [] → elBase o n a s = Xb.ok t → t.crut = [] → t.cur ≠ s.cur → Walk o (l + 1) r t l' s' → Walk o l (.start n a :: r) s l' s'
  | stop {l l' n r s t s'} : s.crut = [] → stopBase o n s = Xb.ok t → t.crut = [] → Walk o l r t l' s' → Walk o (l + 1) (.stop n :: r) s l' s'
/-- The Skipper of an element that is skipped, with the handlers r below it (the old ones).
A start tag: the old handler gets it, with the same arguments. Its exception goes on. Else the state is the one that it leaves, with the Skipper in its place, under what the old handler has put on top; the level is one up when the current node is another one than before, and else the same (that element was itself rejected or skipped).
An end tag at level 0 is the one of the skipped element: the old handler does not get it, the old handlers are back, and nothing else changes. At another level: the old handler gets it, its exception goes on, and the level is one down.
So for the tags in the element, when none in it is rejected or skipped: the builder does what it would do without the Skipper, with the parent as current node, and after the end tag of the element the Skipper is gone. -/
def SkipLaw (p : Opt → T → List (T × T) → List (Bool × Nat) → B → S) (q : Opt → T → List (Bool × Nat) → B → S) : Prop := ∀ (o : Opt) (n : T),
  (∀ (a : List (T × T)) (l : Nat) (r : List (Bool × Nat)) (s t : B), (∀ e, onStart o n a r s = (.error e, t) → p o n a ((true, l) :: r) s = (.error e, t)) ∧
    ∀ new, onStart o n a r s = Xb.ok t → t.crut = new ++ r → (t.cur = s.cur → p o n a ((true, l) :: r) s = Xb.ok { t with crut := new ++ (true, l) :: r }) ∧ (t.cur ≠ s.cur → p o n a ((true, l) :: r) s = Xb.ok { t with crut := new ++ (true, l + 1) :: r })) ∧
  (∀ (r : List (Bool × Nat)) (s : B), q o n ((true, 0) :: r) s = Xb.ok { s with crut := r }) ∧
  (∀ (l : Nat) (r : List (Bool × Nat)) (s t : B), (∀ e, onStop o n r s = (.error e, t) → q o n ((true, l + 1) :: r) s = (.error e, t)) ∧ (onStop o n r s = Xb.ok t → q o n ((true, l + 1) :: r) s = Xb.ok { t with crut := (true, l) :: t.crut })) ∧
  ∀ (evs : List Ev) (s s' : B), Walk o 0 evs s 0 s' → runT p q o (evs ++ [.stop n]) { s with crut := [(true, 0)] } = Xb.ok s'
theorem crut_nil {s : B} (h : s.crut = []) : { s with crut := [] } = s := by cases s; cases h; rfl
theorem elBase_crut (o : Opt) (n : T) (a : List (T × T)) (l : Nat) {s t : B} (h : s.crut = []) (e : elBase o n a s = Xb.ok t) (ht : t.crut = []) (c : t.cur ≠ s.cur) :
    onStart o n a [(true, l)] { s with crut := [(true, l)] } = Xb.ok { t with crut := [(true, l + 1)] } := by
  unfold onStart
  have : onStart o n a [] { s with crut := [(true, l)] } = Xb.ok t := by
    unfold onStart; rw [show ({ ({ s with crut := [(true, l)] } : B) with crut := [] } : B) = s from crut_nil h]; exact e
  rw [this, andThen_ok]; dsimp only
  rw [if_pos c, ht]; rfl
theorem stopBase_crut (o : Opt) (n : T) (l : Nat) {s t : B} (h : s.crut = []) (e : stopBase o n s = Xb.ok t) (ht : t.crut = []) :
    onStop o n [(true, l + 1)] { s with crut := [(true, l + 1)] } = Xb.ok { t with crut := [(true, l)] } := by
  unfold onStop
  have : onStop o n [] { s with crut := [(true, l + 1)] } = Xb.ok t := by
    unfold onStop; rw [show ({ ({ s with crut := [(true, l + 1)] } : B) with crut := [] } : B) = s from crut_nil h]; exact e
  rw [this, andThen_ok, ht]
theorem walk_run {o : Opt} (r : List Ev) {l l' : Nat} {evs : List Ev} {s s' : B} (w : Walk o l evs s l' s') : runT onStart onStop o (evs ++ r) { s with crut := [(true, l)] } = runT onStart onStop o r { s' with crut := [(true, l')] } := by
  induction w with
  | nil _ => rfl
  | start h e ht c _ ih => rw [List.cons_append]; (conv => lhs; unfold runT); rw [elBase_crut o _ _ _ h e ht c, andThen_ok]; exact ih
  | stop h e ht _ ih => rw [List.cons_append]; (conv => lhs; unfold runT); rw [stopBase_crut o _ _ h e ht, andThen_ok]; exact ih
theorem walk_crut {o : Opt} {l l' : Nat} {evs : List Ev} {s s' : B} (w : Walk o l evs s l' s') : s'.crut = [] := by
  induction w with
  | nil h => exact h
  | start _ _ _ _ _ ih => exact ih
  | stop _ _ _ _ ih => exact ih
theorem skipLaw_proven : SkipLaw onStart onStop := by
  intro o n
  refine ⟨fun a l r s t => ⟨fun e h => ?_, fun new h ht => ?_⟩, fun _ _ => rfl, fun l r s t => ⟨fun e h => ?_, fun h => ?_⟩, fun evs s s' w => ?_⟩
  · conv => lhs; unfold onStart
    rw [h]; rfl
  · have k : t.crut.length - r.length = new.length := by rw [ht, List.length_append]; omega
    have K : ∀ _ : Nat, onStart o n a ((true, l) :: r) s = Xb.ok { t with crut := new ++ (true, if t.cur ≠ s.cur then l + 1 else l) :: r } := fun _ => by
      conv => lhs; unfold onStart
      rw [h, andThen_ok]; dsimp only
      rw [k, ht, List.take_left' rfl, List.drop_left' rfl]
    exact ⟨fun c => by rw [K 0, if_neg (by simp [c])], fun c => by rw [K 0, if_pos c]⟩
  · conv => lhs; unfold onStop
    rw [h]; rfl
  · conv => lhs; unfold onStop
    rw [h, andThen_ok]
  · rw [walk_run [.stop n] w]
    show Xb.ok ({ s' with crut := [] } : B) = _
    rw [crut_nil (walk_crut w)]

/-! ### `InternalSubsetExtractor.parseFile` -/
/-- What a read gives: a buffer, for which the parser makes these calls, or an exception -/
inductive XRd | buf (l : List XEv) | exc (e : E)
/-- The loop of `ExpatBuilder.parseFile` (:204-210) for an extractor. Its Document never has an element, so `_setup_subset` is not called. `fin` are the calls for `Parse(b"", True)`. -/
def feedX (fin : List XEv) : List XRd → Bool × Sub → Except E Unit × (Bool × Sub)
  | [], x => runX fin x
  | .exc e :: _, x => (.error e, x)
  | .buf l :: r, x => match runX l x with | (.ok (), x) => feedX fin r x | (.error e, x) => (.error e, x)
/-- `parseFile` (:863-867). The `except ParseEscape` in `ExpatBuilder.parseFile` has it already. -/
def extractFile (rs : List XRd) (fin : List XEv) (sub : Sub) : Except E Unit × Sub := match feedX fin rs (false, sub) with
  | (.ok (), x) => (.ok (), x.2)
  | (.error e, x) => (if e = escape then .ok () else .error e, x.2)
/-- parseFile gives what parseString gives for the whole text (`ExtractLaw`), in whatever buffers it comes; the first buffer is not special here. A read that raises: its exception, with the field as the calls before have left it, when none of them has ended the parse; else the read does not take place. -/
def ExtractFileLaw (p : List XRd → List XEv → Sub → Except E Unit × Sub) : Prop := ∀ (l : List (List XEv)) (sub : Sub),
  (∀ fin, p (l.map .buf) fin sub = extract (l.flatten ++ fin) sub) ∧
  ∀ e r fin, e ≠ escape → (∀ x, runX l.flatten (false, sub) = (.ok (), x) → p (l.map .buf ++ .exc e :: r) fin sub = (.error e, x.2)) ∧ ∀ e1 x, runX l.flatten (false, sub) = (.error e1, x) → p (l.map .buf ++ .exc e :: r) fin sub = extract l.flatten sub
theorem runX_append : ∀ (a b : List XEv) (x : Bool × Sub), runX (a ++ b) x = match runX a x with | (.ok (), x) => runX b x | (.error e, x) => (.error e, x)
  | [], _, _ => rfl
  | e :: a, b, x => by
    have c : ∀ l, runX (e :: l) x = match onX e x with | (.ok (), x) => runX l x | (.error e, x) => (.error e, x) := fun l => by rw [runX]; rfl
    rw [List.cons_append, c, c]
    match onX e x with
    | (.ok (), y) => exact runX_append a b y
    | (.error e, y) => rfl
theorem feedX_eq (fin : List XEv) (r : List XRd) : ∀ (l : List (List XEv)) (x : Bool × Sub), feedX fin (l.map .buf ++ r) x = match runX l.flatten x with | (.ok (), x) => feedX fin r x | (.error e, x) => (.error e, x)
  | [], _ => rfl
  | a :: l, x => by
    rw [List.map_cons, List.cons_append, List.flatten_cons, runX_append]
    conv => lhs; unfold feedX
    match runX a x with
    | (.ok (), y) => exact feedX_eq fin r l y
    | (.error e, y) => rfl
theorem extractFileLaw_proven : ExtractFileLaw extractFile := by
  intro l sub
  refine ⟨fun fin => ?_, fun e r fin he => ⟨fun x h => ?_, fun e1 x h => ?_⟩⟩
  · unfold extractFile extract
    have := feedX_eq fin [] l (false, sub)
    rw [List.append_nil] at this; rw [this, runX_append]
    match runX l.flatten (false, sub) with
    | (.ok (), y) => rfl
    | (.error e, y) => rfl
  · unfold extractFile; rw [feedX_eq, h]; show (if e = escape then _ else _, _) = _; rw [if_neg he]
  · unfold extractFile extract; rw [feedX_eq, h]

/-! ### Wrong functions -/
/-- a builder at the element 1, no filter -/
def sK : B := { new oR hF with doc := 0, cur := some 1, first := false, finE := true }
def evK : List Ev := [.start (cs "d") [], .stop (cs "d")]
def kids1 (r : S) : Bool × List Nat × Option Nat × List (Bool × Nat) := (match r.1 with | .ok _ => true | .error _ => false, (r.2.h.nd 1).kids, r.2.cur, r.2.crut)
/-- The same level for every start tag: the first end tag in the element ends the skipping. -/
def onStart_wrong1 (o : Opt) (n : T) (a : List (T × T)) : List (Bool × Nat) → B → S
  | (true, l) :: r, s => andThen (onStart o n a r s) fun s => ok { s with crut := (true, l) :: s.crut }
  | c, s => onStart o n a c s
theorem skip_start (p q) (L : SkipLaw p q) : ∀ t, onStart oR (cs "d") [] [] sK = Xb.ok t → t.crut = [] → t.cur ≠ sK.cur → p oR (cs "d") [] [(true, 0)] sK = Xb.ok { t with crut := [(true, 1)] } := fun t h1 h2 h3 => ((L oR (cs "d")).1 [] 0 [] sK t).2 [] h1 h2 |>.2 h3
def tK : B := (onStart oR (cs "d") [] [] sK).2
theorem okK : onStart oR (cs "d") [] [] sK = Xb.ok tK := by
  have h : (match (onStart oR (cs "d") [] [] sK).1 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold tK
  revert h; generalize onStart oR (cs "d") [] [] sK = x; obtain ⟨r, t⟩ := x; intro h
  cases r with
  | ok _ => rfl
  | error e => cases h
theorem skip_wrong1 : ¬SkipLaw onStart_wrong1 onStop := fun L => by
  have := congrArg kids1 (skip_start _ _ L tK okK (by decide +kernel) (by decide +kernel)); revert this; decide +kernel
/-- One level up for every start tag, also of an element that is rejected in its place -/
def onStart_wrong2 (o : Opt) (n : T) (a : List (T × T)) : List (Bool × Nat) → B → S
  | (true, l) :: r, s => andThen (onStart o n a r s) fun s => let k := s.crut.length - r.length; ok { s with crut := s.crut.take k ++ (true, l + 1) :: s.crut.drop k }
  | c, s => onStart o n a c s
def oK : Opt := oF (always 2)
def uK : B := (onStart oK (cs "d") [] [] sK).2
theorem okU : onStart oK (cs "d") [] [] sK = Xb.ok uK := by
  have h : (match (onStart oK (cs "d") [] [] sK).1 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold uK
  revert h; generalize onStart oK (cs "d") [] [] sK = x; obtain ⟨r, t⟩ := x; intro h
  cases r with
  | ok _ => rfl
  | error e => cases h
theorem skip_wrong2 : ¬SkipLaw onStart_wrong2 onStop := fun L => by
  have := congrArg kids1 ((((L oK (cs "d")).1 [] 0 [] sK uK).2 [(false, 0)] okU (by decide +kernel)).1 (by decide +kernel)); revert this; decide +kernel
/-- The content is dropped, as a Rejecter does -/
theorem skip_wrong3 : ¬SkipLaw (fun o n a c s => match c with | (true, l) :: r => ok { s with crut := (true, l + 1) :: r } | c => onStart o n a c s) onStop := fun L => by
  have := congrArg kids1 (skip_start _ _ L tK okK (by decide +kernel) (by decide +kernel)); revert this; decide +kernel
/-- The old handler gets the end tag of the skipped element too -/
theorem skip_wrong4 : ¬SkipLaw onStart (fun o n c s => match c with | (true, 0) :: r => onStop o n r s | c => onStop o n c s) := fun L => by
  have := congrArg kids1 ((L oR (cs "c")).2.1 [] sK); revert this; decide +kernel
/-- The old handler does not get the end tags in the element -/
theorem skip_wrong5 : ¬SkipLaw onStart (fun o n c s => match c with | (true, l + 1) :: r => ok { s with crut := (true, l) :: r } | c => onStop o n c s) := fun L => by
  have h : (match (onStop oR (cs "d") [] tK).1 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  have := fun t => ((L oR (cs "d")).2.2.1 0 [] tK t).2
  have k : onStop oR (cs "d") [] tK = Xb.ok (onStop oR (cs "d") [] tK).2 := by
    revert h; generalize onStop oR (cs "d") [] tK = x; obtain ⟨r, t⟩ := x; intro h
    cases r with
    | ok _ => rfl
    | error e => cases h
  have := congrArg kids1 (this _ k); revert this; decide +kernel

def xA : List XEv := [.startDt true, .default (cs "a")]
def xB : List XEv := [.default (cs "b"), .endDt]
def subIs (r : Except E Unit × Sub) : Bool × Sub := (match r.1 with | .ok _ => true | .error _ => false, r.2)
/-- Only the first buffer -/
theorem xfile_wrong1 : ¬ExtractFileLaw (fun rs fin sub => extractFile (rs.take 1) fin sub) := fun L => by
  have := congrArg subIs ((L [xA, xB] .none).1 []); revert this; decide +kernel
/-- The field is None again at each buffer -/
theorem xfile_wrong2 : ¬ExtractFileLaw (fun rs fin _ => extractFile rs fin .none) := fun L => by
  have := congrArg subIs ((L [] (.text (cs "z"))).1 [.start]); revert this; decide +kernel
/-- A read that raises ends the file -/
theorem xfile_wrong3 : ¬ExtractFileLaw (fun rs fin sub => extractFile (rs.takeWhile fun | .buf _ => true | .exc _ => false) fin sub) := fun L => by
  have := congrArg subIs (((L [xA] .none).2 eR [] [] (by decide)).1 (true, .parts [cs "a"]) rfl); revert this; decide +kernel
/-- The file is read to its end first -/
theorem xfile_wrong4 : ¬ExtractFileLaw (fun rs fin sub => match rs.find? fun | .buf _ => false | .exc _ => true with | some (.exc e) => (.error e, sub) | _ => extractFile rs fin sub) := fun L => by
  have := congrArg subIs (((L [xA, xB] .none).2 eR [] [] (by decide)).2 escape (true, .text (cs "ab")) (by rfl)); revert this; decide +kernel

/-! ### The entries -/
def SkipperHere : Prop := SkipLaw onStart onStop
theorem skipperHere : SkipperHere := skipLaw_proven
def SubsetFileHere : Prop := ExtractFileLaw extractFile
theorem subsetFileHere : SubsetFileHere := extractFileLaw_proven
end PyLean.TextLibs.Dom.Xb
