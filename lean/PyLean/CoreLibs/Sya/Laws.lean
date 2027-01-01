import PyLean.CoreLibs.Sya.Model

/-! What the functions of Sya give (Python/sysmodule.c, CPython 3.15.2), the proof, and functions that the laws refuse -/

namespace PyLean.CoreLibs.Sya
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

section
variable {O S : Type} (W : World O S)
/-- The state with this rest, and the same exception -/
def St.now (s : St O S) (x : S) : St O S := ⟨s.dict, s.exc, x⟩
/-- The state with this rest, and the exception e -/
def St.raised (s : St O S) (x : S) (e : Err) : St O S := ⟨s.dict, some e, x⟩
/-- How a search in the dict ends, in the state s: an exception, no entry, or a value -/
def Search (r : Except Err (Option O) × S) (error : Err → S → Prop) (missing : S → Prop) (found : O → S → Prop) : Prop :=
  (∀ e x, r = (.error e, x) → error e x) ∧ (∀ x, r = (.ok none, x) → missing x) ∧ ∀ v x, r = (.ok (some v), x) → found v x
/-- The str for these bytes is made, and a search for it is done. -/
def SearchString (d : O) (name : List Nat) (y : S) (error : Err → S → Prop) (missing : S → Prop) (found : O → S → Prop) : Prop :=
  (∀ e x, W.fromString name y = (.error e, x) → error e x) ∧ ∀ key x, W.fromString name y = (.ok key, x) → Search (W.get d key x) error missing found
/-- How a write ends: 0, or -1 with the exception -/
def Written (w : Except Err Unit × S) (s : St O S) (r : Int × St O S) : Prop :=
  (∀ e x, w = (.error e, x) → r = (-1, s.raised x e)) ∧ ∀ x, w = (.ok (), x) → r = (0, s.now x)
end

structure Fns where
  getAttr : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  getAttrString : ∀ {O S : Type}, World O S → List Nat → St O S → Option O × St O S
  getOptional : ∀ {O S : Type}, World O S → O → St O S → Int × Option O × St O S
  getOptionalString : ∀ {O S : Type}, World O S → List Nat → St O S → Int × Option O × St O S
  getObject : ∀ {O S : Type}, World O S → List Nat → St O S → Option O × St O S
  setObject : ∀ {O S : Type}, World O S → Option O → Option O → St O S → Int × St O S
  setAttr : ∀ {O S : Type}, World O S → Option O → Option O → St O S → Int × St O S
  setObjectStr : ∀ {O S : Type}, World O S → List Nat → Option O → St O S → Int × St O S
  setString : ∀ {O S : Type}, World O S → List Nat → Option O → St O S → Int × St O S
  clear : ∀ {O S : Type}, World O S → List Nat → Bool → St O S → Option (Int × St O S)
def fns : Fns := ⟨fun W => getAttr_ W, fun W => getAttrString_ W, fun W => getOptional_ W, fun W => getOptionalString_ W, fun W => getObject_ W, fun W => setObject_ W, fun W => setAttr_ W, fun W => setObjectStr_ W, fun W => setString_ W, fun W => clear_ W⟩

/-- A write under a key that is given, for the two functions that take one -/
def SetKey {O S : Type} (W : World O S) (key v : Option O) (s : St O S) (r : Int × St O S) : Prop :=
  (key = none → r = (-1, s)) ∧
  ∀ k, key = some k → (s.dict = none → r = (-1, s.raised s.out ("RuntimeError", cs "no sys module"))) ∧
    ∀ d, s.dict = some d → (v = none → Written (W.pop d k s.out) s r) ∧ ∀ o, v = some o → Written (W.set d k o s.out) s r
/-- The str for a name: interned when there is a value to store -/
def made {O S : Type} (W : World O S) (name : List Nat) (v : Option O) (x : S) : Except Err O × S := match v with | some _ => W.intern name x | none => W.fromString name x
/-- The rest of the state after the line of the verbose mode -/
def noted {O S : Type} (W : World O S) (name : List Nat) (verbose : Bool) (x : S) : S := match verbose with | true => W.cleared name x | false => x
/-- A write under a name, for the two functions that take one -/
def SetName {O S : Type} (W : World O S) (name : List Nat) (v : Option O) (s : St O S) (r : Int × St O S) : Prop :=
  (∀ e x, made W name v s.out = (.error e, x) → r = (-1, s.raised x e)) ∧
  ∀ k x, made W name v s.out = (.ok k, x) → (s.dict = none → r = (-1, s.raised x ("RuntimeError", cs "no sys module"))) ∧
    ∀ d, s.dict = some d → (v = none → Written (W.pop d k x) s r) ∧ ∀ o, v = some o → Written (W.set d k o x) s r
structure Law (F : Fns) : Prop where
  getAttr : ∀ {O S : Type} (W : World O S) name s, let r := F.getAttr W name s
    (W.isStr name = false → r = (none, s.raised s.out ("TypeError", cs "attribute name must be string, not '" ++ W.typeName name ++ cs "'"))) ∧
    (W.isStr name = true → (s.dict = none → r = (none, s.raised s.out ("RuntimeError", cs "no sys module"))) ∧
      ∀ d, s.dict = some d → Search (W.get d name s.out) (fun e x => r = (none, s.raised x e)) (fun x => r = (none, s.raised x ("RuntimeError", cs "lost sys." ++ W.text name))) fun v x => r = (some v, s.now x))
  getAttrString : ∀ {O S : Type} (W : World O S) name s, let r := F.getAttrString W name s
    (s.dict = none → r = (none, s.raised s.out ("RuntimeError", cs "no sys module"))) ∧
    ∀ d, s.dict = some d → SearchString W d name s.out (fun e x => r = (none, s.raised x e)) (fun x => r = (none, s.raised x ("RuntimeError", cs "lost sys." ++ W.decode name))) fun v x => r = (some v, s.now x)
  getOptional : ∀ {O S : Type} (W : World O S) name s, let r := F.getOptional W name s
    (W.isStr name = false → r = (-1, none, s.raised s.out ("TypeError", cs "attribute name must be string, not '" ++ W.typeName name ++ cs "'"))) ∧
    (W.isStr name = true → (s.dict = none → r = (0, none, s)) ∧
      ∀ d, s.dict = some d → Search (W.get d name s.out) (fun e x => r = (-1, none, s.raised x e)) (fun x => r = (0, none, s.now x)) fun v x => r = (1, some v, s.now x))
  getOptionalString : ∀ {O S : Type} (W : World O S) name s, let r := F.getOptionalString W name s
    (s.dict = none → r = (0, none, s)) ∧
    ∀ d, s.dict = some d → SearchString W d name s.out (fun e x => r = (-1, none, s.raised x e)) (fun x => r = (0, none, s.now x)) fun v x => r = (1, some v, s.now x)
  getObject : ∀ {O S : Type} (W : World O S) name s, let r := F.getObject W name s
    (s.dict = none → r = (none, s)) ∧
    ∀ d, s.dict = some d → SearchString W d name s.out (fun e x => r = (none, s.now (W.unraisable (cs "Exception ignored in PySys_GetObject()") e x))) (fun x => r = (none, s.now x)) fun v x => r = (some v, s.now x)
  setObject : ∀ {O S : Type} (W : World O S) key v s, SetKey W key v s (F.setObject W key v s)
  setAttr : ∀ {O S : Type} (W : World O S) key v s, SetKey W key v s (F.setAttr W key v s)
  setObjectStr : ∀ {O S : Type} (W : World O S) name v s, SetName W name v s (F.setObjectStr W name v s)
  setString : ∀ {O S : Type} (W : World O S) name v s, SetName W name v s (F.setString W name v s)
  clear : ∀ {O S : Type} (W : World O S) name verbose s, let r := F.clear W name verbose s
    (∀ e x, W.intern name (noted W name verbose s.out) = (.error e, x) → r = some (-1, s.raised x e)) ∧
    ∀ k x, W.intern name (noted W name verbose s.out) = (.ok k, x) → (s.dict = none → r = none) ∧ ∀ d, s.dict = some d → ∃ q, r = some q ∧ Written (W.set d k W.nothing x) s q

section
variable {O S : Type} (W : World O S)
theorem written (w : Except Err Unit × S) (s : St O S) : Written w s (status w s) := by
  obtain ⟨e | u, x⟩ := w
  · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
  · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl⟩
theorem set_ok (key v : Option O) (s : St O S) : SetKey W key v s (setObject_ W key v s) := by
  obtain ⟨d, e, x⟩ := s
  cases key with
  | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | some k =>
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h
      cases v with
      | none => exact ⟨fun _ => written .., fun _ h => by cases h⟩
      | some o => exact ⟨fun h => by (cases h), fun _ h => by cases h; exact written ..⟩
theorem setStr_ok (name : List Nat) (v : Option O) (s : St O S) : SetName W name v s (setObjectStr_ W name v s) := by
  have h : (if v.isSome then W.intern name s.out else W.fromString name s.out) = made W name v s.out := by cases v <;> rfl
  unfold SetName setObjectStr_
  dsimp only
  rw [h]
  rcases made W name v s.out with ⟨e | k, x⟩
  · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
  · refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h
    have q := (set_ok W (some k) v ⟨s.dict, s.exc, x⟩).2 k rfl
    exact ⟨q.1, q.2⟩
theorem getAttr_eq (d name : O) (e : Option Err) (x : S) (hs : W.isStr name = true) : getAttr_ W name ⟨some d, e, x⟩ = match W.get d name x with
    | (.error er, y) => (none, ⟨some d, some er, y⟩)
    | (.ok none, y) => (none, ⟨some d, some ("RuntimeError", cs "lost sys." ++ W.text name), y⟩)
    | (.ok (some v), y) => (some v, ⟨some d, e, y⟩) := by
  unfold getAttr_ getRef_
  rw [if_neg (by rw [hs]; decide)]
  dsimp only
  generalize W.get d name x = g
  rcases g with ⟨e | _ | v, y⟩ <;> rfl
theorem getAttrString_eq (d : O) (name : List Nat) (e : Option Err) (x : S) : getAttrString_ W name ⟨some d, e, x⟩ = match W.fromString name x with
    | (.error er, y) => (none, ⟨some d, some er, y⟩)
    | (.ok key, x) => match W.get d key x with
      | (.error er, y) => (none, ⟨some d, some er, y⟩)
      | (.ok none, y) => (none, ⟨some d, some ("RuntimeError", cs "lost sys." ++ W.decode name), y⟩)
      | (.ok (some v), y) => (some v, ⟨some d, e, y⟩) := by
  have key : ∀ q : Int × Option O × St O S, getString_ W d name ⟨some d, e, x⟩ = q → getAttrString_ W name ⟨some d, e, x⟩ = if q.1 = 0 then (q.2.1, q.2.2.fail ("RuntimeError", cs "lost sys." ++ W.decode name)) else q.2 := by
    intro q h; rw [← h]; rfl
  rcases h : W.fromString name x with ⟨er | k, z⟩
  · rw [key (-1, none, ⟨some d, some er, z⟩) (by unfold getString_; simp only [h]; rfl)]; rfl
  dsimp only
  rcases g : W.get d k z with ⟨er | _ | v, y⟩
  · rw [key (-1, none, ⟨some d, some er, y⟩) (by unfold getString_; simp only [h, g]; rfl)]; rfl
  · rw [key (0, none, ⟨some d, e, y⟩) (by unfold getString_; simp only [h, g])]; rfl
  · rw [key (1, some v, ⟨some d, e, y⟩) (by unfold getString_; simp only [h, g])]; rfl
theorem law : Law fns where
  getAttr W name s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    cases d with
    | none => exact ⟨fun _ => if_neg (by rw [h]; decide), fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ q => ?_⟩
      cases q; rw [getAttr_eq W d name e x h]
      rcases W.get d name x with ⟨e | _ | v, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  getAttrString W name s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; rw [getAttrString_eq]; unfold SearchString; dsimp only
      rcases W.fromString name x with ⟨e | k, x⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rcases W.get d k x with ⟨e | _ | v, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  getOptional W name s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]; unfold getOptional_ getRef_
    refine ⟨fun h => by rw [if_pos h]; rfl, fun h => ?_⟩
    rw [if_neg (by rw [h]; decide)]
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      rcases W.get d name x with ⟨e | _ | v, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  getOptionalString W name s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]; unfold getOptionalString_ getString_ SearchString
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      rcases W.fromString name x with ⟨e | k, x⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rcases W.get d k x with ⟨e | _ | v, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  getObject W name s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]; unfold getObject_ getString_ SearchString
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d =>
      refine ⟨fun h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      rcases W.fromString name x with ⟨e | k, x⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rcases W.get d k x with ⟨e | _ | v, y⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  setObject W key v s := set_ok W key v s
  setAttr W key v s := set_ok W key v s
  setObjectStr W name v s := setStr_ok W name v s
  setString W name v s := setStr_ok W name v s
  clear W name verbose s := by
    obtain ⟨d, e, x⟩ := s
    dsimp only [fns]; unfold clear_
    have hn : (if verbose then { (⟨d, e, x⟩ : St _ _) with out := W.cleared name x } else ⟨d, e, x⟩) = ⟨d, e, noted W name verbose x⟩ := by cases verbose <;> rfl
    dsimp only
    rw [hn]
    dsimp only
    rcases W.intern name (noted W name verbose x) with ⟨e | k, y⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h
    cases d with
    | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    | some d => exact ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨_, rfl, written ..⟩⟩
end

/-! ### The laws leave one answer -/
section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
theorem written_one {w : Except Err Unit × S} {s : St O S} {a b : Int × St O S} (x : Written w s a) (y : Written w s b) : a = b := by
  obtain ⟨e | u, t⟩ := w
  · exact (x.1 _ _ rfl).trans (y.1 _ _ rfl).symm
  · exact (x.2 _ rfl).trans (y.2 _ rfl).symm
theorem search_one {A : Type} {r : Except Err (Option O) × S} {a b : A} {f : Err → S → A} {g : S → A} {h : O → S → A}
    (x : Search r (fun e x => a = f e x) (fun x => a = g x) fun v x => a = h v x) (y : Search r (fun e x => b = f e x) (fun x => b = g x) fun v x => b = h v x) : a = b := by
  obtain ⟨e | _ | v, t⟩ := r
  · exact (x.1 _ _ rfl).trans (y.1 _ _ rfl).symm
  · exact (x.2.1 _ rfl).trans (y.2.1 _ rfl).symm
  · exact (x.2.2 _ _ rfl).trans (y.2.2 _ _ rfl).symm
theorem searchString_one {A : Type} {d : O} {name : List Nat} {t : S} {a b : A} {f : Err → S → A} {g : S → A} {h : O → S → A}
    (x : SearchString W d name t (fun e x => a = f e x) (fun x => a = g x) fun v x => a = h v x) (y : SearchString W d name t (fun e x => b = f e x) (fun x => b = g x) fun v x => b = h v x) : a = b := by
  rcases c : W.fromString name t with ⟨e | k, u⟩
  · exact (x.1 _ _ c).trans (y.1 _ _ c).symm
  · exact search_one (x.2 _ _ c) (y.2 _ _ c)
theorem setKey_one {key v : Option O} {s : St O S} {a b : Int × St O S} (x : SetKey W key v s a) (y : SetKey W key v s b) : a = b := by
  cases key with
  | none => exact (x.1 rfl).trans (y.1 rfl).symm
  | some k => cases h : s.dict with
    | none => exact ((x.2 k rfl).1 h).trans ((y.2 k rfl).1 h).symm
    | some d => cases v with
      | none => exact written_one (((x.2 k rfl).2 d h).1 rfl) (((y.2 k rfl).2 d h).1 rfl)
      | some o => exact written_one (((x.2 k rfl).2 d h).2 o rfl) (((y.2 k rfl).2 d h).2 o rfl)
theorem setName_one {name : List Nat} {v : Option O} {s : St O S} {a b : Int × St O S} (x : SetName W name v s a) (y : SetName W name v s b) : a = b := by
  unfold SetName at x y
  rcases c : made W name v s.out with ⟨e | k, u⟩
  · exact (x.1 _ _ c).trans (y.1 _ _ c).symm
  · have x := x.2 _ _ c; have y := y.2 _ _ c
    cases h : s.dict with
    | none => exact (x.1 h).trans (y.1 h).symm
    | some d => cases v with
      | none => exact written_one ((x.2 d h).1 rfl) ((y.2 d h).1 rfl)
      | some o => exact written_one ((x.2 d h).2 o rfl) ((y.2 d h).2 o rfl)
include q
theorem getAttr_det (name : O) (s : St O S) : F.getAttr W name s = getAttr_ W name s := by
  have x := q.getAttr W name s; have y := law.getAttr W name s
  cases i : W.isStr name with
  | false => exact (x.1 i).trans (y.1 i).symm
  | true => cases h : s.dict with
    | none => exact ((x.2 i).1 h).trans ((y.2 i).1 h).symm
    | some d => exact search_one ((x.2 i).2 d h) ((y.2 i).2 d h)
theorem getOptional_det (name : O) (s : St O S) : F.getOptional W name s = getOptional_ W name s := by
  have x := q.getOptional W name s; have y := law.getOptional W name s
  cases i : W.isStr name with
  | false => exact (x.1 i).trans (y.1 i).symm
  | true => cases h : s.dict with
    | none => exact ((x.2 i).1 h).trans ((y.2 i).1 h).symm
    | some d => exact search_one ((x.2 i).2 d h) ((y.2 i).2 d h)
theorem getAttrString_det (name : List Nat) (s : St O S) : F.getAttrString W name s = getAttrString_ W name s := by
  have x := q.getAttrString W name s; have y := law.getAttrString W name s
  cases h : s.dict with
  | none => exact (x.1 h).trans (y.1 h).symm
  | some d => exact searchString_one W (x.2 d h) (y.2 d h)
theorem getOptionalString_det (name : List Nat) (s : St O S) : F.getOptionalString W name s = getOptionalString_ W name s := by
  have x := q.getOptionalString W name s; have y := law.getOptionalString W name s
  cases h : s.dict with
  | none => exact (x.1 h).trans (y.1 h).symm
  | some d => exact searchString_one W (x.2 d h) (y.2 d h)
theorem getObject_det (name : List Nat) (s : St O S) : F.getObject W name s = getObject_ W name s := by
  have x := q.getObject W name s; have y := law.getObject W name s
  cases h : s.dict with
  | none => exact (x.1 h).trans (y.1 h).symm
  | some d => exact searchString_one W (x.2 d h) (y.2 d h)
theorem setObject_det (key v : Option O) (s : St O S) : F.setObject W key v s = setObject_ W key v s := setKey_one W (q.setObject W key v s) (set_ok W key v s)
theorem setAttr_det (key v : Option O) (s : St O S) : F.setAttr W key v s = setAttr_ W key v s := setKey_one W (q.setAttr W key v s) (set_ok W key v s)
theorem setObjectStr_det (name : List Nat) (v : Option O) (s : St O S) : F.setObjectStr W name v s = setObjectStr_ W name v s := setName_one W (q.setObjectStr W name v s) (setStr_ok W name v s)
theorem setString_det (name : List Nat) (v : Option O) (s : St O S) : F.setString W name v s = setString_ W name v s := setName_one W (q.setString W name v s) (setStr_ok W name v s)
theorem clear_det (name : List Nat) (verbose : Bool) (s : St O S) : F.clear W name verbose s = clear_ W name verbose s := by
  have x := q.clear W name verbose s; have y := law.clear W name verbose s
  try dsimp only at x y
  rcases c : W.intern name (noted W name verbose s.out) with ⟨e | k, u⟩
  · exact (x.1 _ _ c).trans (y.1 _ _ c).symm
  · have x := x.2 _ _ c; have y := y.2 _ _ c
    cases h : s.dict with
    | none => exact (x.1 h).trans (y.1 h).symm
    | some d =>
      obtain ⟨a, a1, a2⟩ := x.2 d h; obtain ⟨b, b1, b2⟩ := y.2 d h
      exact a1.trans ((congrArg some (written_one a2 b2)).trans b1.symm)
end

/-! ### Wrong functions, in a world where objects are numbers: 5 is no str, the dict is 1, the key 20 is there, 21 is not, and 22 raises; what is called is written down. -/
namespace Wrong
deriving instance DecidableEq for Except
abbrev L := List (T × List Nat)
def W0 : World Nat L where
  isStr n := n ≠ 5
  text _ := cs "name"
  typeName _ := cs "int"
  decode _ := cs "dec"
  fromString b x := (if b = [255] then .error ("UnicodeDecodeError", cs "x") else .ok (20 + b.length), x)
  intern b x := (if b = [255] then .error ("UnicodeDecodeError", cs "x") else .ok (30 + b.length), x ++ [(cs "intern", b)])
  get d k x := (if k = 20 then .ok (some 7) else if k = 22 then .error ("KeyError", cs "k") else .ok none, x)
  pop d k x := (if k = 22 then .error ("KeyError", cs "k") else .ok (), x ++ [(cs "pop", [d, k])])
  set d k v x := (if k = 32 then .error ("KeyError", cs "k") else .ok (), x ++ [(cs "set", [d, k, v])])
  unraisable t e x := x ++ [(t ++ e.2, [])]
  cleared b x := x ++ [(cs "clear", b)]
  nothing := 0
def s0 : St Nat L := ⟨some 1, none, []⟩
def s1 : St Nat L := ⟨none, none, []⟩
def s2 : St Nat L := ⟨some 1, some ("E", []), []⟩
/-- PySys_GetAttr(): a name that is missing gives no error; another text; an exception of the search is the missing name; a dict that is NULL counts as empty -/
theorem getAttr_wrong1 : ¬Law { fns with getAttr := fun W n s => (getOptional_ W n s).2 } := fun q => absurd (getAttr_det q W0 21 s0) (by decide +kernel)
theorem getAttr_wrong2 : ¬Law { fns with getAttr := fun W => getAttr_ { W with text := fun _ => [] } } := fun q => absurd (getAttr_det q W0 21 s0) (by decide +kernel)
theorem getAttr_wrong3 : ¬Law { fns with getAttr := fun W => getAttr_ { W with get := fun d k x => match W.get d k x with | (.error _, x) => (.ok none, x) | r => r } } := fun q => absurd (getAttr_det q W0 22 s0) (by decide +kernel)
theorem getAttr_wrong4 : ¬Law { fns with getAttr := fun W n s => match s.dict with | none => (none, s) | some _ => getAttr_ W n s } := fun q => absurd (getAttr_det q W0 20 s1) (by decide +kernel)
theorem getAttrString_wrong1 : ¬Law { fns with getAttrString := fun W n s => (getOptionalString_ W n s).2 } := fun q => absurd (getAttrString_det q W0 [1] s0) (by decide +kernel)
theorem getAttrString_wrong2 : ¬Law { fns with getAttrString := fun W => getAttrString_ { W with decode := fun _ => [] } } := fun q => absurd (getAttrString_det q W0 [1] s0) (by decide +kernel)
theorem getAttrString_wrong3 : ¬Law { fns with getAttrString := fun W => getObject_ W } := fun q => absurd (getAttrString_det q W0 [1, 2] s0) (by decide +kernel)
/-- PySys_GetOptionalAttr(): a missing name is an error; 0 for a value; 0 for an exception; NULL for the dict is an error -/
theorem getOptional_wrong1 : ¬Law { fns with getOptional := fun W n s => let r := getAttr_ W n s; (if r.1.isSome then 1 else -1, r) } := fun q => absurd (getOptional_det q W0 21 s0) (by decide +kernel)
theorem getOptional_wrong2 : ¬Law { fns with getOptional := fun W n s => let r := getOptional_ W n s; (min r.1 0, r.2) } := fun q => absurd (getOptional_det q W0 20 s0) (by decide +kernel)
theorem getOptional_wrong3 : ¬Law { fns with getOptional := fun W n s => let r := getOptional_ W n s; (max r.1 0, r.2) } := fun q => absurd (getOptional_det q W0 5 s0) (by decide +kernel)
theorem getOptionalString_wrong1 : ¬Law { fns with getOptionalString := fun W n s => let r := getAttrString_ W n s; (if r.1.isSome then 1 else -1, r) } := fun q => absurd (getOptionalString_det q W0 [1] s0) (by decide +kernel)
theorem getOptionalString_wrong2 : ¬Law { fns with getOptionalString := fun W n s => let r := getOptionalString_ W n s; (min r.1 0, r.2) } := fun q => absurd (getOptionalString_det q W0 [] s0) (by decide +kernel)
theorem getOptionalString_wrong3 : ¬Law { fns with getOptionalString := fun W n s => let r := getObject_ W n s; (if r.1.isSome then 1 else 0, r) } := fun q => absurd (getOptionalString_det q W0 [255] s0) (by decide +kernel)
/-- PySys_GetObject(): the exception that was set is lost; one of the search comes out; it is not told; another text -/
theorem getObject_wrong1 : ¬Law { fns with getObject := fun W n s => let r := getObject_ W n s; (r.1, { r.2 with exc := none }) } := fun q => absurd (getObject_det q W0 [] s2) (by decide +kernel)
theorem getObject_wrong2 : ¬Law { fns with getObject := fun W n s => (getOptionalString_ W n s).2 } := fun q => absurd (getObject_det q W0 [255] s0) (by decide +kernel)
theorem getObject_wrong3 : ¬Law { fns with getObject := fun W => getObject_ { W with unraisable := fun _ _ x => x } } := fun q => absurd (getObject_det q W0 [255] s0) (by decide +kernel)
theorem getObject_wrong4 : ¬Law { fns with getObject := fun W => getObject_ { W with unraisable := fun _ => W.unraisable [] } } := fun q => absurd (getObject_det q W0 [255] s0) (by decide +kernel)
/-- The setters: NULL for the value becomes None; NULL for the key is an error with a text; an exception is passed over; the key is not interned -/
theorem setObject_wrong1 : ¬Law { fns with setObject := fun W k v => setObject_ W k (some (v.getD W.nothing)) } := fun q => absurd (setObject_det q W0 (some 20) none s0) (by decide +kernel)
theorem setObject_wrong2 : ¬Law { fns with setObject := fun W k v s => match k with | none => (-1, s.fail noSys) | k => setObject_ W k v s } := fun q => absurd (setObject_det q W0 none none s0) (by decide +kernel)
theorem setObject_wrong3 : ¬Law { fns with setObject := fun W k v s => (0, (setObject_ W k v s).2) } := fun q => absurd (setObject_det q W0 (some 22) none s0) (by decide +kernel)
theorem setAttr_wrong1 : ¬Law { fns with setAttr := fun W k v => setObject_ W k (some (v.getD W.nothing)) } := fun q => absurd (setAttr_det q W0 (some 20) none s0) (by decide +kernel)
theorem setAttr_wrong2 : ¬Law { fns with setAttr := fun W k v s => match k with | none => (-1, s.fail noSys) | k => setObject_ W k v s } := fun q => absurd (setAttr_det q W0 none none s0) (by decide +kernel)
theorem setAttr_wrong3 : ¬Law { fns with setAttr := fun W k v s => (0, (setObject_ W k v s).2) } := fun q => absurd (setAttr_det q W0 (some 22) none s0) (by decide +kernel)
theorem setObjectStr_wrong1 : ¬Law { fns with setObjectStr := fun W => setObjectStr_ { W with intern := W.fromString } } := fun q => absurd (setObjectStr_det q W0 [] (some 3) s0) (by decide +kernel)
theorem setObjectStr_wrong2 : ¬Law { fns with setObjectStr := fun W n v => setObjectStr_ W n (some (v.getD W.nothing)) } := fun q => absurd (setObjectStr_det q W0 [] none s0) (by decide +kernel)
theorem setObjectStr_wrong3 : ¬Law { fns with setObjectStr := fun W n v s => match s.dict with | none => (-1, s) | _ => setObjectStr_ W n v s } := fun q => absurd (setObjectStr_det q W0 [] (some 3) s1) (by decide +kernel)
theorem setString_wrong1 : ¬Law { fns with setString := fun W => setObjectStr_ { W with intern := W.fromString } } := fun q => absurd (setString_det q W0 [] (some 3) s0) (by decide +kernel)
theorem setString_wrong2 : ¬Law { fns with setString := fun W n v => setObjectStr_ W n (some (v.getD W.nothing)) } := fun q => absurd (setString_det q W0 [] none s0) (by decide +kernel)
theorem setString_wrong3 : ¬Law { fns with setString := fun W n v s => match s.dict with | none => (-1, s) | _ => setObjectStr_ W n v s } := fun q => absurd (setString_det q W0 [] (some 3) s1) (by decide +kernel)
/-- _PySys_ClearAttrString(): the attribute is removed; the line is always written; an exception is passed over -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W => clear_ { W with set := fun d k _ => W.pop d k } } := fun q => absurd (clear_det q W0 [] false s0) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W n _ => clear_ W n true } := fun q => absurd (clear_det q W0 [] false s0) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W n v s => (clear_ W n v s).map fun r => (0, r.2) } := fun q => absurd (clear_det q W0 [1, 2] false s0) (by decide +kernel)
end Wrong
end PyLean.CoreLibs.Sya
