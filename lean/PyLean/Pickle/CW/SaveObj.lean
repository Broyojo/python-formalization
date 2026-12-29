import PyLean.Pickle.CW.SaveLaw

/-!
Modules/_pickle.c, CPython 3.15.2: `save`, which chooses how an object is saved, and `save_type`. The functions for each type and the user's hooks are parameters.
-/

namespace PyLean.Pickle.CW
open PyLean

/-- What `save` sees of the type of an object: one of the exact types that it knows, a subclass of `type`, or anything else -/
inductive Kind
  | none | bool | int | float | bytes | str | dict | set | frozenset | list | tuple | bytearray | buffer | type | function | metaclass | other
  deriving DecidableEq, Repr
inductive CArg
  | obj (n : Nat)
  | int (i : Int)
  deriving DecidableEq, Repr
inductive Shape
  | str | tuple | other
  deriving DecidableEq, Repr
structure Parts (ω : Type) where
  boundary : Step ω
  pers : Nat → Nat → W → ω → Except Exc Bool × W × ω
  kind : Nat → Kind
  /-- The function for an exact type: `save_none`, `save_bool`, `save_long`, `save_float`, `save_bytes`, `save_unicode`, `save_dict`, ... -/
  saveAs : Kind → Nat → Step ω
  seen : W → Nat → Bool
  memoGet : Nat → Step ω
  deeper : Step ω
  call : Nat → List CArg → Pub → ω → Except Exc Nat × Pub × ω
  notImplemented : Nat
  typeOf : Nat → Nat
  /-- `copyreg.dispatch_table`, a dict -/
  registered : Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω
  /-- An own `dispatch_table`; a missing key is `none`. -/
  lookup : Nat → Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω
  attr : Nat → String → Pub → ω → Except Exc (Option Nat) × Pub × ω
  shape : Nat → Shape
  saveType : Nat → Step ω
  saveGlobal : Nat → Option Nat → Step ω
  saveReduce : Nat → Nat → Step ω
  /-- The exception with one more note, which is this text -/
  note : Exc → String → Exc
  /-- `%T` -/
  fullName : Nat → String

variable {ω : Type}
def ask {α : Type} (q : Pub → ω → Except Exc α × Pub × ω) (k : α → Step ω) : Step ω := fun w s => match q w.pub s with
  | (.error e, p, s) => (.error e, { w with pub := p }, s)
  | (.ok v, p, s) => k v { w with pub := p } s
def pickling (m : String) : Exc := .py (.named "PicklingError" m)
/-- `reduce:`, :4801-4822 -/
def saveValue (P : Parts ω) (o v : Nat) : Step ω := fun w s => match P.shape v with
  | .str => P.saveGlobal o (some v) w s
  | .other => (.error (P.note (pickling ("__reduce__ must return a string or tuple, not " ++ P.fullName v)) ("when serializing " ++ P.fullName o ++ " object")), w, s)
  | .tuple => match P.saveReduce v o w s with
    | (.error e, w, s) => (.error (P.note e ("when serializing " ++ P.fullName o ++ " object")), w, s)
    | (.ok _, w, s) => (.ok (), w, s)
/-- :4744-4799 -/
def saveByReduce (P : Parts ω) (o : Nat) : Step ω := fun w s =>
  ask (match w.pub.dispatch with | none => P.registered (P.typeOf o) | some t => P.lookup t (P.typeOf o)) (fun f => match f with
    | some f => ask (P.call f [.obj o]) (saveValue P o)
    | none =>
      if P.kind o = .metaclass then P.saveGlobal o none
      else ask (P.attr o "__reduce_ex__") fun f => match f with
        | some f => ask (P.call f [.int w.proto]) (saveValue P o)
        | none => ask (P.attr o "__reduce__") fun f => match f with
          | some f => ask (P.call f []) (saveValue P o)
          | none => fail (pickling ("Can't pickle " ++ P.fullName o ++ " object"))) w s
/-- :4732-4740 -/
def savePlain (P : Parts ω) (o : Nat) : Step ω := fun w s =>
  if P.kind o = .type then P.saveType o w s
  else if P.kind o = .function then P.saveGlobal o none w s
  else saveByReduce P o w s
/-- :4720-4730 -/
def saveOverride (P : Parts ω) (o : Nat) : Step ω := fun w s => match w.redOv with
  | none => savePlain P o w s
  | some h => ask (P.call h [.obj o]) (fun v => if v ≠ P.notImplemented then saveValue P o v else savePlain P o) w s
/-- :4645-4717 -/
def saveBody (P : Parts ω) (o : Nat) : Step ω := fun w s =>
  let k := P.kind o
  if k ∈ [.none, .bool, .int, .float] then P.saveAs k o w s
  else if P.seen w o then P.memoGet o w s
  else if k ∈ [.bytes, .str] then P.saveAs k o w s
  else match P.deeper w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      if k ∈ [.dict, .set, .frozenset, .list, .tuple, .bytearray, .buffer] then P.saveAs k o w s
      else saveOverride P o w s
/-- `save`, :4623-4842 -/
def saveObj (P : Parts ω) (o : Nat) (persSave : Bool) : Step ω := fun w s => match P.boundary w s with
  | (.error e, w, s) => (.error e, w, s)
  | (.ok _, w, s) =>
    if persSave = false then match w.persId with
      | none => saveBody P o w s
      | some h => match P.pers h o w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok true, w, s) => (.ok (), w, s)
        | (.ok false, w, s) => saveBody P o w s
    else saveBody P o w s
/-- `save_singleton_type`, :4168-4181 -/
def saveSingleton (reduce : Nat → Red → Step ω) (o singleton : Nat) : Step ω := reduce o (.typeOf singleton)
/-- `save_type`, :4184-4196. `single` gives the object None for `type(None)`, Ellipsis and NotImplemented for theirs. -/
def saveType (reduce : Nat → Red → Step ω) (global : Nat → Option Nat → Step ω) (noneType none ellType ell niType ni : Nat) (o : Nat) : Step ω :=
  if o = noneType then saveSingleton reduce o none
  else if o = ellType then saveSingleton reduce o ell
  else if o = niType then saveSingleton reduce o ni
  else global o Option.none

/-! ### The laws -/
/-- An answer of user code and what follows: an exception goes on, a value goes to `k`. -/
def Asks {α : Type} (q : Pub → ω → Except Exc α × Pub × ω) (k : α → W → ω → R ω → Prop) (w : W) (s : ω) (z : R ω) : Prop :=
  (∀ e p s', q w.pub s = (.error e, p, s') → z = (.error e, { w with pub := p }, s')) ∧ (∀ v p s', q w.pub s = (.ok v, p, s') → k v { w with pub := p } s' z)
theorem ask_asks {α : Type} {q : Pub → ω → Except Exc α × Pub × ω} {k : α → W → ω → R ω → Prop} {f : α → Step ω} (h : ∀ v w s, k v w s (f v w s)) (w s) : Asks q k w s (ask q f w s) := by
  refine ⟨fun e p s' a => by simp only [ask, a], fun v p s' a => ?_⟩
  simp only [ask, a]; exact h _ _ _
/-- What a reducer answered: a str is the name of a global, a tuple goes to `save_reduce`, anything else is an error. The error, and one of `save_reduce`, gets a note with the type of the object. -/
def ByValue (P : Parts ω) (o v : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  (P.shape v = .str → z = P.saveGlobal o (some v) w s) ∧
  (P.shape v = .other → z = (.error (P.note (.py (.named "PicklingError" ("__reduce__ must return a string or tuple, not " ++ P.fullName v))) ("when serializing " ++ P.fullName o ++ " object")), w, s)) ∧
  (P.shape v = .tuple → z = noted' P ("when serializing " ++ P.fullName o ++ " object") (P.saveReduce v o) w s)
where noted' (P : Parts ω) (n : String) (f : Step ω) (w : W) (s : ω) : R ω := ((f w s).1.mapError fun e => P.note e n, (f w s).2)
/-- The own `dispatch_table` of the pickler, or else that of copyreg, is asked for the type. Its function is called with the object. Without one a class is saved by name, and any other object is asked for `__reduce_ex__`, called with the protocol, and then for `__reduce__`, called without an argument. -/
def ByReduce (P : Parts ω) (o : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  ∀ q, (w.pub.dispatch = none → q = P.registered (P.typeOf o)) → (∀ t, w.pub.dispatch = some t → q = P.lookup t (P.typeOf o)) →
    Asks q (fun f w1 s1 z =>
      (∀ g, f = some g → Asks (P.call g [.obj o]) (ByValue P o) w1 s1 z) ∧
      (f = none → (P.kind o = .metaclass → z = P.saveGlobal o none w1 s1) ∧
        (P.kind o ≠ .metaclass → Asks (P.attr o "__reduce_ex__") (fun f w2 s2 z =>
          (∀ g, f = some g → Asks (P.call g [.int w.proto]) (ByValue P o) w2 s2 z) ∧
          (f = none → Asks (P.attr o "__reduce__") (fun f w3 s3 z =>
            (∀ g, f = some g → Asks (P.call g []) (ByValue P o) w3 s3 z) ∧
            (f = none → z = (.error (.py (.named "PicklingError" ("Can't pickle " ++ P.fullName o ++ " object"))), w3, s3))) w2 s2 z)) w1 s1 z))) w s z
def Plain (P : Parts ω) (o : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  (P.kind o = .type → z = P.saveType o w s) ∧ (P.kind o = .function → z = P.saveGlobal o none w s) ∧ (P.kind o ≠ .type → P.kind o ≠ .function → ByReduce P o w s z)
def Body (P : Parts ω) (o : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  (P.kind o ∈ [.none, .bool, .int, .float] → z = P.saveAs (P.kind o) o w s) ∧
  (P.kind o ∉ [.none, .bool, .int, .float] → (P.seen w o = true → z = P.memoGet o w s) ∧
    (P.seen w o = false → (P.kind o = .bytes ∨ P.kind o = .str → z = P.saveAs (P.kind o) o w s) ∧
      (P.kind o ≠ .bytes → P.kind o ≠ .str → (∀ e w1 s1, P.deeper w s = (.error e, w1, s1) → z = (.error e, w1, s1)) ∧ ∀ w1 s1, P.deeper w s = (.ok (), w1, s1) →
        (P.kind o ∈ [.dict, .set, .frozenset, .list, .tuple, .bytearray, .buffer] → z = P.saveAs (P.kind o) o w1 s1) ∧
        (P.kind o ∉ [.dict, .set, .frozenset, .list, .tuple, .bytearray, .buffer] →
          (w1.redOv = none → Plain P o w1 s1 z) ∧
          ∀ h, w1.redOv = some h → Asks (P.call h [.obj o]) (fun v w2 s2 z => (v = P.notImplemented → Plain P o w2 s2 z) ∧ (v ≠ P.notImplemented → ByValue P o v w2 s2 z)) w1 s1 z))))
abbrev SaveObj := ∀ {ω : Type}, Parts ω → Nat → Bool → Step ω
/-- First a frame may end. Then the hook for persistent ids is asked, unless the object is such an id itself; if it wrote one, that is all. None, bools, ints and floats are saved without a look at the memo. Any other object that is in the memo is fetched from there. bytes and str come before the check of the depth, the other known types after it. For the rest `reducer_override` is asked first; if it answers NotImplemented or is not there, a class or function is saved by name, and every other object by its reducer. -/
def SaveObjLaw (f : SaveObj) : Prop := ∀ (ω : Type) (P : Parts ω) o ps w s,
  (∀ e w1 s1, P.boundary w s = (.error e, w1, s1) → f P o ps w s = (.error e, w1, s1)) ∧ ∀ w1 s1, P.boundary w s = (.ok (), w1, s1) →
    (ps = true ∨ w1.persId = none → Body P o w1 s1 (f P o ps w s)) ∧
    (∀ h, ps = false → w1.persId = some h → (∀ e w2 s2, P.pers h o w1 s1 = (.error e, w2, s2) → f P o ps w s = (.error e, w2, s2)) ∧
      (∀ w2 s2, P.pers h o w1 s1 = (.ok true, w2, s2) → f P o ps w s = (.ok (), w2, s2)) ∧ (∀ w2 s2, P.pers h o w1 s1 = (.ok false, w2, s2) → Body P o w2 s2 (f P o ps w s)))
abbrev SaveType := ∀ {ω : Type}, (Nat → Red → Step ω) → (Nat → Option Nat → Step ω) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Step ω
/-- The types of None, Ellipsis and NotImplemented have no name to import, so they go as `type(None)` and so on. All others go by name. -/
def SaveTypeLaw (f : SaveType) : Prop := ∀ (ω : Type) reduce global tn n te e ti i, [tn, te, ti].Nodup → f (ω := ω) reduce global tn n te e ti i tn = reduce tn (.typeOf n) ∧ f reduce global tn n te e ti i te = reduce te (.typeOf e) ∧
  f reduce global tn n te e ti i ti = reduce ti (.typeOf i) ∧ ∀ o, o ∉ [tn, te, ti] → f reduce global tn n te e ti i o = global o none
abbrev SaveSingleton := ∀ {ω : Type}, (Nat → Red → Step ω) → Nat → Nat → Step ω
/-- The body only builds the tuple `(type, (singleton,))` and calls `save_reduce` with it and the type. -/
def SaveSingletonLaw (f : SaveSingleton) : Prop := ∀ (ω : Type) reduce o x, f (ω := ω) reduce o x = reduce o (.typeOf x)

theorem saveValue_ok (P : Parts ω) (o v w s) : ByValue P o v w s (saveValue P o v w s) := by
  refine ⟨fun h => by simp only [saveValue, h], fun h => by simp only [saveValue, h, pickling], fun h => ?_⟩
  simp only [saveValue, h, ByValue.noted']
  rcases P.saveReduce v o w s with ⟨_ | _, w, s⟩ <;> rfl
theorem saveByReduce_ok (P : Parts ω) (o w s) : ByReduce P o w s (saveByReduce P o w s) := by
  intro q h1 h2
  have hq : q = (match (generalizing := false) w.pub.dispatch with | none => P.registered (P.typeOf o) | some t => P.lookup t (P.typeOf o)) := by
    cases h : w.pub.dispatch with | none => exact h1 h | some t => exact h2 t h
  unfold saveByReduce
  rw [← hq]
  refine ask_asks (fun f w1 s1 => ⟨fun g hg => ?_, fun hn => ⟨fun hk => ?_, fun hk => ?_⟩⟩) w s
  · subst hg; exact ask_asks (saveValue_ok P o) w1 s1
  · subst hn; dsimp only; rw [if_pos hk]
  · subst hn; dsimp only; rw [if_neg hk]
    refine ask_asks (fun f w2 s2 => ⟨fun g hg => ?_, fun hn => ?_⟩) w1 s1
    · subst hg; exact ask_asks (saveValue_ok P o) w2 s2
    · subst hn
      refine ask_asks (fun f w3 s3 => ⟨fun g hg => ?_, fun hn => ?_⟩) w2 s2
      · subst hg; exact ask_asks (saveValue_ok P o) w3 s3
      · subst hn; rfl
theorem savePlain_ok (P : Parts ω) (o w s) : Plain P o w s (savePlain P o w s) :=
  ⟨fun h => by simp only [savePlain, h, if_true], fun h => by simp [savePlain, h], fun h h' => by simp only [savePlain, if_neg h, if_neg h']; exact saveByReduce_ok P o w s⟩
theorem saveBody_ok (P : Parts ω) (o w s) : CW.Body P o w s (saveBody P o w s) := by
  unfold saveBody
  dsimp only
  refine ⟨fun h => by rw [if_pos h], fun h => ?_⟩
  rw [if_neg h]
  refine ⟨fun a => by rw [if_pos a], fun a => ?_⟩
  rw [a, if_neg (by simp)]
  refine ⟨fun b => by rw [if_pos (by simpa using b)], fun b b' => ?_⟩
  rw [if_neg (by simp [b, b'])]
  refine ⟨fun e w1 s1 c => by rw [c], fun w1 s1 c => ?_⟩
  rw [c]; dsimp only
  refine ⟨fun d => by rw [if_pos d], fun d => ?_⟩
  rw [if_neg d]
  refine ⟨fun e => by simp only [saveOverride, e]; exact savePlain_ok P o w1 s1, fun x e => ?_⟩
  simp only [saveOverride, e]
  refine ask_asks (fun v w2 s2 => ⟨fun g => ?_, fun g => ?_⟩) w1 s1
  · rw [if_neg (by simp [g])]; exact savePlain_ok P o w2 s2
  · rw [if_pos g]; exact saveValue_ok P o v w2 s2
theorem saveObj_law : SaveObjLaw @saveObj := by
  intro ω P o ps w s
  refine ⟨fun e w1 s1 h => by simp only [saveObj, h], fun w1 s1 h => ⟨fun c => ?_, fun x c d => ⟨fun e w2 s2 k => ?_, fun w2 s2 k => ?_, fun w2 s2 k => ?_⟩⟩⟩
  · have : saveObj P o ps w s = saveBody P o w1 s1 := by
      simp only [saveObj, h]
      rcases c with c | c
      · simp [c]
      · simp [c]
    rw [this]; exact saveBody_ok P o w1 s1
  · simp only [saveObj, h, c, if_true, d, k]
  · simp only [saveObj, h, c, if_true, d, k]
  · have : saveObj P o ps w s = saveBody P o w2 s2 := by simp only [saveObj, h, c, if_true, d, k]
    rw [this]; exact saveBody_ok P o w2 s2
theorem saveType_law : SaveTypeLaw @saveType := by
  intro ω reduce global tn n te e ti i h
  simp at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by simp [saveType, saveSingleton], by simp [saveType, saveSingleton, Ne.symm h1], by simp [saveType, saveSingleton, Ne.symm h2, Ne.symm h3], fun o ho => ?_⟩
  simp at ho; simp [saveType, ho]
theorem saveSingleton_law : SaveSingletonLaw @saveSingleton := fun _ _ _ _ => rfl
end PyLean.Pickle.CW
