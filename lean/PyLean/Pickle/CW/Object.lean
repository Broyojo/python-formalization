import PyLean.Pickle.CW.Writer
import PyLean.UnicodeObj.CodecsPyModel

/-!
Modules/_pickle.c, CPython 3.15.2: the methods and attributes of a `Pickler` object, and `Pickler.memo`, which is a `PicklerMemoProxy`.
-/

namespace PyLean.Pickle.CW
open PyLean

def longMax : Int := 2 ^ 63 - 1
def longMin : Int := -2 ^ 63
/-! ### `__init__` -/
/-- The `protocol` argument: `None`, an int, or another object, whose `__index__` is asked -/
inductive PArg
  | none
  | int (i : Int)
  | obj (n : Nat)
  deriving DecidableEq, Repr
/-- `PyLong_AsLong` of an int -/
def asLong (i : Int) : Except Exc Int := if longMin ≤ i ∧ i ≤ longMax then .ok i else .error (.py (.overflowError "Python int too large to convert to C long"))
/-- :1191-1203, after the conversion -/
def protoOf (i : Int) : Except Exc Nat :=
  if i < 0 then .ok 5
  else if i > 5 then .error (.py (.valueError "pickle protocol must be <= 5"))
  else .ok i.toNat
def protoSet (w : W) (fix : Bool) : Except Exc Nat → Except Exc Unit × W
  | .error e => (.error e, w)
  | .ok p => (.ok (), { w with proto := p, pub := { w.pub with bin := if p > 0 then 1 else 0 }, fix := fix && decide (p < 3) })
/-- `_Pickler_SetProtocol`, :1183-1207; `index` is `operator.index` of an object that is no int. -/
def setProtocol {ω} (index : Nat → Pub → ω → Except Exc Int × Pub × ω) (a : PArg) (fix : Bool) (w : W) (s : ω) : R ω := match a with
  | .none => let r := protoSet w fix (.ok 5); (r.1, r.2, s)
  | .int i => let r := protoSet w fix (asLong i >>= protoOf); (r.1, r.2, s)
  | .obj n =>
    let (v, p, s) := index n w.pub s
    let r := protoSet { w with pub := p } fix (v >>= asLong >>= protoOf); (r.1, r.2, s)
/-- `_Pickler_SetOutputStream`, :1212-1225; `look` is `PyObject_GetOptionalAttr(file, "write")`. -/
def setStream {ω} (look : Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω) (file : Nat) (w : W) (s : ω) : R ω := match look file w.pub s with
  | (.error e, p, s) => (.error e, { w with pub := p, write := none }, s)
  | (.ok none, p, s) => (.error (.py (.typeError "file must have a 'write' attribute")), { w with pub := p, write := none }, s)
  | (.ok (some f), p, s) => (.ok (), { w with pub := p, write := some f }, s)

/-- The protocol that an int stands for: a negative one is the highest. -/
def Proto (i : Int) (r : Except Exc Nat) : Prop :=
  (i < -2 ^ 63 ∨ 2 ^ 63 ≤ i → r = .error (.py (.overflowError "Python int too large to convert to C long"))) ∧
  (-2 ^ 63 ≤ i → i < 0 → r = .ok 5) ∧ (∀ n : Nat, i = n → n ≤ 5 → r = .ok n) ∧
  (6 ≤ i → i < 2 ^ 63 → r = .error (.py (.valueError "pickle protocol must be <= 5")))
def Took (w : W) (fix : Bool) (r : Except Exc Nat) (u : Except Exc Unit × W) : Prop :=
  (∀ e, r = .error e → u = (.error e, w)) ∧
  (∀ p, r = .ok p → u = (.ok (), { w with proto := p, pub := { w.pub with bin := if p = 0 then 0 else 1 }, fix := if p ≤ 2 then fix else false }))
abbrev SetProto := ∀ {ω : Type}, (Nat → Pub → ω → Except Exc Int × Pub × ω) → PArg → Bool → W → ω → R ω
/-- `None` is 5. Only an object that is no int is asked for `__index__`, once, and its exception goes on. A refused protocol leaves the pickler as it was. -/
def SetProtocolLaw (f : SetProto) : Prop := ∀ (ω : Type) index fix w (s : ω),
  (∃ u, Took w fix (.ok 5) u ∧ f index .none fix w s = (u.1, u.2, s)) ∧
  (∀ i, ∃ r u, Proto i r ∧ Took w fix r u ∧ f index (.int i) fix w s = (u.1, u.2, s)) ∧
  (∀ n i p s', index n w.pub s = (.ok i, p, s') → ∃ r u, Proto i r ∧ Took { w with pub := p } fix r u ∧ f index (.obj n) fix w s = (u.1, u.2, s')) ∧
  (∀ n e p s', index n w.pub s = (.error e, p, s') → f index (.obj n) fix w s = (.error e, { w with pub := p }, s'))
abbrev SetStream := ∀ {ω : Type}, (Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω) → Nat → W → ω → R ω
def SetStreamLaw (f : SetStream) : Prop := ∀ (ω : Type) look file w (s : ω),
  (∀ e p s', look file w.pub s = (.error e, p, s') → f look file w s = (.error e, { w with pub := p, write := none }, s')) ∧
  (∀ p s', look file w.pub s = (.ok none, p, s') → f look file w s = (.error (.py (.typeError "file must have a 'write' attribute")), { w with pub := p, write := none }, s')) ∧
  (∀ m p s', look file w.pub s = (.ok (some m), p, s') → f look file w s = (.ok (), { w with pub := p, write := some m }, s'))

theorem protoSet_took (w fix r) : Took w fix r (protoSet w fix r) := by
  constructor
  · rintro e rfl; rfl
  · rintro p rfl
    simp only [protoSet]
    have a : (if p > 0 then (1 : Int) else 0) = if p = 0 then 0 else 1 := by split <;> split <;> omega
    have b : (fix && decide (p < 3)) = if p ≤ 2 then fix else false := by
      by_cases h : p ≤ 2
      · rw [if_pos h, decide_eq_true (by omega), Bool.and_true]
      · rw [if_neg h, decide_eq_false (by omega), Bool.and_false]
    rw [a, b]
theorem proto_int (i) : Proto i (asLong i >>= protoOf) := by
  unfold Proto asLong protoOf longMin longMax
  refine ⟨fun h => ?_, fun a b => ?_, fun n a b => ?_, fun a b => ?_⟩
  · rw [if_neg (by omega)]; rfl
  · rw [if_pos (by omega)]; show (if i < 0 then _ else _) = _; rw [if_pos b]
  · subst a; rw [if_pos (by omega)]; simp only [bind, Except.bind]; rw [if_neg (by omega), if_neg (by omega)]; rfl
  · rw [if_pos (by omega)]; show (if i < 0 then _ else _) = _; rw [if_neg (by omega), if_pos (by omega)]
theorem setProtocol_law : SetProtocolLaw setProtocol := by
  intro ω index fix w s
  refine ⟨⟨_, protoSet_took w fix _, rfl⟩, fun i => ⟨_, _, proto_int i, protoSet_took w fix _, rfl⟩, fun n i p s' h => ⟨_, _, proto_int i, protoSet_took _ fix _, ?_⟩, fun n e p s' h => ?_⟩
  · simp only [setProtocol, h]; rfl
  · simp only [setProtocol, h]; rfl
theorem setStream_law : SetStreamLaw setStream := by
  intro ω look file w s
  refine ⟨fun e p s' h => ?_, fun p s' h => ?_, fun m p s' h => ?_⟩ <;> simp only [setStream, h]

/-! ### `Pickler.memo` -/

/-- The memos of all picklers, by the address of the pickler. `none` is NULL, which a pickler has before its `__init__`. -/
abbrev Memos := Nat → Option Table
def upd (h : Memos) (p : Nat) (t : Option Table) : Memos := fun q => if q = p then t else h q
/-- A pickler proxy is the pickler it belongs to. -/
structure Proxy where
  pickler : Nat
  deriving DecidableEq, Repr
/-- `Pickler_get_memo`, :5347-5352 with `PicklerMemoProxy_New` -/
def getMemo (self : Nat) : Proxy := ⟨self⟩
/-- `Pickler.clear_memo()`, :4942-4950. It answers None. -/
def clearMemo (h : Memos) (self : Nat) : Memos := match h self with
  | some t => upd h self (some (clearTable t))
  | none => h
/-- `PicklerMemoProxy.clear()`, :5202-5209. It answers None. -/
def proxyClear (h : Memos) (x : Proxy) : Memos := match h x.pickler with
  | some t => upd h x.pickler (some (clearTable t))
  | none => h
/-- A dict `{id: (index, object)}`; an object is its address, and `id()` of it is the same number. -/
abbrev MemoDict := List (Int × (Int × Nat))
/-- `PyDict_SetItem` -/
def dictSet (d : MemoDict) (k : Int) (v : Int × Nat) : MemoDict := if d.any (fun e => e.1 == k) then d.map fun e => if e.1 == k then (k, v) else e else d ++ [(k, v)]
/-- `PicklerMemoProxy.copy()`, :5217-5255 -/
def copyLoop : Slots → MemoDict → MemoDict
  | [], d => d
  | none :: s, d => copyLoop s d
  | some (k, v) :: s, d => copyLoop s (dictSet d k (v, k))
def proxyCopy (t : Table) : MemoDict := copyLoop t.slots []
/-- `PicklerMemoProxy.__reduce__()`, :5262-5281: the type that is called, by its name, and the tuple of arguments -/
def proxyReduce (t : Table) : String × List MemoDict := ("dict", [proxyCopy t])

/-- A value in the dict that is assigned: `None` in place of the pair if it is no tuple of two; in place of the index if that is no int -/
abbrev Val := Option (Option Int × Nat)
inductive MemoArg
  | delete
  | proxy (x : Proxy)
  | dict (values : List Val)
  | other (typeName : String)
  deriving DecidableEq, Repr
/-- `PyLong_AsSsize_t` -/
def asSsize : Option Int → Except Exc Int
  | none => .error (.py (.typeError "an integer is required"))
  | some i => if longMin ≤ i ∧ i ≤ longMax then .ok i else .error (.py (.overflowError "Python int too large to convert to C ssize_t"))
/-- The loop over the dict, :5386-5402 -/
def fromDict (L : Look) : List Val → Table → Except Exc Table
  | [], t => .ok t
  | none :: _, _ => .error (.py (.typeError "'memo' values must be 2-item tuples"))
  | some (i, o) :: l, t => match asSsize i with
    | .error e => .error e
    | .ok i => fromDict L l (setTable L t o i)
/-- `%.200s` -/
def cutName (n : String) : String := String.ofList (UnicodeObj.CodecsPy.cutUtf8 200 n.toList)
/-- `Pickler_set_memo`, :5354-5416 -/
def setMemo (L : Look) (h : Memos) (self : Nat) (a : MemoArg) : Except Exc Unit × Memos := match a with
  | .delete => (.error (.py (.typeError "attribute deletion is not supported")), h)
  | .proxy x => match h x.pickler with
    | some t => (.ok (), upd h self (some (copyTable t)))
    | none => (.error stuck, h)
  | .dict l => match fromDict L l newTable with
    | .error e => (.error e, h)
    | .ok t => (.ok (), upd h self (some t))
  | .other n => (.error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ cutName n))), h)

/-- The memo of one pickler is emptied, all others stay. Without a memo nothing happens. -/
def MemoClearLaw (f : Memos → Nat → Memos) : Prop := ∀ h p, (∀ q, q ≠ p → f h p q = h q) ∧ (h p = none → f h p p = none) ∧
  (∀ t, h p = some t → 8 ≤ t.slots.length → ∃ u, f h p p = some u ∧ Sound u ∧ (∀ k v, ¬Has u k v) ∧ u.used = 0 ∧ u.slots.length = t.slots.length)
/-- A new dict with one item for each object: its `id()`, and the pair of index and object -/
def CopyLaw (f : Table → MemoDict) : Prop := ∀ t, Sound t → (f t).length = t.used ∧ ((f t).map Prod.fst).Nodup ∧ ∀ k i o, (k, (i, o)) ∈ f t ↔ k = o ∧ Has t o i
def ReduceLaw (f : Table → String × List MemoDict) : Prop := ∀ t, Sound t → (f t).1 = "dict" ∧ ∃ d, (f t).2 = [d] ∧ d.length = t.used ∧ (d.map Prod.fst).Nodup ∧ ∀ k i o, (k, (i, o)) ∈ d ↔ k = o ∧ Has t o i
/-- The last index that the values give to an object -/
def LastIs (l : List Val) (o : Nat) (i : Int) : Prop := ∃ a b, l = a ++ some (some i, o) :: b ∧ ∀ j, some (j, o) ∉ b
/-- The error of a value -/
def BadVal (v : Val) (e : Exc) : Prop := (v = none ∧ e = .py (.typeError "'memo' values must be 2-item tuples")) ∨ (∃ o, v = some (none, o) ∧ e = .py (.typeError "an integer is required")) ∨
  ∃ i o, v = some (some i, o) ∧ (i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) ∧ e = .py (.overflowError "Python int too large to convert to C ssize_t")
/-- From a proxy the pickler gets a memo of its own with the same objects. From a dict, whose keys are not looked at, it gets the objects of the values; if one is there twice, the last index counts. The first bad value raises, and then nothing has changed. The name of a wrong type is cut after 200 bytes. -/
def SetMemoLaw (f : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos) : Prop := ∀ L, Good L → ∀ h p,
  f L h p .delete = (.error (.py (.typeError "attribute deletion is not supported")), h) ∧
  (∀ x t, h x.pickler = some t → ∃ u : Table, f L h p (.proxy x) = (.ok (), upd h p (some u)) ∧ u.slots.length = t.slots.length ∧ u.used = t.used ∧ ∀ k v, Has u k v ↔ Has t k v) ∧
  (∀ n, f L h p (.other n) = (.error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ cutName n))), h)) ∧
  (∀ l, (∀ v ∈ l, ∀ e, ¬BadVal v e) → ∃ u, f L h p (.dict l) = (.ok (), upd h p (some u)) ∧ Sound u ∧ ∀ o i, Has u o i ↔ LastIs l o i) ∧
  (∀ a v b e, (∀ v ∈ a, ∀ e, ¬BadVal v e) → BadVal v e → f L h p (.dict (a ++ v :: b)) = (.error e, h))

theorem upd_self (h : Memos) (p t) : upd h p t p = t := if_pos rfl
theorem upd_other (h : Memos) {p q} (t) (c : q ≠ p) : upd h p t q = h q := if_neg c
theorem clearMemo_law : MemoClearLaw clearMemo := by
  intro h p
  refine ⟨fun q c => ?_, fun c => ?_, fun t c k => ?_⟩
  · simp only [clearMemo]
    cases h p with
    | none => rfl
    | some t => exact upd_other h _ c
  · simp only [clearMemo, c]
  · obtain ⟨a, b, d, e⟩ := clear_law t k
    exact ⟨clearTable t, by simp only [clearMemo, c, upd_self], a, b, d, e⟩
theorem proxyClear_law : MemoClearLaw fun h p => proxyClear h (getMemo p) := clearMemo_law
theorem dictSet_new {d : MemoDict} {k : Int} (h : k ∉ d.map Prod.fst) (v) : dictSet d k v = d ++ [(k, v)] := by
  unfold dictSet
  rw [if_neg]
  intro c
  obtain ⟨e, he, hk⟩ := List.any_eq_true.1 c
  exact h (List.mem_map.2 ⟨e, he, by simpa using hk⟩)
theorem copyLoop_eq (s : Slots) (d : MemoDict) (hn : (keysOf s).Nodup) (hd : ∀ k ∈ keysOf s, (k : Int) ∉ d.map Prod.fst) : copyLoop s d = d ++ (entries s).map fun e => ((e.1 : Int), (e.2, e.1)) := by
  induction s generalizing d with
  | nil => simp [copyLoop, entries]
  | cons a s ih =>
    rcases a with _ | ⟨k, v⟩
    · exact ih d hn hd
    · have hn' := List.nodup_cons.1 (show (k :: keysOf s).Nodup from hn)
      have h1 := hd k (.head _)
      rw [copyLoop, dictSet_new h1, ih _ hn'.2]
      · show _ = d ++ ((k, v) :: entries s).map _; simp
      · intro j hj
        rw [List.map_append, List.mem_append]
        rintro (c | c)
        · exact hd j (.tail _ hj) c
        · simp at c; have c := Int.ofNat.inj c; subst c; exact hn'.1 hj
theorem copy_law : CopyLaw proxyCopy := by
  intro t ht
  have e := copyLoop_eq t.slots [] ht.1 (by simp)
  rw [List.nil_append] at e
  unfold proxyCopy; rw [e]
  refine ⟨by rw [List.length_map]; exact ht.2.1.symm, ?_, fun k i o => ?_⟩
  · have : ((entries t.slots).map fun e => ((e.1 : Int), (e.2, e.1))).map Prod.fst = (keysOf t.slots).map Int.ofNat := by simp [keysOf]
    rw [this]; exact ht.1.map (f := Int.ofNat) fun a b c d => c (Int.ofNat.inj d)
  · rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, h, c⟩; cases c; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(o, i), h, rfl⟩
theorem reduce_law : ReduceLaw proxyReduce := fun t ht => ⟨rfl, _, rfl, copy_law t ht⟩
theorem asSsize_bad {i o e} (h : BadVal (some (i, o)) e) : asSsize i = .error e := by
  rcases h with ⟨c, _⟩ | ⟨o, c, rfl⟩ | ⟨j, o, c, d, rfl⟩
  · cases c
  · cases c; rfl
  · cases c; unfold asSsize longMin longMax; dsimp only; rw [if_neg (by omega)]
theorem asSsize_good {i o} (h : ∀ e, ¬BadVal (some (i, o)) e) : ∃ j, i = some j ∧ asSsize i = .ok j := by
  cases i with
  | none => exact absurd (.inr (.inl ⟨o, rfl, rfl⟩)) (h _)
  | some j =>
    refine ⟨j, rfl, ?_⟩
    unfold asSsize longMin longMax; dsimp only
    rw [if_pos]
    false_or_by_contra
    exact h _ (.inr (.inr ⟨j, o, rfl, by omega, rfl⟩))
theorem lastIs_cons (l j o o' i) : LastIs (some (some j, o') :: l) o i ↔ LastIs l o i ∨ ((∀ x, some (x, o) ∉ l) ∧ o = o' ∧ i = j) := by
  constructor
  · rintro ⟨a, b, h, k⟩
    cases a with
    | nil => cases h; exact .inr ⟨k, rfl, rfl⟩
    | cons x a => cases h; exact .inl ⟨a, b, rfl, k⟩
  · rintro (⟨a, b, rfl, k⟩ | ⟨k, rfl, rfl⟩)
    · exact ⟨_ :: a, b, rfl, k⟩
    · exact ⟨[], l, rfl, k⟩
theorem lastIs_mem {l o i} (h : LastIs l o i) : ∃ x, some (x, o) ∈ l := by obtain ⟨a, b, rfl, _⟩ := h; exact ⟨_, List.mem_append_right _ (.head _)⟩
theorem mem_lastIs {l : List Val} {o} (hg : ∀ v ∈ l, ∀ e, ¬BadVal v e) (h : ∃ x, some (x, o) ∈ l) : ∃ i, LastIs l o i := by
  induction l with
  | nil => obtain ⟨_, h⟩ := h; cases h
  | cons v l ih =>
    have hg' := fun v hv => hg v (.tail _ hv)
    by_cases c : ∃ x, some (x, o) ∈ l
    · obtain ⟨i, a, b, rfl, k⟩ := ih hg' c; exact ⟨i, v :: a, b, rfl, k⟩
    · obtain ⟨x, h⟩ := h
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨j, rfl, _⟩ := asSsize_good (hg _ (.head _)); exact ⟨j, [], l, rfl, fun y hy => c ⟨y, hy⟩⟩
      · exact absurd ⟨x, h⟩ c
theorem fromDict_good (L : Look) (hL : Good L) (l : List Val) (hg : ∀ v ∈ l, ∀ e, ¬BadVal v e) (t : Table) (ht : Sound t) :
    ∃ u, fromDict L l t = .ok u ∧ Sound u ∧ ∀ o i, Has u o i ↔ LastIs l o i ∨ ((∀ x, some (x, o) ∉ l) ∧ Has t o i) := by
  induction l generalizing t with
  | nil => exact ⟨t, rfl, ht, fun o i => by simp [LastIs]⟩
  | cons v l ih =>
    have hg' := fun v hv => hg v (.tail _ hv)
    rcases v with _ | ⟨j, o'⟩
    · exact absurd (.inl ⟨rfl, rfl⟩) (hg _ (.head _) _)
    · obtain ⟨j, rfl, hj⟩ := asSsize_good (hg _ (.head _))
      obtain ⟨s1, s2, -⟩ := set_law L hL t ht o' j
      obtain ⟨u, a, b, c⟩ := ih hg' _ s1
      refine ⟨u, by simp only [fromDict, hj]; exact a, b, fun o i => ?_⟩
      rw [c, lastIs_cons, s2, or_assoc]
      refine or_congr .rfl ⟨?_, ?_⟩
      · rintro ⟨x, y | y⟩
        · exact .inl ⟨x, y⟩
        · exact .inr ⟨fun z hz => (List.mem_cons.1 hz).elim (fun h => y.1 (by cases h; rfl)) (x z), y.2⟩
      · rintro (⟨x, y⟩ | ⟨x, y⟩)
        · exact ⟨x, .inl y⟩
        · exact ⟨fun z hz => x z (.tail _ hz), .inr ⟨fun h => x (some j) (by subst h; exact .head _), y⟩⟩
theorem fromDict_bad (L : Look) (a v b e) (hg : ∀ v ∈ a, ∀ e, ¬BadVal v e) (hv : BadVal v e) (t : Table) : fromDict L (a ++ v :: b) t = .error e := by
  induction a generalizing t with
  | nil =>
    rcases v with _ | ⟨j, o⟩
    · rcases hv with ⟨_, rfl⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · rfl
      · cases h
      · cases h
    · simp only [List.nil_append, fromDict, asSsize_bad hv]
  | cons x a ih =>
    rcases x with _ | ⟨j, o⟩
    · exact absurd (.inl ⟨rfl, rfl⟩) (hg _ (.head _) _)
    · obtain ⟨j, rfl, hj⟩ := asSsize_good (hg _ (.head _))
      simp only [List.cons_append, fromDict, hj]; exact ih (fun v hv => hg v (.tail _ hv)) _
theorem setMemo_law : SetMemoLaw setMemo := by
  intro L hL h p
  refine ⟨rfl, fun x t ht => ⟨copyTable t, by simp only [setMemo, ht], rfl, rfl, fun _ _ => .rfl⟩, fun _ => rfl, fun l hl => ?_, fun a v b e ha hv => by simp only [setMemo, fromDict_bad L a v b e ha hv]⟩
  obtain ⟨u, a, b, c⟩ := fromDict_good L hL l hl newTable new_sound
  refine ⟨u, by simp only [setMemo, a], b, fun o i => (c o i).trans ⟨?_, .inl⟩⟩
  rintro (h | ⟨-, h⟩)
  · exact h
  · have : (o, i) ∈ entries newTable.slots := h
    simp [newTable, entries] at this
/-- `p.memo = q.memo.copy()` gives `p` the objects of `q` with their indices, as `p.memo = q.memo` does. -/
theorem copy_back (L : Look) (hL : Good L) (h : Memos) (p : Nat) (t : Table) (ht : Sound t) (hv : ∀ k v, Has t k v → -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    ∃ u, setMemo L h p (.dict ((proxyCopy t).map fun e => some (some e.2.1, e.2.2))) = (.ok (), upd h p (some u)) ∧ ∀ k v, Has u k v ↔ Has t k v := by
  obtain ⟨-, -, -, g, -⟩ := setMemo_law L hL h p
  obtain ⟨-, -, c⟩ := copy_law t ht
  have hmem : ∀ k v, some (some v, k) ∈ (proxyCopy t).map (fun e => some (some e.2.1, e.2.2)) ↔ Has t k v := by
    intro k v; rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, b, o⟩, m, q⟩; cases q; exact ((c _ _ _).1 m).2
    · intro m; exact ⟨(k, (v, k)), (c _ _ _).2 ⟨rfl, m⟩, rfl⟩
  have hgood : ∀ v ∈ (proxyCopy t).map (fun e => some (some e.2.1, e.2.2)), ∀ e, ¬BadVal v e := by
    intro v m e
    obtain ⟨⟨a, b, o⟩, m', rfl⟩ := List.mem_map.1 m
    rintro (⟨q, _⟩ | ⟨_, q, _⟩ | ⟨i, o', q, r, _⟩)
    · cases q
    · cases q
    · cases q; have := hv _ _ ((hmem _ _).1 m); omega
  obtain ⟨u, a, -, b⟩ := g _ hgood
  refine ⟨u, a, fun k v => (b k v).trans ⟨?_, fun m => ?_⟩⟩
  · rintro ⟨x, y, q, _⟩; exact (hmem k v).1 (q ▸ List.mem_append_right _ (.head _))
  · obtain ⟨i, hi⟩ := mem_lastIs hgood ⟨_, (hmem k v).2 m⟩
    have : Has t k i := by obtain ⟨x, y, q, _⟩ := hi; exact (hmem k i).1 (q ▸ List.mem_append_right _ (.head _))
    rw [one_value ht.1 m this]; exact hi

/-! ### Attributes -/

/-- The name of an attribute; `other` is an object that is no str. -/
inductive Name
  | str (s : String)
  | other (n : Nat)
  deriving DecidableEq, Repr
/-- `Pickler_getattr`, :5418-5430; `generic` is `PyObject_GenericGetAttr`. -/
def getattr {ω} (generic : Name → W → ω → Except Exc Nat × Pub × ω) (w : W) (n : Name) (s : ω) : Except Exc Nat × Pub × ω :=
  if n = .str "persistent_id" then match w.pub.idAttr with
    | some v => (.ok v, w.pub, s)
    | none => generic n w s
  else generic n w s
/-- `Pickler_setattr`, :5432-5445; no value is a deletion. -/
def setattr {ω} (generic : Name → Option Nat → W → ω → R ω) (w : W) (n : Name) (v : Option Nat) (s : ω) : R ω :=
  if n = .str "persistent_id" then (.ok (), { w with pub := { w.pub with idAttr := v } }, s)
  else generic n v w s
/-- `persistent_id()` of the type, :4843-4847: it answers None and looks at nothing. An answer is an object or None. -/
def persistentId (_self _obj : Nat) : Option Nat := none
/-- What decides about `tp_getattro`: for each class in the MRO of the pickler's type, before `Pickler` and behind it, whether it defines `__getattribute__` and whether it defines `__getattr__` (`object`, the last one, defines the first). -/
structure Classes where
  before : List (Bool × Bool)
  behind : List (Bool × Bool)
/-- `Py_TYPE(self)->tp_getattro == Pickler_getattr`. `update_one_slot`, Objects/typeobject.c, looks each of the two names up in the whole MRO: `__getattribute__` is found in `Pickler` unless a class before it has one, `__getattr__` in any class. If something other than the method of `Pickler` is found, the type gets a slot function of its own. -/
def sameSlot (c : Classes) : Bool := (c.before.all fun d => !d.1 && !d.2) && c.behind.all fun d => !d.2
/-- `pickler_get_optional_attr`, :4853-4866. `generic` is `_PyObject_GenericGetAttrWithDict` of the pickler with the name, a dict (`none` is NULL) and `suppress`; `full` is `getattr()`. What they do to the pickler is a part of the state. -/
def optionalAttr {ω} (cls : Classes) (generic : String → Option Nat → Bool → ω → Except Exc (Option Nat) × ω) (full : String → ω → Except Exc Nat × ω) (isAttributeError : Exc → Bool) (name : String) (s : ω) : Except Exc (Option Nat) × ω :=
  if sameSlot cls then generic name none true s
  else match full name s with
    | (.ok v, s) => (.ok (some v), s)
    | (.error e, s) => (if isAttributeError e then .ok none else .error e, s)
abbrev GetAttr := ∀ {ω : Type}, (Name → W → ω → Except Exc Nat × Pub × ω) → W → Name → ω → Except Exc Nat × Pub × ω
abbrev SetAttr := ∀ {ω : Type}, (Name → Option Nat → W → ω → R ω) → W → Name → Option Nat → ω → R ω
/-- An assigned `persistent_id` is the answer, and nothing else is asked. All else goes the generic way. -/
def GetAttrLaw (f : GetAttr) : Prop := ∀ (ω : Type) generic w (s : ω), (∀ v, w.pub.idAttr = some v → f generic w (.str "persistent_id") s = (.ok v, w.pub, s)) ∧
  ∀ n, (n = .str "persistent_id" → w.pub.idAttr = none) → f generic w n s = generic n w s
/-- `persistent_id` is kept in the pickler, also without a `__dict__`. Its deletion never raises, also if there is none. All else goes the generic way. -/
def SetAttrLaw (f : SetAttr) : Prop := ∀ (ω : Type) generic w v (s : ω), f generic w (.str "persistent_id") v s = (.ok (), { w with pub := { w.pub with idAttr := v } }, s) ∧
  ∀ n, n ≠ .str "persistent_id" → f generic w n v s = generic n v w s
def PersistentIdLaw (f : Nat → Nat → Option Nat) : Prop := ∀ self obj, f self obj = none
abbrev OptAttr := ∀ {ω : Type}, Classes → (String → Option Nat → Bool → ω → Except Exc (Option Nat) × ω) → (String → ω → Except Exc Nat × ω) → (Exc → Bool) → String → ω → Except Exc (Option Nat) × ω
/-- If no class before `Pickler` defines `__getattribute__` and no class of the whole MRO defines `__getattr__`, the generic lookup is asked, without the instance's dict and with `suppress`, so that a missing attribute is no exception. Else `getattr()` is asked, and only its AttributeError is no exception. -/
def OptionalAttrLaw (f : OptAttr) : Prop := ∀ (ω : Type) cls generic full isAE name (s : ω),
  ((∀ d ∈ cls.before, d.1 = false) → (∀ d ∈ cls.before ++ cls.behind, d.2 = false) → f cls generic full isAE name s = generic name none true s) ∧
  (((∃ d ∈ cls.before, d.1 = true) ∨ ∃ d ∈ cls.before ++ cls.behind, d.2 = true) →
  (∀ v s', full name s = (.ok v, s') → f cls generic full isAE name s = (.ok (some v), s')) ∧
  (∀ e s', full name s = (.error e, s') → f cls generic full isAE name s = (if isAE e = true then .ok none else .error e, s')))
theorem getattr_law : GetAttrLaw getattr := by
  intro ω generic w s
  refine ⟨fun v h => by simp [getattr, h], fun n h => ?_⟩
  unfold getattr; dsimp only
  split
  · rename_i c; rw [h c]
  · rfl
theorem setattr_law : SetAttrLaw setattr := fun ω generic w v s => ⟨if_pos rfl, fun n h => if_neg h⟩
theorem persistentId_law : PersistentIdLaw persistentId := fun _ _ => rfl
theorem optionalAttr_law : OptionalAttrLaw optionalAttr := by
  intro ω cls generic full isAE name s
  refine ⟨fun h g => ?_, fun c => ?_⟩
  · have : sameSlot cls = true := by
      simp only [sameSlot, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun d hd => by simp [h d hd, g d (List.mem_append_left _ hd)], fun d hd => by simp [g d (List.mem_append_right _ hd)]⟩
    simp [optionalAttr, this]
  · have : sameSlot cls = false := by
      rw [← Bool.not_eq_true]; intro k
      simp only [sameSlot, Bool.and_eq_true, List.all_eq_true] at k
      rcases c with ⟨d, hd, c⟩ | ⟨d, hd, c⟩
      · have := k.1 d hd; simp [c] at this
      · rcases List.mem_append.1 hd with hd | hd
        · have := k.1 d hd; simp [c] at this
        · have := k.2 d hd; simp [c] at this
    exact ⟨fun v s' h => by simp [optionalAttr, this, h], fun v s' h => by simp [optionalAttr, this, h]⟩
end PyLean.Pickle.CW
