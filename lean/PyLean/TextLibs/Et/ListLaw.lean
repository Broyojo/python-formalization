import PyLean.TextLibs.Et.LawBase

/-! An element is the list of its children. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (tryX_ok do_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The place that the index `i` names in a list of `n`: from the end for a negative one -/
def place (n : Nat) (i : Int) : Option Nat := if 0 ≤ i then (if i < n then some i.toNat else none) else if 0 ≤ i + n then some (i + n).toNat else none
/-- The place before which `insert(i, x)` puts: cut to the ends of the list -/
def before_ (n : Nat) (i : Int) : Nat := if 0 ≤ i then min i.toNat n else (i + n).toNat
/-- The world of the methods of `Element` on a list of children. Elements are numbers, `.int`; every other object is none. `_children` is a list with the steps of a Python list. `_assert_is_element` runs its own body. -/
def listW0 : World (Q (List Nat)) Z := { base _ with
  attr := fun m o => match m, o with
    | "_children", .self => give (.the "kids")
    | "__name__", .the "type" => give (.str (cs "T"))
    | m, _ => no m
  setattr := fun m o v => match m, o, v with
    | "__cause__", .exc _ _, .none => give ()
    | m, _, _ => no m
  num := fun m a => match m, a with
    | "len(_)", [.the "kids"] => fun s => (.ok s.1.length, s)
    | m, _ => no m
  repr := fun _ => give (cs "R")
  test := fun m a => match m, a with
    | "isinstance(_, _Element_Py)", [.int _] | "iselement(_)", [.int _] => give true
    | "isinstance(_, _Element_Py)", [_] | "iselement(_)", [_] | "isinstance(_, slice)", [_] | "isinstance(_, type)", [_] => give false
    | m, _ => no m
  call := fun m a => match m, a with
    | "type(_)", [_] => give (.the "type")
    | "_ % _", [.str a, .str b] => give (.str (a ++ b))
    | "_[_]", [.the "kids", .int i] => fun s => match place s.1.length i with | some j => (.ok (.int (s.1.getD j 0)), s) | none => no "IndexError" s
    | "_[_] = _", [.the "kids", .int i, .int x] => fun s => match place s.1.length i with | some j => (.ok .none, (s.1.set j x.toNat, s.2)) | none => no "IndexError" s
    | "del _[_]", [.the "kids", .int i] => fun s => match place s.1.length i with | some j => (.ok .none, (s.1.eraseIdx j, s.2)) | none => no "IndexError" s
    | "_.append(_)", [.the "kids", .int x] => fun s => (.ok .none, (s.1 ++ [x.toNat], s.2))
    | "_.insert(_, _)", [.the "kids", .int i, .int x] => fun s => (.ok .none, (s.1.insertIdx (before_ s.1.length i) x.toNat, s.2))
    | "_.remove(_)", [.the "kids", .int x] => fun s => if x.toNat ∈ s.1 then (.ok .none, (s.1.erase x.toNat, s.2)) else no "ValueError" s
    | "_.remove(_)", [.the "kids", _] => no "ValueError"
    | m, a => (base _).call m a }
def listW : World (Q (List Nat)) Z := { listW0 with
  call := fun m a => match m, a with
    | "_._assert_is_element(_)", [o, x] => do assertElem listW0 (o, x); return .none
    | m, a => listW0.call m a }
/-- The run ends with an exception of the class `c`, and the children are `l'`. -/
def Fails {α : Type} (r : Except Z α × Q (List Nat)) (c : String) (l' : List Nat) : Prop := ∃ a, r = (.error (.exc c a), (l', []))
/-- For any children `l`, any element `x`, any index `i` and any object `z` that is no element: `len` is that of `l`; `e[i]`, `e[i] = x` and `del e[i]` do what the list does at the place that `i` names, or raise IndexError and change nothing; `append(x)`, `insert(i, x)` and `remove(x)` do what the list does, and `remove` of one that is not there raises ValueError and changes nothing; `extend` puts all elements at the end in their order, and when it comes to an object that is none, those before it stay added and TypeError is raised. `append`, `insert` and `e[i] = z` of an object that is no element raise TypeError and change nothing. -/
def ListLaw : Prop := ∀ (l : List Nat) (x : Nat) (i : Int) (z : Z) (n : Nat), (∀ y, z ≠ .int y) →
  elemLen listW .self (l, []) = (.ok (.int l.length), (l, [])) ∧
  (match place l.length i with
    | some j => j < l.length ∧ elemGetItem listW (.self, .int i) (l, []) = (.ok (.int (l.getD j 0)), (l, [])) ∧ elemSetItem listW n (.self, .int i, .int x) (l, []) = (.ok (), (l.set j x, [])) ∧ elemDelItem listW (.self, .int i) (l, []) = (.ok (), (l.eraseIdx j, []))
    | none => Fails (elemGetItem listW (.self, .int i) (l, [])) "IndexError" l ∧ Fails (elemSetItem listW n (.self, .int i, .int x) (l, [])) "IndexError" l ∧ Fails (elemDelItem listW (.self, .int i) (l, [])) "IndexError" l) ∧
  elemAppend listW (.self, .int x) (l, []) = (.ok (), (l ++ [x], [])) ∧
  elemInsert listW (.self, .int i, .int x) (l, []) = (.ok (), (l.insertIdx (before_ l.length i) x, [])) ∧
  (if x ∈ l then elemRemove listW (.self, .int x) (l, []) = (.ok (), (l.erase x, [])) else Fails (elemRemove listW (.self, .int x) (l, [])) "ValueError" l) ∧
  (∀ (r : List Nat) (more : List Z), (r.length < n → elemExtend listW n (.self, .list (r.map fun y : Nat => Z.int y)) (l, []) = (.ok (), (l ++ r, []))) ∧
    (r.length < n → ∃ q, (elemExtend listW n (.self, .list ((r.map fun y : Nat => Z.int y) ++ z :: more)) (l, [])) = (.error (.exc "TypeError" [.str (cs "expected an Element, not %s" ++ cs "T")]), (l ++ r, q)))) ∧
  Fails (elemAppend listW (.self, z) (l, [])) "TypeError" l ∧ Fails (elemInsert listW (.self, .int i, z) (l, [])) "TypeError" l ∧ Fails (elemSetItem listW n (.self, .int i, z) (l, [])) "TypeError" l
theorem assert_no {z : Z} (h : ∀ y, z ≠ .int y) (s : Q (List Nat)) : listW.call "_._assert_is_element(_)" [.self, z] s = (.error (.exc "TypeError" [.str (cs "expected an Element, not %s" ++ cs "T")]), s) := by
  cases z <;> first | rfl | exact absurd rfl (h _)
theorem extend_run (rest : List Z) (n : Nat) : ∀ (r : List Nat) (l : List Nat),
    forX listW (fun (_ : Unit) x => elemAppend listW (.self, x)) .it (r.length + n) () (l, [(r.map fun y : Nat => Z.int y) ++ rest]) = forX listW (fun (_ : Unit) x => elemAppend listW (.self, x)) .it n () (l ++ r, [rest])
  | [], l => by rw [List.append_nil, List.length_nil, Nat.zero_add]; rfl
  | y :: r, l => by
    have ih := extend_run rest n r (l ++ [y])
    rw [List.append_assoc, List.singleton_append] at ih
    rw [← ih, show (y :: r).length + n = r.length + n + 1 by simp only [List.length_cons]; omega]
    unfold forX; rw [whileX.eq_2]
    exact bind_ok (a := Sum.inl ()) (s' := (l ++ [y], [(r.map fun y : Nat => Z.int y) ++ rest])) rfl
theorem listLaw_proven : ListLaw := by
  intro l x i z n hz
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : listW.call "_[_]" [.the "kids", .int i] (l, []) = (match place l.length i with | some j => (.ok (.int (l.getD j 0)), (l, [])) | none => (.error (.exc "IndexError" []), (l, []))) := rfl
    have h2 : listW.call "_[_] = _" [.the "kids", .int i, .int x] (l, []) = (match place l.length i with | some j => (.ok .none, (l.set j x, [])) | none => (.error (.exc "IndexError" []), (l, []))) := rfl
    have h3 : listW.call "del _[_]" [.the "kids", .int i] (l, []) = (match place l.length i with | some j => (.ok .none, (l.eraseIdx j, [])) | none => (.error (.exc "IndexError" []), (l, []))) := rfl
    have hs : elemSetItem listW n (.self, .int i, .int x) (l, []) = do_ listW "_[_] = _" [.the "kids", .int i, .int x] (l, []) := rfl
    have hd : elemDelItem listW (.self, .int i) (l, []) = do_ listW "del _[_]" [.the "kids", .int i] (l, []) := rfl
    have hg : elemGetItem listW (.self, .int i) (l, []) = listW.call "_[_]" [.the "kids", .int i] (l, []) := rfl
    rw [hg, hs, hd]
    cases h : place l.length i with
    | none =>
      rw [h] at h1 h2 h3
      refine ⟨⟨_, h1⟩, ⟨[], ?_⟩, ⟨[], ?_⟩⟩
      · unfold do_; rw [bind_run, h2]
      · unfold do_; rw [bind_run, h3]
    | some j =>
      rw [h] at h1 h2 h3
      refine ⟨?_, h1, do_run h2, do_run h3⟩
      unfold place at h; split at h <;> split at h <;> simp at h <;> omega
  · by_cases h : x ∈ l
    · rw [ite_eq_left h]
      have h1 : listW.call "_.remove(_)" [.the "kids", .int x] (l, []) = (.ok .none, (l.erase x, [])) := by
        show (if x ∈ l then _ else _) = _; rw [ite_eq_left h]; rfl
      unfold elemRemove; refine tryX_ok ?_
      exact (bind_ok (a := Z.the "kids") (s' := (l, [])) rfl).trans (do_run h1)
    · rw [ite_eq_right h]
      have h1 : listW.call "_.remove(_)" [.the "kids", .int x] (l, []) = (.error (.exc "ValueError" []), (l, [])) := by
        show (if x ∈ l then _ else _) = _; rw [ite_eq_right h]; rfl
      have h2 : (do do_ listW "_.remove(_)" [← listW.attr "_children" .self, .int x] : M (Q (List Nat)) Z Unit) (l, []) = (.error (.exc "ValueError" []), (l, [])) := by
        refine (bind_ok (a := Z.the "kids") (s' := (l, [])) rfl).trans ?_
        unfold do_; rw [bind_run, h1]
      unfold elemRemove; dsimp only; unfold tryX; rw [h2]
      exact ⟨_, rfl⟩
  · intro r more
    refine ⟨fun h => ?_, fun h => ⟨[more], ?_⟩⟩ <;> obtain ⟨m, rfl⟩ : ∃ m, n = r.length + (m + 1) := ⟨n - r.length - 1, by omega⟩
    · have := extend_run [] (m + 1) r l; rw [List.append_nil] at this; exact this.trans rfl
    · refine (extend_run (z :: more) (m + 1) r l).trans ?_
      have h' : elemAppend listW (.self, z) (l ++ r, [more]) = (.error (.exc "TypeError" [.str (cs "expected an Element, not %s" ++ cs "T")]), (l ++ r, [more])) := by
        unfold elemAppend do_; simp only [bind_run]; rw [assert_no hz]
      have h0 : listW.next .it (l ++ r, [z :: more]) = (.ok (some z), (l ++ r, [more])) := rfl
      unfold forX; rw [whileX.eq_2]; simp only [bind_run, h0, h']
  · refine ⟨[.str (cs "expected an Element, not %s" ++ cs "T")], ?_⟩; unfold elemAppend do_; simp only [bind_run]; rw [assert_no hz]
  · refine ⟨[.str (cs "expected an Element, not %s" ++ cs "T")], ?_⟩; unfold elemInsert do_; simp only [bind_run]; rw [assert_no hz]
  · refine ⟨[.str (cs "expected an Element, not %s" ++ cs "T")], ?_⟩; unfold elemSetItem
    refine (bind_ok (a := false) (s' := (l, [])) rfl).trans ?_
    rw [ite_eq_right Bool.false_ne_true]; unfold do_; simp only [bind_run]; rw [assert_no hz]
end PyLean.TextLibs.Et
