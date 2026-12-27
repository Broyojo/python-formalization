import PyLean.TextLibs.Et.IterLaw
import PyLean.TextLibs.Et.SerLaw

/-! `_namespaces` and `_serialize_xml` together, as `write` calls them, for trees whose names have no namespace: what is written, read back, is the tree. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (tryX_ok)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- The dict `qnames`: the written form of each name in it -/
abbrev Dict := T → Option T
def noNames : Dict := fun _ => none
/-- The world of `_namespaces`: the state is the dict `qnames`; `namespaces` stays the empty dict, a store into it would be an exception here. `elem.iter()` gives the elements in document order (law of iter). -/
def nameW : World (Q Dict) Z := { base _ with
  test := fun m a => match m, a with
    | "_ in _", [.str x, .the "qnames"] => fun s => (.ok (s.1 x).isSome, s)
    | m, a => (base _).test m a
  call := fun m a => match m, a with
    | "{None: None}", [] => fun s => (.ok (.the "qnames"), (noNames, s.2))
    | "{}", [] => give (.list [])
    | "_.iter()", [.node t] => give (.list (t.pre.map .node))
    | "_[:1]", [.str t] => give (.str (t.take 1))
    | "_[_] = _", [.the "qnames", .str x, .str y] => fun s => (.ok .none, (fun z => if z = x then some y else s.1 z, s.2))
    | m, a => (base _).call m a }
/-- The dict with one name more -/
def Dict.add (m : Dict) (x : T) : Dict := if (m x).isSome = true then m else fun z => if z = x then some x else m z
/-- No name begins with `{`, so none has a namespace. -/
def Plain (x : T) : Prop := x.head? ≠ some 123
theorem addNew_run (x : T) (h : Plain x) (m : Dict) (q) : addNew nameW (.the "qnames") (.list []) .none (pure (.str x)) (m, q) = (.ok (), (m.add x, q)) := by
  unfold addNew Dict.add
  have h0 : isIn nameW (.str x) (.the "qnames") (m, q) = (.ok (m x).isSome, (m, q)) := rfl
  refine (bind_ok (s' := (m, q)) (a := Z.str x) rfl).trans ((bind_ok h0).trans ?_)
  cases e : (m x).isSome with
  | true => rw [ite_eq_right (by simp), ite_eq_left rfl]; rfl
  | false =>
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    refine (bind_ok (s' := (m, q)) (a := Z.str x) rfl).trans ?_
    unfold addQname
    refine tryX_ok ?_
    have h1 : isText nameW (.str (x.take 1)) "{" (m, q) = (.ok false, (m, q)) := by
      show (Except.ok (decide (x.take 1 = cs "{")), _) = _
      rw [show decide (x.take 1 = cs "{") = false from decide_eq_false ?_]
      intro e; cases x with
      | nil => simp at e; exact absurd e (by decide)
      | cons a x => rw [show cs "{" = [123] from rfl] at e; simp at e; exact h (by simp [e])
    refine (bind_ok (s' := (m, q)) (a := Z.str (x.take 1)) rfl).trans ((bind_ok h1).trans ?_)
    rw [ite_eq_right Bool.false_ne_true]
    refine (bind_ok (s' := (m, q)) (a := false) rfl).trans ?_
    rw [ite_eq_right Bool.false_ne_true]; rfl
/-- The names of an element itself -/
def N.own (e : N) : List T := e.tag :: e.attrs.map (·.1)
theorem oneElem_run (n : Nat) (e : N) (hn : e.attrs.length < n) (h : ∀ x ∈ e.own, Plain x) (m : Dict) (q) : oneElem nameW n (.the "qnames") (.list []) .none (.node e) (m, q) = (.ok (), (e.own.foldl Dict.add m, q)) := by
  unfold oneElem
  refine (bind_ok (s' := (m, q)) (a := Z.str e.tag) rfl).trans ((bind_ok (s' := (m, q)) (a := false) rfl).trans ?_)
  rw [ite_eq_right Bool.false_ne_true]
  refine (bind_ok (s' := (m, q)) (a := true) rfl).trans ?_
  rw [ite_eq_left rfl]
  refine (bind_ok (addNew_run e.tag (h _ List.mem_cons_self) m q)).trans ?_
  refine (bind_ok (s' := (m.add e.tag, q)) (a := pairsZ e.attrs) rfl).trans ?_
  let f : Unit → Z → Dict → Unit × Dict := fun _ x m => ((), match x with | .tup [.str k, _] => m.add k | _ => m)
  have hl := (over_run (W := nameW) rfl (o := pairsZ e.attrs) (l := e.attrs.map fun x => .tup [.str x.1, .str x.2]) rfl (body := fun (_ : Unit) x => do
    let (key, value) ← nameW.pair x
    let key ← if (← nameW.test "isinstance(_, QName)" [key]) = true then nameW.attr "text" key else pure key
    addNew nameW (.the "qnames") (.list []) .none (pure key)
    if (← nameW.test "isinstance(_, QName)" [value]) = true then addNew nameW (.the "qnames") (.list []) .none (nameW.attr "text" value)) f (fun _ _ => True) (n := n) (b := ()) (c := m.add e.tag) (r := q) (by simpa using hn) trivial (by
      intro x hx b c q _
      obtain ⟨⟨k, v⟩, hk, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, trivial⟩
      refine (bind_ok (s' := (c, q)) (a := (Z.str k, Z.str v)) rfl).trans ((bind_ok (s' := (c, q)) (a := false) rfl).trans ((bind_ok (s' := (c, q)) (a := Z.str k) rfl).trans ?_))
      exact (bind_ok (addNew_run k (h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hk))) c q)).trans rfl)).1
  refine (bind_ok hl).trans ?_
  have hf : ∀ (l : List (T × T)) (c : Dict), ((l.map fun x : T × T => Z.tup [.str x.1, .str x.2]).foldl (fun p x => f p.1 x p.2) ((), c)).2 = (l.map (·.1)).foldl Dict.add c := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih => intro c; exact ih _
  rw [hf]
  refine (bind_ok (s' := (_, q)) (a := Z.str e.text) rfl).trans ((bind_ok (s' := (_, q)) (a := false) rfl).trans ?_)
  rw [ite_eq_right Bool.false_ne_true]; rfl
theorem add_keeps (l : List T) : ∀ (m : Dict), (∀ x y, m x = some y → y = x) → (∀ x y, l.foldl Dict.add m x = some y → y = x) ∧ ∀ x, (x ∈ l ∨ (m x).isSome = true) → l.foldl Dict.add m x = some x := by
  induction l with
  | nil =>
    intro m h; refine ⟨h, ?_⟩
    rintro x (h' | h')
    · cases h'
    · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h'
      rw [List.foldl_nil, e, h x y e]
  | cons a l ih =>
    intro m h
    have h1 : ∀ x y, m.add a x = some y → y = x := by
      intro x y e; unfold Dict.add at e; split at e
      · exact h x y e
      · dsimp only at e; split at e
        · next h' => simp at e; rw [← e, h']
        · exact h x y e
    have h2 := ih (m.add a) h1
    refine ⟨h2.1, fun x hx => h2.2 x ?_⟩
    by_cases hx' : x ∈ l
    · exact .inl hx'
    · right
      have this : x = a ∨ (m x).isSome = true := by
        rcases hx with hx | hx
        · exact .inl ((List.mem_cons.1 hx).resolve_right hx')
        · exact .inr hx
      unfold Dict.add; split
      · next h' =>
        rcases this with rfl | h
        · exact h'
        · exact h
      · dsimp only; split
        · rfl
        · next h => exact this.resolve_left h
mutual
theorem names_pre : ∀ t : N, t.names = t.pre.flatMap N.own
  | .mk a b c d l => by rw [N.names, N.pre, List.flatMap_cons, namess_pre l]; rfl
theorem namess_pre : ∀ l : List N, N.names.namess l = (N.pre.pres l).flatMap N.own
  | [] => rfl
  | x :: r => by rw [N.names.namess, N.pre.pres, List.flatMap_append, names_pre x, namess_pre r]
end
mutual
theorem pre_len : ∀ t : N, t.pre.length ≤ t.big ∧ ∀ e ∈ t.pre, e.attrs.length < t.big
  | .mk a b c d l => by
    have := pres_len l
    rw [N.pre, N.big, List.length_cons]
    refine ⟨by omega, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · simp only [N.attrs]; omega
    · have := this.2 e he; omega
theorem pres_len : ∀ l : List N, (N.pre.pres l).length ≤ N.big.bigs l ∧ ∀ e ∈ N.pre.pres l, e.attrs.length < N.big.bigs l
  | [] => ⟨by simp [N.pre.pres], by simp [N.pre.pres]⟩
  | x :: r => by
    have h1 := pre_len x; have h2 := pres_len r
    rw [N.pre.pres, N.big.bigs, List.length_append]
    refine ⟨by omega, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · have := h1.2 e he; omega
    · have := h2.2 e he; omega
end
theorem namespaces_run (t : N) (n : Nat) (hn : t.big < n) (h : ∀ x ∈ t.names, Plain x) (m : Dict) (q) :
    namespacesOf nameW n (.node t, none) (m, q) = (.ok (.tup [.the "qnames", .list []]), (t.names.foldl Dict.add noNames, q)) := by
  unfold namespacesOf; dsimp only
  have h1 : nameW.call "{None: None}" [] (m, q) = (.ok (.the "qnames"), (noNames, q)) := rfl
  have h2 : nameW.call "{}" [] (noNames, q) = (.ok (.list []), (noNames, q)) := rfl
  have h3 : nameW.truth .none (noNames, q) = (.ok false, (noNames, q)) := rfl
  have h4 : nameW.call "_.iter()" [.node t] (noNames, q) = (.ok (.list (t.pre.map .node)), (noNames, q)) := rfl
  refine (bind_ok h1).trans ((bind_ok h2).trans ((bind_ok h3).trans ?_))
  rw [ite_eq_right Bool.false_ne_true]
  refine (bind_ok h4).trans ?_
  let f : Unit → Z → Dict → Unit × Dict := fun _ x m => ((), match x with | .node e => e.own.foldl Dict.add m | _ => m)
  have hp := pre_len t
  have hl := (over_run (W := nameW) rfl (o := .list (t.pre.map .node)) (l := t.pre.map .node) rfl (body := fun (_ : Unit) e => oneElem nameW n (.the "qnames") (.list []) .none e) f (fun _ _ => True) (n := n) (b := ()) (c := noNames) (r := q) (by have := hp.1; simp only [List.length_map]; omega) trivial (by
      intro x hx b c q _
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ⟨oneElem_run n e (by have := hp.2 e he; omega) (fun x hx => h x (by rw [names_pre]; exact List.mem_flatMap.2 ⟨e, he, hx⟩)) c q, trivial⟩)).1
  refine (bind_ok hl).trans ?_
  have hf : ∀ (l : List N) (c : Dict), ((l.map Z.node).foldl (fun p x => f p.1 x p.2) ((), c)).2 = (l.flatMap N.own).foldl Dict.add c := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih => intro c; rw [List.flatMap_cons, List.foldl_append]; exact ih _
  rw [hf, ← names_pre]; rfl
/-- For any legal tree in which no name begins with `{`, whatever was in the state, and both values of `short_empty_elements`: `_namespaces` without a default namespace gives a dict `qn` and an empty dict of namespaces, and `_serialize_xml` with these two writes a text that, read back, is exactly the tree. -/
def RoundTrip : Prop := ∀ (t : N) (short : Bool) (kw : Z) (m : Dict) (n d : Nat), t.Legal → (∀ x ∈ t.names, Plain x) → t.big ≤ d → t.big < n →
  ∃ (qn : Dict) (s : T), namespacesOf nameW n (.node t, none) (m, []) = (.ok (.tup [.the "qnames", .list []]), (qn, [])) ∧
    serializeXml (serW qn n d) n (.the "write", .node t, .the "qnames", .list [], .bo short, kw) ([], []) = (.ok (), (s, [])) ∧ readXml s = some [t]
theorem roundTrip_proven : RoundTrip := by
  intro t short kw m n d hl hp hd hn
  have hq := (add_keeps t.names noNames (by simp [noNames])).2
  obtain ⟨s, h1, h2⟩ := serLaw_proven t _ short (.list []) kw n d hl (fun x hx => hq x (.inl hx)) rfl hd (by omega)
  exact ⟨_, s, namespaces_run t n hn hp m [], h1, h2⟩
/-- The same for texts with any characters, so also with CR -/
def RoundTripAny : Prop := ∀ (t : N) (qn : Dict) (n d : Nat), Name t.tag → t.kids.length = 0 → t.attrs.length = 0 → (∀ x ∈ t.names, qn x = some x) → t.big ≤ d → t.big ≤ n →
  ∃ s : T, serializeXml (serW qn n d) n (.the "write", .node t, .the "qnames", .list [], .bo true, .none) ([], []) = (.ok (), (s, [])) ∧ readXml s = some [t]
/-- `a CR b` is written with the CR as it is, and a parser reads LF for it. -/
theorem roundTripAny_refuted : ¬RoundTripAny := by
  intro h
  obtain ⟨s, h1, h2⟩ := h (.mk [97] [13] [] [] []) some 1 1 ⟨by simp [N.tag], by decide⟩ rfl rfl (fun _ _ => rfl) (by decide) (by decide)
  rw [ser_run some true 1 1 _ _ _ [] [] rfl (by decide) (by decide) (fun _ _ => rfl)] at h1
  simp only [List.nil_append, Prod.mk.injEq, and_true, true_and] at h1
  subst h1
  have : (readXml (N.ser true (.mk [97] [13] [] [] []))).map (fun l => l.map N.text) = some [[10]] := by decide +kernel
  rw [h2] at this; simp [N.text] at this
end PyLean.TextLibs.Et
