import PyLean.TextLibs.Rt.Time
import PyLean.TextLibs.Et.C14n

/-! `C14NWriterTarget._qname` on actual values. The stacks are objects with a list of frames, a frame is the list of its (uri, prefix). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The world of values with tests that see the objects, and another unpacking of two -/
def vY (l : Tbl) (te : String → List V → Mv Bool) (g : List (String × V)) (nu : String → List V → Mv Int) (at_ : String → V → Mv V) (pa : V → Mv (V × V)) : World St V := { vX l (fun _ _ => none) g nu at_ with test := te, pair := pa }
section
variable (l : Tbl) (te : String → List V → Mv Bool) (pa : V → Mv (V × V)) (g : List (String × V)) (nu : String → List V → Mv Int) (at_ : String → V → Mv V)
@[rrun] theorem y_call (n : String) (a : List V) : (vY l te g nu at_ pa).call n a = (l n a).getD unmodelled := rfl
@[rrun] theorem y_test (n : String) (a : List V) : (vY l te g nu at_ pa).test n a = te n a := rfl
@[rrun] theorem y_attr : (vY l te g nu at_ pa).attr = at_ := rfl
@[rrun] theorem y_setattr : (vY l te g nu at_ pa).setattr = setV := rfl
@[rrun] theorem y_none : (vY l te g nu at_ pa).none = .none := rfl
@[rrun] theorem y_bool : (vY l te g nu at_ pa).bool = .bool := rfl
@[rrun] theorem y_int : (vY l te g nu at_ pa).int = .int := rfl
@[rrun] theorem y_str : (vY l te g nu at_ pa).str = .str := rfl
@[rrun] theorem y_tup : (vY l te g nu at_ pa).tup = .tup := rfl
@[rrun] theorem y_lst : (vY l te g nu at_ pa).lst = .lst := rfl
@[rrun] theorem y_glob (n : String) : (vY l te g nu at_ pa).glob n = (look n g).getD (.name n) := rfl
@[rrun] theorem y_clo : (vY l te g nu at_ pa).clo = .clo := rfl
@[rrun] theorem y_exc : (vY l te g nu at_ pa).exc = .exc := rfl
@[rrun] theorem y_isNone : (vY l te g nu at_ pa).isNone = isNoneV := rfl
@[rrun] theorem y_same : (vY l te g nu at_ pa).same = sameV := rfl
@[rrun] theorem y_isExc : (vY l te g nu at_ pa).isExc = isExcV := rfl
@[rrun] theorem y_num : (vY l te g nu at_ pa).num = nu := rfl
@[rrun] theorem y_truth : (vY l te g nu at_ pa).truth = truthM := rfl
@[rrun] theorem y_text : (vY l te g nu at_ pa).text = textV := rfl
@[rrun] theorem y_repr : (vY l te g nu at_ pa).repr = reprM := rfl
@[rrun] theorem y_items : (vY l te g nu at_ pa).items = itemsV := rfl
@[rrun] theorem y_pair : (vY l te g nu at_ pa).pair = pa := rfl
@[rrun] theorem y_triple : (vY l te g nu at_ pa).triple = tripleV := rfl
@[rrun] theorem y_next : (vY l te g nu at_ pa).next = nextV := rfl
end

abbrev Ns := List (T × T)
def nsV (l : Ns) : List V := l.map fun x => .tup [.str x.1, .str x.2]
def frV (D : List Ns) : V := .lst (D.map fun l => .lst (nsV l))
/-- The declarations from the innermost element outwards, each element in the order of its own -/
def scope (D : List Ns) : Ns := D.reverse.flatten
def flatV : List V → List V | [] => [] | .lst a :: l => flatV l ++ a | _ :: l => flatV l
def pushLast (v : V) : List V → List V | [] => [] | [.lst a] => [.lst (a ++ [v])] | x :: l => x :: pushLast v l
def withL (k : Nat) (g : List V → Mv V) : Mv V := fun s => match s.heap k "[]" with | some (.lst l) => g l s | _ => (.error (.exc "unmodelled" []), s)
def withD (k : Nat) (g : List (V × V) → Mv V) : Mv V := fun s => match s.heap k "[]" with | some (.dct l) => g l s | _ => (.error (.exc "unmodelled" []), s)
def putV (k : Nat) (v : V) : Mv V := fun s => (.ok .none, { s with heap := s.heap.set k "[]" v })
def isT (t : T) : V → Bool | .str u => t == u | _ => false
def dictF (t : T) : List (V × V) → Option V | [] => none | (a, b) :: l => if isT t a = true then some b else dictF t l
def dictP (t : T) (v : V) : List (V × V) → List (V × V) | [] => [(.str t, v)] | (a, b) :: l => if isT t a = true then (a, v) :: l else (a, b) :: dictP t v l
def newSetO : Mv V := fun s => (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.lst []), top := s.top + 1 })
/-- The text before the last `}` and that behind it -/
def rcut (t : T) : Option (T × T) := match t.reverse.dropWhile (· != 125) with | _ :: m => some (m.reverse, (t.reverse.takeWhile (· != 125)).reverse) | [] => none
def qnT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_[:1]", [.str t] => some (pure (.str (t.take 1)))
  | "_[1:]", [.str t] => some (pure (.str (t.drop 1)))
  | "_.rsplit(_, _)", [.str t, .str [125], .int 1] => some (pure (match rcut t with | some (a, b) => .lst [.str a, .str b] | none => .lst [.str t]))
  | "set()", [] => some newSetO
  | "_.add(_)", [.obj k, v] => some (appendM k v)
  | "_._iter_namespaces(_)", [_, .obj k] => some (withL k fun l => pure (.lst (flatV l)))
  | "_[-1]", [.obj k] => some (pure (.clo "last" [.obj k]))
  | "_.append(_)", [.clo "last" [.obj k], v] => some (withL k fun l => putV k (.lst (pushLast v l)))
  | "_[_]", [.obj k, .str t] => some (withD k fun l => match dictF t l with | some v => pure v | none => raise (.exc "KeyError" [.str t]))
  | "_[_] = _", [.obj k, .str t, v] => some (withD k fun l => putV k (.dct (dictP t v l)))
  | _, _ => none
rtable qnT
def qnE (n : String) (a : List V) : Mv Bool := match n, a with
  | "_ == _", [.str a, .str b] => pure (a == b)
  | "_ in _", [.str t, .obj k] => fun s => match s.heap k "[]" with | some (.lst l) => (.ok (l.any (isT t)), s) | some (.dct l) => (.ok (dictF t l).isSome, s) | _ => (.error (.exc "unmodelled" []), s)
  | _, _ => unmodelled
@[rrun] theorem qnE_eq (a b : T) : qnE "_ == _" [.str a, .str b] = pure (a == b) := rfl
@[rrun] theorem qnE_in (t : T) (k : Nat) (s : St) : qnE "_ in _" [.str t, .obj k] s = match s.heap k "[]" with | some (.lst l) => (.ok (l.any (isT t)), s) | some (.dct l) => (.ok (dictF t l).isSome, s) | _ => (.error (.exc "unmodelled" []), s) := rfl
def qnN (n : String) (a : List V) : Mv Int := match n, a with
  | "len(_)", [.obj k] => fun s => match s.heap k "[]" with | some (.dct l) => (.ok l.length, s) | _ => (.error (.exc "unmodelled" []), s)
  | _, _ => unmodelled
@[rrun] theorem qnN_len (k : Nat) (s : St) : qnN "len(_)" [.obj k] s = match s.heap k "[]" with | some (.dct l) => (.ok (l.length : Int), s) | _ => (.error (.exc "unmodelled" []), s) := rfl
def twoOf : V → Mv (V × V)
  | .tup [a, b] => pure (a, b)
  | .lst [a, b] => pure (a, b)
  | .lst [_] => raise (bad "ValueError" (cs "not enough values to unpack (expected 2, got 1)"))
  | _ => unmodelled
rtable twoOf
@[rrun] theorem withL_run (k : Nat) (g : List V → Mv V) (s : St) : withL k g s = match s.heap k "[]" with | some (.lst l) => g l s | _ => (.error (.exc "unmodelled" []), s) := rfl
@[rrun] theorem withD_run (k : Nat) (g : List (V × V) → Mv V) (s : St) : withD k g s = match s.heap k "[]" with | some (.dct l) => g l s | _ => (.error (.exc "unmodelled" []), s) := rfl
@[rrun] theorem putV_run (k : Nat) (v : V) (s : St) : putV k v s = (.ok .none, { s with heap := s.heap.set k "[]" v }) := rfl
@[rrun] theorem newSetO_run (s : St) : newSetO s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.lst []), top := s.top + 1 }) := rfl
abbrev Wqn : World St V := vY (also qnT base) qnE [] qnN attrV twoOf

/-- The prefix `p` stands for `u` in the declarations `l`, innermost first: no declaration of `p` is before that of `u`; and each prefix for `u` that is declared before is hidden by one further in -/
def Visible (l : Ns) (u p : T) : Prop := ∃ x y, l = x ++ (u, p) :: y ∧ p ∉ x.map (·.2) ∧ ∀ x1 x2 p1, x = x1 ++ (u, p1) :: x2 → p1 ∈ x1.map (·.2)
/-- The first pair for `u` has `p` -/
def FirstP (l : Ns) (u p : T) : Prop := ∃ x y, l = x ++ (u, p) :: y ∧ u ∉ x.map (·.1)
/-- `q` means the local name `t` in the namespace `u`: the namespace is given, or `q` is `{u}t`, or `q` has no brace in front and no namespace -/
def NamesNs (q : T) (uri : Option V) (u t : T) : Prop := (uri = some (.str u) ∧ t = q) ∨ (uri.getD .none = .none ∧ ((q = 123 :: (u ++ 125 :: t) ∧ 125 ∉ t) ∨ (q.head? ≠ some 123 ∧ u = [] ∧ t = q)))
/-- The name with its prefix, the local name and the namespace -/
def nameV (p t u : T) : V := .tup [.str (if p = [] then t else p ++ 58 :: t), .str t, .str u]
def declD (D : List Ns) (u p : T) : List Ns := D.dropLast ++ [D.getLastD [] ++ [(u, p)]]
/-- The attributes of the target `k`: its stacks `D` (declared in the output) and `N` (in the input), and the dict of the prefixes n0, n1 ... -/
structure Tgt (k d n m : Nat) (D N : List Ns) (M : Ns) (rw : Bool) (s : St) : Prop where
  ne : d ≠ n ∧ d ≠ m ∧ n ≠ m
  lt : k < s.top ∧ d < s.top ∧ n < s.top ∧ m < s.top
  a1 : s.heap k "_declared_ns_stack" = some (.obj d)
  a2 : s.heap k "_ns_stack" = some (.obj n)
  a3 : s.heap k "_prefix_map" = some (.obj m)
  a4 : s.heap k "_rewrite_prefixes" = some (.bool rw)
  b1 : s.heap d "[]" = some (frV D)
  b2 : s.heap n "[]" = some (frV N)
  b3 : s.heap m "[]" = some (.dct (M.map fun x => (.str x.1, .str x.2)))
def OldSame (s s' : St) (but : Nat → String → Option V) : Prop := ∀ j < s.top, ∀ a, s'.heap j a = (but j a).or (s.heap j a)
def noBut : Nat → String → Option V := fun _ _ => none
def declBut (d : Nat) (D : List Ns) (u p : T) : Nat → String → Option V := fun j a => if j = d ∧ a = "[]" then some (frV (declD D u p)) else none
/-- `_qname(q, uri)` gives the name as it is written, the local name and the namespace `u`; a name `{...` without `}` is a ValueError. If the declarations in the output give a visible prefix for `u`, it is that of the innermost, and nothing changes. Else, with `rewrite_prefixes`, the prefix is the one that the dict has for `u`, or n and the number of its items, and is put in; without it a name in no namespace stays as it is, if no default namespace is declared in the output, and else the prefix is that of the first declaration of `u` in the input, innermost first. In both cases the pair is added to the declarations of the innermost element. If the input has no declaration, a name in no namespace stays as it is, and another one is a ValueError. -/
def QnameLaw (f : Nat → V × V × Option V → Mv V) : Prop := ∀ (fu : Nat) (s : St) (k d n m : Nat) (D N : List Ns) (M : Ns) (rw : Bool) (q : T) (uri : Option V), Tgt k d n m D N M rw s → k ≠ d → D ≠ [] → D.flatten.length < fu → N.flatten.length < fu → (uri = none ∨ uri = some .none ∨ ∃ u, uri = some (.str u)) →
  let r := f fu (.obj k, .str q, uri) s
  ((¬∃ u t, NamesNs q uri u t) → r.1 = .error (bad "ValueError" (cs "not enough values to unpack (expected 2, got 1)")) ∧ OldSame s r.2 noBut) ∧ ∀ u t, NamesNs q uri u t →
    (∀ p, Visible (scope D) u p → r.1 = .ok (nameV p t u) ∧ OldSame s r.2 noBut) ∧ ((¬∃ p, Visible (scope D) u p) →
      (rw = true → (∀ p, FirstP M u p → r.1 = .ok (.tup [.str (p ++ 58 :: t), .str t, .str u]) ∧ OldSame s r.2 (declBut d D u p)) ∧
        (u ∉ M.map (·.1) → let p := 110 :: dec M.length; r.1 = .ok (nameV p t u) ∧ OldSame s r.2 fun j a => if j = m ∧ a = "[]" then some (.dct ((M ++ [(u, p)]).map fun x => (.str x.1, .str x.2))) else declBut d D u p j a)) ∧
      (rw = false → (u = [] → [] ∉ (scope D).map (·.2) → r.1 = .ok (nameV [] t []) ∧ OldSame s r.2 noBut) ∧ (¬(u = [] ∧ [] ∉ (scope D).map (·.2)) →
        (∀ p, FirstP (scope N) u p → r.1 = .ok (nameV p t u) ∧ OldSame s r.2 (declBut d D u p)) ∧
        (u ∉ (scope N).map (·.1) → r.1 = (if u = [] then .ok (nameV [] t []) else .error (bad "ValueError" (cs "Namespace \"" ++ u ++ cs "\" is not declared in scope"))) ∧ OldSame s r.2 noBut))))
def QnameReal : Prop := QnameLaw (Et.c14nQname Wqn)

def visF (u : T) : List T → Ns → Option T | _, [] => none | seen, (v, p) :: l => if v = u ∧ p ∉ seen then some p else visF u (seen ++ [p]) l
theorem visF_some {u p : T} : ∀ (l : Ns) (z : Ns), (∀ x1 x2 p1, z = x1 ++ (u, p1) :: x2 → p1 ∈ x1.map (·.2)) → visF u (z.map (·.2)) l = some p → Visible (z ++ l) u p
  | [], _, _, h => by simp [visF] at h
  | (v, q) :: l, z, hz, h => by
    unfold visF at h
    split at h
    · rename_i c; obtain rfl := c.1; cases h; exact ⟨z, l, rfl, c.2, hz⟩
    · rename_i c
      have := visF_some (u := u) (p := p) l (z ++ [(v, q)]) (by
        intro x1 x2 p1 e
        rcases List.eq_nil_or_concat x2 with rfl | ⟨x3, y, rfl⟩
        · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
          cases e2; exact Classical.not_not.1 fun n => c ⟨rfl, n⟩
        · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
          obtain ⟨e1, _⟩ := List.append_inj' e rfl; exact hz _ _ _ e1) (by simpa using h)
      simpa using this
theorem visF_none {u : T} : ∀ (l : Ns) (z : Ns), visF u (z.map (·.2)) l = none → ∀ x p y, l = x ++ (u, p) :: y → p ∈ (z ++ x).map (·.2)
  | [], _, _, x, p, y, e => by simp at e
  | (v, q) :: l, z, h, x, p, y, e => by
    unfold visF at h
    split at h
    · cases h
    · rename_i c
      cases x with
      | nil => simp at e; obtain ⟨⟨rfl, rfl⟩, _⟩ := e; simpa using Classical.not_not.1 fun n => c ⟨rfl, n⟩
      | cons a x => simp at e; obtain ⟨rfl, e⟩ := e; simpa using visF_none l (z ++ [(v, q)]) (by simpa using h) x p y e
theorem vis_one {l : Ns} {u p p' : T} (h : Visible l u p) (h' : Visible l u p') : p = p' := by
  obtain ⟨x, y, e, a, b⟩ := h; obtain ⟨x', y', e', a', b'⟩ := h'
  rw [e] at e'
  rcases List.append_eq_append_iff.1 e' with ⟨w, e1, e2⟩ | ⟨w, e1, e2⟩
  · cases w with
    | nil => simp at e2; exact e2.1
    | cons c w => simp at e2; obtain ⟨rfl, e2⟩ := e2; exact absurd (b' x w p e1) a
  · cases w with
    | nil => simp at e2; exact e2.1.symm
    | cons c w => simp at e2; obtain ⟨rfl, e2⟩ := e2; exact absurd (b x' w p' e1) a'
theorem first_one {l : Ns} {u p p' : T} (h : FirstP l u p) (h' : FirstP l u p') : p = p' := by
  obtain ⟨x, y, e, a⟩ := h; obtain ⟨x', y', e', a'⟩ := h'
  rw [e] at e'
  rcases List.append_eq_append_iff.1 e' with ⟨w, e1, e2⟩ | ⟨w, e1, e2⟩
  · cases w with
    | nil => simp at e2; exact e2.1
    | cons c w => simp at e2; obtain ⟨rfl, e2⟩ := e2; exact absurd (by simp [e1]) a'
  · cases w with
    | nil => simp at e2; exact e2.1.symm
    | cons c w => simp at e2; obtain ⟨rfl, e2⟩ := e2; exact absurd (by simp [e1]) a
theorem flatV_fr : ∀ D : List Ns, flatV (D.map fun l => .lst (nsV l)) = nsV (scope D)
  | [] => rfl
  | l :: D => by rw [List.map_cons, flatV, flatV_fr D]; simp [scope, nsV]
theorem push_fr (u p : T) : ∀ D : List Ns, D ≠ [] → V.lst (pushLast (.tup [.str u, .str p]) (D.map fun l => .lst (nsV l))) = frV (declD D u p)
  | [], h => absurd rfl h
  | [l], _ => by simp [pushLast, frV, declD, nsV]
  | l :: a :: D, _ => by
    have := push_fr u p (a :: D) (by simp)
    simp only [frV, V.lst.injEq, declD, List.map_cons] at this ⊢
    simp only [pushLast, this]; simp [List.getLastD]
theorem seek_cons {α : Type} {W : World St V} (hW : W.next = nextV) {body : Unit → V → Mv (Unit ⊕ α)} {k n : Nat} {s : St} {x : V} {l : List V} (h : s.its k = x :: l) :
    whileX W (fun b => do Et.seekPass body b (← W.next (.it k))) (n + 1) () s = match body () x (pop s k l) with | (.error e, s) => (.error e, s) | (.ok (.inr a), s) => (.ok (.inr a), s) | (.ok (.inl _), s) => whileX W (fun b => do Et.seekPass body b (← W.next (.it k))) n () s := by
  rw [whileX, bind_run, bind_run, hW]
  have : nextV (.it k) s = (.ok (some x), pop s k l) := by unfold nextV; simp [h]; rfl
  rw [this]; dsimp only [Et.seekPass]; rw [bind_run]
  rcases body () x (pop s k l) with ⟨e | (⟨⟩ | a), s1⟩ <;> rfl
theorem seek_nil {α : Type} {W : World St V} (hW : W.next = nextV) {body : Unit → V → Mv (Unit ⊕ α)} {k n : Nat} {s : St} (h : s.its k = []) :
    whileX W (fun b => do Et.seekPass body b (← W.next (.it k))) (n + 1) () s = (.ok (.inl ()), s) := by
  rw [whileX, bind_run, bind_run, hW]
  have : nextV (.it k) s = (.ok none, s) := by unfold nextV; simp [h]
  rw [this]; rfl
theorem seen_loop {u t : T} {z i : Nat} {body : Unit → V → Mv (Unit ⊕ V)} (hb : ∀ (seen : List T) v p s, s.heap z "[]" = some (.lst (seen.map .str)) → body () (.tup [.str v, .str p]) s = if v = u ∧ p ∉ seen then (.ok (.inr (nameV p t u)), s) else (.ok (.inl ()), { s with heap := s.heap.set z "[]" (.lst ((seen ++ [p]).map .str)) })) :
    ∀ (l : Ns) (n : Nat) (seen : List T) (s : St), l.length < n → s.its i = nsV l → s.heap z "[]" = some (.lst (seen.map .str)) →
      ∃ s', whileX Wqn (fun b => do Et.seekPass body b (← Wqn.next (.it i))) n () s = (.ok (match visF u seen l with | some p => .inr (nameV p t u) | none => .inl ()), s') ∧ (∀ j a, j ≠ z → s'.heap j a = s.heap j a) ∧ (visF u seen l = none → s'.heap z "[]" = some (.lst ((seen ++ l.map (·.2)).map .str))) ∧ s'.top = s.top
  | [], n + 1, seen, s, _, hi, hz => ⟨s, seek_nil rfl hi, fun _ _ _ => rfl, fun _ => by simpa using hz, rfl⟩
  | (v, p) :: l, n + 1, seen, s, hn, hi, hz => by
    rw [seek_cons rfl (x := .tup [.str v, .str p]) (l := nsV l) hi, hb seen v p (pop s i (nsV l)) hz]
    unfold visF
    by_cases c : v = u ∧ p ∉ seen
    · rw [if_pos c, if_pos c]; exact ⟨_, rfl, fun _ _ _ => rfl, fun h => (by cases h), rfl⟩
    · rw [if_neg c, if_neg c]
      obtain ⟨s', e, a, b, d⟩ := seen_loop (i := i) hb l n (seen ++ [p]) { (pop s i (nsV l)) with heap := s.heap.set z "[]" (.lst ((seen ++ [p]).map .str)) } (by simp at hn; omega) (by simp [pop]) (by simp [Heap.set])
      refine ⟨s', e, fun j x hj => ?_, fun h => by simpa using b h, d⟩
      rw [a j x hj]; simp [Heap.set, hj]
  | _, 0, _, _, hn, _, _ => absurd hn (by omega)
def firF (u : T) : Ns → Option T | [] => none | (v, p) :: l => if v = u then some p else firF u l
theorem firF_some {u p : T} : ∀ l : Ns, firF u l = some p → FirstP l u p
  | (v, q) :: l, h => by
    unfold firF at h; split at h
    · rename_i c; subst c; cases h; exact ⟨[], l, rfl, by simp⟩
    · rename_i c; obtain ⟨x, y, rfl, e⟩ := firF_some l h; exact ⟨(v, q) :: x, y, rfl, by simp; exact ⟨fun h => c h.symm, by simpa using e⟩⟩
theorem firF_none {u : T} : ∀ l : Ns, firF u l = none → u ∉ l.map (·.1)
  | [], _ => by simp
  | (v, q) :: l, h => by
    unfold firF at h; split at h
    · cases h
    · rename_i c; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun h => c h.symm, firF_none l h⟩
theorem first_loop {u : T} {i : Nat} {body : Unit → V → Mv (Unit ⊕ V)} {R : T → St → Rv (Unit ⊕ V)} (H : Heap) (hb : ∀ v p s, s.heap = H → body () (.tup [.str v, .str p]) s = if v = u then R p s else (.ok (.inl ()), s)) (hR : ∀ p s, s.heap = H → ∃ a s', R p s = (.ok (.inr a), s')) :
    ∀ (l : Ns) (n : Nat) (s : St), s.heap = H → l.length < n → s.its i = nsV l →
      ∃ s', s'.heap = s.heap ∧ s'.top = s.top ∧ whileX Wqn (fun b => do Et.seekPass body b (← Wqn.next (.it i))) n () s = match firF u l with | some p => R p s' | none => (.ok (.inl ()), s')
  | [], n + 1, s, _, _, hi => ⟨s, rfl, rfl, seek_nil rfl hi⟩
  | (v, p) :: l, n + 1, s, hh, hn, hi => by
    rw [seek_cons rfl (x := .tup [.str v, .str p]) (l := nsV l) hi, hb v p (pop s i (nsV l)) hh]
    unfold firF
    by_cases c : v = u
    · rw [if_pos c, if_pos c]
      obtain ⟨a, s1, e⟩ := hR p (pop s i (nsV l)) hh
      exact ⟨pop s i (nsV l), rfl, rfl, by dsimp only; rw [e]⟩
    · rw [if_neg c, if_neg c]
      obtain ⟨s', a, b, e⟩ := first_loop (i := i) H hb hR l n (pop s i (nsV l)) hh (by simp at hn; omega) (by simp [pop])
      exact ⟨s', a, b, e⟩
  | _, 0, _, _, hn, _ => absurd hn (by omega)
theorem named_run (p t u : T) (s : St) : Et.named Wqn (.str p) (.str t) (.str u) s = (.ok (nameV p t u), s) := by
  unfold Et.named Et.colon nameV
  cases p with
  | nil => vrun []; rfl
  | cons a l => vrun [List.isEmpty_cons]; rw [List.append_assoc]; rfl
theorem any_isT (t : T) (l : List T) : (l.map V.str).any (isT t) = decide (t ∈ l) := by
  induction l with | nil => rfl | cons a l ih => simp only [List.map_cons, List.any_cons, ih, isT, List.mem_cons, Bool.decide_or]; rw [Bool.eq_iff_iff]; simp
theorem last_at (c : Nat) (m e : T) (h : c ∉ e) : (m ++ c :: e).reverse.dropWhile (· != c) = c :: m.reverse ∧ (m ++ c :: e).reverse.takeWhile (· != c) = e.reverse := by
  have a : ∀ x ∈ e.reverse, (x != c) = true := by intro x hx; simp at hx ⊢; rintro rfl; exact h hx
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.dropWhile_append_of_pos a, List.takeWhile_append_of_pos a]
  simp
theorem rcut_some {t a b : T} (h : rcut t = some (a, b)) : t = a ++ 125 :: b ∧ 125 ∉ b := by
  unfold rcut at h
  have cut := List.takeWhile_append_dropWhile (p := (· != 125)) (l := t.reverse)
  split at h
  · rename_i c m e
    cases h
    have hc : c = 125 := by
      have := List.head?_dropWhile_not (· != 125) t.reverse
      rw [e] at this; simpa using this
    subst hc
    refine ⟨?_, fun x => ?_⟩
    · have := congrArg List.reverse cut
      rw [e, List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] at this
      exact this.symm
    · have := List.all_eq_true.1 (List.all_takeWhile (p := (· != 125)) (l := t.reverse)) 125 (List.mem_reverse.1 x); simp at this
  · cases h
theorem rcut_of (a b : T) (h : 125 ∉ b) : rcut (a ++ 125 :: b) = some (a, b) := by unfold rcut; rw [(last_at 125 a b h).1, (last_at 125 a b h).2]; simp
/-- The name and its namespace are found as `NamesNs` says, and no other are. -/
theorem split_run (q : T) (uri : Option V) (s : St) (h : uri = none ∨ uri = some .none ∨ ∃ u, uri = some (.str u)) :
    (∃ u t, NamesNs q uri u t ∧ (∀ u' t', NamesNs q uri u' t' → u' = u ∧ t' = t) ∧ Et.splitQname Wqn (.str q) (uri.getD .none) s = (.ok (.str u, .str t), s)) ∨
    ((¬∃ u t, NamesNs q uri u t) ∧ Et.splitQname Wqn (.str q) (uri.getD .none) s = (.error (bad "ValueError" (cs "not enough values to unpack (expected 2, got 1)")), s)) := by
  by_cases hu : ∃ u, uri = some (.str u)
  · obtain ⟨u, rfl⟩ := hu
    refine .inl ⟨u, q, .inl ⟨rfl, rfl⟩, ?_, by unfold Et.splitQname; vrun []⟩
    rintro u' t' (⟨h, rfl⟩ | ⟨h, _⟩)
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  have hn : uri.getD .none = .none := by rcases h with rfl | rfl | h; rfl; rfl; exact absurd h hu
  have hne : ∀ u, uri ≠ some (.str u) := fun u h => hu ⟨u, h⟩
  rw [hn]
  by_cases hq : q.head? = some 123
  · obtain ⟨r, rfl⟩ : ∃ r, q = 123 :: r := by cases q with | nil => simp at hq | cons a r => simp at hq; exact ⟨r, by rw [hq]⟩
    have e1 : ((List.take 1 (123 :: r) : T) == cs "{") = true := rfl
    cases hr : rcut r with
    | some x =>
      obtain ⟨a, b⟩ := x
      obtain ⟨e2, e3⟩ := rcut_some hr
      refine .inl ⟨a, b, .inr ⟨hn, .inl ⟨by rw [e2], e3⟩⟩, ?_, ?_⟩
      · rintro u' t' (⟨h, _⟩ | ⟨_, ⟨h, h'⟩ | ⟨h, _⟩⟩)
        · exact absurd h (hne _)
        · have := rcut_of u' t' h'
          rw [← (List.cons.inj h).2, hr] at this; cases this; exact ⟨rfl, rfl⟩
        · exact absurd rfl h
      · unfold Et.splitQname Et.isText
        vrun [e1, List.drop_succ_cons, List.drop_zero, show cs "}" = [125] from rfl, hr]
    | none =>
      refine .inr ⟨?_, ?_⟩
      · rintro ⟨u', t', ⟨h, _⟩ | ⟨_, ⟨h, h'⟩ | ⟨h, _⟩⟩⟩
        · exact absurd h (hne _)
        · have := rcut_of u' t' h'
          rw [← (List.cons.inj h).2, hr] at this; cases this
        · exact absurd rfl h
      · unfold Et.splitQname Et.isText
        vrun [e1, List.drop_succ_cons, List.drop_zero, show cs "}" = [125] from rfl, hr]
  · have e1 : ((List.take 1 q : T) == cs "{") = false := by
      cases q with
      | nil => rfl
      | cons a r => simp at hq; simpa [cs] using hq
    refine .inl ⟨[], q, .inr ⟨hn, .inr ⟨hq, rfl, rfl⟩⟩, ?_, ?_⟩
    · rintro u' t' (⟨h, _⟩ | ⟨_, ⟨h, h'⟩ | ⟨_, h, h'⟩⟩)
      · exact absurd h (hne _)
      · rw [h] at hq; exact absurd rfl hq
      · exact ⟨h, h'⟩
    · unfold Et.splitQname Et.isText
      vrun [e1]; rfl
theorem dictF_is (u : T) : ∀ M : Ns, dictF u (M.map fun x => (V.str x.1, V.str x.2)) = (firF u M).map .str
  | [] => rfl
  | (v, p) :: M => by
    simp only [List.map_cons, dictF, firF]
    by_cases c : v = u
    · subst c; simp [isT]
    · have e : isT u (.str v) = false := by simp only [isT, beq_eq_false_iff_ne]; exact fun h => c h.symm
      rw [e, if_neg c]; exact dictF_is u M
theorem dictP_is (u p : T) : ∀ M : Ns, u ∉ M.map (·.1) → dictP u (.str p) (M.map fun x => (V.str x.1, V.str x.2)) = (M ++ [(u, p)]).map fun x => (.str x.1, .str x.2)
  | [], _ => rfl
  | (v, q) :: M, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have e : isT u (.str v) = false := by simp only [isT, beq_eq_false_iff_ne]; exact h.1
    simp only [List.map_cons, dictP, List.cons_append, e]
    rw [dictP_is u p M h.2]; rfl
theorem first_none {l : Ns} {u p : T} (h : FirstP l u p) : u ∈ l.map (·.1) := by obtain ⟨x, y, rfl, _⟩ := h; simp
def bodyD (seen uri tag : V) : Unit → V → Mv (Unit ⊕ V) := fun _ x => do
  let y ← Wqn.pair x
  let hit ← if (← Wqn.test "_ == _" [y.1, uri]) = true then pure !(← Et.isIn Wqn y.2 seen) else pure false
  if hit = true then return .inr (← Et.named Wqn y.2 tag uri) else do
    do_ Wqn "_.add(_)" [seen, y.2]
    return .inl ()
def bodyN (self uri tag : V) : Unit → V → Mv (Unit ⊕ V) := fun _ x => do
  let y ← Wqn.pair x
  if (← Wqn.test "_ == _" [y.1, uri]) = true then
    Et.declare Wqn self uri y.2
    return .inr (← Et.named Wqn y.2 tag uri)
  else return .inl ()
def restQ (fu : Nat) (self uri tag : V) : Mv V := do
  let seen ← Wqn.call "set()" []
  let r ← Et.seekOver Wqn fu (← Wqn.call "_._iter_namespaces(_)" [self, ← Wqn.attr "_declared_ns_stack" self]) () (bodyD seen uri tag)
  match r with
  | .inr x => return x
  | .inl () => if (← Wqn.truth (← Wqn.attr "_rewrite_prefixes" self)) = true then Et.rewritten Wqn self uri tag else Et.undeclared Wqn fu self seen uri tag
theorem qname_eq (fu : Nat) (self q : V) (uri : Option V) : Et.c14nQname Wqn fu (self, q, uri) = (do let x ← Et.splitQname Wqn q (uri.getD Wqn.none); restQ fu self x.1 x.2) := by
  funext s; unfold Et.c14nQname; dsimp only; rw [bind_run, bind_run]; rcases Et.splitQname Wqn q (uri.getD Wqn.none) s with ⟨_ | ⟨_, _⟩, _⟩
  · rfl
  · dsimp only; unfold restQ
    refine congrFun (congrArg _ (funext fun seen => congrArg _ (funext fun a => congrArg _ (funext fun l => ?_)))) _
    refine congr (congrArg _ (congrArg _ (funext fun u => funext fun x => ?_))) ?_
    · unfold bodyD; refine congrArg _ (funext fun y => ?_)
      rfl
    · funext r; rcases r with ⟨⟩ | x <;> rfl
theorem undecl_eq (fu : Nat) (self seen uri tag : V) : Et.undeclared Wqn fu self seen uri tag = (do
  if (← Et.isPlain Wqn seen uri) = true then return Wqn.tup [tag, tag, uri] else do
    let r ← Et.seekOver Wqn fu (← Wqn.call "_._iter_namespaces(_)" [self, ← Wqn.attr "_ns_stack" self]) () (bodyN self uri tag)
    Et.notFound Wqn uri tag r) := rfl
theorem bodyD_run (z : Nat) (u t : T) (seen : List T) (v p : T) (s : St) (h : s.heap z "[]" = some (.lst (seen.map .str))) : bodyD (.obj z) (.str u) (.str t) () (.tup [.str v, .str p]) s = if v = u ∧ p ∉ seen then (.ok (.inr (nameV p t u)), s) else (.ok (.inl ()), { s with heap := s.heap.set z "[]" (.lst ((seen ++ [p]).map .str)) }) := by
  unfold bodyD Et.isIn
  by_cases c : v = u
  · subst c
    by_cases c' : p ∈ seen
    · vrun [beq_self_eq_true, h, any_isT, c', decide_true]; simp
    · vrun [beq_self_eq_true, h, any_isT, c', decide_false, named_run]
  · have : (v == u) = false := by simpa using c
    vrun [this, h, c]; simp
theorem bodyN_run (k d : Nat) (u t : T) (D : List Ns) (hD : D ≠ []) (hk : k ≠ d) (v p : T) (s : St) (h : s.heap k "_declared_ns_stack" = some (.obj d)) (h' : s.heap d "[]" = some (frV D)) : bodyN (.obj k) (.str u) (.str t) () (.tup [.str v, .str p]) s = if v = u then (.ok (.inr (nameV p t u)), { s with heap := s.heap.set d "[]" (frV (declD D u p)) }) else (.ok (.inl ()), s) := by
  unfold bodyN Et.declare
  by_cases c : v = u
  · subst c
    vrun [beq_self_eq_true, h, h', frV, named_run, push_fr _ _ D hD]
  · have : (v == u) = false := by simpa using c
    vrun [this, c]
/-- The heaps that differ only from `s.top` on -/
theorem old_of {s s' : St} {h : Heap} {but : Nat → String → Option V} (e : ∀ j < s.top, ∀ a, h j a = (but j a).or (s.heap j a)) (e' : s'.heap = h) : OldSame s s' but := fun j hj a => by rw [e']; exact e j hj a
theorem qnameReal_proven : QnameReal := by
  intro fu s k d n m D N M rw' q uri T0 hkd hD l1 l2 hu
  dsimp only
  rw [qname_eq]
  rcases (split_run q uri s hu).symm with ⟨h1, e⟩ | ⟨u, t, h1, h2, e⟩
  · refine ⟨fun _ => ?_, fun u t h => absurd ⟨u, t, h⟩ h1⟩
    vrun [e]
    exact fun _ _ _ => rfl
  refine ⟨fun h => absurd ⟨u, t, h1⟩ h, fun u' t' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := h2 u' t' h'
  clear h2 h' h1
  obtain ⟨⟨n1, n2, n3⟩, ⟨g1, g2, g3, g4⟩, a1, a2, a3, a4, b1, b2, b3⟩ := T0
  have z1 := Nat.ne_of_lt g1
  have z2 := Nat.ne_of_lt g2
  have z3 := Nat.ne_of_lt g3
  have z4 := Nat.ne_of_lt g4
  have sl : ∀ L : List Ns, (scope L).length = L.flatten.length := fun L => by simp [scope, List.length_flatten, List.sum_reverse]
  obtain ⟨s2, E, A, B, C⟩ := seen_loop (i := s.top + 1) (bodyD_run s.top u' t') (scope D) fu [] (begun { heap := s.heap.set s.top "[]" (.lst []), its := s.its, top := s.top + 1 } (nsV (scope D))) (by rw [sl]; exact l1) (by simp [begun]) (by simp [begun, Heap.set])
  have A' : ∀ j < s.top, ∀ a, s2.heap j a = s.heap j a := fun j hj a => by rw [A j a (Nat.ne_of_lt hj)]; simp [begun, Heap.set, Nat.ne_of_lt hj]
  have E' : restQ fu (.obj k) (.str u') (.str t') s = (match visF u' [] (scope D) with | some p => (.ok (nameV p t' u'), s2) | none => if rw' = true then Et.rewritten Wqn (.obj k) (.str u') (.str t') s2 else Et.undeclared Wqn fu (.obj k) (.obj s.top) (.str u') (.str t') s2) := by
    unfold restQ Et.seekOver
    vrun [Heap.set, z1, z2, a1, b1, frV, flatV_fr, openIt_run]
    erw [E]
    cases h : visF u' [] (scope D) with
    | some p => rfl
    | none => dsimp only; vrun [A' k g1, a4]
  vrun [e, E']
  cases h : visF u' [] (scope D) with
  | some p =>
    have V := visF_some (u := u') (p := p) (scope D) [] (by simp) h
    refine ⟨fun p' h' => ?_, fun h' => absurd ⟨p, V⟩ h'⟩
    obtain rfl := vis_one V h'
    exact ⟨rfl, A'⟩
  | none =>
    dsimp only
    refine ⟨fun p' ⟨x, y, h1, h2, _⟩ => absurd (visF_none (scope D) [] h x p' y h1) (by simpa using h2), fun _ => ⟨?_, ?_⟩⟩
    · rintro rfl
      rw [if_pos rfl]
      unfold Et.rewritten Et.isIn Et.idx Et.declare Et.colon
      have q1 := (A' k g1 "_declared_ns_stack").trans a1
      have q3 := (A' k g1 "_prefix_map").trans a3
      have w1 := (A' d g2 "[]").trans b1
      have w3 := (A' m g4 "[]").trans b3
      cases hm : firF u' M with
      | some p =>
        have F := firF_some M hm
        refine ⟨fun p' h' => ?_, fun h' => absurd (first_none F) h'⟩
        obtain rfl := first_one F h'
        vrun [q1, q3, w1, w3, dictF_is, hm, Option.map_some, Option.isSome_some, frV, push_fr _ _ D hD]
        refine ⟨by simp [cs], fun j hj a => ?_⟩
        simp only [declBut, Heap.set]
        split
        · rfl
        · exact A' j hj a
      | none =>
        refine ⟨fun p' h' => absurd (first_none h') (firF_none M hm), fun h' => ?_⟩
        vrun [q1, q3, w1, w3, dictF_is, hm, Option.map_none, Option.isSome_none, frV, List.length_map]
        vrun [Heap.set, n2, z1, frV, push_fr _ _ D hD, dictP_is u' _ M h', reduceIte]
        refine ⟨by rw [List.append_assoc]; rfl, fun j hj a => ?_⟩
        simp only [declBut]
        show (if j = d ∧ a = "[]" then _ else if j = m ∧ a = "[]" then _ else s2.heap j a) = _
        by_cases c1 : j = m ∧ a = "[]"
        · have : ¬(j = d ∧ a = "[]") := fun h => n2 (h.1.symm.trans c1.1)
          rw [if_neg this, if_pos c1, if_pos c1]; rfl
        · rw [if_neg c1, if_neg c1]
          by_cases c2 : j = d ∧ a = "[]"
          · rw [if_pos c2, if_pos c2]; rfl
          · rw [if_neg c2, if_neg c2]; exact A' j hj a
    · rintro rfl
      rw [if_neg (by simp), undecl_eq]
      have B' := B h
      have q2 := (A' k g1 "_ns_stack").trans a2
      have q1 := (A' k g1 "_declared_ns_stack").trans a1
      have w1 := (A' d g2 "[]").trans b1
      have w2 := (A' n g3 "[]").trans b2
      have pl : Et.isPlain Wqn (.obj s.top) (.str u') s2 = (.ok (decide (u' = [] ∧ [] ∉ (scope D).map (·.2))), s2) := by
        unfold Et.isPlain Et.isIn
        cases u' with
        | nil => vrun [B', any_isT, List.nil_append, List.isEmpty_nil, show cs "" = [] from rfl]; simp
        | cons a l => vrun [List.isEmpty_cons]; simp
      rw [bind_run, pl]
      dsimp only
      by_cases c : u' = [] ∧ [] ∉ (scope D).map (·.2)
      · obtain ⟨rfl, c⟩ := c
        refine ⟨fun _ _ => ?_, fun h' => absurd ⟨rfl, c⟩ h'⟩
        rw [if_pos (by simpa using c)]
        exact ⟨rfl, A'⟩
      · refine ⟨fun h1 h2 => absurd ⟨h1, h2⟩ c, fun _ => ?_⟩
        rw [if_neg (by simpa using c)]
        obtain ⟨s3, A3, C3, E3⟩ := first_loop (u := u') (i := s2.top) (body := bodyN (.obj k) (.str u') (.str t')) (R := fun p s => (.ok (.inr (nameV p t' u')), { s with heap := s.heap.set d "[]" (frV (declD D u' p)) })) s2.heap
          (fun v p s e => bodyN_run k d u' t' D hD hkd v p s (by rw [e]; exact q1) (by rw [e]; exact w1)) (fun p s _ => ⟨_, _, rfl⟩) (scope N) fu (begun s2 (nsV (scope N))) rfl (by rw [sl]; exact l2) (by simp)
        unfold Et.seekOver
        vrun [q2, w2, frV, flatV_fr, openIt_run]
        erw [E3]
        have A3' : ∀ j < s.top, ∀ a, s3.heap j a = s.heap j a := fun j hj a => by rw [A3]; exact A' j hj a
        cases hm : firF u' (scope N) with
        | some p =>
          have F := firF_some _ hm
          refine ⟨fun p' h' => ?_, fun h' => absurd (first_none F) h'⟩
          obtain rfl := first_one F h'
          refine ⟨rfl, fun j hj a => ?_⟩
          show (s3.heap.set d "[]" _) j a = _
          simp only [declBut, Heap.set]
          split
          · rfl
          · exact A3' j hj a
        | none =>
          refine ⟨fun p' h' => absurd (first_none h') (firF_none _ hm), fun h' => ?_⟩
          dsimp only
          unfold Et.notFound
          cases u' with
          | nil => vrun [List.isEmpty_nil]; exact ⟨rfl, A3'⟩
          | cons a l => vrun [List.isEmpty_cons]; exact ⟨rfl, A3'⟩
end PyLean.TextLibs.Rt
