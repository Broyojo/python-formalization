import PyLean.TextLibs.Et.Elem
import PyLean.TextLibs.Et.Write
import PyLean.TextLibs.Lh.Small
import PyLean.TextLibs.Lh.QueueLaw

/-!
Trees, and a world for the laws about them. An element is here its value: tag, attributes, text, tail and children, so a body that only looks at a tree can run on it. The state is what the law is about, and beside it the iterators of the loops that run: `iter(x)` puts the items of `x` on top, `next` takes from the top, and the end of an iterator
takes it away. That is what nested loops do.
-/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-- An element with its tag, text, tail, attributes and children; a text that is None is `[]` here. -/
inductive N where
  | mk (tag text tail : T) (attrs : List (T × T)) (kids : List N)
namespace N
def tag : N → T | mk a _ _ _ _ => a
def text : N → T | mk _ a _ _ _ => a
def tail : N → T | mk _ _ a _ _ => a
def attrs : N → List (T × T) | mk _ _ _ a _ => a
def kids : N → List N | mk _ _ _ _ a => a
/-- The number of elements -/
def size : N → Nat | mk _ _ _ _ l => 1 + sizes l
where sizes : List N → Nat | [] => 0 | x :: r => size x + sizes r
theorem size_pos : ∀ t : N, 0 < size t | mk .. => by unfold size; omega
theorem mem_size {x : N} : ∀ {l : List N}, x ∈ l → size x ≤ size.sizes l
  | y :: r, h => by
    unfold size.sizes
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_size h; omega
theorem len_size : ∀ l : List N, l.length ≤ size.sizes l
  | [] => by simp [size.sizes]
  | x :: r => by have := len_size r; have := size_pos x; simp only [size.sizes, List.length_cons]; omega
theorem kids_lt {t x : N} (h : x ∈ t.kids) : size x < size t := by cases t with | mk _ _ _ _ l => have : size x ≤ size.sizes l := mem_size h; show _ < 1 + size.sizes l; omega
theorem width_lt (t : N) : t.kids.length < size t := by cases t with | mk _ _ _ _ l => have := len_size l; unfold size; simp only [kids]; omega
end N

inductive Z where
  | none | out | it | self
  | bo (x : Bool)
  | int (x : Int)
  | str (t : T)
  | glob (n : String)
  | tup (l : List Z)
  | list (l : List Z)
  | exc (c : String) (l : List Z)
  | node (t : N)
  /-- A generator that has not begun: the call of the method `m` of an element with this argument -/
  | gen (m : String) (t : N) (a : Z)
  /-- An object with a name, which is only passed on -/
  | the (n : String)
  deriving Inhabited
def Z.isNone : Z → Bool | .none => true | _ => false
def Z.truth : Z → Bool | .none | .bo false | .int 0 | .str [] | .tup [] | .list [] => false | _ => true
def Z.same : Z → Z → Bool
  | .glob a, .glob b | .the a, .the b => a == b
  | _, _ => false
def Z.pair : Z → Option (Z × Z) | .tup [a, b] => some (a, b) | _ => Option.none
/-- The items of an attribute dict -/
def pairsZ (l : List (T × T)) : Z := .list (l.map fun x => .tup [.str x.1, .str x.2])

/-- The state: what the law is about, and the iterators -/
abbrev Q (σ : Type) := σ × List (List Z)
section
variable {σ : Type}
def give {α : Type} (a : α) : M (Q σ) Z α := pure a
/-- A step that the law does not speak of: an exception that no `except` clause catches -/
def no {α : Type} (n : String) : M (Q σ) Z α := raise (.exc n [])
def push (l : List Z) : M (Q σ) Z Z := fun s => (.ok .it, (s.1, l :: s.2))
def next_ : Z → M (Q σ) Z (Option Z)
  | .it => fun s => match s.2 with
    | (x :: l) :: r => (.ok (some x), (s.1, l :: r))
    | [] :: r => (.ok .none, (s.1, r))
    | [] => (.ok .none, s)
  | _ => no "next"
def itemsOf : Z → Option (List Z)
  | .node t => some (t.kids.map .node)
  | .list l | .tup l => some l
  | _ => Option.none
def dig : Nat → T := fun n => cs (Nat.repr n)
/-- The part that all worlds of the laws share -/
def base (σ : Type) : World (Q σ) Z where
  none := .none
  bool := .bo
  int := .int
  str := .str
  tup := .tup
  lst := .list
  glob := .glob
  clo n l := .tup (.glob n :: l)
  exc := .exc
  isNone := Z.isNone
  isNone_none := rfl
  same := Z.same
  isExc c e := match e with | .exc d _ => c == d | _ => false
  attr n o := match n, o with
    | "tag", .node t => give (.str t.tag)
    | "text", .node t => give (.str t.text)
    | "tail", .node t => give (.str t.tail)
    | "attrib", .node t => give (pairsZ t.attrs)
    | "_children", .node t => give (.list (t.kids.map .node))
    | n, _ => no n
  setattr n _ _ := no n
  call n a := match n, a with
    | "iter(_)", [o] => match itemsOf o with | some l => push l | Option.none => no "TypeError"
    | "_ + _", [.str a, .str b] => give (.str (a ++ b))
    | "_.items()", [.node t] => give (pairsZ t.attrs)
    | "list(_)", [.list l] => give (.list l)
    | n, _ => no n
  num n a := match n, a with
    | "len(_)", [.node t] => give t.kids.length
    | "len(_)", [.list l] => give l.length
    | n, _ => no n
  test n a := match n, a with
    | "_ == _", [.str a, .str b] => give (decide (a = b))
    | "_ == _", [.none, .str _] | "_ == _", [.str _, .none] => give false
    | "_ == _", [.none, .none] => give true
    | "_ != _", [.str a, .str b] => give (decide (a ≠ b))
    | "isinstance(_, str)", [.str _] => give true
    | "isinstance(_, QName)", _ => give false
    | n, _ => no n
  callKw _ _ _ := no "call"
  truth o := give o.truth
  text o := match o with | .str t => give t | .int n => give (dig n.toNat) | _ => no "text"
  repr _ := no "repr"
  items _ := no "items"
  pair o := match o.pair with | some p => give p | Option.none => no "TypeError"
  triple _ := no "TypeError"
  next := next_
  out := .out

/-! ### How bodies run -/

theorem bind_ok {U O α β : Type} {m : M U O α} {f : α → M U O β} {s s' : U} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
/-- The loop over `l`: each pass does `f`, whatever iterators are below it, and keeps `P`. -/
theorem for_run {β : Type} {W : World (Q σ) Z} (hn : W.next = next_) {body : β → Z → M (Q σ) Z β} (f : β → Z → σ → β × σ) (P : β → σ → Prop) :
    ∀ (l : List Z) (n : Nat) (b : β) (c : σ) (r : List (List Z)), l.length < n → P b c →
      (∀ x ∈ l, ∀ b c q, P b c → body b x (c, q) = (.ok (f b x c).1, ((f b x c).2, q)) ∧ P (f b x c).1 (f b x c).2) →
      forX W body .it n b (c, l :: r) = (.ok (l.foldl (fun p x => f p.1 x p.2) (b, c)).1, ((l.foldl (fun p x => f p.1 x p.2) (b, c)).2, r)) ∧ P (l.foldl (fun p x => f p.1 x p.2) (b, c)).1 (l.foldl (fun p x => f p.1 x p.2) (b, c)).2
  | [], n + 1, b, c, r, _, hp, _ => by
    refine ⟨?_, hp⟩
    unfold forX whileX; rw [hn]; rfl
  | x :: l, n + 1, b, c, r, hl, hp, hb => by
    have h := hb x List.mem_cons_self b c (l :: r) hp
    have ih := for_run hn f P l n (f b x c).1 (f b x c).2 r (by simpa using hl) h.2 (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, ih.2⟩
    have e : forX W body .it (n + 1) b (c, (x :: l) :: r) = forX W body .it n (f b x c).1 ((f b x c).2, l :: r) := by
      unfold forX; rw [whileX.eq_2, hn]
      have h0 : next_ Z.it (c, (x :: l) :: r) = (.ok (some x), (c, l :: r)) := rfl
      exact (bind_ok (a := .inl (f b x c).1) (s' := ((f b x c).2, l :: r)) ((bind_ok h0).trans ((bind_ok h.1).trans rfl))).trans rfl
    rw [e]; exact ih.1
theorem over_run {β : Type} {W : World (Q σ) Z} (hn : W.next = next_) {o : Z} {l : List Z} (hi : W.call "iter(_)" [o] = push l) {body : β → Z → M (Q σ) Z β} (f : β → Z → σ → β × σ) (P : β → σ → Prop)
    {n : Nat} {b : β} {c : σ} {r : List (List Z)} (hl : l.length < n) (hp : P b c)
    (hb : ∀ x ∈ l, ∀ b c q, P b c → body b x (c, q) = (.ok (f b x c).1, ((f b x c).2, q)) ∧ P (f b x c).1 (f b x c).2) :
    over W n o b body (c, r) = (.ok (l.foldl (fun p x => f p.1 x p.2) (b, c)).1, ((l.foldl (fun p x => f p.1 x p.2) (b, c)).2, r)) ∧ P (l.foldl (fun p x => f p.1 x p.2) (b, c)).1 (l.foldl (fun p x => f p.1 x p.2) (b, c)).2 := by
  unfold over; rw [bind_ok (show W.call "iter(_)" [o] (c, r) = (.ok .it, (c, l :: r)) by rw [hi]; rfl)]
  exact for_run hn f P l n b c r hl hp hb
/-- The same for a loop that only adds to a text or list: each item adds `g x`. -/
theorem over_add {A α : Type} {W : World (Q (List A)) Z} (hn : W.next = next_) {o : Z} {l : List α} (z : α → Z) (hi : W.call "iter(_)" [o] = push (l.map z)) {body : Unit → Z → M (Q (List A)) Z Unit} (g : α → List A)
    {n : Nat} {c : List A} {r : List (List Z)} (hl : l.length < n) (hb : ∀ x ∈ l, ∀ c q, body () (z x) (c, q) = (.ok (), (c ++ g x, q))) :
    over W n o () body (c, r) = (.ok (), (c ++ l.flatMap g, r)) := by
  unfold over; rw [bind_ok (show W.call "iter(_)" [o] (c, r) = (.ok .it, (c, l.map z :: r)) by rw [hi]; rfl)]
  clear hi
  induction l generalizing n c with
  | nil => obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hl; omega⟩; unfold forX whileX; rw [hn]; simp only [List.flatMap_nil, List.append_nil]; rfl
  | cons x l ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hl; omega⟩
    have h0 : next_ Z.it (c, (z x :: l.map z) :: r) = (.ok (some (z x)), (c, l.map z :: r)) := rfl
    have e : forX W body .it (n + 1) () (c, (z x :: l.map z) :: r) = forX W body .it n () (c ++ g x, l.map z :: r) := by
      unfold forX; rw [whileX.eq_2, hn]
      exact (bind_ok (a := .inl ()) (s' := (c ++ g x, l.map z :: r)) ((bind_ok h0).trans ((bind_ok (hb x List.mem_cons_self c _)).trans rfl))).trans rfl
    rw [List.map_cons, e, ih (by simpa using hl) (fun y hy => hb y (List.mem_cons_of_mem _ hy))]; simp
end
end PyLean.TextLibs.Et
