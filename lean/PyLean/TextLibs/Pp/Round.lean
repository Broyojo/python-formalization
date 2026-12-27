import PyLean.TextLibs.Pp.StrP
import PyLean.TextLibs.Pp.SafeRepr
import PyLean.TextLibs.Pp.Eval

/-!
What pformat prints for lists, tuples, dicts and strs of plain values is an expression for the same value. The bodies of Model.lean, Printers.lean, StrP.lean
and SafeRepr.lean are put together here, each calling the others, over values that are trees.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli
open Ev (Atom Val atomText)

/-! ### Python's grammar for such a value -/

/-- Blanks and newlines, which mean nothing in brackets. -/
def WS (w : T) : Prop := ∀ c ∈ w, c = 32 ∨ c = 10
/-- Items with commas between them, and one behind the last or not. -/
inductive Items' {α : Type} (P : α → T → Prop) : List α → T → Prop where
  | nil {w} : WS w → Items' P [] w
  | last {x w t w'} : WS w → P x t → WS w' → Items' P [x] (w ++ t ++ w')
  | cons {x r w t w' u} : WS w → P x t → WS w' → Items' P r u → Items' P (x :: r) (w ++ t ++ w' ++ [44] ++ u)
/-- `key: value` -/
inductive Entry (P : Val → T → Prop) : Val × Val → T → Prop where
  | mk {k v a w c} : P k a → WS w → P v c → Entry P (k, v) (a ++ [58] ++ w ++ c)
/-- String literals beside each other, with something between them, are one string. `rep` is `repr` of a `str`. -/
inductive Lits (rep : T → T) : T → T → Prop where
  | one (s) : Lits rep (rep s) s
  | cons (s) {w u s'} : WS w → w ≠ [] → Lits rep u s' → Lits rep (rep s ++ w ++ u) (s ++ s')
/-- `Reads rep b t v`: the text `t` is an expression for `v`; within brackets if `b`, where it can go over more lines. -/
inductive Reads (rep : T → T) : Bool → T → Val → Prop where
  | atom {b a} : Reads rep b (atomText a) (.atom a)
  | lit {b s} : Reads rep b (rep s) (.str s)
  | lits {u s} : Lits rep u s → Reads rep true u (.str s)
  | paren {b u s w w'} : WS w → Lits rep u s → WS w' → Reads rep b ([40] ++ w ++ u ++ w' ++ [41]) (.str s)
  | list {b l u} : Items' (fun x t => Reads rep true t x) l u → Reads rep b ([91] ++ u ++ [93]) (.list l)
  | tup {b l u} : l.length ≠ 1 → Items' (fun x t => Reads rep true t x) l u → Reads rep b ([40] ++ u ++ [41]) (.tup l)
  | one {b x w t w' w''} : WS w → Reads rep true t x → WS w' → WS w'' → Reads rep b ([40] ++ w ++ t ++ w' ++ [44] ++ w'' ++ [41]) (.tup [x])
  | dict {b l l' u} : l'.Perm l → Items' (Entry fun x t => Reads rep true t x) l' u →
      Reads rep b ([123] ++ u ++ [125]) (.dict l)

/-! ### The world -/

inductive Obj where
  | none
  | flag (b : Bool)
  | text (t : T)
  | val (v : Val)
  | items (l : List (Val × Val))
  | pair (k v : Val)
  | it (n : Nat)
  | other
structure Heap where
  out : T := []
  its : List (List Obj) := []
abbrev HM := M Heap Obj

def elems : Obj → List Obj
  | .val (.list l) => l.map .val
  | .val (.tup l) => l.map .val
  | .items l => l.map fun p => .pair p.1 p.2
  | _ => []
def lenO : Obj → Nat
  | .text t => t.length
  | .val (.str t) => t.length
  | .val (.list l) => l.length
  | .val (.tup l) => l.length
  | .val (.dict l) => l.length
  | .items l => l.length
  | _ => 0
def truthy : Obj → Bool
  | .none => false
  | .flag b => b
  | .other => true
  | o => lenO o != 0
def textO : Obj → T
  | .text t => t
  | _ => []
def kindV : Obj → Kind
  | .val (.atom _) => .scalar
  | .val (.str _) => .scalar
  | .val (.list _) => .list
  | .val (.tup _) => .tuple
  | .val (.dict _) => .dict
  | _ => .other
/-- `", ".join` -/
def joinT : List Obj → T
  | [] => []
  | [x] => textO x
  | x :: r => textO x ++ cs ", " ++ joinT r

section
variable (rep : T → T) (srt : List (Val × Val) → List (Val × Val))
def reprV : Obj → Obj
  | .val (.atom a) => .text (atomText a)
  | .val (.str t) => .text (rep t)
  | _ => .other
/-- No object is in itself, so that `in context` is always false. `D` is the table of printers. -/
def hW (D : Obj → Option (Obj → Obj → Int → Int → Obj → Int → HM Unit)) : World3 Heap Obj where
  none := .none
  bool := .flag
  int := fun _ => .other
  str := .text
  isNone := fun o => match o with | .none => true | _ => false
  id := fun _ => 0
  truth := fun o => pure (truthy o)
  toInt := fun _ => pure 0
  leZero := fun _ => pure false
  len := fun o => pure (lenO o)
  lt := fun _ _ => pure .other
  typeStr := fun _ => pure []
  typeName := fun _ => pure []
  data := fun _ => pure .other
  item := fun _ _ => pure .other
  stdout := pure .other
  newText := pure .other
  getvalue := fun _ s => (.ok (.text s.u.out), s)
  write := fun _ t s => (.ok (), { s with u := { s.u with out := s.u.out ++ textO t } })
  newDict := pure .other
  has := fun _ _ => pure false
  copy := fun c => pure c
  add := fun _ _ => pure ()
  del := fun _ _ => pure ()
  dispatch := fun o => pure (D o)
  isDataclass := fun _ => pure false
  isType := fun _ => pure false
  paramsRepr := fun _ => pure false
  hasWrapped := fun _ => pure false
  isGenerated := fun _ => pure false
  isTypeError := fun _ => false
  clsName := fun _ => pure []
  attr := fun _ _ => pure .other
  meth := fun _ o => pure (match o with | .val (.dict l) => .items l | _ => .other)
  dictItems := fun _ => pure .other
  reprO := fun o => pure (reprV rep o)
  sorted := fun _ o => pure (match o with | .items l => .items (srt l) | o => o)
  toList := fun o => pure o
  toBytes := fun o => pure o
  tuple := fun _ => .other
  iter := fun o s => (.ok (.it s.u.its.length), { s with u := { s.u with its := s.u.its ++ [elems o] } })
  next := fun o s => match o with
    | .it n => match s.u.its[n]? with
      | some (x :: r) => (.ok (some x), { s with u := { s.u with its := s.u.its.set n r } })
      | _ => (.ok .none, s)
    | _ => (.ok .none, s)
  unpack := fun o => pure (match o with | .pair k v => (.val k, .val v) | _ => (.other, .other))
  isNamespace := fun _ => pure false
  isSet := fun _ => pure false
  isItemsView := fun _ => pure false
  fields := fun _ => pure .other
  text := fun o => pure (textO o)
  wrap := fun o _ _ => pure o
  kind := kindV
  grouped := fun _ => pure []
  geLevel := fun _ _ => pure false
  join := fun l => pure (joinT l)
  hasMapping := fun _ => pure false
  notAngle := fun o => pure o

abbrev w0 : World3 Heap Obj := hW rep srt fun _ => none

/-- `format`, which is `_safe_repr`; `n` bounds the nesting and the lengths -/
def hFormat : Nat → Obj → Obj → Obj → Int → HM (Tri Obj)
  | 0, _, _, _, _ => raise .modelFuel
  | n + 1, o, c, m, l => safeReprB (w0 rep srt) (hFormat n) (n + 1) o c m l
def stop {α : Type} : HM α := raise .modelFuel
def hM1 (n : Nat) : Meths Heap Obj where
  safeRepr := hFormat rep srt n
  format := hFormat rep srt n
  repr := fun _ _ _ => stop
  format_ := fun _ _ _ _ _ _ => stop
  dataclass := fun _ _ _ _ _ _ => stop
def hRepr (n : Nat) : Obj → Obj → Int → HM Obj := reprB (w0 rep srt).toWorld (hM1 rep srt n)
abbrev Fmt := Obj → Obj → Int → Int → Obj → Int → HM Unit
/-- What the helpers call -/
def hS0 (n : Nat) (f : Fmt) : Meths2 Heap Obj where
  repr := hRepr rep srt n
  format_ := fun o p => f o p.st p.indent p.allowance p.ctx p.level
  formatItems := fun _ _ => stop
  dictItems := fun _ _ => stop
  nsItems := fun _ _ => stop
  formatChild := fun o p k => formatChild { hM1 rep srt n with format_ := f } o p.st p.indent p.allowance p.ctx p.level k
  pprintDict := fun _ _ => stop
  pprintBytes := fun _ _ => stop
  blockStart := blockStart
  blockEnd := blockEnd
  childIndent := childIndent
  padding := writePadding (w0 rep srt).toWorld
/-- What the printers call -/
def hS (n : Nat) (f : Fmt) : Meths2 Heap Obj := { hS0 rep srt n f with
  formatItems := formatItemsP (w0 rep srt).toWorld2 (hS0 rep srt n f) (n + 1)
  dictItems := dictItemsP (w0 rep srt).toWorld2 (hS0 rep srt n f) (n + 1) }
/-- The table -/
def hTable (n : Nat) (f : Fmt) : Obj → Option Fmt
  | .val (.str t) => some fun _ st i a c l => strP (w0 rep srt).toWorld2 (hS rep srt n f) rep t ⟨st, i, a, c, l⟩
  | .val (.list _) => some fun o st i a c l => listP (w0 rep srt).toWorld2 (hS rep srt n f) o ⟨st, i, a, c, l⟩
  | .val (.tup _) => some fun o st i a c l => tupleP (w0 rep srt).toWorld2 (hS rep srt n f) o ⟨st, i, a, c, l⟩
  | .val (.dict _) => some fun o st i a c l => dictP (w0 rep srt).toWorld2 (hS rep srt n f) o ⟨st, i, a, c, l⟩
  | _ => none
/-- `_format` -/
def hFmt : Nat → Fmt
  | 0 => fun _ _ _ _ _ _ => stop
  | n + 1 => formatMB (hW rep srt (hTable rep srt n (hFmt n))).toWorld { hM1 rep srt (n + 1) with repr := hRepr rep srt (n + 1) }
/-- `pformat` -/
def hPformat (n : Nat) (v : Val) : HM Obj := pformatB (w0 rep srt).toWorld { hM1 rep srt n with format_ := hFmt rep srt n } (.val v)
end

/-- `n` bounds the nesting and the length of every container. -/
def Small : Nat → Val → Prop
  | 0, _ => False
  | n + 1, v => match v with
    | .atom _ | .str _ => True
    | .list l | .tup l => l.length ≤ n ∧ ∀ x ∈ l, Small n x
    | .dict l => l.length ≤ n ∧ ∀ x ∈ l, Small n x.1 ∧ Small n x.2

/-! ### Steps -/

/-- What stays: `_expand`, `_compact`, `_depth`, and the iterators `L`. -/
def Keeps (L : List (List Obj)) (s s' : PS Heap Obj) : Prop := s'.expand = s.expand ∧ s'.compact = s.compact ∧ s'.depth = s.depth ∧ L <+: s'.u.its
/-- `m` ends with a value, and has written a text. -/
def Does {α : Type} (L : List (List Obj)) (m : HM α) (s : PS Heap Obj) (Q : α → T → Prop) : Prop := ∃ a t s', m s = (.ok a, s') ∧ s'.u.out = s.u.out ++ t ∧ Keeps L s s' ∧ Q a t

section
variable {α β : Type} {L L1 : List (List Obj)} {s : PS Heap Obj}
theorem does_bind {m : HM α} {f : α → HM β} {Q : β → T → Prop} {P : α → T → Prop} (h : Does L1 m s P)
    (k : ∀ a t s1, Keeps L1 s s1 → P a t → Does L (f a) s1 fun b u => Q b (t ++ u)) : Does L (m >>= f) s Q := by
  obtain ⟨a, t, s1, e, o, hk, p⟩ := h
  obtain ⟨b, u, s2, e2, o2, hk2, q⟩ := k a t s1 hk p
  refine ⟨b, t ++ u, s2, ?_, by rw [o2, o, List.append_assoc], ⟨hk2.1.trans hk.1, hk2.2.1.trans hk.2.1, hk2.2.2.1.trans hk.2.2.1, hk2.2.2.2⟩, q⟩
  rw [bind_run, e]; exact e2
theorem does_mono {m : HM α} {Q Q' : α → T → Prop} (h : Does L1 m s Q) (hl : L <+: L1) (k : ∀ a t, Q a t → Q' a t) : Does L m s Q' := by
  obtain ⟨a, t, s1, e, o, hk, p⟩ := h
  exact ⟨a, t, s1, e, o, ⟨hk.1, hk.2.1, hk.2.2.1, hl.trans hk.2.2.2⟩, k _ _ p⟩
/-- A step that gives a value and changes nothing -/
theorem does_silent {m : HM α} {f : α → HM β} {Q : β → T → Prop} {a : α} (e : m s = (.ok a, s)) (h : Does L (f a) s Q) : Does L (m >>= f) s Q := by
  obtain ⟨b, u, s2, e2, r⟩ := h
  exact ⟨b, u, s2, by rw [bind_run, e]; exact e2, r⟩
theorem does_pure {a : α} {Q : α → T → Prop} (hl : L <+: s.u.its) (h : Q a []) : Does L (pure a : HM α) s Q := ⟨a, [], s, rfl, by simp, ⟨rfl, rfl, rfl, hl⟩, h⟩
theorem does_ite {c : Prop} [Decidable c] {a b : HM α} {Q : α → T → Prop} (h : c → Does L a s Q) (h' : ¬c → Does L b s Q) : Does L (if c then a else b) s Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem does_last {m : HM α} {Q : α → T → Prop} (h : Does L m s Q) : Does L (m >>= pure) s Q := by
  obtain ⟨a, t, s1, e, r⟩ := h; exact ⟨a, t, s1, by rw [bind_run, e]; rfl, r⟩
end

section
variable {rep : T → T} {srt : List (Val × Val) → List (Val × Val)} {D : Obj → Option (Obj → Obj → Int → Int → Obj → Int → HM Unit)} {L : List (List Obj)} {s : PS Heap Obj}

theorem ws_nil : WS [] := nofun
theorem ws_app {a b : T} (h : WS a) (h' : WS b) : WS (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)
theorem ws_spaces (n : Int) : WS (spaces n) := fun c hc => .inl (List.eq_of_mem_replicate hc)
theorem ws_nl (n : Int) : WS ([10] ++ spaces n) := ws_app (fun c hc => .inr (by simpa using hc)) (ws_spaces n)

theorem do_write (st : Obj) (t : T) (hl : L <+: s.u.its) : Does L ((hW rep srt D).write st (.text t)) s fun _ u => u = t := ⟨(), t, _, rfl, rfl, ⟨rfl, rfl, rfl, hl⟩, rfl⟩
theorem do_wr (st : Obj) (t : T) (hl : L <+: s.u.its) : Does L (wr (hW rep srt D).toWorld2 st t) s fun _ u => u = t := do_write st t hl
theorem do_start (n : Nat) (f : Fmt) (st : Obj) (t : T) (i : Int) (hl : L <+: s.u.its) : Does L (wrStart (hW rep srt D).toWorld2 (hS rep srt n f) st t i) s fun _ u => ∃ w, WS w ∧ u = t ++ w := by
  have : (hS rep srt n f).blockStart t i s = (.ok (if s.expand = true then t ++ [10] ++ spaces i else t), s) := by
    show blockStart t i s = _; unfold blockStart; rw [bind_run]; show (if s.expand = true then _ else _ : HM T) s = _; split <;> rfl
  refine does_silent this (does_mono (do_wr st _ hl) (List.prefix_refl _) ?_)
  rintro _ u rfl
  split
  · exact ⟨_, ws_nl i, by simp⟩
  · exact ⟨[], ws_nil, by simp⟩
theorem do_end (n : Nat) (f : Fmt) (st : Obj) (t : T) (i : Int) (hl : L <+: s.u.its) : Does L (wrEnd (hW rep srt D).toWorld2 (hS rep srt n f) st t i) s fun _ u => ∃ w, WS w ∧ u = w ++ t := by
  have : (hS rep srt n f).blockEnd t i s = (.ok (if s.expand = true then [10] ++ spaces i ++ t else t), s) := by
    show blockEnd t i s = _; unfold blockEnd; rw [bind_run]; show (if s.expand = true then _ else _ : HM T) s = _; split <;> rfl
  refine does_silent this (does_mono (do_wr st _ hl) (List.prefix_refl _) ?_)
  rintro _ u rfl
  split
  · exact ⟨_, ws_nl i, by simp⟩
  · exact ⟨[], ws_nil, by simp⟩
theorem do_pad (st : Obj) (hl : L <+: s.u.its) : Does L (writePadding (w0 rep srt).toWorld st) s fun _ u => WS u := by
  unfold writePadding
  refine does_silent (a := s.expand) rfl ?_
  split <;> refine does_silent (a := s.indentPer) rfl ?_ <;> split
  · exact does_mono (do_write st _ hl) (List.prefix_refl _) fun _ _ e => e ▸ ws_spaces _
  · exact does_pure hl ws_nil
  · exact does_mono (do_write st _ hl) (List.prefix_refl _) fun _ _ e => e ▸ ws_spaces _
  · exact does_pure hl ws_nil

/-! ### Iterators -/

theorem get_mid {L : List (List Obj)} {r : List Obj} {l : List (List Obj)} (h : L ++ [r] <+: l) : l[L.length]? = some r := by
  obtain ⟨x, rfl⟩ := h; simp
theorem set_mid {L : List (List Obj)} {r r' : List Obj} {l : List (List Obj)} (h : L ++ [r] <+: l) : L ++ [r'] <+: l.set L.length r' := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨x, ?_⟩
  simp
theorem do_next {L2 : List (List Obj)} {β : Type} {f : Option Obj → HM β} {Q : β → T → Prop} {x : Obj} {r : List Obj} (h : L ++ [x :: r] <+: s.u.its)
    (k : ∀ s', L ++ [r] <+: s'.u.its → s'.expand = s.expand → s'.compact = s.compact → s'.depth = s.depth → Does L2 (f (some x)) s' Q) :
    Does L2 ((hW rep srt D).next (.it L.length) >>= f) s Q := by
  have e : (hW rep srt D).next (.it L.length) s = (.ok (some x), { s with u := { s.u with its := s.u.its.set L.length r } }) := by
    show (match s.u.its[L.length]? with | some (x :: r) => _ | _ => _) = _
    rw [get_mid h]
  obtain ⟨b, u, s2, e2, o, hk⟩ := k { s with u := { s.u with its := s.u.its.set L.length r } } (set_mid h) rfl rfl rfl
  exact ⟨b, u, s2, by rw [bind_run, e]; exact e2, o, hk⟩
theorem do_stop {L2 : List (List Obj)} {β : Type} {f : Option Obj → HM β} {Q : β → T → Prop} (h : L ++ [[]] <+: s.u.its) (k : Does L2 (f none) s Q) :
    Does L2 ((hW rep srt D).next (.it L.length) >>= f) s Q := by
  refine does_silent ?_ k
  show (match s.u.its[L.length]? with | some (x :: r) => _ | _ => _) = _
  rw [get_mid h]
theorem do_iter {β : Type} {f : Obj → HM β} {Q : β → T → Prop} {o : Obj}
    (k : ∀ s', s.u.its ++ [elems o] <+: s'.u.its → s'.expand = s.expand → s'.compact = s.compact → s'.depth = s.depth → Does s.u.its (f (.it s.u.its.length)) s' Q) :
    Does s.u.its ((hW rep srt D).iter o >>= f) s Q := by
  obtain ⟨b, u, s2, e2, o2, hk⟩ := k { s with u := { s.u with its := s.u.its ++ [elems o] } } (List.prefix_refl _) rfl rfl rfl
  exact ⟨b, u, s2, by rw [bind_run]; exact e2, o2, hk⟩

/-! ### `_format_items` and `_format_dict_items` -/

theorem ws_items {α : Type} {P : α → T → Prop} {l : List α} {z w : T} (hw : WS w) (h : Items' P l z) : Items' P l (w ++ z) := by
  cases h with
  | nil h => exact .nil (ws_app hw h)
  | last h p h' => have := Items'.last (ws_app hw h) p h'; simpa using this
  | cons h p h' r => have := Items'.cons (ws_app hw h) p h' r; simpa using this
theorem items_ws {α : Type} {P : α → T → Prop} {w : T} (hw : WS w) : ∀ {l : List α} {z : T}, Items' P l z → Items' P l (z ++ w)
  | _, _, .nil h => .nil (ws_app h hw)
  | _, _, .last h p h' => by have := Items'.last h p (ws_app h' hw); simpa using this
  | _, _, .cons h p h' r => by have := Items'.cons h p h' (items_ws hw r); simpa using this
theorem lits_reads {b : Bool} {t : T} {v : Val} (h : Reads rep false t v) : Reads rep b t v := by
  generalize hb : false = c at h
  cases h with
  | atom => exact .atom
  | lit => exact .lit
  | lits => cases hb
  | paren a b c => exact .paren a b c
  | list a => exact .list a
  | tup a b => exact .tup a b
  | one a b c d => exact .one a b c d
  | dict a b => exact .dict a b

/-- What the printer is assumed to be. -/
def Good (s : PS Heap Obj) : Prop := s.depth = .none ∧ ¬(s.compact = true ∧ s.expand = true)
theorem Good.keep {L1 : List (List Obj)} {s' : PS Heap Obj} (h : Good s) (k : Keeps L1 s s') : Good s' := by
  obtain ⟨a, b, c, _⟩ := k; unfold Good; rw [a, b, c]; exact h
def FmtOK (rep : T → T) (n : Nat) (f : Fmt) : Prop := ∀ v st i a c l s, Small n v → Good s → 0 ≤ a → 0 ≤ l → Does s.u.its (f (.val v) st i a c l) s fun _ t => Reads rep (decide (l ≠ 0)) t v
def RepOK (rep : T → T) (r : Obj → Obj → Int → HM Obj) (n : Nat) : Prop := ∀ v c l s, Small n v → Good s → Does s.u.its (r (.val v) c l) s fun o t => t = [] ∧ ∃ u, o = .text u ∧ Reads rep false u v

/-- Behind an item: a comma and white space. -/
def Sep (d : T) : Prop := ∃ w, WS w ∧ d = [44] ++ w
theorem sep_nl (i : Int) : Sep (cs ",\n" ++ spaces i) := ⟨[10] ++ spaces i, ws_nl i, by simp [cs]⟩
theorem sep_ne {d : T} (h : Sep d) : d ≠ [] := by obtain ⟨w, _, rfl⟩ := h; simp
abbrev RT (rep : T → T) (x : Val) (t : T) : Prop := Reads rep true t x

/-- What a pass of `_format_items` writes: `delim`, or a new line in its place, and an item; and what it leaves for the next. -/
def PassQ (rep : T → T) (dl : T) (ex : Bool) (x : Val) (r : List Val) (o : Option (It Obj)) (u : T) : Prop := ∃ d t e, u = d ++ t ++ e ∧ (dl = [] → d = []) ∧ (Sep dl → Sep d) ∧ RT rep x t ∧
  match r with
  | [] => o = none ∧ e = if ex = true then [44] else []
  | y :: _ => e = [] ∧ ∃ v', o = some v' ∧ v'.ent = .val y ∧ Sep v'.delim
theorem do_pass {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) (i : Int) {x : Val} {r : List Val}
    (hx : Small n x) (hg : Good s) {v : It Obj} (hv : v.ent = .val x) (hd : v.delim = [] ∨ Sep v.delim) (h : L ++ [r.map .val] <+: s.u.its) :
    Does (L ++ [r.tail.map .val]) (itemsPass (w0 rep srt).toWorld2 (hS0 rep srt n f) p i (.it L.length) v) s (PassQ rep v.delim s.expand x r) := by
  have hlv' : decide (p.level ≠ 0) = true := by simp; omega
  obtain ⟨ent, dl, w0', m0⟩ := v
  dsimp only at hv hd ⊢
  subst hv
  -- `write(delim)`, the item by `_format`, and what follows
  have plain : ∀ (s' : PS Heap Obj) (d : T) (nxt : Option Obj) (w max : Int), Good s' → s'.expand = s.expand → L ++ [r.tail.map .val] <+: s'.u.its → nxt = (r.head?.map .val) →
      (dl = [] → d = []) → (Sep dl → Sep d) →
      Does (L ++ [r.tail.map .val]) (do
        wr (w0 rep srt).toWorld2 p.st d
        (hS0 rep srt n f).format_ (.val x) { p with indent := i, allowance := if nxt.isNone = true then p.allowance else 1 }
        if nxt.isNone = true then
          if (← get (·.expand)) = true then
            wr (w0 rep srt).toWorld2 p.st [44]
            return none
          else return none
        else return nxt.map fun x => (⟨x, cs ",\n" ++ spaces i, w, max⟩ : It Obj)) s' (PassQ rep dl s.expand x r) := by
    intro s' d nxt w max g ex hl hn h1 h2
    refine does_bind (do_wr p.st d hl) fun _ u1 s1 k1 e1 => ?_
    subst e1
    have a0 : (0 : Int) ≤ (if nxt.isNone = true then p.allowance else 1) := by split <;> omega
    refine does_bind (hf x p.st i _ p.ctx p.level s1 hx (g.keep k1) a0 (by omega)) fun _ t s2 k2 ht => ?_
    rw [hlv'] at ht
    have hl2 := k1.2.2.2.trans k2.2.2.2
    cases r with
    | nil =>
      subst hn
      simp only [List.head?_nil, Option.map_none, Option.isNone_none, if_true]
      refine does_silent (a := s2.expand) rfl ?_
      have ee : s2.expand = s.expand := by rw [k2.1, k1.1, ex]
      rw [ee]
      split
      · rename_i he
        refine does_bind (do_wr p.st _ hl2) fun _ _ s3 k3 e3 => ?_
        subst e3
        exact does_pure k3.2.2.2 ⟨u1, t, [44], by simp, h1, h2, ht, rfl, by simp [he]⟩
      · rename_i he; exact does_pure hl2 ⟨u1, t, [], by simp, h1, h2, ht, rfl, by simp [he]⟩
    | cons y q =>
      subst hn
      simp only [List.head?_cons, Option.map_some, Option.isNone_some, Bool.false_eq_true, if_false]
      exact does_pure hl2 ⟨u1, t, [], by simp, h1, h2, ht, rfl, _, rfl, rfl, sep_nl i⟩
  -- behind `next`
  have rest : ∀ (nxt : Option Obj) (s' : PS Heap Obj), Good s' → s'.expand = s.expand → L ++ [r.tail.map .val] <+: s'.u.its → nxt = (r.head?.map .val) → Does (L ++ [r.tail.map .val])
      (itemsRest (w0 rep srt).toWorld2 (hS0 rep srt n f) p i ⟨.val x, dl, w0', m0⟩ nxt) s' (PassQ rep dl s.expand x r) := by
    intro nxt s' g ex hl hn
    unfold itemsRest
    dsimp only
    refine does_silent (a := s'.compact) rfl ?_
    split
    · rename_i hc
      have he : s.expand = false := by
        cases h : s.expand with
        | false => rfl
        | true => exact absurd ⟨hc, by rw [ex, h]⟩ g.2
      refine does_bind (hr x p.ctx p.level s' hx g) fun o t s1 k1 e1 => ?_
      obtain ⟨rfl, u, rfl, hu⟩ := e1
      refine does_silent (a := (u.length : Int)) rfl ?_
      have hd1 : ∀ (c : Prop) [Decidable c], dl = [] → (if c ∧ dl ≠ [] then cs ",\n" ++ spaces i else dl) = [] := fun c _ e => by simp [e]
      have hd2 : ∀ (c : Prop) [Decidable c], Sep dl → Sep (if c ∧ dl ≠ [] then cs ",\n" ++ spaces i else dl) := fun c _ e => by
        split
        · exact sep_nl i
        · exact e
      have hl1 := hl.trans k1.2.2.2
      refine does_ite (fun _ => ?_) fun _ => ?_
      · refine does_bind (do_wr p.st _ hl1) fun _ u2 s2 k2 e2 => ?_
        refine does_bind (do_write p.st u k2.2.2.2) fun _ u3 s3 k3 e3 => ?_
        refine does_pure k3.2.2.2 ⟨u2, u, [], by rw [e3]; simp, fun h => by rw [e2]; exact hd1 _ h, fun h => by rw [e2]; exact hd2 _ h, lits_reads hu, ?_⟩
        subst hn
        cases r with
        | nil => simp [he]
        | cons y q => exact ⟨rfl, _, rfl, rfl, [32], fun c hc => .inl (by simpa using hc), by simp [cs]⟩
      · exact plain s1 _ nxt _ _ (g.keep k1) (by rw [k1.1, ex]) hl1 hn (hd1 _) (hd2 _)
    · exact plain s' _ nxt _ _ g ex hl hn id id
  unfold itemsPass
  cases r with
  | nil => exact do_stop h (rest none s hg rfl h rfl)
  | cons y q => exact do_next h fun s' hl e1 e2 e3 => rest _ s' (by unfold Good; rw [e1, e2, e3]; exact hg) e1 hl rfl

theorem do_items {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) (i : Int) :
    ∀ (r : List Val) (k : Nat) (x : Val) (s : PS Heap Obj) (v : It Obj), r.length < k → Small n x → (∀ y ∈ r, Small n y) → Good s → v.ent = .val x → (v.delim = [] ∨ Sep v.delim) →
      L ++ [r.map .val] <+: s.u.its → Does L (itemsLoop (w0 rep srt).toWorld2 (hS0 rep srt n f) p i (.it L.length) k v) s fun _ u => ∃ d z, u = d ++ z ∧ (v.delim = [] → d = []) ∧
        (Sep v.delim → Sep d) ∧ Items' (RT rep) (x :: r) z ∧ (r = [] → ∃ t, RT rep x t ∧ z = t ++ if s.expand = true then [44] else [])
  | _, 0, _, _, _, hk, _, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | [], k + 1, x, s, v, _, hx, _, hg, hv, hd, h => by
    rw [itemsLoop]
    refine does_bind (do_pass hf hr ha hlv i hx hg hv hd h) fun o u s1 k1 q => ?_
    obtain ⟨d, t, e, rfl, h1, h2, h3, rfl, rfl⟩ := q
    refine does_pure ((List.prefix_append _ _).trans k1.2.2.2) ⟨d, t ++ if s.expand = true then [44] else [], by simp, h1, h2, ?_, fun _ => ⟨t, h3, rfl⟩⟩
    split
    · have := Items'.cons ws_nil h3 ws_nil (.nil ws_nil); simpa using this
    · have := Items'.last ws_nil h3 ws_nil; simpa using this
  | y :: q, k + 1, x, s, v, hk, hx, hy, hg, hv, hd, h => by
    rw [itemsLoop]
    refine does_bind (do_pass hf hr ha hlv i hx hg hv hd h) fun o u s1 k1 z => ?_
    obtain ⟨d, t, e, rfl, h1, h2, h3, rfl, v', rfl, h5, h6⟩ := z
    refine does_mono (do_items hf hr ha hlv i q k y s1 v' (by simp at hk; omega) (hy y (by simp)) (fun a b => hy a (by simp [b])) (hg.keep k1) h5 (.inr h6) k1.2.2.2) (List.prefix_refl _) ?_
    rintro _ u ⟨d', z, rfl, _, g2, g3, _⟩
    obtain ⟨w, hw, rfl⟩ := g2 h6
    refine ⟨d, t ++ [44] ++ (w ++ z), by simp, h1, h2, ?_, nofun⟩
    have := Items'.cons ws_nil h3 ws_nil (ws_items hw g3); simpa using this

theorem do_formatItems {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) {o : Obj} {l : List Val}
    (ho : elems o = l.map .val) (hl : l.length ≤ n) (hs : ∀ x ∈ l, Small n x) (hg : Good s) :
    Does s.u.its ((hS rep srt n f).formatItems o p) s fun _ u => Items' (RT rep) l u ∧ ∀ x, l = [x] → ∃ w t, WS w ∧ RT rep x t ∧ u = w ++ t ++ if s.expand = true then [44] else [] := by
  show Does _ (formatItemsP _ _ _ _ _) s _
  unfold formatItemsP
  refine does_silent (a := s.indentPer) rfl ?_
  refine does_bind (do_pad p.st (List.prefix_refl _)) fun _ w s1 k1 hw => ?_
  refine does_silent (a := s1.width) rfl ?_
  refine does_mono (L1 := s1.u.its) (Q := fun _ u => Items' (RT rep) l (w ++ u) ∧ ∀ x, l = [x] → ∃ t, RT rep x t ∧ u = t ++ if s.expand = true then [44] else []) ?_ k1.2.2.2 ?_
  · refine do_iter fun s2 h2 e1 e2 e3 => ?_
    rw [ho] at h2
    cases l with
    | nil => exact do_stop h2 (does_pure ((List.prefix_append _ _).trans h2) ⟨by simpa using Items'.nil hw, nofun⟩)
    | cons x r =>
      refine do_next h2 fun s3 h3 e1' e2' e3' => ?_
      have g3 : Good s3 := by unfold Good; rw [e1', e2', e3', e1, e2, e3]; exact hg.keep k1
      refine does_mono (do_items hf hr ha hlv _ r (n + 1) x s3 ⟨.val x, [], _, _⟩ (by simp at hl; omega) (hs x (by simp)) (fun y hy => hs y (by simp [hy])) g3 rfl (.inl rfl) h3) (List.prefix_refl _) ?_
      rintro _ u ⟨d, z, rfl, h1, _, h4, h5⟩
      obtain rfl := h1 rfl
      refine ⟨ws_items hw h4, fun y hy => ?_⟩
      simp only [List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have : s3.expand = s.expand := by rw [e1', e1, k1.1]
      rw [← this]; exact h5 rfl
  · rintro _ u ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := h2 x hx
    exact ⟨w, t, hw, ht, by simp⟩

theorem do_child {n : Nat} {f : Fmt} (hf : FmtOK rep n f) {v : Val} {p : Pos Obj} (k : Int) (hv : Small n v) (hg : Good s) (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) :
    Does s.u.its ((hS0 rep srt n f).formatChild (.val v) p k) s fun _ t => RT rep v t := by
  show Does _ (formatChild _ _ _ _ _ _ _ _) s _
  unfold formatChild
  refine does_silent (a := s.expand) rfl ?_
  have hlv' : decide (p.level ≠ 0) = true := by simp; omega
  have key : ∀ s' : PS Heap Obj, s'.u = s.u → s'.expand = s.expand → s'.compact = s.compact → s'.depth = s.depth →
      Does s.u.its (finallyX (f (.val v) p.st p.indent p.allowance p.ctx p.level) (put fun s => { s with pending := 0 })) s' fun _ t => RT rep v t := fun s' e0 e1 e2 e3 => by
    obtain ⟨a, t, s1, e, o, hk, q⟩ := hf v p.st p.indent p.allowance p.ctx p.level s' hv (by unfold Good; rw [e1, e2, e3]; exact hg) ha (by omega)
    rw [hlv'] at q
    refine ⟨a, t, { s1 with pending := 0 }, by unfold finallyX; rw [e]; rfl, o, ⟨hk.1, hk.2.1, hk.2.2.1, e0 ▸ hk.2.2.2⟩, q⟩
  split
  · obtain ⟨a, t, s1, e, o, hk, q⟩ := key { s with pending := k } rfl rfl rfl rfl
    exact ⟨a, t, s1, e, o, hk, q⟩
  · exact key s rfl rfl rfl rfl

/-- The loop of `_format_dict_items` -/
theorem do_entries {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) (i m : Int) :
    ∀ (r : List (Val × Val)) (k : Nat) (j : Int) (s : PS Heap Obj), r.length < k → (∀ y ∈ r, Small n y.1 ∧ Small n y.2) → Good s → j + r.length = m + 1 →
      L ++ [r.map fun p => .pair p.1 p.2] <+: s.u.its →
      Does L (eachItem (w0 rep srt).toWorld2 (dictItem (w0 rep srt).toWorld2 (hS0 rep srt n f) p i) m (.it L.length) k j) s fun _ u => Items' (Entry (RT rep)) r u
  | _, 0, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | [], k + 1, j, s, _, _, _, _, h => by
    rw [eachItem]
    exact do_stop h (does_pure ((List.prefix_append _ _).trans h) (.nil ws_nil))
  | (x, y) :: q, k + 1, j, s, hk, hy, hg, hj, h => by
    rw [eachItem]
    refine do_next h fun s1 h1 e1 e2 e3 => ?_
    have g1 : Good s1 := by unfold Good; rw [e1, e2, e3]; exact hg
    have one : Does s1.u.its (dictItem (w0 rep srt).toWorld2 (hS0 rep srt n f) p i (decide (j = m)) (.pair x y)) s1 fun _ u => ∃ t e, u = t ++ e ∧ Entry (RT rep) (x, y) t ∧
        if j = m then e = [] ∨ e = [44] else Sep e := by
      unfold dictItem
      refine does_silent (a := (.val x, .val y)) rfl ?_
      dsimp only
      refine does_bind (hr x p.ctx p.level s1 (hy (x, y) (by simp)).1 g1) fun o t s2 k2 q2 => ?_
      obtain ⟨rfl, a, ea, ha'⟩ := q2; subst ea
      refine does_bind (do_write p.st a (List.prefix_refl _)) fun _ _ s3 k3 q3 => ?_
      replace q3 := q3.symm; subst q3
      refine does_bind (do_wr p.st _ (List.prefix_refl _)) fun _ _ s4 k4 q4 => ?_
      subst q4
      refine does_silent (a := (a.length : Int)) rfl ?_
      have hc : childIndent i ((a.length : Int) + 2) s4 = (.ok (if s4.expand = true then i else i + ((a.length : Int) + 2)), s4) := by
        unfold childIndent; rw [bind_run]; show (if s4.expand = true then _ else _ : HM Int) s4 = _; split <;> rfl
      refine does_silent hc ?_
      refine does_silent (a := (a.length : Int)) rfl ?_
      have a0 : (0 : Int) ≤ (if decide (j = m) = true then p.allowance else 1) := by split <;> omega
      refine does_bind (do_child hf _ (hy (x, y) (by simp)).2 (((g1.keep k2).keep k3).keep k4) (p := { p with indent := _, allowance := if decide (j = m) = true then p.allowance else 1 }) a0 hlv) fun _ c s5 k5 q5 => ?_
      have hl := (k2.2.2.2.trans k3.2.2.2).trans (k4.2.2.2.trans k5.2.2.2)
      have ent : Entry (RT rep) (x, y) (a ++ [58] ++ [32] ++ c) := .mk (lits_reads ha') (fun c hc => .inl (by simpa using hc)) q5
      unfold delim
      by_cases hjm : j = m
      · simp only [hjm, decide_true, Bool.true_eq_false, if_false, if_true]
        refine does_silent (a := s5.expand) rfl ?_
        split
        · exact does_mono (do_wr p.st _ hl) (List.prefix_refl _) fun _ _ e => ⟨_, [44], by subst e; simp [cs], ent, .inr rfl⟩
        · exact does_pure hl ⟨_, [], by simp [cs], ent, .inl rfl⟩
      · simp only [hjm, decide_false, if_true, if_false]
        exact does_mono (do_wr p.st _ hl) (List.prefix_refl _) fun _ _ e => ⟨_, _, by subst e; simp [cs]; rfl, ent, by simpa [cs] using sep_nl i⟩
    refine does_bind (does_mono one h1 fun _ _ q => q) fun _ u s2 k2 q2 => ?_
    obtain ⟨t, e, rfl, ht, he⟩ := q2
    refine does_mono (do_entries hf hr ha hlv i m q k (j + 1) s2 (by simp at hk; omega) (fun a b => hy a (by simp [b])) (g1.keep k2) (by simp at hj; omega) k2.2.2.2) (List.prefix_refl _) fun _ z hz => ?_
    by_cases hjm : j = m
    · have : q = [] := by cases q with
        | nil => rfl
        | cons a b => simp at hj; omega
      subst this
      rw [if_pos hjm] at he
      cases hz with
      | nil hw =>
        rcases he with rfl | rfl
        · have := Items'.last ws_nil ht hw; simpa using this
        · have := Items'.cons ws_nil ht ws_nil (.nil hw); simpa using this
    · rw [if_neg hjm] at he
      obtain ⟨w, hw, rfl⟩ := he
      have := Items'.cons ws_nil ht ws_nil (ws_items hw hz); simpa using this

/-! ### The printers -/

theorem do_list {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) {l : List Val} {b : Bool}
    (hl : l.length ≤ n) (hs : ∀ x ∈ l, Small n x) (hg : Good s) : Does s.u.its (listP (w0 rep srt).toWorld2 (hS rep srt n f) (.val (.list l)) p) s fun _ t => Reads rep b t (.list l) := by
  unfold listP
  refine does_bind (do_start n f p.st [91] p.indent (List.prefix_refl _)) fun _ _ s1 k1 h1 => ?_
  obtain ⟨w, hw, rfl⟩ := h1
  refine does_bind (does_mono (do_formatItems hf hr (o := .val (.list l)) (p := { p with allowance := p.allowance + 1 }) (by show 0 ≤ p.allowance + 1; omega) hlv rfl hl hs (hg.keep k1))
    k1.2.2.2 fun _ _ q => q) fun _ u s2 k2 h2 => ?_
  refine does_mono (do_end n f p.st [93] p.indent k2.2.2.2) (List.prefix_refl _) ?_
  rintro _ _ ⟨w', hw', rfl⟩
  have := Reads.list (rep := rep) (b := b) (ws_items hw (items_ws hw' h2.1))
  simpa using this
theorem do_tup {n : Nat} {f : Fmt} (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level) {l : List Val} {b : Bool}
    (hl : l.length ≤ n) (hs : ∀ x ∈ l, Small n x) (hg : Good s) : Does s.u.its (tupleP (w0 rep srt).toWorld2 (hS rep srt n f) (.val (.tup l)) p) s fun _ t => Reads rep b t (.tup l) := by
  unfold tupleP
  refine does_bind (do_start n f p.st [40] p.indent (List.prefix_refl _)) fun _ _ s1 k1 h1 => ?_
  obtain ⟨w, hw, rfl⟩ := h1
  refine does_silent (a := (l.length : Int)) rfl ?_
  suffices key : ∀ one : Bool, one = (decide (l.length = 1) && !s1.expand) → Does s.u.its (do
      let e : T := if one = true then cs ",)" else cs ")"
      (hS rep srt n f).formatItems (.val (.tup l)) { p with allowance := p.allowance + e.length }
      wrEnd (w0 rep srt).toWorld2 (hS rep srt n f) p.st e p.indent) s1 fun _ u => Reads rep b ([40] ++ w ++ u) (.tup l) from
    does_ite (fun h => does_silent (a := !s1.expand) rfl (key _ (by simp [show l.length = 1 by omega]))) fun h => key false (by simp [show l.length ≠ 1 by omega])
  rintro _ rfl
  dsimp only
  generalize hc : (if (decide (l.length = 1) && !s1.expand) = true then cs ",)" else cs ")") = e
  refine does_bind (does_mono (do_formatItems hf hr (o := .val (.tup l)) (p := { p with allowance := p.allowance + e.length }) (by show 0 ≤ p.allowance + (e.length : Int); omega) hlv rfl hl hs (hg.keep k1))
    k1.2.2.2 fun _ _ q => q) fun _ u s2 k2 h2 => ?_
  refine does_mono (do_end n f p.st e p.indent k2.2.2.2) (List.prefix_refl _) ?_
  rintro _ _ ⟨w', hw', rfl⟩
  by_cases h : l.length = 1
  · match l, h with
    | [x], _ =>
      obtain ⟨w1, t, hw1, ht, rfl⟩ := h2.2 x rfl
      cases hx : s1.expand with
      | true =>
        simp only [hx] at hc ⊢; subst hc
        have := Reads.one (rep := rep) (b := b) (ws_app hw hw1) ht ws_nil hw'
        simpa [cs] using this
      | false =>
        simp only [hx] at hc ⊢; subst hc
        have := Reads.one (rep := rep) (b := b) (ws_app hw hw1) ht hw' ws_nil
        simpa [cs] using this
  · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, if_false] at hc; subst hc
    have := Reads.tup (rep := rep) (b := b) h (ws_items hw (items_ws hw' h2.1))
    simpa [cs] using this
theorem do_dict {n : Nat} {f : Fmt} (hp : ∀ l, (srt l).Perm l) (hf : FmtOK rep n f) (hr : RepOK rep (hRepr rep srt n) n) {p : Pos Obj} (ha : 0 ≤ p.allowance) (hlv : 1 ≤ p.level)
    {l : List (Val × Val)} {b : Bool} (hl : l.length ≤ n) (hs : ∀ x ∈ l, Small n x.1 ∧ Small n x.2) (hg : Good s) :
    Does s.u.its (dictP (w0 rep srt).toWorld2 (hS rep srt n f) (.val (.dict l)) p) s fun _ t => Reads rep b t (.dict l) := by
  unfold dictP
  refine does_bind (do_start n f p.st [123] p.indent (List.prefix_refl _)) fun _ _ s1 k1 h1 => ?_
  obtain ⟨w, hw, rfl⟩ := h1
  refine does_bind (do_pad (srt := srt) p.st k1.2.2.2) fun _ w1 s2 k2 hw1 => ?_
  refine does_silent (a := (l.length : Int)) rfl ?_
  split
  · rename_i h0
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    refine does_mono (do_end n f p.st [125] p.indent k2.2.2.2) (List.prefix_refl _) ?_
    rintro _ _ ⟨w', hw', rfl⟩
    have := Reads.dict (rep := rep) (b := b) (.refl _) (.nil (ws_app hw (ws_app hw1 hw')))
    simpa using this
  · obtain ⟨l', hp', e⟩ : ∃ l', l'.Perm l ∧ itemsOf (w0 rep srt).toWorld2 (.val (.dict l)) s2 = (.ok (.items l'), s2) := by
      unfold itemsOf
      cases h : truthy s2.sort with
      | true => exact ⟨srt l, hp l, by rw [bind_run]; show (if truthy s2.sort = true then _ else _ : HM Obj) s2 = _; rw [h]; rfl⟩
      | false => exact ⟨l, .refl _, by rw [bind_run]; show (if truthy s2.sort = true then _ else _ : HM Obj) s2 = _; rw [h]; rfl⟩
    refine does_silent e ?_
    refine does_bind (P := fun _ u => Items' (Entry (RT rep)) l' u) (L1 := s2.u.its) ?_ fun _ u s3 k3 h3 => ?_
    · show Does _ (dictItemsP _ _ _ _ _) s2 _
      unfold dictItemsP
      refine does_silent (a := s2.indentPer) rfl ?_
      refine does_silent (a := (l'.length : Int)) rfl ?_
      refine do_iter fun s3 h3 e1 e2 e3 => ?_
      have g2 : Good s2 := (hg.keep k1).keep k2
      refine do_entries hf hr (p := { p with allowance := p.allowance + 1 }) (by show 0 ≤ p.allowance + 1; omega) hlv _ _ l' (n + 1) 0 s3 (by rw [hp'.length_eq]; omega)
        (fun y hy => hs y (hp'.mem_iff.1 hy)) (by unfold Good; rw [e1, e2, e3]; exact g2) (by omega) h3
    · refine does_mono (do_end n f p.st [125] p.indent (k2.2.2.2.trans k3.2.2.2)) (List.prefix_refl _) ?_
      rintro _ _ ⟨w', hw', rfl⟩
      have := Reads.dict (rep := rep) (b := b) hp' (ws_items hw (ws_items hw1 (items_ws hw' h3)))
      simpa using this

theorem do_pieces (st : Obj) (i : Int) : ∀ (l : List T) (s : PS Heap Obj) (first : Bool), l ≠ [] → L <+: s.u.its →
    Does L (strWrite (w0 rep srt).toWorld2 rep st i first l) s fun _ u => ∃ w z, WS w ∧ (first = true → w = []) ∧ (first = false → w ≠ []) ∧ u = w ++ z ∧ Lits rep z l.flatten
  | [], _, _, h, _ => absurd rfl h
  | x :: r, s, first, _, hl => by
    rw [strWrite]
    have tail : ∀ s : PS Heap Obj, L <+: s.u.its → Does L (do wr (w0 rep srt).toWorld2 st (rep x); strWrite (w0 rep srt).toWorld2 rep st i false r) s fun _ u => Lits rep u (x :: r).flatten := fun s hl => by
      refine does_bind (do_wr st _ hl) fun _ _ s1 k1 e1 => ?_
      subst e1
      cases r with
      | nil => rw [strWrite]; exact does_pure k1.2.2.2 (by simpa using Lits.one x)
      | cons y q =>
        refine does_mono (do_pieces st i (y :: q) s1 false nofun k1.2.2.2) (List.prefix_refl _) ?_
        rintro _ _ ⟨w, z, hw, _, hne, rfl, hz⟩
        have := Lits.cons x hw (hne rfl) hz; simpa using this
    cases first with
    | true => exact does_mono (tail s hl) (List.prefix_refl _) fun _ u h => ⟨[], u, ws_nil, fun _ => rfl, nofun, rfl, h⟩
    | false =>
      refine does_bind (do_wr st _ hl) fun _ _ s1 k1 e1 => ?_
      subst e1
      exact does_mono (tail s1 k1.2.2.2) (List.prefix_refl _) fun _ u h => ⟨_, u, ws_nl i, nofun, by simp, rfl, h⟩
theorem do_str {n : Nat} {f : Fmt} {p : Pos Obj} (ha : 0 ≤ p.allowance) (t : T) :
    Does s.u.its (strP (w0 rep srt).toWorld2 (hS rep srt n f) rep t p) s fun _ u => Reads rep (decide (p.level ≠ 1)) u (.str t) := by
  have ne : ∀ {w al}, 0 ≤ al → t ≠ [] → strPieces rep w al t ≠ [] := fun h ht e => ht (by rw [← (strLaw_proven rep t _ _ h).1, e]; rfl)
  unfold strP
  split
  · exact does_mono (do_wr p.st _ (List.prefix_refl _)) (List.prefix_refl _) fun _ _ e => e ▸ .lit
  · rename_i h0
    by_cases h1 : p.level = 1
    · simp only [h1, if_true]
      have e : deeper (O := Obj) p.indent 1 s = (.ok (if s.expand = true then p.indent + s.indentPer else p.indent + 1), s) := by
        unfold deeper; rw [bind_run]; show (if s.expand = true then _ else _ : HM Int) s = _; split <;> rfl
      refine does_silent e ?_
      generalize (if s.expand = true then p.indent + s.indentPer else p.indent + 1) = i
      refine does_silent (a := s.width) rfl ?_
      split
      · rename_i h2
        rw [one_line rep h2]
        exact does_mono (do_wr p.st _ (List.prefix_refl _)) (List.prefix_refl _) fun _ _ e => e ▸ .lit
      · refine does_bind (do_start n f p.st [40] i (List.prefix_refl _)) fun _ _ s1 k1 q1 => ?_
        obtain ⟨w, hw, rfl⟩ := q1
        refine does_bind (do_pieces p.st i _ s1 true (ne (by omega) h0) k1.2.2.2) fun _ _ s2 k2 q2 => ?_
        obtain ⟨w1, z, hw1, _, _, rfl, hz⟩ := q2
        rw [(strLaw_proven rep t _ _ (by omega)).1] at hz
        unfold closeParen
        refine does_silent (a := s2.indentPer) rfl ?_
        refine does_mono (do_end n f p.st [41] _ k2.2.2.2) (List.prefix_refl _) ?_
        rintro _ _ ⟨w', hw', rfl⟩
        have := Reads.paren (b := false) (ws_app hw hw1) hz hw'
        simpa using this
    · simp only [h1, if_false]
      refine does_silent (a := p.indent) rfl ?_
      refine does_silent (a := s.width) rfl ?_
      split
      · rename_i h2
        rw [one_line rep h2]
        exact does_mono (do_wr p.st _ (List.prefix_refl _)) (List.prefix_refl _) fun _ _ e => e ▸ .lit
      · refine does_mono (does_last (do_pieces p.st p.indent _ s true (ne ha h0) (List.prefix_refl _))) (List.prefix_refl _) ?_
        rintro _ _ ⟨w1, z, _, hw1, _, rfl, hz⟩
        rw [(strLaw_proven rep t _ _ ha).1] at hz
        rw [hw1 rfl]
        exact by simpa [h1] using Reads.lits hz

/-! ### `_safe_repr` -/

def FormatOK (rep : T → T) (g : Obj → Obj → Obj → Int → HM (Tri Obj)) (n : Nat) : Prop := ∀ v c l s, Small n v → Good s →
  Does s.u.its (g (.val v) c .none l) s fun o t => t = [] ∧ ∃ u, o = (.text u, .flag true, .flag false) ∧ Reads rep false u v
inductive Each2 {α : Type} (P : α → T → Prop) : List α → List T → Prop where
  | nil : Each2 P [] []
  | cons {x t r u} : P x t → Each2 P r u → Each2 P (x :: r) (t :: u)
theorem joined {α : Type} {P Q : α → T → Prop} (h : ∀ x t, P x t → Q x t) : ∀ {l : List α} {us : List T}, Each2 P l us → Items' Q l (joinT (us.map .text))
  | _, _, .nil => .nil ws_nil
  | _, _, .cons a .nil => by have := Items'.last ws_nil (h _ _ a) ws_nil; simpa [joinT, textO] using this
  | _, _, .cons (t := t) a (.cons (t := t') (u := u) b r) => by
    have := Items'.cons ws_nil (h _ _ a) ws_nil (ws_items (w := [32]) (fun c hc => .inl (by simpa using hc)) (joined h (.cons b r)))
    simpa [joinT, textO, cs] using this

/-- The loops: every item adds a text; readable stays true and recursive false. -/
theorem do_acc {α : Type} {P : α → T → Prop} {e : α → Obj} {body : Obj → Acc Obj → HM (Acc Obj)} :
    ∀ (r : List α) (k : Nat) (a : Acc Obj) (s : PS Heap Obj), r.length < k → Good s → a.readable = .flag true → a.recursive = false → L ++ [r.map e] <+: s.u.its →
      (∀ x ∈ r, ∀ a s, Good s → a.readable = .flag true → a.recursive = false → Does s.u.its (body (e x) a) s fun a' t => t = [] ∧ a'.readable = .flag true ∧ a'.recursive = false ∧
        ∃ u, a'.comps = a.comps ++ [.text u] ∧ P x u) →
      Does L (accLoop (w0 rep srt) body (.it L.length) k a) s fun a' t => t = [] ∧ a'.readable = .flag true ∧ a'.recursive = false ∧ ∃ us, a'.comps = a.comps ++ us.map .text ∧ Each2 P r us
  | _, 0, _, _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | [], k + 1, a, s, _, _, h1, h2, h, _ => by
    rw [accLoop]
    exact do_stop h (does_pure ((List.prefix_append _ _).trans h) ⟨rfl, h1, h2, [], by simp, .nil⟩)
  | x :: q, k + 1, a, s, hk, hg, h1, h2, h, hb => by
    rw [accLoop]
    refine do_next h fun s1 l1 e1 e2 e3 => ?_
    have g1 : Good s1 := by unfold Good; rw [e1, e2, e3]; exact hg
    refine does_bind (does_mono (hb x (by simp) a s1 g1 h1 h2) l1 fun _ _ q => q) fun a' _ s2 k2 q2 => ?_
    obtain ⟨rfl, r1, r2, u, hu, pu⟩ := q2
    refine does_mono (do_acc q k a' s2 (by simp at hk; omega) (g1.keep k2) r1 r2 k2.2.2.2 fun y hy => hb y (by simp [hy])) (List.prefix_refl _) ?_
    rintro a'' _ ⟨rfl, t1, t2, us, hus, eus⟩
    exact ⟨rfl, t1, t2, u :: us, by rw [hus, hu]; simp, .cons pu eus⟩
theorem do_within {α : Type} {P : α → T → Prop} {e : α → Obj} {body : Obj → Acc Obj → HM (Acc Obj)} {o c i : Obj} {items : HM Obj} {l : List α} {k : Nat} (hi : items s = (.ok i, s))
    (he : elems i = l.map e) (hk : l.length < k) (hg : Good s) (hb : ∀ x ∈ l, ∀ a s, Good s → a.readable = .flag true → a.recursive = false → Does s.u.its (body (e x) a) s fun a' t =>
      t = [] ∧ a'.readable = .flag true ∧ a'.recursive = false ∧ ∃ u, a'.comps = a.comps ++ [.text u] ∧ P x u) :
    Does s.u.its (within (w0 rep srt) o c items body k) s fun a' t => t = [] ∧ a'.readable = .flag true ∧ a'.recursive = false ∧ ∃ us, a'.comps = us.map .text ∧ Each2 P l us := by
  unfold within
  refine does_silent (a := ()) rfl ?_
  refine does_silent hi ?_
  refine do_iter fun s1 h1 e1 e2 e3 => ?_
  rw [he] at h1
  refine does_bind (do_acc l k ⟨[], .flag true, false⟩ s1 hk (by unfold Good; rw [e1, e2, e3]; exact hg) rfl rfl h1 hb) fun a _ s2 k2 q => ?_
  obtain ⟨rfl, r1, r2, us, r3, r4⟩ := q
  refine does_silent (a := ()) rfl ?_
  exact does_pure k2.2.2.2 ⟨rfl, r1, r2, us, by simpa using r3, r4⟩

theorem format_ok (hp : ∀ l, (srt l).Perm l) {n : Nat} {g : Obj → Obj → Obj → Int → HM (Tri Obj)} (h : FormatOK rep g n) : FormatOK rep (safeReprB (w0 rep srt) g (n + 1)) (n + 1) := by
  intro v c l s hv hg
  have guarded : ∀ {deep : HM Obj} {rest : HM (Tri Obj)} {Q}, Does s.u.its rest s Q → Does s.u.its (guard (w0 rep srt) (.val v) c .none l deep rest) s Q := fun h => by
    unfold guard
    refine does_silent (a := false) rfl ?_
    exact does_silent (a := false) rfl h
  have item : ∀ x, Small n x → ∀ (a : Acc Obj) s, Good s → a.readable = .flag true → a.recursive = false → Does s.u.its (listBody (w0 rep srt) (fun x => g x c .none (l + 1)) (.val x) a) s
      fun a' t => t = [] ∧ a'.readable = .flag true ∧ a'.recursive = false ∧ ∃ u, a'.comps = a.comps ++ [.text u] ∧ Reads rep false u x := fun x hx a s hg h1 h2 => by
    unfold listBody
    refine does_bind (h x c (l + 1) s hx hg) fun p _ s1 k1 q => ?_
    obtain ⟨rfl, u, rfl, hu⟩ := q
    refine does_silent (a := true) rfl ?_
    refine does_silent (a := false) rfl ?_
    exact does_pure k1.2.2.2 ⟨rfl, by simpa using h1, by simp [h2], u, rfl, hu⟩
  cases v with
  | atom a => exact does_pure (List.prefix_refl _) ⟨rfl, _, rfl, .atom⟩
  | str t => exact does_pure (List.prefix_refl _) ⟨rfl, _, rfl, .lit⟩
  | list l1 =>
    obtain ⟨hl, hs⟩ := hv
    unfold safeReprB
    dsimp only [hW, kindV]
    refine does_silent (a := l1.length != 0) rfl ?_
    split
    · rename_i h0
      have : l1 = [] := by simpa using h0
      subst this
      exact does_pure (List.prefix_refl _) ⟨rfl, _, rfl, .list (.nil ws_nil)⟩
    · refine guarded ?_
      refine does_bind (do_within (e := .val) (P := fun x t => Reads rep false t x) (l := l1) (i := .val (.list l1)) rfl rfl (by omega) hg fun x hx => item x (hs x hx)) fun a _ s1 k1 q => ?_
      obtain ⟨rfl, r1, r2, us, r3, r4⟩ := q
      refine does_silent (a := joinT a.comps) rfl ?_
      refine does_pure k1.2.2.2 ⟨rfl, _, by rw [r1, r2]; rfl, ?_⟩
      rw [r3]
      exact .list (joined (fun _ _ => lits_reads) r4)
  | tup l1 =>
    obtain ⟨hl, hs⟩ := hv
    unfold safeReprB
    dsimp only [hW, kindV]
    have body : ∀ e : T, Does s.u.its (do
        let a ← within (w0 rep srt) (.val (.tup l1)) c (pure (.val (.tup l1))) (listBody (w0 rep srt) fun x => g x c .none (l + 1)) (n + 1)
        let t ← (w0 rep srt).join a.comps
        return ((w0 rep srt).str ([40] ++ t ++ e), a.readable, (w0 rep srt).bool a.recursive) : HM (Tri Obj)) s
          fun o t => t = [] ∧ ∃ us, o = (.text ([40] ++ joinT (us.map .text) ++ e), .flag true, .flag false) ∧ Each2 (fun x t => Reads rep false t x) l1 us := fun e => by
      refine does_bind (do_within (e := .val) (P := fun x t => Reads rep false t x) (l := l1) (i := .val (.tup l1)) rfl rfl (by omega) hg fun x hx => item x (hs x hx)) fun a _ s1 k1 q => ?_
      obtain ⟨rfl, r1, r2, us, r3, r4⟩ := q
      refine does_silent (a := joinT a.comps) rfl ?_
      exact does_pure k1.2.2.2 ⟨rfl, us, by rw [r1, r2, r3]; rfl, r4⟩
    refine does_silent (a := (l1.length : Int)) rfl ?_
    split
    · rename_i h1
      obtain ⟨x, rfl⟩ : ∃ x, l1 = [x] := List.length_eq_one_iff.1 (by omega)
      refine guarded (does_mono (body (cs ",)")) (List.prefix_refl _) ?_)
      rintro _ _ ⟨rfl, us, rfl, h2⟩
      cases h2 with
      | cons a b =>
        cases b
        refine ⟨rfl, _, rfl, ?_⟩
        have := Reads.one (b := false) ws_nil (lits_reads a) ws_nil ws_nil
        simpa [joinT, textO, cs] using this
    · rename_i h1
      refine does_silent (a := l1.length != 0) rfl ?_
      split
      · rename_i h0
        have : l1 = [] := by simpa using h0
        subst this
        exact does_pure (List.prefix_refl _) ⟨rfl, _, rfl, .tup (by simp) (.nil ws_nil)⟩
      · refine guarded (does_mono (body [41]) (List.prefix_refl _) ?_)
        rintro _ _ ⟨rfl, us, rfl, h2⟩
        exact ⟨rfl, _, rfl, .tup (by omega) (joined (fun _ _ => lits_reads) h2)⟩
  | dict l1 =>
    obtain ⟨hl, hs⟩ := hv
    unfold safeReprB
    dsimp only [hW, kindV]
    refine does_silent (a := l1.length != 0) rfl ?_
    split
    · rename_i h0
      have : l1 = [] := by simpa using h0
      subst this
      exact does_pure (List.prefix_refl _) ⟨rfl, _, rfl, .dict (.refl _) (.nil ws_nil)⟩
    · refine guarded ?_
      obtain ⟨l', hp', e⟩ : ∃ l', l'.Perm l1 ∧ itemsOf (w0 rep srt).toWorld2 (.val (.dict l1)) s = (.ok (.items l'), s) := by
        unfold itemsOf
        cases h : truthy s.sort with
        | true => exact ⟨srt l1, hp l1, by rw [bind_run]; show (if truthy s.sort = true then _ else _ : HM Obj) s = _; rw [h]; rfl⟩
        | false => exact ⟨l1, .refl _, by rw [bind_run]; show (if truthy s.sort = true then _ else _ : HM Obj) s = _; rw [h]; rfl⟩
      refine does_bind (do_within (e := fun p => .pair p.1 p.2) (P := Entry (RT rep)) (l := l') (i := .items l') e rfl (by rw [hp'.length_eq]; omega) hg fun x hx a s hg h1 h2 => ?_) fun a _ s1 k1 q => ?_
      · unfold dictBody
        have hx' := hs x (hp'.mem_iff.1 hx)
        refine does_silent (a := (.val x.1, .val x.2)) rfl ?_
        dsimp only
        refine does_bind (h x.1 c (l + 1) s hx'.1 hg) fun p _ s1 k1 q => ?_
        obtain ⟨rfl, u, rfl, hu⟩ := q
        refine does_bind (does_mono (h x.2 c (l + 1) s1 hx'.2 (hg.keep k1)) k1.2.2.2 fun _ _ q => q) fun p _ s2 k2 q => ?_
        obtain ⟨rfl, u', rfl, hu'⟩ := q
        refine does_silent (a := u) rfl ?_
        refine does_silent (a := u') rfl ?_
        rw [h1]
        refine does_silent (a := true) rfl ?_
        refine does_silent (a := .flag true) rfl ?_
        refine does_silent (a := false) rfl ?_
        refine does_silent (a := false) rfl ?_
        refine does_pure k2.2.2.2 ⟨rfl, rfl, by simp [h2], _, rfl, ?_⟩
        have := Entry.mk (P := RT rep) (lits_reads hu) (w := [32]) (fun c hc => .inl (by simpa using hc)) (lits_reads hu')
        simpa [cs] using this
      · obtain ⟨rfl, r1, r2, us, r3, r4⟩ := q
        refine does_silent (a := joinT a.comps) rfl ?_
        refine does_silent (a := .text ([123] ++ joinT a.comps ++ [125])) rfl ?_
        refine does_pure k1.2.2.2 ⟨rfl, _, by rw [r1, r2]; rfl, ?_⟩
        rw [r3]
        exact .dict hp' (joined (fun _ _ h => h) r4)

theorem hFormat_ok (hp : ∀ l, (srt l).Perm l) : ∀ n, FormatOK rep (hFormat rep srt n) n
  | 0 => fun _ _ _ _ h => absurd h (by simp [Small])
  | n + 1 => format_ok hp (hFormat_ok hp n)
theorem hRepr_ok (hp : ∀ l, (srt l).Perm l) (n : Nat) : RepOK rep (hRepr rep srt n) n := by
  intro v c l s hv hg
  unfold hRepr reprB
  refine does_silent (a := c) rfl ?_
  refine does_silent (a := s.depth) rfl ?_
  rw [hg.1]
  refine does_bind (hFormat_ok hp n v c l s hv hg) fun o _ s1 k1 q => ?_
  obtain ⟨rfl, u, rfl, hu⟩ := q
  refine does_silent (a := true) rfl ?_
  refine does_silent (a := false) rfl ?_
  exact does_pure k1.2.2.2 ⟨rfl, u, rfl, hu⟩

/-! ### `_format`, `pformat` -/

theorem hFmt_ok (hp : ∀ l, (srt l).Perm l) : ∀ n, FmtOK rep n (hFmt rep srt n)
  | 0 => fun _ _ _ _ _ _ _ h => absurd h (by simp [Small])
  | n + 1 => by
    intro v st i a c l s hv hg ha hl
    have hf := hFmt_ok hp n
    have hr := hRepr_ok (rep := rep) hp n
    unfold hFmt formatMB
    refine does_silent (a := s.pending) rfl ?_
    have key : ∀ {g : Unit → HM Unit} {Q}, Does s.u.its (g ()) { s with pending := 0 } Q → Does s.u.its (put (fun s => { s with pending := 0 }) >>= g) s Q := fun h => by
      obtain ⟨b, u, s2, e2, r⟩ := h; exact ⟨b, u, s2, e2, r⟩
    refine key ?_
    generalize hs1 : ({ s with pending := 0 } : PS Heap Obj) = s1
    have g1 : Good s1 := by subst hs1; exact hg
    have u1 : s1.u = s.u := by subst hs1; rfl
    rw [← u1]
    refine does_silent (a := false) rfl ?_
    refine does_bind (hRepr_ok hp (n + 1) v c l s1 hv g1) fun o _ s2 k2 q => ?_
    obtain ⟨rfl, u, rfl, hu⟩ := q
    refine does_silent (a := s2.width) rfl ?_
    refine does_silent (a := (u.length : Int)) rfl ?_
    have plain : Does s1.u.its ((hW rep srt (hTable rep srt n (hFmt rep srt n))).write st (.text u)) s2 fun _ t => Reads rep (decide (l ≠ 0)) t v :=
      does_mono (do_write st u k2.2.2.2) (List.prefix_refl _) fun _ _ e => e ▸ lits_reads hu
    split
    · have run : ∀ {m : HM Unit}, Does s2.u.its m s2 (fun _ t => Reads rep (decide (l ≠ 0)) t v) → Does s1.u.its (do
          (hW rep srt (hTable rep srt n (hFmt rep srt n))).add c ((hW rep srt (hTable rep srt n (hFmt rep srt n))).id (.val v))
          m
          (hW rep srt (hTable rep srt n (hFmt rep srt n))).del c ((hW rep srt (hTable rep srt n (hFmt rep srt n))).id (.val v))) s2 fun _ t => Reads rep (decide (l ≠ 0)) t v := fun h => by
        refine does_silent (a := ()) rfl ?_
        refine does_bind h fun _ t s3 k3 q => ?_
        exact does_pure (k2.2.2.2.trans k3.2.2.2) (by simpa using q)
      have g2 := g1.keep k2
      cases v with
      | atom t =>
        refine does_silent (a := none) rfl ?_
        refine does_silent (a := false) rfl ?_
        exact plain
      | str t =>
        refine does_silent (a := some _) rfl ?_
        refine run ?_
        have := do_str (rep := rep) (srt := srt) (s := s2) (n := n) (f := hFmt rep srt n) (p := ⟨st, i, a, c, l + 1⟩) ha t
        have e : decide (l + 1 ≠ 1) = decide (l ≠ 0) := by congr 1; simp; omega
        exact e ▸ this
      | list l1 =>
        refine does_silent (a := some _) rfl ?_
        exact run (do_list hf hr (p := ⟨st, i, a, c, l + 1⟩) ha (by show 1 ≤ l + 1; omega) hv.1 hv.2 g2)
      | tup l1 =>
        refine does_silent (a := some _) rfl ?_
        exact run (do_tup hf hr (p := ⟨st, i, a, c, l + 1⟩) ha (by show 1 ≤ l + 1; omega) hv.1 hv.2 g2)
      | dict l1 =>
        refine does_silent (a := some _) rfl ?_
        exact run (do_dict hp hf hr (p := ⟨st, i, a, c, l + 1⟩) ha (by show 1 ≤ l + 1; omega) hv.1 hv.2 g2)
    · exact plain
end

theorem small_mono : ∀ (n : Nat) (v : Val), Small n v → Small (n + 1) v
  | 0, _, h => h.elim
  | n + 1, .atom _, _ => trivial
  | n + 1, .str _, _ => trivial
  | n + 1, .list _, h => ⟨Nat.le_succ_of_le h.1, fun x hx => small_mono n x (h.2 x hx)⟩
  | n + 1, .tup _, h => ⟨Nat.le_succ_of_le h.1, fun x hx => small_mono n x (h.2 x hx)⟩
  | n + 1, .dict _, h => ⟨Nat.le_succ_of_le h.1, fun x hx => ⟨small_mono n x.1 (h.2 x hx).1, small_mono n x.2 (h.2 x hx).2⟩⟩
theorem small_le {n m : Nat} {v : Val} (h : Small n v) (hm : n ≤ m) : Small m v := by
  induction hm with
  | refl => exact h
  | step _ ih => exact small_mono _ _ ih
theorem bound {α : Type} {P : Nat → α → Prop} (hm : ∀ {n m x}, P n x → n ≤ m → P m x) : ∀ l : List α, (∀ x ∈ l, ∃ n, P n x) → ∃ n, l.length ≤ n ∧ ∀ x ∈ l, P n x
  | [], _ => ⟨0, Nat.le_refl _, nofun⟩
  | x :: r, h => by
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb, hr⟩ := bound (P := P) hm r fun y hy => h y (by simp [hy])
    refine ⟨a + b + 1, by simp; omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hm ha (by omega)
    · exact hm (hr y hy) (by omega)
theorem small_ex : ∀ v : Val, ∃ n, Small n v
  | .atom _ => ⟨1, trivial⟩
  | .str _ => ⟨1, trivial⟩
  | .list l => by obtain ⟨n, h⟩ := bound (P := Small) small_le l fun x _ => small_ex x; exact ⟨n + 1, h⟩
  | .tup l => by obtain ⟨n, h⟩ := bound (P := Small) small_le l fun x _ => small_ex x; exact ⟨n + 1, h⟩
  | .dict l => by
    obtain ⟨n, h⟩ := bound (P := fun n (x : Val × Val) => Small n x.1 ∧ Small n x.2) (fun h m => ⟨small_le h.1 m, small_le h.2 m⟩) l fun x hx => by
      have h1 : sizeOf x.1 < 1 + sizeOf l := by have := List.sizeOf_lt_of_mem hx; cases x; simp at this ⊢; omega
      have h2 : sizeOf x.2 < 1 + sizeOf l := by have := List.sizeOf_lt_of_mem hx; cases x; simp at this ⊢; omega
      obtain ⟨a, ha⟩ := small_ex x.1
      obtain ⟨b, hb⟩ := small_ex x.2
      exact ⟨a + b, small_le ha (by omega), small_le hb (by omega)⟩
    exact ⟨n + 1, h⟩
termination_by v => sizeOf v

/-- For every value, every `repr` of a str, every order of the items of a dict and every printer without a `depth`, with any `indent`, `width`, `compact` or `expand`:
pformat ends, and what it gives is an expression for this value. -/
def EvalLaw : Prop := ∀ (rep : T → T) (srt : List (Val × Val) → List (Val × Val)), (∀ l, (srt l).Perm l) → ∀ (v : Val) (s : PS Heap Obj), Good s → s.u.out = [] →
  ∃ N, ∀ n, N ≤ n → ∃ u s', hPformat rep srt n v s = (.ok (.text u), s') ∧ Reads rep false u v
theorem evalLaw_proven : EvalLaw := by
  intro rep srt hp v s hg h0
  obtain ⟨N, hN⟩ := small_ex v
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨_, t, s', e, o, _, q⟩ := hFmt_ok (rep := rep) hp n v .other 0 0 .other 0 s (small_le hN hn) hg (Int.le_refl _) (Int.le_refl _)
  refine ⟨t, s', ?_, q⟩
  rw [h0] at o
  have e1 : hPformat rep srt n v s = (hFmt rep srt n (.val v) .other 0 0 .other 0 >>= fun _ => (w0 rep srt).getvalue .other) s := rfl
  rw [e1, bind_run, e]
  show (Except.ok (Obj.text s'.u.out), s') = _
  rw [o]; rfl

/-! Texts that the grammar refuses: nothing, a tuple of one without its comma, two literals on two lines without parentheses. -/
example (rep : T → T) (b : Bool) : ¬Reads rep b [] (.list []) := by
  intro h
  generalize ht : ([] : T) = t at h
  cases h with
  | list => simp at ht
theorem no_comma (rep : T → T) (b : Bool) : ¬Reads rep b (cs "(1)") (.tup [.atom (.int 1)]) := by
  intro h
  generalize ht : cs "(1)" = t at h
  cases h with
  | tup h => exact h rfl
  | one hw ht' h1 h2 =>
    cases ht'
    have := congrArg List.length ht
    have e : atomText (.int 1) = [49] := by rw [atomText, if_neg (by decide)]; show Ev.digits 1 = _; rw [Ev.digits]; rfl
    rw [e] at this
    simp [cs] at this
    omega
example : ¬Reads (fun t => [39] ++ t ++ [39]) false (cs "'a'\n'b'") (.str (cs "ab")) := by
  intro h
  generalize ht : cs "'a'\n'b'" = t at h
  generalize hb : false = b at h
  cases h with
  | lit => simp [cs] at ht
  | lits => cases hb
  | paren => simp [cs] at ht

end PyLean.TextLibs.Pp
