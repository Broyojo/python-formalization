import PyLean.CoreLibs.Cwx.Model

/-! What the functions of Cwx give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cwx
open PyLean.CoreLibs.Flp (T cs)

/-- The watchers of these places are told one after another: each time the one that stands there now. -/
def told {C O X : Type} (W : World C O X) (name : Event → T) (event : Event) (co : O) : List Nat → Interp C × X → Option (Interp C × X)
  | [], s => some s
  | i :: l, s => (s.1.watchers i).bind fun cb => told W name event co l (if (W.call cb event co s).1 = true then W.unraisable (cs "Exception ignored in %s watcher callback for %R") (name event) co (W.call cb event co s).2 else (W.call cb event co s).2)
/-- What stands at place i, NULL behind the end and without a table -/
def at_ {V : Type} (x : Extra V) (i : Nat) : Option V := match x with | none => none | some l => if h : i < l.length then l[i] else none
def size {V : Type} : Extra V → Nat | none => 0 | some l => l.length

structure Fns where
  eventName : Event → T
  notify : ∀ {C O X : Type}, World C O X → Event → O → Interp C × X → Option (Interp C × X)
  add : ∀ {C : Type}, C → Interp C → Except Err Int × Interp C
  validate : ∀ {C : Type}, Interp C → Int → Except Err Int
  clear : ∀ {C : Type}, Int → Interp C → Except Err Int × Interp C
  extraSize : Int → Nat
  getExtra : ∀ {V : Type}, Option (Extra V) → Int → Option V → Except Err Int × Option V
  grow : ∀ {V : Type}, (Nat → Bool) → Extra V → Nat → Nat → Nat → Option V → Except Err Int × Extra V
  setExtra : ∀ {F V X : Type}, Users F V X → Bool → Int → Option V → Extra V × X → Except Err Int × (Extra V × X)
  sizeof : ∀ {V : Type}, Nat → Nat → Extra V → Nat
  codeInit : ∀ {C X : Type}, Interp C × X → Status × (Interp C × X)
  codeFini : ∀ {C X : Type}, Interp C × X → Interp C × X
def fns : Fns := ⟨eventName_, notify_, add_, validate_, clear_, extraSize_, getExtra_, grow_, setExtra_, sizeof_, codeInit_, codeFini_⟩

/-- A table of n places that has the old ones, NULL behind them, and extra at i -/
def IsGrown {V : Type} (old new : Extra V) (n i : Nat) (extra : Option V) : Prop := new.isSome = true ∧ size new = n ∧ ∀ j, j < n → at_ new j = if j = i then extra else at_ old j

structure Law (F : Fns) : Prop where
  eventName : F.eventName .create = cs "PY_CODE_EVENT_CREATE" ∧ F.eventName .destroy = cs "PY_CODE_EVENT_DESTROY"
  notify : ∀ {C O X : Type} (W : World C O X) event co s, F.notify W event co s = told W F.eventName event co ((List.range 8).filter fun i => s.1.active.val.testBit i) s
  add : ∀ {C : Type} (cb : C) (t : Interp C),
    (∀ i, i < 8 → t.watchers i = none → (∀ j, j < i → t.watchers j ≠ none) →
      F.add cb t = (.ok i, ⟨fun j => if j = i then some cb else t.watchers j, if h : t.active.val.testBit i = false ∧ t.active.val + 2 ^ i < 256 then ⟨t.active.val + 2 ^ i, h.2⟩ else t.active⟩)) ∧
    ((∀ i, i < 8 → t.watchers i ≠ none) → F.add cb t = (.error ("RuntimeError", cs "no more code watcher IDs available"), t))
  validate : ∀ {C : Type} (t : Interp C) id, (id < 0 ∨ 7 < id → F.validate t id = .error ("ValueError", cs "Invalid code watcher ID " ++ int id)) ∧
    ∀ i : Nat, id = i → i < 8 → F.validate t id = if (t.watchers i).isSome = true then .ok 0 else .error ("ValueError", cs "No code watcher set for ID " ++ int id)
  clear : ∀ {C : Type} (t : Interp C) id, (∀ e, F.validate t id = .error e → F.clear id t = (.error e, t)) ∧
    ∀ i : Nat, id = i → F.validate t id = .ok 0 → F.clear id t = (.ok 0, ⟨fun j => if j = i then none else t.watchers j, if t.active.val.testBit i = true then ⟨t.active.val - 2 ^ i, Nat.lt_of_le_of_lt (Nat.sub_le ..) t.active.isLt⟩ else t.active⟩)
  extraSize : ∀ n : Nat, n < 2 ^ 60 → F.extraSize n = 8 + 8 * n
  getExtra : ∀ {V : Type} index (out : Option V), F.getExtra none index out = (.error ("SystemError", cs "Objects/codeobject.c:1576: bad argument to internal function"), out) ∧
    ∀ x : Extra V, (index < 0 → F.getExtra (some x) index out = (.ok 0, none)) ∧ ∀ i : Nat, index = i → F.getExtra (some x) index out = (.ok 0, at_ x i)
  grow : ∀ {V : Type} mem (old : Extra V) (n i : Nat) extra, size old ≤ n → i < n → (mem (F.extraSize n) = false → F.grow mem old (size old) n i extra = (.error ("MemoryError", []), old)) ∧
    (mem (F.extraSize n) = true → (F.grow mem old (size old) n i extra).1 = .ok 0 ∧ IsGrown old (F.grow mem old (size old) n i extra).2 n i extra)
  setExtra : ∀ {F' V X : Type} (U : Users F' V X) isCode index extra s, (isCode = false ∨ index < 0 ∨ (U.count : Int) ≤ index → F.setExtra U isCode index extra s = (.error ("SystemError", cs "Objects/codeobject.c:1609: bad argument to internal function"), s)) ∧
    ∀ i : Nat, isCode = true → index = i → i < U.count →
      (size s.1 ≤ i → F.setExtra U isCode index extra s = ((F.grow U.mem s.1 (size s.1) U.count i extra).1, (F.grow U.mem s.1 (size s.1) U.count i extra).2, s.2)) ∧
      (i < size s.1 → ∃ x, IsGrown s.1 x (size s.1) i extra ∧ F.setExtra U isCode index extra s = (.ok 0, match at_ s.1 i, U.freefuncs i with | some old, some f => U.free f old (x, s.2) | _, _ => (x, s.2)))
  sizeof : ∀ {V : Type} b n (x : Extra V), b + 2 * n < 2 ^ 62 → size x < 2 ^ 60 → ∃ r, r % 8 = 0 ∧ b + 2 * n ≤ r ∧ r < b + 2 * n + 8 ∧ F.sizeof b n x = r + if x.isSome = true then 8 + 8 * size x else 0
  codeInit : ∀ {C X : Type} (s : Interp C × X), F.codeInit s = (⟨0, none, none, 0⟩, s)
  codeFini : ∀ {C X : Type} (s : Interp C × X), F.codeFini s = s
end PyLean.CoreLibs.Cwx
