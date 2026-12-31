import PyLean.CoreLibs.Cvar.History
import PyLean.CoreLibs.Hamt.Real
import PyLean.DiffCore

/-! A world of Python/context.c that can be run, the one of the difftest: the hypotheses Sane and Inv of the deep laws hold for it, whatever the functions that run() calls do. -/

namespace PyLean.CoreLibs.Cvar.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Hamt.Real

/-- What is there next to the hamts: contexts, variables, tokens, the thread that runs and the number of threads, the watchers with the switches that two of them have seen, the reports of unraisable
exceptions, the contexts that the case has seen, and the answers of the case -/
structure A where
  ctxs : Array (Ctx V) := #[]
  vars : Array (Var V) := #[]
  toks : Array (Tok V) := #[]
  th : Thread V := ⟨1, none, 1⟩
  threads : Nat := 1
  watch : Array (Option V) := #[none, none, none, none, none, none, none, none]
  bits : Nat := 0
  ids : List Int := [-1, -1]
  seen0 : Array V := #[]
  seen1 : Array V := #[]
  un : Array (String × String × V) := #[]
  known : Array Nat := #[]
  out : Array Lean.Json := #[]
abbrev T := St × A
/-- The case: the addresses of the variables and of the tokens, and the texts of repr() of the strings -/
structure Case2 extends Case where
  addrV : Array Nat
  addrT : Array Nat
  reprs : List (String × String)
def noCtx : Ctx V := ⟨none, none, false⟩
def noVar : Var V := ⟨.none, none, none, 0, 0, 0⟩
def noTok : Tok V := ⟨.none, .none, none, false⟩
def lft {α : Type} (f : St → α × St) (s : T) : α × T := ((f s.1).1, ((f s.1).2, s.2))
/-- The world of the hamts, with the rest of the state carried along -/
def hw (W : Hamt.World V X St) : Hamt.World V X T where
  hash v := lft (W.hash v)
  eq a b := lft (W.eq a b)
  tree o s := W.tree o s.1
  isHamt o s := W.isHamt o s.1
  newTree t c := lft (W.newTree t c)
  empty := W.empty
  iter o s := W.iter o s.1
  isIter o s := W.isIter o s.1
  putIter o x s := (W.putIter o x s.1, s.2)
  newIter x := lft (W.newIter x)
  pair a b := lft (W.pair a b)
  tuple o s := W.tuple o s.1
  none := W.none
  notImpl := W.notImpl
  ofBool := W.ofBool
  setObject cls o := lft (W.setObject cls o)
  weak o s := W.weak o s.1
  clearWeak o s := (W.clearWeak o s.1, s.2)
  free o s := (W.free o s.1, s.2)

/-- Py_HashPointer(): the address turned to the right by four bits -/
def hashPtr (a : Nat) : Int := ((BitVec.ofNat 64 a).rotateRight 4).toInt
/-- The hamts; `==` of two contexts, which can be values too, is eqO. -/
def hw2 (c : Case) (eqO : V → V → Op X T Bool) : Hamt.World V X T := { hw (Hamt.Real.world c) with eq := fun a b => match a, b with
  | .c m, .c n => eqO (.c m) (.c n)
  | a, b => (hw (Hamt.Real.world c)).eq a b }
def world (c : Case2) (call : V → List V → List (String × V) → Op X T V) (reprO : V → Op X T String) (eqO : V → V → Op X T Bool) : World V X T where
  H := hw2 c.toCase eqO
  isCtx o s := match o with | .c n => n < s.2.ctxs.size | _ => false
  isVar o s := match o with | .v n h => (s.2.vars[n]?.map (·.hash)) == some h | _ => false
  isTok o s := match o with | .t n => n < s.2.toks.size | _ => false
  ctx o s := match o with | .c n => s.2.ctxs.getD n noCtx | _ => noCtx
  putCtx o x s := match o with | .c n => (s.1, { s.2 with ctxs := s.2.ctxs.setIfInBounds n x }) | _ => s
  newCtx x s := (.c s.2.ctxs.size, (s.1, { s.2 with ctxs := s.2.ctxs.push x }))
  var o s := match o with | .v n _ => s.2.vars.getD n noVar | _ => noVar
  putVar o x s := match o with | .v n _ => (s.1, { s.2 with vars := s.2.vars.setIfInBounds n x }) | _ => s
  memVar s := (c.addrV.getD s.2.vars.size 0, s)
  newVar _ x s := (.v s.2.vars.size x.hash, (s.1, { s.2 with vars := s.2.vars.push x }))
  tok o s := match o with | .t n => s.2.toks.getD n noTok | _ => noTok
  putTok o x s := match o with | .t n => (s.1, { s.2 with toks := s.2.toks.setIfInBounds n x }) | _ => s
  newTok x s := (.t s.2.toks.size, (s.1, { s.2 with toks := s.2.toks.push x }))
  ts s := s.2.th
  putTs x s := (s.1, { s.2 with th := x })
  watcher i s := s.2.watch.getD i none
  putWatcher i x s := (s.1, { s.2 with watch := s.2.watch.setIfInBounds i x })
  bits s := s.2.bits
  putBits b s := (s.1, { s.2 with bits := b })
  callback cb _ x s := match cb with
    | .i 0 => (.ok (), (s.1, { s.2 with seen0 := s.2.seen0.push x }))
    | .i 1 => (.ok (), (s.1, { s.2 with seen1 := s.2.seen1.push x }))
    | _ => (.error (.py "RuntimeError" "boom!"), s)
  unraisable e m x s := (s.1, { s.2 with un := s.2.un.push (match e with | .py c t => c ++ ": " ++ t | _ => "?", m, x) })
  missing := .miss
  isStr o _ := match o with | .s _ => true | .k n => (c.key n).2.2 | _ => false
  repr o := match o with
    | .none => fun s => (.ok "None", s)
    | .miss => fun s => (.ok "<Token.MISSING>", s)
    | .b v => fun s => (.ok (if v then "True" else "False"), s)
    | .i v => fun s => (.ok (toString v), s)
    | .s t => fun s => (.ok ((c.reprs.lookup t).getD "?"), s)
    | .k n => lft (Hamt.Real.call c.toCase "repr" o .none s!"K{n}")
    | .c n => fun s => (.ok s!"<_contextvars.Context object at \x01{n}\x02>", s)
    | o => reprO o
  addr o := match o with | .v n _ => c.addrV.getD n 0 | .t n => c.addrT.getD n 0 | _ => 0
  hashPtr := hashPtr
  fromUtf8 b s := match String.fromUTF8? ⟨b.toArray⟩ with
    | some t => (.ok (.s t), s)
    | none => (.error (.py "UnicodeDecodeError" "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte"), s)
  suggest _ k := if k = "defaul" ∨ k = "Default" then some "default" else none
  call := call
  drop _ s := s
  tokenDict := .none
  setItem _ _ _ s := (.ok (), s)

/-! ### The hypotheses hold. -/
theorem same_lft {W : Hamt.World V X St} {s s' : T} (a : Same W s.1 s'.1) : Same (hw W) s s' := ⟨a.hamt, a.iter, a.tuple⟩
theorem frozen_hw {W : Hamt.World V X St} (f : Frozen W) : Frozen (hw W) where
  hash k s := same_lft (f.hash k s.1)
  eq a b s := same_lft (f.eq a b s.1)
  new t c s := by obtain ⟨a, b, d, e⟩ := f.new t c s.1; exact ⟨a, b, d, same_lft e⟩
  empty s := f.empty s.1
  iter x s := by obtain ⟨a, b, d, e⟩ := f.iter x s.1; exact ⟨a, b, d, same_lft e⟩
  putIter i x s h := f.putIter i x s.1 h
  pair a b s := by obtain ⟨x, y, z⟩ := f.pair a b s.1; exact ⟨x, y, same_lft z⟩
def isVarV : V → Prop | .v _ _ => True | _ => False
def hashV : V → H32 | .v _ h => fold32 h | _ => 0#32
theorem push_size {α : Type} {l : Array α} {x : α} : (l.push x).size = l.size + 1 := Array.size_push x
section
variable {c : Case2} {cl : V → List V → List (String × V) → Op X T V} {rp : V → Op X T String} {eo : V → V → Op X T Bool}
/-- Only the hamts, or only what no field of World shows, is changed. -/
theorem kp_of {s s' : T} (h : Keeps (hw2 c.toCase eo) s s') (a : s'.2.ctxs = s.2.ctxs) (b : s'.2.vars = s.2.vars) (d : s'.2.toks = s.2.toks) (e : s'.2.th = s.2.th) : Kp (world c cl rp eo) none none none s s' where
  hamt := h
  ctx o := by cases o <;> simp [world, a]
  var o := by cases o <;> simp [world, b]
  tok o := by cases o <;> simp [world, d]
  ts := e
theorem keeps_of {s s' : T} (e : s'.1 = s.1) : Keeps (hw2 c.toCase eo) s s' := fun o i => by
  show (Hamt.Real.world c.toCase).isHamt o s'.1 = true ∧ (Hamt.Real.world c.toCase).tree o s'.1 = (Hamt.Real.world c.toCase).tree o s.1; rw [e]; exact ⟨i, rfl⟩
theorem fixC {s s' : T} (a : s'.2.ctxs = s.2.ctxs) : Fix (world c cl rp eo).isCtx (world c cl rp eo).ctx none s s' := fun o => by cases o <;> simp [world, a]
theorem fixV {s s' : T} (a : s'.2.vars = s.2.vars) : Fix (world c cl rp eo).isVar (world c cl rp eo).var none s s' := fun o => by cases o <;> simp [world, a]
theorem fixT {s s' : T} (a : s'.2.toks = s.2.toks) : Fix (world c cl rp eo).isTok (world c cl rp eo).tok none s s' := fun o => by cases o <;> simp [world, a]
theorem eq_same (he : ∀ a b s, Same (hw2 c.toCase eo) s (eo a b s).2) (a b : V) (s : T) : Same (hw2 c.toCase eo) s ((hw2 c.toCase eo).eq a b s).2 := by
  have o : Same (hw2 c.toCase eo) s ((hw (Hamt.Real.world c.toCase)).eq a b s).2 := by have := (frozen_hw frozen (W := Hamt.Real.world c.toCase)).eq a b s; exact ⟨this.hamt, this.iter, this.tuple⟩
  have r : ∀ m n, Same (hw2 c.toCase eo) s (eo (.c m) (.c n) s).2 := fun m n => he _ _ _
  cases a with
  | c m => cases b with
    | c n => exact r m n
    | _ => exact o
  | _ => exact o
theorem same_fst {s s' : T} (e : s'.1 = s.1) : Same (hw2 c.toCase eo) s s' := by
  obtain ⟨a, b⟩ := s; obtain ⟨a', b'⟩ := s'; cases e; exact ⟨fun _ i => ⟨i, rfl⟩, fun _ i => ⟨i, rfl⟩, fun _ _ i => i⟩
theorem frozen2 (he : ∀ a b s, Same (hw2 c.toCase eo) s (eo a b s).2) : Frozen (hw2 c.toCase eo) := by
  have f := frozen_hw (frozen (c := c.toCase))
  exact ⟨fun k s => ⟨(f.hash k s).hamt, (f.hash k s).iter, (f.hash k s).tuple⟩, eq_same he, fun t n s => by obtain ⟨a, b, d, e⟩ := f.new t n s; exact ⟨a, b, d, e.hamt, e.iter, e.tuple⟩, f.empty,
    fun x s => by obtain ⟨a, b, d, e⟩ := f.iter x s; exact ⟨a, b, d, e.hamt, e.iter, e.tuple⟩, f.putIter, fun a b s => by obtain ⟨x, y, z⟩ := f.pair a b s; exact ⟨x, y, z.hamt, z.iter, z.tuple⟩⟩
theorem good : Good (hw2 c.toCase eo) hashV same isVarV where
  hash k s i s' hk e := by match k, hk with | .v n h, _ => cases e; rfl
  eq a b s r s' ha hb e := by match a, ha, b, hb with | .v m g, _, .v n h, _ => cases e; rfl
  respects a b _ _ e := by rw [show a = b from of_decide_eq_true e]
  symm a b _ _ := decide_eq_decide.2 eq_comm
  trans a b d _ _ _ e f := like_same.2 ((like_same.1 e).trans (like_same.1 f))
theorem getD_set {α : Type} {l : Array α} {n : Nat} {x d : α} (h : n < l.size) : (l.setIfInBounds n x).getD n d = x := by simp [Array.getD_eq_getD_getElem?, h]
theorem getD_other {α : Type} {l : Array α} {n m : Nat} {x d : α} (h : n ≠ m) : (l.setIfInBounds n x).getD m d = l.getD m d := by simp [Array.getD_eq_getD_getElem?, h]
theorem size_set {α : Type} {l : Array α} {n m : Nat} {x : α} : decide (m < (l.setIfInBounds n x).size) = decide (m < l.size) := by simp
theorem size_no {α : Type} {l : Array α} : decide (l.size < l.size) = false := by simp
theorem size_push {α : Type} {l : Array α} {x : α} : decide (l.size < (l.push x).size) = true := by simp
theorem size_ne {α : Type} {l : Array α} {x : α} {m : Nat} (q : m ≠ l.size) : decide (m < (l.push x).size) = decide (m < l.size) := by simp; omega
/-- The world is Sane, when `==` of two contexts leaves the hamts as they are, and repr() of a variable or a token does no more than to read variables. `==` of two values may do anything else. -/
theorem sane (he : ∀ a b s, Same (hw2 c.toCase eo) s (eo a b s).2) (hr : ∀ o s, Mild (world c cl rp eo) hashV isVarV s (rp o s).2) : Sane (world c cl rp eo) hashV isVarV where
  frozen := frozen2 he
  good := good
  hash k s hk := kp_of (fun o i => (frozen_hw (frozen (c := c.toCase))).hash k s |>.hamt o i) rfl rfl rfl rfl
  eq a b s ha hb := by match a, ha, b, hb with | .v m g, _, .v n h, _ => exact .refl
  repr o s := by
    cases o with
    | k n => refine Kp.mild ?_; exact kp_of (fun o i => (same_fields (c := c.toCase) (s := s.1) (s' := (Hamt.Real.call c.toCase "repr" (.k n) .none s!"K{n}" s.1).2) rfl rfl rfl).hamt o i) rfl rfl rfl rfl
    | v n g => exact hr _ s
    | t n => exact hr _ s
    | none => exact Kp.refl.mild
    | miss => exact Kp.refl.mild
    | b v => exact Kp.refl.mild
    | i v => exact Kp.refl.mild
    | s t => exact Kp.refl.mild
    | c n => exact Kp.refl.mild
    | _ => exact hr _ s
  err cl o s := Kp.refl.mild
  hashName n s h := (kp_of (fun o i => (frozen_hw (frozen (c := c.toCase))).hash n s |>.hamt o i) rfl rfl rfl rfl).mild
  hashOk k s hk := by match k, hk with | .v n h, _ => exact ⟨h, rfl⟩
  eqOk a b s ha hb := by match a, ha, b, hb with | .v m g, _, .v n h, _ => exact ⟨_, rfl⟩
  newTree t n s := kp_of (frozen2 he |>.new t n s).2.2.2.hamt rfl rfl rfl rfl
  putCtx o x s h := by
    match o, h with
    | .c n, h =>
      have h : n < s.2.ctxs.size := of_decide_eq_true h
      refine ⟨⟨keeps_of rfl, fun o => ?_, fixV rfl, fixT rfl, rfl⟩, by exact getD_set h⟩
      cases o with
      | c m => exact ⟨size_set, fun _ ne => getD_other fun e => ne (by rw [e])⟩
      | _ => exact ⟨rfl, fun i => by cases i⟩
  putVar o x s h hh := by
    match o, h with
    | .v n g, h =>
      have h : (s.2.vars[n]?.map (·.hash)) = some g := by simpa [world] using h
      obtain ⟨y, e, eg⟩ := Option.map_eq_some_iff.1 h
      have l : n < s.2.vars.size := (Array.getElem?_eq_some_iff.1 e).1
      have hx : x.hash = g := by rw [hh]; show (s.2.vars.getD n noVar).hash = g; rw [Array.getD_eq_getD_getElem?, e]; exact eg
      refine ⟨⟨keeps_of rfl, fixC rfl, fun o => ?_, fixT rfl, rfl⟩, by exact getD_set l⟩
      cases o with
      | v m g' =>
        by_cases q : n = m
        · subst q
          have a : ((s.2.vars.setIfInBounds n x)[n]?.map (·.hash)) = s.2.vars[n]?.map (·.hash) := by rw [h]; simp [l, hx]
          refine ⟨by show (_ == some g') = (_ == some g'); rw [show ((((world c cl rp eo).putVar (.v n g) x s).2.vars)[n]?.map (·.hash)) = _ from a], fun i ne => ?_⟩
          have i : (s.2.vars[n]?.map (·.hash)) = some g' := by simpa [world] using i
          rw [h] at i; cases i; exact absurd rfl ne
        · have a : (s.2.vars.setIfInBounds n x)[m]? = s.2.vars[m]? := by simp [q]
          exact ⟨by show (((s.2.vars.setIfInBounds n x)[m]?.map (·.hash)) == some g') = _; rw [a]; rfl, fun _ _ => by show (s.2.vars.setIfInBounds n x).getD m noVar = s.2.vars.getD m noVar; rw [Array.getD_eq_getD_getElem?, a, Array.getD_eq_getD_getElem?]⟩
      | _ => exact ⟨rfl, fun i => by cases i⟩
  putTok o x s h := by
    match o, h with
    | .t n, h =>
      have h : n < s.2.toks.size := of_decide_eq_true h
      refine ⟨⟨keeps_of rfl, fixC rfl, fixV rfl, fun o => ?_, rfl⟩, by exact getD_set h⟩
      cases o with
      | t m => exact ⟨size_set, fun _ ne => getD_other fun e => ne (by rw [e])⟩
      | _ => exact ⟨rfl, fun i => by cases i⟩
  newCtx x s := by
    refine ⟨⟨size_no, size_push, getD_last, fun o n => ?_⟩, keeps_of rfl, fixV rfl, fixT rfl, rfl⟩
    cases o with
    | c m =>
      have q : m ≠ s.2.ctxs.size := fun e => n (by rw [e]; rfl)
      exact ⟨size_ne q, fun i => getD_push (of_decide_eq_true i)⟩
    | _ => exact ⟨rfl, fun i => by cases i⟩
  newTok x s := by
    refine ⟨⟨size_no, size_push, getD_last, fun o n => ?_⟩, keeps_of rfl, fixC rfl, fixV rfl, rfl⟩
    cases o with
    | t m =>
      have q : m ≠ s.2.toks.size := fun e => n (by rw [e]; rfl)
      exact ⟨size_ne q, fun i => getD_push (of_decide_eq_true i)⟩
    | _ => exact ⟨rfl, fun i => by cases i⟩
  putTs x s := ⟨keeps_of rfl, fixC rfl, fixV rfl, fixT rfl, rfl⟩
  drop o s := Kp.refl.mild
  memVar s := ⟨.refl, fun _ => rfl⟩
  newVar n x s := by
    refine ⟨⟨by show (s.2.vars[s.2.vars.size]?.map (·.hash) == some x.hash) = false; simp, by show ((s.2.vars.push x)[s.2.vars.size]?.map (·.hash) == some x.hash) = true; simp, getD_last, fun o n => ?_⟩, trivial, keeps_of rfl, fixC rfl, fixT rfl, rfl⟩
    cases o with
    | v m g =>
      by_cases q : m = s.2.vars.size
      · subst q
        have ne : x.hash ≠ g := fun e => n (by rw [← e]; rfl)
        have a : (s.2.vars[s.2.vars.size]?.map (·.hash) == some g) = false := by simp
        exact ⟨by show ((s.2.vars.push x)[s.2.vars.size]?.map (·.hash) == some g) = (s.2.vars[s.2.vars.size]?.map (·.hash) == some g); rw [a]; simp [ne], fun i => by
          have i : (s.2.vars[s.2.vars.size]?.map (·.hash) == some g) = true := i
          rw [a] at i; cases i⟩
      · have a : (s.2.vars.push x)[m]? = s.2.vars[m]? := by rw [Array.getElem?_push, ite_eq_right q]
        exact ⟨by show (((s.2.vars.push x)[m]?.map (·.hash)) == some g) = _; rw [a]; rfl, fun _ => by show (s.2.vars.push x).getD m noVar = s.2.vars.getD m noVar; rw [Array.getD_eq_getD_getElem?, a, Array.getD_eq_getD_getElem?]⟩
    | _ => exact ⟨rfl, fun i => by cases i⟩
  callback cb n x s := by
    show Mild _ _ _ s (match cb with | .i 0 => _ | .i 1 => _ | _ => _ : Except X Unit × T).2
    split <;> refine Kp.mild ?_ <;> exact kp_of (keeps_of rfl) rfl rfl rfl rfl
  unraisable e m x s := by refine Kp.mild ?_; exact kp_of (keeps_of rfl) rfl rfl rfl rfl
/-- Inv holds at the start of a case, when there is no context, no variable and no token; by the deep laws it holds behind each call. -/
theorem start : Inv (world c cl rp eo) hashV isVarV ({}, {}) := by
  refine ⟨nofun, fun o j => ?_, fun o p j => ?_, fun o j => ?_, fun o y j => ?_, fun o j => ?_⟩ <;> cases o <;> simp [world] at j
/-- An example without a hypothesis: `==` of two contexts whose values read variables, as Decimal('1') == Decimal('2') does, changes the caches (f), and the world is Sane all the same. -/
theorem sane_reads (f : T → T) (hf : ∀ s, (f s).1 = s.1) : Sane (world c cl (fun _ s => (.ok "?", s)) fun a b s => (.ok (decide (a = b)), f s)) hashV isVarV :=
  sane (fun a b s => same_fst (hf s)) fun _ _ => Kp.refl.mild
end
end PyLean.CoreLibs.Cvar.Real
