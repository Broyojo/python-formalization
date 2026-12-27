import PyLean.TextLibs.Tb.InitSpec

/-!
The law of the chain, which does not refer to the loop: `TracebackException.__init__` makes one object for each exception that can be reached by `__cause__` and `__context__`, also
if the chain runs in a circle, and none for another.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

/-- Exceptions are numbers, and so are the objects made for them, in the order of their making. -/
inductive CO
  | none | bool (b : Bool) | exc (n : Nat) | te (i : Nat) | id (n : Nat) | other
  deriving DecidableEq
/-- The exception of each object made so far, and what the attributes of the objects are. -/
structure CS where
  objs : List Nat
  attrs : Nat → String → CO

/-- Exceptions that are no groups and are what they are: `cause` and `ctx` give the exceptions that `__cause__` and `__context__` name. Making an object for one notes its id in `_seen`,
as the first statement of `__init__` does. -/
def chW (cause ctx : Nat → Option Nat) : World CS CO where
  none := .none
  bool := .bool
  int _ := .other
  str _ := .other
  tup _ := .other
  lst _ := .other
  typ _ := .other
  sentinel := .other
  builtinLimit := .other
  notImplemented := .other
  isNone o := decide (o = .none)
  same a b := decide (a = b)
  same_eq _ _ := decide_eq_true_iff
  attr n o s := match o with
    | .exc e => (.ok (if n = "__cause__" then ((cause e).map CO.exc).getD .none else if n = "__context__" then ((ctx e).map CO.exc).getD .none else .other), s)
    | .te i => (.ok (s.attrs i n), s)
    | _ => (.ok .other, s)
  setattr n o v s := match o with
    | .te i => (.ok (), { s with attrs := fun j m => if j = i ∧ m = n then v else s.attrs j m })
    | _ => (.ok (), s)
  call n a s := match n, a with
    | "id(_)", [.exc e] => (.ok (.id e), s)
    | "TracebackException(_, _, _, limit=_, lookup_lines=_, capture_locals=_, max_group_width=_, max_group_depth=_, _seen=_)", _ :: .exc e :: _ =>
      (.ok (.te s.objs.length), { s with objs := s.objs ++ [e] })
    | _, _ => (.ok .other, s)
  num _ _ s := (.ok 0, s)
  test n a s := match n, a with
    | "_ in _", [.id e, _] => (.ok (decide (e ∈ s.objs)), s)
    | _, _ => (.ok false, s)
  truth o s := (.ok (match o with | .none => false | .bool b => b | _ => true), s)
  text _ s := (.ok [], s)
  next _ s := (.ok none, s)
  pair o s := (.ok (o, o), s)
  triple o s := (.ok (o, o, o), s)
  quad o s := (.ok (o, o, o, o), s)
  isExc _ _ := false

/-- `x` can be reached from `r` by causes and contexts. -/
inductive Reach (cause ctx : Nat → Option Nat) (r : Nat) : Nat → Prop
  | root : Reach cause ctx r r
  | cause {x y} : Reach cause ctx r x → cause x = some y → Reach cause ctx r y
  | ctx {x y} : Reach cause ctx r x → ctx x = some y → Reach cause ctx r y

section
variable (cause ctx : Nat → Option Nat)

/-- The object for `o`, if there is an exception that has none. -/
def fresh (o : Option Nat) (s : CS) : CO × CS := match o with
  | none => (.none, s)
  | some e => if e ∈ s.objs then (.none, s) else (.te s.objs.length, { s with objs := s.objs ++ [e] })
theorem c_cause (e : Nat) (s : CS) : (chW cause ctx).attr "__cause__" (.exc e) s = (.ok (((cause e).map CO.exc).getD .none), s) := rfl
theorem c_ctx (e : Nat) (s : CS) : (chW cause ctx).attr "__context__" (.exc e) s = (.ok (((ctx e).map CO.exc).getD .none), s) := rfl
theorem c_tb (e : Nat) (s : CS) : (chW cause ctx).attr "__traceback__" (.exc e) s = (.ok .other, s) := rfl
theorem c_get (i : Nat) (n : String) (s : CS) : (chW cause ctx).attr n (.te i) s = (.ok (s.attrs i n), s) := rfl
theorem c_set (i : Nat) (n : String) (v : CO) (s : CS) :
    (chW cause ctx).setattr n (.te i) v s = (.ok (), { s with attrs := fun j m => if j = i ∧ m = n then v else s.attrs j m }) := rfl
theorem c_id (e : Nat) (s : CS) : (chW cause ctx).call "id(_)" [.exc e] s = (.ok (.id e), s) := rfl
theorem c_in (e : Nat) (o : CO) (s : CS) : (chW cause ctx).test "_ in _" [.id e, o] s = (.ok (decide (e ∈ s.objs)), s) := rfl
theorem c_group (o : CO) (s : CS) : (chW cause ctx).test "isinstance(_, BaseExceptionGroup)" [o] s = (.ok false, s) := rfl
set_option maxRecDepth 8000 in
theorem c_make (a : InitArgs CO) (seen ty t : CO) (e : Nat) (s : CS) : make (chW cause ctx) a seen ty (.exc e) t s = (.ok (.te s.objs.length), { s with objs := s.objs ++ [e] }) := rfl
theorem c_none (o : CO) : (chW cause ctx).isNone o = decide (o = .none) := rfl
theorem c_false (s : CS) : (chW cause ctx).truth ((chW cause ctx).bool false) s = (.ok false, s) := rfl
theorem c_te (i : Nat) (s : CS) : (chW cause ctx).truth (.te i) s = (.ok true, s) := rfl
theorem c_no (s : CS) : (chW cause ctx).truth .none s = (.ok false, s) := rfl
theorem c_n : (chW cause ctx).none = .none := rfl
theorem link_run (a : InitArgs CO) (seen : CO) (e : Nat) (s : CS) :
    link (chW cause ctx) a seen (.exc e) "__cause__" true s = (.ok (fresh (cause e) s).1, (fresh (cause e) s).2) ∧
    link (chW cause ctx) a seen (.exc e) "__context__" true s = (.ok (fresh (ctx e) s).1, (fresh (ctx e) s).2) := by
  constructor
  · unfold link fresh
    cases h : cause e with
    | none => simp [c_none, c_cause, c_n, bind_run, pure_run, h]
    | some c => by_cases hc : c ∈ s.objs <;> simp [c_none, c_cause, c_n, c_id, c_in, c_tb, c_make, bind_run, pure_run, h, hc]
  · unfold link fresh
    cases h : ctx e with
    | none => simp [c_none, c_ctx, c_n, bind_run, pure_run, h]
    | some c => by_cases hc : c ∈ s.objs <;> simp [c_none, c_ctx, c_n, c_id, c_in, c_tb, c_make, bind_run, pure_run, h, hc]
/-- What a new object adds to the queue. -/
def entry (o : Option Nat) (s : CS) : List (CO × CO) := match o with
  | none => []
  | some e => if e ∈ s.objs then [] else [(.te s.objs.length, .exc e)]
theorem pass_run (n : Nat) (a : InitArgs CO) (ha : a.compact = none) (seen : CO) (i e : Nat) (q : List (CO × CO)) (s : CS) : ∃ at',
    linkPass (chW cause ctx) n a seen (.te i) (.exc e) q s =
      (.ok (q ++ entry (cause e) s ++ entry (ctx e) (fresh (cause e) s).2), ⟨(fresh (ctx e) (fresh (cause e) s).2).2.objs, at'⟩) := by
  have h1 := fun s => (link_run cause ctx a seen e s).1
  have h2 := fun s => (link_run cause ctx a seen e s).2
  unfold linkPass needContext push
  cases hc : cause e with
  | none => cases hx : ctx e with
    | none => simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hx, c_false, c_none, c_group, c_set, c_no]
    | some x => by_cases hm : x ∈ s.objs <;> simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hx, hm, c_false, c_none, c_group, c_set, c_no, c_te, c_get, c_ctx]
  | some c =>
    by_cases hd : c ∈ s.objs
    · cases hx : ctx e with
      | none => simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hd, hx, c_false, c_none, c_group, c_set, c_no]
      | some x => by_cases hm : x ∈ s.objs <;> simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hd, hx, hm, c_false, c_none, c_group, c_set, c_no, c_te, c_get, c_ctx]
    · cases hx : ctx e with
      | none => simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hd, hx, c_false, c_none, c_group, c_set, c_no, c_te, c_get, c_cause]
      | some x => by_cases hm : x ∈ s.objs ∨ x = c <;> simp [fresh, entry, bind_run, pure_run, h1, h2, ha, hc, hd, hx, hm, c_false, c_none, c_group, c_set, c_no, c_te, c_get, c_ctx, c_cause]

/-- While the loop runs: no exception twice, none that cannot be reached, and one whose cause or context has no object is still in the queue. -/
structure Inv (r N : Nat) (q : List (CO × CO)) (s : CS) : Prop where
  nodup : s.objs.Nodup
  small : ∀ x ∈ s.objs, x < N
  reach : ∀ x ∈ s.objs, Reach cause ctx r x
  start : r ∈ s.objs
  pairs : ∀ p ∈ q, ∃ i e, p = (.te i, .exc e) ∧ e ∈ s.objs
  wait : ∀ x ∈ s.objs, (∃ i, (CO.te i, CO.exc x) ∈ q) ∨ ∀ y, cause x = some y ∨ ctx x = some y → y ∈ s.objs

theorem fresh_objs (o : Option Nat) (s : CS) : (fresh o s).2.objs = s.objs ++ (o.toList.filter fun e => e ∉ s.objs) := by
  cases o with
  | none => simp [fresh]
  | some e => by_cases h : e ∈ s.objs <;> simp [fresh, h]
theorem mem_fresh (o : Option Nat) (s : CS) (x : Nat) : x ∈ (fresh o s).2.objs ↔ x ∈ s.objs ∨ o = some x := by
  rw [fresh_objs]; cases o with
  | none => simp
  | some e => by_cases h : e ∈ s.objs <;> simp [h] <;> grind
theorem nodup_fresh (o : Option Nat) (s : CS) (h : s.objs.Nodup) : (fresh o s).2.objs.Nodup := by
  rw [fresh_objs]; cases o with
  | none => simpa using h
  | some e => by_cases h' : e ∈ s.objs <;> simp [h', h, List.nodup_append] <;> grind
theorem mem_entry (o : Option Nat) (s : CS) (p : CO × CO) : p ∈ entry o s ↔ ∃ e, o = some e ∧ e ∉ s.objs ∧ p = (.te s.objs.length, .exc e) := by
  unfold entry; cases o with
  | none => simp
  | some e => by_cases h : e ∈ s.objs <;> simp [h]
theorem len_entry (o : Option Nat) (s : CS) : (fresh o s).2.objs.length = s.objs.length + (entry o s).length := by
  unfold entry fresh; cases o with
  | none => simp
  | some e => by_cases h : e ∈ s.objs <;> simp [h]
theorem nodup_len : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hb => absurd (hb x (by simp)) (Nat.not_lt_zero x)
  | N + 1, l, h, hb => by
    have := nodup_len N (l.erase N) (h.erase N) fun x hx => by
      have h1 := hb x (List.mem_of_mem_erase hx)
      have h2 : x ≠ N := fun e => by subst e; exact (h.mem_erase_iff.1 hx).1 rfl
      omega
    rw [List.length_erase] at this
    split at this <;> omega

/-- The loop, from any point of it. -/
theorem loop_ok (r N : Nat) (hN : ∀ x < N, ∀ y, cause x = some y ∨ ctx x = some y → y < N) (n : Nat) (a : InitArgs CO) (ha : a.compact = none) (seen : CO) :
    ∀ m q s, Inv cause ctx r N q s → N + q.length < m + s.objs.length → ∃ s', whileX (linkStep (chW cause ctx) n a seen) m q s = (.ok (), s') ∧ Inv cause ctx r N [] s' := by
  intro m
  induction m with
  | zero => intro q s h hm; have := nodup_len N _ h.nodup h.small; omega
  | succ m ih =>
    intro q s h hm
    unfold whileX
    rcases List.eq_nil_or_concat q with rfl | ⟨q, p, rfl⟩
    · exact ⟨s, rfl, h⟩
    · obtain ⟨i, e, rfl, he⟩ := h.pairs p (by simp)
      obtain ⟨at', hp⟩ := pass_run cause ctx n a ha seen i e q s
      simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.reverse_reverse, bind_run, linkStep, hp, pure_run]
      have l1 := len_entry (cause e) s
      have l2 := len_entry (ctx e) (fresh (cause e) s).2
      have m1 := fun x => mem_fresh (ctx e) (fresh (cause e) s).2 x
      simp only [mem_fresh (cause e) s] at m1
      apply ih
      · constructor
        · exact nodup_fresh _ _ (nodup_fresh _ _ h.nodup)
        · intro x hx; rcases (m1 x).1 hx with (hx | hx) | hx
          · exact h.small x hx
          · exact hN e (h.small e he) x (.inl hx)
          · exact hN e (h.small e he) x (.inr hx)
        · intro x hx; rcases (m1 x).1 hx with (hx | hx) | hx
          · exact h.reach x hx
          · exact .cause (h.reach e he) hx
          · exact .ctx (h.reach e he) hx
        · exact (m1 r).2 (.inl (.inl h.start))
        · intro p hp
          simp only [List.mem_append, mem_entry] at hp
          rcases hp with (hp | ⟨x, hx, _, rfl⟩) | ⟨x, hx, _, rfl⟩
          · obtain ⟨j, x, rfl, hx⟩ := h.pairs p (by simp [hp])
            exact ⟨j, x, rfl, (m1 x).2 (.inl (.inl hx))⟩
          · exact ⟨_, x, rfl, (m1 x).2 (.inl (.inr hx))⟩
          · exact ⟨_, x, rfl, (m1 x).2 (.inr hx)⟩
        · intro x hx
          simp only [List.mem_append, mem_entry]
          by_cases h0 : x ∈ s.objs
          · rcases h.wait x h0 with ⟨j, hj⟩ | hw
            · simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, Prod.mk.injEq, CO.te.injEq, CO.exc.injEq] at hj
              rcases hj with hj | ⟨rfl, rfl⟩
              · exact .inl ⟨j, .inl (.inl hj)⟩
              · refine .inr fun y hy => (m1 y).2 ?_
                rcases hy with hy | hy
                · exact .inl (.inr hy)
                · exact .inr hy
            · exact .inr fun y hy => (m1 y).2 (.inl (.inl (hw y hy)))
          · by_cases h1 : cause e = some x
            · exact .inl ⟨_, .inl (.inr ⟨x, h1, h0, rfl⟩)⟩
            · have h2 : ctx e = some x := ((m1 x).1 hx).resolve_left fun h => h.elim h0 h1
              refine .inl ⟨_, .inr ⟨x, h2, ?_, rfl⟩⟩
              rw [mem_fresh]; exact fun hh => hh.elim h0 h1
      · simp only [List.length_append, List.concat_eq_append, List.length_singleton] at hm ⊢
        omega
end

/-- **The law.** For any causes and contexts among finitely many exceptions, circles and shared ones included, the loop comes to its end, and then each exception that can be reached
from the first has exactly one object, and no other has one. -/
def ChainLaw : Prop := ∀ (cause ctx : Nat → Option Nat) (r N : Nat), r < N → (∀ x < N, ∀ y, cause x = some y ∨ ctx x = some y → y < N) →
  ∀ (a : InitArgs CO), a.compact = none → a.stk = .te 0 → a.value = .exc r → ∀ (seen : CO) (at0 : Nat → String → CO) (n : Nat), N < n →
    ∃ s, linkAll (chW cause ctx) n a seen ⟨[r], at0⟩ = (.ok (), s) ∧ s.objs.Nodup ∧ ∀ x, x ∈ s.objs ↔ Reach cause ctx r x
theorem chainLaw_proven : ChainLaw := by
  intro cause ctx r N hr hN a ha h1 h2 seen at0 n hn
  obtain ⟨s, hs, hi⟩ := loop_ok cause ctx r N hN n a ha seen n [(.te 0, .exc r)] ⟨[r], at0⟩
    ⟨by simp, by simpa using hr, by simpa using Reach.root, by simp, by simp, by simp⟩ (by simp; omega)
  refine ⟨s, ?_, hi.nodup, fun x => ⟨hi.reach x, fun h => ?_⟩⟩
  · unfold linkAll; rw [h1, h2]; exact hs
  · induction h with
    | root => exact hi.start
    | cause _ e ih => exact ((hi.wait _ ih).resolve_left (by simp)) _ (.inl e)
    | ctx _ e ih => exact ((hi.wait _ ih).resolve_left (by simp)) _ (.inr e)
/-- Without the test of `_seen` there would be no end: an exception that is its own cause has one object, and the loop needs two passes. -/
example : ∃ s, linkAll (chW some (fun _ => none)) 2 { stk := .te 0, ty := .other, value := .exc 0, tb := .none } .other ⟨[0], fun _ _ => .none⟩ = (.ok (), s) ∧ s.objs = [0] := ⟨_, rfl, rfl⟩
end PyLean.TextLibs.Tb
