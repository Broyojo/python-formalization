import PyLean.TextLibs.Tm.Filters
import PyLean.TextLibs.Hs.Serve

/-! Lib/tracemalloc.py:415-560: Snapshot and take_snapshot, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __init__, dump, load (:420-439) -/
def snapInit (a : V × V × V) : M V := do let t ← call "_Traces" [a.2.1]; initA a.1 [("traces", t), ("traceback_limit", a.2.2)]
def SnapInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_Traces" [a.2.1] s) y fun t s => PutAll a.1 w y [("traces", t), ("traceback_limit", a.2.2)] s
theorem snapInit_iff {a w s y} : SnapInitAt a w s y ↔ y = snapInit a w s := by unfold SnapInitAt snapInit; rw [bind_run]; exact on_iff fun _ _ => putAll_iff
/-- What stands behind the with statement: the value of its return, or None when an exception was swallowed -/
def comes (r : Option V × Option X × S) : R V := match r.2.1 with | some e => (.error e, r.2.2) | none => (.ok (r.1.getD .none), r.2.2)
def Comes (v : Option V) (e : Option X) (s : S) (y : R V) : Prop := (∀ x, e = some x → y = (.error x, s)) ∧ (e = none → (∀ x, v = some x → y = (.ok x, s)) ∧ (v = none → y = (.ok .none, s)))
theorem comes_iff {r : Option V × Option X × S} {y : R V} : Comes r.1 r.2.1 r.2.2 y ↔ y = comes r := by
  obtain ⟨v, _ | e, s⟩ := r
  · refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    cases v with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some v => exact ⟨fun l => l.1 v rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
  · exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
def dump (a : V × V) : M V := do
  let cm ← call "open" [a.2, st "wb"]
  fun w s => comes (Hs.withM cm (fun fp => do let _ ← call "pickle.dump" [a.1, fp, cls "pickle.HIGHEST_PROTOCOL"]; return .none) w s)
def DumpAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "open" [a.2, .str (cs "wb")] s) y fun cm s =>
  Hs.With cm (fun fp s z => On (w.ask "pickle.dump" [a.1, fp, .meth (cs "pickle.HIGHEST_PROTOCOL")] s) z fun _ s => z = (.ok .none, s)) w s fun v e s => Comes v e s y
theorem dump_iff {a w s y} : DumpAt a w s y ↔ y = dump a w s := by
  unfold DumpAt dump; rw [bind_run]; refine on_iff fun cm s => ?_
  rw [Hs.with_iff (m := fun fp => do let _ ← call "pickle.dump" [a.1, fp, cls "pickle.HIGHEST_PROTOCOL"]; return .none) fun _ _ _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl]; exact comes_iff
def load (f : V) : M V := do let cm ← call "open" [f, st "rb"]; fun w s => comes (Hs.withM cm (fun fp => call "pickle.load" [fp]) w s)
def LoadAt (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "open" [f, .str (cs "rb")] s) y fun cm s => Hs.With cm (fun fp s z => z = w.ask "pickle.load" [fp] s) w s fun v e s => Comes v e s y
theorem load_iff {f w s y} : LoadAt f w s y ↔ y = load f w s := by
  unfold LoadAt load; rw [bind_run]; refine on_iff fun cm s => ?_
  exact (Hs.with_iff (m := fun fp => call "pickle.load" [fp]) fun _ _ _ => Iff.rfl).trans comes_iff

/-! ### _filter_trace, filter_traces (:441-475) -/
def hitOf (t f : V) : M V := meth f "_match" [t]
def missOf (t f : V) : M V := do return .bool (!(← truthM (← meth f "_match" [t])))
def MissOf (t f : V) (w : World) (s : S) (r : R V) : Prop := Meth f "_match" [t] w s r fun v s => Truth v w s r fun b s => (b = true → r = (.ok (.bool false), s)) ∧ (¬b = true → r = (.ok (.bool true), s))
theorem not_v {b : Bool} {s} {y : R V} : ((b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → y = (.ok (.bool true), s))) ↔ y = (.ok (.bool (!b)), s) := by
  cases b
  · exact ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun n => absurd rfl n⟩⟩
theorem missOf_iff {t f w s r} : MissOf t f w s r ↔ r = missOf t f w s := by unfold MissOf missOf; simp only [bind_run]; exact meth_iff fun _ _ => truth_iff fun _ _ => not_v
def exclM (e t : V) : M V := do
  if (← truthM e) = true then do if (← anyOf (missOf t) (← iterM e)) = true then return .bool false else return .bool true
  else return .bool true
def Excl (e t : V) (w : World) (s : S) (y : R V) : Prop := Truth e w s y fun b s => (b = true → Iter e w s y fun l s => AnyOf (fun f s r => MissOf t f w s r) w y (fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → y = (.ok (.bool true), s))) l s) ∧ (¬b = true → y = (.ok (.bool true), s))
theorem excl_iff {e t w s y} : Excl e t w s y ↔ y = exclM e t w s := by
  unfold Excl exclM; simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff (iter_iff fun _ _ => anyOf_iff (f := missOf t) (fun _ _ _ => missOf_iff) fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
def filterTrace (a : V × V × V × V) : M V := do
  if (← truthM a.2.1) = true then do if (← anyOf (hitOf a.2.2.2) (← iterM a.2.1)) = true then exclM a.2.2.1 a.2.2.2 else return .bool false
  else exclM a.2.2.1 a.2.2.2
def FilterTraceAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.2.1 w s y fun b s =>
  (b = true → Iter a.2.1 w s y fun l s => AnyOf (fun f s r => Meth f "_match" [a.2.2.2] w s r fun v s => r = (.ok v, s)) w y (fun b s => (b = true → Excl a.2.2.1 a.2.2.2 w s y) ∧ (¬b = true → y = (.ok (.bool false), s))) l s) ∧ (¬b = true → Excl a.2.2.1 a.2.2.2 w s y)
theorem filterTrace_iff {a w s y} : FilterTraceAt a w s y ↔ y = filterTrace a w s := by
  unfold FilterTraceAt filterTrace; simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff (iter_iff fun _ _ => anyOf_iff (f := hitOf a.2.2.2) (fun _ _ _ => meth_last) fun _ _ => if_iff excl_iff Iff.rfl) excl_iff
/-- The members for which c is true, and the other ones, each in their order -/
def splitM (c : V → M V) : List V → M (List V × List V) | [] => return ([], []) | x :: l => do let b ← truthM (← c x); let r ← splitM c l; if b = true then return (x :: r.1, r.2) else return (r.1, x :: r.2)
def Split {β : Type} (F : V → S → (V → S → Prop) → Prop) (w : World) (y : R β) : List V → S → (List V → List V → S → Prop) → Prop
  | [], s, K => K [] [] s
  | x :: l, s, K => F x s fun v s => Truth v w s y fun b s => (b = true → Split F w y l s fun p q s => K (x :: p) q s) ∧ (¬b = true → Split F w y l s fun p q s => K p (x :: q) s)
theorem split_iff {β : Type} {F : V → S → (V → S → Prop) → Prop} {c : V → M V} {w : World} {y : R β} (g : ∀ x s K (k : V → S → R β), (∀ v s, K v s ↔ y = k v s) → (F x s K ↔ y = Then (c x w s) k)) :
    ∀ {l s K} {k : List V × List V → S → R β}, (∀ p q s, K p q s ↔ y = k (p, q) s) → (Split F w y l s K ↔ y = Then (splitM c l w s) k)
  | [], _, _, _, h => h _ _ _
  | _ :: _, _, _, _, h => by
    unfold Split splitM; simp only [bind_run, then_then, ite_run, then_ite]
    refine g _ _ _ _ fun _ _ => truth_iff fun b _ => ?_
    cases b
    · refine Iff.trans ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩ ?_
      exact split_iff (k := fun r s => _) g fun p q s => h p (_ :: q) s
    · refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun n => absurd rfl n⟩⟩ ?_
      exact split_iff (k := fun r s => _) g fun p q s => h (_ :: p) q s
def notIterX (k : Kinds) (v : V) : X := typeX (cs "filters must be a list of filters, not " ++ k.of v)
/-- Of the traces those that _filter_trace takes, in a new list -/
def kept (o i e : V) : M V := do let l ← iterM (← readP (← readP o "traces") "_traces"); let r ← splitM (fun t => meth o "_filter_trace" [i, e, t]) l; return V.list r.1
def noCopyX : X := builtinX "AttributeError" [] (cs "'tuple' object has no attribute 'copy'")
/-- `v.copy()`: a list gives a new one, a tuple has no copy(), and another object is asked. -/
def copyM (v : V) : M V := if isTuple v = true then raise noCopyX else match v with | .dict (.dict l) => newM 0 l | v => meth v "copy"
def CopyOf {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isTuple v = true → y = (.error noCopyX, s)) ∧ (¬isTuple v = true → (∀ l, v = .dict (.dict l) → K (newV s 0 l) s) ∧ ((∀ l, v ≠ .dict (.dict l)) → Meth v "copy" [] w s y K))
theorem copy_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CopyOf v w s y K ↔ y = Then (copyM v w s) k := by
  unfold CopyOf copyM; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  split
  · next l => exact ⟨fun g => (h _ _).1 (g.1 l rfl), fun g => ⟨fun _ q => (by cases q; exact (h _ _).2 g), fun n => absurd rfl (n l)⟩⟩
  · next n => exact ⟨fun g => (meth_iff h).1 (g.2 fun l q => n l q), fun g => ⟨fun l q => absurd q (n l), fun _ => (meth_iff h).2 g⟩⟩
def filterTraces (a : Kinds × V × V) : M V := do
  if (← isA "isinstance" [a.2.2, cls "Iterable"]) = true then do
    if (← truthM a.2.2) = true then do
      let i ← newM 0 .nil; let e ← newM 1 .nil
      let r ← splitM (fun f => readP f "inclusive") (← iterM a.2.2)
      let l ← kept a.2.1 (refill i (V.list r.1)) (refill e (V.list r.2))
      let n ← newM 0 l; let m ← readP a.2.1 "traceback_limit"; call "Snapshot" [n, m]
    else do let l ← copyM (← readP (← readP a.2.1 "traces") "_traces"); let m ← readP a.2.1 "traceback_limit"; call "Snapshot" [l, m]
  else raise (notIterX a.1 a.2.2)
def FilterTracesAt (a : Kinds × V × V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [a.2.2, .meth (cs "Iterable")] w s y fun b s =>
  (b = true → Truth a.2.2 w s y fun b s =>
    (b = true → Iter a.2.2 w s y fun l t => Split (fun f s K => ReadP f "inclusive" w s y K) w y l t fun incl excl t =>
      ReadP a.2.1 "traces" w t y fun x t => ReadP x "_traces" w t y fun x t => Iter x w t y fun l t =>
      Split (fun x t K => Meth a.2.1 "_filter_trace" [newV s 0 (V.list incl), newV s 1 (V.list excl), x] w t y K) w y l t fun l _ t => ReadP a.2.1 "traceback_limit" w t y fun m t' => y = w.ask "Snapshot" [newV t 0 (V.list l), m] t') ∧
    (¬b = true → ReadP a.2.1 "traces" w s y fun x s => ReadP x "_traces" w s y fun x s => CopyOf x w s y fun l s => ReadP a.2.1 "traceback_limit" w s y fun m s => y = w.ask "Snapshot" [l, m] s)) ∧
  (¬b = true → y = (.error (typeX (cs "filters must be a list of filters, not " ++ a.1.of a.2.2)), s))
theorem filterTraces_iff {a w s y} : FilterTracesAt a w s y ↔ y = filterTraces a w s := by
  unfold FilterTracesAt filterTraces kept; simp only [bind_run, ite_run, newM_run, then_ok, then_then, pure_run]
  refine isA_iff fun _ _ => if_iff (truth_iff fun _ s => if_iff ?_ ?_) Iff.rfl
  · refine iter_iff fun _ _ => split_iff (c := fun f => readP f "inclusive") (fun _ _ _ _ => readP_iff) fun i e _ => readP_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => ?_
    exact split_iff (F := fun x t K => Meth a.2.1 "_filter_trace" [newV s 0 (V.list i), newV s 1 (V.list e), x] w t y K) (c := fun t => meth a.2.1 "_filter_trace" [newV s 0 (V.list i), newV s 1 (V.list e), t]) (fun _ _ _ _ => meth_iff) fun _ _ _ => readP_iff fun _ _ => Iff.rfl
  · exact readP_iff fun _ _ => readP_iff fun _ _ => copy_iff fun _ _ => readP_iff fun _ _ => Iff.rfl

/-! ### The two dicts of _group_by (:486-526): tracebacks by tuples, statistics by Traceback objects -/
def findIn (d : List (V × V)) (v : V) : Option V := match d with | [] => none | p :: d => if keyEq p.1 v = true then some p.2 else findIn d v
/-- p is the first in d whose key is v. -/
def FirstIn (d : List (V × V)) (v x : V) : Prop := ∃ a q b, d = a ++ (q, x) :: b ∧ (∀ p ∈ a, ¬KeyEq p.1 v) ∧ KeyEq q v
theorem firstIn_iff {v x} : ∀ {d}, FirstIn d v x ↔ findIn d v = some x
  | [] => ⟨fun ⟨a, _, _, e, _⟩ => (by cases a <;> cases e), fun q => (by cases q)⟩
  | p :: d => by
    unfold findIn; split
    · next h =>
      constructor
      · rintro ⟨a, q, b, e, n, m⟩; cases a with
        | nil => cases e; rfl
        | cons c a => cases e; exact absurd (keyEq_iff.2 h) (n _ (.head _))
      · intro q; cases q; exact ⟨[], p.1, d, rfl, fun _ q => (by cases q), keyEq_iff.2 h⟩
    · next h =>
      rw [← firstIn_iff]; constructor
      · rintro ⟨a, q, b, e, n, m⟩; cases a with
        | nil => cases e; exact absurd (keyEq_iff.1 m) h
        | cons c a => cases e; exact ⟨a, q, b, rfl, fun p i => n p (.tail _ i), m⟩
      · rintro ⟨a, q, b, rfl, n, m⟩; exact ⟨p :: a, q, b, rfl, fun c i => by cases i with | head => exact fun q => h (keyEq_iff.1 q) | tail _ i => exact n c i, m⟩
/-- The traceback for the key v: the one that is kept, or else (also after a KeyError of the hash) a new one of the frames of m, which is kept -/
def tbFor (k : Kinds) (m : M V) (v : V) (d : List (V × V)) : M (V × List (V × V)) :=
  let fresh : M (V × List (V × V)) := do let t ← call "Traceback" [← m]; match hashOf k v with | some e => raise (keyFail k v e) | none => return (t, d ++ [(v, t)])
  match hashOf k v with
  | some e => if (keyFail k v e).is "KeyError" = true then fresh else raise (keyFail k v e)
  | none => match findIn d v with | some t => return (t, d) | none => fresh
def TbFor {β : Type} (k : Kinds) (F : S → (V → S → Prop) → Prop) (v : V) (d : List (V × V)) (w : World) (s : S) (y : R β) (K : V → List (V × V) → S → Prop) : Prop :=
  (∀ e, hashOf k v = some e → ((keyFail k v e).is "KeyError" = true → F s fun f s => On (w.ask "Traceback" [f] s) y fun _ s => y = (.error (keyFail k v e), s)) ∧ (¬(keyFail k v e).is "KeyError" = true → y = (.error (keyFail k v e), s))) ∧
  (hashOf k v = none → (∀ t, FirstIn d v t → K t d s) ∧ ((∀ t, ¬FirstIn d v t) → F s fun f s => On (w.ask "Traceback" [f] s) y fun t s => K t (d ++ [(v, t)]) s))
theorem tbFor_iff {β : Type} {k F v d w s} {y : R β} {K} {m : M V} {g : V × List (V × V) → S → R β} (hF : ∀ s K (k : V → S → R β), (∀ v s, K v s ↔ y = k v s) → (F s K ↔ y = Then (m w s) k)) (h : ∀ t d s, K t d s ↔ y = g (t, d) s) :
    TbFor k F v d w s y K ↔ y = Then (tbFor k m v d w s) g := by
  unfold TbFor tbFor; cases hashOf k v with
  | some e =>
    refine Iff.trans ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite, bind_run, then_then]; refine if_iff (hF _ _ _ fun _ _ => ?_) Iff.rfl
    rw [bind_run, then_then]; exact on_iff fun _ _ => Iff.rfl
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    simp only [firstIn_iff]; cases findIn d v with
    | some t => exact ⟨fun l => (h _ _ _).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _ _).2 l), fun n => absurd rfl (n t)⟩⟩
    | none =>
      refine Iff.trans ⟨fun l => l.2 fun _ q => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
      dsimp only; rw [bind_run, then_then]; refine hF _ _ _ fun _ _ => ?_
      rw [bind_run, then_then]; exact on_iff fun _ _ => h _ _ _
abbrev Stats := List (Int × V × V)
/-- `hash(v)` for a key of a dict: a TypeError gets the text of a dict key. -/
def hashInt (k : Kinds) (v : V) : M Int := fun w s => match call "hash" [v] [] w s with | (.error e, s) => (.error (keyFail k v e), s) | (.ok h, s) => anInt h w s
def HashInt {β : Type} (k : Kinds) (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ e t, w.ask "hash" [v] s = (.error e, t) → KeyFails k v e t y) ∧ ∀ h t, w.ask "hash" [v] s = (.ok h, t) → AnInt h t y fun h => K h t
theorem hashInt_iff {β : Type} {k v w s} {y : R β} {K} {g : Int → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : HashInt k v w s y K ↔ y = Then (hashInt k v w s) g := by
  unfold HashInt hashInt; rw [show call "hash" [v] [] w s = w.ask "hash" [v] s from rfl]
  rcases w.ask "hash" [v] s with ⟨e | n, t⟩
  · exact ⟨fun l => keyFails_iff.1 (l.1 e t rfl), fun l => ⟨fun _ _ q => (by cases q; exact keyFails_iff.2 l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (anInt_iff fun _ => h _ _).1 (l.2 n t rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (anInt_iff fun _ => h _ _).2 l⟩⟩
/-- `stats[tb]`: of the entries with the hash of tb the first whose key is tb or equal to it -/
def lookS (tb : V) (h : Int) : Stats → M (Option V)
  | [] => return none
  | (g, q, x) :: l => if g = h then (if q = tb then return some x else do if (← truthM (← call "==" [q, tb])) = true then return some x else lookS tb h l) else lookS tb h l
def LookS {β : Type} (tb : V) (h : Int) (w : World) (y : R β) (K : Option V → S → Prop) : Stats → S → Prop
  | [], s => K none s
  | (g, q, x) :: l, s => (g = h → (q = tb → K (some x) s) ∧ (¬q = tb → On (w.ask "==" [q, tb] s) y fun r s => Truth r w s y fun b s => (b = true → K (some x) s) ∧ (¬b = true → LookS tb h w y K l s))) ∧ (¬g = h → LookS tb h w y K l s)
theorem lookS_iff {β : Type} {tb h w} {y : R β} {K} {k : Option V → S → R β} (g : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, LookS tb h w y K l s ↔ y = Then (lookS tb h l w s) k
  | [], _ => g _ _
  | _ :: _, _ => by
    unfold LookS lookS; simp only [ite_run, then_ite, bind_run, then_then]
    exact if_iff (if_iff (g _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (g _ _) (lookS_iff g))) (lookS_iff g)
/-- `stats[tb] = v`: the value of the entry that is found, whose key stays, or a new entry at the end -/
def storeS (tb : V) (h : Int) (v : V) : Stats → M Stats
  | [] => return [(h, tb, v)]
  | (g, q, x) :: l => if g = h then (if q = tb then return (g, q, v) :: l else do if (← truthM (← call "==" [q, tb])) = true then return (g, q, v) :: l else do let r ← storeS tb h v l; return (g, q, x) :: r) else do let r ← storeS tb h v l; return (g, q, x) :: r
def StoreS {β : Type} (tb : V) (h : Int) (v : V) (w : World) (y : R β) : Stats → S → (Stats → S → Prop) → Prop
  | [], s, K => K [(h, tb, v)] s
  | (g, q, x) :: l, s, K => (g = h → (q = tb → K ((g, q, v) :: l) s) ∧ (¬q = tb → On (w.ask "==" [q, tb] s) y fun r s => Truth r w s y fun b s => (b = true → K ((g, q, v) :: l) s) ∧ (¬b = true → StoreS tb h v w y l s fun r s => K ((g, q, x) :: r) s))) ∧
    (¬g = h → StoreS tb h v w y l s fun r s => K ((g, q, x) :: r) s)
theorem storeS_iff {β : Type} {tb h v w} {y : R β} : ∀ {l s K} {k : Stats → S → R β}, (∀ v s, K v s ↔ y = k v s) → (StoreS tb h v w y l s K ↔ y = Then (storeS tb h v l w s) k)
  | [], _, _, _, g => g _ _
  | _ :: _, _, _, _, g => by
    unfold StoreS storeS; simp only [ite_run, then_ite, bind_run, then_then]
    exact if_iff (if_iff (g _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (g _ _) (storeS_iff fun _ _ => g _ _))) (storeS_iff fun _ _ => g _ _)
/-- `a += b` -/
def addX (a b : V) : X := match a with | .str _ => typeX (cs "can only concatenate str (not \"" ++ (typeName b ++ cs "\") to str")) | a => binX "+=" a b
def addN (a b : V) : M V := match (numOf a).bind fun i => (numOf b).map fun j => (i, j) with
  | some (i, j) => return .int (i + j)
  | none => if plain a = true ∧ plain b = true then raise (addX a b) else if plain a = true then call "+" [a, b] else call "+=" [a, b]
def addM (a b : V) : M V := textOr a (fun t => textOr b (fun u => return .str (t ++ u)) (addN a b)) (addN a b)
def AddN {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i j, numOf a = some i → numOf b = some j → K (.int (i + j)) s) ∧
  (¬(∃ i j, numOf a = some i ∧ numOf b = some j) → (plain a = true ∧ plain b = true → y = (.error (addX a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → (plain a = true → On (w.ask "+" [a, b] s) y K) ∧ (¬plain a = true → On (w.ask "+=" [a, b] s) y K)))
def Add {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr a (fun t => TextOr b (fun u => K (.str (t ++ u)) s) (AddN a b w s y K)) (AddN a b w s y K)
theorem addN_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AddN a b w s y K ↔ y = Then (addN a b w s) k := by
  unfold AddN addN
  have o : ((plain a = true ∧ plain b = true → y = (.error (addX a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → (plain a = true → On (w.ask "+" [a, b] s) y K) ∧ (¬plain a = true → On (w.ask "+=" [a, b] s) y K))) ↔
      y = Then ((if plain a = true ∧ plain b = true then raise (addX a b) else if plain a = true then call "+" [a, b] else call "+=" [a, b] : M V) w s) k := by
    rw [ite_run, then_ite, ite_run, then_ite]; exact if_iff Iff.rfl (if_iff (on_iff h) (on_iff h))
  cases p : numOf a with
  | none => exact ⟨fun l => o.1 (l.2 fun ⟨_, _, q, _⟩ => by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some i => cases q : numOf b with
    | none => exact ⟨fun l => o.1 (l.2 fun ⟨_, _, _, q⟩ => by cases q), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => o.2 l⟩⟩
    | some j => exact ⟨fun l => (h _ _).1 (l.1 i j rfl rfl), fun l => ⟨fun _ _ p q => (by cases p; cases q; exact (h _ _).2 l), fun n => absurd ⟨i, j, rfl, rfl⟩ n⟩⟩
theorem add_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Add a b w s y K ↔ y = Then (addM a b w s) k := textOr_then (fun _ => textOr_then (fun _ => h _ _) (addN_iff h)) (addN_iff h)
def missX : X := builtinX "KeyError" ["LookupError"] []
/-- `try: stat = stats[tb]; stat.size += size; stat.count += 1` and `except KeyError: stats[tb] = Statistic(tb, size, 1)`: also a KeyError of the two additions makes a new entry. -/
def foundS (k : Kinds) (tb size : V) (d : Stats) : M Stats := do
  match ← lookS tb (← hashInt k tb) d with
  | none => raise missX
  | some x => do
    let _ ← setV x "size" (← addM (← readP x "size") size); let _ ← setV x "count" (← addM (← readP x "count") (.int 1)); return d
def FoundS (k : Kinds) (tb size : V) (d : Stats) (w : World) (s : S) (r : R Stats) : Prop := HashInt k tb w s r fun h s => LookS tb h w r (fun x s => (x = none → r = (.error missX, s)) ∧
  ∀ v, x = some v → ReadP v "size" w s r fun a s => Add a size w s r fun a s => Put v "size" a w s r fun s => ReadP v "count" w s r fun c s => Add c (.int 1) w s r fun c s => Put v "count" c w s r fun s => r = (.ok d, s)) d s
theorem foundS_iff {k tb size d w s r} : FoundS k tb size d w s r ↔ r = foundS k tb size d w s := by
  unfold FoundS foundS; simp only [bind_run]; refine hashInt_iff fun _ _ => lookS_iff fun x _ => ?_
  cases x with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v =>
    refine Iff.trans ⟨fun l => l.2 v rfl, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l⟩⟩ ?_
    simp only [bind_run]; exact readP_iff fun _ _ => add_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => add_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def countS (k : Kinds) (tb size : V) (d : Stats) : M Stats := tryX (foundS k tb size d) ["KeyError"] fun _ => do let x ← call "Statistic" [tb, size, .int 1]; storeS tb (← hashInt k tb) x d
def CountS {β : Type} (k : Kinds) (tb size : V) (d : Stats) (w : World) (s : S) (y : R β) (K : Stats → S → Prop) : Prop :=
  Attempt (fun r => FoundS k tb size d w s r) ["KeyError"] y (fun _ s => On (w.ask "Statistic" [tb, size, .int 1] s) y fun x s => HashInt k tb w s y fun h s => StoreS tb h x w y d s K) K
theorem countS_iff {β : Type} {k tb size d w s} {y : R β} {K} {g : Stats → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : CountS k tb size d w s y K ↔ y = Then (countS k tb size d w s) g := by
  unfold CountS countS; rw [try_run, then_else]
  exact attempt_iff (fun _ => foundS_iff) (fun _ _ => by simp only [bind_run, then_then]; exact on_iff fun _ _ => hashInt_iff fun _ _ => storeS_iff h) h

/-! ### _group_by (:477-526) -/
/-- `key == n` for a text n: only an object is asked, and of the other values the text itself is equal. -/
def isKey (key : V) (n : String) : M Bool := if isObj key = true then do truthM (← eqM key (st n)) else return decide (key = st n)
def IsKey {β : Type} (key : V) (n : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj key = true → Compared key (.str (cs n)) w s y fun r s => Truth r w s y K) ∧
  (¬isObj key = true → (key = .str (cs n) → K true s) ∧ (key ≠ .str (cs n) → K false s))
theorem isKey_iff {β : Type} {key n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsKey key n w s y K ↔ y = Then (isKey key n w s) k := by
  unfold IsKey isKey; rw [ite_run, then_ite, bind_run, then_then]; refine if_iff (compared_iff fun _ _ => truth_iff h) ?_
  by_cases e : key = .str (cs n)
  · subst e; show _ ↔ y = k (decide (V.str (cs n) = V.str (cs n))) s; rw [decide_eq_true rfl]; exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  · show _ ↔ y = k (decide (key = V.str (cs n))) s; rw [decide_eq_false e]; exact ⟨fun l => (h _ _).1 (l.2 e), fun l => ⟨fun q => absurd q e, fun _ => (h _ _).2 l⟩⟩
/-- `key in (…)` -/
def oneOf (key : V) : List String → M Bool | [] => return false | n :: l => do if (← isKey key n) = true then return true else oneOf key l
def OneOf {β : Type} (key : V) (w : World) (y : R β) (K : Bool → S → Prop) : List String → S → Prop | [], s => K false s | n :: l, s => IsKey key n w s y fun b s => (b = true → K true s) ∧ (¬b = true → OneOf key w y K l s)
theorem oneOf_iff {β : Type} {key w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, OneOf key w y K l s ↔ y = Then (oneOf key l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by unfold OneOf oneOf; simp only [bind_run, then_then, ite_run, then_ite]; exact isKey_iff fun _ _ => if_iff (h _ _) (oneOf_iff h)
/-- `((v[0], 0),)` for a frame v -/
def fileOf (v : V) : M V := do return V.list [V.list [← getM v (.int 0), .int 0]]
def FileOf {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := GetM v (.int 0) w s y fun f s => K (V.list [V.list [f, .int 0]]) s
theorem fileOf_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FileOf v w s y K ↔ y = Then (fileOf v w s) k := by unfold FileOf fileOf; rw [bind_run, then_then]; exact get_iff fun _ _ => h _ _
/-- The frames for a whole traceback tb -/
def framesA (key tb : V) : M V := do if (← isKey key "traceback") = true then return tb else if (← isKey key "lineno") = true then getM tb (sliceW .none (.int 1) .none) else fileOf (← getM tb (.int 0))
def FramesA {β : Type} (key tb : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := IsKey key "traceback" w s y fun b s => (b = true → K tb s) ∧ (¬b = true → IsKey key "lineno" w s y fun b s =>
  (b = true → GetM tb (V.list [.meth (cs "slice"), .none, .int 1, .none]) w s y K) ∧ (¬b = true → GetM tb (.int 0) w s y fun f s => FileOf f w s y K))
theorem framesA_iff {β : Type} {key tb w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FramesA key tb w s y K ↔ y = Then (framesA key tb w s) k := by
  unfold FramesA framesA; simp only [bind_run, then_then, ite_run, then_ite]; exact isKey_iff fun _ _ => if_iff (h _ _) (isKey_iff fun _ _ => if_iff (get_iff h) (get_iff fun _ _ => fileOf_iff h))
/-- The frames for one frame f -/
def framesB (key f : V) : M V := do if (← isKey key "lineno") = true then return V.list [f] else fileOf f
def FramesB {β : Type} (key f : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := IsKey key "lineno" w s y fun b s => (b = true → K (V.list [f]) s) ∧ (¬b = true → FileOf f w s y K)
theorem framesB_iff {β : Type} {key f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FramesB key f w s y K ↔ y = Then (framesB key f w s) k := by
  unfold FramesB framesB; simp only [bind_run, then_then, ite_run, then_ite]; exact isKey_iff fun _ _ => if_iff (h _ _) (fileOf_iff h)
/-- The loop for whole tracebacks; d is tracebacks and st is stats. -/
def groupA (k : Kinds) (key : V) : List V → List (V × V) → Stats → M Stats
  | [], _, st => return st
  | t :: l, d, st => do let (_, size, tb, _) ← unpackFour t; let (x, d) ← tbFor k (framesA key tb) tb d; let st ← countS k x size st; groupA k key l d st
def GroupA {β : Type} (k : Kinds) (key : V) (w : World) (y : R β) (K : Stats → S → Prop) : List V → List (V × V) → Stats → S → Prop
  | [], _, st, s => K st s
  | t :: l, d, st, s => UnpackFour t w s y fun _ size tb s => TbFor k (fun s K => FramesA key tb w s y K) tb d w s y fun x d s => CountS k x size st w s y fun st s => GroupA k key w y K l d st s
theorem groupA_iff {β : Type} {k key w} {y : R β} {K} {g : Stats → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : ∀ {l d st s}, GroupA k key w y K l d st s ↔ y = Then (groupA k key l d st w s) g
  | [], _, _, _ => h _ _
  | _ :: _, _, _, _ => by
    unfold GroupA groupA; simp only [bind_run, then_then]
    exact unpackFour_iff fun _ _ _ _ _ => tbFor_iff (fun _ _ _ => framesA_iff) fun _ _ _ => countS_iff fun _ _ => groupA_iff h
/-- The frames of one trace in the cumulative loop -/
def groupF (k : Kinds) (key size : V) : List V → List (V × V) → Stats → M (List (V × V) × Stats)
  | [], d, st => return (d, st)
  | f :: l, d, st => do let (x, d) ← tbFor k (framesB key f) f d; let st ← countS k x size st; groupF k key size l d st
def GroupF {β : Type} (k : Kinds) (key size : V) (w : World) (y : R β) (K : List (V × V) → Stats → S → Prop) : List V → List (V × V) → Stats → S → Prop
  | [], d, st, s => K d st s
  | f :: l, d, st, s => TbFor k (fun s K => FramesB key f w s y K) f d w s y fun x d s => CountS k x size st w s y fun st s => GroupF k key size w y K l d st s
theorem groupF_iff {β : Type} {k key size w} {y : R β} {K} {g : List (V × V) × Stats → S → R β} (h : ∀ d v s, K d v s ↔ y = g (d, v) s) : ∀ {l d st s}, GroupF k key size w y K l d st s ↔ y = Then (groupF k key size l d st w s) g
  | [], _, _, _ => h _ _ _
  | _ :: _, _, _, _ => by unfold GroupF groupF; simp only [bind_run, then_then]; exact tbFor_iff (fun _ _ _ => framesB_iff) fun _ _ _ => countS_iff fun _ _ => groupF_iff h
def groupB (k : Kinds) (key : V) : List V → List (V × V) → Stats → M Stats
  | [], _, st => return st
  | t :: l, d, st => do let (_, size, tb, _) ← unpackFour t; let (d, st) ← groupF k key size (← iterM tb) d st; groupB k key l d st
def GroupB {β : Type} (k : Kinds) (key : V) (w : World) (y : R β) (K : Stats → S → Prop) : List V → List (V × V) → Stats → S → Prop
  | [], _, st, s => K st s
  | t :: l, d, st, s => UnpackFour t w s y fun _ size tb s => Iter tb w s y fun fs s => GroupF k key size w y (fun d st s => GroupB k key w y K l d st s) fs d st s
theorem groupB_iff {β : Type} {k key w} {y : R β} {K} {g : Stats → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : ∀ {l d st s}, GroupB k key w y K l d st s ↔ y = Then (groupB k key l d st w s) g
  | [], _, _, _ => h _ _
  | _ :: _, _, _, _ => by unfold GroupB groupB; simp only [bind_run, then_then]; exact unpackFour_iff fun _ _ _ _ _ => iter_iff fun _ _ => groupF_iff fun _ _ _ => groupB_iff h
def statsV (d : Stats) : V := .dict (V.list (d.map fun p => V.list [p.2.1, p.2.2]))
/-- The members of a tuple by their number -/
def lengthV : V → Nat | .cons _ l => lengthV l + 1 | _ => 0
/-- l are the members behind the first. -/
def restX (l : V) : X := typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (lengthV l + 1) ++ cs ")"))
/-- `'… %r' % key`: a tuple on the right, also of a subclass, gives its members, and one is needed. A tuple itself is none of the names, so only an object comes here with one. -/
def keyText (k : Kinds) (key : V) : M T := match k.see key with
  | .cons a .nil => reprM a
  | .nil => raise (typeX (cs "not enough arguments for format string (got 0)"))
  | .cons a l => do let _ ← reprM a; raise (restX l)
  | _ => reprM key
def KeyText {β : Type} (k : Kinds) (key : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  (k.see key = .nil → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
  (∀ a l, k.see key = .cons a l → Repr a w s y fun t s => (l = .nil → K t s) ∧ (¬l = .nil → y = (.error (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (lengthV l + 1) ++ cs ")"))), s))) ∧
  (k.see key ≠ .nil → (∀ a l, k.see key ≠ .cons a l) → Repr key w s y K)
theorem keyText_iff {β : Type} {k key w s} {y : R β} {K} {g : T → S → R β} (h : ∀ v s, K v s ↔ y = g v s) : KeyText k key w s y K ↔ y = Then (keyText k key w s) g := by
  unfold KeyText keyText
  have o : ∀ v : V, v ≠ .nil → (∀ a l, v ≠ .cons a l) → (((v = .nil → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
      (∀ a l, v = .cons a l → Repr a w s y fun t s => (l = .nil → K t s) ∧ (¬l = .nil → y = (.error (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (lengthV l + 1) ++ cs ")"))), s))) ∧ (v ≠ .nil → (∀ a l, v ≠ .cons a l) → Repr key w s y K)) ↔ y = Then (reprM key w s) g) :=
    fun v a b => ⟨fun l => (repr_iff h).1 (l.2.2 a b), fun l => ⟨fun q => absurd q a, fun _ _ q => absurd q (b _ _), fun _ _ => (repr_iff h).2 l⟩⟩
  cases k.see key with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => (by cases q), fun q => absurd rfl q⟩⟩
  | cons a l =>
    refine Iff.trans ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun q => (by cases q), fun _ _ q => (by cases q; exact g), fun _ q => absurd rfl (q a l)⟩⟩ ?_
    by_cases e : l = .nil
    · subst e; exact repr_iff fun _ _ => Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩ (h _ _)
    · have : (match V.cons a l with
          | .cons a .nil => reprM a
          | .nil => raise (typeX (cs "not enough arguments for format string (got 0)"))
          | .cons a l => do let _ ← reprM a; raise (restX l)
          | _ => reprM key : M T) = (do let _ ← reprM a; raise (restX l)) := by cases l <;> first | rfl | exact absurd rfl e
      rw [this, bind_run, then_then]; exact repr_iff fun _ _ => ⟨fun l => l.2 e, fun l => ⟨fun q => absurd q e, fun _ => l⟩⟩
  | _ => exact o _ (by simp) (by simp)
/-- Behind the checks: stats, a new dict, is made, and then the truth of cumulative is asked once more. -/
def groupRun (k : Kinds) (o key cum : V) : M V := do
  let r ← newM 0 .nil
  let c ← truthM cum
  let l ← iterM (← readP (← readP o "traces") "_traces")
  let d ← (do if c = true then groupB k key l [] [] else groupA k key l [] [] : M Stats)
  return refill r (statsV d)
def GroupRun (k : Kinds) (o key cum : V) (w : World) (s : S) (y : R V) : Prop :=
  let End : Stats → S → Prop := fun d t => y = (.ok (newV s 0 (.dict (V.list (d.map fun p => V.list [p.2.1, p.2.2])))), t)
  Truth cum w s y fun c t => ReadP o "traces" w t y fun x t => ReadP x "_traces" w t y fun x t => Iter x w t y fun l t => (c = true → GroupB k key w y End l [] [] t) ∧ (¬c = true → GroupA k key w y End l [] [] t)
theorem groupRun_iff {k o key cum w s y} : GroupRun k o key cum w s y ↔ y = groupRun k o key cum w s := by
  unfold GroupRun groupRun; simp only [bind_run, newM_run, then_ok, ite_run, then_ite]
  exact truth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => if_iff (groupB_iff fun _ _ => Iff.rfl) (groupA_iff fun _ _ => Iff.rfl)
def groupBy (a : Kinds × V × V × V) : M V := do
  let (k, o, key, cum) := a
  if (← oneOf key ["traceback", "filename", "lineno"]) = true then do
    if (← truthM cum) = true then do
      if (← oneOf key ["lineno", "filename"]) = true then groupRun k o key cum else do let t ← keyText k key; raise (valueX (cs "cumulative mode cannot by used with key type " ++ t))
    else groupRun k o key cum
  else do let t ← reprM key; raise (valueX (cs "unknown key_type: " ++ t))
def GroupByAt (a : Kinds × V × V × V) (w : World) (s : S) (y : R V) : Prop := OneOf a.2.2.1 w y (fun b s =>
  (b = true → Truth a.2.2.2 w s y fun c s =>
    (c = true → OneOf a.2.2.1 w y (fun b s => (b = true → GroupRun a.1 a.2.1 a.2.2.1 a.2.2.2 w s y) ∧ (¬b = true → KeyText a.1 a.2.2.1 w s y fun t s => y = (.error (valueX (cs "cumulative mode cannot by used with key type " ++ t)), s))) ["lineno", "filename"] s) ∧
    (¬c = true → GroupRun a.1 a.2.1 a.2.2.1 a.2.2.2 w s y)) ∧
  (¬b = true → Repr a.2.2.1 w s y fun t s => y = (.error (valueX (cs "unknown key_type: " ++ t)), s))) ["traceback", "filename", "lineno"] s
theorem groupBy_iff {a w s y} : GroupByAt a w s y ↔ y = groupBy a w s := by
  unfold GroupByAt groupBy; simp only [bind_run, ite_run]
  exact oneOf_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (oneOf_iff fun _ _ => if_iff groupRun_iff (keyText_iff fun _ _ => Iff.rfl)) groupRun_iff) (repr_iff fun _ _ => Iff.rfl)

/-! ### statistics, compare_to, take_snapshot (:528-560) -/
def statistics (a : V × V × Option V) : M V := do
  let g ← meth a.1 "_group_by" [a.2.1, dflt a.2.2 (.bool false)]
  let l ← call "list" [← meth g "values"]
  let _ ← methK l "sort" [] (kws [("reverse", .bool true), ("key", cls "Statistic._sort_key")]); return l
def StatisticsAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ cum, Arg a.2.2 (.bool false) cum → Meth a.1 "_group_by" [a.2.1, cum] w s y fun g s => Meth g "values" [] w s y fun v s => On (w.ask "list" [v] s) y fun l s =>
  MethK l "sort" [] [(cs "reverse", .bool true), (cs "key", .meth (cs "Statistic._sort_key"))] w s y fun _ s => y = (.ok l, s)
theorem statistics_iff {a w s y} : StatisticsAt a w s y ↔ y = statistics a w s := by
  unfold StatisticsAt statistics; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => methK_iff fun _ _ => Iff.rfl
def compareTo (a : V × V × V × Option V) : M V := do
  let n ← meth a.1 "_group_by" [a.2.2.1, dflt a.2.2.2 (.bool false)]
  let o ← meth a.2.1 "_group_by" [a.2.2.1, dflt a.2.2.2 (.bool false)]
  let l ← call "_compare_grouped_stats" [o, n]
  let _ ← methK l "sort" [] (kws [("reverse", .bool true), ("key", cls "StatisticDiff._sort_key")]); return l
def CompareToAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ cum, Arg a.2.2.2 (.bool false) cum → Meth a.1 "_group_by" [a.2.2.1, cum] w s y fun n s => Meth a.2.1 "_group_by" [a.2.2.1, cum] w s y fun o s =>
  On (w.ask "_compare_grouped_stats" [o, n] s) y fun l s => MethK l "sort" [] [(cs "reverse", .bool true), (cs "key", .meth (cs "StatisticDiff._sort_key"))] w s y fun _ s => y = (.ok l, s)
theorem compareTo_iff {a w s y} : CompareToAt a w s y ↔ y = compareTo a w s := by
  unfold CompareToAt compareTo; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => methK_iff fun _ _ => Iff.rfl
def offX : X := builtinX "RuntimeError" [] (cs "the tracemalloc module must be tracing memory allocations to take a snapshot")
def takeSnapshot (_ : Unit) : M V := do
  if (← truthM (← call "is_tracing")) = true then do let t ← call "_get_traces"; let l ← call "get_traceback_limit"; call "Snapshot" [t, l] else raise offX
def TakeSnapshotAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "is_tracing" [] s) y fun b s => Truth b w s y fun b s =>
  (b = true → On (w.ask "_get_traces" [] s) y fun t s => On (w.ask "get_traceback_limit" [] s) y fun l s => y = w.ask "Snapshot" [t, l] s) ∧ (¬b = true → y = (.error offX, s))
theorem takeSnapshot_iff {a w s y} : TakeSnapshotAt a w s y ↔ y = takeSnapshot a w s := by
  unfold TakeSnapshotAt takeSnapshot; simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
