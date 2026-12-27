import PyLean.CoreLibs.SelectMod.MapWorld
import PyLean.CoreLibs.SelectMod.PollsWrongDefs

/-! What `select` of the poll-like selectors gives, for each answer of the lower selector -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

/-- The outside: the keys `d`, the answer of the lower selector, the class of an exception or numbers with events, and any answers about the timeout -/
structure Asked where
  d : Dict
  ans : Except String (List (Int × Int))
  low : Val → Bool
  prod : Val → Val → Val
  ceil : Val → Val
def Asked.call (A : Asked) (n : String) (a : List Val) (s : Unit) : Except Val Val × Unit := (match n, a with
  | "_.poll(_)", _ | "_.poll(_, _)", _ => match A.ans with
    | .ok l => .ok (.lst (l.map fun p => .tup [.int p.1, .int p.2]))
    | .error c => .error (.exc c [])
  | "_(_)", [_, .int i] | "_.get(_)", [_, .int i] => .ok (match A.d.get i with | some k => k.val | none => .none)
  | "~_", [.int a] => .ok (.int (-a - 1))
  | "_ & _", [.int a, .obj "_NOT_EPOLLIN"] => .ok (.int (andI a (-2)))
  | "_ & _", [.int a, .obj "_NOT_EPOLLOUT"] => .ok (.int (andI a (-5)))
  | "_ & _", [.int a, .int b] => .ok (.int (andI a b))
  | "_ | _", [.int a, .int b] => .ok (.int (orI a b))
  | "_ * _", [a, b] => .ok (A.prod a b)
  | "math.ceil(_)", [a] => .ok (A.ceil a)
  | _, _ => .error (.exc "TypeError" []), s)
def Asked.out (A : Asked) : Out' Unit where
  attr n o s := match n, o with
    | "_EVENT_READ", _ => .int 1
    | "_EVENT_WRITE", _ => .int 4
    | "events", .clo _ [_, _, c, _] => c
    | n, _ => .obj n
  setattr _ _ _ s := s
  call := A.call
  num _ _ _ := A.d.length
  test n a s := A.low (a.headD .none)
  same _ _ := false
  isExc c x := match x with | .exc d _ => c == d | _ => false
  view _ _ := none
/-- The events for an answer: 2 for writing if there is a bit that is not 1, and 1 for reading if there is one that is not 4 -/
def evsOf (e : Int) : Int := orI (if andI e (-2) = 0 then 0 else 2) (if andI e (-5) = 0 then 0 else 1)
def readyOf (d : Dict) (l : List (Int × Int)) : List Val := l.filterMap fun p => (d.get p.1).map fun k => .tup [k.val, .int (andI (evsOf p.2) k.ev)]
def start : Store Unit := ⟨(), []⟩
/-- For all keys, all answers and every timeout: the list has, for each answer in order whose number is registered, the key and those of the events that are in the events of the key; an InterruptedError gives the empty list, and any other exception goes on. So each item is a registered key with events that its own have. -/
def SelectLaw (select : World (Store Unit) Val → Nat → Val × Option Val → M (Store Unit) Val Val) : Prop := ∀ (A : Asked) (n : Nat) (t : Option Val),
  (∀ l, A.ans = .ok l → l.length < n → (select A.out.W n (self, t) start).1 = .ok (.lst (readyOf A.d l))) ∧
  (A.ans = .error "InterruptedError" → (select A.out.W n (self, t) start).1 = .ok (.lst [])) ∧
  ∀ c, A.ans = .error c → c ≠ "InterruptedError" → (select A.out.W n (self, t) start).1 = .error (.exc c [])
def SelectGives : Prop := SelectLaw (fun W => pollSelect W) ∧ SelectLaw (fun W => epollSelect W) ∧
  ∀ (d : Dict) (l : List (Int × Int)), ∀ v ∈ readyOf d l, ∃ i k m, d.get i = some k ∧ v = .tup [k.val, .int m] ∧ (k.ev ∈ [1, 2, 3] → andI m k.ev = m)

section
variable (A : Asked)
theorem a_call {n : String} (a : List Val) (u : Store Unit) (h : n ≠ "iter(_)") : A.out.W.call n a u = ((A.call n a ()).1, u) := by
  show callOf A.out n a u = _; unfold callOf; rw [ite_eq_right h]; rfl
theorem a_get (o : Val) (i : Int) (u : Store Unit) : A.out.W.call "_(_)" [o, .int i] u = (.ok (match A.d.get i with | some k => k.val | none => .none), u) := rfl
theorem a_get' (o : Val) (i : Int) (u : Store Unit) : A.out.W.call "_.get(_)" [o, .int i] u = (.ok (match A.d.get i with | some k => k.val | none => .none), u) := rfl
theorem a_not (i : Int) (u : Store Unit) : A.out.W.call "~_" [.int i] u = (.ok (.int (-i - 1)), u) := rfl
theorem a_and (i j : Int) (u : Store Unit) : A.out.W.call "_ & _" [.int i, .int j] u = (.ok (.int (andI i j)), u) := rfl
theorem a_in (i : Int) (u : Store Unit) : A.out.W.call "_ & _" [.int i, .obj "_NOT_EPOLLIN"] u = (.ok (.int (andI i (-2))), u) := rfl
theorem a_out (i : Int) (u : Store Unit) : A.out.W.call "_ & _" [.int i, .obj "_NOT_EPOLLOUT"] u = (.ok (.int (andI i (-5))), u) := rfl
theorem a_or (i j : Int) (u : Store Unit) : A.out.W.call "_ | _" [.int i, .int j] u = (.ok (.int (orI i j)), u) := rfl
theorem a_mul (i j : Val) (u : Store Unit) : A.out.W.call "_ * _" [i, j] u = (.ok (A.prod i j), u) := rfl
theorem a_ceil (i : Val) (u : Store Unit) : A.out.W.call "math.ceil(_)" [i] u = (.ok (A.ceil i), u) := rfl
theorem a_int : A.out.W.int = .int := rfl
theorem a_none : A.out.W.none = .none := rfl
theorem a_glob : A.out.W.glob = .obj := rfl
theorem a_tup : A.out.W.tup = .tup := rfl
theorem a_lst : A.out.W.lst = .lst := rfl
theorem a_truth (v : Val) (u : Store Unit) : A.out.W.truth v u = (.ok v.truth, u) := rfl
theorem a_isExc (c e : String) (l : List Val) : A.out.W.isExc c (.exc e l) = (c == e) := rfl
theorem a_read (u : Store Unit) : A.out.W.attr "_EVENT_READ" self u = (.ok (.int 1), u) := rfl
theorem a_write (u : Store Unit) : A.out.W.attr "_EVENT_WRITE" self u = (.ok (.int 4), u) := rfl
theorem a_events (k : Key) (u : Store Unit) : A.out.W.attr "events" k.val u = (.ok (.int k.ev), u) := rfl
theorem a_low (u : Store Unit) : A.out.W.attr "_selector" self u = (.ok (.obj "_selector"), u) := rfl
theorem a_keys (u : Store Unit) : A.out.W.attr "_fd_to_key" self u = (.ok (.obj "_fd_to_key"), u) := rfl
theorem a_getter (o : Val) (u : Store Unit) : A.out.W.attr "get" (.obj "_fd_to_key") u = (.ok (.obj "get"), u) := rfl
theorem a_pair (i j : Val) (u : Store Unit) : A.out.W.pair (.tup [i, j]) u = (.ok (i, j), u) := rfl
theorem a_test (c : String) (a : List Val) (u : Store Unit) : A.out.W.test c a u = (.ok (A.low (a.headD .none)), u) := rfl
theorem a_num (c : String) (a : List Val) (u : Store Unit) : A.out.W.num c a u = (.ok (A.d.length : Int), u) := rfl
theorem a_poll (a : List Val) (u : Store Unit) : A.out.W.call "_.poll(_)" a u = (match A.ans with | .ok l => .ok (.lst (l.map fun p => .tup [.int p.1, .int p.2])) | .error c => .error (.exc c []), u) := rfl
theorem a_poll' (a : List Val) (u : Store Unit) : A.out.W.call "_.poll(_, _)" a u = (match A.ans with | .ok l => .ok (.lst (l.map fun p => .tup [.int p.1, .int p.2])) | .error c => .error (.exc c []), u) := rfl
theorem pollTime_run (t : Val) (u : Store Unit) : ∃ v, pollTime A.out.W t u = (.ok v, u) := by
  unfold pollTime
  cases h : A.out.W.isNone t
  · cases h2 : A.low t <;> exact ⟨_, by simp [bind_run, pure_run, a_test, h2, a_mul, a_ceil, a_int]; rfl⟩
  · exact ⟨_, by simp [pure_run]; rfl⟩
theorem epollTime_run (t : Val) (u : Store Unit) : ∃ v, epollTime A.out.W t u = (.ok v, u) := by
  unfold epollTime
  cases h : A.out.W.isNone t
  · cases h2 : A.low t <;> exact ⟨_, by simp [bind_run, pure_run, a_test, h2, a_mul, a_ceil, a_int]; rfl⟩
  · exact ⟨_, by simp [pure_run]; rfl⟩
def addOne (d : Dict) (acc : List Val) (p : Int × Int) : List Val := match d.get p.1 with | some k => acc ++ [.tup [k.val, .int (andI (evsOf p.2) k.ev)]] | none => acc
theorem fold_ready (d : Dict) (l : List (Int × Int)) (acc : List Val) : l.foldl (addOne d) acc = acc ++ readyOf d l := by
  induction l generalizing acc with
  | nil => simp [readyOf]
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    rcases h : d.get p.1 with _ | k <;> simp [addOne, readyOf, h]
/-- The item of an answer, read back -/
def ansOf : Val → Int × Int | .tup [.int i, .int e] => (i, e) | _ => (0, 0)
theorem pollAdd_run (acc : List Val) (k : Key) (e : Int) (u : Store Unit) : pollAdd A.out.W self acc k.val (.int e) u = (.ok (acc ++ [.tup [k.val, .int (andI (evsOf e) k.ev)]]), u) := by
  unfold pollAdd offBit addReady evsOf
  by_cases h1 : andI e (-2) = 0 <;> by_cases h2 : andI e (-5) = 0 <;>
    simp [bind_run, pure_run, a_read, a_write, a_not, a_and, a_or, a_truth, Val.truth, h1, h2, a_int, a_events, a_tup]
theorem epollAdd_run (acc : List Val) (k : Key) (e : Int) (u : Store Unit) : epollAdd A.out.W acc k.val (.int e) u = (.ok (acc ++ [.tup [k.val, .int (andI (evsOf e) k.ev)]]), u) := by
  unfold epollAdd offGlob addReady evsOf
  by_cases h1 : andI e (-2) = 0 <;> by_cases h2 : andI e (-5) = 0 <;>
    simp [bind_run, pure_run, a_glob, a_in, a_out, a_and, a_or, a_truth, Val.truth, h1, h2, a_int, a_events, a_tup]
theorem foldl_ans (d : Dict) (l : List (Int × Int)) : (l.map fun p => Val.tup [.int p.1, .int p.2]).foldl (fun acc x => addOne d acc (ansOf x)) [] = readyOf d l := by
  rw [List.foldl_map]; exact (fold_ready d l []).trans (List.nil_append _)
theorem pollSelect_law : SelectLaw fun W => pollSelect W := by
  intro A n t
  obtain ⟨v, hv⟩ := pollTime_run A (t.getD .none) start
  refine ⟨fun l h hn => ?_, fun h => ?_, fun c h hc => ?_⟩
  · unfold pollSelect
    simp only [bind_run, a_none, hv, tryX, a_low, a_poll, h, pure_run, Bool.true_eq_false, ite_false, a_keys, a_getter]
    rw [over_pure A.out (l := l.map fun p => .tup [.int p.1, .int p.2]) (f := fun acc x => addOne A.d acc (ansOf x)) ?_ (by simpa using hn) (iter_lst A.out _ _ _), foldl_ans]
    · rfl
    · intro acc x u hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      rcases hg : A.d.get p.1 with _ | k
      · simp [bind_run, pure_run, a_pair, a_get, hg, a_truth, Val.truth, addOne, ansOf]
      · have : k.val.truth = true := rfl
        simp [bind_run, pure_run, a_pair, a_get, hg, a_truth, this, pollAdd_run, addOne, ansOf]
  · unfold pollSelect
    simp [bind_run, a_none, hv, tryX, on, a_low, a_poll, h, pure_run, a_isExc, a_lst]
  · have hc' : ¬"InterruptedError" = c := fun h => hc h.symm
    unfold pollSelect
    simp [bind_run, a_none, hv, tryX, on, a_low, a_poll, h, pure_run, a_isExc, hc']
theorem epollSelect_law : SelectLaw fun W => epollSelect W := by
  intro A n t
  obtain ⟨v, hv⟩ := epollTime_run A (t.getD .none) start
  refine ⟨fun l h hn => ?_, fun h => ?_, fun c h hc => ?_⟩
  · unfold epollSelect
    simp only [bind_run, a_none, hv, tryX, a_low, a_poll', h, pure_run, Bool.true_eq_false, ite_false, a_keys, a_num]
    rw [over_pure A.out (l := l.map fun p => .tup [.int p.1, .int p.2]) (f := fun acc x => addOne A.d acc (ansOf x)) ?_ (by simpa using hn) (iter_lst A.out _ _ _), foldl_ans]
    · rfl
    · intro acc x u hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      rcases hg : A.d.get p.1 with _ | k
      · simp [bind_run, pure_run, a_pair, a_get', hg, a_truth, Val.truth, addOne, ansOf]
      · have : k.val.truth = true := rfl
        simp [bind_run, pure_run, a_pair, a_get', hg, a_truth, this, epollAdd_run, addOne, ansOf]
  · unfold epollSelect
    simp [bind_run, a_none, hv, tryX, on, a_low, a_poll', h, pure_run, a_isExc, a_lst, a_keys, a_num]
  · have hc' : ¬"InterruptedError" = c := fun h => hc h.symm
    unfold epollSelect
    simp [bind_run, a_none, hv, tryX, on, a_low, a_poll', h, pure_run, a_isExc, hc', a_keys, a_num]
end
theorem selectGives_proven : SelectGives := by
  refine ⟨pollSelect_law, epollSelect_law, fun d l v hv => ?_⟩
  obtain ⟨p, _, h⟩ := List.mem_filterMap.mp hv
  rcases hg : d.get p.1 with _ | k
  · simp [hg] at h
  · simp only [hg, Option.map_some, Option.some.injEq] at h
    refine ⟨p.1, k, _, hg, h.symm, fun hk => ?_⟩
    have : evsOf p.2 ∈ [0, 1, 2, 3] := by unfold evsOf; by_cases h1 : andI p.2 (-2) = 0 <;> by_cases h2 : andI p.2 (-5) = 0 <;> simp only [h1, h2, ite_true, ite_false] <;> decide
    have key : ∀ e ∈ [(1 : Int), 2, 3], ∀ a ∈ [(0 : Int), 1, 2, 3], andI (andI a e) e = andI a e := by decide
    exact key _ hk _ this
def oneKey : Asked := ⟨[(3, ⟨.num 3, 3, 1, .none⟩)], .ok [(3, 16)], fun _ => false, fun _ _ => .none, fun _ => .none⟩
def evs : Except Val Val → List Int | .ok (.lst l) => l.map (fun v => match v with | .tup [_, .int i] => i | _ => -1) | _ => []
/-- One that looks only for bits that are not 1 -/
theorem selectGives_wrong1 : ¬SelectLaw fun W => pollSelect_w3 W := fun h =>
  absurd (congrArg evs ((h { oneKey with ans := .ok [(3, 1)] } 9 none).1 [(3, 1)] rfl (by decide))) (by decide +kernel)
/-- One that exchanges reading and writing -/
theorem selectGives_wrong2 : ¬SelectLaw fun W => epollSelect_w4 W := fun h =>
  absurd (congrArg evs ((h { oneKey with ans := .ok [(3, 1)] } 9 none).1 [(3, 1)] rfl (by decide))) (by decide +kernel)
end PyLean.CoreLibs.SelectMod
