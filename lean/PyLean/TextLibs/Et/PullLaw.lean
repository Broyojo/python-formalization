import PyLean.TextLibs.Et.LawBase
import PyLean.TextLibs.Et.Parse

/-! `XMLPullParser` gives the same events for every way to cut the input, whenever they are read. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lh (tryX_ok do_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- The input that expat has seen, the queue of events, and what `read_events` has yielded so far -/
structure Pull where
  seen : T
  queue : List Z
  got : List Z
/-- The world of the pull parser. `evs t` are the events that expat has reported when it has seen `t`; for more input it puts those that are new into the queue. -/
def pullW (evs : T → List Z) : World (Q Pull) Z := { base _ with
  attr := fun m o => match m, o with
    | "_parser", .self => give (.the "parser")
    | "_events_queue", .self => give (.the "queue")
    | m, _ => no m
  truth := fun o => match o with
    | .the "queue" => fun s => (.ok (!s.1.queue.isEmpty), s)
    | o => give o.truth
  test := fun m a => match m, a with
    | "isinstance(_, Exception)", [.exc _ _] => give true
    | "isinstance(_, Exception)", [_] => give false
    | m, _ => no m
  call := fun m a => match m, a with
    | "_.feed(_)", [.the "parser", .str t] => fun s => (.ok .none, ({ s.1 with seen := s.1.seen ++ t, queue := s.1.queue ++ (evs (s.1.seen ++ t)).drop (evs s.1.seen).length }, s.2))
    | "_.popleft()", [.the "queue"] => fun s => match s.1.queue with
      | x :: r => (.ok x, ({ s.1 with queue := r }, s.2))
      | [] => no "IndexError" s
    | "yield", [x] => fun s => (.ok .none, ({ s.1 with got := s.1.got ++ [x] }, s.2))
    | m, _ => no m }
/-- What a program does with the parser: `feed(t)`, or a loop over `read_events()` to its end -/
inductive Use where | feed (t : T) | read
def Use.run (evs : T → List Z) (n : Nat) : List Use → M (Q Pull) Z Unit
  | [] => pure ()
  | .feed t :: r => do pullFeed (pullW evs) (.self, .str t); run evs n r
  | .read :: r => do readEvents (pullW evs) n .self; run evs n r
def Use.input : List Use → T | [] => [] | .feed t :: r => t ++ input r | .read :: r => input r
theorem read_run (evs : T → List Z) : ∀ (q : List Z) (n : Nat) (seen : T) (got : List Z) (r), q.length < n → (∀ x ∈ q, ∀ c l, x ≠ .exc c l) → readEvents (pullW evs) n .self (⟨seen, q, got⟩, r) = (.ok (), (⟨seen, [], got ++ q⟩, r))
  | [], n + 1, seen, got, r, _, _ => by rw [List.append_nil]; rfl
  | x :: q, n + 1, seen, got, r, hn, h => by
    have ih := read_run evs q n seen (got ++ [x]) r (by simpa using hn) fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold readEvents at ih ⊢
    have e0 (s : Q Pull) (f : Z → M (Q Pull) Z Unit) : ((pullW evs).attr "_events_queue" .self >>= f) s = f (.the "queue") s := rfl
    rw [e0] at ih ⊢
    have hx : (pullW evs).test "isinstance(_, Exception)" [x] (⟨seen, q, got⟩, r) = (.ok false, (⟨seen, q, got⟩, r)) := by
      cases x <;> first | rfl | exact absurd rfl (h _ List.mem_cons_self _ _)
    rw [whileX.eq_2]
    refine Eq.trans (bind_ok (a := Sum.inl ()) (s' := ((⟨seen, q, got ++ [x]⟩ : Pull), r)) ?_) (Eq.trans ih (by rw [List.append_assoc]; rfl))
    refine Eq.trans (bind_ok (a := true) (s' := ((⟨seen, x :: q, got⟩ : Pull), r)) rfl) ?_
    refine Eq.trans (bind_ok (a := x) (s' := ((⟨seen, q, got⟩ : Pull), r)) rfl) ?_
    exact (bind_ok hx).trans rfl
theorem feed_run (evs : T → List Z) (t seen : T) (q got : List Z) (r) : pullFeed (pullW evs) (.self, .str t) (⟨seen, q, got⟩, r) = (.ok (), (⟨seen ++ t, q ++ (evs (seen ++ t)).drop (evs seen).length, got⟩, r)) := by
  cases t with
  | nil => rw [List.append_nil, List.drop_length, List.append_nil]; rfl
  | cons x t => rfl
/-- For any function `evs` in which more input only adds events (none of them an exception, and none for no input), and any program that feeds pieces of the input and reads events in any order: no call fails, and what was yielded followed by what is still in the queue is `evs` of the whole input. So the way in which the input is cut, empty pieces included, and the times of the reads make no difference. -/
def PullLaw : Prop := ∀ (evs : T → List Z) (n : Nat) (l : List Use), (∀ a b, evs a <+: evs (a ++ b)) → (∀ a, ∀ x ∈ evs a, ∀ c l, x ≠ .exc c l) → evs [] = [] → (evs (Use.input l)).length < n →
  ∃ q got, Use.run evs n l (⟨[], [], []⟩, []) = (.ok (), (⟨Use.input l, q, got⟩, [])) ∧ got ++ q = evs (Use.input l) ∧ (l.getLast? = some .read → q = [])
theorem use_run (evs : T → List Z) (n : Nat) (hm : ∀ a b, evs a <+: evs (a ++ b)) (he : ∀ a, ∀ x ∈ evs a, ∀ c l, x ≠ .exc c l) : ∀ (l : List Use) (seen : T) (q got : List Z), got ++ q = evs seen → (evs (seen ++ Use.input l)).length < n →
    ∃ q' got', Use.run evs n l (⟨seen, q, got⟩, []) = (.ok (), (⟨seen ++ Use.input l, q', got'⟩, [])) ∧ got' ++ q' = evs (seen ++ Use.input l) ∧ (l.getLast? = some .read → q' = [])
  | [], seen, q, got, h, _ => ⟨q, got, by rw [Use.input, List.append_nil]; rfl, by rw [Use.input, List.append_nil]; exact h, by simp⟩
  | .feed t :: l, seen, q, got, h, hn => by
    rw [Use.input, ← List.append_assoc] at hn ⊢
    obtain ⟨w, hw⟩ := hm seen t
    have hd : (evs (seen ++ t)).drop (evs seen).length = w := by rw [← hw]; exact List.drop_left
    obtain ⟨q', got', h1, h2, h3⟩ := use_run evs n hm he l (seen ++ t) (q ++ w) got (by rw [← List.append_assoc, h, hw]) hn
    refine ⟨q', got', (bind_ok (feed_run evs t seen q got [])).trans (by rw [hd]; exact h1), h2, fun h => h3 ?_⟩
    cases l with
    | nil => simp at h
    | cons a l => simpa using h
  | .read :: l, seen, q, got, h, hn => by
    rw [Use.input] at hn ⊢
    have hl : q.length < n := by
      obtain ⟨w, hw⟩ := hm seen (Use.input l)
      have : (evs seen).length ≤ (evs (seen ++ Use.input l)).length := by rw [← hw]; simp
      rw [← h] at this; simp at this; omega
    have hr := read_run evs q n seen got [] hl fun x hx => he seen x (by rw [← h]; exact List.mem_append_right _ hx)
    obtain ⟨q', got', h1, h2, h3⟩ := use_run evs n hm he l seen [] (got ++ q) (by rw [List.append_nil, h]) hn
    refine ⟨q', got', (bind_ok hr).trans h1, h2, fun h => ?_⟩
    cases l with
    | nil =>
      have h1 : ((.ok (), (⟨seen, [], got ++ q⟩, [])) : Except Z Unit × Q Pull) = (.ok (), (⟨seen ++ Use.input [], q', got'⟩, [])) := h1
      simp only [Prod.mk.injEq, Pull.mk.injEq] at h1; exact h1.2.1.2.1.symm
    | cons a l => exact h3 (by simpa using h)
theorem pullLaw_proven : PullLaw := by
  intro evs n l hm he h0 hn
  exact use_run evs n hm he l [] [] [] (by rw [h0]; rfl) hn
end PyLean.TextLibs.Et
