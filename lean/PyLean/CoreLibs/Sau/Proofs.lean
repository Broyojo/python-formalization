import PyLean.CoreLibs.Sau.Laws

/-! Sau: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Sau
open PyLean.CoreLibs.Flp (T cs)

theorem Computes.map {X Y : Type} {f : Nat → Option X} {P : X → Prop} (c : Computes f P) {g : Nat → Option Y} {k : X → Y} (h : ∀ n, g n = (f n).map k) {Q : Y → Prop} (q : ∀ y, Q y ↔ ∃ x, P x ∧ y = k x) : Computes g Q := by
  constructor
  · intro n r e
    rw [h] at e
    cases f' : f n with
    | none => rw [f'] at e; cases e
    | some x => rw [f'] at e; cases e; exact (q _).2 ⟨x, c.1 n x f', rfl⟩
  · intro r e
    obtain ⟨x, p, rfl⟩ := (q r).1 e
    obtain ⟨n, a⟩ := c.2 x p
    exact ⟨n, fun m l => by rw [h, a m l]; rfl⟩
theorem Computes.const {X : Type} {f : Nat → Option X} {x : X} (h : ∀ n, f n = some x) {P : X → Prop} (p : ∀ r, P r ↔ r = x) : Computes f P :=
  ⟨fun n r e => (p r).2 (by rw [h] at e; cases e; rfl), fun r e => ⟨0, fun m _ => by rw [h, (p r).1 e]⟩⟩
theorem Computes.eq {X : Type} {f g : Nat → Option X} {P : X → Prop} (a : Computes f P) (b : Computes g P) {n k : Nat} (x : (f n).isSome) (y : (g k).isSome) : f n = g k := by
  obtain ⟨x, p⟩ := Option.isSome_iff_exists.1 x
  obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 y
  obtain ⟨i, u⟩ := b.2 x (a.1 _ _ p)
  obtain ⟨j, v⟩ := b.2 y (b.1 _ _ q)
  rw [p, q, ← u (max i j) (Nat.le_max_left ..), ← v (max i j) (Nat.le_max_right ..)]

section
variable {O H V S : Type} (W : World O H V S)
theorem cloop_sound (event : List Nat) (args : O) : ∀ n i s r, cloop W event args n i s = some r → CRun W event args i s r.1 r.2
  | 0, _, _, _, h => by cases h
  | n + 1, i, s, r, h => by
    unfold cloop at h
    cases q : s.chooks[i]? with
    | none => simp only [q] at h; cases h; exact .over q
    | some e =>
      simp only [q] at h
      cases c : W.chook e event args s with
      | mk a t =>
        rw [c] at h
        by_cases neg : a < 0
        · rw [if_pos neg] at h; cases h; exact .refused q c neg
        · rw [if_neg neg] at h; exact .next q c (by omega) (cloop_sound event args n (i + 1) t r h)
theorem cloop_complete {event : List Nat} {args : O} {i s b t} (h : CRun W event args i s b t) : ∃ n, ∀ m, n ≤ m → cloop W event args m i s = some (b, t) := by
  induction h with
  | over q => exact ⟨1, fun m l => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l; simp only [cloop, q]⟩
  | refused q c neg => exact ⟨1, fun m l => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l; simp only [cloop, q, c, if_pos neg]⟩
  | next q c p _ ih =>
    obtain ⟨n, a⟩ := ih
    refine ⟨n + 1, fun m l => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 n) l)
    simp only [cloop, q, c, if_neg (Int.not_lt.2 p)]
    exact a m (by omega)
/-- One step of the loop over the hooks of Python: whether it goes on, and the state -/
def step (hook name args : O) (s : St O H S) : Bool × St O H S :=
  let (can, o, s) := W.cantrace hook s
  let (can, s) := match o with
    | some o => W.isTrue o s
    | none => (can, s)
  if can < 0 then (false, s) else
  let s := if can ≠ 0 then leave s else s
  let (o, s) := W.call hook name args s
  let s := if can ≠ 0 then enter s else s
  (o.isSome, s)
theorem pyloop_step (name args : O) (n i : Nat) (s : St O H S) : pyloop W name args (n + 1) i s = match (s.hooks.getD [])[i]? with
    | none => some (atEnd_ W s)
    | some hook => if (step W hook name args s).1 = true then pyloop W name args n (i + 1) (step W hook name args s).2 else some (step W hook name args s).2 := by
  rw [pyloop]
  cases (s.hooks.getD [])[i]? with
  | none => rfl
  | some hook =>
    have k : ∀ (can : Int) (u : St O H S), (if can < 0 then some u else
        match (W.call hook name args (if can ≠ 0 then leave u else u)).1 with
        | none => some (if can ≠ 0 then enter (W.call hook name args (if can ≠ 0 then leave u else u)).2 else (W.call hook name args (if can ≠ 0 then leave u else u)).2)
        | some _ => pyloop W name args n (i + 1) (if can ≠ 0 then enter (W.call hook name args (if can ≠ 0 then leave u else u)).2 else (W.call hook name args (if can ≠ 0 then leave u else u)).2)) =
        (let r : Bool × St O H S := if can < 0 then (false, u) else ((W.call hook name args (if can ≠ 0 then leave u else u)).1.isSome, if can ≠ 0 then enter (W.call hook name args (if can ≠ 0 then leave u else u)).2 else (W.call hook name args (if can ≠ 0 then leave u else u)).2)
         if r.1 = true then pyloop W name args n (i + 1) r.2 else some r.2) := fun can u => by
      by_cases neg : can < 0
      · simp only [if_pos neg]; rfl
      · simp only [if_neg neg]
        cases (W.call hook name args (if can ≠ 0 then leave u else u)).1 <;> rfl
    rcases c : W.cantrace hook s with ⟨r, _ | o, u⟩
    · simp only [step, c]; exact k r u
    · simp only [step, c]; exact k (W.isTrue o u).1 (W.isTrue o u).2
theorem canTrace_det {hook : O} {s : St O H S} {can t} (h : CanTrace W hook s can t) : (match (W.cantrace hook s).2.1 with | some o => W.isTrue o (W.cantrace hook s).2.2 | none => ((W.cantrace hook s).1, (W.cantrace hook s).2.2)) = (can, t) := by
  rcases c : W.cantrace hook s with ⟨r, _ | o, u⟩
  · obtain ⟨rfl, rfl⟩ := h.1 _ _ c; rfl
  · exact h.2 _ _ _ c
theorem canTrace_is (hook : O) (s : St O H S) : ∃ can t, CanTrace W hook s can t := by
  rcases c : W.cantrace hook s with ⟨r, _ | o, u⟩
  · exact ⟨r, u, fun _ _ h => by rw [c] at h; cases h; exact ⟨rfl, rfl⟩, fun _ _ _ h => by rw [c] at h; cases h⟩
  · exact ⟨(W.isTrue o u).1, (W.isTrue o u).2, fun _ _ h => by (rw [c] at h; cases h), fun _ _ _ h => by rw [c] at h; cases h; rfl⟩
theorem called_det {hook name args : O} {can : Int} {s : St O H S} {o t} (h : Called W hook name args can s o t) : ((W.call hook name args (if can ≠ 0 then leave s else s)).1, if can ≠ 0 then enter (W.call hook name args (if can ≠ 0 then leave s else s)).2 else (W.call hook name args (if can ≠ 0 then leave s else s)).2) = (o, t) := by
  by_cases z : can = 0
  · simp [z, h.1 z]
  · obtain ⟨u, a, rfl⟩ := h.2 z
    simp [z, leave, enter, a]
theorem called_is (hook name args : O) (can : Int) (s : St O H S) : ∃ o t, Called W hook name args can s o t := by
  by_cases z : can = 0
  · exact ⟨_, _, fun _ => rfl, fun h => absurd z h⟩
  · exact ⟨_, _, fun h => absurd h z, fun _ => ⟨_, rfl, rfl⟩⟩
theorem step_neg {hook name args : O} {s : St O H S} {can t} (h : CanTrace W hook s can t) (neg : can < 0) : step W hook name args s = (false, t) := by
  have := canTrace_det W h
  simp only [step, this, if_pos neg]
theorem step_pos {hook name args : O} {s : St O H S} {can t o u} (h : CanTrace W hook s can t) (p : 0 ≤ can) (c : Called W hook name args can t o u) : step W hook name args s = (o.isSome, u) := by
  have a := canTrace_det W h
  have b := called_det W c
  simp only [step, a, if_neg (Int.not_lt.2 p)]
  injection b with b1 b2
  simp only [b1, b2]
theorem atEnd_is (name args : O) {i : Nat} {s : St O H S} (q : (s.hooks.getD [])[i]? = none) : PRun W name args i s (atEnd_ W s) := by
  unfold atEnd_
  cases e : s.exc with
  | none => exact .over q (fun _ h => by rw [e] at h; cases h)
  | some x => cases t : W.isStopIteration x with
    | true => rw [if_pos (by simpa using t)]; exact .dropped q e t
    | false => rw [if_neg (by simp [t])]; exact .over q (fun _ h => by rw [e] at h; cases h; exact t)
theorem pyloop_sound (name args : O) : ∀ n i s r, pyloop W name args n i s = some r → PRun W name args i s r
  | 0, _, _, _, h => by cases h
  | n + 1, i, s, r, h => by
    rw [pyloop_step] at h
    cases q : (s.hooks.getD [])[i]? with
    | none => simp only [q] at h; cases h; exact atEnd_is W name args q
    | some hook =>
      simp only [q] at h
      obtain ⟨can, t, ct⟩ := canTrace_is W hook s
      by_cases neg : can < 0
      · rw [step_neg W ct neg] at h; cases h; exact .unknown q ct neg
      · obtain ⟨o, u, c⟩ := called_is W hook name args can t
        rw [step_pos W ct (by omega) c] at h
        cases o with
        | none => cases h; exact .raised q ct (by omega) c
        | some o => exact .next q ct (by omega) c (pyloop_sound name args n (i + 1) u r h)
theorem pyloop_complete {name args : O} {i s t} (h : PRun W name args i s t) : ∃ n, ∀ m, n ≤ m → pyloop W name args m i s = some t := by
  induction h with
  | @over i s q n => exact ⟨1, fun m l => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
      simp only [pyloop_step, q, atEnd_]
      cases e : s.exc with
      | none => rfl
      | some x => rw [if_neg (by simp [n x e])]⟩
  | dropped q e t => exact ⟨1, fun m l => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l; simp only [pyloop_step, q, atEnd_, e]; rw [if_pos (by simpa using t)]⟩
  | unknown q ct neg => exact ⟨1, fun m l => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l; simp only [pyloop_step, q, step_neg W ct neg]; rfl⟩
  | raised q ct p c => exact ⟨1, fun m l => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l; simp only [pyloop_step, q, step_pos W ct p c]; rfl⟩
  | next q ct p c _ ih =>
    obtain ⟨n, a⟩ := ih
    refine ⟨n + 1, fun m l => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 n) l)
    simp only [pyloop_step, q, step_pos W ct p c]
    exact a m (by omega)

theorem args_is (fmt : List Nat) (vargs : V) (s : St O H S) (a t) : Args W fmt vargs s a t ↔ args_ W fmt vargs s = (a, t) := by
  unfold Args args_
  by_cases z : fmt = []
  · simp [z]
  · rcases b : W.build fmt vargs s with ⟨_ | o, u⟩
    · simp only [if_pos (show fmt ≠ [] from z)]
      exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := (h.2 z).1 u rfl; rfl, fun h => by cases h; exact ⟨fun q => absurd q z, fun _ => ⟨fun _ q => by cases q; exact ⟨rfl, rfl⟩, fun _ _ q => by cases q⟩⟩⟩
    · simp only [if_pos (show fmt ≠ [] from z)]
      cases y : W.isTuple o with
      | false =>
        rw [if_pos rfl]
        exact ⟨fun h => ((h.2 z).2 o u rfl).2 y, fun h => ⟨fun q => absurd q z, fun _ => ⟨fun _ q => by (cases q), fun _ _ q => by cases q; exact ⟨fun n => by (rw [y] at n; cases n), fun _ => h⟩⟩⟩⟩
      | true =>
        rw [if_neg (by decide)]
        exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := ((h.2 z).2 o u rfl).1 y; rfl, fun h => by cases h; exact ⟨fun q => absurd q z, fun _ => ⟨fun _ q => by (cases q), fun _ _ q => by cases q; exact ⟨fun _ => ⟨rfl, rfl⟩, fun n => by rw [y] at n; cases n⟩⟩⟩⟩
theorem should_is (s : St O H S) : should_ (some s) = true ↔ s.chooks ≠ [] ∨ s.hooks ≠ none := by
  unfold should_
  cases a : s.chooks <;> cases b : s.hooks <;> simp [a, b]
theorem should_not (s : St O H S) : should_ (some s) = false ↔ s.chooks = [] ∧ s.hooks = none := by
  unfold should_
  cases a : s.chooks <;> cases b : s.hooks <;> simp [a, b]

/-- sys_audit_tstate() behind the checks at its beginning -/
def body_ (n : Nat) (event fmt : List Nat) (vargs : V) (s : St O H S) : Option (Int × St O H S) := match args_ W fmt vargs { s with exc := none } with
  | (none, s) => some (-1, s)
  | (some args, t) => match cloop W event args n 0 t with
    | none => none
    | some (false, s) => some (-1, s)
    | some (true, u) => match u.hooks with
      | none => some (0, { u with exc := s.exc })
      | some _ => match W.str event u with
        | (none, s) => some (-1, s)
        | (some name, u) => match pyloop W name args n 0 (enter u) with
          | none => none
          | some u => if (leave u).exc.isSome then some (-1, leave u) else some (0, { leave u with exc := s.exc })
theorem tstate_eq (n : Nat) (event : List Nat) (fmt : Option (List Nat)) (vargs : V) (s : St O H S) (h : should_ (some s) = true) : tstate_ W n true event fmt vargs s = body_ W n event (fmt.getD []) vargs s := by
  unfold tstate_ body_
  rw [if_neg (by decide), h, if_neg (by decide)]
  rcases q : args_ W (fmt.getD []) vargs { s with exc := none } with ⟨_ | a, t⟩ <;> (simp only [q] <;> rfl)
theorem body_computes (event fmt : List Nat) (vargs : V) (s : St O H S) : Computes (fun n => body_ W n event fmt vargs s) (Ends W event fmt vargs s) := by
  constructor
  · intro n r h
    simp only [body_] at h
    rcases a' : args_ W fmt vargs { s with exc := none } with ⟨_ | a, t⟩
    · simp only [a'] at h; cases h; exact .noArgs ((args_is ..).2 a')
    · have A := (args_is W ..).2 a'
      simp only [a'] at h
      rcases c : cloop W event a n 0 t with _ | ⟨_ | _, u⟩
      · simp only [c] at h; cases h
      · simp only [c] at h; cases h; exact .refused A (cloop_sound W _ _ _ _ _ _ c)
      · have C := cloop_sound W _ _ _ _ _ _ c
        simp only [c] at h
        cases k : u.hooks with
        | none => simp only [k] at h; cases h; rw [show ({ u with exc := s.exc, hooks := none } : St O H S) = { u with exc := s.exc } by rw [← k]]; exact .onlyC A C k
        | some l =>
          have K : u.hooks ≠ none := by rw [k]; exact fun q => by cases q
          simp only [k] at h
          rcases e : W.str event u with ⟨_ | name, v⟩
          · simp only [e] at h; cases h; exact .noName A C K e
          · simp only [e] at h
            cases p : pyloop W name a n 0 (enter v) with
            | none => simp only [p] at h; cases h
            | some w =>
              have P := pyloop_sound W _ _ _ _ _ _ p
              simp only [p] at h
              cases x : w.exc with
              | none => simp only [leave, x] at h; cases h; exact .heard A C K e P x
              | some y => simp only [leave, x] at h; cases h; rw [← x]; exact .raised A C K e P (by rw [x]; exact fun q => by cases q)
  · intro r h
    cases h with
    | noArgs A => exact ⟨0, fun m _ => by simp only [body_, (args_is W ..).1 A]⟩
    | refused A C =>
      obtain ⟨n, c⟩ := cloop_complete W C
      exact ⟨n, fun m l => by simp only [body_, (args_is W ..).1 A, c m l]⟩
    | onlyC A C k =>
      obtain ⟨n, c⟩ := cloop_complete W C
      exact ⟨n, fun m l => by simp only [body_, (args_is W ..).1 A, c m l, k]⟩
    | noName A C k e =>
      obtain ⟨n, c⟩ := cloop_complete W C
      obtain ⟨l', k⟩ := Option.ne_none_iff_exists'.1 k
      exact ⟨n, fun m l => by simp only [body_, (args_is W ..).1 A, c m l, k, e]⟩
    | raised A C k e P x =>
      obtain ⟨n, c⟩ := cloop_complete W C
      obtain ⟨n', p⟩ := pyloop_complete W P
      obtain ⟨l', k⟩ := Option.ne_none_iff_exists'.1 k
      obtain ⟨y, x⟩ := Option.ne_none_iff_exists'.1 x
      refine ⟨max n n', fun m l => ?_⟩
      have p := p m (Nat.le_trans (Nat.le_max_right ..) l)
      simp only [body_, (args_is W ..).1 A, c m (Nat.le_trans (Nat.le_max_left ..) l), k, e, enter, p, leave, x]
      rfl
    | heard A C k e P x =>
      obtain ⟨n, c⟩ := cloop_complete W C
      obtain ⟨n', p⟩ := pyloop_complete W P
      obtain ⟨l', k⟩ := Option.ne_none_iff_exists'.1 k
      refine ⟨max n n', fun m l => ?_⟩
      have p := p m (Nat.le_trans (Nat.le_max_right ..) l)
      simp only [body_, (args_is W ..).1 A, c m (Nat.le_trans (Nat.le_max_left ..) l), k, e, enter, p, leave, x]
      rfl
theorem tstate_computes (ts : Bool) (event : List Nat) (fmt : Option (List Nat)) (vargs : V) (s : St O H S) : Computes (fun n => tstate_ W n ts event fmt vargs s) (Result W ts event (fmt.getD []) vargs s) := by
  cases ts with
  | false => exact .const (x := (0, s)) (fun n => rfl) fun r => ⟨fun h => h.1 (.inl rfl), fun h => ⟨fun _ => h, fun q => by cases q⟩⟩
  | true => cases h : should_ (some s) with
    | false =>
      refine .const (x := (0, s)) (fun n => by simp only [tstate_, h]; rfl) fun r => ⟨fun q => q.1 (.inr ((should_not s).1 h)), fun q => ⟨fun _ => q, fun _ k => ?_⟩⟩
      rw [(should_is s).2 k] at h; cases h
    | true =>
      refine (body_computes W event (fmt.getD []) vargs s).map (k := id) (fun n => by rw [tstate_eq W n event fmt vargs s h]; simp) fun r => ?_
      refine ⟨fun q => ⟨r, q.2 rfl ((should_is s).1 h), rfl⟩, fun q => ?_⟩
      obtain ⟨x, p, rfl⟩ := q
      refine ⟨fun k => ?_, fun _ _ => p⟩
      rcases k with k | k
      · cases k
      · rw [(should_not s).2 k] at h; cases h
end

theorem insert_eq {H : Type} : ∀ (l : List H) e, insert_ l e = l ++ [e]
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, e => by rw [insert_, insert_eq (b :: l) e]; rfl
theorem any_or {O : Type} (p : O → Bool) (o : Option O) : (o.any p = true ∧ (∃ e, o = some e ∧ p e = true)) ∨ (o.any p = false ∧ ∀ e, o = some e → p e = false) := by
  cases o with
  | none => exact .inr ⟨rfl, fun _ h => by cases h⟩
  | some e => cases h : p e with
    | true => exact .inl ⟨h, e, rfl, h⟩
    | false => exact .inr ⟨h, fun _ q => by cases q; exact h⟩
/-- What follows the event sys.addaudithook, with `add` for the case that no hook refused -/
theorem after_iff {O H S Y : Type} (p : O → Bool) (good : St O H S → Y) (bad : St O H S → Y) (add : St O H S → Y) (Added : St O H S → Y → Prop) (x : Int × St O H S) (a : ∀ r, Added x.2 r ↔ r = add x.2) (r : Y) :
    ((0 ≤ x.1 → Added x.2 r) ∧ (x.1 < 0 → (∀ e, x.2.exc = some e → p e = true → r = good x.2) ∧ ((∀ e, x.2.exc = some e → p e = false) → r = bad x.2))) ↔
      r = if x.1 < 0 then (if x.2.exc.any p = true then good x.2 else bad x.2) else add x.2 := by
  by_cases neg : x.1 < 0
  · rw [if_pos neg]
    rcases any_or p x.2.exc with ⟨h, e, q, t⟩ | ⟨h, q⟩
    · rw [if_pos h]
      exact ⟨fun k => (k.2 neg).1 e q t, fun k => ⟨fun n => by omega, fun _ => ⟨fun _ _ _ => k, fun n => by rw [n e q] at t; cases t⟩⟩⟩
    · rw [if_neg (by rw [h]; decide)]
      exact ⟨fun k => (k.2 neg).2 q, fun k => ⟨fun n => by omega, fun _ => ⟨fun e a b => by (rw [q e a] at b; cases b), fun _ => k⟩⟩⟩
  · rw [if_neg neg]
    exact ⟨fun k => (a r).1 (k.1 (by omega)), fun k => ⟨fun _ => (a r).2 k, fun n => absurd n neg⟩⟩

theorem law : Law fns where
  should := ⟨rfl, should_is⟩
  tstate W _ ts event fmt vargs s := tstate_computes W ts event fmt vargs s
  audit W _ ts event fmt vargs s := tstate_computes W ts event fmt vargs s
  publicAudit W _ event fmt vargs s := tstate_computes W s.thread event fmt vargs s
  auditTuple W _ event s := by
    refine ⟨tstate_computes W s.thread event none W.noargs s, fun a => ⟨fun h => ?_, fun h n => ?_⟩⟩
    · have : ∀ n, auditTuple_ W n event (some a) s = tstate_ W n s.thread event (some fmtO) (W.one a) s := fun n => by
        simp only [auditTuple_, h]; rfl
      simp only [fns, this]
      exact tstate_computes W s.thread event (some fmtO) (W.one a) s
    · simp only [fns, auditTuple_, h]; rfl
  clear W _ ts s := by
    refine ⟨fun h n => ?_, fun h f t e => ?_⟩
    · rcases h with h | h
      · simp only [fns, clear_, h]; rfl
      · simp only [fns, clear_, h]; cases ts <;> rfl
    · subst h
      refine (tstate_computes W true (bytes "cpython._PySys_ClearAuditHooks") none W.noargs t).map (k := fun x => { x.2 with exc := none, chooks := [] }) (fun n => ?_) fun y => ⟨fun ⟨r, v, a, b⟩ => ⟨(r, v), a, b⟩, fun ⟨x, a, b⟩ => ⟨x.1, x.2, a, b⟩⟩
      have : (if s.verbose ≠ 0 then W.stderr (cs "# clear sys.audit hooks\n") s else s) = t := by rw [e]; by_cases z : s.verbose = 0 <;> simp [z]
      simp only [fns, clear_, f, this, audit_]
      cases tstate_ W n true (bytes "cpython._PySys_ClearAuditHooks") none W.noargs t <;> rfl
  insert := insert_eq
  addC W _ hook s := by
    let add (ts : Bool) (s : St _ _ _) := match W.malloc s with
      | (false, s) => (-1, if ts = true then W.noMemory s else s)
      | (true, s) => ((0 : Int), { s with chooks := s.chooks ++ [hook] })
    have a : ∀ ts s r, AddedC W ts hook s r ↔ r = add ts s := fun ts s r => by
      simp only [AddedC, add]
      rcases W.malloc s with ⟨_ | _, t⟩
      · cases ts
        · exact ⟨fun h => (h.2 t rfl).2 rfl, fun h => ⟨fun _ q => by (cases q), fun _ q => by cases q; exact ⟨fun n => by (cases n), fun _ => h⟩⟩⟩
        · exact ⟨fun h => (h.2 t rfl).1 rfl, fun h => ⟨fun _ q => by (cases q), fun _ q => by cases q; exact ⟨fun _ => h, fun n => by cases n⟩⟩⟩
      · exact ⟨fun h => h.1 t rfl, fun h => ⟨fun _ q => by cases q; exact h, fun _ q => by cases q⟩⟩
    have b : ∀ ts (s : St _ _ _), (match W.malloc s with
      | (false, s) => some (-1, if ts = true then W.noMemory s else s)
      | (true, s) => some ((0 : Int), { s with chooks := insert_ s.chooks hook })) = some (add ts s) := fun ts s => by
      simp only [add, insert_eq]
      rcases W.malloc s with ⟨_ | _, t⟩ <;> rfl
    refine ⟨fun h n => ⟨add false s, ?_, (a ..).2 rfl⟩, fun i t => ?_⟩
    · have : (if s.initialized = true then s.thread else false) = false := by rcases h with h | h <;> simp [h]
      simp only [fns, addC_, this]
      exact b false s
    · refine (tstate_computes W true (bytes "sys.addaudithook") none W.noargs s).map (k := fun x => if x.1 < 0 then (if x.2.exc.any W.isRuntimeError = true then (0, { x.2 with exc := none }) else (-1, x.2)) else add true x.2) (fun n => ?_) fun y => ?_
      · have e : (if s.initialized = true then s.thread else false) = true := by rw [i, t]; rfl
        simp only [fns, addC_, e, audit_, if_true]
        cases tstate_ W n true (bytes "sys.addaudithook") none W.noargs s with
        | none => rfl
        | some x =>
          simp only [if_true, Option.map_some]
          have c := b true x.2
          simp only [if_true] at c
          split
          · split <;> rfl
          · exact c
      · have k := fun x : Int × St _ _ _ => after_iff W.isRuntimeError (fun t => ((0 : Int), { t with exc := none })) (fun t => (-1, t)) (add true) (AddedC W true hook) x (a true x.2) y
        exact ⟨fun ⟨q, t, h, l⟩ => ⟨(q, t), h, (k (q, t)).1 l⟩, fun ⟨x, h, l⟩ => ⟨x.1, x.2, h, (k x).2 l⟩⟩
  addPy W _ keeps hook s := by
    let app (l : List _) (s : St _ _ _) := match W.append hook s with
      | (false, s) => (none, s)
      | (true, s) => (some W.nothing, { s with hooks := some (l ++ [hook]) })
    let add (s : St _ _ _) := match s.hooks with
      | none => match W.newList s with
        | (false, s) => (none, s)
        | (true, s) => app [] { s with hooks := some [] }
      | some l => app l s
    have p : ∀ l (s : St _ _ _) r, s.hooks = some l → (((∀ t, W.append hook s = (true, t) → t.hooks = some l → r = (some W.nothing, { t with hooks := some (l ++ [hook]) })) ∧ ∀ t, W.append hook s = (false, t) → r = (none, t)) ↔ r = app l s) := fun l s r h => by
      have k := keeps hook s
      simp only [app]
      rcases c : W.append hook s with ⟨_ | _, t⟩
      · exact ⟨fun h => h.2 t rfl, fun h => ⟨fun _ q => by (cases q), fun _ q => by cases q; exact h⟩⟩
      · rw [c] at k
        exact ⟨fun h' => h'.1 t rfl (k.trans h), fun h => ⟨fun _ q _ => by cases q; exact h, fun _ q => by cases q⟩⟩
    have a : ∀ s r, AddedPy W hook s r ↔ r = add s := fun s r => by
      simp only [AddedPy, add]
      cases h : s.hooks with
      | some l =>
        exact ⟨fun k => (p l s r h).1 (k.1 l rfl), fun k => ⟨fun _ q => by cases q; exact (p l s r h).2 k, fun q => by cases q⟩⟩
      | none =>
        rcases W.newList s with ⟨_ | _, t⟩
        · exact ⟨fun k => (k.2 rfl).2 t rfl, fun k => ⟨fun _ q => by (cases q), fun _ => ⟨fun _ q => by (cases q), fun _ q => by cases q; exact k⟩⟩⟩
        · have p := p [] { t with hooks := some [] } r rfl
          exact ⟨fun k => p.1 ((k.2 rfl).1 t rfl), fun k => ⟨fun _ q => by (cases q), fun _ => ⟨fun _ q => by cases q; exact p.2 k, fun _ q => by cases q⟩⟩⟩
    refine (tstate_computes W true (bytes "sys.addaudithook") none W.noargs s).map (k := fun x => if x.1 < 0 then (if x.2.exc.any W.isException = true then (some W.nothing, { x.2 with exc := none }) else (none, x.2)) else add x.2) (fun n => ?_) fun y => ?_
    · have b : ∀ l (s : St _ _ _), s.hooks = some l → (match W.append hook s with
        | (false, s) => some (none, s)
        | (true, s) => some (some W.nothing, { s with hooks := s.hooks.map (· ++ [hook]) })) = some (app l s) := fun l s h => by
        have k := keeps hook s
        simp only [app]
        rcases c : W.append hook s with ⟨_ | _, t⟩
        · rfl
        · rw [c] at k
          have k : t.hooks = s.hooks := k
          simp only [k, h]; rfl
      simp only [fns, addPy_, audit_]
      cases tstate_ W n true (bytes "sys.addaudithook") none W.noargs s with
      | none => rfl
      | some x =>
        simp only [Option.map_some]
        split
        · split <;> rfl
        · simp only [add]
          cases h : x.2.hooks with
          | some l => exact b l x.2 h
          | none =>
            simp only
            rcases W.newList x.2 with ⟨_ | _, t⟩
            · rfl
            · exact b [] _ rfl
    · have k := fun x : Int × St _ _ _ => after_iff W.isException (fun t => (some W.nothing, { t with exc := none })) (fun t => (none, t)) add (AddedPy W hook) x (a x.2) y
      exact ⟨fun ⟨q, t, h, l⟩ => ⟨(q, t), h, (k (q, t)).1 l⟩, fun ⟨x, h, l⟩ => ⟨x.1, x.2, h, (k x).2 l⟩⟩
  sysAudit W _ event args s := by
    refine (tstate_computes W true event (some fmtO) (W.one args) s).map (k := fun x => (if x.1 < 0 then none else some W.nothing, x.2)) (fun n => ?_) fun y => ?_
    · simp only [fns, sysAudit_, audit_]
      cases h : should_ (some s) with
      | false => simp only [tstate_, h]; rfl
      | true =>
        rw [if_neg (by decide)]
        cases tstate_ W n true event (some fmtO) (W.one args) s with
        | none => rfl
        | some x => simp only [Option.map_some]; split <;> rfl
    · constructor
      · intro ⟨q, t, h, a, b⟩
        refine ⟨(q, t), h, ?_⟩
        by_cases neg : q < 0
        · rw [if_pos neg]; exact a neg
        · rw [if_neg neg]; exact b (by omega)
      · intro ⟨x, h, e⟩
        refine ⟨x.1, x.2, h, fun neg => by rw [e, if_pos neg], fun p => by rw [e, if_neg (by omega)]⟩
end PyLean.CoreLibs.Sau
