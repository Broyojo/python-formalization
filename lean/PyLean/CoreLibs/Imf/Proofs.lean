import PyLean.CoreLibs.Imf.Laws

/-! The laws hold for the functions as they are written, and leave one answer for each. -/

namespace PyLean.CoreLibs.Imf
open PyLean.CoreLibs.Flp (T cs)

theorem isFalse {b : Bool} (h : b = false) : ¬b = true := by rw [h]; exact Bool.false_ne_true
theorem resolve_none (name : T) (l) (alias) (h : ∀ e ∈ l, e.1 ≠ name) : resolve_ name l alias = (false, alias) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨n, o⟩ := e
    exact (if_neg fun k => h (n, o) (List.mem_cons_self ..) k.symm).trans (ih fun e he => h e (List.mem_cons_of_mem _ he))
theorem resolve_some (name : T) (a orig b) (alias) (h : ∀ e ∈ a, e.1 ≠ name) : resolve_ name (a ++ (name, orig) :: b) alias = (true, if alias.isSome = true then some orig else none) := by
  induction a with
  | nil => exact if_pos rfl
  | cons e l ih =>
    obtain ⟨n, o⟩ := e
    exact (if_neg fun k => h (n, o) (List.mem_cons_self ..) k.symm).trans (ih fun e he => h e (List.mem_cons_of_mem _ he))
/-- A list has a first element with a property, or none. -/
theorem first_or {A : Type} (p : A → Prop) [DecidablePred p] (l : List A) : (∀ e ∈ l, ¬p e) ∨ ∃ a e b, l = a ++ e :: b ∧ p e ∧ ∀ x ∈ a, ¬p x := by
  induction l with
  | nil => exact .inl fun _ h => by cases h
  | cons e l ih =>
    by_cases h : p e
    · exact .inr ⟨[], e, l, rfl, h, fun _ h => by cases h⟩
    · rcases ih with k | ⟨a, x, b, k, hx, ha⟩
      · exact .inl fun y hy => by rcases List.mem_cons.1 hy with hy | hy; (· rw [hy]; exact h); (· exact k y hy)
      · exact .inr ⟨e :: a, x, b, by rw [k]; rfl, hx, fun y hy => by rcases List.mem_cons.1 hy with hy | hy; (· rw [hy]; exact h); (· exact ha y hy)⟩
theorem named_first (name : T) (l : List Entry) : First name l (named_ name l) := by
  refine ⟨fun h => List.find?_eq_none.2 fun p hp => ?_, fun a p b hl hp ha => ?_⟩
  · simpa using fun k => h p hp k.symm
  · exact List.find?_eq_some_iff_append.2 ⟨by simpa using hp.symm, a, b, hl, fun x hx => by simpa using fun k => ha x hx k.symm⟩
theorem first_one {name : T} {l : List Entry} {r q : Option Entry} (h : First name l r) (k : First name l q) : r = q := by
  rcases first_or (fun p : Entry => p.name = name) l with a | ⟨a, p, b, hl, hp, ha⟩
  · rw [h.1 a, k.1 a]
  · rw [h.2 a p b hl hp ha, k.2 a p b hl hp ha]
theorem named_append (name : T) (l m : List Entry) : named_ name (l ++ m) = (named_ name l).or (named_ name m) := List.find?_append ..

section
variable {O S : Type} (W : World O S)
theorem useFrozen_is (s : St O S) : useFrozen_ W s = true ↔ 0 < s.override ∨ (s.override = 0 ∧ W.config ≠ 0) := by
  unfold useFrozen_
  split
  · rename_i h; exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · split
    · rename_i h; exact ⟨(fun h => by cases h), fun k => by omega⟩
    · rename_i h k
      exact ⟨fun c => .inr ⟨by omega, of_decide_eq_true c⟩, fun c => decide_eq_true (c.elim (fun c => absurd c h) (·.2))⟩
theorem lookUp_is (name : T) (s : St O S) : lookUp_ W name s = named_ name (W.boot ++ W.custom.getD [] ++ if useFrozen_ W s = true then W.stdlib ++ W.tests else []) := by
  rw [named_append, named_append]
  unfold lookUp_
  cases named_ name W.boot with
  | some p => rfl
  | none => cases named_ name (W.custom.getD []) with
    | some p => rfl
    | none =>
      cases useFrozen_ W s with
      | false => rfl
      | true =>
        show _ = named_ name (W.stdlib ++ W.tests)
        rw [named_append]
        cases named_ name W.stdlib with
        | some p => rfl
        | none => rfl
theorem add_is (ask : Bool) (names : O) (l : List Entry) (s : St O S) : Added W names (l.map (Prod.mk ask)) s (add_ W ask names l s) := by
  induction l generalizing s with
  | nil => exact .all s
  | cons p l ih =>
    have e : add_ W ask names (p :: l) s = match W.call (.str p.name) s with
      | (none, s) => (false, s)
      | (some o, s) =>
        let c := if ask = true then W.num (.contains names o) s else (0, s)
        if c.1 < 0 then (false, c.2) else if c.1 ≠ 0 then add_ W ask names l c.2 else
        let d := W.num (.append names o) c.2
        if d.1 ≠ 0 then (false, d.2) else add_ W ask names l d.2 := rfl
    rw [e]
    rcases hc : W.call (.str p.name) s with ⟨_ | o, t⟩
    · exact .noStr hc
    · dsimp only
      have rest (u : St O S) (h : (ask = false ∧ u = t) ∨ (ask = true ∧ W.num (.contains names o) t = (0, u))) : Added W names ((p :: l).map (Prod.mk ask)) s (if (W.num (.append names o) u).1 ≠ 0 then (false, (W.num (.append names o) u).2) else add_ W ask names l (W.num (.append names o) u).2) :=
        .append hc h rfl (fun k => if_pos k) (fun k => by rw [if_neg (not_not_intro k)]; exact ih _)
      cases ask with
      | false => exact rest t (.inl ⟨rfl, rfl⟩)
      | true =>
        rw [if_pos rfl]
        rcases hn : W.num (.contains names o) t with ⟨n, u⟩
        dsimp only
        rcases Int.lt_trichotomy n 0 with h | h | h
        · rw [if_pos h]; exact .noLook hc hn h
        · subst h
          rw [if_neg (by decide), if_neg (by decide)]
          exact rest u (.inr ⟨rfl, hn⟩)
        · rw [if_neg (by omega), if_pos (by omega)]; exact .there hc hn h (ih u)
theorem added_and {names : O} {l m : List (Bool × Entry)} {s : St O S} {r q : Bool × St O S} (h : Added W names l s r) (k : r.1 = true → Added W names m r.2 q) (k' : r.1 = false → q = r) : Added W names (l ++ m) s q := by
  induction h with
  | all s => exact k rfl
  | noStr a => rw [k' rfl]; exact .noStr a
  | noLook a b c => rw [k' rfl]; exact .noLook a b c
  | there a b c _ ih => exact .there a b c (ih k k')
  | append a b c d e ih =>
    refine .append a b c (fun h => ?_) (fun h => ih h k k')
    have x := d h
    exact (k' (congrArg Prod.fst x)).trans x
theorem look_one {ask : Bool} {names o : O} {t u v : St O S} (h : (ask = false ∧ u = t) ∨ (ask = true ∧ W.num (.contains names o) t = (0, u))) (k : (ask = false ∧ v = t) ∨ (ask = true ∧ W.num (.contains names o) t = (0, v))) : u = v := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases k with ⟨k, k'⟩ | ⟨k, k'⟩
  · rw [h', k']
  · rw [h] at k; cases k
  · rw [h] at k; cases k
  · rw [h'] at k'; cases k'; rfl
theorem added_one {names : O} {l : List (Bool × Entry)} {s : St O S} {r q : Bool × St O S} (h : Added W names l s r) (k : Added W names l s q) : r = q := by
  induction h with
  | all => cases k; rfl
  | noStr a => cases k with
    | noStr b => rw [a] at b; cases b; rfl
    | noLook b => rw [a] at b; cases b
    | there b => rw [a] at b; cases b
    | append b => rw [a] at b; cases b
  | noLook a a' c => cases k with
    | noStr b => rw [a] at b; cases b
    | noLook b b' => rw [a] at b; cases b; rw [a'] at b'; cases b'; rfl
    | there b b' d => rw [a] at b; cases b; rw [a'] at b'; cases b'; omega
    | append b b' => rw [a] at b; cases b; rcases b' with ⟨h, _⟩ | ⟨_, b'⟩; (· cases h); (· rw [a'] at b'; cases b'; omega)
  | there a a' c _ ih => cases k with
    | noStr b => rw [a] at b; cases b
    | noLook b b' d => rw [a] at b; cases b; rw [a'] at b'; cases b'; omega
    | there b b' _ d => rw [a] at b; cases b; rw [a'] at b'; cases b'; exact ih d
    | append b b' => rw [a] at b; cases b; rcases b' with ⟨h, _⟩ | ⟨_, b'⟩; (· cases h); (· rw [a'] at b'; cases b'; omega)
  | append a a' c d _ ih => cases k with
    | noStr b => rw [a] at b; cases b
    | noLook b b' e => rw [a] at b; cases b; rcases a' with ⟨h, _⟩ | ⟨_, a'⟩; (· cases h); (· rw [a'] at b'; cases b'; omega)
    | there b b' e => rw [a] at b; cases b; rcases a' with ⟨h, _⟩ | ⟨_, a'⟩; (· cases h); (· rw [a'] at b'; cases b'; omega)
    | append b b' c' d' e' =>
      rw [a] at b; cases b
      cases look_one W a' b'
      rw [c] at c'; cases c'
      rename_i n _ _ _
      by_cases h : n = 0
      · exact ih h (e' h)
      · rw [d h, d' h]
theorem names_is (names : O) (s : St O S) (on : Bool) : Added W names ((W.boot ++ if on = true then W.stdlib ++ W.tests else []).map (Prod.mk false) ++ (W.custom.getD []).map (Prod.mk true)) s
    (andThen_ (add_ W true names (W.custom.getD [])) (andThen_ (add_ W false names (if on = true then W.tests else [])) (andThen_ (add_ W false names (if on = true then W.stdlib else [])) (add_ W false names W.boot s)))) := by
  have step {l m : List (Bool × Entry)} {s : St O S} {r : Bool × St O S} {f : St O S → Bool × St O S} (h : Added W names l s r) (k : ∀ t, Added W names m t (f t)) : Added W names (l ++ m) s (andThen_ f r) := by
    obtain ⟨b, t⟩ := r
    cases b with
    | true => exact added_and W h (fun _ => k t) (fun h => by cases h)
    | false => exact added_and W h (fun h => by cases h) (fun _ => rfl)
  have e : (W.boot ++ if on = true then W.stdlib ++ W.tests else []).map (Prod.mk false) = (W.boot.map (Prod.mk false) ++ (if on = true then W.stdlib else []).map (Prod.mk false)) ++ (if on = true then W.tests else []).map (Prod.mk false) := by
    cases on <;> simp
  rw [e]
  exact step (step (step (add_is W false names _ s) fun t => add_is W false names _ t) fun t => add_is W false names _ t) fun t => add_is W true names _ t
theorem says_is (text : String) (st : Status) (h : text_ st = some (cs text)) (name : Option O) (s : St O S) : Says W text name s (setError_ W st name s) := by
  unfold Says setError_
  rw [h]
  dsimp only
  rcases W.call (.format (cs text) name) s with ⟨_ | o, t⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · exact ⟨(fun h => by cases h), fun _ h => by cases h; rfl⟩
theorem says_one {text : String} {name : Option O} {s r q : St O S} (h : Says W text name s r) (k : Says W text name s q) : r = q := by
  rcases hc : (W.call (.format (cs text) name) s).1 with _ | o
  · rw [h.1 hc, k.1 hc]
  · rw [h.2 o hc, k.2 o hc]
theorem found_is (o : O) (n : T) (p : Entry) : Tells W resolve_ o n p (status_ p) (found_ W o n p) := by
  have e : found_ W o n p = { nameobj := some o, data := p.code, size := (if p.size < 0 then (-p.size, true) else (p.size, p.isPackage)).1, isPackage := (if p.size < 0 then (-p.size, true) else (p.size, p.isPackage)).2, isAlias := (resolve_ n W.aliases (some (some n))).1, origname := (resolve_ n W.aliases (some (some n))).2.getD none } := rfl
  rw [e]
  have a : (resolve_ n W.aliases (some (some n))).2.isSome = true := by
    generalize W.aliases = l
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨m, orig⟩ := e
      unfold resolve_
      split
      · rfl
      · exact ih
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun h => ?_, fun c h k => ?_, fun c h k k' => ?_⟩
  · dsimp only; split <;> (dsimp only; omega)
  · dsimp only; split
    · rename_i h; exact ⟨fun _ => .inr h, fun _ => rfl⟩
    · rename_i h; exact ⟨.inl, fun k => k.elim id fun k => absurd k h⟩
  · rcases h : resolve_ n W.aliases (some (some n)) with ⟨b, _ | c⟩
    · rw [h] at a; cases a
    · rfl
  · unfold status_; rw [h]
  · unfold status_; rw [h]; exact if_pos k
  · unfold status_; rw [h]; exact if_neg fun c => c.elim k k'
theorem tells_one {resolve} {o : O} {n : T} {p : Entry} {st st' : Status} {i j : Info O} (h : Tells W resolve o n p st i) (k : Tells W resolve o n p st' j) : st = st' ∧ i = j := by
  refine ⟨?_, ?_⟩
  · rcases hc : p.code with _ | c
    · rw [h.excluded hc, k.excluded hc]
    · by_cases d : c.head? = some 0 ∨ p.size = 0
      · rw [h.invalid c hc d, k.invalid c hc d]
      · have d1 := fun x => d (.inl x)
        have d2 := fun x => d (.inr x)
        rw [h.okay c hc d1 d2, k.okay c hc d1 d2]
  · have a := h.alias.symm.trans k.alias
    have b : i.isPackage = j.isPackage := Bool.eq_iff_iff.2 (h.isPackage.trans k.isPackage.symm)
    have c := h.size.trans k.size.symm
    have d := h.data.trans k.data.symm
    have e := h.nameobj.trans k.nameobj.symm
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := i
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := j
    dsimp only at a b c d e
    cases a; cases b; cases c; cases d; cases e; rfl
theorem isBuiltin_none (name : O) (l) (h : ∀ e ∈ l, W.equals name e.1 = false) : isBuiltin_ W name l = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨n, b⟩ := e
    exact (if_neg (isFalse (h (n, b) (List.mem_cons_self ..)))).trans (ih fun e he => h e (List.mem_cons_of_mem _ he))
theorem isBuiltin_some (name : O) (a n init b) (k : W.equals name n = true) (h : ∀ e ∈ a, W.equals name e.1 = false) : isBuiltin_ W name (a ++ (n, init) :: b) = if init then 1 else -1 := by
  induction a with
  | nil => exact (if_pos k).trans (by cases init <;> rfl)
  | cons e l ih =>
    obtain ⟨n, b⟩ := e
    exact (if_neg (isFalse (h (n, b) (List.mem_cons_self ..)))).trans (ih fun e he => h e (List.mem_cons_of_mem _ he))
theorem origname_is (i : Info O) (data : Option O) (u : St O S) : let pack (o : O) (w : St O S) := W.call (.pack (data.getD W.nothing) (if i.isPackage = true then W.true_ else W.false_) o) w
    (i.origname = none ∨ i.origname = some [] → origname_ W i data u = pack W.nothing u) ∧
    ∀ n, i.origname = some n → n ≠ [] → let c := W.call (.str n) u; (c.1 = none → origname_ W i data u = (none, c.2)) ∧ ∀ o, c.1 = some o → origname_ W i data u = pack o c.2 := by
  unfold origname_
  refine ⟨fun h => ?_, fun n h k => ?_⟩
  · rcases h with h | h <;> rw [h]
    · rfl
    · exact if_neg fun h => h rfl
  · rw [h]
    dsimp only
    rw [if_pos k]
    rcases W.call (.str n) u with ⟨_ | o, v⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨(fun h => by cases h), fun _ h => by cases h; rfl⟩
variable [DecidableEq O]
theorem find_some (name : Option O) (i : Info O) (s : St O S) : ∃ j, (find_ W name (some i) s).2.1 = some j := by
  unfold find_
  cases name with
  | none => exact ⟨_, rfl⟩
  | some o =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rcases W.utf8 o s with ⟨_ | n, t⟩
      · exact ⟨_, rfl⟩
      · dsimp only
        cases lookUp_ W n t with
        | none => exact ⟨_, rfl⟩
        | some p => exact ⟨_, rfl⟩
end

theorem law : Law fns where
  resolve name l alias := ⟨resolve_none name l alias, fun a orig b hl ha => by
    subst hl
    have e : fns.resolve name (a ++ (name, orig) :: b) alias = _ := resolve_some name a orig b alias ha
    rw [e]
    exact ⟨fun h => by rw [h]; rfl, fun h => by rw [if_pos (Option.isSome_iff_ne_none.2 h)]⟩⟩
  useFrozen W s := useFrozen_is W s
  names W s := by
    have e : fns.names W s = names_ W s := rfl
    rw [e]; clear e
    unfold names_
    rcases W.call .newList s with ⟨_ | names, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · refine ⟨(fun h => by cases h), fun x h ok u hu => ?_⟩
      cases h
      have e := added_one W hu (names_is W names t (useFrozen_ W t))
      dsimp only
      rw [← e]
      exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩
  setError W st name s := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · subst h; rfl
    · rcases h with h | h
      · subst h; exact says_is W _ .badName rfl name s
      · subst h; exact says_is W _ .notFound rfl name s
    · subst h; exact says_is W _ .disabled rfl name s
    · subst h; exact says_is W _ .excluded rfl name s
    · subst h; exact says_is W _ .invalid rfl name s
  lookUp W name s := by
    have e : fns.lookUp W name s = _ := lookUp_is W name s
    rw [e]; exact named_first name _
  find W name info s := by
    have e : fns.find W name info s = find_ W name info s := rfl
    rw [e]; clear e
    unfold find_
    refine ⟨?_, fun h => ?_, fun o h k => ?_⟩
    · cases name with
      | none => cases info <;> rfl
      | some o =>
        dsimp only
        split
        · cases info <;> rfl
        · rcases W.utf8 o s with ⟨_ | n, t⟩
          · cases info <;> rfl
          · dsimp only
            cases lookUp_ W n t <;> cases info <;> rfl
    · rcases h with h | h <;> subst h
      · rfl
      · exact if_pos rfl
    · subst h
      dsimp only
      rw [if_neg k]
      rcases W.utf8 o s with ⟨_ | n, t⟩
      · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      · refine ⟨(fun h => by cases h), fun m h => ?_⟩
        cases h
        refine ⟨fun h => ?_, fun p h => ?_⟩
        · have h : lookUp_ W n t = none := h
          dsimp only; rw [h]
        · have h : lookUp_ W n t = some p := h
          dsimp only; rw [h]
          exact ⟨rfl, found_ W o n p, found_is W o n p, by cases info <;> rfl⟩
  unmarshal W info s := by
    have e : fns.unmarshal W info s = unmarshal_ W info s := rfl
    rw [e]; clear e
    unfold unmarshal_
    rcases W.call (.read info.data info.size) s with ⟨_ | o, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨(fun h => by cases h), fun _ h => by cases h; exact ⟨fun h => if_neg (not_not_intro h), fun h => if_pos (isFalse h)⟩⟩
  isBuiltin W name l := ⟨isBuiltin_none W name l, fun a n init b hl k h => by subst hl; exact isBuiltin_some W name a n init b k h⟩
  findFrozen W name withdata s := by
    intro r st i t h
    have h : find_ W (some name) (some {}) s = (st, some i, t) := h
    have e : r = findFrozen_ W name withdata s := rfl
    unfold findFrozen_ got_ at e
    rw [h] at e
    dsimp only [Option.getD] at e
    rw [e]
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rcases k with k | k | k <;> subst k <;> rfl
    · rcases k with k | k <;> subst k <;> rfl
    · subst k
      rw [if_neg (by decide), if_neg (by decide), if_neg (not_not_intro rfl)]
      refine ⟨fun k v => ?_, fun d u h0 h1 => ?_⟩
      · rw [if_pos k]
        rcases hc : W.call (.view i.data i.size 256) t with ⟨_ | x, w⟩
        · rfl
        · rw [hc] at v; cases v
      · by_cases k : withdata = 0
        · rw [if_neg (not_not_intro k), (h0 k).1, (h0 k).2]
          exact origname_is W i none t
        · rw [if_pos k, h1 k]
          exact origname_is W i (some d) u
  getObject W name data s hn := by
    intro r
    have e : r = getObject_ W name data s := rfl
    unfold getObject_ at e
    rw [e]; clear e
    have inv : ∀ (i : Info _) u, i.size = 0 → decoded_ W name data i u = (none, setError_ W .invalid (some name) u) := fun i u h => by
      unfold decoded_
      refine if_pos ?_
      split <;> exact h
    refine ⟨fun h => ?_, fun h k => (if_neg (isFalse h)).trans (if_pos k), fun h st i t hf => ?_⟩
    · rw [if_pos h]
      rcases W.getBuffer data s with ⟨_ | l, u⟩
      · exact ⟨fun _ => rfl, (fun h => by cases h), fun _ h => by cases h⟩
      · refine ⟨(fun h => by cases h), fun h => ?_, fun m h k => ?_⟩
        · cases h; exact inv _ u rfl
        · cases h
          have n : ¬(l.length : Int) = 0 := fun c => k (List.eq_nil_of_length_eq_zero (by omega))
          have d : data ≠ W.nothing := fun c => by rw [c, hn] at h; cases h
          show decoded_ W name data _ u = _
          unfold decoded_
          dsimp only [Option.isNone]
          rw [if_pos rfl]
          dsimp only
          rw [if_neg n, if_pos d]
          rfl
    · subst h
      have hf : find_ W (some name) (some {}) s = (st, some i, t) := hf
      rw [if_neg (isFalse hn), if_neg (fun h => h rfl)]
      unfold got_
      rw [hf]
      dsimp only [Option.getD]
      refine ⟨fun k => if_pos k, fun k => ?_⟩
      rw [if_neg (not_not_intro k)]
      obtain ⟨hs, hi⟩ : i.size ≠ 0 ∧ i.nameobj = some name := by
        subst k
        unfold find_ at hf
        dsimp only at hf
        split at hf
        · cases hf
        · rcases hu : W.utf8 name s with ⟨_ | n, v⟩
          · rw [hu] at hf; cases hf
          · rw [hu] at hf
            dsimp only at hf
            rcases hl : lookUp_ W n v with _ | p
            · rw [hl] at hf; cases hf
            · rw [hl] at hf
              have a := (Prod.mk.inj hf).1
              have b : found_ W name n p = i := Option.some.inj (Prod.mk.inj (Prod.mk.inj hf).2).1
              have c := found_is W name n p
              rw [b] at c
              refine ⟨fun z => ?_, c.nameobj⟩
              have z : p.size = 0 := by have := c.size; omega
              rcases hc : p.code with _ | x
              · exact absurd (a.symm.trans (c.excluded hc)) (by decide)
              · exact absurd (a.symm.trans (c.invalid x hc (.inr z))) (by decide)
      unfold decoded_
      rw [hi]
      dsimp only [Option.isNone]
      rw [if_neg Bool.false_ne_true, if_neg hs, if_neg (fun h => h rfl)]
      rfl
  isPackage W name s := by
    intro st i t h
    have h : find_ W (some name) (some {}) s = (st, some i, t) := h
    have e : fns.isPackage W name s = isPackage_ W name s := rfl
    unfold isPackage_ got_ at e
    rw [h] at e
    rw [e]
    exact ⟨fun k => if_neg fun c => k.elim c.1 c.2, fun k k' => if_pos ⟨k, k'⟩⟩
  isBuiltinObj _ _ _ := rfl
  isFrozen W name s := by
    intro st i t h
    have h : find_ W (some name) (some {}) s = (st, i, t) := h
    have e : fns.isFrozen W name s = isFrozen_ W name s := rfl
    unfold isFrozen_ at e
    rw [h] at e
    rw [e]
    exact ⟨fun k => if_neg (not_not_intro k), fun k => if_pos k⟩
  namesObj _ _ := rfl
end PyLean.CoreLibs.Imf
