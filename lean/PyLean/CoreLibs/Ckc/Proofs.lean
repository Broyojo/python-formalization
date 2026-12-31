import PyLean.CoreLibs.Ckc.Laws

/-! Ckc: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Ckc
open PyLean.CoreLibs.Flp (T cs)

theorem negzero_iff (d : Dbl) : negzero_ d = true ↔ d = minus := by
  unfold negzero_ minus
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Fin.ext_iff]
  have := d.isLt
  dsimp only
  omega
section
variable {O F E S : Type} (W : World O F E S)
theorem keys_each : ∀ (l : List (Const O)) (s : S), keys_ W l s = each (constantKey_ W) l s
  | [], _ => by rw [keys_]; rfl
  | c :: l, s => by
    rw [keys_, each]
    generalize constantKey_ W c s = r
    obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok k =>
      dsimp only [after]
      rw [keys_each l s]
      generalize each (constantKey_ W) l s = r
      obtain ⟨r, s⟩ := r
      cases r <;> rfl
theorem keyLaw : KeyLaw W (constantKey_ W) where
  one _ _ := by rw [constantKey_]
  typed _ _ := by rw [constantKey_]
  float o d s := by
    rw [constantKey_]; by_cases h : d = minus
    · rw [if_pos ((negzero_iff d).2 h), if_pos h]
    · rw [if_neg (fun k => h ((negzero_iff d).1 k)), if_neg h]
  complex o re im s := by
    rw [constantKey_]; simp only [negzero_iff]
    by_cases h : re = minus <;> by_cases k : im = minus <;> simp [h, k]
  tuple o l s := by
    rw [constantKey_, keys_each]
    generalize each (constantKey_ W) l s = r
    obtain ⟨r, s⟩ := r
    cases r <;> rfl
  fset o l s := by
    rw [constantKey_, keys_each]
    generalize each (constantKey_ W) l s = r
    obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok ks =>
      dsimp only [after]
      generalize W.frozenset ks s = r
      obtain ⟨r, s⟩ := r
      cases r <;> rfl
  slice o a b c s := by
    rw [constantKey_]
    generalize constantKey_ W a s = r
    obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok x =>
      dsimp only [after]
      generalize constantKey_ W b s = r
      obtain ⟨r, s⟩ := r
      cases r with
      | error => rfl
      | ok y =>
        dsimp only
        generalize constantKey_ W c s = r
        obtain ⟨r, s⟩ := r
        cases r <;> rfl
  other _ _ := by rw [constantKey_]
theorem sameUnits_begins : ∀ n (l r : List (Nat × Nat)), l.length = r.length → (sameUnits_ W n l r = true ↔ begins W.caches n l = begins W.caches n r)
  | 0, _, _, _ => by simp [sameUnits_, begins]
  | n + 1, [], [], _ => by simp [sameUnits_, begins]
  | n + 1, [], _ :: _, h => by simp at h
  | n + 1, _ :: _, [], h => by simp at h
  | n + 1, u :: l, v :: r, h => by
    simp only [sameUnits_, begins, List.cons.injEq]
    by_cases k : u = v
    · subst k
      simp only [ne_eq, not_true_eq_false, if_false, true_and]
      exact sameUnits_begins n _ _ (by simp at h ⊢; omega)
    · simp [k]
theorem all_plain (b : Bool) (l : List (Op E S Bool)) (s : S) : all (plain b :: l) s = if b = true then all l s else (.ok false, s) := rfl
theorem all_ask (t : Op E S Bool) (l : List (Op E S Bool)) (s : S) : all (t :: l) s = match t s with | (.error e, s) => (.error e, s) | (.ok false, s) => (.ok false, s) | (.ok true, s) => all l s := by
  rw [all]; generalize t s = r; obtain ⟨r, s⟩ := r
  cases r with
  | error => rfl
  | ok b => cases b <;> rfl
/-- An unequal pair and an equal one, for == and != -/
def said (op : Nat) (r : Except E Bool × S) : Except E Ans × S := after r fun b s => (.ok (.bool (if op = 3 then !b else b)), s)
theorem rich_tests (x y : Code O) (op : Nat) (h : op = 2 ∨ op = 3) (s : S) : richcompare_ W (some x) (some y) op s = said op (all (tests W (constantKey_ W) x y) s) := by
  have u : (Except.ok (.bool (if op = 3 then true else false)) : Except E Ans) = .ok (.bool (if op = 3 then !false else false)) := rfl
  have v : (Except.ok (.bool (if op = 2 then true else false)) : Except E Ans) = .ok (.bool (if op = 3 then !true else true)) := by rcases h with rfl | rfl <;> rfl
  have ask : ∀ (t : Op E S Bool) (l : List (Op E S Bool)) (s : S) (k : S → Except E Ans × S), (∀ s, k s = said op (all l s)) →
      (match t s with | (.error e, s) => (.error e, s) | (.ok false, s) => (.ok (.bool (if op = 3 then true else false)), s) | (.ok true, s) => k s) = said op (all (t :: l) s) := by
    intro t l s k hk
    rw [all_ask]; generalize t s = r; obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok b => cases b with
      | false => rfl
      | true => exact hk s
  have pl : ∀ (P : Prop) [Decidable P] (l : List (Op E S Bool)) (s : S) (k : Except E Ans × S), (P → k = said op (all l s)) →
      (if ¬P then (.ok (.bool (if op = 3 then true else false)), s) else k) = said op (all (plain (decide P) :: l) s) := by
    intro P _ l s k hk
    rw [all_plain]
    by_cases p : P
    · rw [if_neg (fun g => g p), if_pos (decide_eq_true p)]; exact hk p
    · rw [if_pos p, if_neg (show ¬decide P = true by simpa using p)]; rfl
  unfold richcompare_ tests
  dsimp only
  rw [if_neg (by omega)]
  refine ask _ _ s _ fun s => ?_
  refine pl _ _ s _ fun _ => ?_
  refine pl _ _ s _ fun _ => ?_
  refine pl _ _ s _ fun _ => ?_
  refine pl _ _ s _ fun _ => ?_
  refine pl _ _ s _ fun _ => ?_
  refine pl _ _ s _ fun hl => ?_
  have un : (sameUnits_ W x.units.length x.units y.units = false) = ¬(code W x = code W y) := by
    have := sameUnits_begins W x.units.length x.units y.units hl
    unfold code; rw [← hl, ← this]; simp
  simp only [un]
  refine pl _ _ s _ fun _ => ?_
  have key : ∀ (l : List (Op E S Bool)) (k : S → Except E Ans × S), (∀ s, k s = said op (all l s)) → (match constantKey_ W x.consts s with
      | (.error e, s) => (.error e, s)
      | (.ok k1, s) => match constantKey_ W y.consts s with
        | (.error e, s) => (.error e, s)
        | (.ok k2, s) => match W.eqKey k1 k2 s with
          | (.error e, s) => (.error e, s)
          | (.ok false, s) => (.ok (.bool (if op = 3 then true else false)), s)
          | (.ok true, s) => k s) = said op (all ((fun s => after (constantKey_ W x.consts s) fun x s => after (constantKey_ W y.consts s) fun y s => W.eqKey x y s) :: l) s) := by
    intro l k hk
    rw [all_ask]
    generalize constantKey_ W x.consts s = r; obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok k1 =>
      dsimp only [after]
      generalize constantKey_ W y.consts s = r; obtain ⟨r, s⟩ := r
      cases r with
      | error => rfl
      | ok k2 =>
        dsimp only
        generalize W.eqKey k1 k2 s = r; obtain ⟨r, s⟩ := r
        cases r with
        | error => rfl
        | ok b => cases b with
          | false => rfl
          | true => exact hk s
  refine key _ _ fun s => ?_
  refine ask _ _ s _ fun s => ?_
  refine ask _ _ s _ fun s => ?_
  refine ask _ _ s _ fun s => ?_
  refine ask _ _ s _ fun s => ?_
  rw [v]; rfl
theorem scramble_mix : scramble_ = mix := by funext h x; unfold scramble_ mix; rfl
theorem mixed_cons (x : Int) (l : List Int) (h : Nat) : mixed (x :: l) h = mixed l (mix h x) := List.foldl_cons ..
theorem mixed_nil (h : Nat) : mixed [] h = h := List.foldl_nil ..
theorem hashUnits_fold (m : Nat → Int → Nat) : ∀ n (l : List (Nat × Nat)) h, hashUnits_ W m n l h = ((begins W.caches n l).flatMap fun u => [(u.1 : Int), (u.2 : Int)]).foldl m h
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, u :: l, h => by rw [hashUnits_, hashUnits_fold m n]; rfl
theorem hashUnits_mixed (n : Nat) (l : List (Nat × Nat)) (h : Nat) : hashUnits_ W scramble_ n l h = mixed ((begins W.caches n l).flatMap fun u => [(u.1 : Int), (u.2 : Int)]) h := by rw [scramble_mix]; exact hashUnits_fold W mix n l h
theorem hashObjects_fold (m : Nat → Int → Nat) : ∀ (l : List O) h (s : S), hashObjects_ W m l h s = after (each W.hash l s) fun hs s => (.ok (hs.foldl m h), s)
  | [], _, _ => rfl
  | o :: l, h, s => by
    rw [hashObjects_, each]
    generalize W.hash o s = r; obtain ⟨r, s⟩ := r
    cases r with
    | error => rfl
    | ok x =>
      dsimp only [after]
      rw [hashObjects_fold m l]
      generalize each W.hash l s = r; obtain ⟨r, s⟩ := r
      cases r <;> rfl
theorem hashObjects_each (l : List O) (h : Nat) (s : S) : hashObjects_ W scramble_ l h s = after (each W.hash l s) fun hs s => (.ok (mixed hs h), s) := by rw [scramble_mix]; exact hashObjects_fold W mix l h s
theorem mixed_append (a b : List Int) (h : Nat) : mixed (a ++ b) h = mixed b (mixed a h) := List.foldl_append
theorem mixed_lt (l : List Int) (h : Nat) (k : h < 2 ^ 64) : mixed l h < 2 ^ 64 := by
  induction l generalizing h with
  | nil => exact k
  | cons a l ih => rw [mixed_cons]; exact ih _ (by unfold mix; exact Nat.mod_lt _ (by decide))
theorem hash_law (c : Code O) (s : S) : hash_ W c s = after (each W.hash [c.name, c.consts.obj, c.names, c.localsplusnames, c.linetable, c.exceptiontable] s) fun hs s =>
    (.ok (asHash (mixed (hs ++ [c.argcount, c.posonlyargcount, c.kwonlyargcount, c.flags, c.firstlineno, (c.units.length : Int)] ++ (code W c).flatMap fun u => [(u.1 : Int), (u.2 : Int)]) 20221211)), s) := by
  unfold hash_; rw [hashObjects_each]
  generalize each W.hash [c.name, c.consts.obj, c.names, c.localsplusnames, c.linetable, c.exceptiontable] s = r; obtain ⟨r, s⟩ := r
  cases r with
  | error => rfl
  | ok hs =>
    dsimp only [after]
    rw [hashUnits_mixed, mixed_append, mixed_append]
    rw [show scramble_ (scramble_ (scramble_ (scramble_ (scramble_ (scramble_ (mixed hs 20221211) c.argcount) c.posonlyargcount) c.kwonlyargcount) c.flags) c.firstlineno) c.units.length = mixed [c.argcount, c.posonlyargcount, c.kwonlyargcount, c.flags, c.firstlineno, (c.units.length : Int)] (mixed hs 20221211) by simp only [mixed_cons, mixed_nil, scramble_mix]]
    unfold code
    have b := mixed_lt ((begins W.caches c.units.length c.units).flatMap fun u => [(u.1 : Int), (u.2 : Int)]) _ (mixed_lt [c.argcount, c.posonlyargcount, c.kwonlyargcount, c.flags, c.firstlineno, (c.units.length : Int)] _ (mixed_lt hs 20221211 (by decide)))
    revert b
    generalize mixed ((begins W.caches c.units.length c.units).flatMap fun u => [(u.1 : Int), (u.2 : Int)]) _ = h
    intro b
    refine Prod.ext (congrArg Except.ok ?_) rfl
    unfold asHash
    by_cases k : h = 2 ^ 64 - 1
    · subst k; decide
    · rw [if_neg k]
      by_cases g : h < 2 ^ 63
      · rw [if_pos g, if_neg (by omega)]
      · rw [if_neg g, if_neg (by omega)]
end
theorem law : Law fns where
  constantKey W := keyLaw W
  richcompare W a b op s := by
    refine ⟨fun h => ?_, fun x y ha hb => ⟨fun h => ?_, fun h => ?_⟩⟩
    · show richcompare_ W a b op s = _
      cases a with
      | none => rfl
      | some x => cases b with
        | none => rfl
        | some y =>
          have h : op ≠ 2 ∧ op ≠ 3 := by simpa using h
          unfold richcompare_; exact if_pos h
    · subst ha hb h; exact rich_tests W x y 2 (.inl rfl) s
    · subst ha hb h; exact rich_tests W x y 3 (.inr rfl) s
  hash W c s := hash_law W c s
  repr name filename address line := by
    show repr_ name filename address line = _
    unfold repr_
    have e : (if line ≠ 0 then line else -1) = if line = 0 then -1 else line := by by_cases h : line = 0 <;> simp [h]
    rw [e]
    have a : cs ", file \"" = cs ", file " ++ cs "\"" := by decide
    have b : cs "\", line " = cs "\"" ++ cs ", line " := by decide
    have c : cs ", file ???, line " = cs ", file " ++ cs "???" ++ cs ", line " := by decide
    cases filename with
    | none => simp [c]
    | some f => simp [a, b]

theorem each_congr {E S α β : Type} {f g : α → Op E S β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) → each f l = each g l
  | [], _ => rfl
  | a :: l, h => by funext s; simp only [each]; rw [h a (by simp), each_congr l (fun b k => h b (by simp [k]))]
mutual
theorem key_one {O F E S : Type} {W : World O F E S} {f g : Const O → Op E S (Key O F)} (p : KeyLaw W f) (q : KeyLaw W g) : ∀ c, f c = g c
  | .one o => funext fun s => (p.one o s).trans (q.one o s).symm
  | .typed o => funext fun s => (p.typed o s).trans (q.typed o s).symm
  | .float o d => funext fun s => (p.float o d s).trans (q.float o d s).symm
  | .complex o a b => funext fun s => (p.complex o a b s).trans (q.complex o a b s).symm
  | .tuple o l => funext fun s => by rw [p.tuple, q.tuple, each_congr l (key_all p q l)]
  | .fset o l => funext fun s => by rw [p.fset, q.fset, each_congr l (key_all p q l)]
  | .slice o a b c => funext fun s => by rw [p.slice, q.slice, key_one p q a, key_one p q b, key_one p q c]
  | .other o => funext fun s => (p.other o s).trans (q.other o s).symm
theorem key_all {O F E S : Type} {W : World O F E S} {f g : Const O → Op E S (Key O F)} (p : KeyLaw W f) (q : KeyLaw W g) : ∀ (l : List (Const O)), ∀ c ∈ l, f c = g c
  | [], _, h => by simp at h
  | a :: l, c, h => by
    rcases List.mem_cons.1 h with h | h
    · rw [h]; exact key_one p q a
    · exact key_all p q l c h
end
section
variable {F : Fns} (q : Law F) {O F' E S : Type} (W : World O F' E S)
include q
theorem constantKey_det (c : Const O) (s : S) : F.constantKey W c s = constantKey_ W c s := congrFun (key_one (q.constantKey W) (keyLaw W) c) s
theorem richcompare_det (a b : Option (Code O)) (op : Nat) (s : S) : F.richcompare W a b op s = richcompare_ W a b op s := by
  have k : F.constantKey W = constantKey_ W := funext fun c => funext (constantKey_det q W c)
  obtain ⟨p1, p2⟩ := q.richcompare W a b op s; obtain ⟨r1, r2⟩ := law.richcompare W a b op s
  by_cases h : op ≠ 2 ∧ op ≠ 3 ∨ a = none ∨ b = none
  · exact (p1 h).trans (r1 h).symm
  · cases a with
    | none => simp at h
    | some x => cases b with
      | none => simp at h
      | some y =>
        have p := p2 x y rfl rfl; have r := r2 x y rfl rfl
        rw [k] at p
        by_cases e : op = 2
        · exact (p.1 e).trans (r.1 e).symm
        · have e : op = 3 := by simp at h; omega
          exact (p.2 e).trans (r.2 e).symm
theorem hash_det (c : Code O) (s : S) : F.hash W c s = hash_ W c s := (q.hash W c s).trans (hash_law W c s).symm
end
theorem repr_det {F : Fns} (q : Law F) (n : T) (f : Option T) (a : T) (l : Int) : F.repr n f a l = repr_ n f a l := (q.repr n f a l).trans (law.repr n f a l).symm
end PyLean.CoreLibs.Ckc
