import PyLean.CoreLibs.InspectMod.Call

/-! Lib/inspect.py, CPython 3.15.2: `getcallargs`, :1458-1516, from the `FullArgSpec` on. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

section
variable {U : Type}

/-- The fields of a `FullArgSpec` that are used: `defaults` and `kwonlydefaults` are empty for None. -/
structure Spec (U : Type) where
  args : List PStr
  varargs : Option PStr := none
  varkw : Option PStr := none
  defaults : List U := []
  kwonly : List PStr := []
  kwdefaults : List (PStr × U) := []
/-- `arg2value[varkw][n] = v`. -/
def intoDict (k n : PStr) (v : U) (d : Args U) : Args U := d.map fun x => if x.1 = k then (x.1, match x.2 with | .dict e => .dict (put n v e) | a => a) else x
def keys (d : Args U) : List PStr := d.map (·.1)
def typeErr {A : Type} (m : PStr) : Except (Exc U) A := .error (.py "TypeError" m)
/-- The loop over `named`, :1487-1497. -/
def callLoop (f : PStr) (possible : List PStr) (varkw : Option PStr) : List (PStr × U) → Args U → Except (Exc U) (Args U)
  | [], d => .ok d
  | (n, v) :: kw, d =>
    if n ∉ possible then match varkw with
      | none => typeErr (f ++ cs "() got an unexpected keyword argument " ++ repr n)
      | some k => callLoop f possible varkw kw (intoDict k n v d)
    else if n ∈ keys d then typeErr (f ++ cs "() got multiple values for argument " ++ repr n)
    else callLoop f possible varkw kw (put n (.one v) d)
/-- The defaults of positional parameters, :1505-1507, and of keyword-only ones with the number of those that are missing, :1508-1514. -/
def fill : List (PStr × U) → Args U → Args U
  | [], d => d
  | (n, v) :: l, d => fill l (if n ∉ keys d then put n (.one v) d else d)
def fillKw (dflt : List (PStr × U)) : List PStr → Args U → Nat → Args U × Nat
  | [], d, m => (d, m)
  | n :: l, d, m => if n ∉ keys d then match dflt.lookup n with
      | some v => fillKw dflt l (put n (.one v) d) m
      | none => fillKw dflt l d (m + 1)
    else fillKw dflt l d m
/-- `d = {args[i]: positional[i]}`, `d[varargs] = tuple(...)`, `d[varkw] = {}`, :1480-1486. -/
def start (s : Spec U) (pos : List U) : Args U :=
  let d := (s.args.zip pos).foldl (fun d x => put x.1 (.one x.2) d) []
  let d := match s.varargs with | some v => put v (.tup (pos.drop s.args.length)) d | none => d
  match s.varkw with | some k => put k (.dict []) d | none => d
/-- What follows the loop, :1498-1516. The two helpers always raise. -/
def rest_ (f : PStr) (s : Spec U) (pos : List U) (d : Args U) : Except (Exc U) (Args U) :=
  let k := s.args.length - s.defaults.length
  if s.args.length < pos.length ∧ s.varargs = none then (tooManyArgs ⟨f, s.args.length, s.kwonly, false, s.defaults.length, pos.length, keys d⟩).map fun _ => []
  else if pos.length < s.args.length ∧ (s.args.take k).any (fun n => n ∉ keys d) then (missingArgs f (s.args.take k) true (keys d)).map fun _ => []
  else
    let d := if pos.length < s.args.length then fill ((s.args.drop k).zip s.defaults) d else d
    let r := fillKw s.kwdefaults s.kwonly d 0
    if r.2 ≠ 0 then (missingArgs f s.kwonly false (keys r.1)).map fun _ => [] else .ok r.1
/-- :1476-1516; `self` of a method is the first of `pos` already. -/
def callArgs (f : PStr) (s : Spec U) (pos : List U) (kw : List (PStr × U)) : Except (Exc U) (Args U) :=
  match callLoop f (s.args ++ s.kwonly) s.varkw kw (start s pos) with
  | .error e => .error e
  | .ok d => rest_ f s pos d

/-- What `def` ensures: no name twice, and not more defaults than parameters. -/
structure Spec.Good (s : Spec U) : Prop where
  names : (s.args ++ s.varargs.toList ++ s.varkw.toList ++ s.kwonly).Nodup
  dflt : s.defaults.length ≤ s.args.length
instance (s : Spec U) : Decidable s.Good := if h : (s.args ++ s.varargs.toList ++ s.varkw.toList ++ s.kwonly).Nodup ∧ s.defaults.length ≤ s.args.length then isTrue ⟨h.1, h.2⟩ else isFalse fun g => h ⟨g.1, g.2⟩
/-- A keyword is bad if it reaches nothing and there is no `**kwargs`, or if its parameter has a positional argument. The first bad one, in the order of the call, is the error. Then too many positional arguments without `*args`; then
positional parameters without a value, all in one text; then keyword-only ones. A parameter has a value from its position, from its keyword or from its default. The dict has the positional arguments, the tuple of `*args`, the dict of
`**kwargs`, the keywords, the defaults of positional and those of keyword-only parameters, in this order. -/
def callArgsSpec (f : PStr) (s : Spec U) (pos : List U) (kw : List (PStr × U)) : Except (Exc U) (Args U) :=
  let possible := s.args ++ s.kwonly
  let placed := s.args.take pos.length
  let have_ := placed ++ kw.map (·.1)
  let req := s.args.take (s.args.length - s.defaults.length)
  let lost := s.kwonly.filter fun n => n ∉ have_ ∧ s.kwdefaults.lookup n = none
  match kw.find? fun x => (x.1 ∉ possible ∧ s.varkw = none) ∨ x.1 ∈ placed with
  | some x => typeErr (f ++ (if x.1 ∈ possible then cs "() got multiple values for argument " else cs "() got an unexpected keyword argument ") ++ repr x.1)
  | none =>
    if s.args.length < pos.length ∧ s.varargs = none then (tooManyArgs ⟨f, s.args.length, s.kwonly, false, s.defaults.length, pos.length, have_⟩).map fun _ => []
    else if req.filter (· ∉ have_) ≠ [] then (missingArgs f req true have_).map fun _ => []
    else if lost ≠ [] then (missingArgs f lost false []).map fun _ => []
    else .ok ((s.args.zip pos).map (fun x => (x.1, .one x.2)) ++ (s.varargs.map fun v => (v, Arg.tup (pos.drop s.args.length))).toList ++ (s.varkw.map fun k => (k, Arg.dict (kw.filter (·.1 ∉ possible)))).toList ++
      (kw.filter (·.1 ∈ possible)).map (fun x => (x.1, .one x.2)) ++ (((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).filter (·.1 ∉ have_)).map (fun x => (x.1, .one x.2)) ++
      (s.kwonly.filter (· ∉ have_)).filterMap fun n => (s.kwdefaults.lookup n).map fun v => (n, .one v))

/-! ### The proof -/

def ones1 (l : List (PStr × U)) : Args U := l.map fun x => (x.1, .one x.2)
theorem keys_ones (l : List (PStr × U)) : keys (ones1 l) = l.map (·.1) := by unfold keys ones1; rw [List.map_map]; rfl
theorem keys_append (a b : Args U) : keys (a ++ b) = keys a ++ keys b := List.map_append
theorem fold_put : ∀ (l : List (PStr × U)) (d : Args U), (l.map (·.1)).Nodup → (∀ n ∈ l.map (·.1), n ∉ keys d) → l.foldl (fun d x => put x.1 (.one x.2) d) d = d ++ ones1 l
  | [], d, _, _ => by simp [ones1]
  | (n, v) :: l, d, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.foldl_cons, put_new (h' n (by simp)), fold_put l _ h.2 fun m hm => by
      rw [keys_append]; simp only [keys, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨h' m (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hm), fun e => h.1 (e ▸ hm)⟩]
    simp [ones1]
theorem fill_eq : ∀ (l : List (PStr × U)) (d : Args U), (l.map (·.1)).Nodup → fill l d = d ++ ones1 (l.filter fun x => x.1 ∉ keys d)
  | [], d, _ => by simp [fill, ones1]
  | (n, v) :: l, d, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    unfold fill
    rw [fill_eq l _ h.2]
    by_cases hn : n ∈ keys d
    · simp [hn]
    · rw [if_pos hn, put_new hn]
      have : l.filter (fun x => x.1 ∉ keys (d ++ [(n, Arg.one v)])) = l.filter fun x => x.1 ∉ keys d := List.filter_congr fun x hx => by
        have h1 : x.1 ≠ n := fun e => h.1 (List.mem_map.2 ⟨x, hx, e⟩)
        have : x.1 ∈ keys (d ++ [(n, Arg.one v)]) ↔ x.1 ∈ keys d := by rw [keys_append, List.mem_append]; simp [keys, h1]
        simp only [this]
      rw [this]; simp [ones1, hn]
theorem fillKw_eq (dflt : List (PStr × U)) : ∀ (l : List PStr) (d : Args U) (m : Nat), l.Nodup →
    fillKw dflt l d m = (d ++ (l.filter fun n => n ∉ keys d).filterMap (fun n => (dflt.lookup n).map fun v => (n, .one v)), m + (l.filter fun n => n ∉ keys d ∧ dflt.lookup n = none).length)
  | [], d, m, _ => by simp [fillKw]
  | n :: l, d, m, h => by
    simp only [List.nodup_cons] at h
    unfold fillKw
    by_cases hn : n ∈ keys d
    · rw [if_neg (by simpa using hn), fillKw_eq dflt l d m h.2]; simp [hn]
    · rw [if_pos hn]
      cases hl : dflt.lookup n with
      | none => dsimp only; rw [fillKw_eq dflt l d _ h.2]; simp [hn, hl]; omega
      | some v =>
        dsimp only
        have e : ∀ x ∈ l, (x ∈ keys (d ++ [(n, Arg.one v)])) ↔ x ∈ keys d := fun x hx => by
          have : x ≠ n := fun e => h.1 (e ▸ hx)
          rw [keys_append, List.mem_append]; simp [keys, this]
        have e1 : l.filter (fun x => x ∉ keys (d ++ [(n, Arg.one v)])) = l.filter fun x => x ∉ keys d := List.filter_congr fun x hx => by simp [e x hx]
        have e2 : l.filter (fun x => x ∉ keys (d ++ [(n, Arg.one v)]) ∧ dflt.lookup x = none) = l.filter fun x => x ∉ keys d ∧ dflt.lookup x = none := List.filter_congr fun x hx => by simp [e x hx]
        rw [put_new hn, fillKw_eq dflt l _ m h.2, e1, e2]; simp [hn, hl]

def vk1 (vk : Option PStr) (e : List (PStr × U)) : Args U := (vk.map fun k => (k, Arg.dict e)).toList
theorem into_none (k n : PStr) (v : U) (d : Args U) (h : k ∉ keys d) : intoDict k n v d = d := by
  unfold intoDict
  conv => rhs; rw [← List.map_id d]
  refine List.map_congr_left fun x hx => ?_
  rw [if_neg (fun e => h (List.mem_map.2 ⟨x, hx, e⟩))]; rfl
theorem loop_eq (f : PStr) (possible placed : List PStr) (vk : Option PStr) (A : Args U) (h1 : ∀ n ∈ possible, n ∈ keys A ↔ n ∈ placed) (h2 : ∀ n ∈ placed, n ∈ possible) (h3 : ∀ k, vk = some k → k ∉ possible ∧ k ∉ keys A) :
    ∀ (kw e nm : List (PStr × U)), (kw.map (·.1)).Nodup → (∀ n ∈ kw.map (·.1), n ∉ nm.map (·.1)) → (∀ n ∈ kw.map (·.1), n ∉ e.map (·.1)) → (∀ n ∈ nm.map (·.1), n ∈ possible) →
    callLoop f possible vk kw (A ++ vk1 vk e ++ ones1 nm) = match kw.find? fun x => (x.1 ∉ possible ∧ vk = none) ∨ x.1 ∈ placed with
      | some x => typeErr (f ++ (if x.1 ∈ possible then cs "() got multiple values for argument " else cs "() got an unexpected keyword argument ") ++ repr x.1)
      | none => .ok (A ++ vk1 vk (e ++ kw.filter (·.1 ∉ possible)) ++ ones1 (nm ++ kw.filter (·.1 ∈ possible)))
  | [], e, nm, _, _, _, _ => by simp [callLoop]
  | (n, v) :: kw, e, nm, hn, hm, he, hp => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hm' : ∀ m ∈ kw.map (·.1), m ∉ nm.map (·.1) := fun m h => hm m (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)
    have he' : ∀ m ∈ kw.map (·.1), m ∉ e.map (·.1) := fun m h => he m (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)
    unfold callLoop
    rw [List.find?_cons]
    by_cases hq : n ∈ possible
    · rw [if_neg (by simpa using hq)]
      have hk : n ∈ keys (A ++ vk1 vk e ++ ones1 nm) ↔ n ∈ placed := by
        rw [keys_append, keys_append, keys_ones, List.mem_append, List.mem_append, h1 n hq]
        have a : n ∉ nm.map (·.1) := hm n (by simp)
        have b : n ∉ keys (vk1 vk e) := by
          cases vk with
          | none => simp [vk1, keys]
          | some k => simp only [vk1, keys, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]; exact fun e => (h3 k rfl).1 (e ▸ hq)
        simp only [a, b, or_false]
      by_cases hpl : n ∈ placed
      · rw [if_pos (hk.2 hpl)]; simp [hpl, hq]
      · have a : n ∉ keys (A ++ vk1 vk e ++ ones1 nm) := fun h => hpl (hk.1 h)
        rw [if_neg a, put_new a]
        have ih := loop_eq f possible placed vk A h1 h2 h3 kw e (nm ++ [(n, v)]) hn.2 (fun m hmm => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]; exact ⟨hm' m hmm, fun e => hn.1 (e ▸ hmm)⟩) he' (fun m hmm => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hmm; exact hmm.elim (hp m) fun e => e ▸ hq)
        have e1 : A ++ vk1 vk e ++ ones1 nm ++ [(n, Arg.one v)] = A ++ vk1 vk e ++ ones1 (nm ++ [(n, v)]) := by simp [ones1]
        rw [e1, ih]; simp [hpl, hq]
    · have hpl : n ∉ placed := fun h => hq (h2 n h)
      rw [if_pos hq]
      cases vk with
      | none => simp [hq]
      | some k =>
        obtain ⟨k1, k2⟩ := h3 k rfl
        have k3 : k ∉ keys (ones1 nm) := by rw [keys_ones]; exact fun h => k1 (hp k h)
        have e1 : intoDict k n v (A ++ vk1 (some k) e ++ ones1 nm) = A ++ vk1 (some k) (e ++ [(n, v)]) ++ ones1 nm := by
          have : ∀ a b : Args U, intoDict k n v (a ++ b) = intoDict k n v a ++ intoDict k n v b := fun a b => List.map_append
          rw [this, this, into_none k n v A k2, into_none k n v _ k3]
          have : intoDict k n v (vk1 (some k) e) = vk1 (some k) (put n v e) := by simp [intoDict, vk1]
          rw [this, put_new (he n (by simp))]
        dsimp only
        rw [e1, loop_eq f possible placed (some k) A h1 h2 h3 kw (e ++ [(n, v)]) nm hn.2 hm' (fun m hmm => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]; exact ⟨he' m hmm, fun e => hn.1 (e ▸ hmm)⟩) hp]
        simp [hq, hpl]
theorem tooMany_congr {f : PStr} {n d g : Nat} {k a b : List PStr} {v : Bool} (h : k.filter (· ∈ a) = k.filter (· ∈ b)) : (tooManyArgs ⟨f, n, k, v, d, g, a⟩ : Except (Exc U) Unit) = tooManyArgs ⟨f, n, k, v, d, g, b⟩ := by
  unfold tooManyArgs; dsimp only; rw [h]
theorem missing_congr {f : PStr} {k l a b : List PStr} {p : Bool} (h : k.filter (· ∉ a) = l.filter (· ∉ b)) : (missingArgs f k p a : Except (Exc U) Unit) = missingArgs f l p b := by
  unfold missingArgs; dsimp only; rw [h]
theorem zip_names : ∀ (a : List PStr) (b : List U), (a.zip b).map (·.1) = a.take b.length
  | [], b => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by simp [zip_names a b]
theorem callArgs_eq (f : PStr) (s : Spec U) (pos : List U) (kw : List (PStr × U)) (hs : s.Good) (hk : (kw.map (·.1)).Nodup) : callArgs f s pos kw = callArgsSpec f s pos kw := by
  have hn := hs.names
  have n1 := (List.nodup_append.1 hn)
  have n2 := (List.nodup_append.1 n1.1)
  have n3 := (List.nodup_append.1 n2.1)
  have hzip : (s.args.zip pos).map (·.1) = s.args.take pos.length := zip_names ..
  have hva : ∀ v, s.varargs = some v → v ∉ s.args ∧ v ∉ s.kwonly := fun v h => ⟨fun h' => n3.2.2 v h' v (by simp [h]) rfl, fun h' => n1.2.2 v (by simp [h]) v h' rfl⟩
  have hvk : ∀ v, s.varkw = some v → v ∉ s.args ∧ v ∉ s.kwonly ∧ s.varargs ≠ some v := fun v h =>
    ⟨fun h' => n2.2.2 v (by simp [h']) v (by simp [h]) rfl, fun h' => n1.2.2 v (by simp [h]) v h' rfl, fun h' => n2.2.2 v (by simp [h']) v (by simp [h]) rfl⟩
  have hak : ∀ n ∈ s.args, n ∉ s.kwonly := fun n h h' => n1.2.2 n (by simp [h]) n h' rfl
  have htake : ∀ n, n ∈ s.args.take pos.length → n ∈ s.args := fun n h => List.mem_of_mem_take h
  let A : Args U := ones1 (s.args.zip pos) ++ (s.varargs.map fun v => (v, Arg.tup (pos.drop s.args.length))).toList
  have hA : keys A = s.args.take pos.length ++ s.varargs.toList := by
    show keys (_ ++ _) = _
    rw [keys_append, keys_ones, hzip]; cases s.varargs <;> rfl
  have hstart : start s pos = A ++ vk1 s.varkw [] ++ ones1 [] := by
    unfold start
    dsimp only
    rw [fold_put _ _ (by rw [hzip]; exact n3.1.sublist (List.take_sublist ..)) (by simp [keys])]
    have e1 : (match s.varargs with | some v => put v (.tup (pos.drop s.args.length)) ([] ++ ones1 (s.args.zip pos)) | none => [] ++ ones1 (s.args.zip pos)) = A := by
      show _ = ones1 _ ++ _
      cases h : s.varargs with
      | none => simp
      | some v => dsimp only; rw [List.nil_append, put_new (by show v ∉ keys _; rw [keys_ones, hzip]; exact fun h' => (hva v h).1 (htake v h'))]; rfl
    rw [e1]
    cases h : s.varkw with
    | none => simp [vk1, ones1]
    | some k =>
      dsimp only
      rw [put_new (by
        show k ∉ keys A
        rw [hA, List.mem_append]
        obtain ⟨a, _, c⟩ := hvk k h
        rintro (h' | h')
        · exact a (htake k h')
        · exact c (by simpa using h'))]
      simp [vk1, ones1]
  have hloop := loop_eq f (s.args ++ s.kwonly) (s.args.take pos.length) s.varkw A (fun n h => by
      rw [hA, List.mem_append]
      refine ⟨fun h' => h'.resolve_right fun h' => ?_, .inl⟩
      have := hva n (by simpa using h')
      exact (List.mem_append.1 h).elim this.1 this.2) (fun n h => List.mem_append_left _ (htake n h)) (fun k h => by
      obtain ⟨a, b, c⟩ := hvk k h
      refine ⟨fun h' => (List.mem_append.1 h').elim a b, ?_⟩
      rw [hA, List.mem_append]
      rintro (h' | h')
      · exact a (htake k h')
      · exact c (by simpa using h')) kw [] [] hk (by simp) (by simp) (by simp)
  unfold callArgs callArgsSpec
  rw [hstart, hloop]
  dsimp only
  cases hf : (kw.find? fun x => (x.1 ∉ s.args ++ s.kwonly ∧ s.varkw = none) ∨ x.1 ∈ s.args.take pos.length) with
  | some x => rfl
  | none =>
    dsimp only
    simp only [List.nil_append]
    generalize hD : A ++ vk1 s.varkw (kw.filter (·.1 ∉ s.args ++ s.kwonly)) ++ ones1 (kw.filter (·.1 ∈ s.args ++ s.kwonly)) = D
    have hkeys : ∀ n ∈ s.args ++ s.kwonly, n ∈ keys D ↔ n ∈ s.args.take pos.length ++ kw.map (·.1) := by
      intro n h
      have a : n ∉ s.varargs.toList := fun h' => by
        have := hva n (by simpa using h')
        exact (List.mem_append.1 h).elim this.1 this.2
      have b : n ∉ keys (vk1 s.varkw (kw.filter (·.1 ∉ s.args ++ s.kwonly))) := fun h' => by
        cases hv : s.varkw with
        | none => rw [hv] at h'; simp [vk1, keys] at h'
        | some k =>
          rw [hv] at h'; simp only [vk1, keys, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at h'
          subst h'
          exact (List.mem_append.1 h).elim (hvk _ hv).1 (hvk _ hv).2.1
      rw [← hD, keys_append, keys_append, keys_ones, hA]
      have c : n ∈ (kw.filter (·.1 ∈ s.args ++ s.kwonly)).map (·.1) ↔ n ∈ kw.map (·.1) := by
        constructor <;> intro h' <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 h'
        · exact List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, e⟩
        · exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by rw [e]; simpa using h⟩, e⟩
      constructor
      · intro h'
        rcases List.mem_append.1 h' with h' | h'
        · rcases List.mem_append.1 h' with h' | h'
          · exact List.mem_append_left _ ((List.mem_append.1 h').resolve_right a)
          · exact absurd h' b
        · exact List.mem_append_right _ (c.1 h')
      · intro h'
        rcases List.mem_append.1 h' with h' | h'
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h'))
        · exact List.mem_append_right _ (c.2 h')
    unfold rest_; dsimp only
    by_cases c1 : s.args.length < pos.length ∧ s.varargs = none
    · rw [if_pos c1, if_pos c1]
      rw [tooMany_congr (b := s.args.take pos.length ++ kw.map (·.1)) (List.filter_congr fun n h => by simp only [hkeys n (List.mem_append_right _ h)])]
    · rw [if_neg c1, if_neg c1]
      have reqs : ∀ n ∈ s.args.take (s.args.length - s.defaults.length), n ∈ s.args ++ s.kwonly := fun n h => List.mem_append_left _ (List.mem_of_mem_take h)
      have c2 : (pos.length < s.args.length ∧ (s.args.take (s.args.length - s.defaults.length)).any (fun n => n ∉ keys D) = true) ↔
          (s.args.take (s.args.length - s.defaults.length)).filter (· ∉ s.args.take pos.length ++ kw.map (·.1)) ≠ [] := by
        rw [List.any_eq_true, ne_eq, List.filter_eq_nil_iff]
        constructor
        · rintro ⟨_, n, h, h'⟩ H
          exact H n h (by simpa [hkeys n (reqs n h)] using h')
        · intro H
          simp only [Classical.not_forall] at H
          obtain ⟨n, h, h'⟩ := H
          have h' : n ∉ s.args.take pos.length ++ kw.map (·.1) := by simpa using h'
          refine ⟨Nat.lt_of_not_le fun hl => h' (List.mem_append_left _ ?_), n, h, by simpa [hkeys n (reqs n h)] using h'⟩
          rw [List.take_of_length_le hl]; exact List.mem_of_mem_take h
      by_cases c3 : pos.length < s.args.length ∧ (s.args.take (s.args.length - s.defaults.length)).any (fun n => n ∉ keys D) = true
      · rw [if_pos c3, if_pos (c2.1 c3), missing_congr (b := s.args.take pos.length ++ kw.map (·.1)) (List.filter_congr fun n h => by simp only [hkeys n (reqs n h)])]
      · rw [if_neg c3, if_neg (fun h => c3 (c2.2 h))]
        have zn : ((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).map (·.1) = s.args.drop (s.args.length - s.defaults.length) := by
          rw [zip_names, List.take_of_length_le]; simp; omega
        have dn : ∀ x ∈ (s.args.drop (s.args.length - s.defaults.length)).zip s.defaults, x.1 ∈ s.args := fun x hx => by
          have : x.1 ∈ ((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).map (·.1) := List.mem_map.2 ⟨x, hx, rfl⟩
          rw [zn] at this; exact List.mem_of_mem_drop this
        have e1 : (if pos.length < s.args.length then fill ((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults) D else D) =
            D ++ ones1 (((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).filter fun x => x.1 ∉ s.args.take pos.length ++ kw.map (·.1)) := by
          by_cases hl : pos.length < s.args.length
          · rw [if_pos hl, fill_eq _ _ (by rw [zn]; exact n3.1.sublist (List.drop_sublist ..))]
            congr 2
            exact List.filter_congr fun x hx => by simp only [hkeys x.1 (List.mem_append_left _ (dn x hx))]
          · rw [if_neg hl]
            have : ((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).filter (fun x => x.1 ∉ s.args.take pos.length ++ kw.map (·.1)) = [] := List.filter_eq_nil_iff.2 fun x hx => by
              have := dn x hx
              rw [List.take_of_length_le (Nat.le_of_not_lt hl)]; simp [this]
            rw [this]; simp [ones1]
        rw [e1]
        generalize hF : ones1 (((s.args.drop (s.args.length - s.defaults.length)).zip s.defaults).filter fun x => x.1 ∉ s.args.take pos.length ++ kw.map (·.1)) = F
        have k2 : ∀ n ∈ s.kwonly, n ∈ keys (D ++ F) ↔ n ∈ s.args.take pos.length ++ kw.map (·.1) := fun n h => by
          rw [keys_append, List.mem_append, hkeys n (List.mem_append_right _ h)]
          refine ⟨fun h' => h'.resolve_right fun h' => ?_, .inl⟩
          rw [← hF, keys_ones] at h'
          obtain ⟨x, hx, e⟩ := List.mem_map.1 h'
          exact hak x.1 (dn x (List.mem_filter.1 hx).1) (e ▸ h)
        rw [fillKw_eq _ _ _ _ n1.2.1]
        have e2 : s.kwonly.filter (fun n => n ∉ keys (D ++ F)) = s.kwonly.filter (· ∉ s.args.take pos.length ++ kw.map (·.1)) := List.filter_congr fun n h => by simp only [k2 n h]
        have e3 : s.kwonly.filter (fun n => n ∉ keys (D ++ F) ∧ s.kwdefaults.lookup n = none) = s.kwonly.filter fun n => n ∉ s.args.take pos.length ++ kw.map (·.1) ∧ s.kwdefaults.lookup n = none :=
          List.filter_congr fun n h => by simp only [k2 n h]
        dsimp only
        rw [e2, e3, Nat.zero_add]
        by_cases c4 : s.kwonly.filter (fun n => n ∉ s.args.take pos.length ++ kw.map (·.1) ∧ s.kwdefaults.lookup n = none) = []
        · rw [c4, if_neg (by simp), if_neg (by simp), ← hF, ← hD]; rfl
        · rw [if_pos (by simpa using c4), if_pos c4]
          have e5 : s.kwonly.filter (· ∉ keys (D ++ F ++ (s.kwonly.filter (· ∉ s.args.take pos.length ++ kw.map (·.1))).filterMap (fun n => (s.kwdefaults.lookup n).map fun v => (n, Arg.one v)))) =
              (s.kwonly.filter fun n => n ∉ s.args.take pos.length ++ kw.map (·.1) ∧ s.kwdefaults.lookup n = none).filter (· ∉ ([] : List PStr)) := by
            rw [List.filter_filter]
            refine List.filter_congr fun n h => ?_
            rw [keys_append]
            simp only [List.mem_append, k2 n h, List.not_mem_nil, not_false_eq_true, decide_true, Bool.true_and]
            refine decide_eq_decide.2 ?_
            rw [not_or]
            refine and_congr_right fun h1 => ?_
            constructor
            · intro h2
              cases hl : s.kwdefaults.lookup n with
              | none => rfl
              | some v => exact absurd (List.mem_map.2 ⟨(n, Arg.one v), List.mem_filterMap.2 ⟨n, List.mem_filter.2 ⟨h, by simpa using h1⟩, by simp [hl]⟩, rfl⟩) h2
            · intro hl h2
              obtain ⟨x, hx, e⟩ := List.mem_map.1 h2
              obtain ⟨m, _, hm⟩ := List.mem_filterMap.1 hx
              cases hm' : s.kwdefaults.lookup m with
              | none => rw [hm'] at hm; simp at hm
              | some v => rw [hm'] at hm; simp at hm; subst hm; dsimp only at e; subst e; rw [hl] at hm'; simp at hm'
          rw [missing_congr e5]
end
end PyLean.CoreLibs.InspectMod
