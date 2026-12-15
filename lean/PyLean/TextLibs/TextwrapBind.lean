import PyLean.TextLibs.TextwrapMunge

/-!
`TextWrapper.__init__` (`Lib/textwrap.py:112-137`) with its whole signature: positional arguments bind
to `width`, `initial_indent`, ..., `tabsize` in that order, `max_lines` and `placeholder` are
keyword-only, every parameter has its default, and the binding errors come in CPython's order
(Python/ceval.c:1738-1984: the keywords in order, then the count of positional arguments).
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-- Keywords that pass the keyword loop: each names a parameter, none was bound by one of the first
`npos` positional arguments, and no name repeats. -/
def KwsOk (npos : Nat) (kws : List Kw) : Prop :=
  (∀ k ∈ kws, ∀ n h, k ≠ .other n h) ∧ (∀ k ∈ kws, k.name ∉ initParams.take npos) ∧ (kws.map Kw.name).Nodup

/-- Type invariant of the positional arguments: `width` and `tabsize` are `int`, the indents `str`
(the flags may be any object). -/
def PosTyped (pos : List PArg) : Prop :=
  (∀ a, pos[0]? = some a → ∃ v, a = .int v) ∧ (∀ a, pos[1]? = some a → ∃ s, a = .str s) ∧
  (∀ a, pos[2]? = some a → ∃ s, a = .str s) ∧ (∀ a, pos[9]? = some a → ∃ v, a = .int v)

theorem initKwCheck_pre (npos : Nat) : ∀ (pre : List Kw) (seen : List String) (rest : List Kw),
    (∀ k ∈ pre, ∀ n h, k ≠ .other n h) → (∀ k ∈ pre, k.name ∉ initParams.take npos) →
    (∀ k ∈ pre, k.name ∉ seen) → (pre.map Kw.name).Nodup →
    initKwCheck npos seen (pre ++ rest) = initKwCheck npos ((pre.map Kw.name).reverse ++ seen) rest := by
  intro pre
  induction pre with
  | nil => intro seen rest _ _ _ _; rfl
  | cons k pre ih =>
    intro seen rest h1 h2 h3 h4
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h4
    have hk1 := h1 k (by simp)
    have hk2 := h2 k (by simp)
    have hk3 := h3 k (by simp)
    have hif : ((initParams.take npos).contains k.name || seen.contains k.name) = false := by
      simp [List.contains_iff_mem, hk2, hk3]
    have step : initKwCheck npos seen (k :: (pre ++ rest)) = initKwCheck npos (k.name :: seen) (pre ++ rest) := by
      cases k with
      | other n hn => exact absurd rfl (hk1 n hn)
      | _ => simp [initKwCheck, hk2, hk3]
    rw [List.cons_append, step, ih (k.name :: seen) rest (fun k' h => h1 k' (by simp [h]))
      (fun k' h => h2 k' (by simp [h])) ?_ h4.2]
    · simp
    · intro k' hk' hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact h4.1 ⟨k', hk', hm⟩
      · exact h3 k' (by simp [hk']) hm

theorem kwsOk_check (npos : Nat) (kws : List Kw) (h : KwsOk npos kws) : initKwCheck npos [] kws = .ok () := by
  have := initKwCheck_pre npos kws [] [] h.1 h.2.1 (by simp) h.2.2
  rw [List.append_nil] at this; rw [this]; rfl

theorem asInt_ok (o : Option PArg) (d : Int) : (∀ a, o = some a → ∃ v, a = .int v) →
    asInt o d = .ok (match o with | some (PArg.int v) => v | _ => d) := by
  intro h
  cases o with
  | none => rfl
  | some a => obtain ⟨v, rfl⟩ := h a rfl; rfl

theorem asStr_ok (o : Option PArg) (d : List Nat) : (∀ a, o = some a → ∃ s, a = .str s) →
    asStr o d = .ok (match o with | some (PArg.str s) => s | _ => d) := by
  intro h
  cases o with
  | none => rfl
  | some a => obtain ⟨s, rfl⟩ := h a rfl; rfl

theorem asFlag_eq (o : Option PArg) (d : Flag) : asFlag o d = (match o with | some a => a.toFlag | none => d) := by
  cases o <;> rfl

/-- `TextWrapper(*pos, **kws)`, `Lib/textwrap.py:112-137` with Python/ceval.c:1738-1984, for every call:
the first keyword (in order) that fails gives its error (`self`, an unknown name, or a parameter that
a positional argument or an earlier keyword bound); else more than ten positional arguments is the
"takes from 1 to 11" error, counting `self` and the keyword-only arguments given; else attribute `i`
is the `i`-th positional argument (truth values for the flags), or the keyword, or the default. -/
def InitBinds : Prop :=
  ∀ (pos : List PArg) (kws : List Kw),
    (∀ pre k post, kws = pre ++ k :: post → KwsOk pos.length pre →
      (k = .other "self" →
        bindInit pos kws = .error (.typeError "TextWrapper.__init__() got multiple values for argument 'self'")) ∧
      (∀ n h, n ≠ "self" → k = .other n h →
        bindInit pos kws = .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'")) ∧
      ((∀ n h, k ≠ .other n h) → (k.name ∈ initParams.take pos.length ∨ k.name ∈ pre.map Kw.name) →
        bindInit pos kws =
          .error (.typeError s!"TextWrapper.__init__() got multiple values for argument '{k.name}'"))) ∧
    (KwsOk pos.length kws → 10 < pos.length →
      bindInit pos kws = .error (.typeError (initTooMany (pos.length + 1)
        (kws.filter (fun k => k.name == "max_lines" || k.name == "placeholder")).length))) ∧
    (KwsOk pos.length kws → pos.length ≤ 10 → PosTyped pos →
      ∃ c, bindInit pos kws = .ok c ∧
        c.width = (match pos[0]? with | some (PArg.int v) => v | _ => lastOr selWidth kws 70) ∧
        c.initial = (match pos[1]? with | some (PArg.str s) => s | _ => lastOr selInitial kws []) ∧
        c.subsequent = (match pos[2]? with | some (PArg.str s) => s | _ => lastOr selSubsequent kws []) ∧
        c.expandTabs = (match pos[3]? with | some a => a.toFlag.truthy | none => lastOr selExpand kws true) ∧
        c.replaceWs = (match pos[4]? with | some a => a.toFlag.truthy | none => lastOr selReplace kws true) ∧
        c.fixSE = (match pos[5]? with | some a => a.toFlag.truthy | none => lastOr selFix kws false) ∧
        c.breakLong = (match pos[6]? with | some a => a.toFlag.truthy | none => lastOr selBreakLong kws true) ∧
        c.dropWs = (match pos[7]? with | some a => a.toFlag.truthy | none => lastOr selDrop kws true) ∧
        c.breakHyph = (match pos[8]? with | some a => a.toFlag | none => lastOr selBoh kws ⟨true, true⟩).truthy ∧
        c.bohIsTrue = (match pos[8]? with | some a => a.toFlag | none => lastOr selBoh kws ⟨true, true⟩).isTrue ∧
        c.tabsize = (match pos[9]? with | some (PArg.int v) => v | _ => lastOr selTabsize kws 8) ∧
        c.maxLines = lastOr selMax kws none ∧
        c.placeholder = lastOr selPlaceholder kws [32, 91, 46, 46, 46, 93])

theorem initBinds_proven : InitBinds := by
  intro pos kws
  refine ⟨?_, ?_, ?_⟩
  · intro pre k post hk hok
    have hpre := initKwCheck_pre pos.length pre [] (k :: post) hok.1 hok.2.1 (by simp) hok.2.2
    simp only [List.append_nil] at hpre
    have hb : ∀ e, initKwCheck pos.length ((pre.map Kw.name).reverse) (k :: post) = .error e →
        bindInit pos kws = .error e := by
      intro e he
      subst hk
      unfold bindInit; rw [hpre, he]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro hs; subst hs; exact hb _ (by simp [initKwCheck])
    · intro n hm hn hs; subst hs; exact hb _ (by simp [initKwCheck, hn])
    · intro hno hin
      apply hb
      have hif : ((initParams.take pos.length).contains k.name ||
          ((pre.map Kw.name).reverse).contains k.name) = true := by
        rcases hin with h | h
        · simp [List.contains_iff_mem, h]
        · simp [List.contains_iff_mem, h]
      cases k with
      | other n hm => exact absurd rfl (hno n hm)
      | _ => rcases hin with h | h <;> simp [initKwCheck, h]
  · intro hok hl
    have hc := kwsOk_check _ _ hok
    unfold bindInit; rw [hc, if_pos hl]; rfl
  · intro hok hl ht
    obtain ⟨t0, t1, t2, t9⟩ := ht
    have hc := kwsOk_check _ _ hok
    have hl' : ¬ pos.length > 10 := by omega
    have a0 := asInt_ok pos[0]? (kwWidth kws) t0
    have a1 := asStr_ok pos[1]? (kwInitial kws) t1
    have a2 := asStr_ok pos[2]? (kwSubsequent kws) t2
    have a9 := asInt_ok pos[9]? (kwTabsize kws) t9
    refine ⟨_, by unfold bindInit; rw [hc]; simp only [hl', if_false]; rw [a0, a1, a2, a9]; rfl, ?_⟩
    have e0 : kwWidth kws = lastOr selWidth kws 70 := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e1 : kwInitial kws = lastOr selInitial kws [] := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e2 : kwSubsequent kws = lastOr selSubsequent kws [] := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e3 : kwExpand kws = lastOr selExpand kws true := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e4 : kwReplace kws = lastOr selReplace kws true := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e5 : kwFix kws = lastOr selFix kws false := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e6 : kwBreakLong kws = lastOr selBreakLong kws true := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e7 : kwDrop kws = lastOr selDrop kws true := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e8 : kwBoh kws = lastOr selBoh kws ⟨true, true⟩ := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e9 : kwTabsize kws = lastOr selTabsize kws 8 := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e10 : kwMax kws = lastOr selMax kws none := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    have e11 : kwPlaceholder kws = lastOr selPlaceholder kws [32, 91, 46, 46, 46, 93] :=
      foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    simp only [twInit, asFlag_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | rfl | trivial
      | (cases pos[3]? <;> rfl) | (cases pos[4]? <;> rfl) | (cases pos[5]? <;> rfl)
      | (cases pos[6]? <;> rfl) | (cases pos[7]? <;> rfl)

/-- `TextWrapper(**kws)`, the call with keywords only (`construct`, which binds through `bindInit`
like every call): `type_call` reaches `__init__` through `slot_tp_init` (Objects/typeobject.c:11280-11294)
with `self` already bound, so the keywords bind as in Python/ceval.c:1803-1903. `kws` is the `**` dict,
so its names are distinct (type invariant: a repeated name is refused at the call site, by the compiler
or `DICT_MERGE`, before `__init__` runs). The first key that names no parameter decides: `self` is "got
multiple values for argument 'self'", any other name "unexpected keyword argument"; with none, each of
the twelve attributes (`Lib/textwrap.py:126-137`) is its keyword's value, or the default of the signature
(:112-125). -/
def TwInitStores : Prop :=
  ∀ kws : List Kw, (kws.map Kw.name).Nodup →
    (∀ pre n hn post, kws = pre ++ .other n hn :: post → (∀ k ∈ pre, ∀ m hm, k ≠ .other m hm) →
      (n = "self" →
        construct kws = .error (.typeError "TextWrapper.__init__() got multiple values for argument 'self'")) ∧
      (n ≠ "self" →
        construct kws = .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'"))) ∧
    ((∀ k ∈ kws, ∀ m hm, k ≠ .other m hm) → ∃ c, construct kws = .ok c ∧
      c.width = lastOr selWidth kws 70 ∧ c.initial = lastOr selInitial kws [] ∧
      c.subsequent = lastOr selSubsequent kws [] ∧ c.expandTabs = lastOr selExpand kws true ∧
      c.replaceWs = lastOr selReplace kws true ∧ c.fixSE = lastOr selFix kws false ∧
      c.breakLong = lastOr selBreakLong kws true ∧ c.dropWs = lastOr selDrop kws true ∧
      c.breakHyph = (lastOr selBoh kws ⟨true, true⟩).truthy ∧ c.bohIsTrue = (lastOr selBoh kws ⟨true, true⟩).isTrue ∧
      c.tabsize = lastOr selTabsize kws 8 ∧ c.maxLines = lastOr selMax kws none ∧
      c.placeholder = lastOr selPlaceholder kws [32, 91, 46, 46, 46, 93])

theorem twInitStores_proven : TwInitStores := by
  intro kws hnd
  refine ⟨?_, ?_⟩
  · intro pre n hn post hk hp
    have hnd' : (pre.map Kw.name).Nodup := by
      rw [hk, List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
    have hpre := initKwCheck_pre 0 pre [] (.other n hn :: post) hp (by simp) (by simp) hnd'
    simp only [List.append_nil] at hpre
    subst hk
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have he : initKwCheck 0 ((pre.map Kw.name).reverse) (.other n hn :: post) =
          .error (.typeError "TextWrapper.__init__() got multiple values for argument 'self'") := by
        simp [initKwCheck, hs]
      unfold construct bindInit; rw [List.length_nil, hpre, he]; rfl
    · have he : initKwCheck 0 ((pre.map Kw.name).reverse) (.other n hn :: post) =
          .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'") := by
        simp [initKwCheck, hs]
      unfold construct bindInit; rw [List.length_nil, hpre, he]; rfl
  · intro h
    have hc := kwsOk_check 0 kws ⟨h, by simp, hnd⟩
    refine ⟨twInit (kwWidth kws) (kwInitial kws) (kwSubsequent kws) (kwExpand kws) (kwReplace kws)
      (kwFix kws) (kwBreakLong kws) (kwDrop kws) (kwBoh kws) (kwTabsize kws) (kwMax kws) (kwPlaceholder kws),
      by unfold construct bindInit; rw [List.length_nil, hc]; rfl, ?_⟩
    simp only [twInit]
    have hb : kwBoh kws = lastOr selBoh kws ⟨true, true⟩ := foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _
    refine ⟨foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _,
      foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _,
      by rw [hb], by rw [hb],
      foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _, foldl_sel _ _ ?_ _ _⟩ <;>
    intro a k <;> cases k <;> rfl

/-- Run on 3.15.2: `TextWrapper(self=1)` and `TextWrapper(width=5, self=1)` are "got multiple values",
`TextWrapper(foo=1, self=1)` "unexpected" (the first bad key decides). -/
example : (match construct [.other "self"] with | .error e => e | .ok _ => .modelFuel) =
    .typeError "TextWrapper.__init__() got multiple values for argument 'self'" := by decide +kernel
example : (match construct [.width 5, .other "self"] with | .error e => e | .ok _ => .modelFuel) =
    .typeError "TextWrapper.__init__() got multiple values for argument 'self'" := by decide +kernel
example : (match construct [.other "foo", .other "self"] with | .error e => e | .ok _ => .modelFuel) =
    .typeError "~TextWrapper.__init__() got an unexpected keyword argument 'foo'" := by decide +kernel

/-- Run on 3.15.2: `TextWrapper(1, '* ')` stores `'* '` as `initial_indent`; eleven positional
arguments after `self` are an error, keyword-only arguments counted. -/
example : (bindInit [.int 1, .str [42, 32]] []).map (·.initial) = .ok [42, 32] := by decide +kernel
example : (match bindInit (List.replicate 11 (.int 0)) [.maxLines (some 2)] with
    | .error e => e | .ok _ => .modelFuel) = .typeError
    "TextWrapper.__init__() takes from 1 to 11 positional arguments but 12 positional arguments (and 1 keyword-only argument) were given" := by
  decide +kernel

end PyLean.TextLibs.Textwrap
