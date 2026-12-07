import PyLean.ImportSys.MLemmas

/-!
`_find_spec` (`Lib/importlib/_bootstrap.py:1140-1184`): the meta path is asked in order, and the
first finder whose `find_spec` returns a spec decides; and `_handle_fromlist` (`:1392-1426`).
-/

namespace PyLean.ImportSys

/-- The finders `fs`, asked in order from heap `h`, each either has no `find_spec` attribute
(skipped, `:1160-1163`) or returns `None`; they leave heap `h'` and warnings `w`. Finders are
arbitrary callbacks: they may change `sys.modules` and warn. -/
inductive Declines (env : Env) (name : String) (path : Option Nat) :
    List Nat → Heap → Heap → List Warn → Prop
  | nil (h : Heap) : Declines env name path [] h h []
  | skip (f : Nat) (fs : List Nat) (h h' : Heap) (w : List Warn) :
      env.hasFindSpec f = false → Declines env name path fs h h' w →
      Declines env name path (f :: fs) h h' w
  | none (f : Nat) (fs : List Nat) (h h1 h' : Heap) (w1 w : List Warn) :
      env.hasFindSpec f = true → env.findSpec f name path h = ⟨h1, w1, .ok none⟩ →
      Declines env name path fs h1 h' w → Declines env name path (f :: fs) h h' (w1 ++ w)

/-- The spec `_find_spec` returns once a finder found `s`, `:1165-1182`: unless `name` was in
`sys.modules` when the search began (a reload), a module the finder (or the parent import) has
put in `sys.modules` meanwhile wins with its own `__spec__`, if that is set and not `None`. -/
def pickSpec (isReload : Bool) (name : String) (h : Heap) (s : Nat) : Nat :=
  if !isReload && h.contains name then
    match h.get? name with
    | some (some m) =>
      match (h.mod m).spec with
      | .spec s' => s'
      | _ => s
    | _ => s
  else s

theorem findSpecLoop_declines (env : Env) (name : String) (path : Option Nat) (isR : Bool)
    (rest : List Nat) : ∀ {pre : List Nat} {h h1 : Heap} {w1 : List Warn},
    Declines env name path pre h h1 w1 →
    findSpecLoop env name path isR (pre ++ rest) h =
      ⟨(findSpecLoop env name path isR rest h1).heap,
       w1 ++ (findSpecLoop env name path isR rest h1).warns,
       (findSpecLoop env name path isR rest h1).val⟩ := by
  intro pre h h1 w1 hd
  induction hd with
  | nil h => simp
  | skip f fs h h' w hf _ ih =>
    simp only [List.cons_append, findSpecLoop, hf]
    exact ih
  | none f fs h h1 h' w1 w hf hfs _ ih =>
    simp only [List.cons_append, findSpecLoop, hf]
    rw [show (!true) = false from rfl, if_neg (by decide), bind_ok hfs]
    simp only
    rw [ih]
    simp [List.append_assoc]

theorem findSpecLoop_found (env : Env) (name : String) (path : Option Nat) (isR : Bool)
    (f : Nat) (post : List Nat) (h : Heap) (hf : env.hasFindSpec f = true) (s : Nat)
    (r : Res (Option Nat)) (hr : env.findSpec f name path h = r) (hs : r.val = .ok (some s)) :
    findSpecLoop env name path isR (f :: post) h = ⟨r.heap, r.warns, .ok (some (pickSpec isR name r.heap s))⟩ := by
  simp only [findSpecLoop, hf]
  rw [show (!true) = false from rfl, if_neg (by decide)]
  rcases r with ⟨h1, w1, v⟩
  simp only at hs
  subst hs
  rw [bind_ok hr]
  simp only [getH_bind, pickSpec]
  by_cases hc : (!isR && h1.contains name) = true
  · rw [if_pos hc, if_pos hc]
    rcases hg : h1.get? name with _ | _ | m
    · simp
    · simp
    · simp only
      rcases (h1.mod m).spec <;> simp
  · rw [if_neg hc, if_neg hc]; simp

theorem findSpecLoop_raises (env : Env) (name : String) (path : Option Nat) (isR : Bool)
    (f : Nat) (post : List Nat) (h : Heap) (hf : env.hasFindSpec f = true) (e : Exc)
    (r : Res (Option Nat)) (hr : env.findSpec f name path h = r) (he : r.val = .error e) :
    findSpecLoop env name path isR (f :: post) h = ⟨r.heap, r.warns, .error e⟩ := by
  simp only [findSpecLoop, hf]
  rw [show (!true) = false from rfl, if_neg (by decide)]
  rcases r with ⟨h1, w1, v⟩
  simp only at he
  subst he
  rw [bind_err hr]

/-- The meta-path warning, `:1150-1151`. -/
def emptyWarn (mp : List Nat) : List Warn :=
  if mp.isEmpty then [("ImportWarning", "sys.meta_path is empty")] else []

theorem findSpec_some (env : Env) (name : String) (path : Option Nat) (h : Heap) (mp : List Nat)
    (hmp : env.metaPath = some mp) :
    findSpec env name path h =
      ⟨(findSpecLoop env name path (h.contains name) mp h).heap,
       emptyWarn mp ++ (findSpecLoop env name path (h.contains name) mp h).warns,
       (findSpecLoop env name path (h.contains name) mp h).val⟩ := by
  simp only [findSpec, hmp]
  by_cases he : mp.isEmpty = true
  · simp only [he, if_true, emptyWarn]
    rw [warn_bind, getH_bind]; simp
  · simp only [he, emptyWarn]
    simp [bind_apply]

/-- `_find_spec(name, path)`, `Lib/importlib/_bootstrap.py:1140-1184`, as the reference "The
meta path" (5.3.3) describes it: with `sys.meta_path` set to `None` it raises
`ImportError('sys.meta_path is None, Python is likely shutting down')` and changes nothing; an
empty meta path warns `ImportWarning('sys.meta_path is empty')`; otherwise the finders are asked
in order. If the finders before `f` decline (no `find_spec`, or `None`), `f`'s spec is used (or the
`__spec__` of a module that appeared in `sys.modules` meanwhile, `pickSpec`) and the finders after
`f` are never asked; an exception from `f` propagates unchanged; if every finder declines, the
result is `None`. Finders are arbitrary fallible callbacks; no hypothesis restricts them. -/
def FindSpecOrder : Prop :=
  ∀ (env : Env) (name : String) (path : Option Nat) (h : Heap),
    (env.metaPath = none → findSpec env name path h =
      ⟨h, [], .error (.importError "sys.meta_path is None, Python is likely shutting down")⟩) ∧
    ∀ mp, env.metaPath = some mp →
      (∀ (pre : List Nat) (f : Nat) (post : List Nat) (h1 : Heap) (w1 : List Warn)
          (r : Res (Option Nat)),
        mp = pre ++ f :: post → Declines env name path pre h h1 w1 →
        env.hasFindSpec f = true → env.findSpec f name path h1 = r →
        (∀ s, r.val = .ok (some s) → findSpec env name path h =
          ⟨r.heap, emptyWarn mp ++ (w1 ++ r.warns),
           .ok (some (pickSpec (h.contains name) name r.heap s))⟩) ∧
        (∀ e, r.val = .error e → findSpec env name path h =
          ⟨r.heap, emptyWarn mp ++ (w1 ++ r.warns), .error e⟩)) ∧
      (∀ h1 w1, Declines env name path mp h h1 w1 →
        findSpec env name path h = ⟨h1, emptyWarn mp ++ w1, .ok none⟩)

theorem findSpecOrder_proven : FindSpecOrder := by
  intro env name path h
  refine ⟨fun hn => by simp [findSpec, hn], fun mp hmp => ⟨?_, ?_⟩⟩
  · intro pre f post h1 w1 r hsplit hd hf hr
    refine ⟨fun s hs => ?_, fun e he => ?_⟩
    · rw [findSpec_some env name path h mp hmp, hsplit,
        findSpecLoop_declines env name path _ (f :: post) hd,
        findSpecLoop_found env name path _ f post h1 hf s r hr hs]
    · rw [findSpec_some env name path h mp hmp, hsplit,
        findSpecLoop_declines env name path _ (f :: post) hd,
        findSpecLoop_raises env name path _ f post h1 hf e r hr he]
  · intro h1 w1 hd
    have := findSpecLoop_declines env name path (h.contains name) [] hd
    rw [List.append_nil] at this
    rw [findSpec_some env name path h mp hmp, this]
    simp [findSpecLoop]

end PyLean.ImportSys
