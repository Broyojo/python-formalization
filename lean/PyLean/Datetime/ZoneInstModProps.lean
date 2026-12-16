import PyLean.Datetime.ZoneInstMod

/-!
# Properties of the `zoneinfo` module attributes, `zoneinfo_dealloc` and `_ttinfo.__repr__`
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime PyLean.Datetime.Zone.Tzpath

/-- `zoneinfo.__getattr__`, whole body, for every module name, every current `_tzpath.TZPATH` and
every name object: a name equal to `"TZPATH"` gets the `TZPATH` of the moment, without `repr` being
called; an exception from the comparison (or its truth value) or from `repr(name)` comes out
unchanged; any other name raises `AttributeError("module 'zoneinfo' has no attribute <repr>")`.
For an exact `str` name `s`: `TZPATH` exactly for `s == "TZPATH"`, otherwise that
`AttributeError` with `repr(s)` (`unicode_repr`). -/
def ModGetattr : Prop :=
  ∀ (modName : Str) (tz : List Str),
    (∀ n : NameObj, n.eqT = .ok true → modGetattr modName tz n = .ok tz) ∧
    (∀ (n : NameObj) e, n.eqT = .error e → modGetattr modName tz n = .error e) ∧
    (∀ (n : NameObj) e, n.eqT = .ok false → n.repr = .error e → modGetattr modName tz n = .error e) ∧
    (∀ (n : NameObj) r, n.eqT = .ok false → n.repr = .ok r →
      modGetattr modName tz n = .error (attrErrM (strOf "module " ++
        UnicodeObj.unicodeRepr modName ++ strOf " has no attribute " ++ r))) ∧
    (∀ s : Str, modGetattr modName tz (NameObj.ofStr s) =
      if s = strOf "TZPATH" then .ok tz
      else .error (attrErrM (strOf "module " ++ UnicodeObj.unicodeRepr modName ++
        strOf " has no attribute " ++ UnicodeObj.unicodeRepr s)))

theorem modGetattr_proven : ModGetattr := by
  intro modName tz
  refine ⟨fun n h => by simp [modGetattr, h], fun n e h => by simp [modGetattr, h],
    fun n e h1 h2 => by simp [modGetattr, h1, h2], fun n r h1 h2 => by simp [modGetattr, h1, h2],
    fun s => ?_⟩
  by_cases h : s = strOf "TZPATH"
  · simp [modGetattr, NameObj.ofStr, h]
  · have : (s == strOf "TZPATH") = false := by simpa using h
    simp [modGetattr, NameObj.ofStr, h, this]

/-- The message on 3.15.2: `getattr(zoneinfo, "nope")` raises
`AttributeError("module 'zoneinfo' has no attribute 'nope'")`, and a name with a quote is
repr'd: `getattr(zoneinfo, "it's")` names `"it's"`. -/
theorem modGetattr_witness :
    modGetattr (strOf "zoneinfo") [] (NameObj.ofStr (strOf "nope")) =
        .error (attrErrM (strOf "module 'zoneinfo' has no attribute 'nope'")) ∧
      modGetattr (strOf "zoneinfo") [] (NameObj.ofStr (strOf "it's")) =
        .error (attrErrM (strOf "module 'zoneinfo' has no attribute \"it's\"")) := by
  decide +kernel

theorem strLe_refl : ∀ a : Str, strLe a a = true
  | [] => rfl
  | x :: xs => by simp [strLe, strLe_refl xs]

theorem strLe_total : ∀ a b : Str, (strLe a b || strLe b a) = true
  | [], _ => by simp [strLe]
  | _ :: _, [] => by simp [strLe]
  | x :: xs, y :: ys => by
    have ih := strLe_total xs ys
    simp only [strLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ih ⊢
    by_cases h1 : x < y
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : y < x
      · exact Or.inr (Or.inl h2)
      · have : x = y := by omega
        subst this
        rcases ih with h | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inr ⟨rfl, h⟩)

theorem strLe_trans : ∀ a b c : Str, strLe a b = true → strLe b c = true → strLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [strLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [strLe] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [strLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, strLe_trans xs ys zs h1 h2⟩

/-- `zoneinfo.__dir__`, for every list of global names: the result is in `str` order and is the
globals with `"TZPATH"` added, each name as often as it occurs there (so after
`zoneinfo.TZPATH = ...` the name is listed twice). Together these fix the result: a sorted
permutation under a total order is unique. -/
def ModDir : Prop :=
  ∀ gs : List Str,
    (modDir gs).Pairwise (fun a b => strLe a b = true) ∧ (modDir gs).Perm (gs ++ [strOf "TZPATH"])

theorem modDir_proven : ModDir := by
  intro gs
  exact ⟨List.pairwise_mergeSort strLe_trans strLe_total _, List.mergeSort_perm _ _⟩

/-- `PyObject_ClearWeakRefs` as a loop: every callback runs, in list order, on the world the
previous one left, and an exception does not stop the loop; the exceptions are reported in that
order. -/
def clearStep {W : Type} (acc : W × List ZErr) : ZWRef W → W × List ZErr
  | .basic => acc
  | .cb f => ((f acc.1).1, acc.2 ++ (f acc.1).2.toList)

theorem clear_fold {W : Type} : ∀ (wl : List (ZWRef W)) (w : W) (es : List ZErr),
    wl.foldl clearStep (w, es) =
      ((clearWeakRefsZ wl w).1, es ++ (clearWeakRefsZ wl w).2)
  | [], w, es => by simp [clearWeakRefsZ]
  | .basic :: rest, w, es => by
    simp only [List.foldl_cons, clearStep, clearWeakRefsZ]
    exact clear_fold rest w es
  | .cb f :: rest, w, es => by
    simp only [List.foldl_cons, clearStep, clearWeakRefsZ]
    rw [clear_fold rest (f w).1 (es ++ (f w).2.toList)]
    simp

/-- C `zoneinfo_dealloc`, whole body, for every world, release hook and weak reference list: the
weak reference callbacks all run first, in list order, each in the world the previous one left,
with their exceptions reported to `sys.unraisablehook` in that order and none stopping the rest;
only then are the zone's references (key, `file_repr`, ttinfos, type) released, in the world the
callbacks left. -/
def DeallocOrder : Prop :=
  ∀ (W : Type) (h : DeallocHooks W) (wl : List (ZWRef W)) (w : W),
    zoneinfoDealloc h wl w =
      (h.dropRefs (wl.foldl clearStep (w, [])).1, (wl.foldl clearStep (w, [])).2)

theorem deallocOrder_proven : DeallocOrder := by
  intro W h wl w
  rw [clear_fold wl w []]
  unfold zoneinfoDealloc
  cases wl with
  | nil => simp [clearWeakRefsZ]
  | cons r rest => simp

/-- A concrete run: callbacks `a` (raises `E1`), `b` and `c` (raises `E2`) on a world that logs
them; all three run, the log is `a b c` and then the release `D`, and both exceptions are
reported in order. -/
theorem deallocOrder_witness :
    zoneinfoDealloc (W := List Nat) ⟨fun w => w ++ [68]⟩
      [.cb (fun w => (w ++ [97], some (typeErr (strOf "E1")))), .basic,
       .cb (fun w => (w ++ [98], none)), .cb (fun w => (w ++ [99], some (valueErr (strOf "E2"))))]
      [] = ([97, 98, 99, 68], [typeErr (strOf "E1"), valueErr (strOf "E2")]) := by
  decide +kernel

/-- `_ttinfo.__repr__`, whole body, for every class name and every outcome of reading and
formatting the three fields: an exception from `utcoff`, else from `dstoff`, else from `tzname`
comes out (in that order); otherwise the class name, then the three formatted fields in
parentheses, separated by `", "`. -/
def TtinfoRepr : Prop :=
  ∀ (name : Str) (fu fd fn : ZPy Str),
    (∀ e, fu = .error e → ttReprPy name fu fd fn = .error e) ∧
    (∀ u e, fu = .ok u → fd = .error e → ttReprPy name fu fd fn = .error e) ∧
    (∀ u d e, fu = .ok u → fd = .ok d → fn = .error e → ttReprPy name fu fd fn = .error e) ∧
    (∀ u d n, fu = .ok u → fd = .ok d → fn = .ok n →
      ttReprPy name fu fd fn =
        .ok (name ++ strOf "(" ++ u ++ strOf ", " ++ d ++ strOf ", " ++ n ++ strOf ")"))

theorem ttinfoRepr_proven : TtinfoRepr := by
  intro name fu fd fn
  refine ⟨fun e h => by simp [ttReprPy, h], fun u e h1 h2 => by simp [ttReprPy, h1, h2],
    fun u d e h1 h2 h3 => by simp [ttReprPy, h1, h2, h3], fun u d n h1 h2 h3 => ?_⟩
  simp [ttReprPy, h1, h2, h3]

/-- On 3.15.2: `repr(_ttinfo(timedelta(seconds=-18000), timedelta(0), "EST"))` is
`"_ttinfo(-1 day, 19:00:00, 0:00:00, EST)"` (fields by `str`, not `repr`), and `repr(_NO_TTINFO)`
is `"_ttinfo(None, None, None)"`. -/
theorem ttinfoRepr_witness :
    ttReprPy (strOf "_ttinfo") (.ok (fmtDelta ⟨-1, 68400, 0⟩)) (.ok (fmtDelta ⟨0, 0, 0⟩))
        (.ok (strOf "EST")) = .ok (strOf "_ttinfo(-1 day, 19:00:00, 0:00:00, EST)") ∧
      ttReprPy (strOf "_ttinfo") (.ok (strOf "None")) (.ok (strOf "None")) (.ok (strOf "None")) =
        .ok (strOf "_ttinfo(None, None, None)") := by
  decide +kernel

end PyLean.Datetime.Zone.Inst
