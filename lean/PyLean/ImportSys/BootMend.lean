import PyLean.ImportSys.Bootstrap
import PyLean.ImportSys.BootRestProps
import PyLean.ImportSys.CachePathProps
import PyLean.ImportSys.ExtRestProps
import PyLean.ImportSys.ExtLoadProps

/-!
Small functions of Lib/importlib/_bootstrap_external.py and Lib/importlib/_bootstrap.py (CPython 3.15.2)
with their values written out: `_path_join`, `_path_split`, `cache_from_source` under a prefix,
`_get_supported_file_loaders` by platform, `_wrap` and `_sanity_check`.
-/

namespace PyLean.ImportSys.Mend

open PyLean PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `_path_join(*parts)` (:131-134) and `_path_split(path)` (:137-142), POSIX. -/
def PathsOf (join : List UStr → UStr) (split : UStr → UStr × UStr) : Prop :=
  -- empty parts are left out
  join [] = [] ∧ (∀ ps, join ([] :: ps) = join ps) ∧
  -- a part `a` followed by `n` slashes is `a`; a slash stands before the rest, if there is a part left
  (∀ (a : UStr) (n : Nat) (ps : List UStr), a.getLast? ≠ some SEP → a ++ List.replicate n SEP ≠ [] →
    join ((a ++ List.replicate n SEP) :: ps) = if ∀ p ∈ ps, p = [] then a else a ++ SEP :: join ps) ∧
  -- the cut is at the last slash, which is in neither half
  (∀ p : UStr, SEP ∉ p → split p = ([], p)) ∧
  (∀ a b : UStr, SEP ∉ b → split (a ++ SEP :: b) = (a, b))

def Paths : Prop := PathsOf pathJoin pathSplit

theorem rstrip_slashes (a : UStr) (n : Nat) (h : a.getLast? ≠ some SEP) : rstripSep (a ++ List.replicate n SEP) = a := by
  have h1 : ∀ (n : Nat) (l : UStr), (List.replicate n SEP ++ l).dropWhile (· == SEP) = l.dropWhile (· == SEP) := by
    intro n l
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by simp), ih]
  rw [rstripSep, List.reverse_append, List.reverse_replicate, h1]
  have h2 : a.reverse.dropWhile (· == SEP) = a.reverse := by
    rw [← List.head?_reverse] at h
    cases hr : a.reverse with
    | nil => rfl
    | cons x xs =>
      rw [hr] at h
      exact List.dropWhile_cons_of_neg (by simpa using h)
  rw [h2, List.reverse_reverse]

theorem paths_proven : Paths := by
  refine ⟨rfl, fun ps => by simp [pathJoin], fun a n ps h1 h2 => ?_, fun p h => ?_, fun a b h => ?_⟩
  · have e : pathJoin ((a ++ List.replicate n SEP) :: ps) =
        [SEP].intercalate (a :: (ps.filter (· ≠ [])).map rstripSep) := by
      unfold pathJoin
      rw [List.filter_cons_of_pos (by simpa [Classical.or_iff_not_imp_left] using h2), List.map_cons, rstrip_slashes a n h1]
    rw [e]
    split
    · next hp =>
      have : ps.filter (· ≠ []) = [] := List.filter_eq_nil_iff.2 fun p hq => by simp [hp p hq]
      rw [this]; simp [List.intercalate]
    · next hp =>
      have hne : ps.filter (· ≠ []) ≠ [] := fun hf => hp fun p hq => by
        simpa using List.filter_eq_nil_iff.1 hf p hq
      unfold pathJoin
      cases hf : ps.filter (· ≠ []) with
      | nil => exact absurd hf hne
      | cons x xs => simp [List.intercalate, List.intersperse]
  · simp [pathSplit, (Ext.rfind_none_iff SEP p).2 h]
  · simp [pathSplit, Ext.rfind_append SEP a b h]

/-- `''` for every list (the review's). -/
theorem joinEmpty_wrong (s) : ¬ PathsOf (fun _ => []) s :=
  fun h => absurd (h.2.2.1 [97] 0 [] (by decide) (by decide)) (by decide)
/-- Trailing slashes kept. -/
theorem joinKeeps_wrong (s) : ¬ PathsOf (fun ps => [SEP].intercalate (ps.filter (· ≠ []))) s :=
  fun h => absurd (h.2.2.1 [97] 1 [] (by decide) (by decide)) (by decide)
/-- Empty parts kept. -/
theorem joinEmpties_wrong (s) : ¬ PathsOf (fun ps => [SEP].intercalate (ps.map rstripSep)) s :=
  fun h => absurd (h.2.1 [[97]]) (by decide)
/-- `('', path)` for every path (the review's), and the cut at the first slash. -/
theorem splitNever_wrong (j) : ¬ PathsOf j (fun p => ([], p)) :=
  fun h => absurd (h.2.2.2.2 [97] [98] (by decide)) (by decide)
theorem splitFirst_wrong (j) : ¬ PathsOf j (fun p => (p.takeWhile (· != SEP), (p.dropWhile (· != SEP)).drop 1)) :=
  fun h => absurd (h.2.2.2.2 [97, SEP] [98] (by decide)) (by decide)

/-! ## `cache_from_source` under `sys.pycache_prefix` -/

/-- The file name that `cache_from_source` gives `stem.ext` (`tag` is `sys.implementation.cache_tag`) at
optimization 0. -/
def pycName (stem tag : UStr) : UStr := stem ++ [DOT] ++ tag ++ u ".pyc"

/-- `cache_from_source(path)` (:239-296) with a prefix. For `/head/stem.ext` the directory is put below the
prefix without the slashes it begins with. For `stem.ext` alone the directory is the process's, `A`;
if that is `x:rest`, `x` no slash, it is `rest` that goes below the prefix, else all of `A`. -/
def PrefixOf (cache : CachePath.Env → PathArg → OptArg → PyE UStr) : Prop :=
  ∀ (E : CachePath.Env) (pfx tag cwd head stem ext : UStr), E.pfx = some pfx → E.tag = some tag → E.optimize = 0 →
    E.cwd = .ok cwd → SEP ∉ stem → stem ≠ [] → SEP ∉ ext → DOT ∉ ext →
    let A := pathJoin [cwd]
    cache E (.str ((SEP :: head) ++ SEP :: (stem ++ DOT :: ext))) .none =
      .ok (pathJoin [pfx, lstripSep head, pycName stem tag]) ∧
    (∀ (x : Nat) (rest : UStr), A = x :: 58 :: rest → x ≠ SEP →
      cache E (.str (stem ++ DOT :: ext)) .none = .ok (pathJoin [pfx, lstripSep rest, pycName stem tag])) ∧
    ((∀ (x : Nat) (rest : UStr), A = x :: 58 :: rest → x = SEP) →
      cache E (.str (stem ++ DOT :: ext)) .none = .ok (pathJoin [pfx, lstripSep A, pycName stem tag]))

def Prefix : Prop := PrefixOf cacheFromSource

theorem prefix_proven : Prefix := by
  intro E pfx tag cwd head stem ext hp ht ho hc h1 h2 h3 h4
  have ht1 : SEP ∉ stem ++ DOT :: ext := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨h1, by decide, h3⟩
  have r : rpartitionDot (stem ++ DOT :: ext) = (stem, [DOT], ext) := by
    simp [rpartitionDot, Ext.rfind_append DOT stem ext h4]
  have s1 := paths_proven.2.2.2.2 (SEP :: head) _ ht1
  have s2 := paths_proven.2.2.2.1 _ ht1
  have key : ∀ (p H D : UStr), pathSplit p = (H, stem ++ DOT :: ext) → pathAbspath E H = .ok D →
      cacheFromSource E (.str p) .none = .ok (pathJoin [pfx, lstripSep (driveStrip D), pycName stem tag]) := by
    intro p H D a b
    simp [cacheFromSource, fspathSplit, a, r, ht, optStr, ho, hp, h2, b, pycName, pure, Except.pure, bind, Except.bind]
  have ab : pathAbspath E [] = .ok (pathJoin [cwd]) := by
    have e : pathJoin [cwd, []] = pathJoin [cwd] := by
      unfold pathJoin; by_cases h : cwd = [] <;> simp [h]
    simp [pathAbspath, pathIsabs, hc, removePrefix, e, bind, Except.bind, pure, Except.pure]
  refine ⟨?_, fun x rest hA hx => ?_, fun hA => ?_⟩
  · rw [key _ _ (SEP :: head) s1 (by simp [pathAbspath, pathIsabs, pure, Except.pure])]
    have : driveStrip (SEP :: head) = SEP :: head := by simp [driveStrip]
    rw [this]
    simp [lstripSep]
  · rw [key _ _ _ s2 ab, hA]
    have : driveStrip (x :: 58 :: rest) = rest := by
      have e : u ":" = [58] := by decide
      simp [driveStrip, e, hx]
    rw [this]
  · rw [key _ _ _ s2 ab]
    have : driveStrip (pathJoin [cwd]) = pathJoin [cwd] := by
      have e : u ":" = [58] := by decide
      generalize pathJoin [cwd] = A at hA
      match A with
      | [] => rfl
      | [_] => simp [driveStrip, e]
      | x :: y :: rest =>
        by_cases hy : y = 58
        · subst hy; simp [driveStrip, e, hA x rest rfl]
        · simp [driveStrip, e, hy]
    rw [this]

def cEnv (cwd : UStr) : CachePath.Env := { tag := some [116], optimize := 0, pfx := some [112], cwd := .ok cwd }

/-- The drive never stripped, and stripped from every path (the review's kind). -/
theorem noDrive_wrong : ¬ PrefixOf (fun E p o => cacheFromSource { E with cwd := (SEP :: ·) <$> E.cwd } p o) := fun h =>
  absurd (congrArg Except.toOption ((h (cEnv [97, 58, 98]) _ _ _ [] [115] [101] rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide)).2.1 97 [98] (by decide) (by decide))) (by decide +kernel)
theorem allDrive_wrong : ¬ PrefixOf (fun E p o => cacheFromSource { E with cwd := ([97, 58] ++ ·.drop 2) <$> E.cwd } p o) := fun h =>
  absurd (congrArg Except.toOption ((h (cEnv [SEP, 98, 99]) _ _ _ [] [115] [101] rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide)).2.2 (fun x r hx => by
      have e : pathJoin [[SEP, 98, 99]] = [SEP, 98, 99] := by decide
      rw [e] at hx; simp at hx))) (by decide +kernel)
/-- The prefix ignored. -/
theorem noPrefix_wrong : ¬ PrefixOf (fun E p o => cacheFromSource { E with pfx := none } p o) := fun h =>
  absurd (congrArg Except.toOption ((h (cEnv [SEP]) _ _ _ [] [115] [101] rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide)).1)) (by decide +kernel)

/-! ## `_get_supported_file_loaders` -/

/-- `rep` is `text.replace(".so", ".fwork")` on every text: a text without `.so` stays, and at the first `.so` the
part before it stays, `.fwork` stands for it, and the rest is treated in the same way. One function only does this
(`isReplace_unique`). -/
def IsReplace (rep : UStr → UStr) : Prop :=
  (∀ s, ¬ u ".so" <:+: s → rep s = s) ∧
  (∀ pre rest, ¬ u ".so" <:+: pre → rep (pre ++ u ".so" ++ rest) = pre ++ u ".fwork" ++ rep rest)

theorem so_eq : u ".so" = [46, 115, 111] := by decide

theorem isReplace_replSo : IsReplace Ext.replSo := by
  have cons_out : ∀ (c : Nat) (l : UStr), ¬ u ".so" <:+: c :: l → ¬ u ".so" <:+: l :=
    fun c l h h' => h (h'.trans (List.suffix_cons c l).isInfix)
  have head_no : ∀ (c : Nat) (l : UStr), ¬ u ".so" <:+: c :: l → ¬ (c = DOT ∧ l.take 2 = [115, 111]) := by
    rintro c l h ⟨rfl, h2⟩
    refine h (List.IsPrefix.isInfix ⟨l.drop 2, ?_⟩)
    rw [so_eq]
    change DOT :: ([115, 111] ++ l.drop 2) = _
    rw [← h2, List.take_append_drop]
  constructor
  · intro s
    induction s with
    | nil => intro _; rw [Ext.replSo]
    | cons c l ih =>
      intro h
      rw [Ext.replSo, if_neg (head_no c l h), ih (cons_out c l h)]
  · intro pre rest
    induction pre with
    | nil =>
      intro _
      rw [so_eq, List.nil_append, List.nil_append]
      change Ext.replSo (46 :: ([115, 111] ++ rest)) = _
      rw [Ext.replSo, if_pos ⟨rfl, rfl⟩]; rfl
    | cons c l ih =>
      intro h
      have hn : ¬ (c = DOT ∧ (l ++ u ".so" ++ rest).take 2 = [115, 111]) := by
        rintro ⟨rfl, h2⟩
        rw [so_eq] at h2
        match l, h, h2 with
        | [], _, h2 => simp at h2
        | [a], _, h2 => simp at h2
        | a :: b :: l', h, h2 =>
          simp only [List.cons_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h2
          exact head_no DOT (a :: b :: l') h ⟨rfl, by simp [h2.1, h2.2]⟩
      rw [List.cons_append, List.cons_append, Ext.replSo, if_neg hn, ih (cons_out c l h)]
      rfl

theorem isReplace_unique (f g : UStr → UStr) (hf : IsReplace f) (hg : IsReplace g) : ∀ (n : Nat) (s : UStr), s.length ≤ n → f s = g s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have : s = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    rw [hf.1 [] (by decide), hg.1 [] (by decide)]
  | succ n ih =>
    intro s hs
    by_cases h : u ".so" <:+: s
    · obtain ⟨pre, rest, hp, rfl⟩ : ∃ pre rest, ¬ u ".so" <:+: pre ∧ s = pre ++ u ".so" ++ rest := by
        clear hs ih
        induction s with
        | nil => rw [so_eq] at h; simp at h
        | cons c l ihl =>
          by_cases hl : u ".so" <+: c :: l
          · obtain ⟨t, ht⟩ := hl
            exact ⟨[], t, by decide, by simp [← ht]⟩
          · have h' : u ".so" <:+: l := (List.infix_cons_iff.1 h).resolve_left hl
            obtain ⟨p, t, hp, rfl⟩ := ihl h'
            refine ⟨c :: p, t, fun hc => ?_, by simp⟩
            rcases List.infix_cons_iff.1 hc with h1 | h1
            · exact hl (by simpa [List.append_assoc] using h1.trans (List.prefix_append (c :: p) (u ".so" ++ t)))
            · exact hp h1
      rw [hf.2 _ _ hp, hg.2 _ _ hp, ih rest (by simp [so_eq] at hs; omega)]
    · rw [hf.1 s h, hg.1 s h]

/-- `_get_supported_file_loaders()` (:1563-1578) when `_imp.extension_suffixes()` returns `s` and then
`s'`: the AppleFrameworkLoader comes first on ios, tvos and watchos, and on no other platform. -/
def LoadersOf (get : Bool → String → (Nat → PyE (List UStr)) → List UStr → List UStr →
    PyE (List (Ext.LdCls × List UStr))) : Prop :=
  (∃ rep, IsReplace rep) ∧
  ∀ (rep : UStr → UStr), IsReplace rep → ∀ (plat : String) (ext : Nat → PyE (List UStr)) (s s' src bc : List UStr), ext 0 = .ok s → ext 1 = .ok s' →
    get false plat ext src bc = .ok [(.source, src), (.sourceless, bc)] ∧
    (plat = "ios" ∨ plat = "tvos" ∨ plat = "watchos" → get true plat ext src bc =
      .ok [(.apple, s.map rep), (.ext, s'), (.source, src), (.sourceless, bc)]) ∧
    (¬ (plat = "ios" ∨ plat = "tvos" ∨ plat = "watchos") → get true plat ext src bc =
      .ok [(.ext, s), (.source, src), (.sourceless, bc)])

def Loaders : Prop := LoadersOf Ext.getSupportedFileLoaders

theorem loaders_proven : Loaders := by
  refine ⟨⟨_, isReplace_replSo⟩, fun rep hr => ?_⟩
  obtain rfl : rep = Ext.replSo := funext fun s => isReplace_unique _ _ hr isReplace_replSo _ s (Nat.le_refl _)
  intro plat ext s s' src bc h0 h1
  obtain ⟨a, b, _, _, c, _⟩ := Ext.gslRules_proven plat ext src bc
  refine ⟨a, fun h => c ?_ s s' h0 h1, fun h => (b ?_).2 s h0⟩
  · rcases h with rfl | rfl | rfl <;> decide
  · simp only [not_or] at h
    simp [Ext.isAppleMobile, h.1, h.2.1, h.2.2]

def oneSfx : Nat → PyE (List UStr) := fun _ => .ok []

/-- No platform is an Apple one (the review's). -/
theorem neverApple_wrong : ¬ LoadersOf (fun b _ => Ext.getSupportedFileLoaders b "linux") :=
  fun h => absurd (congrArg Except.toOption ((h.2 _ isReplace_replSo "ios" oneSfx _ _ [] [] rfl rfl).2.1 (.inl rfl))) (by decide +kernel)
/-- macOS counted among them. -/
theorem darwin_wrong : ¬ LoadersOf (fun b p => Ext.getSupportedFileLoaders b (if p = "darwin" then "ios" else p)) :=
  fun h => absurd (congrArg Except.toOption ((h.2 _ isReplace_replSo "darwin" oneSfx _ _ [] [] rfl rfl).2.2 (by decide))) (by decide +kernel)
/-- tvOS forgotten. -/
theorem noTv_wrong : ¬ LoadersOf (fun b p => Ext.getSupportedFileLoaders b (if p = "tvos" then "linux" else p)) :=
  fun h => absurd (congrArg Except.toOption ((h.2 _ isReplace_replSo "tvos" oneSfx _ _ [] [] rfl rfl).2.1 (.inr (.inl rfl)))) (by decide +kernel)

/-- The body with another replacement of `.so`. -/
def getWith (rep : UStr → UStr) (hasCD : Bool) (plat : String) (e : Nat → PyE (List UStr)) (src bc : List UStr) :
    PyE (List (Ext.LdCls × List UStr)) :=
  if hasCD && Ext.isAppleMobile plat then
    match e 0, e 1 with
    | .ok s, .ok s' => .ok [(.apple, s.map rep), (.ext, s'), (.source, src), (.sourceless, bc)]
    | .error x, _ => .error x
    | _, .error x => .error x
  else Ext.getSupportedFileLoaders hasCD plat e src bc

theorem getWith_wrong (rep : UStr → UStr) (t : UStr) (h : rep t ≠ Ext.replSo t) : ¬ LoadersOf (getWith rep) := by
  intro hl
  have h1 := (hl.2 _ isReplace_replSo "ios" (fun _ => .ok [t]) _ _ [] [] rfl rfl).2.1 (.inl rfl)
  have h2 : getWith rep true "ios" (fun _ => .ok [t]) [] [] = .ok [(.apple, [rep t]), (.ext, [t]), (.source, []), (.sourceless, [])] := rfl
  rw [h2] at h1
  simp at h1
  exact h h1

/-- Only a suffix with a single dot is changed, so `.abi3.so` stays (the review's); only a `.so` at the end; only
the first one; nothing. -/
theorem oneDot_wrong : ¬ LoadersOf (getWith fun s => if s.count DOT = 1 then Ext.replSo s else s) :=
  getWith_wrong _ (u ".abi3.so") (by decide +kernel)
theorem atEnd_wrong : ¬ LoadersOf (getWith fun s => if (u ".so").isSuffixOf s then s.take (s.length - 3) ++ u ".fwork" else s) :=
  getWith_wrong _ (u ".so.1") (by decide +kernel)
theorem cutAll_wrong : ¬ LoadersOf (getWith fun s => if (u ".so").isSuffixOf s then u ".fwork" else s) :=
  getWith_wrong _ (u ".cpython-315-iphoneos.so") (by decide +kernel)
theorem noReplace_wrong : ¬ LoadersOf (getWith id) := getWith_wrong _ (u ".so") (by decide +kernel)

/-! ## `_wrap` -/

/-- The attributes that `_wrap` copies. -/
def copied : List String := ["__module__", "__name__", "__qualname__", "__doc__"]

/-- `_wrap(new, old)` (_bootstrap.py:40-45), where `new` records each `setattr` in a list and `old` has
the attributes that `val` gives and no others: `new` gets those of `__module__`, `__name__`,
`__qualname__` and `__doc__` that `old` has, in this order, and no other, before `update` is called. -/
def WrapOf (wrap : {S α : Type} → Spec.Ops α → Spec.WrapOps S α → α → Spec.SE S α) : Prop :=
  ∀ (α : Type) (O : Spec.Ops α) (W : Spec.WrapOps (List (String × α)) α) (old d upd od : α) (val : String → Option α)
    (s : List (String × α)),
    (∀ k v s, W.setattr k v s = (s ++ [(k, v)], .ok ())) →
    (∀ k v, val k = some v → O.getattr old k = .ok v) →
    (∀ k, val k = none → ∃ e, O.getattr old k = .error e ∧ e.cls = "AttributeError") →
    (∀ s, W.newDict s = .ok d) → O.getattr d "update" = .ok upd → val "__dict__" = some od →
    (∀ s, W.call upd od s = (s, .ok ())) →
    wrap O W old s = (s ++ copied.filterMap fun k => (val k).map (k, ·), .ok O.none)

def Wrap : Prop := WrapOf Spec.wrapG

theorem loop_copies {α : Type} (O : Spec.Ops α) (W : Spec.WrapOps (List (String × α)) α) (old : α)
    (val : String → Option α) (h1 : ∀ k v s, W.setattr k v s = (s ++ [(k, v)], .ok ()))
    (h2 : ∀ k v, val k = some v → O.getattr old k = .ok v)
    (h3 : ∀ k, val k = none → ∃ e, O.getattr old k = .error e ∧ e.cls = "AttributeError") :
    ∀ (ks : List String) (s : List (String × α)),
      Spec.wrapLoop O W old ks s = (s ++ ks.filterMap fun k => (val k).map (k, ·), .ok ()) := by
  intro ks
  induction ks with
  | nil => intro s; simp [Spec.wrapLoop]
  | cons k ks ih =>
    intro s
    obtain ⟨_, r2, r3, _⟩ := Spec.wrapRules_proven _ α O W old
    cases hv : val k with
    | none =>
      obtain ⟨e, he, hc⟩ := h3 k hv
      rw [r2 k ks e s he hc, ih]; simp [hv]
    | some v =>
      rw [(r3 k ks v s (h2 k v hv)).2 _ (h1 k v s), ih]; simp [hv]

theorem wrap_proven : Wrap := by
  intro α O W old d upd od val s h1 h2 h3 h4 h5 h6 h7
  have hl := loop_copies O W old val h1 h2 h3 Spec.wrapKeys s
  change Spec.wrapG O W old s = _
  unfold Spec.wrapG
  rw [hl]
  simp only [h4, h5, h2 _ _ h6, h7]
  rfl

/-- `_wrap` with other names. -/
def wrapWith (keys : List String) {S α : Type} (O : Spec.Ops α) (W : Spec.WrapOps S α) (old : α) : Spec.SE S α :=
  fun s => match Spec.wrapLoop O W old keys s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok ()) => (s1, .ok O.none)

/-- An object with every attribute, each the number 7. -/
def allOps : Spec.Ops Nat where
  repr _ := .ok ""
  fmt _ := .ok ""
  truthy _ := .ok true
  isNone _ := false
  getattr _ _ := .ok 7
  nsPath _ := none
  asStr _ := none
  tpName _ := "x"
  none := 0
  ofBool _ := 0
  ofStr _ := 0

def recOps : Spec.WrapOps (List (String × Nat)) Nat where
  setattr k v s := (s ++ [(k, v)], .ok ())
  newDict _ := .ok 7
  call _ _ s := (s, .ok ())

theorem wrapWith_wrong (keys : List String) (hk : keys ≠ copied) : ¬ WrapOf (wrapWith keys) := by
  intro h
  have h1 := h Nat allOps recOps 0 7 7 7 (fun _ => some 7) [] (fun _ _ _ => rfl) (fun k v e => by cases e; rfl)
    (fun k e => by cases e) (fun _ => rfl) rfl rfl (fun _ => rfl)
  have h2 := loop_copies allOps recOps 0 (fun _ => some 7) (fun _ _ _ => rfl) (fun k v e => by cases e; rfl)
    (fun k e => by cases e) keys []
  have h3 : wrapWith keys allOps recOps 0 [] = (keys.map (·, 7), .ok 0) := by
    unfold wrapWith; rw [h2]
    have : ∀ l : List String, (l.filterMap fun k => (some 7).map (k, ·)) = l.map (·, 7) := by
      intro l; induction l <;> simp_all
    simp [this, allOps]
  change wrapWith keys allOps recOps 0 [] = _ at h1
  rw [h3] at h1
  have h4 := congrArg (fun p : List (String × Nat) × PyE Nat => p.1.map Prod.fst) h1
  simp only [List.map_map] at h4
  have h5 : keys.map (Prod.fst ∘ fun k => (k, 7)) = keys := by
    have : (Prod.fst ∘ fun k : String => (k, 7)) = id := rfl
    rw [this, List.map_id]
  exact hk (h5.symm.trans (h4.trans (by decide)))

/-- No attribute copied (the review's), `__qualname__` forgotten, one name more, another order. -/
theorem copiesNone_wrong : ¬ WrapOf (wrapWith []) := wrapWith_wrong _ (by decide)
theorem noQualname_wrong : ¬ WrapOf (wrapWith ["__module__", "__name__", "__doc__"]) := wrapWith_wrong _ (by decide)
theorem oneMore_wrong : ¬ WrapOf (wrapWith (copied ++ ["__annotations__"])) := wrapWith_wrong _ (by decide)
theorem order_wrong : ¬ WrapOf (wrapWith copied.reverse) := wrapWith_wrong _ (by decide)

/-! ## `_sanity_check` -/

/-- `_sanity_check(name, package, level)` (_bootstrap.py:1187-1200), in the order of its checks. It
changes nothing. -/
def SanityOf (check : Val → Val → Int → M Unit) : Prop :=
  ∀ (h : Heap) (name package : Val) (level : Int),
    let is (r : Except Exc Unit) : Prop := check name package level h = ⟨h, [], r⟩
    ((∀ s, name ≠ .str s) → is (.error (.typeError s!"module name must be str, not <class '{name.tpName}'>"))) ∧
    (∀ s, name = .str s →
      (level < 0 → is (.error (.valueError "level must be >= 0"))) ∧
      (0 < level → (∀ p, package ≠ .str p) → is (.error (.typeError "__package__ not set to a string"))) ∧
      (0 < level → package = .str "" →
        is (.error (.importError "attempted relative import with no known parent package"))) ∧
      (0 < level → ∀ p, package = .str p → p ≠ "" → is (.ok ())) ∧
      (level = 0 → s = "" → is (.error (.valueError "Empty module name"))) ∧
      (level = 0 → s ≠ "" → is (.ok ())))

def Sanity : Prop := SanityOf sanityCheck

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (h : Heap) : (x >>= f) h =
    match x h with
    | ⟨h1, w1, .ok a⟩ => ⟨(f a h1).heap, w1 ++ (f a h1).warns, (f a h1).val⟩
    | ⟨h1, w1, .error e⟩ => ⟨h1, w1, .error e⟩ := rfl
theorem run_pure {α : Type} (a : α) (h : Heap) : (pure a : M α) h = ⟨h, [], .ok a⟩ := rfl
theorem run_raise {α : Type} (e : Exc) (h : Heap) : (raise e : M α) h = ⟨h, [], .error e⟩ := rfl
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : M α) (h : Heap) :
    (if c then x else y : M α) h = if c then x h else y h := by split <;> rfl

theorem sanity_proven : Sanity := by
  intro h name package level
  refine ⟨fun hn => ?_, fun s hs => ⟨fun hl => ?_, fun hl hp => ?_, fun hl hp => ?_, fun hl p hp hq => ?_, fun hl hq => ?_, fun hl hq => ?_⟩⟩
  · cases name with
    | str s => exact absurd rfl (hn s)
    | _ => rfl
  all_goals subst hs
  · simp only [sanityCheck, run_bind, run_pure, run_raise, run_ite, hl, if_true]
  · have a : ¬ level < 0 := by omega
    cases package with
    | str p => exact absurd rfl (hp p)
    | _ => simp only [sanityCheck, run_bind, run_pure, run_raise, run_ite, a, hl, if_true, if_false, gt_iff_lt]
  · have a : ¬ level < 0 := by omega
    subst hp
    have z : "".isEmpty = true := by decide
    simp only [sanityCheck, run_bind, run_pure, run_raise, run_ite, a, hl, z, if_true, if_false, gt_iff_lt]
  · have a : ¬ level < 0 := by omega
    have b : p.isEmpty = false := by simpa using hq
    have c : (level == 0) = false := by simp; omega
    subst hp
    simp only [sanityCheck, run_bind, run_pure, run_raise, run_ite, a, hl, b, c, if_true, if_false, gt_iff_lt,
      Bool.and_false, Bool.false_eq_true]
  · subst hl hq; rfl
  · subst hl
    have b : (Val.str s == Val.str "") = false := by simpa using hq
    simp only [sanityCheck, run_bind, run_pure, run_raise, run_ite, b, Int.lt_irrefl, if_false, gt_iff_lt,
      Bool.false_and, Bool.false_eq_true]

/-- No TypeError for a name that is no str, and no check of the level (the review's two). -/
theorem anyName_wrong : ¬ SanityOf (fun n p l => sanityCheck (match n with | .str s => .str s | _ => .str "a") p l) :=
  fun h => absurd (congrArg (fun r : Res Unit => r.val.toOption) ((h default (.int 1) .none 0).1 (by simp))) (by decide)
theorem anyLevel_wrong : ¬ SanityOf (fun n p l => sanityCheck n p (if l < 0 then 0 else l)) :=
  fun h => absurd (congrArg (fun r : Res Unit => r.val.toOption) (((h default (.str "a") .none (-1)).2 "a" rfl).1 (by decide)))
    (by decide +kernel)
/-- An empty name refused at every level: `from . import x` needs it. -/
theorem emptyName_wrong : ¬ SanityOf (fun n p l => if n = .str "" then raise (.valueError "Empty module name")
    else sanityCheck n p l) :=
  fun h => absurd (congrArg (fun r : Res Unit => r.val.toOption)
    (((h default (.str "") (.str "p") 1).2 "" rfl).2.2.2.1 (by decide) "p" rfl (by decide))) (by decide +kernel)

end PyLean.ImportSys.Mend
