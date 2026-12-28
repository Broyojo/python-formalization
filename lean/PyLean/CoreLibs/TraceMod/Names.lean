import PyLean.CoreLibs.TraceMod.Laws
import PyLean.TextLibs.PathPxExt

/-! Lib/trace.py, CPython 3.15.2: the names of modules, and what `_Ignore` is made of. -/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod
open PyLean.TextLibs.Path (PathArg PV fspath basenameP splitextP splitextL rfind PxTailShape ExtOf)

/-! ### `_modname` -/

/-- `_modname`, :117-122, for any object -/
def modname (path : PathArg) : Py PV := do
  let base ← basenameP path
  let r ← splitextP (.val base)
  return r.1
/-- `_modname` of a str -/
def modnameT (p : Txt) : Txt := (splitextL (p.drop (rfind 47 p + 1).toNat) 47 none).1
/-- `r` is the last component of `p` (what follows the last slash) without its extension: the last dot and what follows, if something other than a dot stands before it. -/
def Stem (p r : Txt) : Prop := ∃ T E, PxTailShape p T ∧ r ++ E = T ∧ ExtOf T E
/-- The exception of `os.fspath`, or the stem of the str or bytes that it gives, of the same type -/
def ModnameLaw (f : PathArg → Py PV) : Prop := ∀ a, (∀ e, fspath a = .error e → f a = .error e) ∧ ∀ v, fspath a = .ok v → ∃ r, f a = .ok ⟨v.isb, r⟩ ∧ Stem v.s r

theorem stem_of (T : Txt) (h : 47 ∉ T) : ∃ E, (splitextL T 47 none).1 ++ E = T ∧ ExtOf T E := by
  obtain ⟨a, T', hT, c⟩ := PyLean.TextLibs.Path.ext_shape T
  have : T' = T := PyLean.TextLibs.Path.tail_unique hT ⟨[], rfl, h, .inl rfl⟩
  subst this
  exact ⟨_, a, c⟩
theorem stem_text (p : Txt) : Stem p (modnameT p) := by
  obtain ⟨h1, h2, h3⟩ := PyLean.TextLibs.Path.rfind_cut p
  obtain ⟨E, a, b⟩ := stem_of _ h2
  exact ⟨_, E, ⟨_, h1, h2, h3⟩, a, b⟩
theorem modname_val (a : PathArg) (v : PV) (h : fspath a = .ok v) : modname a = .ok ⟨v.isb, modnameT v.s⟩ := by
  have h1 : basenameP a = .ok ⟨v.isb, v.s.drop (rfind 47 v.s + 1).toNat⟩ := by
    unfold basenameP; rw [h]; simp only [bind, Except.bind, pure, Except.pure, PyLean.TextLibs.Path.getSep_val]; rfl
  unfold modname; rw [h1]; rfl
theorem modname_law : ModnameLaw modname := by
  intro a
  refine ⟨fun e h => by simp [modname, basenameP, h, bind, Except.bind], fun v h => ⟨_, modname_val a v h, stem_text _⟩⟩
theorem stem_unique {p r r' : Txt} (h : Stem p r) (h' : Stem p r') : r = r' := by
  obtain ⟨T, E, a, b, c⟩ := h
  obtain ⟨T', E', a', b', c'⟩ := h'
  obtain rfl := PyLean.TextLibs.Path.tail_unique a a'
  obtain rfl := PyLean.TextLibs.Path.extOf_unique c c'
  exact List.append_cancel_right (b.trans b'.symm)
theorem modname_one {f} (h : ModnameLaw f) (a : PathArg) : f a = modname a := by
  cases e : fspath a with
  | error x => rw [(h a).1 x e, (modname_law a).1 x e]
  | ok v =>
    obtain ⟨r, h1, h2⟩ := (h a).2 v e
    obtain ⟨r', g1, g2⟩ := (modname_law a).2 v e
    rw [h1, g1, stem_unique h2 g2]
def str (s : String) : PathArg := .val ⟨false, tx s⟩
/-- The extension left; the directory left; cut at the first dot; `os.fspath` not asked for -/
def wMo1 (a : PathArg) : Py PV := basenameP a
def wMo2 (a : PathArg) : Py PV := do return (← splitextP a).1
def wMo3 (a : PathArg) : Py PV := do let b ← basenameP a; return ⟨b.isb, b.s.takeWhile (· != 46)⟩
def wMo4 (a : PathArg) : Py PV := match a with | .val _ => modname a | _ => .error (.typeError "path")
theorem wMo1_no : ¬ModnameLaw wMo1 := fun h => absurd (modname_one h (str "a/b.py")) (by decide +kernel)
theorem wMo2_no : ¬ModnameLaw wMo2 := fun h => absurd (modname_one h (str "a/b.py")) (by decide +kernel)
theorem wMo3_no : ¬ModnameLaw wMo3 := fun h => absurd (modname_one h (str "a/b.c.py")) (by decide +kernel)
theorem wMo4_no : ¬ModnameLaw wMo4 := fun h => absurd (modname_one h (.fsp "P" (.ok (some ⟨false, tx "a.py"⟩)) "")) (by decide +kernel)

/-! ### `_fullmodname` -/

/-- An entry of `sys.path`: a str (or an object whose `__fspath__` gives this str), a bytes, or an object for which `os.fspath` raises -/
inductive Item where
  | txt (t : Txt) | bytes | bad (e : Exc)
  deriving DecidableEq, Repr
def bytesDir : Exc := .typeError (tx "startswith first arg must be str or a tuple of str, not bytes")
def noChar : Exc := .indexError (tx "string index out of range")
/-- The loop, :132-137, with `longest` -/
def longestDir (p : Txt) : List Item → Txt → R Txt
  | [], l => .ok l
  | .bytes :: _, _ => .error bytesDir
  | .bad e :: _, _ => .error e
  | .txt d :: r, l =>
    if starts d p then
      match p[d.length]? with
      | none => .error noChar
      | some c => if c = 47 then (if d.length > l.length then longestDir p r d else longestDir p r l) else longestDir p r l
    else longestDir p r l
/-- What follows the loop, :139-150. `os.path.splitdrive` of POSIX gives `('', base)`, and `os.altsep` is None. -/
def afterLongest (p l : Txt) : Txt :=
  let base := if l.isEmpty then p else p.drop (l.length + 1)
  ((splitextL (base.map fun c => if c = 47 then 46 else c) 47 none).1).dropWhile (· == 46)
/-- `_fullmodname`, :124-150, with `sys.path` -/
def fullmodname (p : Txt) (path : List Item) : R Txt := match longestDir p path [] with
  | .error e => .error e
  | .ok l => .ok (afterLongest p l)

/-- What an entry raises: a bytes, an object that is no path, and the path itself, after which there is no character to look at. -/
def Fails (p : Txt) : Item → Exc → Prop
  | .bytes, e => e = bytesDir
  | .bad x, e => e = x
  | .txt d, e => d = p ∧ e = noChar
/-- `p` is below the directory `d`, which is not empty: `d`, a slash, and `r`. -/
def Below (path : List Item) (p d r : Txt) : Prop := .txt d ∈ path ∧ d ≠ [] ∧ p = d ++ 47 :: r
/-- What is left of the path: what follows the longest of the entries that it is below, or all of it -/
def Rest (path : List Item) (p b : Txt) : Prop := (∃ d, Below path p d b ∧ ∀ d' r, Below path p d' r → d'.length ≤ d.length) ∨ (b = p ∧ ∀ d r, ¬Below path p d r)
/-- The first entry that fails decides; if none does, the name is what is left of the path, with dots for slashes, without its extension and without the dots at its front. -/
def FullLaw (f : Txt → List Item → R Txt) : Prop := ∀ p path,
  (∀ a x b e, path = a ++ x :: b → (∀ y ∈ a, ∀ e, ¬Fails p y e) → Fails p x e → f p path = .error e) ∧
  ((∀ y ∈ path, ∀ e, ¬Fails p y e) → ∃ b s r n, Rest path p b ∧ Stem (b.map fun c => if c = 47 then 46 else c) s ∧ s = List.replicate n 46 ++ r ∧ r.head? ≠ some 46 ∧ f p path = .ok r)

theorem longest_txt (p d : Txt) (r : List Item) (l : Txt) : longestDir p (.txt d :: r) l = (if starts d p then
      match p[d.length]? with
      | none => .error noChar
      | some c => if c = 47 then (if d.length > l.length then longestDir p r d else longestDir p r l) else longestDir p r l
    else longestDir p r l) := by rw [longestDir]
theorem longest_step (p : Txt) (x : Item) (r : List Item) (l : Txt) (h : ∀ e, ¬Fails p x e) :
    ∃ l', longestDir p (x :: r) l = longestDir p r l' ∧ (l' = l ∨ ∃ d b, x = .txt d ∧ p = d ++ 47 :: b ∧ l' = d ∧ l.length < d.length) ∧
      ∀ d b, x = .txt d → p = d ++ 47 :: b → d.length ≤ l'.length := by
  cases x with
  | bytes => exact absurd rfl (h _)
  | bad e => exact absurd rfl (h _)
  | txt d =>
    rw [longest_txt]
    by_cases hs : starts d p = true
    · obtain ⟨t, ht⟩ := (starts_iff d p).1 hs
      rw [if_pos hs]
      cases t with
      | nil => exact absurd ⟨by simpa using ht.symm, rfl⟩ (h noChar)
      | cons c t =>
        have : p[d.length]? = some c := by rw [ht]; simp
        simp only [this]
        by_cases hc : c = 47
        · subst hc
          rw [if_pos rfl]
          by_cases hl : d.length > l.length
          · rw [if_pos hl]; exact ⟨d, rfl, .inr ⟨d, t, rfl, ht, rfl, hl⟩, fun d' b hd _ => by cases hd; exact Nat.le_refl _⟩
          · rw [if_neg hl]; exact ⟨l, rfl, .inl rfl, fun d' b hd _ => by cases hd; omega⟩
        · rw [if_neg hc]
          refine ⟨l, rfl, .inl rfl, fun d' b hd hp => ?_⟩
          cases hd; rw [ht] at hp
          exact absurd (List.cons.inj (List.append_cancel_left hp)).1 hc
    · rw [if_neg hs]
      exact ⟨l, rfl, .inl rfl, fun d' b hd hp => by cases hd; exact absurd ((starts_iff _ _).2 ⟨_, hp⟩) hs⟩
theorem longest_err (p : Txt) (x : Item) (b : List Item) (e : Exc) (hx : Fails p x e) : ∀ (a : List Item) (l : Txt), (∀ y ∈ a, ∀ e, ¬Fails p y e) → longestDir p (a ++ x :: b) l = .error e
  | [], l, _ => by
    cases x with
    | bytes => cases hx; rfl
    | bad _ => cases hx; rfl
    | txt d =>
      obtain ⟨rfl, rfl⟩ := hx
      simp only [List.nil_append, longestDir]
      rw [if_pos ((starts_iff d d).2 ⟨[], by simp⟩)]
      simp
  | y :: a, l, h => by
    obtain ⟨l', h1, _⟩ := longest_step p y (a ++ x :: b) l (h y (by simp))
    rw [List.cons_append, h1]
    exact longest_err p x b e hx a l' fun z hz => h z (by simp [hz])
theorem longest_ok (p : Txt) : ∀ (path : List Item) (l : Txt), (∀ y ∈ path, ∀ e, ¬Fails p y e) →
    ∃ l', longestDir p path l = .ok l' ∧ (l' = l ∨ ∃ b, .txt l' ∈ path ∧ p = l' ++ 47 :: b) ∧ l.length ≤ l'.length ∧ ∀ d b, .txt d ∈ path → p = d ++ 47 :: b → d.length ≤ l'.length
  | [], l, _ => ⟨l, rfl, .inl rfl, Nat.le_refl _, fun _ _ h => by cases h⟩
  | x :: r, l, h => by
    obtain ⟨l1, h1, h2, h3⟩ := longest_step p x r l (h x (by simp))
    obtain ⟨l2, g1, g2, g3, g4⟩ := longest_ok p r l1 fun z hz => h z (by simp [hz])
    refine ⟨l2, h1.trans g1, ?_, ?_, fun d b hd hp => ?_⟩
    · rcases g2 with rfl | ⟨b, a1, a2⟩
      · rcases h2 with rfl | ⟨d, b, rfl, hp, rfl, _⟩
        · exact .inl rfl
        · exact .inr ⟨b, by simp, hp⟩
      · exact .inr ⟨b, by simp [a1], a2⟩
    · rcases h2 with rfl | ⟨d, b, _, _, rfl, hl⟩ <;> omega
    · rcases List.mem_cons.1 hd with hd | hd
      · exact Nat.le_trans (h3 d b hd.symm hp) g3
      · exact g4 d b hd hp
theorem dots_split (s : Txt) : ∃ n, s = List.replicate n 46 ++ s.dropWhile (· == 46) ∧ (s.dropWhile (· == 46)).head? ≠ some 46 := by
  induction s with
  | nil => exact ⟨0, rfl, by simp⟩
  | cons c s ih =>
    by_cases h : c = 46
    · subst h; obtain ⟨n, a, b⟩ := ih
      refine ⟨n + 1, ?_, by simpa using b⟩
      simp only [List.dropWhile_cons, beq_self_eq_true, ite_true, List.replicate_succ, List.cons_append]; rw [← a]
    · exact ⟨0, by simp [List.dropWhile_cons, h], by simp [List.dropWhile_cons, h]⟩
theorem no_slash (b : Txt) : 47 ∉ b.map fun c => if c = 47 then 46 else c := by
  intro h; obtain ⟨c, _, h⟩ := List.mem_map.1 h; split at h <;> omega
theorem full_law : FullLaw fullmodname := by
  intro p path
  refine ⟨fun a x b e hp ha hx => ?_, fun h => ?_⟩
  · unfold fullmodname; rw [hp, longest_err p x b e hx a [] ha]
  · obtain ⟨l, h1, h2, _, h4⟩ := longest_ok p path [] h
    let b := if l.isEmpty then p else p.drop (l.length + 1)
    obtain ⟨E, s1, s2⟩ := stem_of _ (no_slash b)
    obtain ⟨n, d1, d2⟩ := dots_split (splitextL (b.map fun c => if c = 47 then 46 else c) 47 none).1
    refine ⟨b, _, _, n, ?_, ⟨_, E, ⟨[], rfl, no_slash b, .inl rfl⟩, s1, s2⟩, d1, d2, by unfold fullmodname; rw [h1]; rfl⟩
    by_cases hl : l = []
    · subst hl
      refine .inr ⟨rfl, fun d r hd => ?_⟩
      have := h4 d r hd.1 hd.2.2
      exact hd.2.1 (List.length_eq_zero_iff.1 (by simpa using this))
    · rcases h2 with rfl | ⟨r, m, hp⟩
      · exact absurd rfl hl
      · refine .inl ⟨l, ⟨m, hl, ?_⟩, fun d' r' hd => h4 d' r' hd.1 hd.2.2⟩
        have : b = r := by show (if l.isEmpty then p else p.drop (l.length + 1)) = r; rw [if_neg (by simpa using hl), hp]; simp
        rw [this]; exact hp
theorem dots_unique : ∀ (n m : Nat) (r r' : Txt), List.replicate n 46 ++ r = List.replicate m 46 ++ r' → r.head? ≠ some 46 → r'.head? ≠ some 46 → r = r'
  | 0, 0, _, _, h, _, _ => h
  | 0, m + 1, r, r', h, h1, _ => by simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h; subst h; simp at h1
  | n + 1, 0, r, r', h, _, h2 => by simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h; subst h; simp at h2
  | n + 1, m + 1, r, r', h, h1, h2 => dots_unique n m r r' (by simpa [List.replicate_succ] using h) h1 h2
theorem rest_unique {path p b b'} (h : Rest path p b) (h' : Rest path p b') : b = b' := by
  rcases h with ⟨d, h1, h2⟩ | ⟨rfl, h1⟩ <;> rcases h' with ⟨d', g1, g2⟩ | ⟨rfl, g1⟩
  · have hl := Nat.le_antisymm (g2 d b h1) (h2 d' b' g1)
    have := h1.2.2.symm.trans g1.2.2
    exact (List.cons.inj (List.append_inj this hl).2).2
  · exact absurd h1 (g1 _ _)
  · exact absurd g1 (h1 _ _)
  · rfl
/-- The law has one solution. -/
theorem full_one {f} (h : FullLaw f) (p path) (hp : ∀ y ∈ path, ∀ e, ¬Fails p y e) : f p path = fullmodname p path := by
  obtain ⟨b, s, r, n, h1, h2, h3, h4, h5⟩ := (h p path).2 hp
  obtain ⟨b', s', r', n', g1, g2, g3, g4, g5⟩ := (full_law p path).2 hp
  obtain rfl := rest_unique h1 g1
  obtain rfl := stem_unique h2 g2
  rw [h5, g5, dots_unique n n' r r' (h3.symm.trans g3) h4 g4]
/-- The first directory in place of the longest; an entry that is only a prefix counts; the dots at the front left; the path itself in `sys.path` is no error -/
def wFu1 (p : Txt) (path : List Item) : R Txt := match path.find? (fun | .txt d => starts (d ++ [47]) p | _ => false) with | some (.txt d) => .ok (afterLongest p d) | _ => fullmodname p path
def wFu2 (p : Txt) (path : List Item) : R Txt := .ok (afterLongest p (path.foldl (fun l x => match x with | .txt d => if starts d p && d.length > l.length then d else l | _ => l) []))
def wFu3 (p : Txt) (path : List Item) : R Txt := match longestDir p path [] with
  | .error e => .error e
  | .ok l => .ok (splitextL ((if l.isEmpty then p else p.drop (l.length + 1)).map fun c => if c = 47 then 46 else c) 47 none).1
def wFu4 (p : Txt) (path : List Item) : R Txt := fullmodname p (path.filter (· ≠ .txt p))
def okPath (p : Txt) (l : List Txt) : Prop := p ∉ l
theorem clean (p : Txt) (l : List Txt) (h : p ∉ l) : ∀ y ∈ l.map Item.txt, ∀ e, ¬Fails p y e := by
  intro y hy e hf; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy; exact h (hf.1 ▸ hd)
theorem wFu1_no : ¬FullLaw wFu1 := fun h => absurd (full_one h (tx "/a/b/c.py") ([tx "/a", tx "/a/b"].map .txt) (clean _ _ (by decide +kernel))) (by decide +kernel)
theorem wFu2_no : ¬FullLaw wFu2 := fun h => absurd (full_one h (tx "/ab/c.py") ([tx "/a"].map .txt) (clean _ _ (by decide +kernel))) (by decide +kernel)
theorem wFu3_no : ¬FullLaw wFu3 := fun h => absurd (full_one h (tx "/ab/c.py") [] (by simp)) (by decide +kernel)
theorem wFu4_no : ¬FullLaw wFu4 := fun h => absurd ((h (tx "/a") [.txt (tx "/a")]).1 [] _ [] _ rfl (by simp) ⟨rfl, rfl⟩) (by decide +kernel)

/-! ### `_Ignore.__init__` -/

/-- What `modules` or `dirs` is: None, or an object with the outcome of `bool()`, the items that iterating gives, and the exception that ends it, if one does. -/
inductive Arg where
  | none | iter (truth : R Bool) (items : List Item) (stop : Option Exc)
  deriving DecidableEq, Repr
/-- The exception of a bytes as a module or directory is not considered: see the limits. For a `bad` item it is that of `hash()` or `os.path.normpath`. -/
def gather (f : Txt → Txt) : List Item → Option Exc → R (List Txt)
  | [], .none => .ok []
  | [], some e => .error e
  | .txt t :: l, s => (gather f l s).map (f t :: ·)
  | .bad e :: _, _ => .error e
  | .bytes :: l, s => gather f l s
/-- `[] if not x else [f(d) for d in x]` -/
def contents (f : Txt → Txt) : Arg → R (List Txt)
  | .none => .ok []
  | .iter (.error e) _ _ => .error e
  | .iter (.ok false) _ _ => .ok []
  | .iter (.ok true) l s => gather f l s
/-- `_Ignore.__init__`, :68-72 -/
def ignoreInit (modules dirs : Arg) : R Ignore := match contents id modules with
  | .error e => .error e
  | .ok m => match contents PyLean.TextLibs.Path.normpathC dirs with
    | .error e => .error e
    | .ok d => .ok ⟨m.foldl addTo [], d, [(tx "<string>", 1)]⟩

/-- What is made of an argument: nothing for None and for an object that is false, which is not iterated; its texts, each through `f`; or the first exception, of `bool()`, of an item, or of the iteration. -/
inductive Made (f : Txt → Txt) : Arg → R (List Txt) → Prop
  | none : Made f .none (.ok [])
  | truth (e l s) : Made f (.iter (.error e) l s) (.error e)
  | empty (l s) : Made f (.iter (.ok false) l s) (.ok [])
  | all (ts : List Txt) : Made f (.iter (.ok true) (ts.map .txt) .none) (.ok (ts.map f))
  | item (ts : List Txt) (e l s) : Made f (.iter (.ok true) (ts.map .txt ++ .bad e :: l) s) (.error e)
  | stop (ts : List Txt) (e) : Made f (.iter (.ok true) (ts.map .txt) (some e)) (.error e)
/-- The modules come first. `s.mods` is a set: its members count, in any order. -/
def InitLaw (f : Arg → Arg → R Ignore) : Prop := ∀ m d,
  (∀ e, Made id m (.error e) → f m d = .error e) ∧
  (∀ ms e, Made id m (.ok ms) → Made PyLean.TextLibs.Path.normpathC d (.error e) → f m d = .error e) ∧
  ∀ ms ds, Made id m (.ok ms) → Made PyLean.TextLibs.Path.normpathC d (.ok ds) →
    ∃ s, f m d = .ok s ∧ (∀ x, x ∈ s.mods ↔ x ∈ ms) ∧ s.mods.Nodup ∧ s.dirs = ds ∧ s.known = [(tx "<string>", 1)]
/-- An argument without bytes -/
def Arg.noBytes : Arg → Prop | .none => True | .iter _ l _ => Item.bytes ∉ l
theorem gather_all (f) (ts : List Txt) : gather f (ts.map .txt) .none = .ok (ts.map f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, gather, ih]; rfl
theorem gather_item (f) (ts : List Txt) (e l s) : gather f (ts.map .txt ++ .bad e :: l) s = .error e := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.cons_append, gather, ih]; rfl
theorem gather_stop (f) (ts : List Txt) (e) : gather f (ts.map .txt) (some e) = .error e := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, gather, ih]; rfl
theorem made_eq {f a r} (h : Made f a r) : contents f a = r := by
  cases h
  all_goals first | rfl | exact gather_all .. | exact gather_item .. | exact gather_stop ..
/-- Every argument without bytes is one of the cases. -/
theorem made_all (f : Txt → Txt) (a : Arg) (h : a.noBytes) : ∃ r, Made f a r := by
  cases a with
  | none => exact ⟨_, .none⟩
  | iter t l s =>
    rcases t with e | _ | _
    · exact ⟨_, .truth ..⟩
    · exact ⟨_, .empty ..⟩
    · have : (∃ ts : List Txt, l = ts.map .txt) ∨ ∃ (ts : List Txt) (e : Exc) (l' : List Item), l = ts.map .txt ++ .bad e :: l' := by
        clear f
        induction l with
        | nil => exact .inl ⟨[], rfl⟩
        | cons x l ih =>
          have h' : Item.bytes ∉ x :: l := h
          cases x with
          | bytes => simp at h'
          | bad e => exact .inr ⟨[], e, l, rfl⟩
          | txt t =>
            rcases ih (by intro hb; exact h' (by simp [show Item.bytes ∈ l from hb])) with ⟨ts, rfl⟩ | ⟨ts, e, l', rfl⟩
            · exact .inl ⟨t :: ts, rfl⟩
            · exact .inr ⟨t :: ts, e, l', rfl⟩
      rcases this with ⟨ts, rfl⟩ | ⟨ts, e, l', rfl⟩
      · cases s with
        | none => exact ⟨_, .all ts⟩
        | some e => exact ⟨_, .stop ts e⟩
      · exact ⟨_, .item ts e l' s⟩
theorem addTo_mem {A : Type} [DecidableEq A] (l s : List A) (x : A) : x ∈ l.foldl addTo s ↔ x ∈ s ∨ x ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]; unfold addTo
    by_cases h : a ∈ s
    · rw [if_pos h]; constructor
      · rintro (h | h) <;> simp [h]
      · rintro (g | g)
        · exact .inl g
        · rcases List.mem_cons.1 g with rfl | g
          · exact .inl h
          · exact .inr g
    · rw [if_neg h]; simp [or_assoc]
theorem addTo_nodup {A : Type} [DecidableEq A] (l s : List A) (h : s.Nodup) : (l.foldl addTo s).Nodup := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    rw [List.foldl_cons]; apply ih; unfold addTo
    by_cases g : a ∈ s
    · rw [if_pos g]; exact h
    · rw [if_neg g]; rw [List.nodup_append]; exact ⟨h, by simp, by rintro x hx y hy rfl; simp at hy; exact g (hy ▸ hx)⟩
theorem init_law : InitLaw ignoreInit := by
  intro m d
  refine ⟨fun e h => ?_, fun ms e h g => ?_, fun ms ds h g => ⟨⟨ms.foldl addTo [], ds, _⟩, ?_, fun x => ?_, addTo_nodup _ _ (by simp), rfl, rfl⟩⟩
  · unfold ignoreInit; rw [made_eq h]
  · unfold ignoreInit; rw [made_eq h]; dsimp only; rw [made_eq g]
  · unfold ignoreInit; rw [made_eq h]; dsimp only; rw [made_eq g]
  · simpa using addTo_mem ms [] x
/-- The directories first; not normalized; an iterator whose `bool()` is not asked; nothing known at first -/
def wIn1 (m d : Arg) : R Ignore := match contents PyLean.TextLibs.Path.normpathC d with | .error e => .error e | .ok _ => ignoreInit m d
def wIn2 (m d : Arg) : R Ignore := match ignoreInit m .none, contents id d with | .ok s, .ok d => .ok { s with dirs := d } | .error e, _ => .error e | _, .error e => .error e
def wIn3 (m d : Arg) : R Ignore := ignoreInit (match m with | .iter _ l s => .iter (.ok true) l s | m => m) d
def wIn4 (m d : Arg) : R Ignore := (ignoreInit m d).map fun s => { s with known := [] }
def wIn5 (m d : Arg) : R Ignore := match contents id m, ignoreInit .none d with | .ok l, .ok s => .ok { s with mods := l } | .error e, _ => .error e | _, .error e => .error e
theorem wIn1_no : ¬InitLaw wIn1 := fun h => absurd ((h (.iter (.error (.ext 1)) [] none) (.iter (.error (.ext 2)) [] none)).1 _ (.truth ..)) (by decide +kernel)
theorem wIn2_no : ¬InitLaw wIn2 := fun h => by
  obtain ⟨s, h1, _, _, h2, _⟩ := (h .none (.iter (.ok true) ([tx "a/"].map .txt) none)).2.2 _ _ .none (.all _)
  have : wIn2 .none (.iter (.ok true) ([tx "a/"].map .txt) none) = .ok ⟨[], [tx "a/"], [(tx "<string>", 1)]⟩ := by decide +kernel
  rw [this] at h1; cases h1; exact absurd h2 (by decide +kernel)
theorem wIn3_no : ¬InitLaw wIn3 := fun h => absurd ((h (.iter (.error (.ext 1)) [] none) .none).1 _ (.truth ..)) (by decide +kernel)
theorem wIn4_no : ¬InitLaw wIn4 := fun h => by
  obtain ⟨s, h1, _, _, _, h2⟩ := (h .none .none).2.2 _ _ .none .none
  cases h1; exact absurd h2 (by decide +kernel)
theorem wIn5_no : ¬InitLaw wIn5 := fun h => by
  obtain ⟨s, h1, _, h2, _⟩ := (h (.iter (.ok true) ([[1], [1]].map .txt) none) .none).2.2 _ _ (.all _) .none
  cases h1; exact absurd h2 (by decide +kernel)
end PyLean.CoreLibs.TraceMod
