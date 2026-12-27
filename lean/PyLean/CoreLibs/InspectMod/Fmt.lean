import PyLean.CoreLibs.InspectMod.ObjWrong
import PyLean.CoreLibs.InspectMod.Bind

/-! Lib/inspect.py, CPython 3.15.2: `formatannotation`, `formatannotationrelativeto`, `formatargvalues`, :1373-1419. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- What is returned: an object that was found, or a new str. -/
inductive Txt (U : Type) where
  | obj (o : U)
  | str (s : PStr)
  deriving DecidableEq
structure A (ω U : Type) extends I ω U where
  /-- `o == 'typing'`, `o in ('builtins', base)`, as conditions; `a + '.' + b`; `str(o)`; `\w` and the dot. -/
  isTyping : U → M ω U Bool
  isBase : U → U → M ω U Bool
  dotted : U → U → M ω U PStr
  str : U → M ω U PStr
  word : Nat → Bool

/-- `re.sub(r'[\w\.]+', repl, s)`: each longest run of such characters without `typing.` in front. -/
def noTyping (word : Nat → Bool) : Nat → PStr → PStr
  | 0, s => s
  | _, [] => []
  | n + 1, c :: s =>
    if word c then
      let run := (c :: s).takeWhile word
      (if (cs "typing.").isPrefixOf run then run.drop 7 else run) ++ noTyping word n ((c :: s).dropWhile word)
    else c :: noTyping word n s
section
variable {ω U β : Type} [DecidableEq U] (W : A ω U)
/-- `formatannotation`, :1373-1389. -/
def formatannotation (i : U × U × Bool) : M ω U (Txt U) := do
  let a := i.1
  if ← (if ¬ i.2.2 then W.isinst a .str else pure false) then pure (.obj a)
  else if ← W.isTyping (← getD W.toI a "__module__" W.none) then do let r ← W.repr a; pure (.str (noTyping W.word r.length r))
  else if ← W.isinst a .genericAlias then do pure (.str (← W.str a))
  else if ← W.isinst a .type then
    if ← W.isBase (← W.get a "__module__") i.2.1 then do pure (.obj (← W.get a "__qualname__"))
    else do
      let m ← W.get a "__module__"
      let q ← W.get a "__qualname__"
      pure (.str (← W.dotted m q))
  else if ← W.isinst a .forwardRef then do pure (.obj (← W.get a "__forward_arg__"))
  else do pure (.str (← W.repr a))
/-- `formatannotationrelativeto`, :1391-1395: a function of the annotation. -/
def relativeTo (o : U) : M ω U (U → M ω U (Txt U)) := do
  let m ← getD W.toI o "__module__" W.none
  pure fun a => formatannotation W (a, m, true)
/-- The callbacks of `formatargvalues` and `locals[name]`. -/
structure FA (ω U : Type) where
  arg : U → M ω U PStr
  varargs : U → M ω U PStr
  varkw : U → M ω U PStr
  value : U → M ω U PStr
  item : U → M ω U U
def convert (f : FA ω U) (g : U → M ω U PStr) (n : U) : M ω U PStr := do
  let a ← g n
  let b ← f.value (← f.item n)
  pure (a ++ b)
def convAll (f : FA ω U) : List U → List PStr → M ω U (List PStr)
  | [], acc => pure acc
  | n :: l, acc => do convAll f l (acc ++ [← convert f f.arg n])
/-- `formatargvalues`, :1398-1419. -/
def formatargvalues (f : FA ω U) (i : List U × U × U) : M ω U PStr := do
  let l ← convAll f i.1 []
  let l ← (do if ← W.truth i.2.1 then pure (l ++ [← convert f f.varargs i.2.1]) else pure l : M ω U (List PStr))
  let l ← (do if ← W.truth i.2.2 then pure (l ++ [← convert f f.varkw i.2.2]) else pure l : M ω U (List PStr))
  pure (cs "(" ++ join (cs ", ") l ++ cs ")")

/-! ### The outcomes -/

/-- `typing.` goes wherever it stands at the start of a word; the first argument says whether a word can start here. -/
def dropTyping (word : Nat → Bool) : Bool → PStr → PStr
  | _, [] => []
  | true, c :: s => if (cs "typing.").isPrefixOf (c :: s) then dropAt 6 s else c :: dropTyping word (!word c) s
  | false, c :: s => c :: dropTyping word (!word c) s
where dropAt : Nat → PStr → PStr
  | 0, s => dropTyping word false s
  | _, [] => []
  | n + 1, _ :: s => dropAt n s
/-- A str as it is, with `quote_annotation_strings=False`; a class of typing by its repr, without `typing.` in front of its words; a generic alias by its str; a class by its qualified name, with its module in front unless that is builtins or the base; a forward reference by its text; else the repr. -/
def AnnotIs (i : U × U × Bool) (s : ω) (R : Out (Exc U) ω β) (k : Txt U → ω → Prop) : Prop :=
  let a := i.1
  let rest (s : ω) : Prop := Get W.toI R a "__module__" W.none (fun m s => Then (W.isTyping m s) R fun b s => if b then Then (W.repr a s) R fun r s => k (.str (dropTyping W.word true r)) s else
    Inst W.toI R a .genericAlias (fun b s => if b then Then (W.str a s) R fun r s => k (.str r) s else
    Inst W.toI R a .type (fun b s => if b then Then (W.get a "__module__" s) R fun m s => Then (W.isBase m i.2.1 s) R fun b s => if b then Then (W.get a "__qualname__" s) R fun q s => k (.obj q) s
        else Then (W.get a "__module__" s) R fun m s => Then (W.get a "__qualname__" s) R fun q s => Then (W.dotted m q s) R fun r s => k (.str r) s else
    Inst W.toI R a .forwardRef (fun b s => if b then Then (W.get a "__forward_arg__" s) R fun q s => k (.obj q) s else Then (W.repr a s) R fun r s => k (.str r) s) s) s) s) s
  if i.2.2 then rest s else Inst W.toI R a .str (fun b s => if b then k (.obj a) s else rest s) s
def RelativeIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : (U → M ω U (Txt U)) → ω → Prop) : Prop := Get W.toI R o "__module__" W.none (fun m s => k (fun a => formatannotation W (a, m, true)) s) s
/-- The text of a name, and then that of its value. -/
def Conv (f : FA ω U) (R : Out (Exc U) ω β) (g : U → M ω U PStr) (n : U) (k : PStr → ω → Prop) (s : ω) : Prop := Then (g n s) R fun a s => Then (f.item n s) R fun v s => Then (f.value v s) R fun b s => k (a ++ b) s
def Convs (f : FA ω U) (R : Out (Exc U) ω β) (k : List PStr → ω → Prop) : List U → ω → Prop
  | [], s => k [] s
  | n :: l, s => Conv f R f.arg n (fun t s => Convs f R (fun r s => k (t :: r) s) l s) s
def Extra (f : FA ω U) (R : Out (Exc U) ω β) (g : U → M ω U PStr) (n : U) (k : List PStr → ω → Prop) (s : ω) : Prop := Then (W.truth n s) R fun b s => if b then Conv f R g n (fun t s => k [t] s) s else k [] s
/-- All names with their values, then `*args` and `**kwargs` if they are true, with commas between them, in parentheses. -/
def ArgvaluesIs (f : FA ω U) (i : List U × U × U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop :=
  Convs f R (fun l s => Extra W f R f.varargs i.2.1 (fun a s => Extra W f R f.varkw i.2.2 (fun b s => k (cs "(" ++ join (cs ", ") (l ++ a ++ b) ++ cs ")") s) s) s) i.1 s
section
variable (word : Nat → Bool) (hw : ∀ c ∈ cs "typing.", word c = true)
include hw
theorem not_word {c : Nat} {t : PStr} (h : word c = false) : ¬ (cs "typing.").isPrefixOf (c :: t) = true := fun e => by
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.1 e
  have : c = 116 := by have := congrArg List.head? hu; simp [cs] at this; exact this.symm
  rw [this, hw 116 (by decide)] at h; simp at h
theorem drop_run : ∀ (r t : PStr), (∀ c ∈ r, word c = true) → (∀ c, t.head? = some c → word c = false) → dropTyping word false (r ++ t) = r ++ dropTyping word true t
  | [], [], _, _ => by simp [dropTyping]
  | [], c :: t, _, h => by
    have h1 := not_word word hw (t := t) (h c rfl)
    simp only [List.nil_append]; unfold dropTyping; rw [if_neg h1]
  | c :: r, t, h, h' => by
    have e : dropTyping word false (c :: (r ++ t)) = c :: dropTyping word (!word c) (r ++ t) := by conv => lhs; unfold dropTyping
    rw [List.cons_append, e, h c (by simp), Bool.not_true, drop_run r t (fun x hx => h x (List.mem_cons_of_mem _ hx)) h']; rfl
omit hw in
theorem dropAt_eq : ∀ (n : Nat) (s : PStr), dropTyping.dropAt word n s = dropTyping word false (s.drop n)
  | 0, s => by unfold dropTyping.dropAt; rfl
  | n + 1, [] => by simp [dropTyping.dropAt, dropTyping]
  | n + 1, c :: s => by unfold dropTyping.dropAt; exact dropAt_eq n s
omit hw in
theorem prefix_take : ∀ (p l : PStr), (∀ c ∈ p, word c = true) → p <+: l → p <+: l.takeWhile word
  | [], l, _, _ => List.nil_prefix
  | c :: p, [], _, h => by simp at h
  | c :: p, d :: l, h, h' => by
    obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.1 h'
    rw [List.takeWhile_cons, h c (by simp)]
    exact List.cons_prefix_cons.2 ⟨rfl, prefix_take p l (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2⟩
theorem noTyping_eq : ∀ (n : Nat) (s : PStr), s.length ≤ n → noTyping word n s = dropTyping word true s
  | 0, s, h => by have : s = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [noTyping, dropTyping]
  | n + 1, [], _ => by simp [noTyping, dropTyping]
  | n + 1, c :: s, h => by
    have hl : s.length ≤ n := by simpa using h
    have e : dropTyping word true (c :: s) = if (cs "typing.").isPrefixOf (c :: s) then dropTyping.dropAt word 6 s else c :: dropTyping word (!word c) s := by conv => lhs; unfold dropTyping
    rw [e]
    unfold noTyping
    by_cases hc : word c = true
    · rw [if_pos hc]
      dsimp only
      have sp : (c :: s).takeWhile word ++ (c :: s).dropWhile word = c :: s := List.takeWhile_append_dropWhile
      have hd : ∀ x, ((c :: s).dropWhile word).head? = some x → word x = false := fun x hx => by
        have := List.head?_dropWhile_not word (c :: s); rw [hx] at this; simpa using this
      have dl : ((c :: s).dropWhile word).length ≤ n := by
        rw [List.dropWhile_cons, hc]; exact Nat.le_trans (List.dropWhile_sublist _).length_le hl
      have all : ∀ x ∈ (c :: s).takeWhile word, word x = true := fun x hx => take_all x _ hx
      rw [noTyping_eq n _ dl]
      by_cases hp : (cs "typing.").isPrefixOf (c :: s) = true
      · have hp' := prefix_take word _ _ hw (List.isPrefixOf_iff_prefix.1 hp)
        rw [if_pos hp, if_pos (List.isPrefixOf_iff_prefix.2 hp'), dropAt_eq, ← drop_run word hw _ _ (fun x hx => all x (List.mem_of_mem_drop hx)) hd]
        congr 1
        obtain ⟨u, hu⟩ := hp'
        have e7 : s.drop 6 = (c :: s).drop 7 := rfl
        have g : ∀ a b : PStr, cs "typing." ++ u = a → a.drop 7 ++ b = (a ++ b).drop 7 := fun a b h => by rw [← h]; simp [cs]
        rw [e7]; exact (g _ _ hu).trans (congrArg (List.drop 7) sp)
      · have hp' : ¬ (cs "typing.").isPrefixOf ((c :: s).takeWhile word) = true := fun h => hp (List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 h).trans (List.takeWhile_prefix _)))
        rw [if_neg hp, if_neg hp', hc, Bool.not_true, ← drop_run word hw _ _ all hd, sp]
        have e2 : dropTyping word false (c :: s) = c :: dropTyping word (!word c) s := by conv => lhs; unfold dropTyping
        rw [e2, hc, Bool.not_true]
    · have hc' : word c = false := by simpa using hc
      rw [if_neg hc, if_neg (not_word word hw hc'), hc', Bool.not_false, noTyping_eq n s hl]
where take_all : ∀ (x : Nat) (l : PStr), x ∈ l.takeWhile word → word x = true
  | x, [], h => by simp at h
  | x, a :: l, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact take_all x l h
    · simp at h
end
theorem annot_iff (hw : ∀ c ∈ cs "typing.", W.word c = true) (i : U × U × Bool) (s : ω) (R : Out (Exc U) ω β) (k : Txt U → ω → Prop) : AnnotIs W i s R k ↔ Then (formatannotation W i s) R k := by
  unfold AnnotIs formatannotation Inst
  have e : ∀ r : PStr, dropTyping W.word true r = noTyping W.word r.length r := fun r => (noTyping_eq W.word hw _ r (Nat.le_refl _)).symm
  rcases i with ⟨a, b, q⟩
  cases q
  · simp only [Bool.false_eq_true, not_false_eq_true, if_true, if_false, then_bind, then_ite, then_pure, getD_iff, e]
  · simp only [not_true_eq_false, if_true, if_false, then_bind, then_ite, then_pure, getD_iff, e, Bool.false_eq_true]
theorem relativeE : Only (RelativeIs W) (relativeTo W) := only fun o s R k => by unfold RelativeIs relativeTo; simp only [then_bind, getD_iff, then_pure]
theorem conv_iff (f : FA ω U) (R : Out (Exc U) ω β) (g : U → M ω U PStr) (n : U) (k : PStr → ω → Prop) (s : ω) : Then (convert f g n s) R k ↔ Conv f R g n k s := by unfold convert Conv; simp only [then_bind, then_pure]
theorem convs_iff (f : FA ω U) (R : Out (Exc U) ω β) : ∀ (l : List U) (acc : List PStr) (k : List PStr → ω → Prop) (s : ω), Then (convAll f l acc s) R k ↔ Convs f R (fun r s => k (acc ++ r) s) l s
  | [], acc, k, s => by unfold convAll Convs; rw [then_pure, List.append_nil]
  | n :: l, acc, k, s => by
    unfold convAll Convs; rw [then_bind, conv_iff]
    have : (fun t s => Then (convAll f l (acc ++ [t]) s) R k) = fun t s => Convs f R (fun r s => k (acc ++ t :: r) s) l s := by
      funext t s; rw [convs_iff f R l]; simp only [List.append_assoc, List.singleton_append]
    rw [this]
theorem argvaluesE (f : FA ω U) : Only (ArgvaluesIs W f) (formatargvalues W f) := only fun i s R k => by
  unfold ArgvaluesIs formatargvalues Extra
  simp only [then_bind, then_ite, then_pure, convs_iff, conv_iff, List.nil_append, List.append_nil]
end
end PyLean.CoreLibs.InspectMod
