import PyLean.TextLibs.Tb.FramesSpec

/-!
Two laws of `StackSummary`: what `format` writes for frames that repeat, and which frames are kept for a limit. The second is false for the limit that the
interpreter uses when it prints an exception that nobody caught.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O : Type}

/-! ### Repeated lines -/

/-- The frames cut into runs: in each all frames have the same file, line and name, and the next run has others. -/
inductive Runs {κ : Type} (key : O → κ) : List O → List (List O) → Prop
  | nil : Runs key [] []
  | cons (f : O) (g : List O) {r : List O} {gs : List (List O)} : (∀ x ∈ g, key x = key f) → (∀ x, r.head? = some x → key x ≠ key f) → Runs key r gs →
      Runs key (f :: g ++ r) ((f :: g) :: gs)
theorem runs_exist {κ : Type} [DecidableEq κ] (key : O → κ) : ∀ fs, ∃ gs, Runs key fs gs
  | [] => ⟨[], .nil⟩
  | f :: fs => by
    obtain ⟨gs, h⟩ := runs_exist key fs
    cases h with
    | nil => exact ⟨[[f]], .cons f [] (fun _ h => by cases h) (fun _ h => by cases h) .nil⟩
    | @cons f' g r gs h1 h2 h3 =>
      by_cases hk : key f' = key f
      · refine ⟨(f :: f' :: g) :: gs, .cons f (f' :: g) (fun x hx => ?_) (fun x hx => hk ▸ h2 x hx) h3⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hk
        · exact (h1 x hx).trans hk
      · exact ⟨[f] :: (f' :: g) :: gs, .cons f [] (fun _ h => by cases h) (fun x hx => by cases hx; exact hk) (.cons f' g h1 h2 h3)⟩

/-- Frames whose attributes and texts are what they are: reading one changes nothing, no attribute is None, `!=` says whether two are different objects or equal
ones, and the iterator of the stack gives one frame after the other. `σ i` is the state after `i` of them. -/
structure Still (W : World U O) (stk colorize it : O) (frames : List O) (σ : Nat → U) (file line name text : O → O) : Prop where
  iter : W.call "iter(_)" [stk] (σ 0) = (.ok it, σ 0)
  next : ∀ i, i < frames.length → W.next it (σ i) = (.ok frames[i]?, σ (i + 1))
  stop : W.next it (σ frames.length) = (.ok none, σ frames.length)
  file_ : ∀ f i, W.attr "filename" f (σ i) = (.ok (file f), σ i)
  line_ : ∀ f i, W.attr "lineno" f (σ i) = (.ok (line f), σ i)
  name_ : ∀ f i, W.attr "name" f (σ i) = (.ok (name f), σ i)
  text_ : ∀ f i, W.call "_.format_frame_summary(_, colorize=_)" [stk, f, colorize] (σ i) = (.ok (text f), σ i)
  ne : ∀ a b i, W.test "_ != _" [a, b] (σ i) = (.ok (!W.same a b), σ i)
  some_ : ∀ f, W.isNone (file f) = false ∧ W.isNone (line f) = false ∧ W.isNone (name f) = false ∧ W.isNone (text f) = false
  none_ : W.isNone W.none = true

variable {W : World U O} {stk colorize it : O} {frames : List O} {σ : Nat → U} {file line name text : O → O}

/-- What the loop still writes, after `c` frames in a row with the key `k`. -/
def rest [DecidableEq O] (W : World U O) (file line name text : O → O) (k : O × O × O) (c : Nat) : List O → List O
  | [] => if c > 3 then [W.str (repeated c)] else []
  | f :: r => if (file f, line f, name f) = k then (if c < 3 then [text f] else []) ++ rest W file line name text k (c + 1) r
    else (if c > 3 then [W.str (repeated c)] else []) ++ text f :: rest W file line name text (file f, line f, name f) 1 r

theorem changed_still (h : Still W stk colorize it frames σ file line name text) (l f : O) (hl : W.isNone l = false) (n : String) (v : O → O) (i : Nat)
    (hv : ∀ f i, W.attr n f (σ i) = (.ok (v f), σ i)) : changed W l n f (σ i) = (.ok (!W.same l (v f)), σ i) := by
  unfold changed; simp only [hl, Bool.false_eq_true, if_false, bind_run, hv, h.ne]
theorem same_dec [DecidableEq O] (W : World U O) (a b : O) : W.same a b = decide (a = b) := by
  by_cases h : a = b
  · simp only [h, decide_true]; exact (W.same_eq b b).2 rfl
  · simp only [h, decide_false]; exact Bool.eq_false_iff.2 fun e => h ((W.same_eq a b).1 e)
/-- A pass with a last frame. -/
theorem step_still [DecidableEq O] (h : Still W stk colorize it frames σ file line name text) (b : Loop O) (k : O × O × O) (hb : (b.file, b.line, b.name) = k)
    (hk : W.isNone k.1 = false ∧ W.isNone k.2.1 = false ∧ W.isNone k.2.2 = false) (f : O) (i : Nat) :
    formatStep W stk colorize b f (σ i) = (.ok (if (file f, line f, name f) = k then { b with count := b.count + 1, out := if b.count + 1 > cutoff then b.out else b.out ++ [text f] }
      else ⟨(if b.count > cutoff then b.out ++ [W.str (repeated b.count)] else b.out) ++ [text f], file f, line f, name f, 1⟩), σ i) := by
  subst hb
  obtain ⟨h1, h2, h3⟩ := hk
  dsimp only at h1 h2 h3
  unfold formatStep
  simp only [bind_run, h.text_, (h.some_ f).2.2.2, Bool.false_eq_true, if_false, changed_still h _ f h1 "filename" file i h.file_, same_dec]
  by_cases e1 : b.file = file f
  · simp only [e1, decide_true, Bool.not_true, Bool.false_eq_true, if_false, bind_run, changed_still h _ f h2 "lineno" line i h.line_, same_dec]
    by_cases e2 : b.line = line f
    · simp only [e2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, bind_run, changed_still h _ f h3 "name" name i h.name_, same_dec]
      by_cases e3 : b.name = name f
      · simp [e1, e2, e3, bind_run, pure_run, cutoff]
      · have : ¬name f = b.name := fun e => e3 e.symm
        simp [e3, this, bind_run, pure_run, h.file_, h.line_, h.name_, cutoff]
    · have : ¬line f = b.line := fun e => e2 e.symm
      simp [e2, this, bind_run, pure_run, h.file_, h.line_, h.name_, cutoff]
  · have : ¬file f = b.file := fun e => e1 e.symm
    simp [e1, this, bind_run, pure_run, h.file_, h.line_, h.name_, cutoff]
theorem loop_still [DecidableEq O] (h : Still W stk colorize it frames σ file line name text) : ∀ (r : List O) (i n : Nat) (b : Loop O) (k : O × O × O),
    (b.file, b.line, b.name) = k → (W.isNone k.1 = false ∧ W.isNone k.2.1 = false ∧ W.isNone k.2.2 = false) → frames.drop i = r → i ≤ frames.length → r.length < n →
    ∃ b', forX W (formatStep W stk colorize) it n b (σ i) = (.ok b', σ frames.length) ∧
      (if b'.count > cutoff then b'.out ++ [W.str (repeated b'.count)] else b'.out) = b.out ++ rest W file line name text k b.count r
  | [], i, n + 1, b, k, _, _, hr, hi, _ => by
    have : i = frames.length := by have := congrArg List.length hr; simp at this; omega
    subst this
    refine ⟨b, by simp only [forX, bind_run, h.stop, pure_run], ?_⟩
    unfold rest cutoff; split <;> simp
  | f :: r, i, n + 1, b, k, hb, hk, hr, hi, hn => by
    have hl : i < frames.length := by have := congrArg List.length hr; simp at this; omega
    have hf : frames[i]? = some f := by have := congrArg List.head? hr; rwa [List.head?_drop] at this
    have hr' : frames.drop (i + 1) = r := by have := congrArg List.tail hr; rwa [List.tail_drop] at this
    simp only [List.length_cons] at hn
    simp only [forX, bind_run, h.next i hl, hf, step_still h b k hb hk f (i + 1)]
    by_cases e : (file f, line f, name f) = k
    · simp only [e, if_true]
      obtain ⟨b', h1, h2⟩ := loop_still h r (i + 1) n { b with count := b.count + 1, out := if b.count + 1 > cutoff then b.out else b.out ++ [text f] } k hb hk hr' hl (by omega)
      refine ⟨b', h1, h2.trans ?_⟩
      simp only [rest, e, if_true]
      by_cases c : b.count < 3
      · have : ¬b.count + 1 > cutoff := by unfold cutoff; omega
        simp [c, this]
      · have : b.count + 1 > cutoff := by unfold cutoff; omega
        simp [c, this]
    · simp only [e, if_false]
      have hs := h.some_ f
      obtain ⟨b', h1, h2⟩ := loop_still h r (i + 1) n ⟨(if b.count > cutoff then b.out ++ [W.str (repeated b.count)] else b.out) ++ [text f], file f, line f, name f, 1⟩ (file f, line f, name f) rfl
        ⟨hs.1, hs.2.1, hs.2.2.1⟩ hr' hl (by omega)
      refine ⟨b', h1, h2.trans ?_⟩
      simp only [rest, e, if_false]
      unfold cutoff; split <;> simp
/-- What is written for a run: its first three texts, and a line with the number of the others if there are others. -/
def shown (W : World U O) (text : O → O) (g : List O) : List O := (g.take 3).map text ++ if g.length > 3 then [W.str (repeated g.length)] else []
theorem rest_run [DecidableEq O] (k : O × O × O) (r : List O) : ∀ (g : List O) (c : Nat), (∀ x ∈ g, (file x, line x, name x) = k) →
    rest W file line name text k c (g ++ r) = (g.take (3 - c)).map text ++ rest W file line name text k (c + g.length) r
  | [], c, _ => by simp
  | f :: g, c, h => by
    have h1 := h f (List.mem_cons_self ..)
    have h2 := rest_run k r g (c + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, rest, h1, if_true, h2, List.length_cons]
    have e : c + 1 + g.length = c + (g.length + 1) := by omega
    rw [e]
    by_cases hc : c < 3
    · have : 3 - c = (3 - (c + 1)) + 1 := by omega
      rw [this]; simp [hc]
    · have h3 : 3 - c = 0 := by omega
      have h4 : 3 - (c + 1) = 0 := by omega
      simp [hc, h3, h4]
theorem rest_runs [DecidableEq O] {fs : List O} {gs : List (List O)} (h : Runs (fun f => (file f, line f, name f)) fs gs) : ∀ (k : O × O × O) (c : Nat),
    (∀ x, fs.head? = some x → (file x, line x, name x) ≠ k) → rest W file line name text k c fs = (if c > 3 then [W.str (repeated c)] else []) ++ gs.flatMap (shown W text) := by
  induction h with
  | nil => intro k c _; simp [rest]
  | @cons f g r gs h1 h2 _ ih =>
    intro k c hk
    have hf := hk f rfl
    simp only [List.cons_append, rest, hf, if_false]
    rw [rest_run _ r g 1 h1, ih _ _ h2]
    simp only [List.flatMap_cons, shown, List.length_cons, List.take_succ_cons, List.map_cons, Nat.add_comm 1 g.length]
    simp

/-- For frames whose attributes do not change and are not None, `format()` gives, for each run of frames with the same file, line and name, the texts of the
first three, and, for `n > 3` frames, one line that says that the last was repeated `n - 3` more times. -/
def RepeatLaw : Prop := ∀ (U O : Type) (W : World U O) (stk it : O) (colorize : Opt O) (frames : List O) (σ : Nat → U) (file line name text : O → O) (gs : List (List O)),
  Still W stk (colorize.getD (W.bool false)) it frames σ file line name text → Runs (fun f => (file f, line f, name f)) frames gs → ∀ n, frames.length < n →
    stackFormat W n stk colorize (σ 0) = (.ok (W.lst (gs.flatMap (shown W text))), σ frames.length)
theorem repeatLaw_proven : RepeatLaw := by
  classical
  intro U O W stk it colorize frames σ file line name text gs h hg n hn
  unfold stackFormat
  simp only [bind_run, h.iter]
  cases n with
  | zero => omega
  | succ n =>
  cases hf : frames with
  | nil =>
    subst hf; cases hg
    have := h.stop
    simp only [List.length_nil] at this
    simp [forX, bind_run, this, pure_run, cutoff]
  | cons f r =>
    have h0 := h.next 0 (by rw [hf]; exact Nat.succ_pos _)
    have h1 : frames[0]? = some f := by rw [hf]; rfl
    simp only [forX, bind_run, h0, h1]
    have hs := h.some_ f
    have hp : formatStep W stk (colorize.getD (W.bool false)) ⟨[], W.none, W.none, W.none, 0⟩ f (σ 1) = (.ok ⟨[text f], file f, line f, name f, 1⟩, σ 1) := by
      unfold formatStep changed
      simp [bind_run, h.text_, hs.2.2.2, h.none_, pure_run, h.file_, h.line_, h.name_, cutoff]
    simp only [Nat.zero_add, hp]
    obtain ⟨b', h2, h3⟩ := loop_still h r 1 n ⟨[text f], file f, line f, name f, 1⟩ (file f, line f, name f) rfl ⟨hs.1, hs.2.1, hs.2.2.1⟩ (by rw [hf]; rfl)
      (by rw [hf]; exact Nat.succ_le_succ (Nat.zero_le _)) (by rw [hf] at hn; simp at hn; omega)
    simp only [h2, pure_run, h3, ← hf]
    have := rest_runs (W := W) (text := text) hg (W.none, W.none, W.none) 0 fun x hx he => by
      have := (h.some_ x).1; rw [show file x = W.none from congrArg Prod.fst he, h.none_] at this; cases this
    rw [hf] at this
    have hne : ¬(file f, line f, name f) = (W.none, W.none, W.none) := fun he => by
      rw [show file f = W.none from congrArg Prod.fst he, h.none_] at hs; cases hs.1
    simp only [rest, hne, if_false] at this
    simp at this
    simp [this]

/-! ### Which frames a limit keeps -/

/-- Ints, the frames that are to come or a tuple of them, None, and the constant for the interpreter. -/
inductive Lim (α : Type) where
  | none
  | int (n : Int)
  | frames (l : List α)
  | builtin
/-- `l[i:]` -/
def sliceFrom {α : Type} (l : List α) (i : Int) : List α := if 0 ≤ i then l.drop i.toNat else l.drop (l.length - (-i).toNat)
/-- The world of these objects, with `sys.tracebacklimit`, None if it is not there. -/
noncomputable def limW (α : Type) (tb : Option Int) : World Unit (Lim α) where
  none := .none
  bool _ := .none
  int := .int
  str _ := .none
  tup _ := .none
  lst _ := .none
  typ _ := .none
  sentinel := .none
  builtinLimit := .builtin
  notImplemented := .none
  isNone v := match v with | .none => true | _ => false
  same a b := by classical exact decide (a = b)
  same_eq a b := by simp
  attr _ _ := pure .none
  setattr _ _ _ := pure ()
  call n a := match n, a with
    | "getattr(sys, 'tracebacklimit', None)", [] => pure (match tb with | some t => .int t | none => .none)
    | "tuple(_)", [.frames l] => pure (.frames l)
    | "len(_)", [.frames l] => pure (.int l.length)
    | "_ - _", [.int a, .int b] => pure (.int (a - b))
    | "-_", [.int a] => pure (.int (-a))
    | "_[_:]", [.frames l, .int i] => pure (.frames (sliceFrom l i))
    | "itertools.islice(_, _)", [.frames l, .int i] => pure (.frames (l.take i.toNat))
    | "collections.deque(_, maxlen=_)", [.frames l, .int i] => pure (.frames (l.drop (l.length - i.toNat)))
    | _, _ => pure .none
  num _ _ := pure 0
  test n a := match n, a with
    | "_ < _", [.int a, .int b] => pure (decide (a < b))
    | "_ >= _", [.int a, .int b] => pure (decide (a ≥ b))
    | _, _ => pure false
  truth _ := pure false
  text _ := pure []
  next _ := pure none
  pair _ := pure (.none, .none)
  triple _ := pure (.none, .none, .none)
  quad _ := pure (.none, .none, .none, .none)
  isExc _ _ := false
/-- The frames over which the loop of `_extract_from_extended_frame_gen` runs. -/
noncomputable def kept {α : Type} (tb : Option Int) (limit : Lim α) (l : List α) : Lim α := match (do
    let lim ← limitOf (limW α tb) limit
    cut (limW α tb) ((limW α tb).same limit .builtin) lim (.frames l) : M Unit (Lim α)) () with
  | (.ok r, _) => r
  | _ => .none

/-- For a limit that is an int: the first `n` frames, or for `n < 0` the last `-n`. For None: the first `sys.tracebacklimit`, no frames if that is negative, and
all if there is none. -/
def LimitLaw : Prop := ∀ (α : Type) (l : List α), (∀ tb (n : Int), kept tb (.int n) l = .frames (if 0 ≤ n then l.take n.toNat else l.drop (l.length - (-n).toNat))) ∧
  kept none .none l = .frames l ∧ ∀ t : Int, kept (some t) .none l = .frames (l.take t.toNat)
theorem pure_bind_ {U α β : Type} (a : α) (f : α → M U β) : (pure a >>= f) = f a := rfl
theorem limitLaw_proven : LimitLaw := by
  intro α l
  refine ⟨fun tb n => ?_, ?_, fun t => ?_⟩
  · have hs : (limW α tb).same (.int n) .builtin = false := by simp [limW]
    have hs' : (limW α tb).same (.int n) (limW α tb).builtinLimit = false := hs
    unfold kept limitOf cut
    simp only [hs, hs', limW, Bool.or_false, Bool.false_eq_true, if_false, pure_bind_]
    by_cases h : n ≥ 0
    · have h' : 0 ≤ n := h
      simp [h', pure_bind_, pure_run]
    · have h' : ¬0 ≤ n := h
      simp [h', pure_bind_, pure_run]
  · unfold kept limitOf cut
    simp [limW, pure_bind_, pure_run]
  · have hs : (limW α (some t)).same .none .builtin = false := by simp [limW]
    unfold kept limitOf cut
    simp only [hs, limW, Bool.true_or, Bool.false_eq_true, if_false, if_true, pure_bind_]
    by_cases h : t < 0
    · have : t.toNat = 0 := by omega
      simp [h, this, pure_bind_, pure_run]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, pure_bind_]
      have : t ≥ 0 := by omega
      simp [this, pure_run]
/-- What the interpreter shows of an exception that nobody caught: the last `sys.tracebacklimit` frames, or all if there are not more. -/
def BuiltinLimit : Prop := ∀ (α : Type) (l : List α) (t : Nat), kept (some t) .builtin l = .frames (l.drop (l.length - t))
/-- What it is: with more frames than the limit the last ones as promised; with fewer, but more than half of it, only the last `t - n` of the `n` frames. -/
theorem builtin_is (α : Type) (l : List α) (t : Nat) : kept (some t) .builtin l =
    .frames (if t ≤ l.length then l.drop (l.length - t) else l.drop (l.length - (t - l.length))) := by
  have hs : (limW α (some (t : Int))).same .builtin .builtin = true := by simp [limW]
  have hs' : (limW α (some (t : Int))).same .builtin (limW α (some (t : Int))).builtinLimit = true := hs
  have ht : ¬(t : Int) < 0 := by omega
  unfold kept limitOf cut
  simp only [hs, hs']
  simp only [limW, Bool.or_true, Bool.false_eq_true, if_false, if_true, pure_bind_, ht, decide_false]
  unfold sliceFrom
  by_cases h : t ≤ l.length
  · have h' : (0 : Int) ≤ l.length - t := by omega
    simp only [h, h', if_true]
    have : ((l.length : Int) - t).toNat = l.length - t := by omega
    rw [this]; rfl
  · have h' : ¬(0 : Int) ≤ l.length - t := by omega
    simp only [h, h', if_false]
    have : (-((l.length : Int) - t)).toNat = t - l.length := by omega
    rw [this]; rfl
theorem builtinLimit_refuted : ¬BuiltinLimit := by
  intro h
  have h1 := h Nat [1, 2, 3, 4] 5
  rw [builtin_is] at h1
  simp at h1
end
end PyLean.TextLibs.Tb
