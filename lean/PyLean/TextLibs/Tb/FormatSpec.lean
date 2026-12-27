import PyLean.TextLibs.Tb.Format

/-! What the bodies of Format.lean do, on every path. Each statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β γ : Type} (W : World U O)

/-- `step` for each item of a list in turn. -/
def Every (step : β → γ → U → (β → U → Prop) → Prop) : List γ → β → U → (β → U → Prop) → Prop
  | [], b, s, k => k b s
  | x :: r, b, s, k => step b x s fun b s => Every step r b s k
theorem every_iff (R : Res U α) {step : β → γ → U → (β → U → Prop) → Prop} {body : β → γ → M U β} (h : ∀ b x s k, step b x s k ↔ Then (body b x s) R k) :
    ∀ l b s k, Every step l b s k ↔ Then (eachX body l b s) R k
  | [], b, s, k => by unfold Every eachX; exact (then_pure _ _ _ _).symm
  | x :: r, b, s, k => by
    unfold Every eachX; rw [then_bind, h]; exact then_congr fun b s => every_iff R h r b s k
/-- Every value that the generator `o` gives is given on. -/
def GiveAll (n : Nat) (yld : O → M U Unit) (R : Res U α) (o : O) (s : U) (k : U → Prop) : Prop := Each W n R o (fun _ x s k => Then (yld x s) R k) () s fun _ s => k s
theorem giveAll_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (o : O) (s : U) (k : U → Prop) : GiveAll W n yld R o s k ↔ Then (yieldFrom W n yld o s) R fun _ s => k s := by
  unfold GiveAll yieldFrom; rw [each_iff W n R o (fun _ x s k => Iff.rfl), then_bind]
/-- A list is made of what `f` gives for each item first, and then its items are given. -/
def GiveMade (n : Nat) (yld : O → M U Unit) (R : Res U α) (o : O) (f : O → U → (O → U → Prop) → Prop) (s : U) (k : U → Prop) : Prop :=
  Each W n R o (fun l x s k => f x s fun y s => k (l ++ [y]) s) [] s fun l s => Every (fun _ x s k => Then (yld x s) R k) l () s fun _ s => k s
theorem giveMade_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (o : O) {f : O → U → (O → U → Prop) → Prop} {g : O → M U O} (h : ∀ x s k, f x s k ↔ Then (g x s) R k) (s : U) (k : U → Prop) :
    GiveMade W n yld R o f s k ↔ Then (mapX W n o g s) R fun l s => Then (yieldAll yld l s) R fun _ s => k s := by
  unfold GiveMade mapX yieldAll
  rw [each_iff W n R o (body := fun l x => do return l ++ [← g x]) (fun l x s k => by steps [h]), then_bind]
  exact then_congr fun it s => then_congr fun l s => every_iff R (fun _ x s k => Iff.rfl) l () s _

/-! ### `format_exception_only` -/

/-- The notes: each item of a sequence that is no str or bytes, by `str`, or the object itself, by `repr`; None has none. -/
def NotesThen (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk ind theme : O) (s : U) (k : U → Prop) : Prop :=
  let notes (s : U) (k : O → U → Prop) : Prop := Then (W.attr "__notes__" stk s) R k
  let note (t : O) (s : U) (k : U → Prop) : Prop := Then (W.call "_format_note(_, _, _)" [t, ind, theme] s) R fun g s => GiveAll W n yld R g s k
  let one (s : U) : Prop := notes s fun x s => if W.isNone x = true then k s else
    notes s fun x s => Then (W.call "_safe_string(_, _, func=repr)" [x, W.str (cs "__notes__")] s) R fun t s => note t s k
  notes s fun x s => Then (W.test "isinstance(_, collections.abc.Sequence)" [x] s) R fun q s => if q = false then one s else
    notes s fun x s => Then (W.test "isinstance(_, (str, bytes))" [x] s) R fun t s => if t = true then one s else
      notes s fun x s => Each W n R x (fun _ x s k => Then (W.call "_safe_string(_, _)" [x, W.str (cs "note")] s) R fun t s => note t s (k ())) () s fun _ s => k s
/-- What each of the nested exceptions gives, one step deeper, if they are asked for. -/
def NestedThen (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk group colorize : O) (depth : Nat) (s : U) (k : U → Prop) : Prop :=
  Then (W.attr "exceptions" stk s) R fun l s => Then (W.truth l s) R fun t s => if t = false then k s else Then (W.truth group s) R fun g s => if g = false then k s else
    Then (W.attr "exceptions" stk s) R fun l s => Each W n R l (fun _ x s k =>
      Then (W.call "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [x, group, W.int (depth + 1), colorize] s) R fun g s => GiveAll W n yld R g s (k ())) () s fun _ s => k s
structure OnlyArgs (O : Type) where
  stk : O
  group : Opt O := none
  colorize : Opt O := none
  depth : Nat := 0
/-- Without a type, the text alone, three spaces for each step of depth before it. Else the message: in one piece on the first level, each line of it by itself with the spaces
below that, and for a SyntaxError the lines of `_format_syntax_error`. Then the notes, and then the nested exceptions. -/
def OnlySteps (n : Nat) (yld : O → M U Unit) (a : OnlyArgs O) (s : U) (R : Res U Unit) : Prop :=
  let c := a.colorize.getD (W.bool false)
  let sp := W.str (List.replicate (3 * a.depth) 32)
  ThemeThen W c s R fun th s => Then (W.attr "_have_exc_type" a.stk s) R fun h s => Then (W.truth h s) R fun h s =>
    if h = false then Then (W.attr "_str" a.stk s) R fun t s => Then (W.call "_format_final_exc_line(_, _, colorize=_)" [W.none, t, c] s) R fun l s =>
      Then (W.call "_ + _" [sp, l] s) R fun l s => Then (yld l s) R (Ret R)
    else Then (W.attr "exc_type_str" a.stk s) R fun ty s => Then (W.attr "_is_syntax_error" a.stk s) R fun y s => Then (W.truth y s) R fun y s =>
      let after (s : U) : Prop := NotesThen W n yld R a.stk sp th s fun s => NestedThen W n yld R a.stk (a.group.getD (W.bool false)) c a.depth s (Ret R ())
      if y = true then Then (W.call "_._format_syntax_error(_, colorize=_)" [a.stk, ty, c] s) R fun g s => GiveMade W n yld R g (fun l s => Then (W.call "_ + _" [sp, l] s) R) s after
      else Then (W.attr "_str" a.stk s) R fun t s =>
        if a.depth = 0 then Then (W.call "_format_final_exc_line(_, _, colorize=_)" [ty, t, c] s) R fun l s => Then (yld l s) R fun _ s => after s
        else Then (W.call "_format_final_exc_line(_, _, insert_final_newline=_, colorize=_)" [ty, t, W.bool false, c] s) R fun f s =>
          Then (W.call "_.split(_)" [f, W.str [10]] s) R fun l s =>
            GiveMade W n yld R l (fun l s k => Then (W.call "_ + _" [sp, l] s) R fun x s => Then (W.call "_ + _" [x, W.str [10]] s) R k) s after

/-- Goes down two bodies that take the same steps. -/
macro "walk" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine then_congr fun _ _ => ?_
  | refine ite_iff ?_ ?_
  | (split <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Bool.not_true, Bool.not_false, reduceCtorEq, not_true_eq_false, not_false_eq_true]))
theorem notes_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk ind theme : O) (s : U) (k : U → Prop) :
    NotesThen W n yld R stk ind theme s k ↔ Then (formatNotes W n yld stk ind theme s) R fun _ s => k s := by
  unfold NotesThen formatNotes; dsimp only
  have h := fun x s k => each_iff W n R x (body := fun _ x => do
      let t ← W.call "_safe_string(_, _)" [x, W.str (cs "note")]
      yieldFrom W n yld (← W.call "_format_note(_, _, _)" [t, ind, theme]))
    (step := fun _ x s k => Then (W.call "_safe_string(_, _)" [x, W.str (cs "note")] s) R fun t s => Then (W.call "_format_note(_, _, _)" [t, ind, theme] s) R fun g s => GiveAll W n yld R g s (k ()))
    (fun _ x s k => by steps [giveAll_iff]) () s k
  simp only [h]
  simp only [giveAll_iff]
  steps []
  refine then_congr fun x s => then_congr fun q s => ?_
  cases q <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  refine then_congr fun x s => then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, if_false, if_true]
theorem nested_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk g c : O) (d : Nat) (s : U) (k : U → Prop) :
    NestedThen W n yld R stk g c d s k ↔ Then (formatNested W n yld stk g c d s) R fun _ s => k s := by
  unfold NestedThen formatNested
  have h := fun x s k => each_iff W n R x (body := fun _ x => do yieldFrom W n yld (← W.call "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [x, g, W.int (d + 1), c]))
    (step := fun _ x s k => Then (W.call "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [x, g, W.int (d + 1), c] s) R fun g s => GiveAll W n yld R g s (k ()))
    (fun _ x s k => by steps [giveAll_iff]) () s k
  simp only [h]
  steps []
  refine then_congr fun x s => then_congr fun q s => ?_
  cases q <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  refine then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
theorem only_only (n : Nat) (yld : O → M U Unit) : Only (OnlySteps W n yld) fun a => formatOnlyGen W n yld a.stk a.group a.colorize a.depth := by
  intro ⟨stk, g, c, d⟩ s R; rw [then_run]; unfold OnlySteps formatOnlyGen pad; dsimp only
  have h1 := fun o k s => giveMade_iff W n yld R o (g := fun l => W.call "_ + _" [W.str (List.replicate (3 * d) 32), l]) (fun x s k => Iff.rfl) s k
  have h2 := fun o k s => giveMade_iff W n yld R o (g := fun l => do W.call "_ + _" [← W.call "_ + _" [W.str (List.replicate (3 * d) 32), l], W.str [10]])
    (f := fun l s k => Then (W.call "_ + _" [W.str (List.replicate (3 * d) 32), l] s) R fun x s => Then (W.call "_ + _" [x, W.str [10]] s) R k) (fun x s k => by steps []) s k
  simp only [h1, h2, notes_iff, nested_iff, ← theme_iff]
  steps []
  refine then_congr fun th s => then_congr fun x s => then_congr fun h s => ?_
  cases h <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  · exact Iff.rfl
  refine then_congr fun ty s => then_congr fun y s => then_congr fun y s => ?_
  cases y <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  by_cases hd : d = 0
  · subst hd; simp only [Nat.lt_irrefl, gt_iff_lt, if_true, if_false]
  · simp only [hd, Nat.pos_of_ne_zero hd, gt_iff_lt, if_true, if_false]

/-! ### `format` -/

/-- The next exception: the cause; else the context, unless it is suppressed; else none. -/
def ChainedThen (R : Res U α) (exc : O) (s : U) (k : Option T × O → U → Prop) : Prop :=
  let last (s : U) : Prop := k (none, W.none) s
  Then (W.attr "__cause__" exc s) R fun c s => if W.isNone c = false then Then (W.attr "__cause__" exc s) R fun c s => k (some causeMessage, c) s else
    Then (W.attr "__context__" exc s) R fun x s => if W.isNone x = true then last s else
      Then (W.attr "__suppress_context__" exc s) R fun u s => Then (W.truth u s) R fun u s => if u = true then last s else
        Then (W.attr "__context__" exc s) R fun x s => k (some contextMessage, x) s
theorem chained_iff (R : Res U α) (exc : O) (s : U) (k : Option T × O → U → Prop) : ChainedThen W R exc s k ↔ Then (chained W exc s) R k := by
  unfold ChainedThen chained; steps []
  refine then_congr fun c s => ?_
  cases W.isNone c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  refine then_congr fun x s => ?_
  cases W.isNone x <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  refine then_congr fun u s => then_congr fun u s => ?_
  cases u <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, if_false, if_true]
/-- From `exc` on, each exception until one that is false, with the message that stands between it and the next. -/
def ChainThen (n : Nat) (R : Res U α) (exc : O) (s : U) (k : List (Option T × O) → U → Prop) : Prop :=
  WhileThen R (fun (b : O × List (Option T × O)) s k => Then (W.truth b.1 s) R fun t s => if t = false then k (.inr b.2) s else
    ChainedThen W R b.1 s fun c s => k (.inl (c.2, b.2 ++ [(c.1, b.1)])) s) k n (exc, []) s
theorem chain_iff (n : Nat) (R : Res U α) (exc : O) (s : U) (k : List (Option T × O) → U → Prop) : ChainThen W n R exc s k ↔ Then (chainOf W n exc s) R k := by
  unfold ChainThen chainOf
  refine (while_iff R (fun b s k => ?_) k n (exc, []) s).symm
  steps [chained_iff]

/-- `_ctx.emit(x)` is given on. -/
def Emits (n : Nat) (yld : O → M U Unit) (R : Res U α) (ctx x : O) (s : U) (k : U → Prop) : Prop := Then (W.call "_.emit(_)" [ctx, x] s) R fun g s => GiveAll W n yld R g s k
theorem emits_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (ctx x : O) (s : U) (k : U → Prop) : Emits W n yld R ctx x s k ↔ Then (emit W n yld ctx x s) R fun _ s => k s := by
  unfold Emits emit; steps [giveAll_iff]
/-- The depth of the groups is changed by `d`. -/
def Deeper (R : Res U α) (ctx : O) (d : Int) (s : U) (k : U → Prop) : Prop :=
  Then (W.num ".exception_group_depth" [ctx] s) R fun v s => Then (W.setattr "exception_group_depth" ctx (W.int (v + d)) s) R fun _ s => k s
theorem deeper_iff (R : Res U α) (ctx : O) (d : Int) (s : U) (k : U → Prop) : Deeper W R ctx d s k ↔ Then (deeper W ctx d s) R fun _ s => k s := by unfold Deeper deeper; steps []
/-- The head and the frames, if there are any. -/
def StackThen (n : Nat) (yld : O → M U Unit) (R : Res U α) (exc ctx colorize : O) (head : U → (U → Prop) → Prop) (s : U) (k : U → Prop) : Prop :=
  Then (W.attr "stack" exc s) R fun l s => Then (W.truth l s) R fun t s => if t = false then k s else head s fun s =>
    Then (W.attr "stack" exc s) R fun l s => Then (W.call "_.format(colorize=_)" [l, colorize] s) R fun l s => Emits W n yld R ctx l s k
theorem stack_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (exc ctx c : O) {head : U → (U → Prop) → Prop} {m : M U Unit} (h : ∀ s k, head s k ↔ Then (m s) R fun _ s => k s) (s : U) (k : U → Prop) :
    StackThen W n yld R exc ctx c head s k ↔ Then (emitStack W n yld exc ctx c m s) R fun _ s => k s := by
  unfold StackThen emitStack; steps [h, emits_iff]
  refine then_congr fun l s => then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
/-- A line of the frame around the exceptions of a group: the indent, and then the parts. -/
def Ruled (yld : O → M U Unit) (R : Res U α) (ctx : O) (l : List T) (s : U) (k : U → Prop) : Prop :=
  Then (W.call "_.indent()" [ctx] s) R fun i s => Every (fun a t s k => Then (W.call "_ + _" [a, W.str t] s) R k) l i s fun x s => Then (yld x s) R fun _ s => k s
theorem ruled_iff (yld : O → M U Unit) (R : Res U α) (ctx : O) (l : List T) (s : U) (k : U → Prop) : Ruled W yld R ctx l s k ↔ Then (ruled W yld ctx l s) R fun _ s => k s := by
  unfold Ruled ruled; steps []
  exact then_congr fun i s => every_iff R (fun _ _ _ _ => Iff.rfl) l i s _
/-- The place `i` of the `m` places of a group with `nums` exceptions: a line with its number, or with dots if `i` is not below the width; then, one step deeper, what the exception
gives, or how many more there are. After the last place the frame is closed, unless a nested group has done it. -/
def PlaceThen (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk exc ctx chain colorize : O) (nums m : Int) (i : Nat) (s : U) (k : U → Prop) : Prop :=
  let width (s : U) (k : Int → U → Prop) : Prop := Then (W.num ".max_group_width" [stk] s) R k
  let up (s : U) : Prop := Deeper W R ctx (-1) s k
  let close (s : U) : Prop := if (i : Int) = m - 1 then Then (W.attr "need_close" ctx s) R fun c s => Then (W.truth c s) R fun c s =>
      if c = true then Ruled W yld R ctx [cs "+------------------------------------\n"] s fun s => Then (W.setattr "need_close" ctx (W.bool false) s) R fun _ s => up s else up s
    else up s
  let go (s : U) : Prop := width s fun _ s => width s fun w s =>
    Ruled W yld R ctx [if i = 0 then cs "+-" else cs "  ", cs "+---------------- " ++ (if w ≤ i then cs "..." else intT (i + 1)) ++ cs " ----------------\n"] s fun s => Deeper W R ctx 1 s fun s =>
      if w ≤ i then width s fun w s => Emits W n yld R ctx (W.str (cs "and " ++ intT (nums - w) ++ cs " more exception" ++ (if nums - w > 1 then cs "s" else []) ++ [10])) s close
      else Then (W.attr "exceptions" exc s) R fun l s => Then (W.call "_[_]" [l, W.int i] s) R fun x s =>
        Then (W.call "_.format(chain=_, _ctx=_, colorize=_)" [x, chain, ctx, colorize] s) R fun g s => GiveAll W n yld R g s close
  if (i : Int) = m - 1 then Then (W.setattr "need_close" ctx (W.bool true) s) R fun _ s => go s else go s
theorem placeThen_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk exc ctx chain colorize : O) (nums m : Int) (i : Nat) (s : U) (k : U → Prop) :
    PlaceThen W n yld R stk exc ctx chain colorize nums m i s k ↔ Then (groupPass W n yld stk exc ctx chain colorize nums m i s) R fun _ s => k s := by
  unfold PlaceThen groupPass; dsimp only
  simp only [ruled_iff, deeper_iff, emits_iff, giveAll_iff]
  steps []
  by_cases hl : (i : Int) = m - 1 <;> simp only [hl, if_true, if_false, ge_iff_le, decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true]
  all_goals walk
/-- An exception that is no group: the frames, if there are any, and the message. A group deeper than the limit: a line that says so. Another group: the frames, the message, and
the first `max_group_width` of its exceptions, with one place more if there are more of them. The outermost group is one step deeper than its surroundings. -/
def OneThen (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk ctx chain colorize exc : O) (s : U) (k : U → Prop) : Prop :=
  let depth (s : U) (k : Int → U → Prop) : Prop := Then (W.num ".exception_group_depth" [ctx] s) R k
  let own (s : U) (k : U → Prop) : Prop := Then (W.call "_.format_exception_only(colorize=_)" [exc, colorize] s) R fun l s => Emits W n yld R ctx l s k
  Then (W.attr "exceptions" exc s) R fun l s => if W.isNone l = true then
      StackThen W n yld R exc ctx colorize (fun s k => Emits W n yld R ctx (W.str (cs "Traceback (most recent call last):\n")) s k) s fun s => own s k
    else depth s fun d s => Then (W.num ".max_group_depth" [stk] s) R fun m s =>
      if m < d then Then (W.num ".max_group_depth" [stk] s) R fun m s => Emits W n yld R ctx (W.str (cs "... (max_group_depth is " ++ intT m ++ cs ")\n")) s k
      else depth s fun d s =>
        let group (s : U) : Prop := StackThen W n yld R exc ctx colorize (fun s k =>
            Then (W.call "_.emit(_, margin_char=_)" [ctx, W.str (cs "Exception Group Traceback (most recent call last):\n"), if d = 0 then W.str (cs "+") else W.none] s) R fun g s => GiveAll W n yld R g s k) s fun s =>
          own s fun s => Then (W.attr "exceptions" exc s) R fun l s => Then (W.num "len(_)" [l] s) R fun nums s => Then (W.num ".max_group_width" [stk] s) R fun w s =>
            let places (m : Int) (s : U) : Prop := Then (W.setattr "need_close" ctx (W.bool false) s) R fun _ s =>
              Every (fun _ i s k => PlaceThen W n yld R stk exc ctx chain colorize nums m i s (k ())) (List.range m.toNat) () s fun _ s =>
                if d = 0 then depth s fun d s => if d = 1 then Then (W.setattr "exception_group_depth" ctx (W.int 0) s) R fun _ s => k s else Err R (.assertionError "") s else k s
            if nums ≤ w then places nums s else Then (W.num ".max_group_width" [stk] s) R fun w s => places (w + 1) s
        if d = 0 then Deeper W R ctx 1 s group else group s
structure FormatArgs (O : Type) where
  stk : O
  chain : Opt O := none
  ctx : Opt O := none
  colorize : Opt O := none
/-- The exceptions of the chain, the last one of it first; before each but the first, the message that says how it goes on. Without `chain`, the exception alone. -/
def FormatSteps (n : Nat) (yld : O → M U Unit) (a : FormatArgs O) (s : U) (R : Res U Unit) : Prop :=
  let c := a.colorize.getD (W.bool false)
  let chain := a.chain.getD (W.bool true)
  let all (ctx : O) (l : List (Option T × O)) (s : U) : Prop := Every (fun _ p s k =>
    let one (s : U) : Prop := OneThen W n yld R a.stk ctx chain c p.2 s (k ())
    match p.1 with | some m => Emits W n yld R ctx (W.str m) s one | none => one s) l.reverse () s (Ret R)
  let go (ctx : O) (s : U) : Prop := Then (W.truth chain s) R fun t s => if t = true then ChainThen W n R a.stk s (all ctx) else all ctx [(none, a.stk)] s
  if W.isNone (a.ctx.getD W.none) = true then Then (W.call "_ExceptionPrintContext()" [] s) R go else go (a.ctx.getD W.none) s
theorem one_iff (n : Nat) (yld : O → M U Unit) (R : Res U α) (stk ctx chain colorize exc : O) (s : U) (k : U → Prop) :
    OneThen W n yld R stk ctx chain colorize exc s k ↔ Then (formatOne W n yld stk ctx chain colorize exc s) R fun _ s => k s := by
  unfold OneThen formatOne; dsimp only
  have h1 := fun s k => stack_iff W n yld R exc ctx colorize (m := emit W n yld ctx (W.str (cs "Traceback (most recent call last):\n"))) (fun s k => emits_iff W n yld R ctx _ s k) s k
  have h2 := fun (d : Int) s k => stack_iff W n yld R exc ctx colorize (head := fun s k => Then (W.call "_.emit(_, margin_char=_)" [ctx, W.str (cs "Exception Group Traceback (most recent call last):\n"),
      if d = 0 then W.str (cs "+") else W.none] s) R fun g s => GiveAll W n yld R g s k) (m := do
        yieldFrom W n yld (← W.call "_.emit(_, margin_char=_)" [ctx, W.str (cs "Exception Group Traceback (most recent call last):\n"), if decide (d = 0) = true then W.str (cs "+") else W.none]))
    (fun s k => by steps [giveAll_iff, decide_eq_true_eq]) s k
  have h3 := fun nums m l s k => every_iff (U := U) R (step := fun _ i s k => PlaceThen W n yld R stk exc ctx chain colorize nums m i s (k ())) (body := fun _ i => groupPass W n yld stk exc ctx chain colorize nums m i)
    (fun _ i s k => placeThen_iff W n yld R stk exc ctx chain colorize nums m i s (k ())) l () s k
  simp only [h1, h2, h3]
  simp only [emits_iff, deeper_iff]
  steps []
  simp only [decide_eq_true_eq, gt_iff_lt]
  walk
theorem format_only (n : Nat) (yld : O → M U Unit) : Only (FormatSteps W n yld) fun a => formatGen W n yld a.stk a.chain a.ctx a.colorize := by
  intro ⟨stk, ch, ctx, c⟩ s R; rw [then_run]; unfold FormatSteps formatGen; dsimp only
  have h := fun ctx l s => every_iff (U := U) R (step := fun _ (p : Option T × O) s k =>
      let one (s : U) : Prop := OneThen W n yld R stk ctx (ch.getD (W.bool true)) (c.getD (W.bool false)) p.2 s (k ())
      match p.1 with | some m => Emits W n yld R ctx (W.str m) s one | none => one s) (body := fun _ p => do
        match p.1 with
        | some m => emit W n yld ctx (W.str m)
        | none => pure ()
        formatOne W n yld stk ctx (ch.getD (W.bool true)) (c.getD (W.bool false)) p.2) (fun _ p s k => by
      obtain ⟨m, x⟩ := p
      cases m <;> steps [emits_iff, one_iff]) l () s (Ret R)
  simp only [h, chain_iff]
  steps []
  walk
end
end PyLean.TextLibs.Tb
