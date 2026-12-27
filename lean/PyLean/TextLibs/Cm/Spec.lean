import PyLean.TextLibs.Lc.Law
import PyLean.TextLibs.Cm.Pure

/-! A statement for each method of Lib/cmd.py: every step in its order, up to the outcome `R`. Each holds for only one function. -/

namespace PyLean.TextLibs.Cm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Lc (one_res)

section
variable {U O β : Type} (W : World U O)

/-- After the outcome `r` of a `try`, whose handler for the exceptions `p` goes on with `h`; `k` is what follows a value. -/
def Catch {α : Type} (p : PyExc → Bool) (r : Res U α) (R : Res U β) (k : α → U → Prop) (h : U → Prop) : Prop :=
  Tries r k fun e s => if p e = true then h s else Err R e s
theorem catch_iff {α : Type} (p : PyExc → Bool) (m c : M U α) (s : U) (R : Res U β) (k : α → U → Prop) : Then (tryX m (on p c) s) R k ↔ Catch p (m s) R k fun s => Then (c s) R k := by
  rw [then_try]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  unfold on; by_cases h : p e = true
  · simp only [if_pos h]
  · simp only [if_neg h]; exact Iff.rfl
theorem catch_congr {α : Type} {p : PyExc → Bool} {r : Res U α} {R : Res U β} {k k' : α → U → Prop} {h h' : U → Prop} (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ s, h s ↔ h' s) : Catch p r R k h ↔ Catch p r R k' h' :=
  tries_congr hk fun e s => by rw [hh s]
/-- For the outcome of a `try` that has several steps -/
theorem catch_all {α : Type} {P : Res U α → Prop} (p : PyExc → Bool) (m c : M U α) (s : U) (R : Res U β) (k : α → U → Prop) (h : ∀ R1, P R1 ↔ R1 = m s) :
    Then (tryX m (on p c) s) R k ↔ ∀ R1, P R1 → Catch p R1 R k fun s => Then (c s) R k := (catch_iff ..).trans (one_res (Q := fun R1 => Catch p R1 R k fun s => Then (c s) R k) h).symm

/-- `self.x = o`, or `self.x =` what the step `alt` gives if `o` is None -/
def Put (n : T) (o : O) (alt : M U O) (s : U) (R : Res U β) (k : U → Prop) : Prop :=
  if W.isNone o = true then Then (alt s) R fun x s => Then (W.set n x s) R fun _ s => k s else Then (W.set n o s) R fun _ s => k s
theorem put_iff (n : T) (o : O) (alt : M U O) (s : U) (R : Res U β) (k : U → Prop) :
    Then (put W n o alt s) R (fun _ s => k s) ↔ Put W n o alt s R k := by
  unfold Put put; cases W.isNone o
  · exact Iff.rfl
  · simp only [Bool.true_eq_false, if_false, if_true, then_bind]
/-- `stdin`, `stdout`, an empty `cmdqueue` and `completekey`, in this order -/
def InitSteps (a : O × O × O) (s : U) (R : Res U Unit) : Prop :=
  Put W (cs "stdin") a.2.1 W.sysIn s R fun s => Put W (cs "stdout") a.2.2 W.sysOut s R fun s => Then (W.set (cs "cmdqueue") W.nil s) R fun _ s => R = W.set (cs "completekey") a.1 s
theorem init_only : Only (InitSteps W) fun a => init W a.1 a.2.1 a.2.2 := by
  intro ⟨k, i, o⟩ s R; rw [then_run]; unfold InitSteps init; dsimp only; rw [then_bind, put_iff]
  have cg : ∀ {n o alt s} {k k' : U → Prop}, (∀ s, k s ↔ k' s) → (Put W n o alt s R k ↔ Put W n o alt s R k') := fun h => by have := funext fun s => propext (h s); rw [this]
  refine cg fun s => ?_
  rw [then_bind, put_iff]; refine cg fun s => ?_
  rw [then_bind]; nx; exact then_run

/-- `self.use_rawinput and self.completekey` -/
def KeyThen (s : U) (R : Res U β) (k : Bool → U → Prop) : Prop := Then (W.raw s) R fun b s => if b = true then Then (W.txt (cs "completekey") s) R fun t s => k (decide (t ≠ [])) s else k false s
theorem key_iff (s : U) (R : Res U β) (k : Bool → U → Prop) : Then (rawKey W s) R k ↔ KeyThen W s R k := by
  unfold rawKey KeyThen; rw [then_bind]; nx; split
  · rw [then_bind]; nx; exact then_pure _ _ _ _
  · exact then_pure _ _ _ _
/-- The completer of `readline` is kept in `old_completer`, `self.complete` is the new one, and the key is bound, in the words of the backend -/
def SetupSteps (s : U) (R : Res U Unit) : Prop := Then (W.imp s) R fun _ s => Then (W.getCompleter s) R fun o s => Then (W.set (cs "old_completer") o s) R fun _ s => Then (W.attr (cs "complete") s) R fun c s =>
  Then (W.setCompleter c s) R fun _ s => Then (W.backend s) R fun b s => Then (W.txt (cs "completekey") s) R fun key s =>
  if b = cs "editline" then if key = cs "tab" then R = W.bind (cs "bind ^I rl_complete") s else Then (W.txt (cs "completekey") s) R fun key s => R = W.bind (cs "bind " ++ key ++ cs " rl_complete") s
  else R = W.bind (key ++ cs ": complete") s
theorem setup_iff (s : U) (R : Res U Unit) : SetupSteps W s R ↔ R = setup W s := by
  rw [then_run]; unfold SetupSteps setup command; simp only [then_bind]
  nx; nx; nx; nx; nx; nx
  split
  · rw [then_bind]; nx; split
    · rw [then_pure]; exact then_run
    · rw [then_bind]; nx; rw [then_pure]; exact then_run
  · rw [then_bind]; nx; rw [then_pure]; exact then_run
/-- An item of `cmdqueue` as it is; else with `use_rawinput` what `input(self.prompt)` gives, `EOF` for EOFError; else after the prompt is written and flushed a line of `stdin` without line ends, `EOF` for
an empty one -/
def LineThen (s : U) (R : Res U β) (k : T → U → Prop) : Prop := Then (W.pop s) R fun o s => match o with
  | some l => k l s
  | none => Then (W.raw s) R fun b s => if b = true then ∀ R1, (Then (W.txt (cs "prompt") s) R1 fun p s => R1 = W.input p s) → Catch W.isEof R1 R k (k (cs "EOF")) else
    Then (W.txt (cs "prompt") s) R fun p s => Then (W.out p s) R fun _ s => Then (W.flush s) R fun _ s => Then (W.readline s) R fun l s => if l = [] then k (cs "EOF") s else ∀ m, Chomp l m → k m s
theorem line_then (s : U) (R : Res U β) (k : T → U → Prop) : Then (nextLine W s) R k ↔ LineThen W s R k := by
  unfold nextLine LineThen; rw [then_bind]; nx; rename_i o s
  cases o with
  | some l => exact then_pure _ _ _ _
  | none =>
    dsimp only; rw [then_bind]; nx; split
    · rename_i s _
      rw [catch_all (P := fun R1 => Then (W.txt (cs "prompt") s) R1 fun p s => R1 = W.input p s) _ _ _ _ _ _ fun R1 => by rw [then_run, then_bind]; nx; exact then_run]
      refine forall_congr' fun R1 => imp_congr Iff.rfl (catch_congr (fun _ _ => Iff.rfl) fun s => then_pure _ _ _ _)
    · simp only [then_bind]; nx; nx; nx; nx; rename_i l s
      split
      · exact then_pure _ _ _ _
      · rw [then_pure, the (chomp_iff l)]
/-- Line after line through `precmd`, `onecmd` and `postcmd`, up to the first true value of `postcmd` -/
def LoopThen (R : Res U β) (k : U → Prop) : Nat → U → Prop
  | 0, s => Err R .modelFuel s
  | n + 1, s => LineThen W s R fun l s => Then (W.precmd l s) R fun l s => Then (W.onecmd l s) R fun x s => Then (W.postcmd x l s) R fun x s => Then (W.truth x s) R fun b s => if b = true then k s else LoopThen R k n s
theorem line_congr {s : U} {R : Res U β} {k k' : T → U → Prop} (h : ∀ l s, k l s ↔ k' l s) : LineThen W s R k ↔ LineThen W s R k' := by have : k = k' := by { funext l s; exact propext (h l s) }; rw [this]
theorem loop_then (R : Res U β) (k : U → Prop) : ∀ n s, Then (loop W n s) R (fun _ s => k s) ↔ LoopThen W R k n s
  | 0, s => then_raise _ _ _ _
  | n + 1, s => by
    unfold loop LoopThen; rw [then_bind, line_then]; refine line_congr W fun l s => ?_
    simp only [then_bind]; nx; nx; nx; nx; split
    · exact then_pure _ _ _ _
    · exact loop_then R k n _
/-- With `use_rawinput` and a key the old completer is set again; an ImportError is nothing. -/
def RestoreThen (s : U) (R : Res U β) (k : U → Prop) : Prop := KeyThen W s R fun b s => if b = true then
  ∀ R1 : Res U Unit, (Then (W.imp s) R1 fun _ s => Then (W.attr (cs "old_completer") s) R1 fun o s => R1 = W.setCompleter o s) → Catch W.isImport R1 R (fun _ => k) k else k s
theorem key_congr {s : U} {R : Res U β} {k k' : Bool → U → Prop} (h : ∀ l s, k l s ↔ k' l s) : KeyThen W s R k ↔ KeyThen W s R k' := by have : k = k' := by { funext l s; exact propext (h l s) }; rw [this]
theorem restore_then (s : U) (R : Res U β) (k : U → Prop) : Then (restore W s) R (fun _ s => k s) ↔ RestoreThen W s R k := by
  unfold restore RestoreThen; rw [then_bind, key_iff]; refine key_congr W fun b s => ?_
  split
  · rw [catch_all (P := fun R1 => Then (W.imp s) R1 fun _ s => Then (W.attr (cs "old_completer") s) R1 fun o s => R1 = W.setCompleter o s) _ _ _ _ _ _ fun R1 => by rw [then_run, then_bind]; nx; rw [then_bind]; nx; exact then_run]
    refine forall_congr' fun R1 => imp_congr Iff.rfl (catch_congr (fun _ _ => Iff.rfl) fun s => then_pure _ _ _ _)
  · exact then_pure _ _ _ _
/-- `self.intro = intro` if that is not None; the intro is written if it is true; the lines; `postloop` -/
def LoopPart (n : Nat) (intro : O) (s : U) (R1 : Res U Unit) : Prop :=
  let rest (s : U) : Prop := Then (W.attr (cs "intro") s) R1 fun i s => Then (W.truth i s) R1 fun b s => let run (s : U) : Prop := LoopThen W R1 (fun s => R1 = W.postloop s) n s
    if b = true then Then (W.attr (cs "intro") s) R1 fun i s => Then (W.text i s) R1 fun t s => Then (W.out (t ++ cs "\n") s) R1 fun _ s => run s else run s
  if W.isNone intro = true then rest s else Then (W.set (cs "intro") intro s) R1 fun _ s => rest s
/-- `preloop`; the completer, where ImportError is nothing; then `LoopPart`, and after that, or any exception of that, the old completer. -/
def CmdloopSteps (n : Nat) (intro : O) (s : U) (R : Res U Unit) : Prop := Then (W.preloop s) R fun _ s => KeyThen W s R fun b s =>
  let go (s : U) : Prop := ∀ R1 : Res U Unit, LoopPart W n intro s R1 → RestoreThen W R1.2 R fun s => R = (R1.1, s)
  if b = true then ∀ R1, SetupSteps W s R1 → Catch W.isImport R1 R (fun _ => go) go else go s
theorem body_iff (n : Nat) (intro : O) (s : U) (R1 : Res U Unit) : LoopPart W n intro s R1 ↔ R1 = body W n intro s := by
  rw [then_run]; unfold LoopPart body setIntro showIntro; dsimp only
  have lp : ∀ s, Then (loop W n s) R1 (fun _ s => Then (W.postloop s) R1 fun a s => R1 = (.ok a, s)) ↔ LoopThen W R1 (fun s => R1 = W.postloop s) n s := fun s => by simp only [then_last]; exact loop_then W R1 _ n s
  cases W.isNone intro
  · simp only [Bool.false_eq_true, if_false, if_true, then_bind, lp, then_ite, then_pure]
  · simp only [Bool.true_eq_false, if_false, if_true, then_bind, lp, then_ite, then_pure]
theorem cmdloop_only (n : Nat) : Only (CmdloopSteps W n) (cmdloop W n) := by
  intro intro s R; rw [then_run]; unfold CmdloopSteps cmdloop; rw [then_bind]; nx; rw [then_bind, key_iff]; refine key_congr W fun b s => ?_
  rw [then_bind]
  have go : ∀ s, (∀ R1 : Res U Unit, LoopPart W n intro s R1 → RestoreThen W R1.2 R fun s => R = (R1.1, s)) ↔ Then (finallyX (body W n intro) (restore W) s) R fun a s => R = (.ok a, s) := fun s => by
    rw [then_finally, restore_then]
    refine (one_res (Q := fun R1 => RestoreThen W R1.2 R fun s => R = (R1.1, s)) (body_iff W n intro s)).trans ?_
    have : (fun s' => R = ((body W n intro s).1, s')) = fun s' => Then ((body W n intro s).1, s') R fun a s => R = (.ok a, s) := funext fun s' => propext (by
      cases (body W n intro s).1 with
      | error e => rw [then_error]
      | ok a => rw [then_ok])
    rw [this]
  unfold trySetup
  cases b
  · simp only [Bool.false_eq_true, if_false]; rw [then_pure]; exact go s
  · simp only [if_true]; rw [catch_all (P := fun R1 => SetupSteps W s R1) _ _ _ _ _ _ fun R1 => setup_iff W s R1]
    refine forall_congr' fun R1 => imp_congr Iff.rfl (catch_congr (fun _ s => go s) fun s => ?_)
    rw [then_pure]; exact go s

/-- The line, `stop`, and nothing -/
def HookSteps : Prop := (Only (fun (l : T) (s : U) R => Ret R l s) precmd) ∧ (Only (fun (a : O × T) (s : U) R => Ret R a.1 s) fun a => postcmd a.1 a.2) ∧ (Only (fun (_ : Unit) (s : U) R => Ret R () s) fun _ => preloop) ∧
  (Only (fun (_ : Unit) (s : U) R => Ret R () s) fun _ => postloop) ∧ Only (fun (_ : Unit) (s : U) R => Ret R ([] : List T) s) fun _ => completedefault
theorem hooks_only : HookSteps (U := U) (O := O) := ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- The line in three: the characters of `identchars` it starts with, the rest without blanks around it, and itself -/
def CutThen (l : T) (s : U) (R : Res U (Option T × Option T × T)) : Prop := ∀ a b g, Cut W.ident l a b → Strip b g → Ret R (some a, some g, l) s
/-- Blanks around the line go. Then `?` at its start is `help ` and `!` is `shell ` if there is `do_shell`; without that, and for an empty line, there is no command. -/
def ParseSteps (line : T) (s : U) (R : Res U (Option T × Option T × T)) : Prop := ∀ m, Strip line m → match m with
  | [] => Ret R (none, none, []) s
  | c :: r => if c = 63 then CutThen W (cs "help " ++ r) s R else if c = 33 then Then (W.shell s) R fun b s => if b = true then CutThen W (cs "shell " ++ r) s R else Ret R (none, none, c :: r) s else CutThen W (c :: r) s R
theorem cutAt_iff (l : T) (s : U) (R : Res U (Option T × Option T × T)) : CutThen W l s R ↔ R = (.ok (cutAt W l), s) := by
  unfold CutThen cutAt Ret
  constructor
  · intro h; exact h _ _ _ ((cut_iff _ _ _ _).1 ⟨rfl, rfl⟩) ((strip_iff _ _).1 rfl)
  · intro h a b g h1 h2; obtain ⟨rfl, rfl⟩ := (cut_iff _ _ _ _).2 h1; rw [(strip_iff _ _).2 h2] at h; exact h
theorem ret_iff {α : Type} (a : α) (s : U) (R : Res U α) : R = (.ok a, s) ↔ Then ((pure a : M U α) s) R fun a s => R = (.ok a, s) := by rw [then_pure]
theorem parseline_only : Only (ParseSteps W) (parseline W) := by
  intro line s R; unfold ParseSteps parseline; rw [the (strip_iff line)]
  cases strip line with
  | nil => exact Iff.rfl
  | cons c r =>
    dsimp only; rw [then_run]
    by_cases h1 : c = 63
    · simp only [h1, if_true]; exact (cutAt_iff W _ s R).trans (ret_iff _ _ _)
    · by_cases h2 : c = 33
      · simp only [if_neg h1, if_pos h2]; rw [then_bind]; nx; split
        · exact (cutAt_iff W _ _ R).trans (ret_iff _ _ _)
        · exact (ret_iff _ _ _)
      · simp only [if_neg h1, if_neg h2]; exact (cutAt_iff W _ s R).trans (ret_iff _ _ _)

/-- `parseline`; an empty line goes to `emptyline`, and one without a command to `default`. Else the line is stored in `lastcmd`, and then `''` for `EOF`; an empty command goes to `default`, and so does one
without a method, or whose `do_` attribute is None; the method gets the argument. -/
def OnecmdSteps (line : T) (s : U) (R : Res U O) : Prop := Then (W.parse line s) R fun x s => let (cmd, arg, line) := x
  if line = [] then R = W.emptyline s else match cmd with
  | none => R = W.default_ line s
  | some cmd => Then (W.set (cs "lastcmd") (W.ofT line) s) R fun _ s =>
    let go (s : U) : Prop := if cmd = [] then R = W.default_ line s else Catch W.isAttr (W.attr (cs "do_" ++ cmd) s) R (fun f s => if W.isNone f = true then R = W.default_ line s else R = W.call f arg s) fun s => R = W.default_ line s
    if line = cs "EOF" then Then (W.set (cs "lastcmd") (W.ofT []) s) R fun _ s => go s else go s
theorem onecmd_only (hn : W.isNone W.none = true) : Only (OnecmdSteps W) (onecmd W) := by
  intro line s R; rw [then_run]; unfold OnecmdSteps onecmd; rw [then_bind]; nx; rename_i x s
  obtain ⟨cmd, arg, line⟩ := x; dsimp only
  split
  · exact then_run
  · cases cmd with
    | none => exact then_run
    | some cmd =>
      dsimp only; rw [then_bind]; nx
      have go : ∀ s, (if cmd = [] then R = W.default_ line s else Catch W.isAttr (W.attr (cs "do_" ++ cmd) s) R (fun f s => if W.isNone f = true then R = W.default_ line s else R = W.call f arg s) fun s => R = W.default_ line s) ↔
          Then ((if cmd = [] then W.default_ line else do let f ← getOr W (cs "do_" ++ cmd); if W.isNone f = true then W.default_ line else W.call f arg : M U O) s) R fun a s => R = (.ok a, s) := by
        intro s; split
        · exact then_run
        · unfold getOr; rw [then_bind, catch_iff]
          refine catch_congr (fun f s => ?_) fun s => ?_
          · split <;> exact then_run
          · rw [then_pure, if_pos hn]; exact then_run
      split
      · rw [then_bind]; nx; exact go _
      · exact go _
/-- `onecmd(self.lastcmd)` if that is not empty, else None -/
def EmptySteps (_ : Unit) (s : U) (R : Res U O) : Prop := Then (W.txt (cs "lastcmd") s) R fun l s => if l = [] then Ret R W.none s else Then (W.txt (cs "lastcmd") s) R fun l s => R = W.onecmd l s
theorem emptyline_only : Only (EmptySteps W) fun _ => emptyline W := by
  intro _ s R; rw [then_run]; unfold EmptySteps emptyline; rw [then_bind]; nx; rename_i l s
  by_cases h : l = []
  · simp only [h, if_true, ne_eq, not_true, if_false]; exact (then_pure _ _ _ _).symm
  · simp only [h, if_false, ne_eq, not_false_iff, if_true]; rw [then_bind]; nx; exact then_run
def DefaultSteps (line : T) (s : U) (R : Res U Unit) : Prop := R = W.out (cs "*** Unknown syntax: " ++ line ++ cs "\n") s
theorem default_only : Only (DefaultSteps W) (default_ W) := fun _ _ _ => Iff.rfl

/-- The names behind `pre` of those that start with `pre` and `text`, in their order: `f` keeps exactly the entries `pre ++ text ++ r` as `text ++ r` -/
def Behind (pre text : T) : List T → List T → Prop
  | [], l => l = []
  | n :: r, l => (∀ t, n = pre ++ text ++ t → ∃ l', l = (text ++ t) :: l' ∧ Behind pre text r l') ∧ ((∀ t, n ≠ pre ++ text ++ t) → Behind pre text r l)
theorem behind_iff (pre text : T) : ∀ ns l, (ns.filter fun a => (pre ++ text).isPrefixOf a).map (·.drop pre.length) = l ↔ Behind pre text ns l
  | [], l => by simp [Behind, eq_comm]
  | n :: r, l => by
    unfold Behind
    by_cases h : (pre ++ text).isPrefixOf n = true
    · obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
      rw [List.filter_cons_of_pos h, List.map_cons]
      have hd : (pre ++ text ++ t).drop pre.length = text ++ t := by rw [List.append_assoc, List.drop_left]
      rw [hd]
      constructor
      · rintro rfl; exact ⟨fun t' e => by rw [← List.append_cancel_left e]; exact ⟨_, rfl, (behind_iff pre text r _).1 rfl⟩, fun h' => absurd rfl (h' t)⟩
      · rintro ⟨h1, _⟩; obtain ⟨l', rfl, h2⟩ := h1 t rfl; rw [(behind_iff pre text r _).2 h2]
    · rw [List.filter_cons_of_neg h]
      have hn : ∀ t, n ≠ pre ++ text ++ t := fun t e => h (List.isPrefixOf_iff_prefix.2 ⟨t, e.symm⟩)
      exact ⟨fun h' => ⟨fun t e => absurd e (hn t), fun _ => (behind_iff pre text r l).1 h'⟩, fun h' => (behind_iff pre text r l).2 (h'.2 hn)⟩
def CnamesSteps (text : T) (s : U) (R : Res U (List T)) : Prop := Then (W.names s) R fun ns s => ∀ l, Behind (cs "do_") text ns l → Ret R l s
theorem completenames_only : Only (CnamesSteps W) (completenames W) := by
  intro text s R; rw [then_run]; unfold CnamesSteps completenames; rw [then_bind]; nx; rename_i ns s
  rw [then_pure, the (behind_iff (cs "do_") text ns)]; exact Iff.rfl
/-- For the state 0: the buffer of `readline` without blanks at its start, and the two positions moved by their number. If the word does not start there, `parseline` of it gives the command, whose attribute
`complete_<command>` is the function, or `completedefault` without a command and without that attribute; else `completenames` is it. What it gives is stored. For each state: the item of that number, None if
there is none. -/
def CompleteSteps (a : T × Int) (s : U) (R : Res U O) : Prop :=
  let item (s : U) : Prop := ∀ R1, (Then (W.attr (cs "completion_matches") s) R1 fun m s => R1 = W.item m a.2 s) → Catch W.isIndex R1 R (fun x s => Ret R x s) fun s => Ret R W.none s
  if a.2 = 0 then Then (W.imp s) R fun _ s => Then (W.buffer s) R fun orig s => ∀ line, LStrip orig line → Then (W.beg s) R fun b s => Then (W.end_ s) R fun e s =>
    let gone : Int := orig.length - line.length
    let use (f : O) (s : U) : Prop := Then (W.comp f a.1 line (b - gone) (e - gone) s) R fun m s => Then (W.set (cs "completion_matches") m s) R fun _ s => item s
    if b - gone > 0 then Then (W.parse line s) R fun x s => if x.1 = none ∨ x.1 = some [] then Then (W.attr (cs "completedefault") s) R use else
      ∀ cmd, x.1 = some cmd → Catch W.isAttr (W.attr (cs "complete_" ++ cmd) s) R use fun s => Then (W.attr (cs "completedefault") s) R use
    else Then (W.attr (cs "completenames") s) R use
  else item s
theorem compfunc_iff (line : T) (b : Int) (s : U) (R : Res U β) (k : O → U → Prop) : Then (compfunc W line b s) R k ↔ if b > 0 then Then (W.parse line s) R fun x s => if x.1 = none ∨ x.1 = some [] then Then (W.attr (cs "completedefault") s) R k else
      ∀ cmd, x.1 = some cmd → Catch W.isAttr (W.attr (cs "complete_" ++ cmd) s) R k fun s => Then (W.attr (cs "completedefault") s) R k
    else Then (W.attr (cs "completenames") s) R k := by
  unfold compfunc
  by_cases hb : b > 0
  · simp only [if_pos hb]; rw [then_bind]; nx; rename_i x s
    obtain ⟨cmd, a, l⟩ := x; dsimp only
    match cmd with
    | none => simp only [true_or, if_true]
    | some [] => simp only [or_true, if_true]
    | some (c :: cmd) =>
      rw [if_neg (by simp)]; dsimp only
      rw [catch_iff]
      exact ⟨fun h cmd' e => by cases e; exact h, fun h => h _ rfl⟩
  · simp only [if_neg hb]
theorem complete_only : Only (CompleteSteps W) fun a => complete W a.1 a.2 := by
  intro ⟨text, state⟩ s R; rw [then_run]; unfold CompleteSteps complete; dsimp only
  have item : ∀ s, Then (tryX (do W.item (← W.attr (cs "completion_matches")) state) (on W.isIndex (return W.none)) s) R (fun a s => R = (.ok a, s)) ↔
      ∀ R1, (Then (W.attr (cs "completion_matches") s) R1 fun m s => R1 = W.item m state s) → Catch W.isIndex R1 R (fun x s => Ret R x s) fun s => Ret R W.none s := fun s => by
    rw [catch_all (P := fun R1 => Then (W.attr (cs "completion_matches") s) R1 fun m s => R1 = W.item m state s) _ _ _ _ _ _ fun R1 => by rw [then_run, then_bind]; nx; exact then_run]
    exact forall_congr' fun R1 => imp_congr Iff.rfl (catch_congr (fun _ _ => Iff.rfl) fun s => then_pure _ _ _ _)
  by_cases h : state = 0
  · simp only [if_pos h, then_bind, item]; nx; nx; rename_i orig s
    rw [the (lstrip_iff orig)]; nx; nx
    exact (compfunc_iff W ..).symm
  · simp only [if_neg h]; exact (item s).symm
/-- `dir(self.__class__)` -/
def NamesSteps (_ : Unit) (s : U) (R : Res U (List T)) : Prop := R = W.dir s
theorem getNames_only : Only (NamesSteps W) fun _ => getNames W := fun _ _ _ => Iff.rfl
/-- What `completenames` gives for the arguments, and the topics behind `help_` that start with the first: each once; the model has them sorted. -/
def ChelpSteps (a : T × List T) (s : U) (R : Res U (List T)) : Prop := Then (W.cnames (a.1 :: a.2) s) R fun cmds s => Then (W.names s) R fun ns s =>
  ∀ d, Asc d → (∀ x, x ∈ d ↔ x ∈ cmds ∨ cs "help_" ++ x ∈ ns ∧ ∃ t, x = a.1 ++ t) → Ret R d s
theorem mem_behind (pre text : T) (ns : List T) (x : T) : x ∈ (ns.filter fun a => (pre ++ text).isPrefixOf a).map (·.drop pre.length) ↔ pre ++ x ∈ ns ∧ ∃ t, x = text ++ t := by
  simp only [List.mem_map, List.mem_filter, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨a, ⟨h, t, rfl⟩, rfl⟩
    rw [List.append_assoc, List.drop_left]; exact ⟨by rwa [List.append_assoc] at h, t, rfl⟩
  · rintro ⟨h, t, rfl⟩; exact ⟨_, ⟨h, t, by rw [List.append_assoc]⟩, by rw [List.drop_left]⟩
theorem completeHelp_only : Only (ChelpSteps W) fun a => completeHelp W a.1 a.2 := by
  intro ⟨text, rest⟩ s R; rw [then_run]; unfold ChelpSteps completeHelp; dsimp only; rw [then_bind]; nx; rename_i cmds _; rw [then_bind]; nx; rename_i ns s
  rw [then_pure]
  have := the (P := fun d => Asc d ∧ ∀ x, x ∈ d ↔ x ∈ cmds ∨ cs "help_" ++ x ∈ ns ∧ ∃ t, x = text ++ t) (Q := fun d => Ret R d s) (a := sorted (dedup (cmds ++ (ns.filter fun a => (cs "help_" ++ text).isPrefixOf a).map (·.drop 5)))) fun d => by
    rw [set_iff]; refine and_congr Iff.rfl (forall_congr' fun x => iff_congr Iff.rfl ?_)
    rw [List.mem_append]; exact or_congr Iff.rfl (mem_behind (cs "help_") text ns x)
  exact ⟨fun h => this.1 fun d hd => h d hd.1 hd.2, fun h d h1 h2 => this.2 h d ⟨h1, h2⟩⟩

/-! ### `do_help` -/

/-- The method `help_<arg>` is called. Without it, the docstring of `do_<arg>`, cleaned, is written if there is one; and the text for no help if there is none, or any step up to the writing raises AttributeError. -/
def HelpOneSteps (arg : T) (s : U) (R : Res U Unit) : Prop :=
  Catch W.isAttr (W.attr (cs "help_" ++ arg) s) R (fun f s => R = W.call0 f s) fun s => Then (W.impInspect s) R fun _ s => ∀ R1 : Res U Bool,
    (Then (W.attr (cs "do_" ++ arg) s) R1 fun f s => Then (W.doc f s) R1 fun d s => Then (W.clean d s) R1 fun t s => if t = [] then Ret R1 false s else Then (W.out (t ++ cs "\n") s) R1 fun _ s => Ret R1 true s) →
    let no (s : U) : Prop := Then (W.nohelp arg s) R fun t s => R = W.out (t ++ cs "\n") s
    Catch W.isAttr R1 R (fun b s => if b = true then Ret R () s else no s) no
theorem helpOne_iff (arg : T) (s : U) (R : Res U Unit) : HelpOneSteps W arg s R ↔ R = helpOne W arg s := by
  rw [then_run]; unfold HelpOneSteps helpOne; rw [then_bind, catch_iff]; dsimp only
  have e : ∀ k : Option O → U → Prop, Catch W.isAttr ((do return some (← W.attr (cs "help_" ++ arg)) : M U (Option O)) s) R k (fun s => k none s) ↔ Catch W.isAttr (W.attr (cs "help_" ++ arg) s) R (fun f s => k (some f) s) fun s => k none s :=
    fun k => tries_map (W.attr (cs "help_" ++ arg)) some s k _
  simp only [then_pure]
  rw [e]; refine catch_congr (fun f s => then_run) fun s => ?_
  dsimp only; rw [then_bind]; nx; rename_i s
  rw [then_bind, catch_all (P := fun R1 => Then (W.attr (cs "do_" ++ arg) s) R1 fun f s => Then (W.doc f s) R1 fun d s => Then (W.clean d s) R1 fun t s => if t = [] then Ret R1 false s else Then (W.out (t ++ cs "\n") s) R1 fun _ s => Ret R1 true s)
    _ _ _ _ _ _ fun R1 => by
      rw [then_run]; simp only [then_bind]; nx; nx; nx; rename_i t s
      by_cases h : t = []
      · simp only [h, if_true, ne_eq, not_true, if_false]; exact (then_pure _ _ _ _).symm
      · simp only [h, if_false, ne_eq, not_false_iff, if_true, then_bind, then_pure]; exact Iff.rfl]
  have no : ∀ s, (Then (W.nohelp arg s) R fun t s => R = W.out (t ++ cs "\n") s) ↔ Then ((do W.out ((← W.nohelp arg) ++ cs "\n") : M U Unit) s) R fun a s => R = (.ok a, s) := fun s => by rw [then_bind]; nx; exact then_run
  refine forall_congr' fun R1 => imp_congr Iff.rfl (catch_congr (fun b s => ?_) fun s => ?_)
  · cases b
    · simp only [Bool.false_eq_true, if_false, if_true]; exact no s
    · simp only [Bool.true_eq_false, if_false, if_true]; exact (then_pure _ _ _ _).symm
  · rw [then_pure]; simp only [if_true]; exact no s

/-- The commands in order: one with a topic has help; else its method is asked for its docstring, which is true or not. `k` gets those with help and those without. -/
def Walk (ns : List T) (R : Res U β) : List T → U → (List T → List T → U → Prop) → Prop
  | [], s, k => k [] [] s
  | c :: r, s, k => if cs "help_" ++ c ∈ ns then Walk ns R r s fun d u s => k (c :: d) u s else
    Then (W.attr (cs "do_" ++ c) s) R fun f s => Then (W.doc f s) R fun d s => Then (W.truth d s) R fun b s => Walk ns R r s fun d u s => if b = true then k (c :: d) u s else k d (c :: u) s
/-- The commands are the names behind `do_`, sorted, each once; the other topics the names behind `help_` that are no command, sorted. Then the leader, and the three lists with their headers. -/
def HelpAllSteps (s : U) (R : Res U Unit) : Prop := Then (W.names s) R fun ns s => ∀ cmds misc, Asc cmds → (∀ c, c ∈ cmds ↔ cs "do_" ++ c ∈ ns) → Asc misc → (∀ t, t ∈ misc ↔ cs "help_" ++ t ∈ ns ∧ cs "do_" ++ t ∉ ns) →
  Walk W ns R cmds s fun d u s => Then (W.txt (cs "doc_leader") s) R fun t s => Then (W.out (t ++ cs "\n") s) R fun _ s => Then (W.txt (cs "doc_header") s) R fun h s => Then (W.topics h d 15 80 s) R fun _ s =>
  Then (W.txt (cs "misc_header") s) R fun h s => Then (W.topics h misc 15 80 s) R fun _ s => Then (W.txt (cs "undoc_header") s) R fun h s => R = W.topics h u 15 80 s
/-- The commands that the loop meets -/
def cmdsOf : List T → T → List T
  | [], _ => []
  | n :: r, prev => if n.take 3 = cs "do_" then if n = prev then cmdsOf r prev else n.drop 3 :: cmdsOf r n else cmdsOf r prev
theorem walk_congr (ns : List T) (R : Res U β) (l : List T) (s : U) {k k' : List T → List T → U → Prop} (h : ∀ d u s, k d u s ↔ k' d u s) : Walk W ns R l s k ↔ Walk W ns R l s k' := by
  have : k = k' := by funext d u s; exact propext (h d u s)
  rw [this]
theorem do_name {n : T} (h : n.take 3 = cs "do_") : n = cs "do_" ++ n.drop 3 := by rw [← h, List.take_append_drop]
theorem filter_cons_ne (c : T) (r topics : List T) : (topics.filter (· ≠ c)).filter (· ∉ r) = topics.filter (· ∉ c :: r) := by
  rw [List.filter_filter]; refine List.filter_congr fun x _ => ?_
  simp [List.mem_cons, not_or, Bool.and_comm]
theorem loop_walk (ns : List T) (R : Res U β) : ∀ (l : List T) (prev : T) (topics : List T) (s : U) (k : List T × List T × List T → U → Prop), (cmdsOf l prev).Nodup → (∀ c ∈ cmdsOf l prev, c ∈ topics ↔ cs "help_" ++ c ∈ ns) →
    (Then (helpLoop W l prev topics s) R k ↔ Walk W ns R (cmdsOf l prev) s fun d u s => k (d, u, topics.filter (· ∉ cmdsOf l prev)) s)
  | [], prev, topics, s, k, _, _ => by unfold helpLoop cmdsOf Walk; rw [then_pure, List.filter_eq_self.2 (by simp)]
  | n :: r, prev, topics, s, k, hd, ht => by
    unfold helpLoop; unfold cmdsOf at hd ht ⊢
    by_cases h1 : n.take 3 = cs "do_"
    · simp only [if_pos h1] at hd ht ⊢
      by_cases h2 : n = prev
      · simp only [if_pos h2] at hd ht ⊢; exact loop_walk ns R r prev topics s k hd ht
      · simp only [if_neg h2] at hd ht ⊢
        obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
        unfold Walk
        have hc := ht (n.drop 3) (by simp)
        by_cases h3 : n.drop 3 ∈ topics
        · rw [if_pos h3, if_pos (hc.1 h3), then_bind, loop_walk ns R r n (topics.filter (· ≠ n.drop 3)) s _ hd fun c hc => by
            rw [List.mem_filter, ht c (by simp [hc])]; simp; intro _ e; subst e; exact hn hc]
          refine walk_congr W ns R _ _ fun d u s => ?_
          dsimp only; rw [then_pure, filter_cons_ne]
        · rw [if_neg h3, if_neg fun h => h3 (hc.2 h)]
          simp only [then_bind]; rw [← do_name h1]; nx; nx; nx; rename_i b s
          rw [loop_walk ns R r n topics s _ hd fun c hc => ht c (by simp [hc])]
          have hf : topics.filter (· ∉ cmdsOf r n) = topics.filter (· ∉ n.drop 3 :: cmdsOf r n) := List.filter_congr fun x hx => by
            have : x ≠ n.drop 3 := fun e => h3 (e ▸ hx)
            simp [this]
          refine walk_congr W ns R _ _ fun d u s => ?_
          dsimp only; rw [hf]; split <;> exact then_pure _ _ _ _
    · simp only [if_neg h1] at hd ht ⊢; exact loop_walk ns R r prev topics s k hd ht
theorem do_lt (a b : T) : cs "do_" ++ a < cs "do_" ++ b ↔ a < b := by
  show (100 :: 111 :: 95 :: a : T) < 100 :: 111 :: 95 :: b ↔ _
  simp [List.cons_lt_cons_iff]
theorem cmdsOf_spec : ∀ (l : List T) (prev : T), l.Pairwise (· ≤ ·) → (∀ n ∈ l, prev ≤ n) → Asc (cmdsOf l prev) ∧ (∀ c ∈ cmdsOf l prev, cs "do_" ++ c ∈ l ∧ prev < cs "do_" ++ c) ∧ ∀ c, cs "do_" ++ c ∈ l → cs "do_" ++ c = prev ∨ c ∈ cmdsOf l prev
  | [], prev, _, _ => ⟨List.Pairwise.nil, by simp [cmdsOf], by simp⟩
  | n :: r, prev, hl, hp => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    unfold cmdsOf
    by_cases g1 : n.take 3 = cs "do_"
    · rw [if_pos g1]
      by_cases g2 : n = prev
      · rw [if_pos g2]
        obtain ⟨i1, i2, i3⟩ := cmdsOf_spec r prev h2 fun x hx => hp x (by simp [hx])
        exact ⟨i1, fun c hc => ⟨by simp [(i2 c hc).1], (i2 c hc).2⟩, fun c hc => by
          rcases List.mem_cons.1 hc with e | hc
          · exact .inl (e.trans g2)
          · exact i3 c hc⟩
      · rw [if_neg g2]
        obtain ⟨i1, i2, i3⟩ := cmdsOf_spec r n h2 h1
        have hpn : prev < n := lt_of_le_ne (hp n (by simp)) (Ne.symm g2)
        have hn := do_name g1
        refine ⟨List.pairwise_cons.2 ⟨fun c hc => ?_, i1⟩, fun c hc => ?_, fun c hc => ?_⟩
        · have := (i2 c hc).2; rw [hn] at this; exact (do_lt _ _).1 this
        · rcases List.mem_cons.1 hc with rfl | hc
          · rw [← hn]; exact ⟨by simp, hpn⟩
          · exact ⟨by simp [(i2 c hc).1], List.lt_trans hpn (i2 c hc).2⟩
        · have key : cs "do_" ++ c = n → c ∈ n.drop 3 :: cmdsOf r n := fun e => by subst e; exact List.mem_cons.2 (.inl rfl)
          rcases List.mem_cons.1 hc with e | hc
          · exact .inr (key e)
          · rcases i3 c hc with e | hc
            · exact .inr (key e)
            · exact .inr (by simp [hc])
    · rw [if_neg g1]
      obtain ⟨i1, i2, i3⟩ := cmdsOf_spec r prev h2 fun x hx => hp x (by simp [hx])
      exact ⟨i1, fun c hc => ⟨by simp [(i2 c hc).1], (i2 c hc).2⟩, fun c hc => by
        rcases List.mem_cons.1 hc with e | hc
        · exact absurd (by rw [← e]; rfl) g1
        · exact i3 c hc⟩
theorem mem_help (ns : List T) (t : T) : t ∈ dedup ((ns.filter fun n => n.take 5 = cs "help_").map (·.drop 5)) ↔ cs "help_" ++ t ∈ ns := by
  rw [mem_dedup]; simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; rw [← h2, List.take_append_drop]; exact h1
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
theorem helpAll_iff (s : U) (R : Res U Unit) : HelpAllSteps W s R ↔ R = helpAll W s := by
  rw [then_run]; unfold HelpAllSteps helpAll; rw [then_bind]; nx; rename_i ns s
  obtain ⟨c1, c2, c3⟩ := cmdsOf_spec (sorted ns) [] (sorted_le ns) fun n _ => List.nil_le n
  have hm : ∀ c, c ∈ cmdsOf (sorted ns) [] ↔ cs "do_" ++ c ∈ ns := fun c => ⟨fun h => (mem_sorted _ _).1 (c2 c h).1, fun h => by
    rcases c3 c ((mem_sorted _ _).2 h) with e | h
    · cases e
    · exact h⟩
  have hnd : (cmdsOf (sorted ns) []).Nodup := c1.imp fun {a b} h e => by subst e; exact List.lt_irrefl _ h
  dsimp only
  generalize ht : dedup ((ns.filter fun n => n.take 5 = cs "help_").map (·.drop 5)) = topics
  have hT : ∀ t, t ∈ topics ↔ cs "help_" ++ t ∈ ns := fun t => ht ▸ mem_help ns t
  have hTn : topics.Nodup := ht ▸ dedup_nodup _
  rw [then_bind, loop_walk W ns R (sorted ns) [] topics s _ hnd fun c _ => hT c]
  have h3 : Asc (sorted (topics.filter (· ∉ cmdsOf (sorted ns) []))) := sorted_asc _ (hTn.filter _)
  have h4 : ∀ t, t ∈ sorted (topics.filter (· ∉ cmdsOf (sorted ns) [])) ↔ cs "help_" ++ t ∈ ns ∧ cs "do_" ++ t ∉ ns := fun t => by
    rw [mem_sorted, List.mem_filter, hT]; simp [hm]
  have fin : ∀ d u s, (Then (W.txt (cs "doc_leader") s) R fun t s => Then (W.out (t ++ cs "\n") s) R fun _ s => Then (W.txt (cs "doc_header") s) R fun h s => Then (W.topics h d 15 80 s) R fun _ s =>
      Then (W.txt (cs "misc_header") s) R fun h s => Then (W.topics h (sorted (topics.filter (· ∉ cmdsOf (sorted ns) []))) 15 80 s) R fun _ s => Then (W.txt (cs "undoc_header") s) R fun h s => R = W.topics h u 15 80 s) ↔ Then ((do
      W.out ((← W.txt (cs "doc_leader")) ++ cs "\n")
      W.topics (← W.txt (cs "doc_header")) d 15 80
      W.topics (← W.txt (cs "misc_header")) (sorted (topics.filter (· ∉ cmdsOf (sorted ns) []))) 15 80
      W.topics (← W.txt (cs "undoc_header")) u 15 80 : M U Unit) s) R fun a s => R = (.ok a, s) := fun d u s => by simp only [then_bind]; simp only [then_last]
  constructor
  · intro h; exact (walk_congr W ns R _ s fun d u s => fin d u s).1 (h _ _ c1 hm h3 h4)
  · intro h cmds misc a1 a2 a3 a4
    rw [asc_unique cmds _ a1 c1 fun x => (a2 x).trans (hm x).symm, asc_unique misc _ a3 h3 fun x => (a4 x).trans (h4 x).symm]
    exact (walk_congr W ns R _ s fun d u s => fin d u s).2 h
def HelpSteps (arg : T) (s : U) (R : Res U Unit) : Prop := if arg = [] then HelpAllSteps W s R else HelpOneSteps W arg s R
theorem doHelp_only : Only (HelpSteps W) (doHelp W) := by
  intro arg s R; unfold HelpSteps doHelp
  by_cases h : arg = []
  · simp only [h, if_true, ne_eq, not_true, if_false]; exact helpAll_iff W s R
  · simp only [h, if_false, ne_eq, not_false_iff, if_true]; exact helpOne_iff W arg s R

/-! ### Printing -/

/-- Nothing without items; else the header, as many rulers if that is not empty, the columns for `maxcol - 1`, and an empty line -/
def TopicsSteps (a : T × List T × Int) (s : U) (R : Res U Unit) : Prop := if a.2.1 = [] then Ret R () s else Then (W.out (a.1 ++ cs "\n") s) R fun _ s => Then (W.txt (cs "ruler") s) R fun r s =>
  let last (s : U) : Prop := Then (W.columns a.2.1 (a.2.2 - 1) s) R fun _ s => R = W.out (cs "\n") s
  if r = [] then last s else Then (W.txt (cs "ruler") s) R fun r s => Then (W.out (times a.1.length r ++ cs "\n") s) R fun _ s => last s
theorem printTopics_only : Only (TopicsSteps W) fun a => printTopics W a.1 a.2.1 a.2.2 := by
  intro ⟨h, l, w⟩ s R; rw [then_run]; unfold TopicsSteps printTopics; dsimp only
  by_cases hl : l = []
  · simp only [hl, if_true, ne_eq, not_true, if_false]; exact (then_pure _ _ _ _).symm
  · simp only [hl, if_false, ne_eq, not_false_iff, if_true, then_bind]; nx; nx; rename_i r s
    by_cases hr : r = []
    · simp only [hr, if_true, not_true, if_false, then_pure, then_bind]; simp only [then_last]
    · simp only [hr, if_false, not_false_iff, if_true, then_bind]; simp only [then_last]
/-- The lines, each with a line end, in order -/
def WriteThen (R : Res U Unit) : List T → U → Prop
  | [], s => Ret R () s
  | l :: r, s => Then (W.out (l ++ cs "\n") s) R fun _ s => WriteThen R r s
theorem write_iff (R : Res U Unit) : ∀ l s, Then (writeAll W l s) R (fun a s => R = (.ok a, s)) ↔ WriteThen W R l s
  | [], s => then_pure _ _ _ _
  | l :: r, s => by unfold writeAll WriteThen; rw [then_bind]; nx; exact write_iff R r _
/-- `<empty>` for no items; TypeError with the numbers of the items that are no texts; one item as it is; else the lines that `Layout` says -/
def ColumnSteps (a : List (Option T) × Int) (s : U) (R : Res U Unit) : Prop := if a.1 = [] then R = W.out (cs "<empty>\n") s else
  if none ∈ a.1 then ∀ bad : List Nat, bad.Pairwise (· < ·) → (∀ i, i ∈ bad ↔ a.1[i]? = some none) → Err R (.typeError ("list[i] not a string for i in " ++ String.ofList ((joinT (cs ", ") (bad.map natT)).map Char.ofNat))) s else
  ∀ l : List T, a.1 = l.map some → (∀ x, l = [x] → R = W.out (x ++ cs "\n") s) ∧ (2 ≤ l.length → ∀ ls, Layout l a.2 ls → WriteThen W R ls s)
theorem nat_unique : ∀ a b : List Nat, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := (h y).2 (by simp); cases this
  | x :: a, [], _, _, h => by have := (h x).1 (by simp); cases this
  | x :: a, y :: b, ha, hb, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 ha
    obtain ⟨g1, g2⟩ := List.pairwise_cons.1 hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with e' | e'
        · exact e'.symm
        · have := h1 y e'; have := g1 x e; omega
    subst e
    rw [nat_unique a b h2 g2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
    · rcases List.mem_cons.1 ((h z).1 (by simp [hz])) with e | e
      · have := h1 z hz; omega
      · exact e
    · rcases List.mem_cons.1 ((h z).2 (by simp [hz])) with e | e
      · have := g1 z hz; omega
      · exact e
theorem columnize_only : Only (ColumnSteps W) fun a => columnize W a.1 a.2 := by
  intro ⟨l, w⟩ s R; unfold ColumnSteps columnize; dsimp only
  by_cases h : l = []
  · simp only [if_pos h]
  · simp only [if_neg h]
    have hb : ∀ i, i ∈ (List.range l.length).filter (fun i => l[i]? = some none) ↔ l[i]? = some none := fun i => by
      rw [List.mem_filter, List.mem_range]; simp only [decide_eq_true_eq, and_iff_right_iff_imp]; intro h; exact (List.getElem?_eq_some_iff.1 h).1
    by_cases hn : none ∈ l
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
      have : (List.range l.length).filter (fun i => l[i]? = some none) ≠ [] := fun h => by have := (hb i).2 hi; rw [h] at this; cases this
      rw [if_pos hn, if_pos this]
      have hp : ((List.range l.length).filter fun i => l[i]? = some none).Pairwise (· < ·) := List.pairwise_lt_range.filter _
      exact ⟨fun h => h _ hp hb, fun h bad h1 h2 => by rw [nat_unique bad _ h1 hp fun i => (h2 i).trans (hb i).symm]; exact h⟩
    · have : (List.range l.length).filter (fun i => l[i]? = some none) = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hn (List.mem_iff_getElem?.2 ⟨i, (hb i).1 hi⟩)
      rw [if_neg hn, if_neg (not_not_intro this)]
      obtain ⟨m, rfl⟩ : ∃ m : List T, l = m.map some := ⟨l.map (·.getD []), by
        rw [List.map_map]; conv => lhs; rw [← List.map_id l]
        refine List.map_congr_left fun x hx => ?_
        cases x with
        | none => exact absurd hx hn
        | some x => rfl⟩
      have hm : (m.map some).map (fun x : Option T => x.getD []) = m := by rw [List.map_map]; conv => rhs; rw [← List.map_id m]
                                                                           rfl
      have : ∀ P : List T → Prop, (∀ l, m.map some = l.map some → P l) ↔ P m := fun P => ⟨fun h => h m rfl, fun h l e => by
        have := congrArg (List.map fun x : Option T => x.getD []) e
        simp only [List.map_map] at this
        have hid : ((fun x : Option T => x.getD []) ∘ some) = id := rfl
        rw [hid, List.map_id, List.map_id] at this; rw [← this]; exact h⟩
      rw [this, hm]
      match m, h with
      | [], h => exact absurd rfl h
      | [x], _ => exact ⟨fun h => h.1 x rfl, fun h => ⟨fun y e => by cases e; exact h, fun h => by simp at h⟩⟩
      | x :: y :: m, _ =>
        rw [then_run]; dsimp only; rw [write_iff]
        refine ⟨fun h => h.2 (by simp) _ ((layout_iff _ w (by simp) _).1 rfl), fun h => ⟨fun y e => (by cases e), fun _ ls hls => ?_⟩⟩
        rw [← (layout_iff _ w (by simp) ls).2 hls]; exact h
end
end PyLean.TextLibs.Cm
