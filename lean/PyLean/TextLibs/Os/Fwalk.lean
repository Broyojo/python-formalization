import PyLean.TextLibs.Os.Walk

/-! Lib/os.py: _fwalk (:511-583) and fwalk (:459-504), with the laws. The stack is a list that is known by its number; _fwalk takes its last member off and puts others on, and what is there when it ends in an exception is there for fwalk. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The three kinds of members of the stack -/
inductive Act | walk (isroot dirfd toppath topname entry : V) | give (toppath dirs nondirs topfd : V) | close (fd : V)
/-- (0, (isroot, dirfd, toppath, topname, entry)), (1, (toppath, dirnames, filenames, topfd)) and (2, dirfd) -/
def Act.enc : Act → V
  | .walk a b c d e => tupleV [.int 0, tupleV [a, b, c, d, e]]
  | .give a b c d => tupleV [.int 1, tupleV [a, b, c, d]]
  | .close f => tupleV [.int 2, f]
def actOf (v : V) : Option Act := match v with
  | .cons (.meth t) (.cons (.int 0) (.cons (.cons (.meth u) (.cons a (.cons b (.cons c (.cons d (.cons e .nil)))))) .nil)) => if t = cs "tuple" ∧ u = cs "tuple" then some (.walk a b c d e) else none
  | .cons (.meth t) (.cons (.int 1) (.cons (.cons (.meth u) (.cons a (.cons b (.cons c (.cons d .nil))))) .nil)) => if t = cs "tuple" ∧ u = cs "tuple" then some (.give a b c d) else none
  | .cons (.meth t) (.cons (.int 2) (.cons f .nil)) => if t = cs "tuple" then some (.close f) else none
  | _ => none
theorem act_enc (a : Act) : actOf a.enc = some a := by cases a <;> simp [Act.enc, tupleV, V.list, actOf]
theorem enc_act {v a} (h : actOf v = some a) : v = a.enc := by
  unfold actOf at h; split at h
  · split at h <;> cases h; rename_i q; obtain ⟨rfl, rfl⟩ := q; rfl
  · split at h <;> cases h; rename_i q; obtain ⟨rfl, rfl⟩ := q; rfl
  · split at h <;> cases h; rename_i q; subst q; rfl
  · cases h
def noPop : X := builtinX "IndexError" ["LookupError"] (cs "pop from empty list")
/-- `stack.pop()` -/
def popM (stack : V) : M Act := do
  let l ← itemsM stack
  match l.getLast? with
  | none => raise noPop
  | some v => do setItems stack l.dropLast; match actOf v with | some a => return a | none => raise badShape
/-- The last member is taken off; the rest stays. -/
def PopAt (stack : V) (s : S) (x : R Act) : Prop := Items stack s x fun l => (l = [] → x = (.error noPop, s)) ∧ ∀ r v, l = r ++ [v] → SetItems stack r s x fun s => (∀ a, v = Act.enc a → x = (.ok a, s)) ∧ ((∀ a, v ≠ Act.enc a) → x = (.error badShape, s))
theorem pop_iff {k s x} {w : World} : PopAt k s x ↔ x = popM k w s := by
  unfold popM; rw [bind_run]
  refine items_iff fun l => ?_
  rcases List.eq_nil_or_concat l with rfl | ⟨r, v, rfl⟩
  · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun r _ e => by simp at e⟩⟩
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, bind_run]
    have z : (SetItems k r s x fun s => (∀ a, v = Act.enc a → x = (.ok a, s)) ∧ ((∀ a, v ≠ Act.enc a) → x = (.error badShape, s))) ↔ x = Then (setItems k r w s) fun _ s => (match actOf v with | some a => return a | none => raise badShape : M Act) w s := by
      refine setItems_iff fun s => ?_
      cases h : actOf v with
      | some a => rw [enc_act h]; exact ⟨fun q => q.1 a rfl, fun q => ⟨fun b e => (by have h := congrArg actOf e; rw [act_enc, act_enc] at h; cases h; exact q), fun e => absurd rfl (e a)⟩⟩
      | none => exact ⟨fun q => q.2 fun a e => (by rw [e, act_enc] at h; cases h), fun q => ⟨fun a e => (by rw [e, act_enc] at h; cases h), fun _ => q⟩⟩
    refine Iff.trans (Iff.intro (fun q => q.2 r v rfl) fun q => And.intro (fun e => by simp at e) fun r' v' e => ?_) z
    obtain ⟨h1, h2⟩ := List.append_inj' e rfl
    cases h1; cases h2; exact q
/-- `stack.append(a)` -/
def pushM (stack : V) (a : Act) : M Unit := do setItems stack ((← itemsM stack) ++ [a.enc])
def PushAt (stack : V) (a : Act) (s : S) (x : R Unit) : Prop := Items stack s x fun l => SetItems stack (l ++ [a.enc]) s x fun s => x = (.ok (), s)
theorem push_iff {k a s x} {w : World} : PushAt k a s x ↔ x = pushM k a w s := by
  unfold pushM; rw [bind_run]; refine items_iff fun l => ?_
  have h := setItems_iff (v := k) (l := l ++ [a.enc]) (s := s) (y := x) (k := fun s => (.ok (), s)) (w := w) (K := fun s => x = (.ok (), s)) fun _ => Iff.rfl
  rw [h]
  have : ∀ r : R Unit, (Then r fun _ s => (.ok (), s)) = r := by rintro ⟨_ | _, _⟩ <;> rfl
  rw [this]

/-- `O_RDONLY | O_NONBLOCK`, the numbers that the module has -/
def flagsM : M V := do
  match ← nameM "O_RDONLY" with
  | .int a => match ← nameM "O_NONBLOCK" with
    | .int b => if 0 ≤ a ∧ 0 ≤ b then return .int (a.toNat ||| b.toNat) else raise badShape
    | _ => raise badShape
  | _ => raise badShape
/-- For flags a and b of the platform, which are never negative -/
def FlagsAt (s : S) (x : R V) : Prop := OfName s "O_RDONLY" x fun a => (∀ i, a = .int i → OfName s "O_NONBLOCK" x fun b =>
    (∀ j, b = .int j → (0 ≤ i ∧ 0 ≤ j → x = (.ok (.int (i.toNat ||| j.toNat)), s)) ∧ (¬(0 ≤ i ∧ 0 ≤ j) → x = (.error badShape, s))) ∧ ((∀ j, b ≠ .int j) → x = (.error badShape, s))) ∧ ((∀ i, a ≠ .int i) → x = (.error badShape, s))
theorem flags_iff {s x} {w : World} : FlagsAt s x ↔ x = flagsM w s := by
  unfold flagsM; rw [bind_run]
  refine ofName_iff fun a => ?_
  cases a with
  | int i =>
    refine Iff.trans ⟨fun q => q.1 i rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e i)⟩⟩ ?_
    show _ ↔ x = Then (nameM "O_NONBLOCK" w s) _
    refine ofName_iff fun b => ?_
    cases b with
    | int j => exact Iff.trans ⟨fun q => q.1 j rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e j)⟩⟩ (by dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
    | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def noLinks : T × V := (cs "follow_symlinks", .bool false)
/-- `orig_st` and `topfd`; the first is there only when follow_symlinks was false then. -/
def openM (dirfd topname entry fl : V) : M (Option V × V) := do
  let o ← ifM fl (return none) (do return some (← if entry = .none then call "stat" [topname] [noLinks, (cs "dir_fd", dirfd)] else call "entry.stat" [entry] [noLinks]))
  let f ← flagsM
  let fd ← call "open" [topname, f] [(cs "dir_fd", dirfd)]
  return (o, fd)
def OpenAt (dirfd topname entry fl : V) (w : World) (s : S) (x : R (Option V × V)) : Prop :=
  let Rest (o : Option V) (s : S) : Prop := Got (FlagsAt s) x fun f s => On (w.ask "open" [topname, f] s [(cs "dir_fd", dirfd)]) x fun fd s => x = (.ok (o, fd), s)
  IsTrue fl w s x (Rest none) fun s => (entry = .none → On (w.ask "stat" [topname] s [(cs "follow_symlinks", .bool false), (cs "dir_fd", dirfd)]) x fun o => Rest (some o)) ∧ (¬entry = .none → On (w.ask "entry.stat" [entry] s [(cs "follow_symlinks", .bool false)]) x fun o => Rest (some o))
theorem open_iff {a b c d w s x} : OpenAt a b c d w s x ↔ x = openM a b c d w s := by
  unfold openM; rw [bind_run, then_ifM]
  have rest : ∀ o s, (Got (FlagsAt s) x fun f s => On (w.ask "open" [b, f] s [(cs "dir_fd", a)]) x fun fd s => x = (.ok (o, fd), s)) ↔ x = (do let f ← flagsM; let fd ← call "open" [b, f] [(cs "dir_fd", a)]; return (o, fd) : M (Option V × V)) w s :=
    fun o s => by simp only [bind_run, ask_run]; exact got_iff (fun _ => flags_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
  refine ifM_iff (fun _ => rest _ _) fun s => ?_
  simp only [bind_run, ite_run, then_ite, then_then, ask_run, pure_run, then_ok]
  exact if_iff (on_iff fun _ _ => rest _ _) (on_iff fun _ _ => rest _ _)
def noOrig : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'orig_st' where it is not associated with a value")
/-- orig_st, which is not there when follow_symlinks was true at first -/
def origM (o : Option V) : M V := match o with | some v => return v | none => raise noOrig
def Orig {β : Type} (o : Option V) (s : S) (x : R β) (K : V → Prop) : Prop := (∀ v, o = some v → K v) ∧ (o = none → x = (.error noOrig, s))
theorem orig_iff {β : Type} {o s} {x : R β} {K} {k : V → S → R β} {w : World} (h : ∀ v, K v ↔ x = k v s) : Orig o s x K ↔ x = Then (origM o w s) k := by
  cases o with
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e => (by cases e; exact (h v).2 q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- `path.samestat(orig_st, stat(topfd))` -/
def statM (orig : Option V) (topfd : V) : M Bool := do
  let f ← call "path.samestat"
  let o ← origM orig
  truthM (← call "call" [f, o, ← call "stat" [topfd]])
/-- Whether what was opened is what was looked at before, and for the root a directory -/
def sameM_ (isroot : V) (orig : Option V) (topfd : V) : M Bool := do
  let d ← ifM isroot (do truthM (← call "st.S_ISDIR" [← call ".st_mode" [← origM orig]])) (return true)
  if d = true then statM orig topfd else return false
def StatAt (orig : Option V) (topfd : V) (w : World) (s : S) (x : R Bool) : Prop := On (w.ask "path.samestat" [] s) x fun f s => Orig orig s x fun o =>
  On (w.ask "stat" [topfd] s) x fun n s => On (w.ask "call" [f, o, n] s) x fun a s => TruthAt a w s x
theorem stat_iff {o t w s x} : StatAt o t w s x ↔ x = statM o t w s := by
  unfold statM; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => orig_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => truth_iff
def SameAt (isroot : V) (orig : Option V) (topfd : V) (w : World) (s : S) (x : R Bool) : Prop :=
  IsTrue isroot w s x (fun s => Orig orig s x fun o => On (w.ask ".st_mode" [o] s) x fun m s => On (w.ask "st.S_ISDIR" [m] s) x fun d s => Got (TruthAt d w s) x fun d s => (d = true → StatAt orig topfd w s x) ∧ (¬d = true → x = (.ok false, s)))
    fun s => StatAt orig topfd w s x
theorem same_iff {i o t w s x} : SameAt i o t w s x ↔ x = sameM_ i o t w s := by
  unfold sameM_; rw [bind_run, then_ifM]
  refine ifM_iff (fun s => ?_) fun s => ?_
  · simp only [bind_run, ask_run, then_then]
    exact orig_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => truth_iff) fun _ _ => by simp only [ite_run]; exact if_iff stat_iff Iff.rfl
  · rw [pure_run, then_ok, if_pos rfl]; exact stat_iff

structure Listed where
  dirs : List V := []
  nondirs : List V := []
  entries : List V := []
def linkM (n e : V) (a : Listed) : M Listed := tryX (do ifM (← call "is_symlink" [e]) (return { a with nondirs := a.nondirs ++ [n] }) (return a)) ["OSError"] fun _ => return a
def sortM (keep : Bool) (n e : V) (a : Listed) : M Listed :=
  tryX (do ifM (← call "is_dir" [e]) (return { a with dirs := a.dirs ++ [n], entries := if keep = true then a.entries ++ [e] else a.entries }) (return { a with nondirs := a.nondirs ++ [n] })) ["OSError"] fun _ => linkM n e a
def listM_ (isbytes keep : Bool) (e : V) (a : Listed) : M Listed := do
  let n ← call ".name" [e]
  if isbytes = true then do sortM keep (← call "fsencode" [n]) e a else sortM keep n e a
/-- An entry that is a link is one of the others; when it is none, and when is_symlink gives an OSError, it is left out. -/
def LinkAt (n e : V) (a : Listed) (w : World) (s : S) (x : R Listed) : Prop := Tried (fun z => On (w.ask "is_symlink" [e] s) z fun d s => IsTrue d w s z (fun s => z = (.ok { a with nondirs := a.nondirs ++ [n] }, s)) fun s => z = (.ok a, s)) ["OSError"] x
  (fun _ s => x = (.ok a, s)) fun a s => x = (.ok a, s)
theorem link_iff {n e a w s x} : LinkAt n e a w s x ↔ x = linkM n e a w s := by
  unfold linkM; rw [try_run]
  exact tried_iff (fun z => on_iff fun _ _ => ifM_iff (a := pure { a with nondirs := a.nondirs ++ [n] }) (b := pure a) (fun _ => Iff.rfl) fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- A directory, with its entry when these are kept, or another one; an OSError of is_dir leads to the question whether it is a link. -/
def SortAt (keep : Bool) (n e : V) (a : Listed) (w : World) (s : S) (x : R Listed) : Prop := Tried (fun z => On (w.ask "is_dir" [e] s) z fun d s => IsTrue d w s z
    (fun s => (keep = true → z = (.ok ⟨a.dirs ++ [n], a.nondirs, a.entries ++ [e]⟩, s)) ∧ (¬keep = true → z = (.ok ⟨a.dirs ++ [n], a.nondirs, a.entries⟩, s))) fun s => z = (.ok ⟨a.dirs, a.nondirs ++ [n], a.entries⟩, s)) ["OSError"] x
  (fun _ s => LinkAt n e a w s x) fun a s => x = (.ok a, s)
theorem sort_iff {k n e a w s x} : SortAt k n e a w s x ↔ x = sortM k n e a w s := by
  unfold sortM; rw [try_run]
  refine tried_iff (fun z => on_iff fun _ _ => ifM_iff (a := pure { a with dirs := a.dirs ++ [n], entries := if k = true then a.entries ++ [e] else a.entries }) (b := pure { a with nondirs := a.nondirs ++ [n] }) (fun s => ?_) fun _ => Iff.rfl) (fun _ _ => link_iff) fun _ _ => Iff.rfl
  rw [pure_run]; cases k <;> simp
/-- One entry; for a top of bytes the name is encoded. -/
def ListAt (isbytes keep : Bool) (w : World) (e : V) (a : Listed) (s : S) (x : R Listed) : Prop := On (w.ask ".name" [e] s) x fun n s =>
  (isbytes = true → On (w.ask "fsencode" [n] s) x fun n s => SortAt keep n e a w s x) ∧ (¬isbytes = true → SortAt keep n e a w s x)
theorem list_iff {b k w e a s x} : ListAt b k w e a s x ↔ x = listM_ b k e a w s := by
  unfold listM_; simp only [bind_run, ask_run, ite_run]
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => sort_iff) sort_iff
/-- `stack.extend((_fwalk_walk, (False, topfd, toppath + name, name, entry)) for ...)`: one after the other, so that those before a failure are on the stack. -/
def extendM (stack topfd toppath : V) : List (V × V) → M V
  | [] => return .none
  | (name, entry) :: l => do
    let p ← plus toppath name
    pushM stack (.walk (.bool false) topfd p name entry)
    extendM stack topfd toppath l
def ExtendAt (stack topfd toppath : V) (w : World) : List (V × V) → S → R V → Prop
  | [], s, x => x = (.ok .none, s)
  | (name, entry) :: l, s, x => Got (Plus toppath name w s) x fun p s => Got (PushAt stack (.walk (.bool false) topfd p name entry) s) x fun _ s => ExtendAt stack topfd toppath w l s x
theorem extend_iff {k f t w} : ∀ l s x, ExtendAt k f t w l s x ↔ x = extendM k f t l w s
  | [], _, _ => Iff.rfl
  | (n, e) :: l, s, x => got_iff (fun _ => plus_iff) fun _ _ => got_iff (fun _ => push_iff) fun _ _ => extend_iff l _ _
/-- With what was listed: the tuple is given or put on the stack, and then the directories from the last to the first -/
def spreadM (stack topdown toppath topfd : V) (keep : Bool) (a : Listed) : M V := do
  let d ← newList a.dirs
  let f ← newList a.nondirs
  ifM topdown (do let _ ← call "yield" [tupleV [toppath, d, f, topfd]]; return ()) (pushM stack (.give toppath d f topfd))
  let join ← call "path.join"
  let e ← noneOf toppath
  let p ← call "call" [join, toppath, e]
  let l ← itemsM d
  inGenerator (extendM stack topfd p (if keep = true then l.reverse.zip a.entries.reverse else l.reverse.map fun n => (n, .none)))
/-- join is asked for after the yield. With keep the entries go with the names, else None; the names are those that the list has after the yield. -/
def SpreadAt (stack topdown toppath topfd : V) (keep : Bool) (a : Listed) (w : World) (s : S) (x : R V) : Prop := Got (NewList a.dirs w s) x fun d s => Got (NewList a.nondirs w s) x fun f s =>
  let Rest (s : S) : Prop := On (w.ask "path.join" [] s) x fun join s => Got (NoneOf toppath w s) x fun e s => On (w.ask "call" [join, toppath, e] s) x fun p s => Items d s x fun l =>
    (keep = true → Generated (ExtendAt stack topfd p w (l.reverse.zip a.entries.reverse) s) x) ∧ (¬keep = true → Generated (ExtendAt stack topfd p w (l.reverse.map fun n => (n, .none)) s) x)
  IsTrue topdown w s x (fun s => On (w.ask "yield" [tupleV [toppath, d, f, topfd]] s) x fun _ => Rest) fun s => Got (PushAt stack (.give toppath d f topfd) s) x fun _ => Rest
theorem spread_iff {k t p f b a w s x} : SpreadAt k t p f b a w s x ↔ x = spreadM k t p f b a w s := by
  unfold spreadM; simp only [bind_run]
  refine got_iff (fun _ => newList_iff) fun d s => got_iff (fun _ => newList_iff) fun g s => ?_
  have rest : ∀ s, (On (w.ask "path.join" [] s) x fun join s => Got (NoneOf p w s) x fun e s => On (w.ask "call" [join, p, e] s) x fun p s => Items d s x fun l =>
      (b = true → Generated (ExtendAt k f p w (l.reverse.zip a.entries.reverse) s) x) ∧ (¬b = true → Generated (ExtendAt k f p w (l.reverse.map fun n => (n, .none)) s) x)) ↔
      x = Then (call "path.join" [] [] w s) fun j s => Then (noneOf p w s) fun e s => Then (call "call" [j, p, e] [] w s) fun q s => Then (itemsM d w s) fun l s =>
        inGenerator (extendM k f q (if b = true then l.reverse.zip a.entries.reverse else l.reverse.map fun n => (n, .none))) w s := fun s =>
    on_iff fun _ _ => got_iff (fun _ => noneOf_iff) fun _ _ => on_iff fun _ _ => items_iff fun l => by
      cases b
      · exact ⟨fun q => (generated_iff fun _ => extend_iff _ _ _).1 (q.2 (by decide)), fun q => ⟨fun e => (by cases e), fun _ => (generated_iff fun _ => extend_iff _ _ _).2 q⟩⟩
      · exact ⟨fun q => (generated_iff fun _ => extend_iff _ _ _).1 (q.1 rfl), fun q => ⟨fun _ => (generated_iff fun _ => extend_iff _ _ _).2 q, fun e => absurd rfl e⟩⟩
  rw [then_ifM]
  exact ifM_iff (fun _ => by simp only [bind_run, then_then, ask_run, pure_run, then_ok]; exact on_iff fun _ s => rest s) fun _ => got_iff (fun _ => push_iff) fun _ s => rest s
/-- The directory behind topfd -/
def readM (n : Nat) (stack isbytes topdown fl toppath topfd : V) : M V := do
  let it ← call "scandir" [topfd]
  let keep ← ifM topdown (return false) (ifM fl (return false) (return true))
  let i ← call "iter" [it]
  let b ← truthM isbytes
  let a ← forNext (A := Listed) i (listM_ b keep) n {}
  spreadM stack topdown toppath topfd keep a
/-- Entries are kept only when it goes from the bottom and links are not followed. -/
def ReadAt (n : Nat) (stack : V) (isbytes : Bool) (topdown fl toppath topfd : V) (w : World) (s : S) (x : R V) : Prop := On (w.ask "scandir" [topfd] s) x fun it s =>
  let Rest (keep : Bool) (s : S) : Prop := On (w.ask "iter" [it] s) x fun i s => Got (ForNext i (ListAt isbytes keep w) w n {} s) x fun a s => SpreadAt stack topdown toppath topfd keep a w s x
  IsTrue topdown w s x (Rest false) fun s => IsTrue fl w s x (Rest false) (Rest true)
theorem read_iff {n k b t fl p f w s x} : ReadAt n k b t fl p f w s x ↔ x = readM n k (.bool b) t fl p f w s := by
  unfold readM; simp only [bind_run, ask_run]
  refine on_iff fun it s => ?_
  have rest : ∀ keep s, (On (w.ask "iter" [it] s) x fun i s => Got (ForNext i (ListAt b keep w) w n {} s) x fun a s => SpreadAt k t p f keep a w s x) ↔
      x = Then (w.ask "iter" [it] s) fun i s => Then (truthM (.bool b) w s) fun b s => Then (forNext (A := Listed) i (listM_ b keep) n {} w s) fun a s => spreadM k t p f keep a w s := fun keep s =>
    on_iff fun i s => by
      have : truthM (.bool b) w s = (.ok b, s) := by cases b <;> rfl
      rw [this]; exact got_iff (fun _ => forNext_iff (Body := ListAt b keep w) (body := listM_ b keep) (fun _ _ _ _ => list_iff) _ _ _ _) fun _ _ => spread_iff
  rw [then_ifM]
  refine ifM_iff (fun s => rest _ s) fun s => ?_
  rw [then_ifM]; exact ifM_iff (fun s => rest _ s) fun s => rest _ s
def stepM (n : Nat) (stack : V) (isbytes : Bool) (topdown onerror fl : V) : M V := do
  match ← popM stack with
  | .close fd => do let _ ← call "close" [fd]; return .none
  | .give p d f fd => do let _ ← call "yield" [tupleV [p, d, f, fd]]; return .none
  | .walk isroot dirfd toppath topname entry => fun w s => Else (openM dirfd topname entry fl w s) ["OSError"] (fun e s => (ifM isroot (raise e) (tellError onerror e >>= fun _ => return .none) : M V) w s) fun r s => (do
      pushM stack (.close r.2)
      ifM fl (readM n stack (.bool isbytes) topdown fl toppath r.2) (do
        if (← sameM_ isroot r.1 r.2) = true then readM n stack (.bool isbytes) topdown fl toppath r.2 else return .none) : M V) w s
/-- One step, for the last member of the stack: a descriptor is closed; a tuple is given; a directory is looked at and opened, below the descriptor of the one above it.
An OSError of this goes on for the root, else to onerror when there is one. The descriptor goes on the stack to be closed before anything else is asked. When links are not followed and it is another directory than the one that was looked at, or a root that is none, nothing more happens; else it is read. -/
def StepAt (n : Nat) (stack : V) (isbytes : Bool) (topdown onerror fl : V) (w : World) (s : S) (x : R V) : Prop := Got (PopAt stack s) x fun a s =>
  (∀ fd, a = .close fd → On (w.ask "close" [fd] s) x fun _ s => x = (.ok .none, s)) ∧
  (∀ p d f fd, a = .give p d f fd → On (w.ask "yield" [tupleV [p, d, f, fd]] s) x fun _ s => x = (.ok .none, s)) ∧
  ∀ isroot dirfd toppath topname entry, a = .walk isroot dirfd toppath topname entry → Tried (OpenAt dirfd topname entry fl w s) ["OSError"] x
    (fun e s => IsTrue isroot w s x (fun s => x = (.error e, s)) fun s => Got (TellError onerror e w s) x fun _ s => x = (.ok .none, s)) fun r s => Got (PushAt stack (.close r.2) s) x fun _ s =>
      IsTrue fl w s x (ReadAt n stack isbytes topdown fl toppath r.2 w · x) fun s => Got (SameAt isroot r.1 r.2 w s) x fun b s => (b = true → ReadAt n stack isbytes topdown fl toppath r.2 w s x) ∧ (¬b = true → x = (.ok .none, s))
theorem step_iff {n k b t o fl w s x} : StepAt n k b t o fl w s x ↔ x = stepM n k b t o fl w s := by
  unfold stepM; rw [bind_run]
  refine got_iff (fun _ => pop_iff) fun a s => ?_
  cases a with
  | close fd => exact Iff.trans ⟨fun q => q.1 fd rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e)⟩⟩ (on_iff fun _ _ => Iff.rfl)
  | give p d f fd => exact Iff.trans ⟨fun q => q.2.1 p d f fd rfl, fun q => ⟨fun _ e => (by cases e), fun _ _ _ _ e => (by cases e; exact q), fun _ _ _ _ _ e => (by cases e)⟩⟩ (on_iff fun _ _ => Iff.rfl)
  | walk r d p m e =>
    refine Iff.trans ⟨fun q => q.2.2 r d p m e rfl, fun q => ⟨fun _ e => (by cases e), fun _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e; exact q)⟩⟩ ?_
    refine tried_iff (fun _ => open_iff) (fun e s => ifM_iff (a := raise e) (b := tellError o e >>= fun _ => return V.none) (fun _ => Iff.rfl) fun s => got_iff (fun _ => tellError_iff) fun _ _ => Iff.rfl) fun q s => ?_
    rw [bind_run]
    refine got_iff (fun _ => push_iff) fun _ s => ifM_iff (fun _ => read_iff) fun s => ?_
    simp only [bind_run, ite_run]
    exact got_iff (fun _ => same_iff) fun _ _ => if_iff read_iff Iff.rfl
def fwalkStep (n : Nat) (stack : V) (isbytes : Bool) (topdown onerror fl : V) : M V := inGenerator (stepM n stack isbytes topdown onerror fl)
def FwalkStepAt (n : Nat) (stack : V) (isbytes : Bool) (topdown onerror fl : V) (w : World) (s : S) (y : R V) : Prop := Generated (StepAt n stack isbytes topdown onerror fl w s) y
theorem fwalkStep_iff {n k b t o fl w s x} : FwalkStepAt n k b t o fl w s x ↔ x = fwalkStep n k b t o fl w s := generated_iff fun _ => step_iff
theorem fwalkStep_le (n k b t o fl) : Le (fwalkStep n k b t o fl) (fwalkStep (n + 1) k b t o fl) := by
  have h : ∀ b p f, Le (readM n k b t fl p f) (readM (n + 1) k b t fl p f) := fun _ _ _ =>
    le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forNext_le _ _) fun _ => le_refl _
  refine le_gen (le_bind (le_refl _) fun a => ?_)
  cases a with
  | close _ => exact le_refl _
  | give _ _ _ _ => exact le_refl _
  | walk r d p m e =>
    intro w s q
    dsimp only at q ⊢
    rcases z : openM d m e fl w s with ⟨x | v, s'⟩
    · rfl
    · rw [z] at q
      exact le_bind (p := pushM k (.close v.2)) (le_refl _) (fun _ => le_ifM (h _ _ _) (le_bind (le_refl _) fun _ => le_ite (h _ _ _) (le_refl _))) w s' q

/-! ### fwalk -/
/-- `while stack: yield from _fwalk(...)` -/
def drainM (stack : V) (isbytes : Bool) (topdown onerror fl : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do if (← itemsM stack) = [] then return .none else let _ ← fwalkStep n stack isbytes topdown onerror fl; drainM stack isbytes topdown onerror fl n
def DrainAt (stack : V) (isbytes : Bool) (topdown onerror fl : V) (w : World) : Nat → S → R V → Prop
  | 0, s, x => x = (.error fuelX, s)
  | n + 1, s, x => Items stack s x fun l => (l = [] → x = (.ok .none, s)) ∧ (¬l = [] → Got (FwalkStepAt n stack isbytes topdown onerror fl w s) x fun _ s => DrainAt stack isbytes topdown onerror fl w n s x)
theorem drain_iff {k b t o fl w} : ∀ n s x, DrainAt k b t o fl w n s x ↔ x = drainM k b t o fl n w s
  | 0, _, _ => Iff.rfl
  | n + 1, s, x => by
    unfold DrainAt drainM; simp only [bind_run, ite_run]
    exact items_iff fun _ => if_iff Iff.rfl (got_iff (fun _ => fwalkStep_iff) fun _ _ => drain_iff n _ _)
theorem drain_le {k b t o fl} : ∀ n, Le (drainM k b t o fl n) (drainM k b t o fl (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (fwalkStep_le _ _ _ _ _ _) fun _ => drain_le n)
/-- `while stack: action, value = stack.pop(); if action == _fwalk_close: close(value)`; m is the number of members. -/
def sweepM (stack : V) : Nat → M V
  | 0 => return .none
  | m + 1 => do
    match ← popM stack with
    | .close fd => do let _ ← call "close" [fd]; sweepM stack m
    | _ => sweepM stack m
/-- From the last to the first, each descriptor is closed; an exception of close ends this, and the others stay open. -/
def SweepAt (stack : V) (w : World) : Nat → S → R V → Prop
  | 0, s, x => x = (.ok .none, s)
  | m + 1, s, x => Got (PopAt stack s) x fun a s => (∀ fd, a = .close fd → On (w.ask "close" [fd] s) x fun _ s => SweepAt stack w m s x) ∧ ((∀ fd, a ≠ .close fd) → SweepAt stack w m s x)
theorem sweep_iff {k w} : ∀ m s x, SweepAt k w m s x ↔ x = sweepM k m w s
  | 0, _, _ => Iff.rfl
  | m + 1, s, x => by
    unfold SweepAt sweepM; rw [bind_run]
    refine got_iff (fun _ => pop_iff) fun a s => ?_
    cases a with
    | close fd => exact Iff.trans ⟨fun q => q.1 fd rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e fd)⟩⟩ (on_iff fun _ _ => sweep_iff m _ _)
    | _ => exact Iff.trans ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ (sweep_iff m _ _)
def isFuel (r : R V) : Bool := match r.1 with | .error e => decide (e = fuelX) | .ok _ => false
theorem isFuel_iff {r : R V} : isFuel r = true ↔ r.1 = .error fuelX := by rcases r with ⟨e | a, s⟩ <;> simp [isFuel]
/-- `try: ... finally: sweep`, where an end of the turns is no end of the run -/
def atEnd (stack : V) (r : R V) (w : World) : R V := if isFuel r = true then r else Then ((do sweepM stack (← itemsM stack).length : M V) w r.2) fun _ s => (r.1, s)
def AtEnd (stack : V) (P : R V → Prop) (w : World) (x : R V) : Prop := ∀ r, P r → (isFuel r = true → x = r) ∧ (¬isFuel r = true → Items stack r.2 x fun l => Got (SweepAt stack w l.length r.2) x fun _ s => x = (r.1, s))
theorem atEnd_iff {k w} {P : R V → Prop} {r x : R V} (h : ∀ z, P z ↔ z = r) : AtEnd k P w x ↔ x = atEnd k r w := by
  have z : ((isFuel r = true → x = r) ∧ (¬isFuel r = true → Items k r.2 x fun l => Got (SweepAt k w l.length r.2) x fun _ s => x = (r.1, s))) ↔ x = atEnd k r w := by
    unfold atEnd; rw [bind_run, then_then]
    exact if_iff Iff.rfl (items_iff fun _ => got_iff (fun _ => sweep_iff _ _ _) fun _ _ => Iff.rfl)
  exact ⟨fun l => z.1 (l _ ((h _).2 rfl)), fun l q hq => by rw [(h q).1 hq]; exact z.2 l⟩
def isBytesM (v : V) : M Bool := if known v = true then return false else do truthM (← call "isinstance" [v, .meth (cs "bytes")])
def IsBytesAt (v : V) (w : World) (s : S) (x : R Bool) : Prop := (known v = true → x = (.ok false, s)) ∧ (¬known v = true → On (w.ask "isinstance" [v, .meth (cs "bytes")] s) x fun b s => TruthAt b w s x)
theorem isBytes_iff {v w s x} : IsBytesAt v w s x ↔ x = isBytesM v w s := by unfold isBytesM; simp only [ite_run, bind_run, ask_run]; exact if_iff Iff.rfl (on_iff fun _ _ => truth_iff)
def fwalk (n : Nat) (top topdown onerror fl dirfd : V) : M V := inGenerator do
  let _ ← call "sys.audit" [st "os.fwalk", top, topdown, onerror, fl, dirfd]
  let t ← call "fspath" [top]
  let k ← newList [Act.enc (.walk (.bool true) dirfd t t .none)]
  let b ← isBytesM t
  fun w s => atEnd k (drainM k b topdown onerror fl n w s) w
/-- The stack begins with the root, which is opened below dir_fd. However the run ends, all descriptors that are on the stack then are closed, and nothing else that is there is done. -/
def FwalkAt (n : Nat) (top topdown onerror fl dirfd : V) (w : World) (s : S) (y : R V) : Prop := Generated (fun y => On (w.ask "sys.audit" [st "os.fwalk", top, topdown, onerror, fl, dirfd] s) y fun _ s =>
  On (w.ask "fspath" [top] s) y fun t s => Got (NewList [Act.enc (.walk (.bool true) dirfd t t .none)] w s) y fun k s => Got (IsBytesAt t w s) y fun b s => AtEnd k (DrainAt k b topdown onerror fl w n s) w y) y
theorem fwalk_iff {n a b c d e w s y} : FwalkAt n a b c d e w s y ↔ y = fwalk n a b c d e w s := by
  refine generated_iff fun x => ?_
  simp only [bind_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => newList_iff) fun _ _ => got_iff (fun _ => isBytes_iff) fun _ _ => atEnd_iff fun _ => drain_iff _ _ _
theorem fwalk_le (n a b c d e) : Le (fwalk n a b c d e) (fwalk (n + 1) a b c d e) := by
  refine le_gen (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun k => le_bind (le_refl _) fun g => fun w s q => ?_)
  by_cases z : (drainM k g b c d n w s).1 = .error fuelX
  · unfold atEnd at q; rw [if_pos (isFuel_iff.2 z)] at q; exact absurd z q
  · rw [drain_le n w s z]
def fwalkA (n : Nat) (top topdown onerror fl dirfd : Option V) : M V := fwalk n (dflt top (st ".")) (dflt topdown (.bool true)) (dflt onerror .none) (dflt fl (.bool false)) (dflt dirfd .none)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
