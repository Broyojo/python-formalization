import PyLean.TextLibs.Mb.Single

/-!
Statements about `_singlefileMailbox` of Lib/mailbox.py:636-831, CPython 3.15.2: what each method does step by step, with every exception, and that only the mirrored body does this.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-- What happens after an exception, and after a value: with the mailbox and the outside as they are then -/
abbrev Eh (U F : Type) := PyExc → Sf F × U → Prop
abbrev Kt (U F α : Type) := α → Sf F × U → Prop
section
variable {U F : Type} {W : SfW U F} {h : Eh U F} {s : Sf F × U}
/-- `_toc`, or the exception `e` if it is None -/
def TocIs (e : PyExc) (h : Eh U F) (s : Sf F × U) (k : Kt U F Toc) : Prop := match s.1.toc with | some l => k l s | none => h e s
theorem toc_iff {e : PyExc} {k : Kt U F Toc} : Tries (tocOr (U := U) e s) k h ↔ TocIs e h s k := by
  unfold tocOr TocIs; rw [tries_bind, tries_self]; cases s.1.toc with | none => exact tries_raise | some l => exact tries_pure
/-- KeyError with the text "No message with key: " and the key; a tuple of another length than 1 cannot be written so, which is a TypeError. -/
def MissIs (key : Key) (h : Eh U F) (s : Sf F × U) : Prop := Val h (keyError key) s h
/-- The table is made if there is none. Without a key nothing more; else the entry of the key, or a KeyError; of the hash of the key only a KeyError becomes this one, any other goes on. -/
def LookupIs (W : SfW U F) (gen : SM U F Unit) (key : Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F (Option Ent)) : Prop :=
  let find := fun s => if key = .none_ then k none s else TocIs (noNone "is not subscriptable") h s fun l s => match key with
    | .bad e _ => if W.isA "KeyError" e = true then MissIs key h s else h e s
    | _ => match lookK l key with | some x => k (some x) s | none => MissIs key h s
  if s.1.toc = none then Go h gen s fun _ s => find s else find s
theorem miss_iff {α : Type} {key : Key} {k : Kt U F α} : Tries ((do raise (← lift (keyError key)) : SM U F α) s) k h ↔ MissIs key h s := by
  unfold MissIs; rw [tries_bind, tries_lift]; exact val_congr (fun _ _ => tries_raise) fun _ _ => Iff.rfl
theorem lookup_iff {gen : SM U F Unit} {key : Key} {k : Kt U F (Option Ent)} : Tries (lookup W gen key s) k h ↔ LookupIs W gen key h s k := by
  have e : ∀ s : Sf F × U, Tries ((if key = .none_ then return none else do
      let l ← tocOr (noNone "is not subscriptable")
      match key with
      | .bad e t => if W.isA "KeyError" e = true then raise (← lift (keyError key)) else raise e
      | _ => match lookK l key with
        | some x => return some x
        | none => raise (← lift (keyError key)) : SM U F (Option Ent)) s) k h ↔ (if key = .none_ then k none s else TocIs (noNone "is not subscriptable") h s fun l s => match key with
    | .bad e _ => if W.isA "KeyError" e = true then MissIs key h s else h e s
    | _ => match lookK l key with | some x => k (some x) s | none => MissIs key h s) := by
    intro s; rw [tries_ite]; refine ite_iff tries_pure ?_
    rw [tries_bind, toc_iff]; unfold TocIs; cases s.1.toc with
    | none => exact Iff.rfl
    | some l =>
      dsimp only; cases key with
      | bad e t => dsimp only; rw [tries_ite]; exact ite_iff miss_iff tries_raise
      | _ => dsimp only; cases lookK l _ with | none => exact miss_iff | some x => exact tries_pure
  unfold lookup LookupIs; rw [tries_bind, tries_self, tries_ite]
  refine ite_iff ?_ (e s)
  rw [tries_bind]; exact tries_congr (fun _ s => e s) fun _ _ => Iff.rfl
/-- The end of the file is the place `before`. If the table is empty and nothing is pending, `_pre_mailbox_hook`. Then `_pre_message_hook`, `_install_message` and `_post_message_hook`: any exception of these three cuts the file back to `before` and goes on, unless the cutting raises. Then flush, and `_file_length` is where the file is. -/
def AppendIs (W : SfW U F) (H : Hooks U F) (m : In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Ent) : Prop :=
  Out h (W.seek s.1.file 0 (some 2)) s fun _ s => Out h (W.tell s.1.file) s fun before s => TocIs (.typeError "object of type 'NoneType' has no len()") h s fun l s =>
    let bad : Eh U F := fun e s => Out h (W.truncate s.1.file before) s fun _ s => h e s
    let rest := fun s : Sf F × U => Go bad (H.preMsg s.1.file) s fun _ s => Go bad (H.install m) s fun r s => Go bad (H.postMsg s.1.file) s fun _ s =>
      Out h (W.flush s.1.file) s fun _ s => Out h (W.tell s.1.file) s fun p s => k r ({ s.1 with length := some p }, s.2)
    if l = [] ∧ s.1.pending = false then Go h (H.pre s.1.file) s fun _ s => rest s else rest s
theorem append_iff {H : Hooks U F} {m : In} {k : Kt U F Ent} : Tries (appendMsg W H m s) k h ↔ AppendIs W H m h s k := by
  unfold appendMsg AppendIs; pushO [toc_iff, tries_catch, ite_true]
/-- `_lookup()`, `_append_message`, and its place under the key `_next_key`, which is given back and grows by 1; `_pending_sync` is set. -/
def AddIs (W : SfW U F) (H : Hooks U F) (m : In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Int) : Prop :=
  LookupIs W H.gen .none_ h s fun _ s => AppendIs W H m h s fun e s => TocIs (noNone "does not support item assignment") h s fun l s =>
    k s.1.next ({ s.1 with toc := some (putK l (.n s.1.next) e), next := s.1.next + 1, sync := true }, s.2)
theorem add_iff {H : Hooks U F} {m : In} {k : Kt U F Int} : Tries (sfAdd W H m s) k h ↔ AddIs W H m h s k := by
  unfold sfAdd AddIs; pushO [toc_iff, lookup_iff, append_iff, Int.add_sub_cancel]
/-- `_lookup(key)`; the entry is taken out and `_pending` is set. The key None passes `_lookup` and is a KeyError(None) then, unless something is stored under it. -/
def RemoveIs (W : SfW U F) (gen : SM U F Unit) (key : Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  LookupIs W gen key h s fun _ s => TocIs (noNone "does not support item deletion") h s fun l s =>
    if lookK l key = none then h (.named "KeyError" "None") s else k () ({ s.1 with toc := some (l.filter fun p => p.1 ≠ key), pending := true }, s.2)
theorem remove_iff {gen : SM U F Unit} {key : Key} {k : Kt U F Unit} : Tries (sfRemove W gen key s) k h ↔ RemoveIs W gen key h s k := by
  unfold sfRemove RemoveIs; pushO [toc_iff, lookup_iff, delK, Option.isNone_iff_eq_none]
/-- `_lookup(key)`, `_append_message`, and its place under the key: where the key was, or at the end for a None that is new. `_pending` is set. -/
def SetIs (W : SfW U F) (H : Hooks U F) (a : Key × In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  LookupIs W H.gen a.1 h s fun _ s => AppendIs W H a.2 h s fun e s => TocIs (noNone "does not support item assignment") h s fun l s =>
    k () ({ s.1 with toc := some (putK l a.1 e), pending := true }, s.2)
theorem setitem_iff {H : Hooks U F} {a : Key × In} {k : Kt U F Unit} : Tries (sfSet W H a.1 a.2 s) k h ↔ SetIs W H a h s k := by
  unfold sfSet SetIs; pushO [toc_iff, lookup_iff, append_iff]
def KeysIs (W : SfW U F) (gen : SM U F Unit) (h : Eh U F) (s : Sf F × U) (k : Kt U F (List Key)) : Prop :=
  LookupIs W gen .none_ h s fun _ s => TocIs (.named "AttributeError" "'NoneType' object has no attribute 'keys'") h s fun l s => k (l.map (·.1)) s
theorem keys_iff {gen : SM U F Unit} {k : Kt U F (List Key)} : Tries (sfKeys W gen s) k h ↔ KeysIs W gen h s k := by unfold sfKeys KeysIs; pushO [toc_iff, lookup_iff]
/-- Whether the key is in the table; an exception of its hash goes on. -/
def HasIs (W : SfW U F) (gen : SM U F Unit) (key : Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F Bool) : Prop :=
  LookupIs W gen .none_ h s fun _ s => TocIs (.typeError "argument of type 'NoneType' is not a container or iterable") h s fun l s => match key with
    | .bad e _ => h e s | _ => k (l.any fun p => p.1 = key) s
theorem lookK_some {β : Type} {l : List (Key × β)} {key : Key} : (lookK l key).isSome = l.any fun p => p.1 = key := by
  unfold lookK; rw [Option.isSome_map]; induction l with
  | nil => rfl
  | cons p l ih => rw [List.find?_cons, List.any_cons]; by_cases c : p.1 = key <;> simp [c, ih]
theorem has_iff {gen : SM U F Unit} {key : Key} {k : Kt U F Bool} : Tries (sfHas W gen key s) k h ↔ HasIs W gen key h s k := by
  have e : ∀ (l : Toc) (s : Sf F × U), Tries ((match key with | .bad e _ => raise e | _ => return (lookK l key).isSome : SM U F Bool) s) k h ↔ (match key with | .bad e _ => h e s | _ => k (l.any fun p => p.1 = key) s) := by
    intro l s; cases key <;> dsimp only <;> first | exact tries_raise | (rw [tries_pure, lookK_some])
  unfold sfHas HasIs; pushO [toc_iff, lookup_iff]
  exact iff_of_eq (congrArg _ (funext fun _ => funext fun s => congrArg _ (funext fun l => funext fun s => propext (e l s))))
def LenIs (W : SfW U F) (gen : SM U F Unit) (h : Eh U F) (s : Sf F × U) (k : Kt U F Nat) : Prop :=
  LookupIs W gen .none_ h s fun _ s => TocIs (.typeError "object of type 'NoneType' has no len()") h s fun l s => k l.length s
theorem len_iff {gen : SM U F Unit} {k : Kt U F Nat} : Tries (sfLen W gen s) k h ↔ LenIs W gen h s k := by unfold sfLen LenIs; pushO [toc_iff, lookup_iff]
/-- `_lock_file` of the file with the dot lock, step for step as in `LockIs`, unless it is locked; then `_locked` is set. After an exception it is as before. -/
def SfLockIs (W : SfW U F) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  if s.1.locked = true then k () s else LockIs W.toLkW s.1.file true (fun e u => h e (s.1, u)) s.2 fun _ u => k () ({ s.1 with locked := true }, u)
theorem sfLock_iff {k : Kt U F Unit} : Tries (sfLock W s) k h ↔ SfLockIs W h s k := by
  unfold sfLock SfLockIs; rw [tries_bind, tries_self, tries_ite]; refine Taf.ite_swap' (by simp) ?_ tries_pure
  rw [tries_bind, tries_self, tries_bind, tries_low]; unfold Ta.Out; rw [lock_iff]; exact iff_of_eq (congrArg _ (funext fun _ => funext fun _ => propext tries_set))
def SfUnlockIs (W : SfW U F) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  if s.1.locked = true then UnlockIs W.toLkW s.1.file (fun e u => h e (s.1, u)) s.2 fun _ u => k () ({ s.1 with locked := false }, u) else k () s
theorem sfUnlock_iff {k : Kt U F Unit} : Tries (sfUnlock W s) k h ↔ SfUnlockIs W h s k := by
  unfold sfUnlock SfUnlockIs; rw [tries_bind, tries_self, tries_ite]; refine ite_iff ?_ tries_pure
  rw [tries_bind, tries_self, tries_bind, tries_low]; unfold Ta.Out; rw [unlock_iff]; exact iff_of_eq (congrArg _ (funext fun _ => funext fun _ => propext tries_set))

/-! ### flush -/

/-- From where the file `f` is: read at most 4096 bytes and no more than up to `stop`, by what `tell` gives; write them to `g`; until a read gives nothing. -/
def CopyIs (W : SfW U F) (f g : F) (stop : Int) (h : PyExc → U → Prop) (k : Unit → U → Prop) : Nat → U → Prop
  | 0, u => h .modelFuel u
  | n + 1, u => Go h (W.tell f) u fun p u => Go h (W.read f (min 4096 (stop - p))) u fun b u => if b = [] then k () u else Go h (W.write g b) u fun _ u => CopyIs W f g stop h k n u
theorem copy_iff {f g : F} {stop : Int} {h : PyExc → U → Prop} {k : Unit → U → Prop} : ∀ {n : Nat} {u : U}, Tries (copyMsg W f g stop n u) k h ↔ CopyIs W f g stop h k n u
  | 0, _ => tries_raise
  | n + 1, _ => by unfold copyMsg CopyIs; pushO [copy_iff]
/-- For each key in this order: seek to its start, `_pre_message_hook` of the new file, its bytes, `_post_message_hook`; the new place is from after the first hook to before the second. The entry is looked up in the table as it is then. -/
def CopyAllIs (W : SfW U F) (H : Hooks U F) (n : Nat) (g : F) (h : Eh U F) (k : Kt U F Toc) : List Key → Toc → Sf F × U → Prop
  | [], new, s => k new s
  | a :: l, new, s => TocIs (noNone "is not subscriptable") h s fun old s => match lookK old a with
    | none => Val h (keyText a) s fun t s => h (.named "KeyError" (Zf.str t)) s
    | some e => Out h (W.seek s.1.file e.1 none) s fun _ s => Go h (H.preMsg g) s fun _ s => Out h (W.tell g) s fun p s =>
        CopyIs W s.1.file g e.2 (fun e u => h e (s.1, u)) (fun _ u => Out h (W.tell g) (s.1, u) fun q s => Go h (H.postMsg g) s fun _ s => CopyAllIs W H n g h k l (putK new a (p, q)) s) n s.2
theorem copyAll_iff {H : Hooks U F} {n : Nat} {g : F} {k : Kt U F Toc} : ∀ {l : List Key} {new : Toc} {s : Sf F × U}, Tries (copyAll W H n g l new s) k h ↔ CopyAllIs W H n g h k l new s
  | [], _, _ => tries_pure
  | a :: l, new, s => by
    unfold copyAll CopyAllIs; rw [tries_bind, toc_iff]; unfold TocIs; cases s.1.toc with
    | none => exact Iff.rfl
    | some old =>
      dsimp only; cases lookK old a with
      | none => pushO []
      | some e => dsimp only; pushO [copyAll_iff, copy_iff]
/-- `_pre_mailbox_hook` of the new file, then the messages in the order of the sorted keys; `_file_length` is where the new file is then. -/
def FillNewIs (W : SfW U F) (H : Hooks U F) (n : Nat) (g : F) (h : Eh U F) (s : Sf F × U) (k : Kt U F Toc) : Prop :=
  Go h (H.pre g) s fun _ s => TocIs (.named "AttributeError" "'NoneType' object has no attribute 'keys'") h s fun l s => Val h (sortKeys (l.map (·.1))) s fun l s =>
    CopyAllIs W H n g h (fun new s => Out h (W.tell g) s fun p s => k new ({ s.1 with length := some p }, s.2)) l [] s
theorem fillNew_iff {H : Hooks U F} {n : Nat} {g : F} {k : Kt U F Toc} : Tries (fillNew W H n g s) k h ↔ FillNewIs W H n g h s k := by unfold fillNew FillNewIs; pushO [toc_iff, copyAll_iff]
/-- The new file gets the mode of the old one, and its owner, where an OSError or AttributeError is dropped; it is renamed to the path. After a FileExistsError of that the old file is removed first, and it is renamed again. -/
def SwapIs (W : SfW U F) (g : F) (path : T) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  Go h (W.stat path) u fun i u => Go h (W.chmod (W.nameOf g) i.1) u fun _ u =>
    let ren := fun u => Tries (W.rename (W.nameOf g) path u) k fun e u => if W.isA "FileExistsError" e = true then Go h (W.remove path) u fun _ u => Go h (W.rename (W.nameOf g) path) u k else h e u
    Tries (W.chown (W.nameOf g) i.2.1 i.2.2 u) (fun _ u => ren u) fun e u => if W.isA "AttributeError" e = true ∨ W.isA "OSError" e = true then ren u else h e u
theorem swap_iff {g : F} {path : T} {h : PyExc → U → Prop} {u : U} {k : Unit → U → Prop} : Tries (swapIn W g path u) k h ↔ SwapIs W g path h u k := by unfold swapIn SwapIs; pushO [tries_catch, Bool.or_eq_true]
/-- With nothing pending: `_sync_flush` if `_pending_sync` is set, which is cleared then.
Else: a table of None is an AssertionError. The end of the file must be at `_file_length`, or it is an ExternalClashError with both. A temporary file is made and filled; any exception while it is filled closes and removes it and goes on. It is synced and closed, the old file is closed, the new one takes its place, which is opened again with rb+. The table is the new one, and nothing is pending. If the mailbox is locked, the new file is locked, without the dot lock. -/
def SfFlushIs (W : SfW U F) (H : Hooks U F) (n : Nat) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  if s.1.pending = false then
    if s.1.sync = true then SyncIs W.toLkW false s.1.file (fun e u => h e (s.1, u)) s.2 fun _ u => k () ({ s.1 with sync := false }, u) else k () s
  else if s.1.toc = none then h (.assertionError "") s else
    Out h (W.seek s.1.file 0 (some 2)) s fun _ s => Out h (W.tell s.1.file) s fun cur s =>
      match s.1.length with
      | none => h (.typeError "format argument 1: %i requires a real number, not NoneType") s
      | some l => if l ≠ cur then h (.named "ExternalClashError" (Zf.str (cs "Size of mailbox file changed (expected " ++ Zf.dec l ++ cs ", found " ++ Zf.dec cur ++ cs ")"))) s else
          TemporaryIs W.toLkW s.1.path (fun e u => h e (s.1, u)) s.2 fun g u =>
            FillNewIs W H n g (fun e s => Out h (W.close g) s fun _ s => Out h (W.remove (W.nameOf g)) s fun _ s => h e s) (s.1, u) fun new s =>
              let h' := fun e u => h e (s.1, u)
              SyncIs W.toLkW true g h' s.2 fun _ u => Go h' (W.close s.1.file) u fun _ u => SwapIs W g s.1.path h' u fun _ u => Go h' (W.openF s.1.path (cs "rb+")) u fun f u =>
                let s : Sf F × U := ({ s.1 with file := f, toc := some new, pending := false, sync := false }, u)
                if s.1.locked = true then LockIs W.toLkW f false (fun e u => h e (s.1, u)) s.2 fun _ u => k () (s.1, u) else k () s
theorem sfFlush_iff {H : Hooks U F} {n : Nat} {k : Kt U F Unit} : Tries (sfFlush W H n s) k h ↔ SfFlushIs W H n h s k := by
  unfold sfFlush SfFlushIs; rw [tries_bind, tries_self, tries_ite]
  refine ite_iff (by pushO [flush_iff]) ?_
  rw [tries_bind, tries_self, tries_ite]; refine ite_iff (by rw [tries_bind]; exact tries_raise) ?_
  pushO []
  refine tries_congr (fun _ u => tries_congr (fun cur u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases e : s.1.length with
  | none => simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true, tries_bind, tries_raise]
  | some l =>
    by_cases c : l = cur
    · simp only [c, ne_eq, not_true_eq_false, ite_false]; pushO [temporary_iff, tries_catch, fillNew_iff, if_true, sclose_iff, swap_iff, lock_iff]
    · simp only [ne_eq, Option.some.injEq, c, not_false_eq_true, ite_true, tries_bind, tries_raise, clash]
/-- `flush()`, `unlock()` if it is locked, and `close()` of the file: each is done also after an exception of the one before, and the last exception goes out. -/
def SfCloseIs (W : SfW U F) (H : Hooks U F) (n : Nat) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  let shut := fun (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) => Out h (W.close s.1.file) s k
  let free := fun (s : Sf F × U) (k : Sf F × U → Prop) => SfUnlockIs W (fun e s => shut h s fun _ s => h e s) s fun _ s => shut h s fun _ s => k s
  SfFlushIs W H n (fun e s => free s fun s => h e s) s fun a s => free s fun s => k a s
theorem sfClose_iff {H : Hooks U F} {n : Nat} {k : Kt U F Unit} : Tries (sfClose W H n s) k h ↔ SfCloseIs W H n h s k := by
  have u : ∀ {s : Sf F × U} {h : Eh U F} {k : Kt U F Unit}, Tries ((do if (← self_).locked = true then sfUnlock W : SM U F Unit) s) k h ↔ SfUnlockIs W h s k := by
    intro s h k; rw [tries_bind, tries_self, tries_ite]; unfold SfUnlockIs; by_cases c : s.1.locked = true
    · rw [ite_eq_left c, sfUnlock_iff]; unfold SfUnlockIs; exact Iff.rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact tries_pure
  unfold sfClose SfCloseIs; pushO [u, sfFlush_iff]
/-- `Mailbox.__init__`, then `open(path, 'rb+')`. After an OSError: ENOENT opens it with wb+ if `create`, else it is a NoSuchMailboxError with the path; EACCES and EROFS open it with rb; any other goes on. A new object without a table, with nothing pending and not locked. -/
def InitIs (W : SfW U F) (a : T × Option Nat × Bool) (h : PyExc → U → Prop) (u : U) (k : Sf F → U → Prop) : Prop :=
  Go h (W.box.expanduser a.1) u fun p u => Go h (W.box.abspath p) u fun p u =>
    let ok := fun f u => k { path := p, factory := a.2.1, file := f, toc := none, next := 0, pending := false, sync := false, locked := false, length := none } u
    Tries (W.openF p (cs "rb+") u) ok fun e u =>
      if W.isA "OSError" e = true then
        if W.errno "ENOENT" e = true then if a.2.2 = true then Go h (W.openF p (cs "wb+")) u ok else h (.named "NoSuchMailboxError" (Zf.str p)) u
        else if W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true then Go h (W.openF p (cs "rb")) u ok else h e u
      else h e u
theorem init_iff {a : T × Option Nat × Bool} {h : PyExc → U → Prop} {u : U} {k : Sf F → U → Prop} : Tries (sfInit W a.1 a.2.1 a.2.2 u) k h ↔ InitIs W a h u k := by
  unfold sfInit InitIs boxInit noSuch; pushO [tries_catch]
end

/-- Only the function `g` does these steps, for every outside and every state. -/
def SfOnly {A : Type → Type → Type} {α : Type → Type → Type} (Steps : ∀ {U F : Type}, SfW U F → A U F → Eh U F → Sf F × U → Kt U F (α U F) → Prop) (g : ∀ {U F : Type}, SfW U F → A U F → SM U F (α U F)) : Prop :=
  ∀ (U F : Type) (W : SfW U F), Only (fun a s R => Steps W a (Err R) s (Ret R)) (g W)
macro "runs" t:term : tactic => `(tactic| (intro _ _ _ _ _ _; rw [run_iff]; exact ($t).symm))
/-- The methods of `_singlefileMailbox` with the hooks of a derived class as they are given -/
structure SfFns where
  init : ∀ {U F : Type}, SfW U F → T × Option Nat × Bool → M U (Sf F) := fun W a => sfInit W a.1 a.2.1 a.2.2
  lookup : ∀ {U F : Type}, SfW U F → SM U F Unit × Key → SM U F (Option Ent) := fun W a => Mb.lookup W a.1 a.2
  append : ∀ {U F : Type}, SfW U F → Hooks U F × In → SM U F Ent := fun W a => appendMsg W a.1 a.2
  add : ∀ {U F : Type}, SfW U F → Hooks U F × In → SM U F Int := fun W a => sfAdd W a.1 a.2
  remove : ∀ {U F : Type}, SfW U F → SM U F Unit × Key → SM U F Unit := fun W a => sfRemove W a.1 a.2
  set : ∀ {U F : Type}, SfW U F → Hooks U F × Key × In → SM U F Unit := fun W a => sfSet W a.1 a.2.1 a.2.2
  keys : ∀ {U F : Type}, SfW U F → SM U F Unit → SM U F (List Key) := fun W a => sfKeys W a
  has : ∀ {U F : Type}, SfW U F → SM U F Unit × Key → SM U F Bool := fun W a => sfHas W a.1 a.2
  len : ∀ {U F : Type}, SfW U F → SM U F Unit → SM U F Nat := fun W a => sfLen W a
  lock : ∀ {U F : Type}, SfW U F → Unit → SM U F Unit := fun W _ => sfLock W
  unlock : ∀ {U F : Type}, SfW U F → Unit → SM U F Unit := fun W _ => sfUnlock W
  flush : ∀ {U F : Type}, SfW U F → Hooks U F × Nat → SM U F Unit := fun W a => sfFlush W a.1 a.2
  close : ∀ {U F : Type}, SfW U F → Hooks U F × Nat → SM U F Unit := fun W a => sfClose W a.1 a.2
  pre : ∀ {U F : Type}, F → SM U F Unit := noHook
  preMsg : ∀ {U F : Type}, F → SM U F Unit := noHook
  postMsg : ∀ {U F : Type}, F → SM U F Unit := noHook
/-- What each method does. The three hooks of the class itself do nothing and give None. -/
structure SfSpec (G : SfFns) : Prop where
  init : ∀ (U F : Type) (W : SfW U F), Only (fun a u R => InitIs W a (Err R) u (Ret R)) (G.init W)
  lookup : SfOnly (A := fun U F => SM U F Unit × Key) (α := fun _ _ => Option Ent) (fun W a => LookupIs W a.1 a.2) G.lookup
  append : SfOnly (A := fun U F => Hooks U F × In) (α := fun _ _ => Ent) (fun W a => AppendIs W a.1 a.2) G.append
  add : SfOnly (A := fun U F => Hooks U F × In) (α := fun _ _ => Int) (fun W a => AddIs W a.1 a.2) G.add
  remove : SfOnly (A := fun U F => SM U F Unit × Key) (α := fun _ _ => Unit) (fun W a => RemoveIs W a.1 a.2) G.remove
  set : SfOnly (A := fun U F => Hooks U F × Key × In) (α := fun _ _ => Unit) (fun W a => SetIs W a.1 a.2) G.set
  keys : SfOnly (A := fun U F => SM U F Unit) (α := fun _ _ => List Key) KeysIs G.keys
  has : SfOnly (A := fun U F => SM U F Unit × Key) (α := fun _ _ => Bool) (fun W a => HasIs W a.1 a.2) G.has
  len : SfOnly (A := fun U F => SM U F Unit) (α := fun _ _ => Nat) LenIs G.len
  lock : SfOnly (A := fun _ _ => Unit) (α := fun _ _ => Unit) (fun W _ => SfLockIs W) G.lock
  unlock : SfOnly (A := fun _ _ => Unit) (α := fun _ _ => Unit) (fun W _ => SfUnlockIs W) G.unlock
  flush : SfOnly (A := fun U F => Hooks U F × Nat) (α := fun _ _ => Unit) (fun W a => SfFlushIs W a.1 a.2) G.flush
  close : SfOnly (A := fun U F => Hooks U F × Nat) (α := fun _ _ => Unit) (fun W a => SfCloseIs W a.1 a.2) G.close
  pre : ∀ (U F : Type) (f : F) (s : Sf F × U), G.pre f s = (.ok (), s)
  preMsg : ∀ (U F : Type) (f : F) (s : Sf F × U), G.preMsg f s = (.ok (), s)
  postMsg : ∀ (U F : Type) (f : F) (s : Sf F × U), G.postMsg f s = (.ok (), s)
theorem sf_spec : SfSpec {} where
  init := by intro _ _ _ _ _ _; rw [run_iff]; exact init_iff.symm
  lookup := by runs lookup_iff
  append := by runs append_iff
  add := by runs add_iff
  remove := by runs remove_iff
  set := by runs setitem_iff
  keys := by runs keys_iff
  has := by runs has_iff
  len := by runs len_iff
  lock := by runs sfLock_iff
  unlock := by runs sfUnlock_iff
  flush := by runs sfFlush_iff
  close := by runs sfClose_iff
  pre := fun _ _ _ _ => rfl
  preMsg := fun _ _ _ _ => rfl
  postMsg := fun _ _ _ _ => rfl
end PyLean.TextLibs.Mb
