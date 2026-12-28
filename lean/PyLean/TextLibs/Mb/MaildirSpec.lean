import PyLean.TextLibs.Mb.Maildir
import PyLean.TextLibs.Mb.MboxSpec
import PyLean.TextLibs.Mb.MsgSpec

/-! Statements about the class `Maildir` of Lib/mailbox.py:274-633, CPython 3.15.2: what each method computes and asks for, in this order, with every exception. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Md

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)
open PyLean.Binary64 (F64)

/-! ### Texts -/

/-- The part before the first separator, and the part behind the last one -/
def stem (c : Nat) (t : T) : T := t.takeWhile (· ≠ c)
def after (c : Nat) (t : T) : T := (t.reverse.takeWhile (· ≠ c)).reverse
theorem tw_self {p : Nat → Bool} : ∀ {l : T}, (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by rw [List.takeWhile_cons_of_pos (h a List.mem_cons_self), tw_self fun b m => h b (List.mem_cons_of_mem _ m)]
theorem tw_mem {p : Nat → Bool} : ∀ {l : T} {x : Nat}, x ∈ l.takeWhile p → p x = true
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h; split at h
    · rename_i q; rcases List.mem_cons.1 h with h | h; rw [h]; exact q; exact tw_mem h
    · simp at h
theorem parts_ne (c : Nat) (t : T) : parts c t ≠ [] := by
  induction t with | nil => simp [parts] | cons x t ih => unfold parts; split; simp; split <;> simp
theorem first_stem (c : Nat) (t : T) : first c t = stem c t := by
  unfold first stem; induction t with
  | nil => rfl
  | cons x t ih =>
    unfold parts; by_cases h : x = c
    · rw [ite_eq_left h, List.takeWhile_cons_of_neg (by simp [h])]; rfl
    · rw [ite_eq_right h, List.takeWhile_cons_of_pos (by simp [h]), ← ih]
      cases e : parts c t with | nil => exact absurd e (parts_ne c t) | cons y l => rfl
theorem last_after (c : Nat) (t : T) : last c t = after c t := by
  have g : ∀ (t : T) (x : Nat), after c (x :: t) = if c ∈ t then after c t else if x = c then t else x :: t := by
    intro t x; unfold after
    rw [List.reverse_cons, List.takeWhile_append]
    by_cases h : c ∈ t
    · rw [ite_eq_left h, ite_eq_right]
      intro q
      have k := List.takeWhile_append_dropWhile (p := fun a => decide (a ≠ c)) (l := t.reverse)
      have z : t.reverse.dropWhile (fun a => decide (a ≠ c)) = [] := by
        have := congrArg List.length k; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
      rw [z, List.append_nil] at k
      have m : c ∈ t.reverse.takeWhile (fun a => decide (a ≠ c)) := by rw [k]; simpa using h
      have := tw_mem m; simp at this
    · have q : t.reverse.takeWhile (fun a => decide (a ≠ c)) = t.reverse := tw_self fun a m => by simp at m ⊢; intro e; exact h (e ▸ m)
      rw [ite_eq_right h, ite_eq_left (by rw [q])]
      by_cases d : x = c <;> simp [d]
  have noc : ∀ t : T, c ∉ t → parts c t = [t] := by
    intro t; induction t with
    | nil => intro _; rfl
    | cons x t ih => intro h; simp at h; unfold parts; rw [ite_eq_right (Ne.symm h.1), ih h.2]
  unfold last; induction t with
  | nil => rfl
  | cons x t ih =>
    rw [g]
    by_cases h : c ∈ t
    · rw [ite_eq_left h, ← ih]
      have two : ∃ a b l, parts c t = a :: b :: l := by
        clear ih g; induction t with
        | nil => simp at h
        | cons y t ih2 =>
          unfold parts; by_cases d : y = c
          · rw [ite_eq_left d]; cases e : parts c t with | nil => exact absurd e (parts_ne c t) | cons b l => exact ⟨[], b, l, rfl⟩
          · rw [ite_eq_right d]; obtain ⟨a, b, l, e⟩ := ih2 (by simpa [Ne.symm d] using h); rw [e]; exact ⟨_, _, _, rfl⟩
      obtain ⟨a, b, l, e⟩ := two
      have hp : parts c (x :: t) = if x = c then [] :: parts c t else match parts c t with | y :: l => (x :: y) :: l | [] => [[x]] := by rw [parts]; rfl
      rw [hp, e]; split <;> simp [List.getLastD_cons, List.getLast?_cons]
    · rw [ite_eq_right h]; unfold parts; rw [noc t h]; split <;> rfl
/-- A text that has the separator is something, the last separator, and what is behind it. -/
theorem after_split {c : Nat} {t : T} (h : c ∈ t) : ∃ a, t = a ++ c :: after c t ∧ c ∉ after c t := by
  have k := List.takeWhile_append_dropWhile (p := fun a => decide (a ≠ c)) (l := t.reverse)
  cases e : t.reverse.dropWhile (fun a => decide (a ≠ c)) with
  | nil =>
    rw [e, List.append_nil] at k
    have m : c ∈ t.reverse.takeWhile (fun a => decide (a ≠ c)) := by rw [k]; simpa using h
    have := tw_mem m; simp at this
  | cons x r =>
    have hx : x = c := by have := List.head?_dropWhile_not (fun a => decide (a ≠ c)) t.reverse; rw [e] at this; simpa using this
    subst hx
    refine ⟨r.reverse, ?_, ?_⟩
    · have := congrArg List.reverse k; rw [e] at this; simpa [after] using this.symm
    · unfold after; intro m; have := tw_mem (List.mem_reverse.1 m); simp at this
/-- The characters of `f`, each once, sorted -/
def Flags (f r : T) : Prop := r.Nodup ∧ r.Pairwise (· ≤ ·) ∧ ∀ c, c ∈ r ↔ c ∈ f
theorem flags_sort (f : T) : Flags f (sortN (uniq f)) := by
  have g := sortN_sorted (uniq f); exact ⟨g.1.nodup_iff.2 (uniq_nodup _), g.2, fun c => by rw [g.1.mem_iff, uniq_mem]⟩
theorem flags_one {f f' r r' : T} (h : Flags f r) (h' : Flags f' r') (e : ∀ c, c ∈ f ↔ c ∈ f') : r = r' := by
  have p : r.Perm r' := (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun c => by rw [h.2.2, h'.2.2, e]
  exact p.eq_of_pairwise (fun a b _ _ x y => Nat.le_antisymm x y) h.2.1 h'.2.1

/-! ### The steps -/

abbrev Eh (U : Type) := PyExc → Mdir × U → Prop
abbrev Kt (U α : Type) := α → Mdir × U → Prop
section
variable {U F : Type} {W : MdW U F} {h : Eh U} {s : Mdir × U}
/-- expanduser and abspath; the three directories; if the path is not there: with `create` the four directories are made, the path first, else NoSuchMailboxError. The table is empty, the three times are 0 and the skew is 0.1. -/
def InitIs (W : MdW U F) (a : T × Option Nat × Bool × Int) (h : PyExc → U → Prop) (u : U) (k : Mdir → U → Prop) : Prop :=
  Tries (W.box.expanduser a.1 u) (fun p u => Tries (W.box.abspath p u) (fun p u =>
    let d := fun n => pj p (cs n)
    let r : Mdir := ⟨p, a.2.1, d "tmp", d "new", d "cur", [], F64.zero false, F64.zero false, F64.zero false, F64.ofBits 0x3fb999999999999a, 58, a.2.2.2, none⟩
    Tries (W.exists_ p u) (fun b u => if b = true then k r u else if a.2.2.1 = false then h (.named "NoSuchMailboxError" (Zf.str p)) u else
      Tries (W.mkdir p u) (fun _ u => Tries (W.mkdir (d "tmp") u) (fun _ u => Tries (W.mkdir (d "new") u) (fun _ u => Tries (W.mkdir (d "cur") u) (fun _ u => k r u) h) h) h) h) h) h) h
theorem init_iff {a : T × Option Nat × Bool × Int} {h : PyExc → U → Prop} {u : U} {k : Mdir → U → Prop} : Tries (init W a.1 a.2.1 a.2.2.1 a.2.2.2 u) k h ↔ InitIs W a h u k := by
  have e1 : fl 0 = F64.zero false := by decide +kernel
  have e2 : tenth = F64.ofBits 0x3fb999999999999a := by decide +kernel
  unfold init InitIs boxInit; simp only [tries_bind, tries_pure, e1, e2]
  refine tries_congr (fun p u => tries_congr (fun p u => tries_congr (fun b u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases b <;> cases a.2.2.1 <;> simp [tries_bind, tries_raise, tries_pure, tries_ite, noSuch]
/-- The name: the whole seconds of the time, its microseconds cut to an int, the number of the process, the counter and the host, in which `\\057` stands for / and `\\072` for :. If os.stat of it in tmp raises FileNotFoundError, the counter of the class goes up and the file is made with 'xb+'. If it is there already, before or then, an ExternalClashError; any other exception goes on. -/
def CreateIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U F) : Prop :=
  Out h W.now s fun now s => Out h W.host s fun host s => Out h W.pid s fun pid s =>
    let host := host.flatMap fun c => if c = 47 then cs "\\057" else if c = 58 then cs "\\072" else [c]
    let path := pj (pj s.1.path (cs "tmp")) (Zf.dec now.truncInt ++ cs ".M" ++ Zf.dec (F64.mul (mod1 now) (F64.ofInt 1000000)).truncInt ++ cs "P" ++ Zf.dec pid ++ cs "Q" ++ Zf.dec s.1.count ++ cs "." ++ host)
    let clash : Eh U := fun _ s => h (.named "ExternalClashError" (Zf.str (cs "Name clash prevented file creation: " ++ path))) s
    Out (fun e s => if W.isA "FileNotFoundError" e = true then
        Out (fun e s => if W.isA "FileExistsError" e = true then clash e s else h e s) (W.openF path (cs "xb+")) ({ s.1 with count := s.1.count + 1 }, s.2) k
      else h e s) (W.look path) s fun _ s => clash .modelFuel s
theorem host_eq (t : T) : hostName t = t.flatMap fun c => if c = 47 then cs "\\057" else if c = 58 then cs "\\072" else [c] := by
  unfold hostName; induction t with
  | nil => rfl
  | cons c t ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]; congr 1
    by_cases a : c = 47
    · subst a; rfl
    · by_cases b : c = 58
      · subst b; rfl
      · simp [a, b]
theorem create_iff {k : Kt U F} : Tries (createTmp W s) k h ↔ CreateIs W h s k := by
  unfold createTmp CreateIs createCarefully uniqOf; simp only [host_eq, fl]
  pushO [tries_catch, clashE]
/-- One directory: for each name that does not begin with a dot and is no directory, the entry of its stem is the path from the mailbox on. -/
def ScanIs (W : MdW U F) (h : Eh U) (sub dir : T) : List T → Mdir × U → Kt U Unit → Prop
  | [], s, k => k () s
  | e :: l, s, k => if e.head? = some 46 then ScanIs W h sub dir l s k else Out h (W.isdir (pj dir e)) s fun d s =>
      ScanIs W h sub dir l (if d = true then s else ({ s.1 with toc := put s.1.toc (stem s.1.colon e) (pj sub e) }, s.2)) k
theorem scan_iff {sub dir : T} {k : Kt U Unit} : ∀ {l : List T} {s : Mdir × U}, Tries (scan1 W sub dir l s) k h ↔ ScanIs W h sub dir l s k
  | [], s => tries_pure
  | e :: l, s => by
    unfold scan1 ScanIs; rw [tries_ite]; refine ite_iff scan_iff ?_
    rw [tries_bind, tries_low]; refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_ite]; cases d with
    | true => simp only [ite_true]; exact scan_iff
    | false => simp only [Bool.false_eq_true, ite_false]; pushO [first_stem]; exact scan_iff
/-- The table is made anew: from the names in cur, then those in new; then the time of this reading is noted. -/
def RescanIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  Out h (W.listdir s.1.cur) ({ s.1 with toc := [] }, s.2) fun l s => ScanIs W h (cs "cur") s.1.cur l s fun _ s =>
    Out h (W.listdir s.1.new) s fun l s => ScanIs W h (cs "new") s.1.new l s fun _ s => Out h W.now s fun t s => k () ({ s.1 with read := t }, s.2)
/-- If more than 2 seconds and the skew have gone by since the last reading, the times of the change of cur and new are asked for and noted, both; if none is greater than the noted one, that is all. Else the table is made anew. -/
def RefreshIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  Out h W.now s fun t s => if F64.gt (F64.sub t s.1.read) (F64.add (F64.ofInt 2) s.1.skew) = true then
      Out h (W.mtime s.1.cur) s fun a s' => Out h (W.mtime s'.1.new) ({ s'.1 with mcur := a }, s'.2) fun b s =>
        if F64.gt a s'.1.mcur = true ∨ F64.gt b s'.1.mnew = true then RescanIs W h ({ s.1 with mnew := b }, s.2) k else k () ({ s.1 with mnew := b }, s.2)
    else RescanIs W h s k
theorem rescan_iff {k : Kt U Unit} : Tries (rescan W s) k h ↔ RescanIs W h s k := by
  unfold rescan RescanIs scanDir; pushO [scan_iff, ite_true, Bool.false_eq_true, ite_false]
theorem refresh_iff {k : Kt U Unit} : Tries (refresh W s) k h ↔ RefreshIs W h s k := by
  unfold refresh RefreshIs newer; pushO [rescan_iff, fl, ite_true, Bool.false_eq_true, ite_false]
  refine tries_congr (fun t u => ite_iff (tries_congr (fun a u => tries_congr (fun b u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) Iff.rfl) fun _ _ => Iff.rfl
  cases F64.gt a s.1.mcur <;> cases F64.gt b s.1.mnew <;> simp
/-- The path in the table, if there is one and a file is there (a KeyError of `exists` counts as none); else the table is refreshed, and it is the path in it, or KeyError. -/
def LookupIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U T) : Prop :=
  let again := fun s => RefreshIs W h s fun _ s => match getD_ s.1.toc key with | some p => k p s | none => h (missing key) s
  match getD_ s.1.toc key with
  | none => again s
  | some p => Out (fun e s => if W.isA "KeyError" e = true then again s else h e s) (W.exists_ (pj s.1.path p)) s fun b s => if b = true then k p s else again s
theorem lookup_iff {key : T} {k : Kt U T} : Tries (lookup W key s) k h ↔ LookupIs W key h s k := by
  have a : ∀ s : Mdir × U, Tries ((do refresh W; match getD_ (← self_).toc key with | some p => return p | none => raise (missing key) : DM U T) s) k h ↔ (RefreshIs W h s fun _ s => match getD_ s.1.toc key with | some p => k p s | none => h (missing key) s) := by
    intro s; rw [tries_bind, ← refresh_iff]
    have : ∀ s : Mdir × U, Tries ((match getD_ s.1.toc key with | some p => return p | none => raise (missing key) : DM U T) s) k h ↔ (match getD_ s.1.toc key with | some p => k p s | none => h (missing key) s) := by
      intro s; cases getD_ s.1.toc key <;> pushO []
    exact tries_congr (fun _ s => by rw [tries_bind, tries_self]; exact this s) fun _ _ => Iff.rfl
  unfold lookup LookupIs; rw [tries_bind, tries_self, tries_bind]; dsimp only
  cases getD_ s.1.toc key with
  | none => dsimp only; rw [tries_pure]; exact a s
  | some p =>
    dsimp only; rw [tries_catch, tries_bind, tries_low]
    refine tries_congr (fun b u => ?_) fun e u => ?_
    · dsimp only; rw [tries_ite]; exact ite_iff (by rw [tries_pure]; exact tries_pure) (by rw [tries_pure]; exact a _)
    · dsimp only; refine ite_iff ?_ Iff.rfl; rw [tries_pure]; exact a _
/-- `_dump_message` of the message into the file, without mangling and without a line end at the end -/
def PutIs (W : MdW U F) (n : Nat) (f : F) (m : In) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  DumpIs { W.box with write := W.write f, linesep := W.linesep, append := false } (n, m.src, false) (fun e u => h e (s.1, u)) s.2 fun _ u => k () (s.1, u)
/-- A new file in tmp gets the bytes; if that raises, the file is closed and removed, and the exception goes on. It is flushed, synced and closed. It goes to <subdir>/<uniq>, for a MaildirMessage with the separator and its info behind, if that is not empty: where uniq is the name of the file up to the first separator, and subdir is new, or that of the MaildirMessage, whose date the file gets first. It is linked there and removed in tmp; if os.link is not there or not permitted, it is renamed. If this raises an OSError the file in tmp is removed, and EEXIST becomes an ExternalClashError. The value is uniq. -/
def AddIs (W : MdW U F) (n : Nat) (m : MIn) (h : Eh U) (s : Mdir × U) (k : Kt U T) : Prop :=
  CreateIs W h s fun f s =>
    let name := W.nameOf f
    PutIs W n f m.msg (fun e s => Out h (W.close f) s fun _ s => Out h (W.remove name) s fun _ s => h e s) s fun _ s =>
    SyncIs W.toLkW true f (fun e u => h e (s.1, u)) s.2 fun _ u =>
    let s : Mdir × U := (s.1, u)
    let uniq := stem s.1.colon (psplit name).2
    let dest := pj (pj s.1.path (match m.md with | some d => d.1 | none => cs "new")) (uniq ++ match m.md with | some (_, i, _) => if i = [] then [] else s.1.colon :: i | none => [])
    let move := fun s : Mdir × U =>
      let bad : Eh U := fun e s => if W.isA "OSError" e = true then Out h (W.remove name) s fun _ s => if W.errno "EEXIST" e = true then h (.named "ExternalClashError" (Zf.str (cs "Name clash with existing message: " ++ dest))) s else h e s else h e s
      Out (fun e s => if W.isA "AttributeError" e = true ∨ W.isA "PermissionError" e = true then Out bad (W.rename name dest) s fun _ s => k uniq s else bad e s) (W.link name dest) s fun _ s => Out bad (W.remove name) s fun _ s => k uniq s
    match m.md with
    | some (_, _, d) => Out h (W.atime name) s fun a s => Out h (W.utime name a d) s fun _ s => move s
    | none => move s
theorem add_iff {n : Nat} {m : MIn} {k : Kt U T} : Tries (add W n m s) k h ↔ AddIs W n m h s k := by
  obtain ⟨m, md⟩ := m
  have sfx : ∀ (c : Nat) (i : T), (if c :: i = [c] then [] else c :: i) = if i = [] then [] else c :: i := by intro c i; cases i <;> simp
  unfold add AddIs PutIs
  rw [tries_bind, create_iff]; unfold CreateIs
  refine tries_congr (fun now u => tries_congr (fun host u => tries_congr (fun pid u => tries_congr (fun _ _ => Iff.rfl) fun e u => ite_iff (tries_congr (fun f u => ?_) fun _ _ => Iff.rfl) Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases md with
  | none => pushO [tries_catch, first_stem, dumpTo, ← dump_iff, sclose_iff, ite_true, Bool.or_eq_true, clashE, Bool.false_eq_true, ite_false, List.append_nil]
  | some d => obtain ⟨d, i, x⟩ := d; pushO [tries_catch, first_stem, dumpTo, ← dump_iff, sclose_iff, ite_true, Bool.or_eq_true, clashE, Bool.false_eq_true, ite_false, sfx]
/-- The path of the message is looked up, and the file is removed. -/
def RemoveIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop := LookupIs W key h s fun p s => Out h (W.remove (pj s.1.path p)) s k
theorem lookup_then {β : Type} {key : T} {f : T → DM U β} {k : Kt U β} {K : Kt U T} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((lookup W key >>= f) s) k h ↔ LookupIs W key h s K := by
  rw [tries_bind, ← lookup_iff]; exact tries_congr g fun _ _ => Iff.rfl
theorem remove_iff {key : T} {k : Kt U Unit} : Tries (remove W key s) k h ↔ RemoveIs W key h s k := by unfold remove RemoveIs; exact lookup_then fun p s => by pushO []
/-- The same, where a KeyError and a FileNotFoundError are no error -/
def DiscardIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  RemoveIs W key (fun e s => if W.isA "KeyError" e = true ∨ W.isA "FileNotFoundError" e = true then k () s else h e s) s k
theorem discard_iff {key : T} {k : Kt U Unit} : Tries (discard W key s) k h ↔ DiscardIs W key h s k := by
  unfold discard DiscardIs; rw [tries_catch, ← remove_iff]; simp only [tries_pure, Bool.or_eq_true]
/-- The old path is looked up; the message is added under a name of its own, which is looked up. The directory and what is behind the last separator are those of the new file for a MaildirMessage and those of the old one else. The old message is discarded; the new file, which gets the date of a MaildirMessage, is renamed to <directory>/<key>, with the separator and that part if there is one. -/
def SetIs (W : MdW U F) (n : Nat) (key : T) (m : MIn) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  LookupIs W key h s fun old s => AddIs W n m h s fun temp s => LookupIs W temp h s fun tsub s =>
    let dom := if m.md.isSome = true then tsub else old
    let a := pj s.1.path tsub
    let b := pj (pj s.1.path (psplit dom).1) (key ++ if s.1.colon ∈ dom then s.1.colon :: after s.1.colon dom else [])
    DiscardIs W key h s fun _ s => match m.md with
      | some (_, _, d) => Out h (W.atime a) s fun t s => Out h (W.utime a t d) s fun _ s => Out h (W.rename a b) s k
      | none => Out h (W.rename a b) s k
theorem setitem_iff {n : Nat} {key : T} {m : MIn} {k : Kt U Unit} : Tries (setitem W n key m s) k h ↔ SetIs W n key m h s k := by
  unfold setitem SetIs
  refine lookup_then fun old s => ?_
  rw [tries_bind, ← add_iff]; refine tries_congr (fun temp s => ?_) fun _ _ => Iff.rfl
  refine lookup_then fun tsub s => ?_
  rw [tries_bind, tries_self]; dsimp only; rw [tries_bind, ← discard_iff]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
  obtain ⟨m, md⟩ := m; cases md with
  | none => pushO [last_after]
  | some d => obtain ⟨d, i, x⟩ := d; pushO [last_after]
/-- The file is opened, `rb`; the message is made of it by the factory, if there is one that is true, or as a MaildirMessage, and the file is closed, also after an exception. Its set_subdir gets the directory, its set_info what is behind the last separator of the name, if there is one, its set_date the time of the last change. -/
def MessageIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U Nat) : Prop :=
  LookupIs W key h s fun p s => Out h (W.openF (pj s.1.path p) (cs "rb")) s fun f s' =>
    let bad : Eh U := fun e s => Out h (W.close f) s fun _ s => h e s
    let made := fun (g : Option Nat) (s' : Mdir × U) => Out bad (W.build g f) s' fun m s' => Out h (W.close f) s' fun _ s' => Out h (W.setSub m (psplit p).1) s' fun _ s' =>
      let fin := fun s' => Out h (W.mtime (pj s.1.path p)) s' fun t s' => Out h (W.setDat m t) s' fun _ s' => k m s'
      if s.1.colon ∈ (psplit p).2 then Out h (W.setInf m (after s.1.colon (psplit p).2)) s' fun _ s' => fin s' else fin s'
    match s.1.factory with
    | none => made none s'
    | some g => Out bad (W.box.truth g) s' fun b s' => if b = true then made (some g) s' else made none s'
theorem message_iff {key : T} {k : Kt U Nat} : Tries (getMessage W key s) k h ↔ MessageIs W key h s k := by
  unfold getMessage MessageIs; refine lookup_then fun p s => ?_
  cases e : s.1.factory <;> pushO [e, last_after]
/-- get_bytes: all bytes of the file with `\n` for os.linesep; it is closed, also after an exception. get_file: a _ProxyFile of the open file that stands where the file does. -/
def BytesIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U B) : Prop :=
  LookupIs W key h s fun p s => Out h (W.openF (pj s.1.path p) (cs "rb")) s fun f s =>
    Out (fun e s => Out h (W.close f) s fun _ s => h e s) (W.read f (-1)) s fun b s => Out h (W.close f) s fun _ s => k (unl W.linesep b) s
theorem bytes_iff {key : T} {k : Kt U B} : Tries (getBytes W key s) k h ↔ BytesIs W key h s k := by
  unfold getBytes BytesIs; exact lookup_then fun p s => by pushO []
def FileIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U (Px F)) : Prop :=
  LookupIs W key h s fun p s => Out h (W.openF (pj s.1.path p) (cs "rb")) s fun f s => Out h (W.tell f) s fun t s => k ⟨cs "_ProxyFile", false, some f, some t, none, none⟩ s
theorem file_iff {key : T} {k : Kt U (Px F)} : Tries (getFile W key s) k h ↔ FileIs W key h s k := by
  unfold getFile FileIs; exact lookup_then fun p s => by pushO []

/-! ### Info and flags -/

/-- What is behind the last separator of the path, or the empty text -/
def InfoIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U T) : Prop := LookupIs W key h s fun p s => k (if s.1.colon ∈ p then after s.1.colon p else []) s
theorem info_iff {key : T} {k : Kt U T} : Tries (getInfo W key s) k h ↔ InfoIs W key h s k := by
  unfold getInfo InfoIs; refine lookup_then fun p s => ?_
  pushO [last_after]; split <;> exact Iff.rfl
/-- Only a str. The path up to its first separator gets the separator and the info, if that is not empty. If this is the path as it is, nothing happens; else the file is renamed, and the table has the new path. -/
def SetInfoIs (W : MdW U F) (key : T) (i : Arg) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop := match i with
  | .inr ty => h (.typeError (Zf.str (cs "info must be a string: " ++ ty))) s
  | .inl i => LookupIs W key h s fun old s =>
    let new := if i = [] then stem s.1.colon old else stem s.1.colon old ++ s.1.colon :: i
    if new = old then k () s else Out h (W.rename (pj s.1.path old) (pj s.1.path new)) s fun _ s => k () ({ s.1 with toc := put s.1.toc key new }, s.2)
theorem setInfo_iff {key : T} {i : Arg} {k : Kt U Unit} : Tries (setInfo W key i s) k h ↔ SetInfoIs W key i h s k := by
  cases i with
  | inr ty => exact tries_raise
  | inl i =>
    unfold setInfo SetInfoIs; refine lookup_then fun p s => ?_
    have e : first s.1.colon p ++ (if i ≠ [] then s.1.colon :: i else []) = if i = [] then stem s.1.colon p else stem s.1.colon p ++ s.1.colon :: i := by rw [first_stem]; by_cases c : i = [] <;> simp [c]
    rw [tries_bind, tries_self]; dsimp only; rw [e]; pushO []
/-- What is behind `2,` at the beginning, or the empty text -/
def flagsOf : T → T | 50 :: 44 :: r => r | _ => []
theorem flagsOf_eq (i : T) : flagsOf i = if (cs "2,").isPrefixOf i = true then i.drop 2 else [] := by
  rw [show cs "2," = [50, 44] from rfl]
  match i with
  | [] => rfl
  | [a] => simp [List.isPrefixOf, flagsOf]
  | a :: b :: r =>
    by_cases x : a = 50
    · by_cases y : b = 44
      · subst x y; rfl
      · rw [ite_eq_right (by simp [List.isPrefixOf, Ne.symm y])]; subst x; unfold flagsOf; split; rename_i q; simp at q; exact absurd q.1 y; rfl
    · rw [ite_eq_right (by simp [List.isPrefixOf, Ne.symm x])]; unfold flagsOf; split; rename_i q; simp at q; exact absurd q.1 x; rfl
def FlagsIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U T) : Prop := InfoIs W key h s fun i s => k (flagsOf i) s
theorem flags_iff {key : T} {k : Kt U T} : Tries (getFlags W key s) k h ↔ FlagsIs W key h s k := by
  unfold getFlags FlagsIs; rw [tries_bind, ← info_iff]; refine tries_congr (fun i s => ?_) fun _ _ => Iff.rfl
  rw [flagsOf_eq, tries_ite]; split <;> exact tries_pure
def bad (n : String) (ty : T) : PyExc := .typeError (Zf.str (cs n ++ cs " must be a string: " ++ ty))
/-- Only a str. The info becomes `2,` and the characters of the text, each once, sorted. -/
def SetFlagsIs (W : MdW U F) (key : T) (f : Arg) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop := match f with
  | .inr ty => h (bad "flags" ty) s
  | .inl f => ∃ r, Flags f r ∧ SetInfoIs W key (.inl (cs "2," ++ r)) h s k
theorem setFlags_iff {key : T} {f : Arg} {k : Kt U Unit} : Tries (setFlags W key f s) k h ↔ SetFlagsIs W key f h s k := by
  cases f with
  | inr ty => exact tries_raise
  | inl f =>
    unfold setFlags SetFlagsIs; rw [setInfo_iff]
    exact ⟨fun x => ⟨_, flags_sort f, x⟩, fun ⟨r, g, x⟩ => by rw [flags_one (flags_sort f) g fun _ => Iff.rfl]; exact x⟩
/-- Only a str. The flags that are there and the characters of the text are set. -/
def AddFlagIs (W : MdW U F) (key : T) (f : Arg) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop := match f with
  | .inr ty => h (bad "flag" ty) s
  | .inl f => FlagsIs W key h s fun g s => ∃ r, Flags (g ++ f) r ∧ SetInfoIs W key (.inl (cs "2," ++ r)) h s k
theorem addFlag_iff {key : T} {f : Arg} {k : Kt U Unit} : Tries (addFlag W key f s) k h ↔ AddFlagIs W key f h s k := by
  cases f with
  | inr ty => exact tries_raise
  | inl f =>
    unfold addFlag AddFlagIs; dsimp only; rw [tries_bind, ← flags_iff]; refine tries_congr (fun g s => ?_) fun _ _ => Iff.rfl
    unfold setFlags; rw [setInfo_iff]
    exact ⟨fun x => ⟨_, ⟨(flags_sort _).1, (flags_sort _).2.1, fun c => ((flags_sort _).2.2 c).trans uniq_mem⟩, x⟩, fun ⟨r, g, x⟩ => by rw [flags_one (flags_sort _) g fun _ => uniq_mem]; exact x⟩
/-- Only a str. If there are flags, those that are not in the text are set; they are asked for twice. Without flags nothing happens. -/
def RmFlagIs (W : MdW U F) (key : T) (f : Arg) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop := match f with
  | .inr ty => h (bad "flag" ty) s
  | .inl f => FlagsIs W key h s fun g s => if g = [] then k () s else FlagsIs W key h s fun g s =>
      ∃ r, (r.Nodup ∧ r.Pairwise (· ≤ ·) ∧ ∀ c, c ∈ r ↔ c ∈ g ∧ c ∉ f) ∧ SetInfoIs W key (.inl (cs "2," ++ r)) h s k
theorem rmFlag_iff {key : T} {f : Arg} {k : Kt U Unit} : Tries (removeFlag W key f s) k h ↔ RmFlagIs W key f h s k := by
  cases f with
  | inr ty => exact tries_raise
  | inl f =>
    unfold removeFlag RmFlagIs; dsimp only; rw [tries_bind, ← flags_iff]; refine tries_congr (fun g s => ?_) fun _ _ => Iff.rfl
    rw [tries_ite]; by_cases c : g = []
    · rw [ite_eq_right (by simp [c]), ite_eq_left c, tries_pure]
    · rw [ite_eq_left c, ite_eq_right c, tries_bind, ← flags_iff]; refine tries_congr (fun g s => ?_) fun _ _ => Iff.rfl
      unfold setFlags; rw [setInfo_iff]
      have m : ∀ c, c ∈ (uniq g).filter (· ∉ f) ↔ c ∈ g ∧ c ∉ f := by intro c; simp [List.mem_filter, uniq_mem]
      refine ⟨fun x => ⟨_, ⟨(flags_sort _).1, (flags_sort _).2.1, fun c => ((flags_sort _).2.2 c).trans (m c)⟩, x⟩, fun ⟨r, y, x⟩ => ?_⟩
      rw [flags_one (flags_sort _) (⟨y.1, y.2.1, fun c => (y.2.2 c).trans (m c).symm⟩ : Flags ((uniq g).filter (· ∉ f)) r) fun _ => Iff.rfl]; exact x

/-! ### The keys, the folders and tmp -/

theorem refresh_then {β : Type} {f : Unit → DM U β} {k : Kt U β} {K : Kt U Unit} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((refresh W >>= f) s) k h ↔ RefreshIs W h s K := by
  rw [tries_bind, ← refresh_iff]; exact tries_congr g fun _ _ => Iff.rfl
/-- Those of the keys that a look-up finds, each looked up when it is its turn -/
def ThereIs (W : MdW U F) (h : Eh U) : List T → Mdir × U → Kt U (List T) → Prop
  | [], s, k => k [] s
  | x :: l, s, k => LookupIs W x (fun e s => if W.isA "KeyError" e = true then ThereIs W h l s k else h e s) s fun _ s => ThereIs W h l s fun r s => k (x :: r) s
theorem there_iff : ∀ {l : List T} {s : Mdir × U} {k : Kt U (List T)}, Tries (there W l s) k h ↔ ThereIs W h l s k
  | [], s, k => tries_pure
  | x :: l, s, k => by
    unfold there ThereIs; rw [tries_bind, tries_catch, tries_bind, ← lookup_iff]
    refine tries_congr (fun _ s => ?_) fun e s => ?_
    · rw [tries_pure, tries_ite, ite_eq_left rfl, tries_bind, ← there_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
    · refine ite_iff ?_ Iff.rfl; rw [tries_pure, tries_ite, ite_eq_right (by decide)]; exact there_iff
/-- After a refresh: the keys of the table that a look-up finds; whether the key is in the table; the number of its keys -/
def KeysIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U (List T)) : Prop := RefreshIs W h s fun _ s => ThereIs W h (s.1.toc.map (·.1)) s k
theorem keys_iff {k : Kt U (List T)} : Tries (iterkeys W s) k h ↔ KeysIs W h s k := by
  unfold iterkeys KeysIs; exact refresh_then fun _ s => by rw [tries_bind, tries_self]; exact there_iff
def HasIs (W : MdW U F) (key : T) (h : Eh U) (s : Mdir × U) (k : Kt U Bool) : Prop := RefreshIs W h s fun _ s => k (decide (key ∈ s.1.toc.map (·.1))) s
theorem getD_some {d : Dic} {key : T} : (getD_ d key).isSome = decide (key ∈ d.map (·.1)) := by
  unfold getD_; rw [Option.isSome_map]; induction d with
  | nil => rfl
  | cons p l ih =>
    by_cases c : p.1 = key
    · rw [List.find?_cons_of_pos (by simp [c])]; simp [c]
    · rw [List.find?_cons_of_neg (by simp [c]), ih, List.map_cons]; simp [Ne.symm c]
theorem has_iff {key : T} {k : Kt U Bool} : Tries (contains W key s) k h ↔ HasIs W key h s k := by
  unfold contains HasIs; exact refresh_then fun _ s => by pushO [getD_some]
def LenIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U Nat) : Prop := RefreshIs W h s fun _ s => k s.1.toc.length s
theorem len_iff {k : Kt U Nat} : Tries (len W s) k h ↔ LenIs W h s k := by unfold len LenIs; exact refresh_then fun _ s => by pushO []
/-- The names in the directory of the mailbox that are a dot and more and are directories, without the dot -/
def FoldersIs (W : MdW U F) (h : Eh U) : List T → Mdir × U → Kt U (List T) → Prop
  | [], s, k => k [] s
  | e :: l, s, k => if 2 ≤ e.length ∧ e.head? = some 46 then Out h (W.isdir (pj s.1.path e)) s fun d s => FoldersIs W h l s fun x s => k (if d = true then e.drop 1 :: x else x) s
    else FoldersIs W h l s k
theorem folders_iff : ∀ {l : List T} {s : Mdir × U} {k : Kt U (List T)}, Tries (folders W l s) k h ↔ FoldersIs W h l s k
  | [], s, k => tries_pure
  | e :: l, s, k => by
    unfold folders FoldersIs; rw [tries_ite]; refine ite_iff ?_ folders_iff
    rw [tries_bind, tries_self, tries_bind, tries_low]
    refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_ite]; cases d with
    | true => rw [ite_eq_left rfl, tries_bind, ← folders_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
    | false => rw [ite_eq_right (by decide)]; exact folders_iff
def ListIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U (List T)) : Prop := Out h (W.listdir s.1.path) s fun l s => FoldersIs W h l s k
theorem list_iff {k : Kt U (List T)} : Tries (listFolders W s) k h ↔ ListIs W h s k := by unfold listFolders ListIs; pushO [folders_iff]
/-- A `Maildir` for the directory .<folder> in the mailbox, with its factory; it has to be there. -/
def FolderIs (W : MdW U F) (name : T) (h : Eh U) (s : Mdir × U) (k : Kt U Mdir) : Prop :=
  InitIs W (pj s.1.path (46 :: name), s.1.factory, false, s.1.count) (fun e u => h e (s.1, u)) s.2 fun d u => k d (s.1, u)
theorem folder_iff {name : T} {k : Kt U Mdir} : Tries (getFolder W name s) k h ↔ FolderIs W name h s k := by
  unfold getFolder FolderIs; rw [tries_bind, tries_self, tries_low, ← init_iff]
/-- The same, but it is made if it is not there; and then the empty file `maildirfolder` in it, if that is not there. -/
def AddFolderIs (W : MdW U F) (name : T) (h : Eh U) (s : Mdir × U) (k : Kt U Mdir) : Prop :=
  let path := pj s.1.path (46 :: name)
  InitIs W (path, s.1.factory, true, s.1.count) (fun e u => h e (s.1, u)) s.2 fun d u => Out h (W.exists_ (pj path (cs "maildirfolder"))) (s.1, u) fun b s =>
    if b = true then k d s else Out h (W.osOpen (pj path (cs "maildirfolder"))) s fun n s => Out h (W.osClose n) s fun _ s => k d s
theorem addFolder_iff {name : T} {k : Kt U Mdir} : Tries (addFolder W name s) k h ↔ AddFolderIs W name h s k := by
  unfold addFolder AddFolderIs; rw [tries_bind, tries_self]; dsimp only; rw [tries_bind, tries_low, ← init_iff]
  refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun b u => ?_) fun _ _ => Iff.rfl
  cases b <;> pushO [ite_true, Bool.false_eq_true, ite_false, reduceCtorEq]
/-- One step after the other -/
def EachIs {α : Type} (h : Eh U) (f : α → M U Unit) : List α → Mdir × U → (Mdir × U → Prop) → Prop
  | [], s, k => k s
  | e :: l, s, k => Out h (f e) s fun _ s => EachIs h f l s k
theorem each_iff {f : T → M U Unit} {k : Kt U Unit} : ∀ {l : List T} {s : Mdir × U}, Tries (each f l s) k h ↔ EachIs h f l s (k ())
  | [], s => tries_pure
  | e :: l, s => by unfold each EachIs; rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => each_iff) fun _ _ => Iff.rfl
/-- Of the names but new, cur and tmp the first that is a directory is an error. -/
def NoDirIs (W : MdW U F) (path name : T) (h : Eh U) : List T → Mdir × U → (Mdir × U → Prop) → Prop
  | [], s, k => k s
  | e :: l, s, k => if e ∈ [cs "new", cs "cur", cs "tmp"] then NoDirIs W path name h l s k else Out h (W.isdir (pj path e)) s fun d s =>
      if d = true then h (.named "NotEmptyError" (Zf.str (cs "Folder contains subdirectory '" ++ name ++ cs "': " ++ e))) s else NoDirIs W path name h l s k
theorem noDir_iff {path name : T} {k : Kt U Unit} : ∀ {l : List T} {s : Mdir × U}, Tries (noDir W path name l s) k h ↔ NoDirIs W path name h l s (k ())
  | [], s => tries_pure
  | e :: l, s => by
    unfold noDir NoDirIs; rw [tries_ite]
    by_cases c : e ∈ [cs "new", cs "cur", cs "tmp"]
    · rw [ite_eq_left c, ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false] at c; rcases c with c | c | c <;> simp [c])]; exact noDir_iff
    · rw [ite_eq_right c, ite_eq_left (by simpa [not_or] using c), tries_bind, tries_low]
      refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
      dsimp only; rw [tries_ite]; exact ite_iff tries_raise noDir_iff
theorem noMessage_iff {name : T} {k : Kt U Unit} : ∀ {l : List T} {s : Mdir × U}, Tries (noMessage name l s) k h ↔ if ∀ e ∈ l, e.head? = some 46 then k () s else h (.named "NotEmptyError" (Zf.str (cs "Folder contains message(s): " ++ name))) s
  | [], s => by simp only [List.not_mem_nil, false_implies, implies_true, ite_true]; exact tries_pure
  | e :: l, s => by
    unfold noMessage; rw [tries_ite]
    by_cases c : e.head? = some 46
    · rw [ite_eq_right (by cases e <;> simp_all), noMessage_iff]; simp only [List.forall_mem_cons, c, true_and]
    · rw [ite_eq_left (.inr c), ite_eq_right (by simp [c])]; exact tries_raise
/-- os.walk gives the directories below, the inner ones first: the files of each are removed, then its directories. -/
def WalkIs (W : MdW U F) (h : Eh U) (w : Nat) : Nat → Mdir × U → (Mdir × U → Prop) → Prop
  | 0, s, _ => h .modelFuel s
  | n + 1, s, k => Out h (W.walkNext w) s fun r s => match r with
    | none => k s
    | some (root, dirs, files) => EachIs h (fun e => W.remove (pj root e)) files s fun s => EachIs h (fun e => W.rmdir (pj root e)) dirs s fun s => WalkIs W h w n s k
theorem walk_iff {w : Nat} {k : Kt U Unit} : ∀ {n : Nat} {s : Mdir × U}, Tries (walkAll W w n s) k h ↔ WalkIs W h w n s (k ())
  | 0, s => tries_raise
  | n + 1, s => by
    unfold walkAll WalkIs; rw [tries_bind, tries_low]; refine tries_congr (fun r u => ?_) fun _ _ => Iff.rfl
    cases r with
    | none => exact tries_pure
    | some r =>
      obtain ⟨root, dirs, files⟩ := r; dsimp only
      have a : ∀ {f : T → M U Unit} {g : Unit → DM U Unit} {K : Mdir × U → Prop} (l : List T) (s : Mdir × U), (∀ s, Tries (g () s) k h ↔ K s) → (Tries ((each f l >>= g) s) k h ↔ EachIs h f l s K) := by
        intro f g K l s e; rw [tries_bind, each_iff]
        induction l generalizing s with | nil => exact e s | cons x l ih => exact tries_congr (fun _ _ => ih _) fun _ _ => Iff.rfl
      exact a _ _ fun s => a _ _ fun s => walk_iff
/-- The names in new and cur must all begin with a dot; no other directory may be in the folder; then all that is in it is removed, and the folder. -/
def RmFolderIs (W : MdW U F) (n : Nat) (name : T) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  let path := pj s.1.path (46 :: name)
  Out h (W.listdir (pj path (cs "new"))) s fun a s => Out h (W.listdir (pj path (cs "cur"))) s fun b s =>
    if ∀ e ∈ a ++ b, e.head? = some 46 then Out h (W.listdir path) s fun l s => NoDirIs W path name h l s fun s => Out h (W.walk path) s fun w s => WalkIs W h w n s fun s => Out h (W.rmdir path) s k
    else h (.named "NotEmptyError" (Zf.str (cs "Folder contains message(s): " ++ name))) s
theorem rmFolder_iff {n : Nat} {name : T} {k : Kt U Unit} : Tries (removeFolder W n name s) k h ↔ RmFolderIs W n name h s k := by
  unfold removeFolder RmFolderIs; pushO [noMessage_iff, noDir_iff, walk_iff]
/-- Of the files in tmp each whose last access is more than 36 hours ago is removed. -/
def CleanAllIs (W : MdW U F) (h : Eh U) (now : F64) (dir : T) : List T → Mdir × U → (Mdir × U → Prop) → Prop
  | [], s, k => k s
  | e :: l, s, k => Out h (W.atime (pj dir e)) s fun a s => if F64.gt (F64.sub now a) (F64.ofInt (36 * 60 * 60)) = true then Out h (W.remove (pj dir e)) s fun _ s => CleanAllIs W h now dir l s k else CleanAllIs W h now dir l s k
theorem cleanAll_iff {now : F64} {dir : T} {k : Kt U Unit} : ∀ {l : List T} {s : Mdir × U}, Tries (cleanAll W now dir l s) k h ↔ CleanAllIs W h now dir l s (k ())
  | [], s => tries_pure
  | e :: l, s => by 
    unfold cleanAll CleanAllIs; rw [tries_bind, tries_low]; refine tries_congr (fun a u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [show (36 * 60 * 60 : Int) = 129600 from rfl]; unfold fl
    rw [tries_ite]; refine ite_iff ?_ cleanAll_iff
    rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => cleanAll_iff) fun _ _ => Iff.rfl
def CleanIs (W : MdW U F) (h : Eh U) (s : Mdir × U) (k : Kt U Unit) : Prop :=
  Out h W.now s fun now s => Out h (W.listdir (pj s.1.path (cs "tmp"))) s fun l s => CleanAllIs W h now (pj s.1.path (cs "tmp")) l s (k ())
theorem clean_iff {k : Kt U Unit} : Tries (clean W s) k h ↔ CleanIs W h s k := by unfold clean CleanIs; pushO [cleanAll_iff]
/-- The next key of the iterator that a look-up finds; the others are passed by. If the look-up raises something else than KeyError, or there is no key left, the iterator is at its end. -/
def StepIs (W : MdW U F) (h : Eh U) : List T → Mdir × U → Kt U (Option T) → Prop
  | [], s, k => k none ({ s.1 with once := some (some []) }, s.2)
  | x :: r, s, k => LookupIs W x (fun e s => if W.isA "KeyError" e = true then StepIs W h r s k else h e s) ({ s.1 with once := some (some []) }, s.2) fun _ s => k (some x) ({ s.1 with once := some (some r) }, s.2)
theorem step_iff : ∀ {l : List T} {s : Mdir × U} {k : Kt U (Option T)}, Tries (step W l s) k h ↔ StepIs W h l s k
  | [], s, k => by unfold step StepIs; pushO []
  | x :: r, s, k => by
    unfold step StepIs; rw [tries_bind, tries_set, tries_bind, tries_catch, tries_bind, ← lookup_iff]
    refine tries_congr (fun _ s => ?_) fun e s => ?_
    · rw [tries_pure, tries_ite, ite_eq_left rfl, tries_bind, tries_set, tries_pure]
    · refine ite_iff ?_ Iff.rfl; rw [tries_pure, tries_ite, ite_eq_right (by decide)]; exact step_iff
/-- At the first call the mailbox is refreshed, and the keys of the table are those of the iterator, which is kept. The value is `self[key]` for its next key; a key for which this is a KeyError is passed by; at the end it is None. -/
def NextIs (W : MdW U F) (item : T → DM U Nat) (h : Eh U) : Nat → Mdir × U → Kt U (Option Nat) → Prop
  | 0, s, _ => h .modelFuel s
  | n + 1, s, k =>
    let go := fun l s => StepIs W h l s fun x s => match x with
      | none => k none s
      | some x => Tries (item x s) (fun r s => k (some r) s) fun e s => if W.isA "KeyError" e = true then NextIs W item h n s k else h e s
    match s.1.once with
    | some (some l) => go l s
    | _ => RefreshIs W h ({ s.1 with once := some (some []) }, s.2) fun _ s => go (s.1.toc.map (·.1)) s
theorem next_iff {item : T → DM U Nat} : ∀ {n : Nat} {s : Mdir × U} {k : Kt U (Option Nat)}, Tries (next W item n s) k h ↔ NextIs W item h n s k
  | 0, s, k => tries_raise
  | n + 1, s, k => by
    have go : ∀ (l : List T) (s : Mdir × U), Tries ((step W l >>= fun x => match x with
        | none => return none
        | some k => catch_ (W.isA "KeyError") (do let r ← item k; return some r) (fun _ => return none) >>= fun x => match x with
          | some r => return some r
          | none => next W item n : DM U (Option Nat)) s) k h ↔ StepIs W h l s fun x s => match x with
      | none => k none s
      | some x => Tries (item x s) (fun r s => k (some r) s) fun e s => if W.isA "KeyError" e = true then NextIs W item h n s k else h e s := by
      intro l s; rw [tries_bind, ← step_iff]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
      cases x with
      | none => exact tries_pure
      | some x =>
        dsimp only; rw [tries_bind, tries_catch, tries_bind]; refine tries_congr (fun r s => ?_) fun e s => ?_
        · rw [tries_pure]; exact tries_pure
        · refine ite_iff ?_ Iff.rfl; rw [tries_pure]; exact next_iff
    unfold next NextIs; rw [tries_bind, tries_self]
    rcases e : s.1.once with _ | _ | l
    · dsimp only; rw [tries_bind, tries_bind, tries_set, tries_bind, ← refresh_iff]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
      rw [tries_bind, tries_self, tries_pure]; exact go _ _
    · dsimp only; rw [tries_bind, tries_bind, tries_set, tries_bind, ← refresh_iff]; refine tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl
      rw [tries_bind, tries_self, tries_pure]; exact go _ _
    · dsimp only; rw [tries_bind, tries_pure]; exact go _ _
end

/-- Only the function `g` does these steps, for every outside and every state. -/
def MdOnly {A : Type} {α : Type → Type → Type} (Steps : ∀ {U F : Type}, MdW U F → A → Eh U → Mdir × U → Kt U (α U F) → Prop) (g : ∀ {U F : Type}, MdW U F → A → DM U (α U F)) : Prop :=
  ∀ (U F : Type) (W : MdW U F), Only (fun a s R => Steps W a (Err R) s (Ret R)) (g W)
/-- The methods of `Maildir`. A number among the arguments is the bound of a loop. -/
structure MdFns where
  init : ∀ {U F : Type}, MdW U F → T × Option Nat × Bool × Int → M U Mdir := fun W a => Md.init W a.1 a.2.1 a.2.2.1 a.2.2.2
  create : ∀ {U F : Type}, MdW U F → Unit → DM U F := fun W _ => createTmp W
  refresh : ∀ {U F : Type}, MdW U F → Unit → DM U Unit := fun W _ => Md.refresh W
  lookup : ∀ {U F : Type}, MdW U F → T → DM U T := Md.lookup
  add : ∀ {U F : Type}, MdW U F → Nat × MIn → DM U T := fun W a => Md.add W a.1 a.2
  remove : ∀ {U F : Type}, MdW U F → T → DM U Unit := Md.remove
  discard : ∀ {U F : Type}, MdW U F → T → DM U Unit := Md.discard
  set : ∀ {U F : Type}, MdW U F → Nat × T × MIn → DM U Unit := fun W a => setitem W a.1 a.2.1 a.2.2
  message : ∀ {U F : Type}, MdW U F → T → DM U Nat := getMessage
  bytes : ∀ {U F : Type}, MdW U F → T → DM U B := getBytes
  file : ∀ {U F : Type}, MdW U F → T → DM U (Px F) := getFile
  info : ∀ {U F : Type}, MdW U F → T → DM U T := getInfo
  setInfo : ∀ {U F : Type}, MdW U F → T × Arg → DM U Unit := fun W a => Md.setInfo W a.1 a.2
  flags : ∀ {U F : Type}, MdW U F → T → DM U T := getFlags
  setFlags : ∀ {U F : Type}, MdW U F → T × Arg → DM U Unit := fun W a => Md.setFlags W a.1 a.2
  addFlag : ∀ {U F : Type}, MdW U F → T × Arg → DM U Unit := fun W a => Md.addFlag W a.1 a.2
  rmFlag : ∀ {U F : Type}, MdW U F → T × Arg → DM U Unit := fun W a => removeFlag W a.1 a.2
  keys : ∀ {U F : Type}, MdW U F → Unit → DM U (List T) := fun W _ => iterkeys W
  has : ∀ {U F : Type}, MdW U F → T → DM U Bool := contains
  len : ∀ {U F : Type}, MdW U F → Unit → DM U Nat := fun W _ => Md.len W
  folders : ∀ {U F : Type}, MdW U F → Unit → DM U (List T) := fun W _ => listFolders W
  folder : ∀ {U F : Type}, MdW U F → T → DM U Mdir := getFolder
  addFolder : ∀ {U F : Type}, MdW U F → T → DM U Mdir := Md.addFolder
  rmFolder : ∀ {U F : Type}, MdW U F → Nat × T → DM U Unit := fun W a => removeFolder W a.1 a.2
  clean : ∀ {U F : Type}, MdW U F → Unit → DM U Unit := fun W _ => Md.clean W
  next : ∀ {U F : Type}, MdW U F → (T → DM U Nat) → Nat → DM U (Option Nat) := fun W i n => Md.next W i n
  flush : ∀ {U : Type}, DM U Unit := noop
  lock : ∀ {U : Type}, DM U Unit := noop
  unlock : ∀ {U : Type}, DM U Unit := noop
  close : ∀ {U : Type}, DM U Unit := noop
/-- What each method does. flush, lock, unlock and close do nothing and give None. -/
structure MdSpec (G : MdFns) : Prop where
  init : ∀ (U F : Type) (W : MdW U F), Only (fun a u R => InitIs W a (Err R) u (Ret R)) (G.init W)
  create : MdOnly (α := fun _ F => F) (fun W _ => CreateIs W) G.create
  refresh : MdOnly (α := fun _ _ => Unit) (fun W _ => RefreshIs W) G.refresh
  lookup : MdOnly (α := fun _ _ => T) LookupIs G.lookup
  add : MdOnly (α := fun _ _ => T) (fun W a => AddIs W a.1 a.2) G.add
  remove : MdOnly (α := fun _ _ => Unit) RemoveIs G.remove
  discard : MdOnly (α := fun _ _ => Unit) DiscardIs G.discard
  set : MdOnly (α := fun _ _ => Unit) (fun W a => SetIs W a.1 a.2.1 a.2.2) G.set
  message : MdOnly (α := fun _ _ => Nat) MessageIs G.message
  bytes : MdOnly (α := fun _ _ => B) BytesIs G.bytes
  file : MdOnly (α := fun _ F => Px F) FileIs G.file
  info : MdOnly (α := fun _ _ => T) InfoIs G.info
  setInfo : MdOnly (α := fun _ _ => Unit) (fun W a => SetInfoIs W a.1 a.2) G.setInfo
  flags : MdOnly (α := fun _ _ => T) FlagsIs G.flags
  setFlags : MdOnly (α := fun _ _ => Unit) (fun W a => SetFlagsIs W a.1 a.2) G.setFlags
  addFlag : MdOnly (α := fun _ _ => Unit) (fun W a => AddFlagIs W a.1 a.2) G.addFlag
  rmFlag : MdOnly (α := fun _ _ => Unit) (fun W a => RmFlagIs W a.1 a.2) G.rmFlag
  keys : MdOnly (α := fun _ _ => List T) (fun W _ => KeysIs W) G.keys
  has : MdOnly (α := fun _ _ => Bool) HasIs G.has
  len : MdOnly (α := fun _ _ => Nat) (fun W _ => LenIs W) G.len
  folders : MdOnly (α := fun _ _ => List T) (fun W _ => ListIs W) G.folders
  folder : MdOnly (α := fun _ _ => Mdir) FolderIs G.folder
  addFolder : MdOnly (α := fun _ _ => Mdir) AddFolderIs G.addFolder
  rmFolder : MdOnly (α := fun _ _ => Unit) (fun W a => RmFolderIs W a.1 a.2) G.rmFolder
  clean : MdOnly (α := fun _ _ => Unit) (fun W _ => CleanIs W) G.clean
  next : ∀ (U F : Type) (W : MdW U F) (item : T → DM U Nat), Only (fun n s R => NextIs W item (Err R) n s (Ret R)) (G.next W item)
  flush : ∀ (U : Type) (s : Mdir × U), G.flush s = (.ok (), s)
  lock : ∀ (U : Type) (s : Mdir × U), G.lock s = (.ok (), s)
  unlock : ∀ (U : Type) (s : Mdir × U), G.unlock s = (.ok (), s)
  close : ∀ (U : Type) (s : Mdir × U), G.close s = (.ok (), s)
theorem md_spec : MdSpec {} where
  init := by intro _ _ _ _ _ _; rw [run_iff]; exact init_iff.symm
  create := by runs create_iff
  refresh := by runs refresh_iff
  lookup := by runs lookup_iff
  add := by runs add_iff
  remove := by runs remove_iff
  discard := by runs discard_iff
  set := by runs setitem_iff
  message := by runs message_iff
  bytes := by runs bytes_iff
  file := by runs file_iff
  info := by runs info_iff
  setInfo := by runs setInfo_iff
  flags := by runs flags_iff
  setFlags := by runs setFlags_iff
  addFlag := by runs addFlag_iff
  rmFlag := by runs rmFlag_iff
  keys := by runs keys_iff
  has := by runs has_iff
  len := by runs len_iff
  folders := by runs list_iff
  folder := by runs folder_iff
  addFolder := by runs addFolder_iff
  rmFolder := by runs rmFolder_iff
  clean := by runs clean_iff
  next := by intro _ _ _ _ _ _ _; rw [run_iff]; exact next_iff.symm
  flush := fun _ _ => rfl
  lock := fun _ _ => rfl
  unlock := fun _ _ => rfl
  close := fun _ _ => rfl
end PyLean.TextLibs.Mb.Md
