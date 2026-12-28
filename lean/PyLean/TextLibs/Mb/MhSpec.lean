import PyLean.TextLibs.Mb.MhText

/-! Statements about the class `MH` of Lib/mailbox.py:999-1319, CPython 3.15.2: what each method computes and asks for, in this order, with every exception. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)
open PyLean.TextLibs.Mb.Md (pj)

abbrev Eh (U F : Type) := PyExc → Mbx F × U → Prop
abbrev Kt (U F α : Type) := α → Mbx F × U → Prop
section
variable {U F : Type} {W : MhW U F} {h : Eh U F} {s : Mbx F × U}
/-- expanduser and abspath; if the path is not there: with `create` the directory and an empty .mh_sequences are made, else NoSuchMailboxError. The mailbox is not locked. -/
def InitIs (W : MhW U F) (a : T × Option Nat × Bool) (h : PyExc → U → Prop) (u : U) (k : Mbx F → U → Prop) : Prop :=
  Tries (W.box.expanduser a.1 u) (fun p u => Tries (W.box.abspath p u) (fun p u =>
    let r : Mbx F := ⟨p, a.2.1, false, none, none⟩
    Tries (W.exists_ p u) (fun b u => if b = true then k r u else if a.2.2 = true then
        Tries (W.mkdir p u) (fun _ u => Tries (W.osNew (pj p (cs ".mh_sequences")) u) (fun n u => Tries (W.osClose n u) (fun _ u => k r u) h) h) h
      else h (.named "NoSuchMailboxError" (Zf.str p)) u) h) h) h
theorem init_iff {a : T × Option Nat × Bool} {h : PyExc → U → Prop} {u : U} {k : Mbx F → U → Prop} : Tries (init W a.1 a.2.1 a.2.2 u) k h ↔ InitIs W a h u k := by
  unfold init boxInit InitIs
  pushO [noSuch]
  refine tries_congr (fun p u => tries_congr (fun p u => tries_congr (fun b u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases b <;> simp
/-- The names in the directory for which isdigit is true, as ints and sorted; a ValueError for the first of them that is no int -/
def KeysIs (W : MhW U F) (h : Eh U F) (s : Mbx F × U) (k : Kt U F (List Int)) : Prop := Out h (W.listdir s.1.path) s fun l s =>
  let l := l.filter fun e => isdig e
  match l.find? fun e => (int_ e).isNone with
  | some e => h (badInt e) s
  | none => ∃ r, r.Pairwise (· ≤ ·) ∧ r.Perm (l.filterMap int_) ∧ k r s
theorem keys_iff {k : Kt U F (List Int)} : Tries (iterkeys W s) k h ↔ KeysIs W h s k := by
  unfold iterkeys KeysIs; rw [tries_bind, tries_self, tries_bind, tries_low]; refine tries_congr (fun l u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_lift, ints_eq]
  cases (l.filter fun e => isdig e).find? fun e => (int_ e).isNone with
  | some e => exact Iff.rfl
  | none =>
    show Tries _ _ _ ↔ ∃ _, _
    rw [tries_pure]; exact ⟨fun x => ⟨_, sortI_up _, sortI_perm _, x⟩, fun ⟨r, a, b, x⟩ => by rw [sorted_one (sortI_up _) a ((sortI_perm _).trans b.symm)]; exact x⟩
theorem keys_then {β : Type} {f : List Int → HM U F β} {k : Kt U F β} {K : Kt U F (List Int)} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((iterkeys W >>= f) s) k h ↔ KeysIs W h s K := by
  rw [tries_bind, ← keys_iff]; exact tries_congr g fun _ _ => Iff.rfl
def HasIs (W : MhW U F) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Bool) : Prop := Out h (W.exists_ (pj s.1.path (str key))) s k
theorem has_iff {key : Int} {k : Kt U F Bool} : Tries (contains W key s) k h ↔ HasIs W key h s k := by unfold contains HasIs; pushO []
def LenIs (W : MhW U F) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Nat) : Prop := KeysIs W h s fun l s => k l.length s
theorem len_iff {k : Kt U F Nat} : Tries (len W s) k h ↔ LenIs W h s k := by unfold len LenIs; exact keys_then fun _ _ => tries_pure
/-- .mh_sequences is opened, `r+`; if it is not there it is made, `x+`; if it is there then, all begins again. Text has the encoding ASCII, else there is a `b` behind the mode. -/
def OpenSeqIs (W : MhW U F) (text : Bool) (h : Eh U F) : Nat → Mbx F × U → Kt U F F → Prop
  | 0, s, _ => h .modelFuel s
  | n + 1, s, k =>
    let path := pj s.1.path (cs ".mh_sequences")
    let op := fun (m : String) => if text = true then W.openT path (cs m) else W.openF path (cs (m ++ "b"))
    Out (fun e s => if W.isA "FileNotFoundError" e = true then
        Out (fun e s => if W.isA "FileExistsError" e = true then OpenSeqIs W text h n s k else h e s) (op "x+") s k
      else h e s) (op "r+") s k
theorem openSeq_iff {text : Bool} : ∀ {n : Nat} {s : Mbx F × U} {k : Kt U F F}, Tries (openSeq W text n s) k h ↔ OpenSeqIs W text h n s k
  | 0, s, k => tries_raise
  | n + 1, s, k => by
    unfold openSeq OpenSeqIs; rw [tries_bind, tries_self]; dsimp only
    have e : ∀ m : String, (if text = true then W.openT (pj s.1.path (cs ".mh_sequences")) (cs m) else W.openF (pj s.1.path (cs ".mh_sequences")) (cs m ++ cs "b")) = if text = true then W.openT (pj s.1.path (cs ".mh_sequences")) (cs m) else W.openF (pj s.1.path (cs ".mh_sequences")) (cs (m ++ "b")) := by
      intro m; rw [show cs (m ++ "b") = cs m ++ cs "b" by simp [cs]]
    rw [e, e, tries_bind, tries_catch, tries_bind, tries_low]
    refine tries_congr (fun f u => ?_) fun x u => ite_iff ?_ Iff.rfl
    · (try dsimp only); rw [tries_pure]; exact tries_pure
    · (try dsimp only); rw [tries_pure]; (try dsimp only); rw [tries_bind, tries_catch, tries_bind, tries_low]
      refine tries_congr (fun f u => ?_) fun x u => ite_iff ?_ Iff.rfl
      · (try dsimp only); rw [tries_pure]; exact tries_pure
      · (try dsimp only); rw [tries_pure]; exact openSeq_iff
/-- Nothing if it is locked. Else .mh_sequences is opened, binary, and is the file of the mailbox, also if the locking fails; _lock_file of it; then the mailbox is locked. -/
def LockIs (W : MhW U F) (n : Nat) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := if s.1.locked = true then k () s else
  OpenSeqIs W false h n s fun f s => Out h (lockFile W.toLkW f true) ({ s.1 with file := some f }, s.2) fun _ s => k () ({ s.1 with locked := true }, s.2)
theorem lock_iff {n : Nat} {k : Kt U F Unit} : Tries (lock W n s) k h ↔ LockIs W n h s k := by
  unfold lock LockIs; rw [tries_bind, tries_self, tries_ite]
  cases c : s.1.locked with
  | true => simp only [Bool.true_eq_false, ite_false, ite_true]; exact tries_pure
  | false => simp only [Bool.false_eq_true, ite_false, ite_true]; rw [tries_bind, ← openSeq_iff]; exact tries_congr (fun f s => by pushO []) fun _ _ => Iff.rfl
/-- Nothing if it is not locked. Else _unlock_file and _sync_close of the file of the mailbox; then it has no file and is not locked. If it has no file: AttributeError. -/
def UnlockIs (W : MhW U F) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := if s.1.locked = true then match s.1.file with
    | none => h (.named "AttributeError" "'MH' object has no attribute '_file'") s
    | some f => Out h (unlockFile W.toLkW f) s fun _ s => Out h (syncClose W.toLkW f) s fun _ s => k () ({ s.1 with file := none, locked := false }, s.2)
  else k () s
theorem unlock_iff {k : Kt U F Unit} : Tries (unlock W s) k h ↔ UnlockIs W h s k := by
  unfold unlock UnlockIs; rw [tries_bind, tries_self]; dsimp only; rw [tries_ite]; refine ite_iff ?_ tries_pure
  cases s.1.file with
  | none => exact tries_raise
  | some f => pushO []
theorem close_iff {k : Kt U F Unit} : Tries (close W s) k h ↔ UnlockIs W h s k := by
  unfold close; rw [tries_bind, tries_self, tries_ite]
  cases c : s.1.locked with
  | true => rw [ite_eq_left rfl]; exact unlock_iff
  | false => unfold UnlockIs; rw [c, ite_eq_right (by decide), ite_eq_right (by decide)]; exact tries_pure
/-- Each line that is good gives a sequence with its messages, or takes its name away if there are none; the first other line is a FormatError with the line, without the white space at its end. -/
def LinesIs (W : MhW U F) (all : List Int) (f : F) (h : Eh U F) : Nat → Sq → Mbx F × U → Kt U F Sq → Prop
  | 0, _, s, _ => h .modelFuel s
  | n + 1, d, s, k => Out h (W.nextLine f) s fun l s => match l with
    | none => k d s
    | some line => (∃ name r, Line all line name r ∧ LinesIs W all f h n (if r = [] then d.filter fun p => p.1 ≠ name else putS d name r) s k) ∨
      ((¬∃ name r, Line all line name r) ∧ h (.named "FormatError" (Zf.str (cs "Invalid sequence specification: " ++ rstrip line))) s)
theorem lines_iff {all : List Int} {f : F} : ∀ {n : Nat} {d : Sq} {s : Mbx F × U} {k : Kt U F Sq}, Tries (seqLines W all f n d s) k h ↔ LinesIs W all f h n d s k
  | 0, d, s, k => tries_raise
  | n + 1, d, s, k => by
    unfold seqLines LinesIs; rw [tries_bind, tries_low]; refine tries_congr (fun l u => ?_) fun _ _ => Iff.rfl
    cases l with
    | none => exact tries_pure
    | some line =>
      dsimp only
      cases p : parse all line with
      | none =>
        have no : ¬∃ name r, Line all line name r := fun ⟨n, r, x⟩ => by rw [(parse_iff _ _ _ _).2 x] at p; simp at p
        refine (tries_raise).trans ⟨fun x => .inr ⟨no, x⟩, fun x => ?_⟩
        rcases x with ⟨n, r, x, _⟩ | ⟨_, x⟩; exact absurd ⟨n, r, x⟩ no; exact x
      | some q =>
        obtain ⟨name, r⟩ := q
        have yes := (parse_iff _ _ _ _).1 p
        dsimp only; rw [enter_eq]; refine lines_iff.trans ⟨fun x => .inl ⟨name, r, yes, x⟩, fun x => ?_⟩
        rcases x with ⟨n', r', y, x⟩ | ⟨no, _⟩
        · have := ((parse_iff _ _ _ _).2 y).symm.trans p; injection this with this; injection this with a b; subst a b; exact x
        · exact absurd ⟨name, r, yes⟩ no
/-- An empty dict if there is no .mh_sequences. Else the keys of the mailbox, and the sequences of the lines; the file is closed, also after an exception. -/
def GetSeqIs (W : MhW U F) (n : Nat) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Sq) : Prop :=
  Out (fun e s => if W.isA "FileNotFoundError" e = true then k [] s else h e s) (W.openT (pj s.1.path (cs ".mh_sequences")) (cs "r")) s fun f s =>
    let bad : Eh U F := fun e s => Out h (W.close f) s fun _ s => h e s
    KeysIs W bad s fun all s => LinesIs W all f bad n [] s fun d s => Out h (W.close f) s fun _ s => k d s
theorem getSeq_iff {n : Nat} {k : Kt U F Sq} : Tries (getSequences W n s) k h ↔ GetSeqIs W n h s k := by
  unfold getSequences GetSeqIs; rw [tries_bind, tries_catch, tries_bind, tries_self, tries_bind, tries_low]
  refine tries_congr (fun f u => ?_) fun e u => ite_iff ?_ Iff.rfl
  · (try dsimp only); rw [tries_pure]; (try dsimp only); rw [tries_finally, tries_bind]; simp only [tries_low]
    rw [← keys_iff]; refine tries_congr (fun all s => lines_iff) fun _ _ => Iff.rfl
  · (try dsimp only); rw [tries_pure]; exact tries_pure
theorem getSeq_then {β : Type} {n : Nat} {f : Sq → HM U F β} {k : Kt U F β} {K : Kt U F Sq} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((getSequences W n >>= f) s) k h ↔ GetSeqIs W n h s K := by
  rw [tries_bind, ← getSeq_iff]; exact tries_congr g fun _ _ => Iff.rfl
/-- These texts are written, one after the other. -/
def WritesIs (W : MhW U F) (f : F) (h : Eh U F) : List T → Mbx F × U → (Mbx F × U → Prop) → Prop
  | [], s, k => k s
  | t :: l, s, k => Out h (W.writeT f t) s fun _ s => WritesIs W f h l s k
theorem writes_app {f : F} : ∀ {a b : List T} {s : Mbx F × U} {k : Mbx F × U → Prop}, WritesIs W f h (a ++ b) s k ↔ WritesIs W f h a s fun s => WritesIs W f h b s k
  | [], b, s, k => Iff.rfl
  | t :: a, b, s, k => tries_congr (fun _ _ => writes_app) fun _ _ => Iff.rfl
/-- What is left to write behind the number `p` -/
def rest (p : Int) (comp : Bool) (l : List Int) : List T := match runs (p :: l) with
  | [] => []
  | (_, b) :: r => if p = b then pieces (if comp = true then some p else none) r else (if comp = true then [] else [cs "-"]) ++ pieces (some b) r
theorem seqKeys_iff {f : F} {k : Kt U F Unit} : ∀ {l : List Int} {p : Int} {comp : Bool} {s : Mbx F × U}, Tries (seqKeys W f l (some p) comp s) k h ↔ WritesIs W f h (rest p comp l) s (k ())
  | [], p, comp, s => by
    unfold seqKeys; rw [tries_low]; show _ ↔ WritesIs W f h (if p = p then _ else _) s (k ()); rw [ite_eq_left rfl]
    cases comp <;> exact Iff.rfl
  | key :: l, p, comp, s => by
    obtain ⟨b, r, e, le⟩ := runs_head key l
    have R : runs (p :: key :: l) = if key = p + 1 then (p, b) :: r else (p, p) :: (key, b) :: r := by rw [runs, e]
    have A : ∀ c, rest key c l = if key = b then pieces (if c = true then some key else none) r else (if c = true then [] else [cs "-"]) ++ pieces (some b) r := by intro c; unfold rest; rw [e]
    unfold seqKeys; rw [tries_ite]
    by_cases c : key = p + 1
    · rw [ite_eq_left (by rw [c]; congr 1; omega)]
      have G : rest p comp (key :: l) = (if comp = true then [] else [cs "-"]) ++ rest key true l := by
        rw [A]; unfold rest; rw [R, ite_eq_left c]; dsimp only; rw [ite_eq_right (by omega)]; congr 1
        by_cases q : key = b
        · subst q; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right q, ite_eq_left rfl]; rfl
      rw [G]; cases comp with
      | true => simp only [Bool.true_eq_false, ite_false, ite_true, List.nil_append]; exact seqKeys_iff
      | false => simp only [Bool.false_eq_true, ite_false, ite_true]; rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => seqKeys_iff) fun _ _ => Iff.rfl
    · rw [ite_eq_right (by intro x; injection x with x; omega), tries_ite]
      have G : rest p comp (key :: l) = ((if comp = true then str p else []) ++ cs " " ++ str key) :: rest key false l := by
        rw [A]; unfold rest; rw [R, ite_eq_right c]; dsimp only; rw [ite_eq_left rfl]; cases comp <;> simp [pieces]
      rw [G]; cases comp with
      | true => simp only [ite_true]; rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => seqKeys_iff) fun _ _ => Iff.rfl
      | false => simp only [Bool.false_eq_true, ite_false]; rw [tries_bind, tries_low]; exact tries_congr (fun _ _ => seqKeys_iff) fun _ _ => Iff.rfl
theorem seqKeys0_iff {f : F} {k : Kt U F Unit} {l : List Int} : Tries (seqKeys W f l none false s) k h ↔ WritesIs W f h (pieces none (runs l)) s (k ()) := by
  cases l with
  | nil => unfold seqKeys; rw [tries_low]; exact Iff.rfl
  | cons key l =>
    obtain ⟨b, r, e, le⟩ := runs_head key l
    unfold seqKeys; rw [tries_ite, ite_eq_right (by simp), tries_ite, ite_eq_right (by decide), tries_bind, tries_low]
    have G : pieces none (runs (key :: l)) = (cs " " ++ str key) :: rest key false l := by unfold rest; rw [e]; simp [pieces]
    rw [G]; exact tries_congr (fun _ _ => seqKeys_iff) fun _ _ => Iff.rfl
/-- What is written for the sequences: for each that has a key its name with a colon and then its rows of numbers, sorted and each once, as ` 3` or ` 3-7`, and the line end -/
def allPieces (d : Sq) : List T := d.flatMap fun p => if p.2 = [] then [] else (p.1 ++ cs ":") :: pieces none (runs (sortS p.2))
theorem seqAll_iff {f : F} {k : Kt U F Unit} : ∀ {d : Sq} {s : Mbx F × U}, Tries (seqAll W f d s) k h ↔ WritesIs W f h (allPieces d) s (k ())
  | [], s => tries_pure
  | (name, keys) :: r, s => by
    unfold seqAll allPieces; rw [List.flatMap_cons, writes_app, tries_ite]
    by_cases c : keys = []
    · subst c; rw [ite_eq_left (show ([] : List Int).length = 0 from rfl), ite_eq_left rfl]; exact seqAll_iff
    · rw [ite_eq_right (by simpa using c), ite_eq_right c, tries_bind, tries_low]
      refine tries_congr (fun _ _ => ?_) fun _ _ => Iff.rfl
      dsimp only; rw [tries_bind, seqKeys0_iff]
      have g : ∀ (l : List T) (s : Mbx F × U), WritesIs W f h l s (fun s => Tries (seqAll W f r s) k h) ↔ WritesIs W f h l s fun s => WritesIs W f h (allPieces r) s (k ()) := by
        intro l; induction l with
        | nil => intro s; exact seqAll_iff
        | cons t l ih => intro s; exact tries_congr (fun _ _ => ih _) fun _ _ => Iff.rfl
      exact g _ _
/-- .mh_sequences is opened as text, or made; it is emptied by its name; the sequences are written; _sync_close, also after an exception. -/
def SetSeqIs (W : MhW U F) (n : Nat) (d : Sq) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop :=
  OpenSeqIs W true h n s fun f s =>
    let bad : Eh U F := fun e s => Out h (syncClose W.toLkW f) s fun _ s => h e s
    Out bad (W.osTrunc (W.nameOf f)) s fun i s => Out bad (W.osClose i) s fun _ s => WritesIs W f bad (allPieces d) s fun s => Out h (syncClose W.toLkW f) s k
theorem setSeq_iff {n : Nat} {d : Sq} {k : Kt U F Unit} : Tries (setSequences W n d s) k h ↔ SetSeqIs W n d h s k := by
  unfold setSequences SetSeqIs; rw [tries_bind, ← openSeq_iff]; refine tries_congr (fun f s => ?_) fun _ _ => Iff.rfl
  pushO [seqAll_iff]
/-- The sequences are read. The key goes to the end of each that the message has, and is taken away, once, from the others; the names of the message that are new, each once, have only this key. All are written. -/
def DumpSeqIs (W : MhW U F) (n : Nat) (pending : List T) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := GetSeqIs W n h s fun d s =>
  SetSeqIs W n (d.map (fun p => (p.1, if p.1 ∈ pending then p.2 ++ [key] else p.2.erase key)) ++ (pending.eraseDups.filter fun s => s ∉ d.map (·.1)).map fun s => (s, [key])) h s k
theorem dumpSeq_iff {n : Nat} {pending : List T} {key : Int} {k : Kt U F Unit} : Tries (dumpSequences W n pending key s) k h ↔ DumpSeqIs W n pending key h s k := by
  unfold dumpSequences DumpSeqIs; exact getSeq_then fun d s => by rw [merged_eq]; exact setSeq_iff
/-- `open(<path>/<key>, mode)`, where an OSError with ENOENT is KeyError('No message with key: <key>') -/
def OpenKeyIs (W : MhW U F) (key : Int) (mode : String) (h : Eh U F) (s : Mbx F × U) (k : Kt U F F) : Prop :=
  Out (fun e s => if W.isA "OSError" e = true then (if W.errno "ENOENT" e = true then h (Md.missing (str key)) s else h e s) else h e s) (W.openF (pj s.1.path (str key)) (cs mode)) s k
theorem openKey_iff {key : Int} {mode : String} {k : Kt U F F} : Tries (openKey W key (cs mode) s) k h ↔ OpenKeyIs W key mode h s k := by unfold openKey OpenKeyIs missing; pushO [tries_catch]
theorem openKey_then {β : Type} {key : Int} {mode : String} {f : F → HM U F β} {k : Kt U F β} {K : Kt U F F} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((openKey W key (cs mode) >>= f) s) k h ↔ OpenKeyIs W key mode h s K := by
  rw [tries_bind, ← openKey_iff]; exact tries_congr g fun _ _ => Iff.rfl
/-- The file is opened, `rb+`, closed and removed. -/
def RemoveIs (W : MhW U F) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := OpenKeyIs W key "rb+" h s fun f s => Out h (W.close f) s fun _ s => Out h (W.remove (pj s.1.path (str key))) s k
theorem remove_iff {key : Int} {k : Kt U F Unit} : Tries (remove W key s) k h ↔ RemoveIs W key h s k := by unfold remove RemoveIs; exact openKey_then fun f s => by pushO []
/-- `body` for a file, with _lock_file before it if the mailbox is locked, and then _unlock_file after it, also after an exception; `close` at the end, also after an exception of all these -/
def Under {α : Type} (W : MhW U F) (f : F) (close : M U Unit) (body : Eh U F → Mbx F × U → Kt U F α → Prop) (h : Eh U F) (s : Mbx F × U) (k : Kt U F α) : Prop :=
  let bad : Eh U F := fun e s => Out h close s fun _ s => h e s
  let done := fun (go : Mbx F × U → Prop) s => if s.1.locked = true then Out bad (unlockFile W.toLkW f) s fun _ s => go s else go s
  let run := fun s => body (fun e s => done (bad e) s) s fun a s => done (fun s => Out h close s fun _ s => k a s) s
  if s.1.locked = true then Out bad (lockFile W.toLkW f true) s fun _ s => run s else run s
theorem under_iff {α : Type} {f : F} {c : M U Unit} {b : HM U F α} {B : Eh U F → Mbx F × U → Kt U F α → Prop} (H : ∀ (h : Eh U F) s k, Tries (b s) k h ↔ B h s k) {k : Kt U F α} :
    Tries (finallyX (locked_ W f b) (low c) s) k h ↔ Under W f c B h s k := by
  unfold locked_ Under; rw [tries_finally, tries_bind, tries_self, tries_ite]; simp only [← H]
  have e : ∀ s : Mbx F × U, Tries (finallyX b (do if (← self_).locked = true then low (unlockFile W.toLkW f)) s) (fun a s => Tries (low c s) (fun _ s => k a s) h) (fun e s => Tries (low c s) (fun _ s => h e s) h) ↔
      Tries (b s) (fun a s => if s.1.locked = true then Out (fun e s => Out h c s fun _ s => h e s) (unlockFile W.toLkW f) s fun _ s => Out h c s fun _ s => k a s else Out h c s fun _ s => k a s)
        fun e s => if s.1.locked = true then Out (fun e s => Out h c s fun _ s => h e s) (unlockFile W.toLkW f) s fun _ s => Out h c s fun _ s => h e s else Out h c s fun _ s => h e s := by
    intro s; rw [tries_finally]
    refine tries_congr (fun a s => ?_) fun e s => ?_
    · rw [tries_bind, tries_self, tries_ite]; refine ite_iff ?_ ?_
      · simp only [tries_low]
      · rw [tries_pure, tries_low]
    · rw [tries_bind, tries_self, tries_ite]; refine ite_iff ?_ ?_
      · simp only [tries_low]
      · rw [tries_pure, tries_low]
  refine ite_iff ?_ ?_
  · rw [tries_bind, tries_low]; simp only [e]; exact tries_congr (fun _ _ => Iff.rfl) fun _ _ => tries_low
  · exact e s
/-- The file of the key is opened, `rb+`; with the lock: it is emptied, the message is written by _dump_message without mangling, and for an MHMessage the sequences are written. At the end _sync_close. -/
def SetIs (W : MhW U F) (n : Nat) (key : Int) (m : HIn) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := OpenKeyIs W key "rb+" h s fun f s =>
  Under W f (syncClose W.toLkW f) (fun h s k => Out h (W.osTrunc (pj s.1.path (str key))) s fun i s => Out h (W.osClose i) s fun _ s => Out h (dumpTo W.toSfW f false n m.msg false) s fun _ s =>
    match m.seqs with | some p => DumpSeqIs W n p key h s k | none => k () s) h s k
theorem set_iff {n : Nat} {key : Int} {m : HIn} {k : Kt U F Unit} : Tries (setitem W n key m s) k h ↔ SetIs W n key m h s k := by
  unfold setitem SetIs; refine openKey_then fun f s => under_iff fun h s k => ?_
  obtain ⟨m, q⟩ := m; cases q <;> pushO [dumpSeq_iff]
/-- The names of the sequences with the key are given to the message, in their order. -/
def AddSeqsIs (W : MhW U F) (m : Nat) (h : Eh U F) : List T → Mbx F × U → (Mbx F × U → Prop) → Prop
  | [], s, k => k s
  | t :: l, s, k => Out h (W.addSeq m t) s fun _ s => AddSeqsIs W m h l s k
theorem addSeqs_iff {m : Nat} {key : Int} {k : Kt U F Unit} : ∀ {d : Sq} {s : Mbx F × U}, Tries (addSeqs W m key d s) k h ↔ AddSeqsIs W m h ((d.filter fun p => key ∈ p.2).map (·.1)) s (k ())
  | [], s => tries_pure
  | (name, l) :: r, s => by
    unfold addSeqs; dsimp only; rw [tries_ite]
    by_cases c : key ∈ l
    · rw [ite_eq_left c, List.filter_cons_of_pos (by simpa using c), tries_bind, tries_low]; exact tries_congr (fun _ _ => addSeqs_iff) fun _ _ => Iff.rfl
    · rw [ite_eq_right c, List.filter_cons_of_neg (by simpa using c)]; exact addSeqs_iff
/-- The mode in which a message is read -/
def rmode (s : Mbx F) : String := if s.locked = true then "rb+" else "rb"
theorem openRead_then {β : Type} {key : Int} {f : F → HM U F β} {k : Kt U F β} {K : Kt U F F} (g : ∀ p s, Tries (f p s) k h ↔ K p s) : Tries ((openRead W key >>= f) s) k h ↔ OpenKeyIs W key (rmode s.1) h s K := by
  have e : openRead W key s = openKey W key (cs (rmode s.1)) s := by
    show openKey W key (if s.1.locked = true then cs "rb+" else cs "rb") s = _
    unfold rmode; split <;> rfl
  rw [← openKey_then g, tries_bind, tries_bind, e]
/-- The file is opened, and with the lock an MHMessage is made of it; it is closed. Then the sequences are read, and the message gets those that have the key. -/
def MessageIs (W : MhW U F) (n : Nat) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Nat) : Prop := OpenKeyIs W key (rmode s.1) h s fun f s =>
  Under W f (W.close f) (fun h s k => Out h (W.buildM f) s k) h s fun m s => GetSeqIs W n h s fun d s => AddSeqsIs W m h ((d.filter fun p => key ∈ p.2).map (·.1)) s fun s => k m s
theorem message_iff {n : Nat} {key : Int} {k : Kt U F Nat} : Tries (getMessage W n key s) k h ↔ MessageIs W n key h s k := by
  unfold getMessage MessageIs; refine openRead_then fun f s => ?_
  rw [tries_bind, under_iff (B := fun h s k => Out h (W.buildM f) s k) fun h s k => tries_low]
  have : ∀ (m : Nat) (s : Mbx F × U), Tries ((getSequences W n >>= fun d => addSeqs W m key d >>= fun _ => (return m : HM U F Nat)) s) k h ↔ GetSeqIs W n h s fun d s => AddSeqsIs W m h ((d.filter fun p => key ∈ p.2).map (·.1)) s fun s => k m s := by
    intro m s; exact getSeq_then fun d s => by rw [tries_bind, addSeqs_iff]; simp only [tries_pure]
  simp only [this]
/-- All bytes of the file with `\n` for os.linesep, read with the lock; the file is closed. -/
def BytesIs (W : MhW U F) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F B) : Prop := OpenKeyIs W key (rmode s.1) h s fun f s =>
  Under W f (W.close f) (fun h s k => Out h (W.read f (-1)) s fun b s => k (unl W.linesep b) s) h s k
theorem bytes_iff {key : Int} {k : Kt U F B} : Tries (getBytes W key s) k h ↔ BytesIs W key h s k := by
  unfold getBytes BytesIs; exact openRead_then fun f s => under_iff fun h s k => by pushO []
/-- A _ProxyFile of the open file, `rb`, that stands where the file does -/
def FileIs (W : MhW U F) (key : Int) (h : Eh U F) (s : Mbx F × U) (k : Kt U F (Px F)) : Prop := OpenKeyIs W key "rb" h s fun f s => Out h (W.tell f) s fun t s => k ⟨cs "_ProxyFile", false, some f, some t, none, none⟩ s
theorem file_iff {key : Int} {k : Kt U F (Px F)} : Tries (getFile W key s) k h ↔ FileIs W key h s k := by unfold getFile FileIs; exact openKey_then fun f s => by pushO []
/-- The names in the directory that are directories -/
def FoldersIs (W : MhW U F) (h : Eh U F) : List T → Mbx F × U → Kt U F (List T) → Prop
  | [], s, k => k [] s
  | e :: l, s, k => Out h (W.isdir (pj s.1.path e)) s fun d s => FoldersIs W h l s fun x s => k (if d = true then e :: x else x) s
theorem folders_iff : ∀ {l : List T} {s : Mbx F × U} {k : Kt U F (List T)}, Tries (folders W l s) k h ↔ FoldersIs W h l s k
  | [], s, k => tries_pure
  | e :: l, s, k => by
    unfold folders FoldersIs; rw [tries_bind, tries_self, tries_bind, tries_low]
    refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
    dsimp only; rw [tries_ite]; cases d with
    | true => rw [ite_eq_left rfl, tries_bind, ← folders_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
    | false => rw [ite_eq_right (by decide)]; exact folders_iff
def ListIs (W : MhW U F) (h : Eh U F) (s : Mbx F × U) (k : Kt U F (List T)) : Prop := Out h (W.listdir s.1.path) s fun l s => FoldersIs W h l s k
theorem list_iff {k : Kt U F (List T)} : Tries (listFolders W s) k h ↔ ListIs W h s k := by unfold listFolders ListIs; pushO [folders_iff]
/-- An `MH` for the directory <folder> in the mailbox, with its factory; whether it is made if it is not there is `create`. -/
def FolderIs (W : MhW U F) (create : Bool) (name : T) (h : Eh U F) (s : Mbx F × U) (k : Kt U F (Mbx F)) : Prop :=
  InitIs W (pj s.1.path name, s.1.factory, create) (fun e u => h e (s.1, u)) s.2 fun d u => k d (s.1, u)
theorem folder_iff {name : T} {k : Kt U F (Mbx F)} : Tries (getFolder W name s) k h ↔ FolderIs W false name h s k := by unfold getFolder FolderIs; rw [tries_bind, tries_self, tries_low, ← init_iff]
theorem addFolder_iff {name : T} {k : Kt U F (Mbx F)} : Tries (addFolder W name s) k h ↔ FolderIs W true name h s k := by unfold addFolder FolderIs; rw [tries_bind, tries_self, tries_low, ← init_iff]
/-- The folder holds nothing, or only .mh_sequences, which is removed; then it is removed. Else a NotEmptyError with the path of the mailbox, not of the folder. -/
def RmFolderIs (W : MhW U F) (name : T) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop :=
  let path := pj s.1.path name
  Out h (W.listdir path) s fun l s' => match l with
    | [] => Out h (W.rmdir path) s' k
    | [e] => if e = cs ".mh_sequences" then Out h (W.remove (pj path (cs ".mh_sequences"))) s' fun _ s' => Out h (W.rmdir path) s' k else h (.named "NotEmptyError" (Zf.str (cs "Folder not empty: " ++ s.1.path))) s'
    | _ => h (.named "NotEmptyError" (Zf.str (cs "Folder not empty: " ++ s.1.path))) s'
theorem rmFolder_iff {name : T} {k : Kt U F Unit} : Tries (removeFolder W name s) k h ↔ RmFolderIs W name h s k := by
  unfold removeFolder RmFolderIs; rw [tries_bind, tries_self]; dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun l u => ?_) fun _ _ => Iff.rfl
  match l with
  | [] => pushO []; simp
  | [e] => by_cases c : e = cs ".mh_sequences" <;> pushO [] <;> simp [c]
  | a :: b :: l => pushO []; simp
/-- For the messages in order, with `i` before the first: one whose key is not the next number gets that number, by link and unlink, or by rename if link is missing or not permitted. The pairs of old and new keys, and the last number -/
def MovesIs (W : MhW U F) (h : Eh U F) : List Int → Int → Mbx F × U → Kt U F (List (Int × Int) × Int) → Prop
  | [], i, s, k => k ([], i) s
  | key :: l, i, s, k => if key = i + 1 then MovesIs W h l (i + 1) s k else
    let a := pj s.1.path (str key); let b := pj s.1.path (str (i + 1))
    let go := fun s => MovesIs W h l (i + 1) s fun r s => k ((key, i + 1) :: r.1, r.2) s
    Out (fun e s => if W.isA "AttributeError" e = true ∨ W.isA "PermissionError" e = true then Out h (W.rename a b) s fun _ s => go s else h e s) (W.link a b) s fun _ s => Out h (W.unlink a) s fun _ s => go s
theorem moves_iff : ∀ {l : List Int} {i : Int} {s : Mbx F × U} {k : Kt U F (List (Int × Int) × Int)}, Tries (moves W l i s) k h ↔ MovesIs W h l i s k
  | [], i, s, k => tries_pure
  | key :: l, i, s, k => by
    unfold moves MovesIs; rw [tries_ite]
    by_cases c : key = i + 1
    · rw [ite_eq_right (by omega), ite_eq_left c]; exact moves_iff
    · rw [ite_eq_left (by omega), ite_eq_right c, tries_bind, tries_self]; dsimp only
      have g : ∀ s : Mbx F × U, Tries ((moves W l (i + 1) >>= fun r => (return ((key, i + 1) :: r.1, r.2) : HM U F _)) s) k h ↔ MovesIs W h l (i + 1) s fun r s => k ((key, i + 1) :: r.1, r.2) s := by
        intro s; rw [tries_bind, ← moves_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
      rw [tries_bind, tries_catch, tries_bind, tries_low]
      refine tries_congr (fun _ u => ?_) fun e u => ite_iff' (by simp) ?_ Iff.rfl
      · dsimp only; rw [tries_pure, tries_ite, ite_eq_left rfl, tries_bind, tries_low]; exact tries_congr (fun _ _ => g _) fun _ _ => Iff.rfl
      · rw [tries_bind, tries_low]; refine tries_congr (fun _ _ => ?_) fun _ _ => Iff.rfl
        dsimp only; rw [tries_pure, tries_ite, ite_eq_right (by decide)]; exact g _
/-- The first number that is `old` becomes `new`. -/
def swap (l : List Int) (c : Int × Int) : List Int := if c.1 ∈ l then l.set (l.idxOf c.1) c.2 else l
theorem renum_eq (c : Int × Int) : ∀ l : List Int, renum l c = swap l c
  | [] => rfl
  | k :: r => by
    have ih := renum_eq c r
    unfold swap at *; rw [renum]
    by_cases q : k = c.1
    · subst q; simp
    · rw [ite_eq_right q, ih]; simp only [List.mem_cons, Ne.symm q, false_or]
      split
      · rw [List.idxOf_cons, show (k == c.1) = false by simpa using q]; rfl
      · rfl
/-- The sequences are read, then the keys. After the renaming the next key is the number of messages and 1. If there was a change, the keys in the sequences are changed, one change after the other, and these are written. -/
def PackIs (W : MhW U F) (n : Nat) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Unit) : Prop := GetSeqIs W n h s fun d s => KeysIs W h s fun l s => MovesIs W h l 0 s fun r s =>
  let s : Mbx F × U := ({ s.1 with nextKey := some (r.2 + 1) }, s.2)
  if r.1 = [] then k () s else SetSeqIs W n (d.map fun p => (p.1, r.1.foldl swap p.2)) h s k
theorem pack_iff {n : Nat} {k : Kt U F Unit} : Tries (pack W n s) k h ↔ PackIs W n h s k := by
  unfold pack PackIs; refine getSeq_then fun d s => keys_then fun l s => ?_
  rw [tries_bind, ← moves_iff]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  rw [tries_bind, tries_set, tries_ite]; refine ite_iff' (by simp) tries_pure ?_
  rw [show renum = swap from funext fun l => funext fun c => renum_eq c l]; exact setSeq_iff
/-- The new key is 1 behind the greatest, or 1. Its file is made, `xb+`, and locked if the mailbox is. The message is written by _dump_message without mangling, and for an MHMessage the sequences are written; then _unlock_file, if the mailbox is locked, and _sync_close. If the writing raises, the file is unlocked, closed and removed; and then, if the mailbox is locked, _unlock_file is called again, with the closed file: if this raises, it is that exception which goes on. After any other exception the file is unlocked and closed and stays. -/
def AddIs (W : MhW U F) (n : Nat) (m : HIn) (h : Eh U F) (s : Mbx F × U) (k : Kt U F Int) : Prop := KeysIs W h s fun l s =>
  let key := l.max?.elim 1 (· + 1)
  let path := pj s.1.path (str key)
  Out h (W.openF path (cs "xb+")) s fun f s =>
    let bad : Eh U F := fun e s => Out h (syncClose W.toLkW f) s fun _ s => h e s
    let unl := fun (h : Eh U F) (s : Mbx F × U) (k : Mbx F × U → Prop) => if s.1.locked = true then Out h (unlockFile W.toLkW f) s fun _ s => k s else k s
    let esc : Eh U F := fun e s => unl bad s fun s => bad e s
    let gone : Eh U F := fun e s => unl h s fun s => h e s
    let go := fun s => Out (fun e s => unl esc s fun s => Out esc (syncClose W.toLkW f) s fun _ s => Out gone (W.remove path) s fun _ s => gone e s) (dumpTo W.toSfW f false n m.msg false) s fun _ s =>
      let fin := fun s => unl bad s fun s => Out h (syncClose W.toLkW f) s fun _ s => k key s
      match m.seqs with | some p => DumpSeqIs W n p key esc s fun _ s => fin s | none => fin s
    if s.1.locked = true then Out bad (lockFile W.toLkW f true) s fun _ s => go s else go s
theorem fresh_iff {S : Type} {m : M (Bool × S) Unit} {key : Int} {s : S} {k : Int → S → Prop} {h : PyExc → S → Prop} : Tries (fresh m key s) k h ↔ Tries (m (false, s)) (fun _ s => k key s.2) fun e s => h e s.2 := by
  unfold fresh; dsimp only; rcases m (false, s) with ⟨_ | _, b, s⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
theorem add_iff {n : Nat} {m : HIn} {k : Kt U F Int} : Tries (add W n m s) k h ↔ AddIs W n m h s k := by
  unfold add AddIs; refine keys_then fun l s => ?_
  dsimp only
  generalize l.max?.elim 1 (· + 1) = key
  unfold addAs; rw [tries_bind, tries_self]
  rw [tries_bind, tries_low]; refine tries_congr (fun f u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [fresh_iff]; unfold addBody
  obtain ⟨m, q⟩ := m
  cases q with
  | none => pushO [tries_catch, ite_true, Bool.true_eq_false, ite_false, ← dumpSeq_iff]
  | some p => pushO [tries_catch, ite_true, Bool.true_eq_false, ite_false, ← dumpSeq_iff]
end

/-- Only the function `g` does these steps, for every outside and every state. -/
def HOnly {A : Type} {α : Type → Type → Type} (Steps : ∀ {U F : Type}, MhW U F → A → Eh U F → Mbx F × U → Kt U F (α U F) → Prop) (g : ∀ {U F : Type}, MhW U F → A → HM U F (α U F)) : Prop :=
  ∀ (U F : Type) (W : MhW U F), Only (fun a s R => Steps W a (Err R) s (Ret R)) (g W)
/-- The methods of `MH`. The number in front among the arguments is the bound of the loops. -/
structure MhFns where
  init : ∀ {U F : Type}, MhW U F → T × Option Nat × Bool → M U (Mbx F) := fun W a => Mh.init W a.1 a.2.1 a.2.2
  add : ∀ {U F : Type}, MhW U F → Nat × HIn → HM U F Int := fun W a => Mh.add W a.1 a.2
  remove : ∀ {U F : Type}, MhW U F → Int → HM U F Unit := Mh.remove
  set : ∀ {U F : Type}, MhW U F → Nat × Int × HIn → HM U F Unit := fun W a => setitem W a.1 a.2.1 a.2.2
  message : ∀ {U F : Type}, MhW U F → Nat × Int → HM U F Nat := fun W a => getMessage W a.1 a.2
  bytes : ∀ {U F : Type}, MhW U F → Int → HM U F B := getBytes
  file : ∀ {U F : Type}, MhW U F → Int → HM U F (Px F) := getFile
  keys : ∀ {U F : Type}, MhW U F → Unit → HM U F (List Int) := fun W _ => iterkeys W
  has : ∀ {U F : Type}, MhW U F → Int → HM U F Bool := contains
  len : ∀ {U F : Type}, MhW U F → Unit → HM U F Nat := fun W _ => Mh.len W
  openSeq : ∀ {U F : Type}, MhW U F → Nat × Bool → HM U F F := fun W a => Mh.openSeq W a.2 a.1
  lock : ∀ {U F : Type}, MhW U F → Nat → HM U F Unit := Mh.lock
  unlock : ∀ {U F : Type}, MhW U F → Unit → HM U F Unit := fun W _ => Mh.unlock W
  flush : ∀ {U F : Type}, HM U F Unit := Mh.flush
  close : ∀ {U F : Type}, MhW U F → Unit → HM U F Unit := fun W _ => Mh.close W
  folders : ∀ {U F : Type}, MhW U F → Unit → HM U F (List T) := fun W _ => listFolders W
  folder : ∀ {U F : Type}, MhW U F → T → HM U F (Mbx F) := getFolder
  addFolder : ∀ {U F : Type}, MhW U F → T → HM U F (Mbx F) := Mh.addFolder
  rmFolder : ∀ {U F : Type}, MhW U F → T → HM U F Unit := removeFolder
  getSeq : ∀ {U F : Type}, MhW U F → Nat → HM U F Sq := getSequences
  setSeq : ∀ {U F : Type}, MhW U F → Nat × Sq → HM U F Unit := fun W a => setSequences W a.1 a.2
  pack : ∀ {U F : Type}, MhW U F → Nat → HM U F Unit := Mh.pack
  dumpSeq : ∀ {U F : Type}, MhW U F → Nat × List T × Int → HM U F Unit := fun W a => dumpSequences W a.1 a.2.1 a.2.2
/-- What each method does. flush does nothing and gives None. -/
structure MhSpec (G : MhFns) : Prop where
  init : ∀ (U F : Type) (W : MhW U F), Only (fun a u R => InitIs W a (Err R) u (Ret R)) (G.init W)
  add : HOnly (α := fun _ _ => Int) (fun W a => AddIs W a.1 a.2) G.add
  remove : HOnly (α := fun _ _ => Unit) RemoveIs G.remove
  set : HOnly (α := fun _ _ => Unit) (fun W a => SetIs W a.1 a.2.1 a.2.2) G.set
  message : HOnly (α := fun _ _ => Nat) (fun W a => MessageIs W a.1 a.2) G.message
  bytes : HOnly (α := fun _ _ => B) BytesIs G.bytes
  file : HOnly (α := fun _ F => Px F) FileIs G.file
  keys : HOnly (α := fun _ _ => List Int) (fun W _ => KeysIs W) G.keys
  has : HOnly (α := fun _ _ => Bool) HasIs G.has
  len : HOnly (α := fun _ _ => Nat) (fun W _ => LenIs W) G.len
  openSeq : HOnly (α := fun _ F => F) (fun W a h => OpenSeqIs W a.2 h a.1) G.openSeq
  lock : HOnly (α := fun _ _ => Unit) LockIs G.lock
  unlock : HOnly (α := fun _ _ => Unit) (fun W _ => UnlockIs W) G.unlock
  flush : ∀ (U F : Type) (s : Mbx F × U), G.flush s = (.ok (), s)
  close : HOnly (α := fun _ _ => Unit) (fun W _ => UnlockIs W) G.close
  folders : HOnly (α := fun _ _ => List T) (fun W _ => ListIs W) G.folders
  folder : HOnly (α := fun _ F => Mbx F) (fun W => FolderIs W false) G.folder
  addFolder : HOnly (α := fun _ F => Mbx F) (fun W => FolderIs W true) G.addFolder
  rmFolder : HOnly (α := fun _ _ => Unit) RmFolderIs G.rmFolder
  getSeq : HOnly (α := fun _ _ => Sq) GetSeqIs G.getSeq
  setSeq : HOnly (α := fun _ _ => Unit) (fun W a => SetSeqIs W a.1 a.2) G.setSeq
  pack : HOnly (α := fun _ _ => Unit) PackIs G.pack
  dumpSeq : HOnly (α := fun _ _ => Unit) (fun W a => DumpSeqIs W a.1 a.2.1 a.2.2) G.dumpSeq
theorem mh_spec : MhSpec {} where
  init := by intro _ _ _ _ _ _; rw [run_iff]; exact init_iff.symm
  add := by runs add_iff
  remove := by runs remove_iff
  set := by runs set_iff
  message := by runs message_iff
  bytes := by runs bytes_iff
  file := by runs file_iff
  keys := by runs keys_iff
  has := by runs has_iff
  len := by runs len_iff
  openSeq := by runs openSeq_iff
  lock := by runs lock_iff
  unlock := by runs unlock_iff
  flush := fun _ _ _ => rfl
  close := by runs close_iff
  folders := by runs list_iff
  folder := by runs folder_iff
  addFolder := by runs addFolder_iff
  rmFolder := by runs rmFolder_iff
  getSeq := by runs getSeq_iff
  setSeq := by runs setSeq_iff
  pack := by runs pack_iff
  dumpSeq := by runs dumpSeq_iff
end PyLean.TextLibs.Mb.Mh
