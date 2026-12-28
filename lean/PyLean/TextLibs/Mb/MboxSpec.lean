import PyLean.TextLibs.Mb.SingleSpec

/-!
Statements about `_mboxMMDF`, `mbox` and `MMDF` of Lib/mailbox.py:835-996, CPython 3.15.2.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F : Type} {W : SfW U F} {h : Eh U F} {s : Sf F × U}
/-- `_lookup(key)`, which gives no pair for the key None: a TypeError. Then the file goes to the start of the message. -/
def GoToIs (W : SfW U F) (gen : SM U F Unit) (key : Key) (h : Eh U F) (s : Sf F × U) (k : F → Int → Sf F × U → Prop) : Prop :=
  LookupIs W gen key h s fun e s => match e with
    | none => h (.typeError "cannot unpack non-iterable NoneType object") s
    | some (start, stop) => Out h (W.seek s.1.file start none) s fun _ s => k s.1.file stop s
theorem goTo_iff {gen : SM U F Unit} {key : Key} {k : Kt U F (F × Int)} : Tries (goTo W gen key s) k h ↔ GoToIs W gen key h s fun f stop s => k (f, stop) s := by
  have e : ∀ (e : Option Ent) (s : Sf F × U), Val h (pairOf e) s (fun e s => Out h (W.seek s.1.file e.1 none) s fun _ s => k (s.1.file, e.2) s) ↔ (match e with
    | none => h (.typeError "cannot unpack non-iterable NoneType object") s
    | some (start, stop) => Out h (W.seek s.1.file start none) s fun _ s => k (s.1.file, stop) s) := by
    intro e s; cases e <;> exact Iff.rfl
  unfold goTo GoToIs; pushO [lookup_iff]
  exact iff_of_eq (congrArg _ (funext fun x => funext fun s => propext (e x s)))
/-- What is read from where the file is up to `stop` -/
def RestIs (W : SfW U F) (f : F) (stop : Int) (h : Eh U F) (s : Sf F × U) (k : Kt U F B) : Prop := Out h (W.tell f) s fun p s => Out h (W.read f (stop - p)) s k
/-- Without `from_` the first line is read and dropped. The rest of the message, with line ends as \n -/
def BytesIs (W : SfW U F) (a : SM U F Unit × Key × Bool) (h : Eh U F) (s : Sf F × U) (k : Kt U F B) : Prop :=
  GoToIs W a.1 a.2.1 h s fun f stop s =>
    let rest := fun s => RestIs W f stop h s fun b s => k (unl W.linesep b) s
    if a.2.2 = false then Out h (W.readline f) s fun _ s => rest s else rest s
theorem bytes_iff {a : SM U F Unit × Key × Bool} {k : Kt U F B} : Tries (mbBytes W a.1 a.2.1 a.2.2 s) k h ↔ BytesIs W a h s k := by unfold mbBytes BytesIs RestIs readTo; pushO [goTo_iff]
/-- The bytes of `get_bytes(key, from_)` go through `email.message_from_bytes` and `as_string(unixfrom=from_)`. -/
def StringIs (W : SfW U F) (a : SM U F Unit × Key × Bool) (h : Eh U F) (s : Sf F × U) (k : Kt U F T) : Prop :=
  BytesIs W a h s fun b s => Out h (W.box.parse b) s fun m s => Out h (W.asStr m a.2.2) s k
theorem string_iff {a : SM U F Unit × Key × Bool} {k : Kt U F T} : Tries (mbString W a.1 a.2.1 a.2.2 s) k h ↔ StringIs W a h s k := by unfold mbString StringIs; pushO [bytes_iff]
/-- A new `_PartialFile` on the file of the mailbox itself, from behind the first line, or with `from_` from the start of the message, up to its stop -/
def FileIs2 (W : SfW U F) (a : SM U F Unit × Key × Bool) (h : Eh U F) (s : Sf F × U) (k : Kt U F (Px F)) : Prop :=
  GoToIs W a.1 a.2.1 h s fun f stop s =>
    let rest := fun s => Out h (W.tell f) s fun p s => k { cls := cs "_PartialFile", part := true, file := some f, pos := some p, start := some p, stop := some stop } s
    if a.2.2 = false then Out h (W.readline f) s fun _ s => rest s else rest s
theorem file_iff2 {a : SM U F Unit × Key × Bool} {k : Kt U F (Px F)} : Tries (mbFile W a.1 a.2.1 a.2.2 s) k h ↔ FileIs2 W a h s k := by unfold mbFile FileIs2; pushO [goTo_iff]
/-- It is what `_PartialFile(f, p, stop)` gives, which asks the file nothing. -/
theorem partial_new {O : Type} (P : PxW U F O) (f : F) (p stop : Int) (u : U) : partialInit P (cs "_PartialFile") f (some p) (some stop) u = (.ok ⟨cs "_PartialFile", true, some f, some p, some p, some stop⟩, u) := rfl
theorem tries_within {C α : Type} {c : C} {m : M (C × U) α} {u : U} {k : α × C → U → Prop} {h : PyExc → U → Prop} : Tries (Wv.within c m u) k h ↔ Tries (m (c, u)) (fun a s => k (a, s.1) s.2) fun e s => h e s.2 := by
  unfold Wv.within; rcases m (c, u) with ⟨_ | _, _, _⟩ <;> simp only [tries_ok, tries_error]
/-- The first line without its line end, as ASCII or a UnicodeDecodeError. The rest goes, with line ends as \n, to the class in `_message_factory`; then the message gets the line as its unixfrom, and what is behind its fifth character as its "From ". -/
def MessageIs {D C R : Type} (W : SfW U F) (V : MsgW U D C R) (a : SM U F Unit × Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F (Option Fac × Msg D R)) : Prop :=
  GoToIs W a.1 a.2 h s fun f stop s => Out h (W.readline f) s fun l s => Val h (deAscii (replB W.linesep [] l.length l)) s fun l s =>
    RestIs W f stop h s fun b s => MakeIs V .mbox (.bytes (unl W.linesep b)) (fun e t => h e (s.1, t.2)) s.2 fun _ t =>
      k (s.1.build, { t.1 with base := { t.1.base with unixfrom := some l }, from_ := l.drop 5 }) (s.1, t.2)
theorem message_iff {D C R : Type} {V : MsgW U D C R} {a : SM U F Unit × Key} {k : Kt U F (Option Fac × Msg D R)} : Tries (mbMessage W V a.1 a.2 s) k h ↔ MessageIs W V a h s k := by
  unfold mbMessage MessageIs RestIs readTo; pushO [goTo_iff, make_tries, tries_within, from_iff]; exact Iff.rfl

/-! ### `_install_message` -/

/-- Of bytes that begin with "From " the first line is the "From " line, without its \n, and the message is what is behind that. -/
def CutIs (b : B) (k : Option B × In → Prop) : Prop :=
  if (cs "From ").isPrefixOf b = true then k (some (b.takeWhile (· ≠ 10)), .bytes ((b.dropWhile (· ≠ 10)).drop 1)) else k (none, .bytes b)
theorem cut_iff {b : B} {k : Option B × In → Prop} : k (fromLine.cut b) ↔ CutIs b k := by
  have e : ∀ b : B, (match b.findIdx? (· = 10) with | some k => (some (b.take k), In.bytes (b.drop (k + 1))) | none => (some b, In.bytes [])) = (some (b.takeWhile (· ≠ 10)), In.bytes ((b.dropWhile (· ≠ 10)).drop 1)) := by
    intro b; induction b with
    | nil => rfl
    | cons c r ih =>
      rw [List.findIdx?_cons]; by_cases d : c = 10
      · simp [d]
      · simp only [d, decide_false, Bool.false_eq_true, ite_false]
        rw [List.takeWhile_cons_of_pos (by simpa using d), List.dropWhile_cons_of_pos (by simpa using d)]
        cases f : r.findIdx? (· = 10) with
        | none => rw [f] at ih; simp only [Option.map_none]; simp only [Prod.mk.injEq, Option.some.injEq, In.bytes.injEq] at ih ⊢; exact ⟨by rw [← ih.1], ih.2⟩
        | some k => rw [f] at ih; simp only [Option.map_some, List.take_succ_cons, List.drop_succ_cons]; simp only [Prod.mk.injEq, Option.some.injEq, In.bytes.injEq] at ih ⊢; exact ⟨by rw [← ih.1], ih.2⟩
  unfold fromLine.cut CutIs; split
  · exact iff_of_eq (congrArg k (e b))
  · exact Iff.rfl
/-- The "From " line that comes with a message, and what is left of it. A str must be ASCII, or it is a ValueError, and is treated as bytes. An `_mboxMMDFMessage` gives "From " and its `get_from()`, any other message of email its `get_unixfrom()`, if that is not None; both must be ASCII, or it is a UnicodeEncodeError. No other object has a line. -/
def SplitIs (m : In) (h : Eh U F) (s : Sf F × U) (k : Option B × In → Prop) : Prop := match m with
  | .bytes b => CutIs b k
  | .str t => if ∀ c ∈ t, c < 128 then CutIs t k else h (.valueError "String input must be ASCII-only; use bytes or a Message instead") s
  | .email m => match m.from_, m.unix with
    | some a, _ => Val h (enAscii a) s fun a _ => k (some (cs "From " ++ a), .email m)
    | none, some l => Val h (enAscii l) s fun l _ => k (some l, .email m)
    | none, none => k (none, .email m)
  | x => k (none, x)
theorem split_iff {m : In} {k : Kt U F (Option B × In)} : Val h (fromLine m) s k ↔ SplitIs m h s fun r => k r s := by
  unfold fromLine SplitIs; cases m with
  | bytes b => exact cut_iff (k := fun r => k r s)
  | str t =>
    dsimp only; unfold toBytes; by_cases c : ∀ x ∈ t, x < 128
    · rw [ite_eq_left c, ite_eq_left (by simpa using c)]; exact cut_iff (k := fun r => k r s)
    · rw [ite_eq_right c, ite_eq_right (by simpa using c)]; exact Iff.rfl
  | email m => dsimp only; cases m.from_ with
    | some a => dsimp only; cases enAscii a <;> exact Iff.rfl
    | none => dsimp only; cases m.unix with
      | none => exact Iff.rfl
      | some l => dsimp only; cases enAscii l <;> exact Iff.rfl
  | _ => exact Iff.rfl
/-- The "From " line; without one it is "From MAILER-DAEMON " and the time now. It is written with a line end, then the message as `_dump_message` writes it, with `_append_newline` and `_mangle_from_` of the class. The places before and after are given. -/
def InstallIs (W : SfW U F) (a : Bool × Bool × Nat × In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Ent) : Prop :=
  SplitIs a.2.2.2 h s fun r =>
    let go := fun (l : B) (s : Sf F × U) => Out h (W.tell s.1.file) s fun start s => Out h (W.write s.1.file (l ++ W.linesep)) s fun _ s =>
      DumpIs { W.box with write := W.write s.1.file, linesep := W.linesep, append := a.1 } (a.2.2.1, r.2.src, a.2.1) (fun e u => h e (s.1, u)) s.2 fun _ u =>
        Out h (W.tell s.1.file) (s.1, u) fun stop s => k (start, stop) s
    match r.1 with
    | some l => go l s
    | none => Out h W.gmtime s fun t s => Out h (W.asctime t) s fun t s => Val h (Zf.encUtf8 t) s fun t s => go (cs "From MAILER-DAEMON " ++ t) s
theorem install_iff {a : Bool × Bool × Nat × In} {k : Kt U F Ent} : Tries (mbInstall W a.1 a.2.1 a.2.2.1 a.2.2.2 s) k h ↔ InstallIs W a h s k := by
  unfold mbInstall InstallIs; rw [tries_bind, tries_lift, split_iff]
  refine iff_of_eq (congrArg _ (funext fun r => propext ?_)); obtain ⟨l, m⟩ := r; dsimp only
  cases l with
  | some l => unfold dumpTo; pushO [dump_iff (a := (_, _, _))]
  | none => unfold dumpTo; pushO [dump_iff (a := (_, _, _))]

/-! ### The tables -/

/-- One line after the other, with the place before it. A line that begins with "From " starts a message there; the first empty read is the end. Both stop the message before, if one is open: there, or a line end earlier if the last line was empty. The end adds a stop in any case. -/
def ScanIs (W : SfW U F) (f : F) (h : PyExc → U → Prop) (k : List Int × List Int → U → Prop) : Nat → List Int → List Int → Bool → U → Prop
  | 0, _, _, _, u => h .modelFuel u
  | n + 1, a, b, e, u => Go h (W.tell f) u fun p u => Go h (W.readline f) u fun l u =>
      let stop := if e = true then p - W.linesep.length else p
      if (cs "From ").isPrefixOf l = true then ScanIs W f h k n (a ++ [p]) (if b.length < a.length then b ++ [stop] else b) false u
      else if l = [] then k (a, b ++ [stop]) u else ScanIs W f h k n a b (l = W.linesep) u
theorem scan_iff {f : F} {h : PyExc → U → Prop} {k : List Int × List Int → U → Prop} : ∀ {n a b e u}, Tries (mboxScan W f n a b e u) k h ↔ ScanIs W f h k n a b e u
  | 0, _, _, _, _ => tries_raise
  | n + 1, _, _, _, _ => by unfold mboxScan ScanIs; pushO [scan_iff]
/-- From the start of the file; the messages get the keys 0, 1, ..., `_next_key` is their number, and `_file_length` is where the file is then. -/
def MboxTocIs (W : SfW U F) (n : Nat) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  Out h (W.seek s.1.file 0 none) s fun _ s => ScanIs W s.1.file (fun e u => h e (s.1, u)) (fun r u =>
    let s : Sf F × U := ({ s.1 with toc := some ((r.1.zip r.2).zipIdx.map fun p => (.n p.2, p.1)), next := (r.1.zip r.2).length }, u)
    Out h (W.tell s.1.file) s fun p s => k () ({ s.1 with length := some p }, s.2)) n [] [] false s.2
theorem mboxToc_iff {n : Nat} {k : Kt U F Unit} : Tries (mboxToc W n s) k h ↔ MboxTocIs W n h s k := by unfold mboxToc MboxTocIs enumK; pushO [scan_iff]
/-- One line after the other, with the place behind it; `q` is the place before it. Outside a message a line that begins with ^A^A^A^A and a line end starts one behind it, and an empty read is the end. Inside a line that is this and no more stops it a line end before that line, and an empty read stops it there. -/
def MmdfIs (W : SfW U F) (f : F) (h : PyExc → U → Prop) (k : List Int × List Int → U → Prop) : Nat → Bool → Int → List Int → List Int → U → Prop
  | 0, _, _, _, _, u => h .modelFuel u
  | n + 1, false, q, a, b, u => Go h (W.readline f) u fun l u => Go h (W.tell f) u fun p u =>
      if ([1, 1, 1, 1] ++ W.linesep).isPrefixOf l = true then MmdfIs W f h k n true p (a ++ [p]) b u else if l = [] then k (a, b) u else MmdfIs W f h k n false p a b u
  | n + 1, true, q, a, b, u => Go h (W.readline f) u fun l u => Go h (W.tell f) u fun p u =>
      if l = [1, 1, 1, 1] ++ W.linesep then MmdfIs W f h k n false p a (b ++ [q - W.linesep.length]) u else if l = [] then MmdfIs W f h k n false p a (b ++ [q]) u else MmdfIs W f h k n true p a b u
theorem mmdf_iff {f : F} {h : PyExc → U → Prop} {k : List Int × List Int → U → Prop} : ∀ {n i q a b u}, Tries (mmdfScan W f n i q a b u) k h ↔ MmdfIs W f h k n i q a b u
  | 0, _, _, _, _, _ => tries_raise
  | n + 1, false, _, _, _, _ => by unfold mmdfScan MmdfIs sep; pushO [mmdf_iff]
  | n + 1, true, _, _, _, _ => by unfold mmdfScan MmdfIs sep; pushO [mmdf_iff]
/-- `_toc` is the table, `_next_key` the number of its messages, and `_file_length` the end of the file. -/
def TableIs (W : SfW U F) (t : Toc) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  let s : Sf F × U := ({ s.1 with toc := some t, next := t.length }, s.2)
  Out h (W.seek s.1.file 0 (some 2)) s fun _ s => Out h (W.tell s.1.file) s fun p s => k () ({ s.1 with length := some p }, s.2)
theorem table_iff {t : Toc} {k : Kt U F Unit} : Tries (setToc W t s) k h ↔ TableIs W t h s k := by unfold setToc TableIs; pushO []
def MmdfTocIs (W : SfW U F) (n : Nat) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  Out h (W.seek s.1.file 0 none) s fun _ s => MmdfIs W s.1.file (fun e u => h e (s.1, u)) (fun r u => TableIs W ((r.1.zip r.2).zipIdx.map fun p => (.n p.2, p.1)) h (s.1, u) k) n false 0 [] [] s.2
theorem mmdfToc_iff {n : Nat} {k : Kt U F Unit} : Tries (mmdfToc W n s) k h ↔ MmdfTocIs W n h s k := by unfold mmdfToc MmdfTocIs enumK; pushO [mmdf_iff, table_iff]
end

/-- The methods of `_mboxMMDF`, `mbox` and `MMDF`; `build` is the class in `_message_factory`. -/
structure MmFns where
  bytes : ∀ {U F : Type}, SfW U F → SM U F Unit × Key × Bool → SM U F B := fun W a => mbBytes W a.1 a.2.1 a.2.2
  string : ∀ {U F : Type}, SfW U F → SM U F Unit × Key × Bool → SM U F T := fun W a => mbString W a.1 a.2.1 a.2.2
  file : ∀ {U F : Type}, SfW U F → SM U F Unit × Key × Bool → SM U F (Px F) := fun W a => mbFile W a.1 a.2.1 a.2.2
  message : ∀ {U F D C R : Type}, SfW U F → MsgW U D C R → SM U F Unit × Key → SM U F (Option Fac × Msg D R) := fun W V a => mbMessage W V a.1 a.2
  install : ∀ {U F : Type}, SfW U F → Bool × Bool × Nat × In → SM U F Ent := fun W a => mbInstall W a.1 a.2.1 a.2.2.1 a.2.2.2
  mboxInit : ∀ {U F : Type}, SfW U F → T × Option Nat × Bool → M U (Sf F) := fun W a => facInit W .mbox a.1 a.2.1 a.2.2
  mmdfInit : ∀ {U F : Type}, SfW U F → T × Option Nat × Bool → M U (Sf F) := fun W a => facInit W .mmdf a.1 a.2.1 a.2.2
  mboxToc : ∀ {U F : Type}, SfW U F → Nat → SM U F Unit := Mb.mboxToc
  mmdfToc : ∀ {U F : Type}, SfW U F → Nat → SM U F Unit := Mb.mmdfToc
  mboxPost : ∀ {U F : Type}, SfW U F → F → SM U F Unit := fun W => (mboxHooks W 0).postMsg
  mmdfPre : ∀ {U F : Type}, SfW U F → F → SM U F Unit := fun W => (mmdfHooks W 0).preMsg
  mmdfPost : ∀ {U F : Type}, SfW U F → F → SM U F Unit := fun W => (mmdfHooks W 0).postMsg
/-- What each does. The hooks write to the file that they get: a mbox an empty line behind each message; an MMDF the line ^A^A^A^A before it, and a line end and that line behind it. -/
structure MmSpec (G : MmFns) : Prop where
  bytes : SfOnly (A := fun U F => SM U F Unit × Key × Bool) (α := fun _ _ => B) BytesIs G.bytes
  string : SfOnly (A := fun U F => SM U F Unit × Key × Bool) (α := fun _ _ => T) StringIs G.string
  file : SfOnly (A := fun U F => SM U F Unit × Key × Bool) (α := fun _ F => Px F) FileIs2 G.file
  message : ∀ (U F D C R : Type) (W : SfW U F) (V : MsgW U D C R), Only (fun a s X => MessageIs W V a (Err X) s (Ret X)) (G.message W V)
  install : SfOnly (A := fun _ _ => Bool × Bool × Nat × In) (α := fun _ _ => Ent) InstallIs G.install
  mboxInit : ∀ (U F : Type) (W : SfW U F), Only (fun a u R => InitIs W a (Err R) u fun s u => R = (.ok { s with build := some .mbox }, u)) (G.mboxInit W)
  mmdfInit : ∀ (U F : Type) (W : SfW U F), Only (fun a u R => InitIs W a (Err R) u fun s u => R = (.ok { s with build := some .mmdf }, u)) (G.mmdfInit W)
  mboxToc : SfOnly (A := fun _ _ => Nat) (α := fun _ _ => Unit) MboxTocIs G.mboxToc
  mmdfToc : SfOnly (A := fun _ _ => Nat) (α := fun _ _ => Unit) MmdfTocIs G.mmdfToc
  mboxPost : SfOnly (A := fun _ F => F) (α := fun _ _ => Unit) (fun W f h s k => Out h (W.write f W.linesep) s k) G.mboxPost
  mmdfPre : SfOnly (A := fun _ F => F) (α := fun _ _ => Unit) (fun W f h s k => Out h (W.write f ([1, 1, 1, 1] ++ W.linesep)) s k) G.mmdfPre
  mmdfPost : SfOnly (A := fun _ F => F) (α := fun _ _ => Unit) (fun W f h s k => Out h (W.write f (W.linesep ++ [1, 1, 1, 1] ++ W.linesep)) s k) G.mmdfPost
theorem facInit_iff {U F : Type} {W : SfW U F} {c : Fac} {a : T × Option Nat × Bool} {h : PyExc → U → Prop} {u : U} {k : Sf F → U → Prop} : Tries (facInit W c a.1 a.2.1 a.2.2 u) k h ↔ InitIs W a h u fun s u => k { s with build := some c } u := by
  unfold facInit; pushO [init_iff]
theorem mm_spec : MmSpec {} where
  bytes := by runs bytes_iff
  string := by runs string_iff
  file := by runs file_iff2
  message := by intro _ _ _ _ _ _ _ _ _ _; rw [run_iff]; exact message_iff.symm
  install := by runs install_iff
  mboxInit := by intro _ _ _ _ _ _; rw [run_iff]; exact (facInit_iff (k := Ret _)).symm
  mmdfInit := by intro _ _ _ _ _ _; rw [run_iff]; exact (facInit_iff (k := Ret _)).symm
  mboxToc := by runs mboxToc_iff
  mmdfToc := by runs mmdfToc_iff
  mboxPost := by runs tries_low
  mmdfPre := by runs tries_low
  mmdfPost := by runs tries_low
end PyLean.TextLibs.Mb
