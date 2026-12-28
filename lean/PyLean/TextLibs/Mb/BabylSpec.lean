import PyLean.TextLibs.Mb.MboxSpec

/-!
Statements about `Babyl` of Lib/mailbox.py:1322-1569, CPython 3.15.2.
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

/-! ### Labels of keys -/

/-- The labels of a BabylMessage are kept under the key; for any other message `_labels` stays as it is, also with old labels under the key. -/
def KeepIs (key : Key) (m : In) (s : Sf F × U) (k : Kt U F Unit) : Prop := match m with
  | .email ⟨_, _, _, some l⟩ => k () ({ s.1 with labels := putK s.1.labels key l }, s.2)
  | _ => k () s
theorem keep_iff {key : Key} {m : In} {k : Kt U F Unit} : Tries (keepLabels key m s) k h ↔ KeepIs key m s k := by
  unfold keepLabels KeepIs; cases m with
  | email m => obtain ⟨_, _, _, l⟩ := m; cases l with | none => exact tries_pure | some l => exact tries_set
  | _ => exact tries_pure
def BabAddIs (W : SfW U F) (a : Hooks U F × In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Int) : Prop := AddIs W a.1 a.2 h s fun i s => KeepIs (.n i) a.2 s fun _ s => k i s
theorem babAdd_iff {a : Hooks U F × In} {k : Kt U F Int} : Tries (babAdd W a.1 a.2 s) k h ↔ BabAddIs W a h s k := by unfold babAdd BabAddIs; pushO [add_iff, keep_iff]
/-- The message goes, and then the labels under the key, if there are some. -/
def BabRemoveIs (W : SfW U F) (a : SM U F Unit × Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  RemoveIs W a.1 a.2 h s fun _ s => k () ({ s.1 with labels := s.1.labels.filter fun p => p.1 ≠ a.2 }, s.2)
theorem filter_same {β : Type} {l : List (Key × β)} {key : Key} (c : ¬(lookK l key).isSome = true) : (l.filter fun p => p.1 ≠ key) = l := by
  rw [lookK_some, List.any_eq_true] at c; rw [List.filter_eq_self]; intro p m; simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact fun e => c ⟨p, m, by simpa using e⟩
theorem babRemove_iff {a : SM U F Unit × Key} {k : Kt U F Unit} : Tries (babRemove W a.1 a.2 s) k h ↔ BabRemoveIs W a h s k := by
  unfold babRemove BabRemoveIs; pushO [remove_iff]
  refine iff_of_eq (congrArg _ (funext fun _ => funext fun s => propext ?_))
  by_cases c : (lookK s.1.labels a.2).isSome = true
  · rw [ite_eq_left c]; exact Iff.rfl
  · rw [ite_eq_right c, filter_same c]
def BabSetIs (W : SfW U F) (a : Hooks U F × Key × In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop := SetIs W a.1 a.2 h s fun _ s => KeepIs a.2.1 a.2.2 s k
theorem babSet_iff {a : Hooks U F × Key × In} {k : Kt U F Unit} : Tries (babSet W a.1 a.2.1 a.2.2 s) k h ↔ BabSetIs W a h s k := by unfold babSet BabSetIs; pushO [setitem_iff (a := a.2), keep_iff]

/-! ### Reading a message -/

/-- Lines until one that is `last` or an empty read, which is dropped; `acc` and each line, with \n in the place of the line end -/
def LinesToIs (W : SfW U F) (f : F) (last : B) (h : PyExc → U → Prop) (k : B → U → Prop) : Nat → B → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, acc, u => Go h (W.readline f) u fun l u => if l = last ∨ l = [] then k acc u else LinesToIs W f last h k n (acc ++ unl W.linesep l) u
theorem linesTo_iff {f : F} {last : B} {h : PyExc → U → Prop} {k : B → U → Prop} : ∀ {n acc u}, Tries (linesTo W f last n acc u) k h ↔ LinesToIs W f last h k n acc u
  | 0, _, _ => tries_raise
  | n + 1, _, _ => by unfold linesTo LinesToIs; pushO [linesTo_iff]
/-- At the start of the message the line of the labels is dropped. The lines up to "*** EOOH ***" are the headers, those up to an empty line the visible headers, and the rest up to the stop is the body. If the file is already behind the stop it is an AssertionError. -/
def BabReadIs (W : SfW U F) (a : SM U F Unit × Nat × Key) (h : Eh U F) (s : Sf F × U) (k : B → B → B → Sf F × U → Prop) : Prop :=
  GoToIs W a.1 a.2.2 h s fun f stop s => Out h (W.readline f) s fun _ s => LinesToIs W f (cs "*** EOOH ***" ++ W.linesep) (fun e u => h e (s.1, u)) (fun hd u =>
    LinesToIs W f W.linesep (fun e u => h e (s.1, u)) (fun vis u => Out h (W.tell f) (s.1, u) fun p s =>
      if stop - p < 0 then h (.assertionError "") s else Out h (W.read f (stop - p)) s fun b s => k hd vis (unl W.linesep b) s) a.2.1 [] u) a.2.1 [] s.2
theorem babRead_iff {a : SM U F Unit × Nat × Key} {k : Kt U F (B × B × B)} : Tries (babRead W a.1 a.2.1 a.2.2 s) k h ↔ BabReadIs W a h s fun x y z s => k (x, y, z) s := by
  unfold babRead BabReadIs eooh; pushO [goTo_iff, linesTo_iff]
/-- The headers and the body, without the visible headers -/
def BabBytesIs (W : SfW U F) (a : SM U F Unit × Nat × Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F B) : Prop := BabReadIs W a h s fun hd _ b s => k (hd ++ b) s
theorem babBytes_iff {a : SM U F Unit × Nat × Key} {k : Kt U F B} : Tries (babBytes W a.1 a.2.1 a.2.2 s) k h ↔ BabBytesIs W a h s k := by unfold babBytes BabBytesIs; pushO [babRead_iff]
/-- A new BytesIO with these bytes, with the line end of the system for each \n -/
def BabFileIs (W : SfW U F) (a : SM U F Unit × Nat × Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F B) : Prop := BabBytesIs W a h s fun b s => k (b.flatMap fun c => if c = 10 then W.linesep else [c]) s
theorem babFile_iff {a : SM U F Unit × Nat × Key} {k : Kt U F B} : Tries (babFile W a.1 a.2.1 a.2.2 s) k h ↔ BabFileIs W a h s k := by unfold babFile BabFileIs nl; pushO [babBytes_iff]
/-- `BabylMessage(headers + body)`, `set_visible(visible headers)`, which is `Message(...)` of these bytes, and `set_labels` of the labels under the key, if there are some -/
def BabMessageIs {D C R : Type} (W : SfW U F) (V : MsgW U D C R) (a : SM U F Unit × Nat × Key) (h : Eh U F) (s : Sf F × U) (k : Kt U F (Msg D R)) : Prop :=
  BabReadIs W a h s fun hd vis b s => MakeIs V .babyl (.bytes (hd ++ b)) (fun e t => h e (s.1, t.2)) s.2 fun _ t => MakeIs V .plain (.bytes vis) (fun e t => h e (s.1, t.2)) t.2 fun _ v =>
    k { t.1 with visible := v.1.base, labels := ((s.1.labels.find? fun p => p.1 = a.2.2).map (·.2)).getD t.1.labels } (s.1, v.2)
theorem babMessage_iff {D C R : Type} {V : MsgW U D C R} {a : SM U F Unit × Nat × Key} {k : Kt U F (Msg D R)} : Tries (babMessage W V a.1 a.2.1 a.2.2 s) k h ↔ BabMessageIs W V a h s k := by
  have v : ∀ (m : Msg D R) (b : B) (u : U) (k : Unit → Msg D R × U → Prop) (h : PyExc → Msg D R × U → Prop), Tries (setVisible V (.bytes b) (m, u)) k h ↔ MakeIs V .plain (.bytes b) (fun e t => h e (m, t.2)) u fun _ t => k () ({ m with visible := t.1.base }, t.2) := by
    intro m b u k h; unfold setVisible; pushO [make_tries]
  have e : ∀ (m : Msg D R) (s : Sf F × U), Tries ((match lookK s.1.labels a.2.2 with | none => return m | some l => do let r ← low (Wv.within m (setLabels (.ok l))); return r.2 : SM U F (Msg D R)) s) k h ↔ k { m with labels := ((s.1.labels.find? fun p => p.1 = a.2.2).map (·.2)).getD m.labels } s := by
    intro m s; unfold lookK; cases (s.1.labels.find? fun p => p.1 = a.2.2).map (·.2) with
    | none => exact tries_pure
    | some l => unfold setLabels; pushO [tries_within]; exact Iff.rfl
  unfold babMessage BabMessageIs; pushO [babRead_iff, make_tries, tries_within, v]
  exact iff_of_eq (congrArg _ (funext fun _ => funext fun _ => funext fun _ => funext fun s => congrArg _ (funext fun _ => funext fun t => congrArg _ (funext fun _ => funext fun v => propext (e _ (s.1, v.2))))))
/-- The items of all label lists, each once, without the seven that Babyl has itself, in the order in which `list(set)` gives them. Labels that were read from the file are bytes, so they are never one of the seven. -/
def LabelsIs (W : SfW U F) (gen : SM U F Unit) (h : Eh U F) (s : Sf F × U) (k : Kt U F (List Item)) : Prop :=
  LookupIs W gen .none_ h s fun _ s => k (W.order ((s.1.labels.flatMap (·.2)).eraseDups.filter fun x => x ∉ ["unseen", "deleted", "filed", "answered", "forwarded", "edited", "resent"].map fun n => Item.s (cs n))) s
theorem labels_iff {gen : SM U F Unit} {k : Kt U F (List Item)} : Tries (babLabels W gen s) k h ↔ LabelsIs W gen h s k := by unfold babLabels LabelsIs; pushO [lookup_iff]; exact Iff.rfl

/-! ### The table -/

/-- One line after the other; `q` is the place before it. ^_^L and a line end stop an open message a line end before that line, and start one behind it; the next line, without its first byte, gives the labels: its parts between commas, stripped, without empty ones. `q` is then the place before that line. ^_ with or without a line end only stops an open one. An empty read is the end, with one more stop. -/
def BabScanIs (W : SfW U F) (f : F) (h : PyExc → U → Prop) (k : List Int → List Int → List (List Item) → U → Prop) : Nat → Int → List Int → List Int → List (List Item) → U → Prop
  | 0, _, _, _, _, u => h .modelFuel u
  | n + 1, q, a, b, g, u => Go h (W.readline f) u fun l u => Go h (W.tell f) u fun p u =>
      let b' := if b.length < a.length then b ++ [q - W.linesep.length] else b
      if l = [31, 12] ++ W.linesep then Go h (W.readline f) u fun x u => BabScanIs W f h k n p (a ++ [p]) b' (g ++ [(((commas (x.drop 1)).map strip).filter (· ≠ [])).map bytesItem]) u
      else if l = [31] ∨ l = [31] ++ W.linesep then BabScanIs W f h k n p a b' g u
      else if l = [] then k a (b ++ [q - W.linesep.length]) g u else BabScanIs W f h k n p a b g u
theorem babScan_iff {f : F} {h : PyExc → U → Prop} {k : List Int × List Int × List (List Item) → U → Prop} : ∀ {n q a b g u}, Tries (babScan W f n q a b g u) k h ↔ BabScanIs W f h (fun a b g u => k (a, b, g) u) n q a b g u
  | 0, _, _, _, _, _ => tries_raise
  | n + 1, _, _, _, _, _ => by unfold babScan BabScanIs labelsOf; pushO [babScan_iff, List.cons_append, List.nil_append]
/-- The table and `_labels`, both with the keys 0, 1, ... -/
def BabTocIs (W : SfW U F) (n : Nat) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  Out h (W.seek s.1.file 0 none) s fun _ s => BabScanIs W s.1.file (fun e u => h e (s.1, u)) (fun a b g u =>
    TableIs W ((a.zip b).zipIdx.map fun p => (.n p.2, p.1)) h ({ s.1 with labels := g.zipIdx.map fun p => (.n p.2, p.1) }, u) k) n 0 [] [] [] s.2
theorem babToc_iff {n : Nat} {k : Kt U F Unit} : Tries (babToc W n s) k h ↔ BabTocIs W n h s k := by unfold babToc BabTocIs enumK; pushO [babScan_iff, table_iff]

/-! ### Writing -/

section
variable {h : PyExc → U → Prop}
/-- A str is UTF-8, or a UnicodeEncodeError for a surrogate; of another object `encode()` is called: bytes, which a read label is, have none. -/
def EncodeIs (W : SfW U F) (x : Item) (h : PyExc → U → Prop) (u : U) (k : B → U → Prop) : Prop := match x with
  | .s t => Val h (Zf.encUtf8 t) u k
  | .o ty i => Go h (W.encodeObj ty i) u k
theorem encode_iff {x : Item} {u : U} {k : B → U → Prop} : Tries (encodeL W x u) k h ↔ EncodeIs W x h u k := by cases x with | s t => exact tries_lift | o ty i => exact Iff.rfl
def EncodeAllIs (W : SfW U F) (h : PyExc → U → Prop) : List Item → U → (List B → U → Prop) → Prop
  | [], u, k => k [] u
  | x :: l, u, k => EncodeIs W x h u fun b u => EncodeAllIs W h l u fun r u => k (b :: r) u
theorem encodeAll_iff : ∀ {l : List Item} {u : U} {k : List B → U → Prop}, Tries (encodeAll W l u) k h ↔ EncodeAllIs W h l u k
  | [], _, _ => tries_pure
  | x :: l, _, _ => by unfold encodeAll EncodeAllIs; pushO [encode_iff, encodeAll_iff]
/-- For each item its steps, one after the other -/
def EachWIs {α : Type} (step : α → (PyExc → U → Prop) → U → (Unit → U → Prop) → Prop) (h : PyExc → U → Prop) : List α → U → (Unit → U → Prop) → Prop
  | [], u, k => k () u
  | x :: l, u, k => step x h u fun _ u => EachWIs step h l u k
theorem eachW_iff {α : Type} {f : α → M U Unit} {step : α → (PyExc → U → Prop) → U → (Unit → U → Prop) → Prop} (H : ∀ x u k, Tries (f x u) k h ↔ step x h u k) : ∀ {l : List α} {u : U} {k : Unit → U → Prop}, Tries (eachW f l u) k h ↔ EachWIs step h l u k
  | [], _, _ => tries_pure
  | x :: l, _, _ => by unfold eachW EachWIs; rw [tries_bind, H]; exact iff_of_eq (congrArg _ (funext fun _ => funext fun _ => propext (eachW_iff H)))
/-- "1,," for what is no BabylMessage. Else "1", then ", " and the label for each of the seven that it has, ",,", and " ", the label and "," for each other; each written by itself. -/
def LineIs2 (W : SfW U F) (f : F) (l : Option (List Item)) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := match l with
  | none => Go h (W.write f (cs "1,," ++ W.linesep)) u k
  | some l => Go h (W.write f (cs "1")) u fun _ u =>
      EachWIs (fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs ", " ++ b)) u k) h (l.filter (· ∈ special)) u fun _ u => Go h (W.write f (cs ",,")) u fun _ u =>
        EachWIs (fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs " " ++ b ++ cs ",")) u k) h (l.filter (· ∉ special)) u fun _ u => Go h (W.write f W.linesep) u k
theorem line_iff2 {f : F} {l : Option (List Item)} {u : U} {k : Unit → U → Prop} : Tries (babLine W f l u) k h ↔ LineIs2 W f l h u k := by
  unfold babLine LineIs2; cases l with
  | none => exact Iff.rfl
  | some l =>
    have a : ∀ x u k, Tries ((do let b ← encodeL W x; W.write f (cs ", " ++ b) : M U Unit) u) k h ↔ (fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs ", " ++ b)) u k) x h u k := by intro x u k; pushO [encode_iff]
    have b : ∀ x u k, Tries ((do let b ← encodeL W x; W.write f (32 :: b ++ [44]) : M U Unit) u) k h ↔ (fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs " " ++ b ++ cs ",")) u k) x h u k := by intro x u k; pushO [encode_iff]; exact Iff.rfl
    pushO [eachW_iff (step := fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs ", " ++ b)) u k) a, eachW_iff (step := fun x h u k => EncodeIs W x h u fun b u => Go h (W.write f (cs " " ++ b ++ cs ",")) u k) b]
/-- The lines of the bytes, each written by itself with the line end of the system, up to and with the first empty one, or up to an empty one at the end of the bytes; `k` gets what is behind them. -/
def HeadIs (W : SfW U F) (f : F) (h : PyExc → U → Prop) (k : B → U → Prop) : Nat → B → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, b, u =>
      let l := b.takeWhile (· ≠ 10) ++ (b.dropWhile (· ≠ 10)).take 1
      Go h (W.write f (nl W.linesep l)) u fun _ u => if l = [10] ∨ l = [] then k (b.drop l.length) u else HeadIs W f h k n (b.drop l.length) u
theorem head_iff {f : F} {k : B → U → Prop} : ∀ {n b u}, Tries (headLines W f n b u) k h ↔ HeadIs W f h k n b u
  | 0, _, _ => tries_raise
  | n + 1, _, _ => by unfold headLines HeadIs; pushO [head_iff]
/-- 4096 bytes at a time -/
def BlocksIs (W : SfW U F) (f : F) (h : PyExc → U → Prop) (k : Unit → U → Prop) : Nat → B → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, b, u => if b = [] then k () u else Go h (W.write f (nl W.linesep (b.take 4096))) u fun _ u => BlocksIs W f h k n (b.drop 4096) u
theorem blocks_iff {f : F} {k : Unit → U → Prop} : ∀ {n b u}, Tries (blocks W f n b u) k h ↔ BlocksIs W f h k n b u
  | 0, _, _ => tries_raise
  | n + 1, _, _ => by unfold blocks BlocksIs; pushO [blocks_iff]
/-- The lines of the object `m` up to an empty one or the end, where CR LF and CR at the end of a line are LF; then "*** EOOH ***", and `m` goes back to the place `pos`, and the same lines once more -/
def HeadInIs (W : SfW U F) (f : F) (m : Nat) (pos : Int) (h : PyExc → U → Prop) (k : Unit → U → Prop) : Nat → Bool → U → Prop
  | 0, _, u => h .modelFuel u
  | n + 1, first, u => Go h (W.box.readline m) u fun l u => Go h (W.write f (nl W.linesep (lf l))) u fun _ u =>
      if lf l = [10] ∨ lf l = [] then if first = true then Go h (W.write f (cs "*** EOOH ***" ++ W.linesep)) u fun _ u => Go h (W.seekIn m pos) u fun _ u => HeadInIs W f m pos h k n false u else k () u
      else HeadInIs W f m pos h k n first u
theorem headIn_iff {f : F} {m : Nat} {pos : Int} {k : Unit → U → Prop} : ∀ {n b u}, Tries (headIn W f m pos n b u) k h ↔ HeadInIs W f m pos h k n b u
  | 0, _, _ => tries_raise
  | n + 1, _, _ => by unfold headIn HeadInIs eooh; pushO [headIn_iff]
/-- The other lines, with CR LF, CR and LF at their ends as the line end of the system -/
def RestInIs (W : SfW U F) (f : F) (m : Nat) (h : PyExc → U → Prop) (k : Unit → U → Prop) : Nat → U → Prop
  | 0, u => h .modelFuel u
  | n + 1, u => Go h (W.box.readline m) u fun l u => if l = [] then k () u else Go h (W.write f (lf2 W.linesep l)) u fun _ u => RestInIs W f m h k n u
theorem restIn_iff {f : F} {m : Nat} {k : Unit → U → Prop} : ∀ {n u}, Tries (restIn W f m n u) k h ↔ RestInIs W f m h k n u
  | 0, _ => tries_raise
  | n + 1, _ => by unfold restIn RestInIs; pushO [restIn_iff]
/-- Bytes with an empty line: up to it and with it, "*** EOOH ***", the same once more, and the rest. Without one: no headers, and all is the body. -/
def TextPutIs (W : SfW U F) (f : F) (b : B) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop := match blank2 b with
  | some i => Go h (W.write f (nl W.linesep (b.take (i + 2)))) u fun _ u => Go h (W.write f (cs "*** EOOH ***" ++ W.linesep)) u fun _ u => Go h (W.write f (nl W.linesep (b.take (i + 2)))) u fun _ u => Go h (W.write f (nl W.linesep (b.drop (i + 2)))) u k
  | none => Go h (W.write f (cs "*** EOOH ***" ++ W.linesep ++ W.linesep)) u fun _ u => Go h (W.write f (nl W.linesep b)) u k
theorem val_ascii {t : T} {u : U} {k : B → U → Prop} : Val h (toBytes t) u k ↔ if ∀ c ∈ t, c < 128 then k t u else h (.valueError "String input must be ASCII-only; use bytes or a Message instead") u := by
  unfold toBytes; by_cases c : ∀ c ∈ t, c < 128
  · rw [ite_eq_left c, ite_eq_left (by simpa using c)]; exact Iff.rfl
  · rw [ite_eq_right c, ite_eq_right (by simpa using c)]; exact Iff.rfl
theorem text_iff {f : F} {b : B} {u : U} {k : Unit → U → Prop} : Tries (babText W f b u) k h ↔ TextPutIs W f b h u k := by unfold babText TextPutIs eooh; cases blank2 b <;> pushO []
/-- What is written of the message itself. A message of email is flattened without mangling: its headers with the empty line, "*** EOOH ***", the visible headers of a BabylMessage, flattened in the same way, or for any other the same headers once more, and the rest of the message.
A str must be ASCII; a StringIO is warned about. An object with `readline` that has a `buffer` is warned about and gives that. Any other type is a TypeError. -/
def BodyIs (W : SfW U F) (f : F) (n : Nat) (m : In) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let str := fun (t : T) u => if ∀ c ∈ t, c < 128 then TextPutIs W f t h u k else h (.valueError "String input must be ASCII-only; use bytes or a Message instead") u
  let file := fun (x : Nat) u => Go h (W.tellIn x) u fun p u => HeadInIs W f x p h (fun _ u => RestInIs W f x h k n u) n true u
  match m with
  | .email x => Go h (W.box.flatten x.id false) u fun b u => HeadIs W f h (fun r u => Go h (W.write f (cs "*** EOOH ***" ++ W.linesep)) u fun _ u =>
      if x.labels.isSome = true then Go h (W.visible x.id) u fun v u => Go h (W.box.flatten v false) u fun v u => HeadIs W f h (fun _ u => BlocksIs W f h k n r u) n v u
      else HeadIs W f h (fun r u => BlocksIs W f h k n r u) n b u) n b u
  | .str t => str t u
  | .bytes b => TextPutIs W f b h u k
  | .sio x => Go h (W.box.warn (cs "Use of StringIO input is deprecated, use BytesIO instead")) u fun _ u => Go h (W.box.getvalue x) u str
  | .file x => Go h (W.box.has x (cs "buffer")) u fun b u => if b = true then Go h (W.box.warn (cs "Use of text mode files is deprecated, use a binary mode file instead")) u fun _ u => Go h (W.box.ask x (cs "buffer")) u file else file x u
  | .other ty => h (.typeError (Zf.str (cs "Invalid message type: " ++ ty))) u
end
/-- The line of the labels and the message, with the places before and after -/
def BabInstallIs (W : SfW U F) (a : Nat × In) (h : Eh U F) (s : Sf F × U) (k : Kt U F Ent) : Prop :=
  let h' := fun e u => h e (s.1, u)
  Out h (W.tell s.1.file) s fun start s => LineIs2 W s.1.file a.2.labels? h' s.2 fun _ u => BodyIs W s.1.file a.1 a.2 h' u fun _ u => Out h (W.tell s.1.file) (s.1, u) fun stop s => k (start, stop) s
theorem babInstall_iff {a : Nat × In} {k : Kt U F Ent} : Tries (babInstall W a.1 a.2 s) k h ↔ BabInstallIs W a h s k := by
  obtain ⟨n, m⟩ := a; unfold babInstall BabInstallIs BodyIs eooh; cases m with
  | email x => pushO [line_iff2, head_iff, blocks_iff]
  | str t => pushO [line_iff2, val_ascii, text_iff]
  | bytes b => pushO [line_iff2, text_iff]
  | sio x => pushO [line_iff2, val_ascii, text_iff]
  | file x => pushO [line_iff2, headIn_iff, restIn_iff]
  | other ty => pushO [line_iff2]
/-- "BABYL OPTIONS:", "Version: 5" and "Labels:" with the labels of `get_labels()` between commas, each a line, and ^_ -/
def BabPreIs (W : SfW U F) (a : SM U F Unit × F) (h : Eh U F) (s : Sf F × U) (k : Kt U F Unit) : Prop :=
  LabelsIs W a.1 h s fun l s => EncodeAllIs W (fun e u => h e (s.1, u)) l s.2 fun l u =>
    Out h (W.write a.2 (cs "BABYL OPTIONS:" ++ W.linesep ++ cs "Version: 5" ++ W.linesep ++ cs "Labels:" ++ List.intercalate [44] l ++ W.linesep ++ [31])) (s.1, u) k
theorem babPre_iff {a : SM U F Unit × F} {k : Kt U F Unit} : Tries (babPre W a.1 a.2 s) k h ↔ BabPreIs W a h s k := by unfold babPre BabPreIs; pushO [labels_iff, encodeAll_iff]
theorem babInit_iff {a : T × Option Nat × Bool} {h : PyExc → U → Prop} {u : U} {k : Sf F → U → Prop} : Tries (babInit W a.1 a.2.1 a.2.2 u) k h ↔ InitIs W a h u fun s u => k { s with labels := [] } u := by
  unfold babInit; pushO [init_iff]
end

/-- The methods of `Babyl` -/
structure BabFns where
  init : ∀ {U F : Type}, SfW U F → T × Option Nat × Bool → M U (Sf F) := fun W a => babInit W a.1 a.2.1 a.2.2
  add : ∀ {U F : Type}, SfW U F → Hooks U F × In → SM U F Int := fun W a => babAdd W a.1 a.2
  remove : ∀ {U F : Type}, SfW U F → SM U F Unit × Key → SM U F Unit := fun W a => babRemove W a.1 a.2
  set : ∀ {U F : Type}, SfW U F → Hooks U F × Key × In → SM U F Unit := fun W a => babSet W a.1 a.2.1 a.2.2
  message : ∀ {U F D C R : Type}, SfW U F → MsgW U D C R → SM U F Unit × Nat × Key → SM U F (Msg D R) := fun W V a => babMessage W V a.1 a.2.1 a.2.2
  bytes : ∀ {U F : Type}, SfW U F → SM U F Unit × Nat × Key → SM U F B := fun W a => babBytes W a.1 a.2.1 a.2.2
  file : ∀ {U F : Type}, SfW U F → SM U F Unit × Nat × Key → SM U F B := fun W a => babFile W a.1 a.2.1 a.2.2
  labels : ∀ {U F : Type}, SfW U F → SM U F Unit → SM U F (List Item) := babLabels
  toc : ∀ {U F : Type}, SfW U F → Nat → SM U F Unit := babToc
  pre : ∀ {U F : Type}, SfW U F → SM U F Unit × F → SM U F Unit := fun W a => babPre W a.1 a.2
  preMsg : ∀ {U F : Type}, SfW U F → F → SM U F Unit := fun W => (babHooks W 0).preMsg
  postMsg : ∀ {U F : Type}, SfW U F → F → SM U F Unit := fun W => (babHooks W 0).postMsg
  install : ∀ {U F : Type}, SfW U F → Nat × In → SM U F Ent := fun W a => babInstall W a.1 a.2
/-- What each does. `_pre_message_hook` writes ^L and a line end, `_post_message_hook` a line end and ^_. -/
structure BabSpec (G : BabFns) : Prop where
  init : ∀ (U F : Type) (W : SfW U F), Only (fun a u R => InitIs W a (Err R) u fun s u => R = (.ok { s with labels := [] }, u)) (G.init W)
  add : SfOnly (A := fun U F => Hooks U F × In) (α := fun _ _ => Int) BabAddIs G.add
  remove : SfOnly (A := fun U F => SM U F Unit × Key) (α := fun _ _ => Unit) BabRemoveIs G.remove
  set : SfOnly (A := fun U F => Hooks U F × Key × In) (α := fun _ _ => Unit) BabSetIs G.set
  message : ∀ (U F D C R : Type) (W : SfW U F) (V : MsgW U D C R), Only (fun a s X => BabMessageIs W V a (Err X) s (Ret X)) (G.message W V)
  bytes : SfOnly (A := fun U F => SM U F Unit × Nat × Key) (α := fun _ _ => B) BabBytesIs G.bytes
  file : SfOnly (A := fun U F => SM U F Unit × Nat × Key) (α := fun _ _ => B) BabFileIs G.file
  labels : SfOnly (A := fun U F => SM U F Unit) (α := fun _ _ => List Item) LabelsIs G.labels
  toc : SfOnly (A := fun _ _ => Nat) (α := fun _ _ => Unit) BabTocIs G.toc
  pre : SfOnly (A := fun U F => SM U F Unit × F) (α := fun _ _ => Unit) BabPreIs G.pre
  preMsg : SfOnly (A := fun _ F => F) (α := fun _ _ => Unit) (fun W f h s k => Out h (W.write f ([12] ++ W.linesep)) s k) G.preMsg
  postMsg : SfOnly (A := fun _ F => F) (α := fun _ _ => Unit) (fun W f h s k => Out h (W.write f (W.linesep ++ [31])) s k) G.postMsg
  install : SfOnly (A := fun _ _ => Nat × In) (α := fun _ _ => Ent) BabInstallIs G.install
theorem bab_spec : BabSpec {} where
  init := by intro _ _ _ _ _ _; rw [run_iff]; exact (babInit_iff (k := Ret _)).symm
  add := by runs babAdd_iff
  remove := by runs babRemove_iff
  set := by runs babSet_iff
  message := by intro _ _ _ _ _ _ _ _ _ _; rw [run_iff]; exact babMessage_iff.symm
  bytes := by runs babBytes_iff
  file := by runs babFile_iff
  labels := by runs labels_iff
  toc := by runs babToc_iff
  pre := by runs babPre_iff
  preMsg := by runs tries_low
  postMsg := by runs tries_low
  install := by runs babInstall_iff
end PyLean.TextLibs.Mb
