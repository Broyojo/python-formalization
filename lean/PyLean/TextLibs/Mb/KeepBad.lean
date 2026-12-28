import PyLean.TextLibs.Mb.KeepWrong

/-! Wrong functions for the law of `mbox` and `MMDF`, and the two cases that its hypotheses leave out. -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

def X0 {U : Type} : BoxW U Nat Nat where
  isA c e := e.className == c
  expanduser p := return p
  abspath p := return p
  lock := return ()
  close := return ()
  remove _ := return ()
  discard _ := return ()
  setitem _ _ := return ()
  getitem _ := return 0
  getMessage _ := return 0
  getBytes _ := return []
  getFile _ := return 0
  pop _ := return 0
  keys := return []
  iterkeys := return 0
  itervalues := return 0
  iteritems := return 0
  nextKey _ := return none
  nextVal _ := return none
  nextPair _ := return none
  truth _ := return false
  build _ _ := return 0
  closeF _ := return ()
  parse _ := return 0
  asString _ := return []
  has _ _ := return false
  ask _ _ := return 0
  iter _ := return 0
  flatten _ _ := return []
  warn _ := return ()
  getvalue _ := return []
  readline _ := return []
  write _ := return ()
  linesep := [10]
  append := false
def E0 : Env := {}
def P : T := cs "p"
/-- One file `p` with these bytes -/
def disk (b : B) : Mem := { files := fun i => if i = 0 then b else [], pos := fun _ => 0, dir := fun t => if t = P then some 0 else none, next := 1 }
/-- The outcomes, the keys and the bytes that a mailbox shows after the calls, and those that a new mailbox shows after `flush` -/
def look (c : Fac) (n : Nat) (s : Sf (Nat × T) × Mem) : Py (List Key) × List (Py B) :=
  let k := (keysOf c E0 X0 n s).1
  (k, match k with | .ok l => l.map (fun k => match k with | .n i => (bytesAt c E0 X0 n i.toNat s).1 | _ => .ok []) | _ => [])
def all (f : Call) (c : Fac) (b : B) (ops : List Op) : Option (List (Py Unit) × (Py (List Key) × List (Py B)) × (Py (List Key) × List (Py B))) :=
  match facInit (memW E0 X0) c P none false (disk b) with
  | (.ok s, v) =>
    let R := run (f c E0 X0 400) ops (s, v)
    match f c E0 X0 400 .flush R.2 with
    | (.ok _, _, v2) => match facInit (memW E0 X0) c P none false v2 with
      | (.ok s3, v3) => some (R.1, look c 400 R.2, look c 400 (s3, v3))
      | _ => none
    | _ => none
  | _ => none
def said (l : Dict) : Py (List Key) × List (Py B) := (.ok (l.map fun x => .n x.1), l.map fun x => .ok (unl [10] x.2))
theorem look_shows {c : Fac} {s : Sf (Nat × T) × Mem} {l : Dict} (h : Shows c E0 X0 400 s l) : look c 400 s = said l := by
  unfold look said; dsimp only; rw [h.1]; dsimp only; rw [List.map_map]
  congr 1; exact List.map_congr_left fun x m => (h.2.2.2 x m).1
/-- What the law says of messages in bytes that are added to an empty file -/
theorem all_law {f : Call} (H : KeepLaw f) (c : Fac) (ops : List Op) (h : ∀ o ∈ ops, Fit c E0 o) (hn : (ops.map (room c E0)).sum + 1 < 400) :
    let D := run (step c E0) ops ([], 0)
    all f c [] ops = some (D.1, said D.2.1, said (number 0 (D.2.1.map (·.2)))) := by
  obtain ⟨s, v, h1, h2, h3, s2, v2, h4, s3, v3, h5, h6⟩ := H c E0 X0 P 0 400 (disk []) [] ops (.inl rfl) (by decide +kernel) rfl (by decide) (by decide +kernel) (by cases c <;> rfl) (by simp) h (by simpa [disk] using hn)
  unfold all; rw [h1]; dsimp only; rw [h4]; dsimp only; rw [h5]; dsimp only
  rw [look_shows h3, look_shows h6]; congr 2
/-- Small messages in bytes -/
def ma : In := .bytes (cs "A\nFrom b\n")
def mb : In := .bytes (cs "B")
def mc : In := .bytes (cs "From c\nC\n\n")
theorem fit3 : ∀ m ∈ [ma, mb, mc], Fit .mbox E0 (.add m) := by
  intro m h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact fit_bytes (.inl rfl) (by decide) _ (by intro l r e; first | (cases e; decide) | (have : fromLine.cut _ = _ := e; revert e; decide +kernel))
theorem fits {ops : List Op} (h : ∀ o ∈ ops, match o with | .add m | .set _ m => m ∈ [ma, mb, mc] | _ => True) : ∀ o ∈ ops, Fit .mbox E0 o := by
  intro o m; have := h o m; cases o with | add x => exact fit3 x this | set k x => exact fit3 x this | _ => trivial
/-- `H` with another hook, for all calls -/
def withH (g : {U F : Type} → SfW U F → Hooks U F → Hooks U F) : Call := fun c E X n o => let W := memW E X; let H := g W (hooks c W n); match o with
  | .add m => do let _ ← sfAdd W H m
  | .set k m => sfSet W H (.n k) m
  | .flush => sfFlush W H n
  | o => call c E X n o
/-- One call replaced -/
def but (g : Call) (p : Op → Bool) : Call := fun c E X n o => if p o = true then g c E X n o else call c E X n o
def Differs (f : Call) (ops : List Op) : Prop := let D := run (step .mbox E0) ops ([], 0); all f .mbox [] ops ≠ some (D.1, said D.2.1, said (number 0 (D.2.1.map (·.2))))
theorem wrong {f : Call} (ops : List Op) (h : ∀ o ∈ ops, match o with | .add m | .set _ m => m ∈ [ma, mb, mc] | _ => True) (hn : (ops.map (room .mbox E0)).sum + 1 < 400) (d : Differs f ops) : ¬KeepLaw f := fun H => d (all_law H .mbox ops (fits h) hn)
instance eqKeys : DecidableEq (Py (List Key)) := inferInstance
instance eqShown : DecidableEq (Py (List Key) × List (Py B)) := inferInstance
instance eqAll : DecidableEq (List (Py Unit) × (Py (List Key) × List (Py B)) × (Py (List Key) × List (Py B))) := inferInstance
instance (f : Call) (ops : List Op) : Decidable (Differs f ops) := by unfold Differs; dsimp only; infer_instance
def isFlush : Op → Bool | .flush => true | _ => false
def isSet : Op → Bool | .set .. => true | _ => false
def isRemove : Op → Bool | .remove _ => true | _ => false
def isDiscard : Op → Bool | .discard _ => true | _ => false
def isAdd : Op → Bool | .add _ => true | _ => false
/-- No mangling; no empty line behind a message; `flush` that only syncs; `[]=` that forgets to rewrite; `remove` that gives no KeyError; `discard` that gives one; `[]=` that adds under a new key; `add` that uses the last key again; `flush` that takes the messages from one byte later; `flush` that leaves the last message out -/
theorem keepLaw_wrong :
    ¬KeepLaw (withH fun W H => { H with install := mbInstall W true false 400 }) ∧
    ¬KeepLaw (withH fun W H => { H with postMsg := noHook }) ∧
    ¬KeepLaw (but (fun _ _ _ _ _ => set_ fun s => { s with sync := false }) isFlush) ∧
    ¬KeepLaw (but (fun c E X n o => do call c E X n o; set_ fun s => { s with pending := false }) isSet) ∧
    ¬KeepLaw (but (fun c E X n o => catch_ (fun _ => true) (call c E X n o) fun _ => return ()) isRemove) ∧
    ¬KeepLaw (but (fun c E X n o => match o with | .discard k => call c E X n (.remove k) | o => call c E X n o) isDiscard) ∧
    ¬KeepLaw (but (fun c E X n o => match o with | .set k m => do call c E X n (.remove k); call c E X n (.add m) | o => call c E X n o) isSet) ∧
    ¬KeepLaw (but (fun c E X n o => do call c E X n o; set_ fun s => { s with next := s.next - 1 }) isAdd) ∧
    ¬KeepLaw (but (fun c E X n o => do set_ (fun s => { s with toc := s.toc.map fun l => l.map fun e => (e.1, e.2.1 + 1, e.2.2) }); call c E X n o) isFlush) ∧
    ¬KeepLaw (but (fun c E X n o => do set_ (fun s => { s with toc := s.toc.map List.dropLast }); call c E X n o) isFlush) :=
  ⟨wrong [.add ma, .add mb] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add mc] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .remove 0] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .set 0 mb] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.remove 0] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.discard 0] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .set 0 mb] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .add mb] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .add mb, .remove 0] (by simp) (by decide +kernel) (by decide +kernel),
   wrong [.add ma, .add mb, .remove 0] (by simp) (by decide +kernel) (by decide +kernel)⟩

/-! ### Without the hypotheses -/

/-- `add` to any mbox file: a new mailbox for it has one message more, and the last one is the message. -/
def AddAny : Prop := ∀ (b x : B), fromLine.cut x = (none, .bytes x) → From x = false → (all call .mbox b []).map (fun a => a.2.2.2.length + 1) = (all call .mbox b [.add (.bytes x)]).map (fun a => a.2.2.2.length)
/-- False for a file whose last line has no line end: the new message is glued to that line and is lost in the last message. -/
theorem addAny_refuted : ¬AddAny := fun H => absurd (H (cs "From a\n\nx") (cs "B") (by decide +kernel) (by decide +kernel)) (by decide +kernel)
/-- `add` of any bytes to an empty mbox: a new mailbox for the file has one message. -/
def AddOne : Prop := ∀ x : B, x.length < 100 → (all call .mbox [] [.add (.bytes x)]).map (fun a => a.2.2.2.length) = some 1
/-- False for bytes with a first line "From " whose second line begins with "From " too: that line is not mangled. -/
theorem addOne_refuted : ¬AddOne := fun H => absurd (H (cs "From a\nFrom b\nx") (by decide)) (by decide +kernel)
end PyLean.TextLibs.Mb.Law
