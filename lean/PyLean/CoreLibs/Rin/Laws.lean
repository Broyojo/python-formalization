import PyLean.CoreLibs.Rsc.Laws
import PyLean.CoreLibs.Rin.Model

/-! What the interactive loop and the functions that take a terminal or a file do (Python/pythonrun.c:64-402, 1692-1791, CPython 3.15.2). `r` is the answer with the state that is left. Of a function with a loop it is `some` of this, or `none` when the loop has no end. -/

namespace PyLean.CoreLibs.Rin
open Rsc

structure Fns where
  parseOne : ∀ {O S : Type}, World O S → O → O → Bool → O → St O S → (Int × Option (O × O)) × St O S
  one : ∀ {O S : Type}, World O S → O → O → Bool → St O S → Res Int × St O S
  oneObject : ∀ {O S : Type}, World O S → O → O → Bool → St O S → Res Int × St O S
  oneFlags : ∀ {O S : Type}, World O S → O → O → Bool → St O S → Res Int × St O S
  loop : ∀ {O S : Type}, World O S → O → O → Bool → St O S → Option (Res (Option O) × St O S)
  loopFlags : ∀ {O S : Type}, World O S → O → O → Bool → St O S → Option (Res Int × St O S)
  any : ∀ {O S : Type}, World O S → O → Option O → Int → Bool → St O S → Option (Res (Option O) × St O S)
  anyEx : ∀ {O S : Type}, World O S → O → Option O → Int → Bool → St O S → Option (Res Int × St O S)
  anyFile : ∀ {O S : Type}, World O S → O → Option O → St O S → Option (Res Int × St O S)
  anyClose : ∀ {O S : Type}, World O S → O → Option O → Int → St O S → Option (Res Int × St O S)
  anyFlags : ∀ {O S : Type}, World O S → O → Option O → Bool → St O S → Option (Res Int × St O S)
  oneShort : ∀ {O S : Type}, World O S → O → O → St O S → Res Int × St O S
  loopShort : ∀ {O S : Type}, World O S → O → O → St O S → Option (Res Int × St O S)
def fns : Fns := ⟨parseOne_, one_, oneObject_, oneFlags_, loop_, loopFlags_, any_, anyEx_, anyFile_, anyClose_, anyFlags_, oneShort_, loopShort_⟩

section
variable {O S : Type} (F : Fns) (W : World O S)
/-- sys.stdin.encoding when the file is the stdin of C, and NULL for each failure, which is cleared, and for None or no str -/
def Encoding (fp : O) (s : St O S) (next : Option (List Nat) → St O S → Prop) : Prop :=
  Way (W.isStdin fp = true) (Look (W.look (.sys (u "stdin")) s) (fun s => next none s.clear) (fun s => next none s) fun a s => Way (W.isNone a = true) (next none s)
      (Look (W.encodingOf a s) (fun s => next none s.clear) (fun s => next none s) fun e s => Way (W.kind e = .str) (Then (W.utf8 e s) (fun s => next none s.clear) fun t s => next (some (cstr t)) s) (next none s)))
    (next none s)
/-- str() of a prompt in sys; it is empty for each failure, which is cleared, and when there is none -/
def Prompt (name : Str) (s : St O S) (next : List Nat → St O S → Prop) : Prop :=
  Look (W.look (.sys name) s) (fun s => next [] s.clear) (fun s => next [] s) fun a s => Then (W.strOf a s) (fun s => next [] s.clear) fun p s =>
    Way (W.kind p = .str) (Then (W.utf8 p s) (fun s => next [] s.clear) fun t s => next (cstr t) s) (next [] s)
/-- pyrun_one_parse_ast(); 11 is E_EOF -/
def ParseSays (fp name : O) (fl : Bool) (arena : O) (s : St O S) (r : (Int × Option (O × O)) × St O S) : Prop :=
  Encoding W fp s fun e s => Prompt W (u "ps1") s fun p1 s => Prompt W (u "ps2") s fun p2 s =>
    let c := W.parse fp name e p1 p2 fl arena s
    (∀ m x, c.1 = .tree m x → r = ((0, some (m, x)), c.2)) ∧ ∀ n, c.1 = .null n → Way (n = 11) (r = ((11, none), c.2.clear)) (r = ((-1, none), c.2))
/-- The line of the source with the number lineno goes into text; else nothing is done -/
def TextSays (e : Exc O) (src : O) (s r : St O S) : Prop :=
  Then (W.splitlines src s) (fun s => r = s) fun xs s => Then (W.linenoOf e s) (fun s => r = s) fun l s =>
    let n := W.asInt l s
    (∀ (i : Nat) x, n.1 = (i : Int) + 1 → xs[i]? = some x → r = W.setText e x n.2) ∧ (n.1 ≤ 0 ∨ n.1 > xs.length → r = n.2)
/-- _PyRun_InteractiveOne(): one statement is read, compiled and run in `__main__` -/
def OneSays (fp name : O) (fl : Bool) (s : St O S) (r : Res Int × St O S) : Prop :=
  Way (W.kind name = .str)
    (Then (W.ptr .newArena s) (fun s => r = (.gives (-1), s)) fun a s =>
      let free := fun s => does W.toWorld (.free a) s
      let p := F.parseOne W fp name fl a s
      (p.1.2 = none → r = (.gives p.1.1, free p.2)) ∧ ∀ m x, p.1.2 = some (m, x) → Then (W.ptr .main p.2) (fun s => r = (.gives (-1), free s)) fun mm s =>
        let v := runMod_ W.toWorld m name (some (W.dictOf mm)) (some (W.dictOf mm)) fl a (some x) 1 s
        ((∃ o, v.1 = some o) → r = (.gives 0, flushIo_ W.toWorld (free v.2))) ∧
        (v.1 = none → ((free v.2).exc = none → r = (.crash, free v.2)) ∧ ∀ e, (free v.2).exc = some e →
          Way (is (· = .syntaxError) W.isSyntaxError e = true) (∃ t, TextSays W e x (free v.2).clear t ∧ r = (.gives (-1), { t with exc := some e })) (r = (.gives (-1), free v.2))))
    (r = (.gives (-1), s.raise .typeError (u "expect str for filename, got " ++ W.typeName name)))
/-- After PyErr_Print() -/
def Printed {A : Type} (a : A) (s : St O S) (r : Res A × St O S) : Prop := ((W.print s).1 = true → r = (.gives a, (W.print s).2)) ∧ ((W.print s).1 = false → r = (.ends, (W.print s).2))
def ObjectSays (c : Res Int × St O S) (r : Res Int × St O S) : Prop :=
  (c.1 = .ends → r = (.ends, c.2)) ∧ (c.1 = .crash → r = (.crash, c.2)) ∧ (∀ n, c.1 = .gives n → n ≠ -1 → r = c) ∧
  (c.1 = .gives (-1) → ((W.print c.2).1 = true → r = (.gives (-1), flushIo_ W.toWorld (W.print c.2).2)) ∧ ((W.print c.2).1 = false → r = (.ends, (W.print c.2).2)))
/-- The rounds of the loop, where k MemoryErrors came last, in a row: the state in front of a round, and how the loop ends -/
inductive Rounds (one : St O S → Res Int × St O S) : Nat → St O S → Res (Option O) × St O S → Prop
  | eof {k s s'} : one s = (.gives 11, s') → Rounds one k s (.gives (some W.pyNone), s')
  | ends {k s s'} : one s = (.ends, s') → Rounds one k s (.ends, s')
  | crash {k s s'} : one s = (.crash, s') → Rounds one k s (.crash, s')
  | memory {k s s' e} : one s = (.gives (-1), s') → s'.exc = some (.obj e) → W.isMemoryError e = true → 16 ≤ k → Rounds one k s (.gives none, s')
  | exit {k s s' e} : one s = (.gives (-1), s') → s'.exc = some (.obj e) → ¬(W.isMemoryError e = true ∧ 16 ≤ k) → W.inspect s'.out = 0 → W.isSystemExit e = true → Rounds one k s (.gives none, s')
  | over {k s s' s2 e} : one s = (.gives (-1), s') → s'.exc = some e → ¬(is (fun _ => false) W.isMemoryError e = true ∧ 16 ≤ k) → ¬(W.inspect s'.out = 0 ∧ is (fun _ => false) W.isSystemExit e = true) → W.print s' = (false, s2) → Rounds one k s (.ends, s2)
  | again {k s s' s2 e r} : one s = (.gives (-1), s') → s'.exc = some e → ¬(is (fun _ => false) W.isMemoryError e = true ∧ 16 ≤ k) → ¬(W.inspect s'.out = 0 ∧ is (fun _ => false) W.isSystemExit e = true) → W.print s' = (true, s2) →
      Rounds one (if is (fun _ => false) W.isMemoryError e = true then k + 1 else 0) s2 r → Rounds one k s r
  | fine {k s s' n r} : one s = (.gives n, s') → n ≠ 11 → (n = -1 → s'.exc = none) → Rounds one 0 s' r → Rounds one k s r
/-- A prompt that is not in sys is put there; a failure of this is cleared, but not one of the look -/
def PromptSet (name dflt : Str) (s : St O S) (fails next : St O S → Prop) : Prop :=
  let set := fun v s => After (W.setSys name v s) (fun s => next s.clear) fun _ s => next s
  Look (W.look (.sys name) s) fails (fun s => Then (W.ptr (.lit dflt) s) (fun s => set none s.clear) fun v s => set (some v) s) fun _ s => next s
/-- _PyRun_InteractiveLoop(); without flags the loop has flags of its own, which begin with 0, and those of the state come back -/
def LoopSays (fp name : O) (fl : Bool) (s : St O S) (x : Option (Res (Option O) × St O S)) : Prop :=
  let null := fun s => x = some (.gives none, s)
  PromptSet W (u "ps1") (u ">>> ") s null fun s => PromptSet W (u "ps2") (u "... ") s null fun s =>
    Way (fl = true) (∀ r, x = some r ↔ Rounds W (F.one W fp name true) 0 s r)
      (∀ r, x = some r ↔ ∃ q, Rounds W (F.one W fp name true) 0 { s with flags := 0 } q ∧ r = (q.1, { q.2 with flags := s.flags }))
/-- NULL is printed and gives -1, and else the answer is 0 -/
def Told (c : Option (Res (Option O) × St O S)) (x : Option (Res Int × St O S)) : Prop :=
  (c = none → x = none) ∧ (∀ s, c = some (.ends, s) → x = some (.ends, s)) ∧ (∀ s, c = some (.crash, s) → x = some (.crash, s)) ∧ (∀ o s, c = some (.gives (some o), s) → x = some (.gives 0, s)) ∧
  ∀ s, c = some (.gives none, s) → ∃ r, x = some r ∧ Printed W (-1) s r
/-- _PyRun_AnyFile() -/
def AnySays (fp : O) (name : Option O) (closeit : Int) (fl : Bool) (s : St O S) (x : Option (Res (Option O) × St O S)) : Prop :=
  let run := fun n s =>
    let c := F.loop W fp n fl (W.interactive fp n s).2
    ((W.interactive fp n s).1 = true → (c = none → x = none) ∧ (∀ s, c = some (.ends, s) → x = some (.ends, s)) ∧ (∀ s, c = some (.crash, s) → x = some (.crash, s)) ∧
      ∀ o s, c = some (.gives o, s) → Way (closeit = 0) (x = some (.gives o, s)) (x = some (.gives o, does W.toWorld (.fclose fp) s))) ∧
    ((W.interactive fp n s).1 = false → x = some (.gives (simpleFile_ W.toWorld fp n closeit fl (W.interactive fp n s).2).1, (simpleFile_ W.toWorld fp n closeit fl (W.interactive fp n s).2).2))
  (name = none → Then (W.ptr (.lit (u "???")) s) (fun s => x = some (.gives none, s)) run) ∧ ∀ n, name = some n → run n s
end

/-- The laws for all functions of this group -/
structure Law (F : Fns) : Prop where
  parseOne : ∀ {O S : Type} (W : World O S) p n fl a s, ParseSays W p n fl a s (F.parseOne W p n fl a s)
  one : ∀ {O S : Type} (W : World O S) p n fl s, OneSays F W p n fl s (F.one W p n fl s)
  oneObject : ∀ {O S : Type} (W : World O S) p n fl s, ObjectSays W (F.one W p n fl s) (F.oneObject W p n fl s)
  oneFlags : ∀ {O S : Type} (W : World O S) p c fl s, Then (W.ptr (.decode c) s) (fun s' => Printed W (-1) s' (F.oneFlags W p c fl s)) fun n s' => F.oneFlags W p c fl s = F.oneObject W p n fl s'
  loop : ∀ {O S : Type} (W : World O S) p n fl s, LoopSays F W p n fl s (F.loop W p n fl s)
  loopFlags : ∀ {O S : Type} (W : World O S) p c fl s, Then (W.ptr (.decode c) s) (fun s' => ∃ r, F.loopFlags W p c fl s = some r ∧ Printed W (-1) s' r) fun n s' => Told W (F.loop W p n fl s') (F.loopFlags W p c fl s)
  any : ∀ {O S : Type} (W : World O S) p n c fl s, AnySays F W p n c fl s (F.any W p n c fl s)
  anyEx : ∀ {O S : Type} (W : World O S) p c x fl s, (c = none → Told W (F.any W p none x fl s) (F.anyEx W p c x fl s)) ∧ ∀ t, c = some t →
    Then (W.ptr (.decode t) s) (fun s' => ∃ r, F.anyEx W p c x fl s = some r ∧ Printed W (-1) s' r) fun n s' => Told W (F.any W p (some n) x fl s') (F.anyEx W p c x fl s)
  anyFile : ∀ {O S : Type} (W : World O S) p c s, F.anyFile W p c s = F.anyEx W p c 0 false s
  anyClose : ∀ {O S : Type} (W : World O S) p c x s, F.anyClose W p c x s = F.anyEx W p c x false s
  anyFlags : ∀ {O S : Type} (W : World O S) p c fl s, F.anyFlags W p c fl s = F.anyEx W p c 0 fl s
  oneShort : ∀ {O S : Type} (W : World O S) p c s, F.oneShort W p c s = F.oneFlags W p c false s
  loopShort : ∀ {O S : Type} (W : World O S) p c s, F.loopShort W p c s = F.loopFlags W p c false s
end PyLean.CoreLibs.Rin
