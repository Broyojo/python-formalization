import PyLean.TextLibs.ShlexProps
import PyLean.TextLibs.ShlexStep
import PyLean.TextLibs.PathPxSplit

/-! Whole-body properties of the `shlex` object: `__init__`, `push_token`, `push_source`,
`pop_source`, `get_token`, `read_token` on the object, `sourcehook`, `error_leader`, `__next__`,
`split` and `_print_tokens`. Each gives the object after the call, on the error paths too, and
what was printed. The concrete instances were run on CPython 3.15.2 (`difftest/textlibs_diff.py`,
area `shlex`). -/

namespace PyLean.TextLibs.Shlex

open PyLean PyLean.TextLibs.Path

set_option linter.unusedSimpArgs false

/-! ### `__init__` -/

/-- The ASCII word characters, `Lib/shlex.py:35-36`. -/
def asciiWord (x : Nat) : Prop := (97 ≤ x ∧ x ≤ 122) ∨ (65 ≤ x ∧ x ≤ 90) ∨ (48 ≤ x ∧ x ≤ 57) ∨ x = 95

/-- The Latin-1 letters POSIX mode adds, `Lib/shlex.py:38-39`: `À` to `ÿ` but `×` and `÷`. -/
def latinWord (x : Nat) : Prop := 192 ≤ x ∧ x ≤ 255 ∧ x ≠ 215 ∧ x ≠ 247

instance : DecidablePred asciiWord := fun x => by unfold asciiWord; infer_instance
instance : DecidablePred latinWord := fun x => by unfold latinWord; infer_instance

theorem wordchars_lt (posix : Bool) : ∀ x ∈ wordcharsOf posix, x < 256 := by
  cases posix <;> decide +kernel

theorem wordchars_small (posix : Bool) : ∀ x, x < 256 →
    (x ∈ wordcharsOf posix ↔ asciiWord x ∨ (posix = true ∧ latinWord x)) := by
  cases posix
  · have h : ∀ x, x < 256 → (x ∈ wordcharsOf false ↔ asciiWord x ∨ (false = true ∧ latinWord x)) := by
      decide +kernel
    exact h
  · have h : ∀ x, x < 256 → (x ∈ wordcharsOf true ↔ asciiWord x ∨ (true = true ∧ latinWord x)) := by
      decide +kernel
    exact h

theorem mem_wordchars (posix : Bool) (x : Nat) :
    x ∈ wordcharsOf posix ↔ asciiWord x ∨ (posix = true ∧ latinWord x) := by
  by_cases hx : x < 256
  · exact wordchars_small posix x hx
  · constructor
    · intro h
      exact absurd (wordchars_lt posix x h) hx
    · intro h
      exfalso
      rcases h with h | ⟨_, h⟩
      · unfold asciiWord at h
        omega
      · unfold latinWord at h
        omega

/-- `shlex(instream, infile, posix, punctuation_chars)` sets every attribute: `instream` is a
`StringIO` of a `str`, the stream itself, or `sys.stdin` (and then `infile` is `None`); `eof` is
`None` in POSIX mode and `''` otherwise; the punctuation characters are the string, `'();<>|&'`
for `True`, or none for a false value; `debug` is `0`; and a character is a word character exactly
when it is an ASCII letter, digit or `_`, a Latin-1 letter in POSIX mode, or one of `~-./*?=` when
there are punctuation characters, and is not itself a punctuation character. Nothing is printed. -/
def ShlexInitSpec : Prop :=
  ∀ (stdin : Src) (inst : InArg) (infile : Inf) (posix : Bool) (pc : PArg),
    let o := init stdin inst infile posix pc
    let P : List Nat := match pc with
      | .str s => s
      | .bool true => [40, 41, 59, 60, 62, 124, 38]
      | _ => []
    (match inst with
      | .none => o.l.src = stdin ∧ o.infile = .none
      | .str s => o.l.src = { data := s } ∧ o.infile = infile
      | .stream s => o.l.src = s ∧ o.infile = infile) ∧
    o.eof = (if posix then none else some []) ∧
    o.c.posix = posix ∧ o.c.commenters = [35] ∧ o.c.whitespace = [32, 9, 13, 10] ∧
    o.c.whitespaceSplit = false ∧ o.c.quotes = [39, 34] ∧ o.c.escape = [92] ∧
    o.c.escapedquotes = [34] ∧ o.c.punct = P ∧
    (∀ x, x ∈ o.c.wordchars ↔
      (asciiWord x ∨ (posix = true ∧ latinWord x) ∨ (P ≠ [] ∧ x ∈ [126, 45, 46, 47, 42, 63, 61])) ∧ x ∉ P) ∧
    o.c.debug = Dbg.ofInt 0 ∧
    o.l.state = some 32 ∧ o.l.token = [] ∧ o.l.lineno = 1 ∧ o.l.pushback = [] ∧ o.l.chars = [] ∧
    o.l.out = [] ∧ o.filestack = [] ∧ o.source = none

theorem punct_true : punctOf (.bool true) = [40, 41, 59, 60, 62, 124, 38] := by decide

theorem mem_defaults_word (posix : Bool) (P : List Nat) (x : Nat) :
    x ∈ (defaults posix P).wordchars ↔
      (asciiWord x ∨ (posix = true ∧ latinWord x) ∨ (P ≠ [] ∧ x ∈ [126, 45, 46, 47, 42, 63, 61])) ∧ x ∉ P := by
  unfold defaults
  by_cases hP : P = []
  · subst hP
    simp [mem_wordchars]
  · have hE : P.isEmpty = false := by simpa using hP
    have hx : toCps "~-./*?=" = [126, 45, 46, 47, 42, 63, 61] := by decide
    have hc : ∀ y, ((!P.contains y) = true) ↔ y ∉ P := by intro y; simp
    simp only [hE, Bool.false_eq_true, if_false, List.mem_filter, List.mem_append, mem_wordchars, hx, hc]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1.elim .inl (fun h => .inr (.inl h)), h2⟩
      · exact ⟨.inr (.inr ⟨hP, h1⟩), h2⟩
    · rintro ⟨h1 | h1 | ⟨_, h1⟩, h2⟩
      · exact ⟨.inl (.inl h1), h2⟩
      · exact ⟨.inl (.inr h1), h2⟩
      · exact ⟨.inr h1, h2⟩

theorem shlexInitSpec_proven : ShlexInitSpec := by
  intro stdin inst infile posix pc
  have hP : punctOf pc = (match pc with
      | .str s => s
      | .bool true => [40, 41, 59, 60, 62, 124, 38]
      | _ => []) := by
    cases pc with
    | none => rfl
    | bool b => cases b <;> rfl
    | str s => rfl
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun x => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases inst <;> exact ⟨rfl, rfl⟩
  · exact hP
  · have h := mem_defaults_word posix (punctOf pc) x
    rw [hP] at h
    exact h

/-! ### Witnesses -/

/-- A lexer of `text` with `debug` set to `d`. -/
def withDbg (o : Obj) (d : Dbg) : Obj := { o with c := { o.c with debug := d } }

/-- A hook that includes nothing. -/
def noHook : Hook := fun o _ => (o, .ok none)

/-! ### `push_token` -/

/-- `push_token(tok)`: `self.debug >= 1` is tested first, and its error is raised with nothing
pushed; when true, `shlex: pushing token ` and `repr(tok)` is printed; then `tok` goes to the front
of the pushback stack and nothing else changes. With nothing printed, the next `get_token` returns
`tok` and leaves the lexer exactly as it was before the push. The witness (run on 3.15.2): at
`debug = 1`, `push_token('x y')` prints `shlex: pushing token 'x y'` and the `get_token` after it
`shlex: popping token 'x y'`. -/
def PushTokenSpec : Prop :=
  (∀ (o : Obj) (t : List Nat),
    (∀ e, o.c.debug.ge 1 = .error e → pushToken o t = (o, .error e)) ∧
    (o.c.debug.ge 1 = .ok false →
      pushToken o t = ({ o with l := { o.l with pushback := t :: o.l.pushback } }, .ok ())) ∧
    (o.c.debug.ge 1 = .ok true →
      pushToken o t = ({ o with l := { o.l with
        pushback := t :: o.l.pushback, out := o.l.out ++ [toCps "shlex: pushing token " ++ UnicodeObj.unicodeRepr t] } },
        .ok ()))) ∧
  (∀ (H : Hook) (n : Nat) (o : Obj) (t : List Nat), o.c.debug.ge 1 = .ok false →
    getTok H (n + 1) (pushToken o t).1 = (o, .ok (some t))) ∧
  (let o := withDbg (init {data := []} (.str (toCps "a b")) .none false (.bool false)) (Dbg.ofInt 1)
   let p := pushToken o (toCps "x y")
   let g := getTok noHook 5 p.1
   p.1.l.out = [toCps "shlex: pushing token 'x y'"] ∧ p.2 = .ok () ∧
   g.1.l.out = [toCps "shlex: pushing token 'x y'", toCps "shlex: popping token 'x y'"] ∧
   g.2 = .ok (some (toCps "x y")))

theorem pushTokenSpec_proven : PushTokenSpec := by
  refine ⟨fun o t => ⟨fun e h => ?_, fun h => ?_, fun h => ?_⟩, fun H n o t h => ?_, by decide +kernel⟩
  · simp [pushToken, h]
  · simp [pushToken, h]
  · simp [pushToken, h, Obj.print, Lx.print]
  · simp only [pushToken, h]
    rw [getTok]
    simp [h]

/-! ### `push_source` and `pop_source` -/

/-- `push_source(newstream, newfile)` first stacks the current `(infile, instream, lineno)` at the
front of `filestack`, and reads `newstream` (a `StringIO` of a `str`) as file `newfile` from line 1,
keeping the state, the token, the pushback and every setting. Then `if self.debug:` is tested (its
error raised after the push); when true, `newfile is not None` (an empty name included) prints
`shlex: pushing to file ` and `str(newfile)`, and otherwise `shlex: pushing to stream ` and
`str(newstream)`, the error of `str()` raised after the push. With a false `debug` and a new stream
that closes cleanly, `pop_source` then restores the lexer, with its state `' '`. The witness (run
on 3.15.2): `push_source('r', '')` at `debug = 1` prints `shlex: pushing to file `. -/
def PushSourceSpec : Prop :=
  (∀ (o : Obj) (ns : StreamArg) (nf : Inf),
    let s : Src := match ns with | .str x => { data := x } | .stream s => s
    let o1 : Obj := { o with filestack := (o.infile, o.l.src, o.l.lineno) :: o.filestack, infile := nf,
                             l := { o.l with src := s, lineno := 1 } }
    let pr (m : List Nat) : Obj := { o1 with l := { o1.l with out := o1.l.out ++ [m] } }
    (∀ e, o.c.debug.truth = .error e → pushSource o ns nf = (o1, .error e)) ∧
    (o.c.debug.truth = .ok false → pushSource o ns nf = (o1, .ok ())) ∧
    (o.c.debug.truth = .ok true → nf = .none → pushSource o ns nf =
      match s.strv with
      | .error e => (o1, .error e)
      | .ok t => (pr (toCps "shlex: pushing to stream " ++ t), .ok ())) ∧
    (o.c.debug.truth = .ok true → ∀ x, nf = .str x →
      pushSource o ns nf = (pr (toCps "shlex: pushing to file " ++ x), .ok ())) ∧
    (o.c.debug.truth = .ok true → ∀ r, nf = .obj r → pushSource o ns nf =
      match r with
      | .error e => (o1, .error e)
      | .ok t => (pr (toCps "shlex: pushing to file " ++ t), .ok ()))) ∧
  (∀ (o : Obj) (ns : StreamArg) (nf : Inf), o.c.debug.truth = .ok false → (srcOf ns).closeErr = none →
    popSource (pushSource o ns nf).1 = ({ o with l := { o.l with state := some 32 } }, .ok ())) ∧
  (let o := withDbg (init {data := []} (.str (toCps "q")) .none false (.bool false)) (Dbg.ofInt 1)
   (pushSource o (.str (toCps "r")) (.str [])).1.l.out = [toCps "shlex: pushing to file "])

theorem pushSourceSpec_proven : PushSourceSpec := by
  refine ⟨fun o ns nf => ⟨fun e h => ?_, fun h => ?_, fun h hn => ?_, fun h x hx => ?_, fun h r hr => ?_⟩,
    fun o ns nf h hc => ?_, by decide +kernel⟩
  · simp only [pushSource, h]
    cases ns <;> rfl
  · simp only [pushSource, h]
    cases ns <;> rfl
  · subst hn
    simp only [pushSource, h]
    cases ns with
    | str x => rfl
    | stream s =>
      simp only [srcOf]
      cases s.strv <;> rfl
  · subst hx
    simp only [pushSource, h]
    cases ns <;> rfl
  · subst hr
    simp only [pushSource, h]
    cases ns <;> cases r <;> rfl
  · have hp : (pushSource o ns nf).1 = { o with
        filestack := (o.infile, o.l.src, o.l.lineno) :: o.filestack, infile := nf, l := { o.l with src := srcOf ns, lineno := 1 } } := by
      simp only [pushSource, h]
    rw [hp]
    simp only [popSource, hc, h]
    rfl

/-- `str(v)` of an `int`, by the reviewed `long_to_decimal_string`. -/
def decD (lim : Nat) (v : Int) : Py (List Nat) :=
  (LongObj.longToDecimalString lim (LongObj.Long.ofInt v)).map (·.map Char.toNat)

/-- `pop_source()` closes the current stream first, and its error is raised with nothing changed;
then an empty stack raises `IndexError`, the lexer left on the now closed stream (a closed
`StringIO` raises `ValueError` on the next read); otherwise the file, stream and line number on top of the
stack come back. Then `if self.debug:` is tested (its error raised after the pop, the state not
yet `' '`); when true, `shlex: popping to `, `str()` of the restored stream (its error raised),
`, line ` and `%d` of the restored line (by the reviewed `long_to_decimal_string`, so the
4300-digit limit's `ValueError` is raised after the pop) is printed. Last the state becomes `' '`.
The witness: at `debug = 1`, back to a stream whose `str()` is `Q`, `shlex: popping to Q, line 1`
is printed. -/
def PopSourceSpec : Prop :=
  LongObj.StrIntExact ∧
  (∀ o : Obj,
    (∀ e, o.l.src.closeErr = some e → popSource o = (o, .error e)) ∧
    (o.l.src.closeErr = none → o.filestack = [] →
      popSource o = ({ o with l := { o.l with src := { o.l.src with closed := true } } },
        .error (.indexError "pop from an empty deque"))) ∧
    (∀ inf s n r, o.l.src.closeErr = none → o.filestack = (inf, s, n) :: r →
      let o1 : Obj := { o with infile := inf, filestack := r, l := { o.l with src := s, lineno := n } }
      (∀ e, o.c.debug.truth = .error e → popSource o = (o1, .error e)) ∧
      (o.c.debug.truth = .ok false → popSource o = ({ o1 with l := { o1.l with state := some 32 } }, .ok ())) ∧
      (o.c.debug.truth = .ok true → ∀ e, s.strv = .error e → popSource o = (o1, .error e)) ∧
      (o.c.debug.truth = .ok true → ∀ t, s.strv = .ok t →
        popSource o = match decD o.intLim n with
          | .error e => (o1, .error e)
          | .ok d => ({ o1 with l := { o1.l with
              state := some 32, out := o1.l.out ++ [toCps "shlex: popping to " ++ t ++ toCps ", line " ++ d] } },
              .ok ())))) ∧
  (let o := init {data := []} (.stream { data := toCps "q", strv := .ok (toCps "Q") }) .none false (.bool false)
   let o := withDbg (pushSource o (.str (toCps "r")) .none).1 (Dbg.ofInt 1)
   let p := popSource o
   p.1.l.out = [toCps "shlex: popping to Q, line 1"] ∧ p.2 = .ok ())

theorem popSourceSpec_proven : PopSourceSpec := by
  refine ⟨LongObj.strIntExact_proven, fun o => ⟨fun e h => by simp [popSource, h],
    fun h1 h2 => by simp [popSource, h1, h2], fun inf s n r h1 h2 => ?_⟩, by decide +kernel⟩
  refine ⟨fun e h => ?_, fun h => ?_, fun h e he => ?_, fun h t ht => ?_⟩
  · simp only [popSource, h1, h2, h]
  · simp only [popSource, h1, h2, h]
    rfl
  · simp only [popSource, h1, h2, h, he, if_true]
  · simp only [popSource, h1, h2, h, ht, if_true, fmtD, decD]
    cases LongObj.longToDecimalString o.intLim (LongObj.Long.ofInt n) <;> rfl

/-! ### `get_token` -/

/-- The lexer of the witness: non-POSIX, reading `x source inc y`, with `source = 'source'` and a
`sourcehook` that opens `inc` as the text `p q`. -/
def incObj : Obj :=
  { init {data := []} (.str (toCps "x source inc y")) .none false (.bool false) with source := some (toCps "source") }

def incHook : Hook := fun o t =>
  (o, if t == some (toCps "inc") then .ok (some (.str (toCps "inc"), .str (toCps "p q"))) else .ok none)

/-- The lexer of the `while`-for-`if` witness: POSIX, `eof = '('`, reading `''` with `z` and then
`'('(` pushed on top. -/
def eofParenObj : Obj :=
  let o := { init {data := []} (.str []) .none true (.bool false) with eof := some [40] }
  let o := (pushSource o (.str (toCps "z")) .none).1
  (pushSource o (.str (toCps "'('(")) .none).1

/-- `get_token()`, every branch: a pushed-back token is popped first, with no read and no
inclusion, then `self.debug >= 1` is tested (its error raised with the token already popped) and
when true `shlex: popping token ` and its `repr` is printed. Otherwise `read_token` runs from a
fresh `quoted = False`, `escapedstate = ' '` and its error is raised with the lexer it leaves.
While the token equals `source` (only when `source` is set), the next raw token goes to
`self.sourcehook`, a true result `(newfile, newstream)` is pushed with `push_source`, and
`get_token` runs again. While the token equals `eof`, an empty stack returns `eof` (nothing
printed), and otherwise `pop_source` runs (its error is raised) and `get_token` runs again. Any
other token is returned after `self.debug >= 1` is tested and, when true, `shlex: token=` and its
`repr` is printed: the `else` that prints `shlex: token=EOF` (`Lib/shlex.py:127-128`) is never
reached, since the loop has just ended on a token that is not `eof`. Every error carries the object
as it was when the exception propagated.

The witnesses, run on 3.15.2: an included file is read in the middle of the text and the outer one
resumes at its end; with `eof = '('` and two stacked sources, `'('(` gives `(` twice (the second
from the pushback after a `pop_source`), so the loop pops both sources and returns `None` with the
stack empty (an `if` in place of the `while` would return `(` with a source still stacked); at
`debug = 1.5`, `ab 'c d` prints the raw token (`> 1`) and the token, and then raises
`No closing quotation` with the token `c d`, the state `'` and the line 1 left on the object. -/
def GetTokenSpec : Prop :=
  (∀ n o, readTokO n o = ({ o with l := (readToken o.c n false 32 o.l).1 }, (readToken o.c n false 32 o.l).2)) ∧
  (∀ (H : Hook) (n : Nat),
    (∀ o t r, o.l.pushback = t :: r →
      getTok H (n + 1) o = match o.c.debug.ge 1 with
        | .error e => ({ o with l := { o.l with pushback := r } }, .error e)
        | .ok false => ({ o with l := { o.l with pushback := r } }, .ok (some t))
        | .ok true => ({ o with l := { o.l with
            pushback := r, out := o.l.out ++ [toCps "shlex: popping token " ++ UnicodeObj.unicodeRepr t] } },
            .ok (some t))) ∧
    (∀ o, o.l.pushback = [] →
      getTok H (n + 1) o = match readTokO n o with
        | (o1, .error e) => (o1, .error e)
        | (o1, .ok raw) =>
          match (if o1.source = none then (o1, .ok raw) else srcLoop H n o1 raw) with
          | (o2, .error e) => (o2, .error e)
          | (o2, .ok raw2) => eofLoop H n o2 raw2) ∧
    (∀ o raw, raw ≠ o.source → srcLoop H n o raw = (o, .ok raw)) ∧
    (∀ o raw, raw = o.source →
      srcLoop H (n + 1) o raw =
        match readTokO n o with
        | (o1, .error e) => (o1, .error e)
        | (o1, .ok tok) =>
          match H o1 tok with
          | (o2, .error e) => (o2, .error e)
          | (o2, .ok none) =>
            match getTok H n o2 with
            | (o3, .error e) => (o3, .error e)
            | (o3, .ok raw3) => srcLoop H n o3 raw3
          | (o2, .ok (some (nf, ns))) =>
            match pushSource o2 ns nf with
            | (o3, .error e) => (o3, .error e)
            | (o3, .ok ()) =>
              match getTok H n o3 with
              | (o4, .error e) => (o4, .error e)
              | (o4, .ok raw4) => srcLoop H n o4 raw4) ∧
    (∀ o raw, raw ≠ o.eof → eofLoop H n o raw = match o.c.debug.ge 1 with
        | .error e => (o, .error e)
        | .ok false => (o, .ok raw)
        | .ok true => ({ o with l := { o.l with out := o.l.out ++
            [toCps "shlex: token=" ++ (match raw with | none => toCps "None" | some s => UnicodeObj.unicodeRepr s)] } },
            .ok raw)) ∧
    (∀ o raw, raw = o.eof → o.filestack = [] → eofLoop H (n + 1) o raw = (o, .ok o.eof)) ∧
    (∀ o raw x r, raw = o.eof → o.filestack = x :: r →
      eofLoop H (n + 1) o raw =
        match popSource o with
        | (o1, .error e) => (o1, .error e)
        | (o1, .ok ()) =>
          match getTok H n o1 with
          | (o2, .error e) => (o2, .error e)
          | (o2, .ok raw2) => eofLoop H n o2 raw2)) ∧
  listAll incHook 40 10 incObj = .ok [some (toCps "x"), some (toCps "p"), some (toCps "q"), some (toCps "y")] ∧
  (let g := getTok noHook 30 eofParenObj
   g.2 = .ok none ∧ g.1.filestack = []) ∧
  (let o := withDbg (init {data := []} (.str (toCps "ab 'c d")) .none true (.bool false)) (Dbg.ofHalf 3)
   let g1 := getTok noHook 30 o
   let g2 := getTok noHook 30 g1.1
   g1.2 = .ok (some (toCps "ab")) ∧
   g1.1.l.out = [toCps "shlex: raw token='ab'", toCps "shlex: token='ab'"] ∧
   g2.2 = .error (.valueError "No closing quotation") ∧ g2.1.l.out = g1.1.l.out ∧
   g2.1.l.token = toCps "c d" ∧ g2.1.l.state = some 39 ∧ g2.1.l.lineno = 1)

theorem srcLoop_ne (H : Hook) (n : Nat) (o : Obj) (raw : Option (List Nat)) (h : raw ≠ o.source) :
    srcLoop H n o raw = (o, .ok raw) := by
  have hb : (raw == o.source) = false := by simpa using h
  cases n <;> simp [srcLoop, hb]

theorem eofLoop_ne (H : Hook) (n : Nat) (o : Obj) (raw : Option (List Nat)) (h : raw ≠ o.eof) :
    eofLoop H n o raw = tokTail o raw := by
  have hb : (raw == o.eof) = false := by simpa using h
  cases n <;> simp [eofLoop, hb]

theorem getTokenSpec_proven : GetTokenSpec := by
  refine ⟨fun n o => rfl, fun H n => ⟨fun o t r h => ?_, fun o h => ?_,
    fun o raw h => srcLoop_ne H n o raw h, fun o raw h => ?_, fun o raw h => ?_,
    fun o raw h1 h2 => ?_, fun o raw x r h1 h2 => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [getTok, h]
    simp only
    rcases hd : o.c.debug.ge 1 with e | b
    · rfl
    · cases b <;> rfl
  · rw [getTok, h]
    simp only
    rcases readTokO n o with ⟨o1, r1⟩
    rcases r1 with e | raw
    · rfl
    · simp only
      by_cases hs : o1.source = none
      · simp [hs]
      · have : o1.source.isSome = true := by cases h' : o1.source <;> simp_all
        simp only [this, if_true, hs, if_false]
        rfl
  · have hb : (raw == o.source) = true := by simp [h]
    rw [srcLoop]
    simp only [hb, if_true]
    rcases readTokO n o with ⟨o1, r1⟩
    rcases r1 with e | tok
    · rfl
    · simp only
      rcases H o1 tok with ⟨o2, r2⟩
      rcases r2 with e | spec
      · rfl
      · cases spec with
        | none => rfl
        | some x => obtain ⟨nf, ns⟩ := x; rfl
  · rw [eofLoop_ne H n o raw h, tokTail]
    have hb : (raw != o.eof) = true := by simpa using h
    rcases hd : o.c.debug.ge 1 with e | b
    · rfl
    · cases b
      · rfl
      · simp only [hb, if_true, Obj.print, Lx.print]
        cases raw <;> rfl
  · have hb : (raw == o.eof) = true := by simp [h1]
    rw [eofLoop]
    simp [hb, h2]
  · have hb : (raw == o.eof) = true := by simp [h1]
    rw [eofLoop]
    simp only [hb, if_true, h2]
    rfl

/-! ### `read_token` on the object -/

/-- `read_token()` as `get_token` calls it, with every branch of `ReadTokenSpec`, and three runs
on 3.15.2 that pin its debug prints and its state on an exception: at `debug = 3`, reading `a\n`
traces each character with the state, then the whitespace in the word state, then the raw token;
at `debug = 'x'`, the first `debug >= 3` raises `TypeError` after `a` was read, with the token
still `''` and the state `' '`; and the `ValueError` of an open quote leaves the partial token, the
state and the line on the object (`GetTokenSpec`'s last witness). -/
def ReadTokenObjSpec : Prop :=
  ReadTokenSpec ∧
  (let o := withDbg (init {data := []} (.str (toCps "a\n")) .none false (.bool false)) (Dbg.ofInt 3)
   let g := getTok noHook 30 o
   g.2 = .ok (some (toCps "a")) ∧
   g.1.l.out = [toCps "shlex: in state ' ' I see character: 'a'", toCps "shlex: in state 'a' I see character: '\\n'",
     toCps "shlex: I see whitespace in word state", toCps "shlex: raw token='a'", toCps "shlex: token='a'"]) ∧
  (let o := withDbg (init {data := []} (.str (toCps "ab")) .none false (.bool false)) (Dbg.noCmp "str" true)
   let g := getTok noHook 30 o
   g.2 = .error (.typeError "'>=' not supported between instances of 'str' and 'int'") ∧
   g.1.l.token = [] ∧ g.1.l.state = some 32 ∧ g.1.l.src.data = toCps "b" ∧ g.1.l.out = [])

theorem readTokenObjSpec_proven : ReadTokenObjSpec :=
  ⟨readTokenSpec_proven, by decide +kernel, by decide +kernel⟩

/-! ### `sourcehook` -/

/-- `sourcehook(newfile)`: `None` and `''` raise as `newfile[0]` does; a leading `"` drops the
first and last characters; a relative name (not starting with `/`) is joined to the directory of
a `str` `infile` the way `posixpath.join(posixpath.dirname(infile), newfile)` does (the reviewed
`dirname` and `join` laws are part of the statement); then `open` gets that name, its error is
raised, and the hook returns the name and the opened stream, leaving the lexer alone. -/
def SourcehookSpec : Prop :=
  PxIsabsSpec ∧ PxDirnameSpec ∧ JoinLaw ∧
  ∀ (opn : List Nat → Py Src) (o : Obj),
    sourcehook opn o none = (o, .error (.typeError "'NoneType' object is not subscriptable")) ∧
    sourcehook opn o (some []) = (o, .error (.indexError "string index out of range")) ∧
    ∀ (c : Nat) (r : List Nat),
      let nf := if c = 34 then r.dropLast else c :: r
      let res (P : List Nat) : Obj × Py (Option (Inf × StreamArg)) :=
        match opn P with
        | .error e => (o, .error e)
        | .ok s => (o, .ok (some (.str P, .stream s)))
      ((∀ inf, o.infile ≠ .str inf) → sourcehook opn o (some (c :: r)) = res nf) ∧
      (∀ inf, o.infile = .str inf → nf.head? = some 47 → sourcehook opn o (some (c :: r)) = res nf) ∧
      (∀ inf D, o.infile = .str inf → nf.head? ≠ some 47 → dirnameP (.val ⟨false, inf⟩) = .ok ⟨false, D⟩ →
        sourcehook opn o (some (c :: r)) =
          res (if D.isEmpty then nf else if D.getLast? = some 47 then D ++ nf else D ++ [47] ++ nf))

theorem nf_eq (c : Nat) (r : List Nat) :
    (if (c == 34) = true then ((c :: r).drop 1).dropLast else c :: r) =
      (if c = 34 then r.dropLast else c :: r) := by
  by_cases h : c = 34 <;> simp [h]

theorem sourcehookSpec_proven : SourcehookSpec := by
  refine ⟨pxIsabsSpec_proven, pxDirnameSpec_proven, joinLaw_proven, fun opn o => ⟨rfl, rfl, fun c r => ?_⟩⟩
  intro nf res
  have hnf : (if (c == 34) = true then ((c :: r).drop 1).dropLast else c :: r) = nf := nf_eq c r
  refine ⟨fun hi => ?_, fun inf hi hh => ?_, fun inf D hi hh hd => ?_⟩
  · simp only [sourcehook, hookRes, hnf]
    cases h : o.infile with
    | str inf => exact absurd h (hi inf)
    | none =>
      simp only [bind, Except.bind, pure, Except.pure, res]
      cases opn nf <;> rfl
    | obj x =>
      simp only [bind, Except.bind, pure, Except.pure, res]
      cases opn nf <;> rfl
  · simp only [sourcehook, hookRes, hnf, hi]
    have ha : isabsP (.val ⟨false, nf⟩) = .ok true := by
      rw [(pxIsabsSpec_proven (.val ⟨false, nf⟩)).2 ⟨false, nf⟩ rfl]
      simp [hh]
    simp only [bind, Except.bind, ha, pure, Except.pure, res]
    cases opn nf <;> rfl
  · simp only [sourcehook, hookRes, hnf, hi]
    have ha : isabsP (.val ⟨false, nf⟩) = .ok false := by
      rw [(pxIsabsSpec_proven (.val ⟨false, nf⟩)).2 ⟨false, nf⟩ rfl]
      simp [hh]
    have hj := joinLaw_proven D nf false
    have hh' : ¬ ((nf.head? == some 47) = true) := by simpa using hh
    simp only [bind, Except.bind, ha, hd, Bool.not_false, if_true, pure, Except.pure]
    rw [hj]
    by_cases hD : D.isEmpty = true
    · simp only [hD, hh', or_true, if_true, res]
      cases opn nf <;> rfl
    · by_cases hl : D.getLast? = some 47
      · have hl' : (D.getLast? == some 47) = true := by simp [hl]
        simp only [hD, hh', or_false, if_false, Bool.false_eq_true, hl', if_true, res, if_pos hl]
        cases opn (D ++ nf) <;> rfl
      · have hl' : (D.getLast? == some 47) = false := by simpa using hl
        simp only [hD, hh', or_false, if_false, Bool.false_eq_true, hl', res, if_neg hl]
        cases opn (D ++ [47] ++ nf) <;> rfl

/-! ### `__next__` and `split` -/

/-- `__next__`: the error of `get_token` is raised; a token equal to `eof` (`None` in POSIX mode,
`''` otherwise, or whatever the user set) is `StopIteration`; any other token is returned. The
object is the one `get_token` leaves, in every case. -/
def ShlexNextSpec : Prop :=
  ∀ (H : Hook) (n : Nat) (o : Obj),
    (∀ o' e, getTok H n o = (o', .error e) → nextTok H n o = (o', .error e)) ∧
    (∀ o' t, getTok H n o = (o', .ok t) →
      nextTok H n o = if t = o'.eof then (o', .error .stopIteration) else (o', .ok t))

theorem shlexNextSpec_proven : ShlexNextSpec := by
  intro H n o
  refine ⟨fun o' e h => by simp [nextTok, h], fun o' t h => ?_⟩
  simp only [nextTok, h]
  by_cases ht : t = o'.eof <;> simp [ht]

/-- `split(s, comments, posix)`: `None` raises `ValueError`; otherwise it is `list()` of a lexer
built by `shlex(s, posix=posix)` (a `str` read through a `StringIO`, a stream as it is) with
`whitespace_split` on and no comment characters unless `comments`. -/
def ShlexSplitSpec : Prop :=
  ShlexInitSpec ∧
  ∀ (cm px : Bool),
    split none cm px = .error (.valueError "s argument must not be None") ∧
    ∀ a, split (some a) cm px =
      listAll (fun o _ => (o, .ok none)) (splitFuel a * 2 + 8) (splitFuel a + 2)
        (let o := init {data := []} (match a with | .str x => .str x | .stream x => .stream x) .none px (.bool false)
         { o with c := { o.c with whitespaceSplit := true, commenters := if cm then [35] else [] } })

theorem shlexSplitSpec_proven : ShlexSplitSpec := by
  refine ⟨shlexInitSpec_proven, fun cm px => ⟨rfl, fun a => ?_⟩⟩
  cases cm <;> rfl

/-! ### `error_leader` -/

/-- `"\"%s\", line %d: "` of a file name and a line number's digits. -/
def leader (s d : List Nat) : List Nat := [34] ++ s ++ toCps "\", line " ++ d ++ toCps ": "

/-- `error_leader(infile, lineno)`: `None` for either means the lexer's own `infile` or `lineno`
(an explicit `''` or `0` is kept). The file name is formatted first with `%s` (`None` prints as
`None`, a `str` as itself, another object by its `str()`, whose error is raised), then the line
with `%d`: an `int` by `str(int)` (the reviewed `StrIntExact`, so the 4300-digit limit's
`ValueError`), an object `int()` accepts by its result, a `TypeError` of `int()` and an object
`%d` rejects as `TypeError: format argument 2: %d requires a real number, not T`, and another error
of `int()` as itself. -/
def ErrorLeaderSpec : Prop :=
  LongObj.StrIntExact ∧
  ∀ (lim : Nat) (o : Obj),
    (∀ ln, errorLeader lim o .none ln = errorLeader lim o o.infile ln) ∧
    (∀ inf, errorLeader lim o inf .none = errorLeader lim o inf (.int o.l.lineno)) ∧
    (o.infile = .none → ∀ v, errorLeader lim o .none (.int v) = (decD lim v).map (leader (toCps "None"))) ∧
    (∀ (s : List Nat) (v : Int), errorLeader lim o (.str s) (.int v) = (decD lim v).map (leader s)) ∧
    (∀ (e : PyExc) (ln : LArg), errorLeader lim o (.obj (.error e)) ln = .error e) ∧
    (∀ (s : List Nat) (v : Int), errorLeader lim o (.obj (.ok s)) (.int v) = (decD lim v).map (leader s)) ∧
    (∀ (s : List Nat) (tn : String) (v : Int),
      errorLeader lim o (.str s) (.num tn (.ok v)) = (decD lim v).map (leader s)) ∧
    (∀ (s : List Nat) (tn m : String),
      errorLeader lim o (.str s) (.num tn (.error (.typeError m))) =
        .error (.typeError s!"format argument 2: %d requires a real number, not {tn}")) ∧
    (∀ (s : List Nat) (tn : String) (e : PyExc), (∀ m, e ≠ .typeError m) →
      errorLeader lim o (.str s) (.num tn (.error e)) = .error e) ∧
    (∀ (s : List Nat) (tn : String),
      errorLeader lim o (.str s) (.other tn) =
        .error (.typeError s!"format argument 2: %d requires a real number, not {tn}"))

theorem errorLeaderSpec_proven : ErrorLeaderSpec := by
  refine ⟨LongObj.strIntExact_proven, fun lim o => ⟨fun ln => ?_, fun inf => ?_, fun h v => ?_,
    fun s v => ?_, fun e ln => ?_, fun s v => ?_, fun s tn v => ?_, fun s tn m => ?_,
    fun s tn e he => ?_, fun s tn => ?_⟩⟩
  · cases ln <;> cases h : o.infile <;> simp [errorLeader, h]
  · cases inf <;> rfl
  · simp only [errorLeader, h, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · cases ln <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · simp only [errorLeader, fmtS, fmtD, decD, bind, Except.bind, pure, Except.pure]
    cases LongObj.longToDecimalString lim (LongObj.Long.ofInt v) <;> rfl
  · rfl
  · cases e <;> first | rfl | exact absurd rfl (he _)
  · rfl

/-! ### `_print_tokens` -/

/-- `_print_tokens(lexer)`: the error of `get_token` ends it, with what was printed before kept;
`None` or `''` ends it; any other token prints `Token: ` and its `repr` and goes on. The witness:
in POSIX mode the empty token of `a '' b` is false, so only `Token: 'a'` is printed. -/
def PrintTokensSpec : Prop :=
  (∀ (H : Hook) (n k : Nat) (o : Obj),
    (∀ o' e, getTok H n o = (o', .error e) → printTokens H n (k + 1) o = (o', .error e)) ∧
    (∀ o', getTok H n o = (o', .ok none) → printTokens H n (k + 1) o = (o', .ok ())) ∧
    (∀ o', getTok H n o = (o', .ok (some [])) → printTokens H n (k + 1) o = (o', .ok ())) ∧
    (∀ o' c cs, getTok H n o = (o', .ok (some (c :: cs))) →
      printTokens H n (k + 1) o =
        printTokens H n k { o' with l := { o'.l with out := o'.l.out ++ [toCps "Token: " ++ UnicodeObj.unicodeRepr (c :: cs)] } })) ∧
  (printTokens noHook 30 5 (init {data := []} (.str (toCps "a '' b")) .none true (.bool false))).1.l.out =
    [toCps "Token: 'a'"]

theorem printTokensSpec_proven : PrintTokensSpec := by
  refine ⟨fun H n k o => ⟨fun o' e h => ?_, fun o' h => ?_, fun o' h => ?_, fun o' c cs h => ?_⟩, by decide +kernel⟩
  · rw [printTokens, h]
  · rw [printTokens, h]
  · rw [printTokens, h]
  · rw [printTokens, h]
    rfl

end PyLean.TextLibs.Shlex
