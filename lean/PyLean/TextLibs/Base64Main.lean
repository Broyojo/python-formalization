import PyLean.CoreLibs.Cli.Getopt
import PyLean.CoreLibs.Cli.Steps
import PyLean.TextLibs.QuopriTape

/-!
`main()` of Lib/base64.py:463-494, `python -m base64`, over an arbitrary world: `sys`, the files and the streams are objects whose
operations can raise, change anything and answer differently each time; `encode` and `decode` are the bodies of Base64Eff.lean on
those objects, and `getopt.getopt` is `Getopt.getopt`.

Limits: `import sys, getopt` and `import io` do not fail; `sys.argv` is a list of exact `str`; `print` of a `GetoptError` prints its
message; `__exit__` of an open file gives a false value.
-/

namespace PyLean.TextLibs.Base64Main

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (getopt Opts)
open PyLean.CoreLibs.Functools.Eff (EM)
open PyLean.TextLibs.Base64 (Val BWorld encodeE decodeE)

/-- A body of Base64Eff.lean as a step here. -/
def ofEM {σ α : Type} (m : EM σ α) : XM PyExc σ α := m

/-- What `main` uses: `sys` and the files, the operations of `base64`, `io.BytesIO(data)`, and a bound for the loops. -/
structure MSys (σ : Type) extends Sys PyExc σ Val where
  B : BWorld σ
  bytesIO : Val → XM PyExc σ Val
  fuel : Nat

variable {σ : Type}

/-- The text of `usage`, Lib/base64.py:466-469, for the program name `a`. -/
def usage (a : PStr) : PStr := cs "usage: " ++ a ++ cs (" [-h|-d|-e|-u] [file|-]\n" ++
  "        -h: print this help message and exit\n" ++
  "        -d, -u: decode\n" ++
  "        -e: encode (default)")

/-- `func`: `true` for `decode`. -/
def func (W : MSys σ) (dec : Bool) (i o : Val) : XM PyExc σ Unit :=
  if dec then ofEM (decodeE W.B W.fuel i o) else ofEM (encodeE W.B W.fuel i o)

/-- The loop over the options, Lib/base64.py:478-482: `none` for the `return` after a `-h`. -/
def pick : Bool → Opts → Option Bool
  | dec, [] => some dec
  | dec, (o, _) :: l =>
    let dec := if o = cs "-e" then false else dec
    let dec := if o = cs "-d" then true else dec
    let dec := if o = cs "-u" then true else dec
    if o = cs "-h" then none else pick dec l

/-- `sys.stdout.buffer`. -/
def outBuffer (W : MSys σ) : XM PyExc σ Val := do let o ← W.attr "stdout"; W.get o "buffer"

/-- Lib/base64.py:487-493. -/
def stdinBuffer (W : MSys σ) : XM PyExc σ Val := do
  let i ← W.attr "stdin"
  let t ← W.meth i "isatty"
  if ← W.truth t then
    let i ← W.attr "stdin"
    let b ← W.get i "buffer"
    let data ← W.meth b "read"
    W.bytesIO data
  else
    let i ← W.attr "stdin"
    W.get i "buffer"

/-- Lib/base64.py:473-476. -/
def badArgs (W : MSys σ) (a msg : PStr) : XM PyExc σ Unit := do
  let e ← W.attr "stderr"
  W.setStdout e
  W.print (W.str msg)
  W.print (W.str (usage a))
  raise (W.sysExit 2)

/-- Lib/base64.py:484-485. -/
def onFile (W : MSys σ) (dec : Bool) (file : PStr) : XM PyExc σ Unit := do
  let f ← W.openRb file
  W.enter f
  finallyX (do let o ← outBuffer W; func W dec f o) (W.exit f)

/-- `main()`, Lib/base64.py:463-494. -/
def main (W : MSys σ) : XM PyExc σ Unit := do
  let argv ← W.argv
  match argv with
  | [] => raise W.noArgv0
  | a :: _ =>
    let argv ← W.argv
    match getopt (argv.drop 1) (cs "hdeu") with
    | .error msg => badArgs W a msg
    | .ok (opts, args) =>
      match pick false opts, args with
      | none, _ => W.print (W.str (usage a))
      | some dec, args =>
        if args ≠ [] ∧ args.head? ≠ some [45] then onFile W dec (args.headD [])
        else do
          let b ← stdinBuffer W
          let o ← outBuffer W
          func W dec b o

/-! ### The statement -/

/-- The last of the options `-e`, `-d` and `-u` decides, and without any of them it is `encode`. -/
def Decodes (opts : Opts) : Prop :=
  ∃ pre o post, opts = pre ++ o :: post ∧ (o.1 = cs "-d" ∨ o.1 = cs "-u") ∧ ∀ p ∈ post, p.1 ≠ cs "-e"

theorem pick_h : ∀ (opts : Opts) (dec : Bool), pick dec opts = none ↔ ∃ p ∈ opts, p.1 = cs "-h"
  | [], dec => by simp [pick]
  | (o, a) :: l, dec => by
    unfold pick; dsimp only
    by_cases h : o = cs "-h"
    · simp [h]
    · rw [ite_eq_right h, pick_h l]; simp [h]

theorem pick_some : ∀ (opts : Opts) (dec : Bool), (∀ p ∈ opts, p.1 ≠ cs "-h") →
    ∃ d, pick dec opts = some d ∧ (d = true ↔ Decodes opts ∨ (dec = true ∧ ∀ p ∈ opts, p.1 ≠ cs "-e"))
  | [], dec, _ => ⟨dec, rfl, by simp [Decodes]⟩
  | (o, a) :: l, dec, h => by
    have ho : o ≠ cs "-h" := h (o, a) (List.mem_cons_self ..)
    unfold pick; dsimp only
    rw [ite_eq_right ho]
    generalize hd : (if o = cs "-u" then true else if o = cs "-d" then true else if o = cs "-e" then false else dec) = dec'
    obtain ⟨d, h1, h2⟩ := pick_some l dec' fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine ⟨d, h1, h2.trans ?_⟩
    have key : Decodes ((o, a) :: l) ↔ Decodes l ∨ ((o = cs "-d" ∨ o = cs "-u") ∧ ∀ p ∈ l, p.1 ≠ cs "-e") := by
      constructor
      · rintro ⟨pre, q, post, he, hq, hp⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact .inr ⟨hq, hp⟩
        | cons x pre => simp only [List.cons_append, List.cons.injEq] at he; exact .inl ⟨pre, q, post, he.2, hq, hp⟩
      · rintro (⟨pre, q, post, rfl, hq, hp⟩ | ⟨hq, hp⟩)
        · exact ⟨(o, a) :: pre, q, post, rfl, hq, hp⟩
        · exact ⟨[], (o, a), l, rfl, hq, hp⟩
    rw [key]
    have de : cs "-d" ≠ cs "-e" := by decide
    have ue : cs "-u" ≠ cs "-e" := by decide
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hu : o = cs "-u"
    · subst hu; simp only [ite_true] at hd; subst hd; simp only [true_or, or_true, true_and, ue, ne_eq, not_false_eq_true]; cases dec <;> simp
    · by_cases hdd : o = cs "-d"
      · subst hdd; simp only [hu, ite_false, ite_true] at hd; subst hd; simp only [true_or, or_true, true_and, de, ne_eq, not_false_eq_true]; cases dec <;> simp
      · by_cases hee : o = cs "-e"
        · simp only [hu, hdd, hee, ite_false, ite_true] at hd
          simp only [hee, show cs "-e" ≠ cs "-u" from ue.symm, show cs "-e" ≠ cs "-d" from de.symm, ite_false, ite_true] at hd
          subst hd; simp [hee, de.symm, ue.symm]
        · simp only [hu, hdd, hee, ite_false] at hd; subst hd; simp [hu, hdd, hee]

/-- `R` is the outcome of a wrong command line: both texts go to `sys.stderr`, and the exit code is 2. -/
def BadThen (W : MSys σ) (a msg : PStr) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.attr "stderr" s) R fun e s =>
  Then (W.setStdout e s) R fun _ s =>
  Then (W.print (W.str msg) s) R fun _ s =>
  Then (W.print (W.str (usage a)) s) R fun _ s => R = (.error (W.sysExit 2), s)

/-- With a file: `R1` is the outcome of what is done with it, and it is closed whatever that is. -/
def FileThen (W : MSys σ) (dec : Bool) (file : PStr) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.openRb file s) R fun f s =>
  Then (W.enter f s) R fun _ s =>
  ∃ R1 : Out PyExc σ Unit,
    (Then (W.attr "stdout" s) R1 fun o s =>
     Then (W.get o "buffer" s) R1 fun o s => R1 = func W dec f o s) ∧
    Then (W.exit f R1.2) R fun _ s => R = (R1.1, s)

/-- With standard input: from a terminal it is read to its end first. -/
def StdinThen (W : MSys σ) (dec : Bool) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.attr "stdin" s) R fun i s =>
  Then (W.meth i "isatty" s) R fun t s =>
  Then (W.truth t s) R fun t s =>
  Then (W.attr "stdin" s) R fun i s =>
  Then (W.get i "buffer" s) R fun b s =>
  let go : Val → σ → Prop := fun b s =>
    Then (W.attr "stdout" s) R fun o s =>
    Then (W.get o "buffer" s) R fun o s => R = func W dec b o s
  if t then Then (W.meth b "read" s) R fun d s => Then (W.bytesIO d s) R go else go b s

/-- `R` is the outcome of `main()`: each step follows the one before from the state it left, and an exception of a step is the
outcome. -/
def MainThen (W : MSys σ) (s : σ) (R : Out PyExc σ Unit) : Prop :=
  Then (W.argv s) R fun argv s =>
    (argv = [] → R = (.error W.noArgv0, s)) ∧
    ∀ a rest, argv = a :: rest → Then (W.argv s) R fun argv s =>
      (∀ msg, getopt (argv.drop 1) (cs "hdeu") = .error msg → BadThen W a msg s R) ∧
      ∀ opts args, getopt (argv.drop 1) (cs "hdeu") = .ok (opts, args) →
        ((∃ p ∈ opts, p.1 = cs "-h") → R = W.print (W.str (usage a)) s) ∧
        ((∀ p ∈ opts, p.1 ≠ cs "-h") → ∀ dec : Bool, (dec = true ↔ Decodes opts) →
          (∀ file more, args = file :: more → file ≠ [45] → FileThen W dec file s R) ∧
          (args = [] ∨ args.head? = some [45] → StdinThen W dec s R))

abbrev MainFn := {σ : Type} → MSys σ → XM PyExc σ Unit
def MainIs (f : MainFn) : Prop := ∀ (σ : Type) (W : MSys σ) (s : σ), MainThen W s (f W s)

theorem bad_iff (W : MSys σ) (a msg : PStr) (s : σ) (R : Out PyExc σ Unit) : BadThen W a msg s R ↔ R = badArgs W a msg s := by
  rw [← then_last (badArgs W a msg s) R]
  simp only [BadThen, badArgs, then_bind, then_raise]

theorem out_iff (W : MSys σ) (dec : Bool) (b : Val) (s : σ) (R : Out PyExc σ Unit) :
    (Then (W.attr "stdout" s) R fun o s => Then (W.get o "buffer" s) R fun o s => R = func W dec b o s) ↔
      R = (do let o ← outBuffer W; func W dec b o : XM PyExc σ Unit) s := by
  rw [← then_last ((do let o ← outBuffer W; func W dec b o : XM PyExc σ Unit) s) R]
  simp only [outBuffer, then_bind]
  simp only [then_last]

theorem file_iff (W : MSys σ) (dec : Bool) (file : PStr) (s : σ) (R : Out PyExc σ Unit) :
    FileThen W dec file s R ↔ R = onFile W dec file s := by
  rw [← then_last (onFile W dec file s) R]
  simp only [FileThen, onFile, then_bind]
  refine then_congr fun f s => then_congr fun _ s => ?_
  rw [then_last]
  exact finally_ex fun R1 => out_iff W dec f s R1

theorem stdin_iff (W : MSys σ) (dec : Bool) (s : σ) (R : Out PyExc σ Unit) :
    StdinThen W dec s R ↔ R = (do let b ← stdinBuffer W; let o ← outBuffer W; func W dec b o : XM PyExc σ Unit) s := by
  rw [← then_last ((do let b ← stdinBuffer W; let o ← outBuffer W; func W dec b o : XM PyExc σ Unit) s) R]
  simp only [StdinThen, stdinBuffer, outBuffer, then_bind, then_ite]
  simp only [then_last]
  refine then_congr fun i s => then_congr fun _ s => then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true]

theorem pick_eq {opts : Opts} (h : ∀ p ∈ opts, p.1 ≠ cs "-h") {dec : Bool} (hd : dec = true ↔ Decodes opts) :
    pick false opts = some dec := by
  obtain ⟨d, h1, h2⟩ := pick_some opts false h
  simp only [Bool.false_eq_true, false_and, or_false] at h2
  rw [h1, Bool.eq_iff_iff.2 (h2.trans hd.symm)]

theorem dec_ex (opts : Opts) : ∃ dec : Bool, dec = true ↔ Decodes opts := by
  by_cases h : Decodes opts
  · exact ⟨true, by simp [h]⟩
  · exact ⟨false, by simp [h]⟩

theorem main_iff (W : MSys σ) (s : σ) (R : Out PyExc σ Unit) : MainThen W s R ↔ R = main W s := by
  rw [← then_last (main W s) R]
  unfold MainThen main
  rw [then_bind]
  refine then_congr fun argv s => ?_
  cases argv with
  | nil => simp [then_raise]
  | cons a rest =>
    have e1 : ∀ P : PStr → List PStr → Prop, ((a :: rest = [] → R = (.error W.noArgv0, s)) ∧
        ∀ a' rest', a :: rest = a' :: rest' → P a' rest') ↔ P a rest := by
      intro P
      refine ⟨fun h => h.2 a rest rfl, fun h => ⟨nofun, fun a' rest' e => ?_⟩⟩
      simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact h
    rw [e1 fun a _ => _]
    dsimp only
    rw [then_bind]
    refine then_congr fun argv s => ?_
    cases hg : getopt (argv.drop 1) (cs "hdeu") with
    | error msg =>
      simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true, bad_iff, then_last]
    | ok p =>
      obtain ⟨opts, args⟩ := p
      simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, Prod.mk.injEq, and_imp, bad_iff, file_iff, stdin_iff]
      rw [then_last]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := h opts args rfl rfl
        by_cases hh : ∃ p ∈ opts, p.1 = cs "-h"
        · rw [(pick_h opts false).2 hh]; exact h1 hh
        · have hn : ∀ p ∈ opts, p.1 ≠ cs "-h" := fun p hp e => hh ⟨p, hp, e⟩
          obtain ⟨dec, hd⟩ := dec_ex opts
          obtain ⟨h3, h4⟩ := h2 hn dec hd
          rw [pick_eq hn hd]
          dsimp only
          split
          · rename_i hc
            obtain ⟨file, more, rfl⟩ := List.exists_cons_of_ne_nil hc.1
            exact h3 file more rfl fun e => hc.2 (by rw [e]; rfl)
          · rename_i hc
            refine h4 ?_
            by_cases ha : args = []
            · exact .inl ha
            · exact .inr (Decidable.not_not.1 fun e => hc ⟨ha, e⟩)
      · rintro h opts' args' rfl rfl
        refine ⟨fun hh => ?_, fun hn dec hd => ⟨?_, fun hc => ?_⟩⟩
        · rwa [(pick_h opts false).2 hh] at h
        · rintro file more rfl hf
          rw [pick_eq hn hd] at h
          dsimp only at h
          rwa [ite_eq_left (by simpa using hf)] at h
        · rw [pick_eq hn hd] at h
          dsimp only at h
          rwa [ite_eq_right (by rintro ⟨h1, h2⟩; rcases hc with hc | hc; exact h1 hc; exact h2 hc)] at h

theorem main_is : MainIs @main := fun _ W s => (main_iff W s _).2 rfl
theorem main_unique {f : MainFn} (h : MainIs f) (W : MSys σ) (s : σ) : f W s = main W s := (main_iff W s _).1 (h σ W s)

end PyLean.TextLibs.Base64Main
