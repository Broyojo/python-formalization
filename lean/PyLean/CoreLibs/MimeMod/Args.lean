import PyLean.CoreLibs.Cli.ArgparseLaws
import PyLean.CoreLibs.Cli.Demo

/-!
`_parse_args`, Lib/mimetypes.py:719-737, CPython 3.15.2, and `parse_args` of Lib/argparse.py for a parser whose one positional has `nargs='+'`:
the parts of Cli/Argparse.lean, with the pattern `(-*A[A-]*)` for the positional, which may be missing at a place, and is required.
-/

namespace PyLean.CoreLibs.MimeMod.Cli

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

section
variable {F : Type}

/-- `_match_arguments_partial`, Lib/argparse.py:2558-2573, for a positional with `nargs='+'`: `(-*A[A-]*)`; 0 if it does not match. -/
def matchPlus (l : List (Tok F)) : Nat :=
  if (l.dropWhile (·.2.isD)).head?.any (·.2.isA) then (l.takeWhile fun t => !t.2.isO).length else 0
/-- `consume_positionals`, :2371-2400. Without a match the positional stays for later. -/
def consumePlus (V : Env F) (P : Parser F) (l : List (Tok F)) (st : St F) : Except Stop (Nat × St F) :=
  match P.positional with
  | some a =>
    if st.pos then do
      let n := matchPlus l
      if n = 0 then return (0, st)
      let args := (l.take n).map (·.1)
      let args := if (l.take n).any (·.2.isD) then args.erase [45, 45] else args
      let st ← takeAction V P a args st
      return (n, { st with pos := false })
    else return (0, st)
  | none => return (0, st)
/-- :2404-2446, as `Argparse.loop`. -/
def loopPlus (V : Env F) (P : Parser F) : Nat → List (Tok F) → St F → Option (Except Stop (St F))
  | 0, _, _ => none
  | fuel + 1, l, st =>
    if l.any (·.2.isO) then
      let k := (l.takeWhile fun t => !t.2.isO).length
      match (if k ≠ 0 then consumePlus V P l st else .ok (0, st)) with
      | .error e => some (.error e)
      | .ok (n + 1, st) => loopPlus V P fuel (l.drop (n + 1)) st
      | .ok (0, st) =>
        let st := { st with extras := st.extras ++ (l.take k).map (·.1) }
        match l.drop k with
        | (s, .O ts) :: rest =>
          match consumeOptional V P s ts rest st with
          | .error e => some (.error e)
          | .ok (n, st) => loopPlus V P fuel (rest.drop n) st
        | _ => none
    else some (do
      let (n, st) ← consumePlus V P l st
      return { st with extras := st.extras ++ (l.drop n).map (·.1) })
/-- `parse_args(args)`, :2148-2156 and :2161-2504. The required positional is asked for before the extra arguments. -/
def parsePlus? (V : Env F) (P : Parser F) (args : List PStr) : Option (Except Stop (NS F)) :=
  (loopPlus V P (args.length + 1) (classify V P args) P.start).map fun r => do
    let st ← r
    if st.pos then .error (.error (cs "the following arguments are required: " ++ join (cs ", ") (P.positional.toList.map (·.name))))
    else if st.extras = [] then return st.ns
    else .error (.error (cs "unrecognized arguments: " ++ join [32] st.extras))
def parsePlus (V : Env F) (P : Parser F) (args : List PStr) : Except Stop (NS F) := (parsePlus? V P args).getD (.error (.error []))

theorem loopPlus_total (V : Env F) (P : Parser F) : ∀ (n : Nat) (l : List (Tok F)) (st : St F), l.length < n →
    (loopPlus V P n l st).isSome = true
  | 0, _, _, h => by omega
  | n + 1, l, st, h => by
    unfold loopPlus
    split
    · rename_i hO
      have hl : l ≠ [] := by rintro rfl; simp at hO
      have hpos : 0 < l.length := List.length_pos_iff.2 hl
      dsimp only
      split
      · rfl
      · exact loopPlus_total V P n _ _ (by simp only [List.length_drop]; omega)
      · split
        · rename_i s ts rest hd
          have hr : rest.length < l.length := by
            have := congrArg List.length hd
            simp only [List.length_drop, List.length_cons] at this
            omega
          split
          · rfl
          · exact loopPlus_total V P n _ _ (by simp only [List.length_drop]; omega)
        · rename_i hno
          exfalso
          have key : ∀ m : List (Tok F), m.any (·.2.isO) = true →
              ∃ s ts rest, m.drop (m.takeWhile fun t => !t.2.isO).length = (s, Cls.O ts) :: rest := by
            intro m
            induction m with
            | nil => simp
            | cons t m ih =>
              intro hm
              rcases t with ⟨s, c⟩
              cases c with
              | O ts => exact ⟨s, ts, m, by simp⟩
              | A => simpa using ih (by simpa using hm)
              | D => simpa using ih (by simpa using hm)
          obtain ⟨s, ts, rest, he⟩ := key l hO
          exact hno s ts rest he
    · rfl
theorem parsePlus_total (V : Env F) (P : Parser F) (args : List PStr) : (parsePlus? V P args).isSome = true := by
  unfold parsePlus?
  rw [Option.isSome_map]
  exact loopPlus_total V P _ _ _ (by rw [classify_length]; omega)

/-- The parser, Lib/mimetypes.py:722-735, after the `-h` of `ArgumentParser`. -/
def mimeParser : Parser F where
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help, help := some (cs "show this help message and exit") },
    { opts := [cs "-e", cs "--extension"], dest := "extension", nargs := .zero, kind := .const true, dflt := .bool false, const := .bool true
      help := some (cs "guess extension instead of type") },
    { opts := [cs "-l", cs "--lenient"], dest := "lenient", nargs := .zero, kind := .const true, dflt := .bool false, const := .bool true
      help := some (cs "additionally search for common but non-standard types") },
    { dest := "type", nargs := .plus, help := some (cs "a type to search") }]
end

section
variable {E σ O F α : Type}
/-- `ArgumentParser(...)`, `add_argument` and `parse_args(args)`, as `Argparse.parseArgs`. -/
def runParser (W : CliSys E σ O F) (P : Parser F) (args : Option (List PStr)) : XM E σ (NS F) := do
  W.newParser
  let args ← match args with
    | none => W.argv1
    | some l => pure l
  match parsePlus W.toEnv P args with
  | .ok ns => return ns
  | .error .help => do W.printHelp P; raise (W.sysExit 0)
  | .error (.error msg) => W.error P msg
/-- `_parse_args(args)`, :719-737: the namespace and the help text. -/
def parseArgsM (W : CliSys E σ O F) (args : Option (List PStr)) : XM E σ (NS F × PStr) := do
  let ns ← runParser W mimeParser args
  let help ← W.formatHelp mimeParser
  return (ns, help)
end

/-- The type of `_parse_args`. -/
abbrev ParseArgsFn := {E σ O F : Type} → CliSys E σ O F → Option (List PStr) → XM E σ (NS F × PStr)
/-- The parser is made. The arguments, `sys.argv[1:]` for None, are parsed. For `-h` the help is printed and the exit code is 0; for an error the usage and
the message are printed and it is 2; else the help text is made, and the outcome is the namespace with it. -/
def ParseArgsIs {E σ O F : Type} (W : CliSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ (NS F × PStr)) : Prop :=
  let go (l : List PStr) (s : σ) : Prop :=
    (∀ ns, parsePlus W.toEnv mimeParser l = .ok ns → Then (W.formatHelp mimeParser s) R fun help s => R = (.ok (ns, help), s)) ∧
    (parsePlus W.toEnv mimeParser l = .error .help → Then (W.printHelp mimeParser s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
    (∀ m, parsePlus W.toEnv mimeParser l = .error (.error m) → Then (W.printError mimeParser m s) R fun _ s => R = (.error (W.sysExit 2), s))
  Then (W.newParser s) R fun _ s => (∀ l, args = some l → go l s) ∧ (args = none → Then (W.argv1 s) R go)
theorem parseArgs_iff {E σ O F : Type} (W : CliSys E σ O F) (args : Option (List PStr)) (s : σ) (R : Out E σ (NS F × PStr)) :
    ParseArgsIs W args s R ↔ R = parseArgsM W args s := by
  rw [← then_last (parseArgsM W args s) R]
  have go (l : List PStr) (s : σ) :
      ((∀ ns, parsePlus W.toEnv mimeParser l = .ok ns → Then (W.formatHelp mimeParser s) R fun help s => R = (.ok (ns, help), s)) ∧
      (parsePlus W.toEnv mimeParser l = .error .help → Then (W.printHelp mimeParser s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
      (∀ m, parsePlus W.toEnv mimeParser l = .error (.error m) → Then (W.printError mimeParser m s) R fun _ s => R = (.error (W.sysExit 2), s))) ↔
      Then ((match parsePlus W.toEnv mimeParser l with
        | .ok ns => pure ns
        | .error .help => do W.printHelp mimeParser; raise (W.sysExit 0)
        | .error (.error msg) => W.error mimeParser msg : XM E σ (NS F)) s) R fun ns s =>
          Then (W.formatHelp mimeParser s) R fun help s => R = (.ok (ns, help), s) := by
    cases h : parsePlus W.toEnv mimeParser l with
    | ok ns => simp [then_pure]
    | error e => cases e <;> simp [CliSys.error, then_bind, then_raise]
  cases args with
  | none => simp only [ParseArgsIs, parseArgsM, runParser, then_bind, then_pure, reduceCtorEq, false_implies, implies_true, true_and, true_implies, go]
  | some l => simp only [ParseArgsIs, parseArgsM, runParser, then_bind, then_pure, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, go]

/-! ### What the namespace is -/

def ns {F : Type} (extension lenient : Bool) (types : List PStr) : NS F := [("extension", .bool extension), ("lenient", .bool lenient), ("type", .list types)]
theorem all_A {F : Type} (l : List PStr) (p : Tok F → Bool) (b : Bool) (h : ∀ s, p (s, .A) = b) : (l.map fun s => ((s, .A) : Tok F)).takeWhile p = if b then l.map (·, .A) else [] := by
  induction l with
  | nil => cases b <;> rfl
  | cons s l ih => rw [List.map_cons, List.takeWhile_cons, h, ih]; cases b <;> rfl
/-- What the options before a `--` say. -/
def options : Bool → Bool → List PStr
  | false, false => []
  | true, false => [cs "-e"]
  | false, true => [cs "-l"]
  | true, true => [cs "-e", cs "-l"]
/-- After the options and `--` every argument is a type, whatever it looks like. Without `--` this is so if none begins with a dash, but the dash alone. No
type at all is an error. -/
def NamespaceLaw : Prop := ∀ (F : Type) (V : Env F) (e l : Bool) (t : List PStr),
  (t ≠ [] → parsePlus V mimeParser (options e l ++ [45, 45] :: t) = .ok (ns e l t)) ∧
  (t ≠ [] → (∀ s ∈ t, Plain s) → parsePlus V mimeParser (options e l ++ t) = .ok (ns e l t)) ∧
  parsePlus V mimeParser (options e l) = .error (.error (cs "the following arguments are required: type"))
theorem last_types {F : Type} (V : Env F) (P : Parser F) (a : Act F) (hp : P.positional = some a) (hn : a.nargs = .plus) (ho : a.opts = []) (hm : a.mutex = false) (hk : a.kind = .store)
    (hty : a.ty = .str) (n : Nat) (t : List PStr) (ht : t ≠ []) (st : St F) (h1 : st.pos = true) (h2 : st.extras = []) :
    loopPlus V P (n + 1) (t.map (·, .A)) st = some (.ok { st with ns := st.ns.set a.dest (.list t), seen := a.dest :: st.seen, pos := false }) ∧
    loopPlus V P (n + 1) (([45, 45], .D) :: t.map (·, .A)) st = some (.ok { st with ns := st.ns.set a.dest (.list t), seen := a.dest :: st.seen, pos := false }) := by
  have hA : (t.map fun s => ((s, .A) : Tok F)).any (·.2.isO) = false := by simp
  have hD : (t.map fun s => ((s, .A) : Tok F)).any (·.2.isD) = false := by simp
  have dr : (t.map fun s => ((s, .A) : Tok F)).drop t.length = [] := List.drop_eq_nil_of_le (by simp)
  have w1 := all_A (F := F) t (fun x => !x.2.isO) true fun _ => rfl
  have id' : (t.map fun s => ((s, .A) : Tok F)).map (·.1) = t := by rw [List.map_map]; exact List.map_id t
  have ta : takeAction V P a t st = .ok { st with ns := st.ns.set a.dest (.list t), seen := a.dest :: st.seen } := by
    have : getValues V a t = .ok (.list t) := by
      unfold getValues; rw [hn]; rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact absurd rfl ht
      · rfl
      · rfl
    unfold takeAction
    rw [this, hk, hm]
    simp only [bind, Except.bind, ht, ne_eq, not_false_eq_true, or_true, ite_true, Bool.false_eq_true, ite_false, pure, Except.pure]
  constructor
  · have m : matchPlus (t.map fun s => ((s, .A) : Tok F)) = t.length := by
      unfold matchPlus
      rcases t with _ | ⟨x, t⟩
      · exact absurd rfl ht
      · rw [w1]; simp
    have nz : t.length ≠ 0 := fun h => ht (List.length_eq_zero_iff.1 h)
    unfold loopPlus consumePlus
    simp only [hA, Bool.false_eq_true, ite_false, hp, h1, ite_true, m, nz]
    rw [show (t.map fun s => ((s, .A) : Tok F)).take t.length = t.map (·, .A) from List.take_of_length_le (by simp), hD, id']
    simp only [Bool.false_eq_true, ite_false, bind, Except.bind, ta, pure, Except.pure, dr, List.map_nil, List.append_nil]
  · have m : matchPlus (([45, 45], .D) :: t.map fun s => ((s, .A) : Tok F)) = t.length + 1 := by
      unfold matchPlus
      rw [List.takeWhile_cons, w1]
      rcases t with _ | ⟨x, t⟩
      · exact absurd rfl ht
      · simp only [List.dropWhile_cons, Cls.isD_D, ite_true, List.map_cons, Cls.isD_A, Bool.false_eq_true, ite_false, List.head?_cons, Option.any_some, Cls.isA_A,
          Cls.isO_D, Bool.not_false, List.length_cons, List.length_map]
    unfold loopPlus consumePlus
    simp only [List.any_cons, Cls.isO_D, hA, Bool.or_self, Bool.false_eq_true, ite_false, hp, h1, ite_true, m, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
    rw [List.take_succ_cons, show (t.map fun s => ((s, .A) : Tok F)).take t.length = t.map (·, .A) from List.take_of_length_le (by simp), List.map_cons, id']
    simp only [List.any_cons, Cls.isD_D, Bool.true_or, ite_true, List.erase_cons_head, bind, Except.bind, ta, pure, Except.pure, List.drop_succ_cons, dr, List.map_nil,
      List.append_nil]

/-- `-e` or `-l` before other arguments. -/
theorem opt_e {F : Type} (V : Env F) (n : Nat) (l : List PStr) (ns0 : NS F) (seen : List String) : loopPlus V mimeParser (n + 1) (classify V mimeParser (cs "-e" :: l)) { ns := ns0, seen } =
    loopPlus V mimeParser n (classify V mimeParser l) { ns := ns0.set "extension" (.bool true), seen := "extension" :: seen } := rfl
theorem opt_l {F : Type} (V : Env F) (n : Nat) (l : List PStr) (ns0 : NS F) (seen : List String) : loopPlus V mimeParser (n + 1) (classify V mimeParser (cs "-l" :: l)) { ns := ns0, seen } =
    loopPlus V mimeParser n (classify V mimeParser l) { ns := ns0.set "lenient" (.bool true), seen := "lenient" :: seen } := rfl
/-- The state after the options. -/
theorem after_options {F : Type} (V : Env F) (e l : Bool) (n : Nat) (t : List PStr) : ∃ seen, loopPlus V mimeParser ((options e l ++ t).length + 1 + n) (classify V mimeParser (options e l ++ t)) mimeParser.start =
    loopPlus V mimeParser (t.length + 1 + n) (classify V mimeParser t) { ns := ns e l [] |>.map fun p => if p.1 = "type" then (p.1, .none) else p, seen } := by
  have s : ∀ m : Nat, ∀ x : PStr, (x :: t).length + 1 + m = (t.length + 1 + m) + 1 := fun m x => by rw [List.length_cons]; omega
  cases e <;> cases l
  · exact ⟨[], rfl⟩
  · refine ⟨["lenient"], ?_⟩
    show loopPlus V mimeParser ((cs "-l" :: t).length + 1 + n) (classify V mimeParser (cs "-l" :: t)) _ = _
    rw [s]; exact opt_l V _ t _ _
  · refine ⟨["extension"], ?_⟩
    show loopPlus V mimeParser ((cs "-e" :: t).length + 1 + n) (classify V mimeParser (cs "-e" :: t)) _ = _
    rw [s]; exact opt_e V _ t _ _
  · refine ⟨["lenient", "extension"], ?_⟩
    show loopPlus V mimeParser ((cs "-e" :: cs "-l" :: t).length + 1 + n) (classify V mimeParser (cs "-e" :: cs "-l" :: t)) _ = _
    rw [show (cs "-e" :: cs "-l" :: t).length + 1 + n = (t.length + 1 + n) + 1 + 1 by simp only [List.length_cons]; omega]
    exact (opt_e V _ (cs "-l" :: t) _ _).trans (opt_l V _ t _ _)
theorem namespaceLaw_proven : NamespaceLaw := by
  intro F V e l t
  have run (l' : List PStr) (g : List String → St F)
      (h : ∀ seen, loopPlus V mimeParser (l'.length + 1) (classify V mimeParser l') { ns := ns e l [] |>.map fun p => if p.1 = "type" then (p.1, .none) else p, seen } = some (.ok (g seen))) :
      ∃ seen, loopPlus V mimeParser ((options e l ++ l').length + 1) (classify V mimeParser (options e l ++ l')) mimeParser.start = some (.ok (g seen)) := by
    obtain ⟨seen, h1⟩ := after_options V e l 0 l'
    exact ⟨seen, h1.trans (h seen)⟩
  have ty : (mimeParser : Parser F).positional = some { dest := "type", nargs := .plus, help := some (cs "a type to search") } := rfl
  have final (l' : List PStr) (h : ∀ seen, loopPlus V mimeParser (l'.length + 1) (classify V mimeParser l') { ns := ns e l [] |>.map fun p => if p.1 = "type" then (p.1, .none) else p, seen } =
      some (.ok { ns := ns e l t, seen := "type" :: seen, pos := false })) : parsePlus V mimeParser (options e l ++ l') = .ok (ns e l t) := by
    obtain ⟨seen, h1⟩ := run l' _ h
    unfold parsePlus parsePlus?
    rw [h1]; rfl
  refine ⟨fun ht => final _ fun seen => ?_, fun ht hp => final _ fun seen => ?_, ?_⟩
  · rw [show classify V (mimeParser : Parser F) ([45, 45] :: t) = ([45, 45], .D) :: t.map (·, .A) from rfl]
    exact (last_types V mimeParser _ ty rfl rfl rfl rfl rfl (t.length + 1) t ht _ rfl rfl).2
  · rw [classify_plain V mimeParser rfl t hp]
    exact (last_types V mimeParser _ ty rfl rfl rfl rfl rfl t.length t ht _ rfl rfl).1
  · obtain ⟨seen, h1⟩ := run [] (fun seen => { ns := ns e l [] |>.map fun p => if p.1 = "type" then (p.1, .none) else p, seen }) fun seen => rfl
    rw [List.append_nil] at h1
    unfold parsePlus parsePlus?
    rw [h1]
    exact congrArg (fun m => Except.error (Stop.error m)) (by decide +kernel : cs "the following arguments are required: " ++ join (cs ", ") [cs "type"] = cs "the following arguments are required: type")

/-! ### Wrong functions -/

def IsParseArgs (f : ParseArgsFn) : Prop := ∀ (E σ O F : Type) (W : CliSys E σ O F) args s R, ParseArgsIs W args s R ↔ R = f W args s
def withParser (P : {F : Type} → Parser F) : ParseArgsFn := fun W args => do
  let r ← runParser W P args
  let help ← W.formatHelp P
  return (r, help)
/-- The parser with the action of `dest` changed. -/
def change (d : String) (f : {F : Type} → Act F → Act F) {F : Type} : Parser F := { acts := (mimeParser : Parser F).acts.map fun a => if a.dest = d then f a else a }
def swap {F : Type} (a : Act F) : Act F := { a with dest := if a.dest = "extension" then "lenient" else "extension" }
/-- `-e` sets `lenient` and `-l` `extension`. -/
def exchanged : ParseArgsFn := withParser { acts := (mimeParser.acts).map fun a => if a.dest = "extension" ∨ a.dest = "lenient" then swap a else a }
/-- `lenient` is on from the start and `-l` turns it off. -/
def strictFlag : ParseArgsFn := withParser (change "lenient" fun a => { a with dflt := .bool true, kind := .const false })
/-- `nargs='*'`: no type at all is right. -/
def noneIsRight : ParseArgsFn := fun W args => do
  W.newParser
  let l ← match args with
    | none => W.argv1
    | some l => pure l
  match parse W.toEnv (change "type" fun a => { a with nargs := .star }) l with
  | .ok r => do let help ← W.formatHelp mimeParser; return (r, help)
  | .error .help => do W.printHelp mimeParser; raise (W.sysExit 0)
  | .error (.error msg) => W.error mimeParser msg
/-- The help text is made first. -/
def helpFirst : ParseArgsFn := fun W args => do
  let help ← W.formatHelp mimeParser
  let r ← runParser W mimeParser args
  return (r, help)
/-- `args or sys.argv[1:]`. -/
def emptyIsArgv : ParseArgsFn := fun W args => parseArgsM W (if args = some [] then none else args)
/-- The result on `args`, with `-e t` in `sys.argv`. -/
def run (f : ParseArgsFn) (args : List String) : Out Int Demo.Log (NS Nat × PStr) := f (Demo.cli [cs "mimetypes", cs "-e", cs "t"]) (some (args.map cs)) []
theorem not_args {f : ParseArgsFn} (args : List String) (h : run f args ≠ run @parseArgsM args) : ¬ IsParseArgs f := fun hf =>
  h ((parseArgs_iff _ _ _ _).1 ((hf _ _ _ _ _ _ _ _).2 rfl))
def ParseArgsRow : Prop := IsParseArgs @parseArgsM ∧ ¬ IsParseArgs @exchanged ∧ ¬ IsParseArgs @strictFlag ∧ ¬ IsParseArgs @noneIsRight ∧ ¬ IsParseArgs @helpFirst ∧
  ¬ IsParseArgs @emptyIsArgv
theorem parseArgsRow_proven : ParseArgsRow :=
  ⟨fun _ _ _ _ W args s R => parseArgs_iff W args s R, not_args ["-e", "a"] (by decide +kernel), not_args ["a"] (by decide +kernel), not_args [] (by decide +kernel),
    not_args [] (by decide +kernel), not_args [] (by decide +kernel)⟩
end PyLean.CoreLibs.MimeMod.Cli
