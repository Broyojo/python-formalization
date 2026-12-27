import PyLean.CoreLibs.ArgMod.Opt
import PyLean.CoreLibs.ArgMod.Vals

/-!
`_parse_known_args`, :2199-2504, CPython 3.15.2.

Which arguments an action gets depends on the arguments, their letters and the parser alone, and not on what the actions do. So the loop is in two parts:
`plan` gives the pieces in their order, and maybe an error at the end; `execute` takes the actions piece by piece, so that an exception of one ends it there, and
the error of the plan comes after the actions before it.
-/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

/-- A call of `take_action`: the option string is None for a positional. -/
structure Take (U : Type) where
  act : Act U
  args : List PStr
  os : Option PStr
/-- What happens to the next arguments. `opt`: an option string `w` with the arguments `used` after it: the actions, and what goes to the extras as an unknown
option. `pos`: a positional with the arguments `used`. `loose`: arguments for the extras. -/
inductive Piece (U : Type) where
  | opt (w : PStr) (used : List (Tok U)) (takes : List (Take U)) (extra : Option PStr)
  | pos (used : List (Tok U)) (take : Take U)
  | loose (used : List (Tok U))
/-- An error that `plan` ends in: `ArgumentError(action, msg)`, `ArgumentError(None, msg)`, or another exception. -/
inductive Bad (U : Type) where
  | act (a : Act U) (msg : PStr)
  | none (msg : PStr)
  | exc (e : Exc U)
abbrev Plan (U : Type) := List (Piece U) × Option (Bad U)

section
variable {ω U : Type} (W : World ω U) (P : Parser U)

/-! ### `consume_optional`, :2267-2364 -/

structure Chain (U : Type) where
  takes : List (Take U)
  extra : Option PStr := none
  used : Nat := 0
def ignored (a : Act U) (e : PStr) : Bad U := .act a (cs "ignored explicit argument " ++ repr e)
/-- :2346-2353: no explicit argument; the arguments after the option are matched. -/
def chainEnd (l : List (Tok U)) (acc : List (Take U)) (a : Act U) (os : PStr) : Except (Bad U) (Chain U) :=
  match matchArgument a (letters l) with
  | none => .error (.act a (nargsError a.nargs))
  | some n => .ok ⟨acc ++ [⟨a, words (l.take n), some os⟩], none, n⟩
/-- The `while True`, :2284-2353, with the explicit argument `e`: `-xyz` is `-x -y -z` as long as the options take none. -/
def chain (l : List (Tok U)) (acc : List (Take U)) (a : Act U) (os : PStr) (sep : Bool) (e : PStr) : Except (Bad U) (Chain U) :=
  match matchArgument a [.A] with
  | none => .error (.act a (nargsError a.nargs))
  | some n =>
    if n = 0 then match os with
      | o0 :: o1 :: _ =>
        if o1 ∈ P.chars then .error (ignored a e)
        else match e with
          | [] => .error (ignored a e)
          | c :: e' =>
            if sep ∨ c ∈ P.chars then .error (ignored a (c :: e'))
            else
              let acc := acc ++ [⟨a, [], some os⟩]
              match P.optMap.lookup [o0, c] with
              | none => .ok ⟨acc, some (o0 :: c :: e'), 0⟩
              | some b => match e' with
                | [] => chainEnd l acc b [o0, c]
                | d :: e'' => if d = 61 then chain l acc b [o0, c] true e'' else chain l acc b [o0, c] false (d :: e'')
      | _ => .error (.exc (.py "IndexError" (cs "string index out of range")))
    else if n = 1 then .ok ⟨acc ++ [⟨a, [e], some os⟩], none, 0⟩
    else .error (ignored a e)
termination_by e.length

/-- `consume_optional` for the option `w` with the interpretations `ts` before the arguments `l`: the piece and how many of `l` it takes. -/
def planOptional (w : PStr) (ts : List (Tup U)) (l : List (Tok U)) : Except (Bad U) (Piece U × Nat) :=
  match ts with
  | [⟨none, _, _, _⟩] => .ok (.opt w [] [] (some w), 0)
  | [⟨some a, os, sep, ex⟩] =>
    match (match ex with
      | none => chainEnd l [] a os
      | some e => chain P l [] a os (decide (sep = some [61])) e) with
    | .error e => .error e
    | .ok c => .ok (.opt w (l.take c.used) c.takes c.extra, c.used)
  | ts => .error (.none (cs "ambiguous option: " ++ w ++ cs " could match " ++ join (cs ", ") (ts.map (·.os))))

/-! ### `consume_positionals`, :2371-2400 -/

/-- :2380-2388: the first `--` goes, unless `nargs` is REMAINDER; for a PARSER only if it is in front. -/
def dropDashes (n : NArgs) (used : List (Tok U)) : List PStr :=
  if n = .parser then (if (letters used).head? = some .D then (words used).erase [45, 45] else words used)
  else if n = .rem then words used
  else if .D ∈ letters used then (words used).erase [45, 45] else words used
/-- The positionals `acts` with the numbers `ns` of arguments; what is left of the arguments. -/
def deal : List (Act U) → List Nat → List (Tok U) → List (Piece U) × List (Tok U)
  | a :: acts, n :: ns, l =>
    let r := deal acts ns (l.drop n)
    (.pos (l.take n) ⟨a, dropDashes a.nargs (l.take n), none⟩ :: r.1, r.2)
  | _, _, l => ([], l)
/-- The pieces, what is left of the arguments, and the positionals that are left. -/
def planPositionals (acts : List (Act U)) (l : List (Tok U)) : List (Piece U) × List (Tok U) × List (Act U) :=
  let ns := matchPartial acts (letters l) acts.length
  let r := deal acts ns l
  (r.1, r.2, acts.drop ns.length)

/-! ### The loop, :2402-2470 -/

def before (p : List (Piece U)) (r : Plan U) : Plan U := (p ++ r.1, r.2)
/-- :2412-2446 and :2449-2453 on the arguments that are left. `fuel` bounds the passes; `plan_total` says that it is never used up. -/
def loop (intermixed : Bool) : Nat → List (Act U) → List (Tok U) → Plan U
  | 0, _, _ => ([], some (.exc (.py "~fuel" [])))
  | fuel + 1, acts, l =>
    match l.dropWhile fun t => decide (t.l ≠ .O) with
    | [] =>
      if intermixed then ([.loose l], none)
      else
        let r := planPositionals acts l
        (r.1 ++ [.loose r.2.1], none)
    | t :: rest =>
      let front := l.takeWhile fun t => decide (t.l ≠ .O)
      let r := planPositionals acts l
      if ¬ intermixed ∧ front ≠ [] ∧ r.2.1.length < l.length then before r.1 (loop intermixed fuel r.2.2 r.2.1)
      else
        let acts := if ¬ intermixed ∧ front ≠ [] then r.2.2 else acts
        let ps := (if ¬ intermixed ∧ front ≠ [] then r.1 else []) ++ (if front ≠ [] then [.loose front] else [])
        match planOptional P t.str t.tups rest with
        | .error e => (ps, some e)
        | .ok (p, n) => before (ps ++ [p]) (loop intermixed fuel acts (rest.drop n))
def positionals : List (Act U) := P.acts.filter fun a => decide (a.opts = [])

/-- The extras, in the order in which they are found. -/
def extras : List (Piece U) → List PStr
  | [] => []
  | .opt _ _ _ e :: l => e.toList ++ extras l
  | .pos _ _ :: l => extras l
  | .loose u :: l => words u ++ extras l
/-- The arguments that were left between the options. -/
def looseOf : List (Piece U) → List (Tok U)
  | [] => []
  | .loose u :: l => u ++ looseOf l
  | _ :: l => looseOf l
/-- :2457-2470: the first `n` of the loose ones are gone. -/
def extrasMixed : List (Piece U) → Nat → List PStr
  | [], _ => []
  | .opt _ _ _ e :: l, n => e.toList ++ extrasMixed l n
  | .pos _ _ :: l, n => extrasMixed l n
  | .loose u :: l, n => words (u.drop n) ++ extrasMixed l (n - u.length)
/-- The whole plan with the extras. With `intermixed` the positionals take their arguments from the loose ones, after all options. -/
def plan (intermixed : Bool) (l : List (Tok U)) : Plan U × List PStr :=
  let r := loop P intermixed (l.length + 1) (positionals P) l
  if intermixed ∧ r.2.isNone then
    let q := planPositionals (positionals P) (looseOf r.1)
    ((r.1 ++ q.1, none), extrasMixed r.1 ((looseOf r.1).length - q.2.1.length))
  else (r, extras r.1)

/-! ### `take_action`, :2247-2264, and the end -/

/-- `seen_actions`, `seen_non_default_actions` and `warned`. -/
structure Seen where
  all : List Nat := []
  nonDefault : List Nat := []
  warned : List PStr := []
/-- `action_conflicts[a]`, :2204-2213. -/
def conflicts (a : Act U) : List (Act U) :=
  P.mutex.flatMap fun g => if g.acts.any (·.id = a.id) then g.acts.filter fun b => decide (b.id ≠ a.id) else []
def bad {α : Type} : Bad U → M ω U α
  | .act a m => argError W a m
  | .none m => raise (.arg none m)
  | .exc e => raise e
def takeAction [DecidableEq U] (sub : Sub ω U) (t : Take U) (r : Seen) : M ω U Seen := do
  let r := { r with all := t.act.id :: r.all }
  let v ← getValues W P t.act t.args
  let r ← (if t.act.opts ≠ [] ∨ t.args ≠ [] then
      let r := { r with nonDefault := t.act.id :: r.nonDefault }
      match (conflicts P t.act).find? fun c => decide (c.id ∈ r.nonDefault) with
      | some c => do
        let n ← actionName W c
        argError W t.act (cs "not allowed with argument " ++ nameText n)
      | none => pure r
    else pure r)
  match v with
  | .str s => if s = SUPPRESS then pure () else callAction W P sub t.act v t.os
  | v => callAction W P sub t.act v t.os
  pure r
/-- :2358-2362 and :2390-2393: the warning of a deprecated action, once for each option string or name, and the action. -/
def takeOne [DecidableEq U] (sub : Sub ω U) (r : Seen) (t : Take U) : M ω U Seen := do
  let name := t.os.getD t.act.dest
  let what := if t.os.isSome then cs "option '" else cs "argument '"
  if (t.os.isSome ∨ t.args ≠ []) ∧ t.act.deprecated ∧ name ∉ r.warned then
    run (W.warning P.id (what ++ name ++ cs "' is deprecated"))
    takeAction W P sub t { r with warned := name :: r.warned }
  else takeAction W P sub t r
def takesOf : List (Piece U) → List (Take U)
  | [] => []
  | .opt _ _ ts _ :: l => ts ++ takesOf l
  | .pos _ t :: l => t :: takesOf l
  | .loose _ :: l => takesOf l
/-- `', '.join(names)`: a None among them is a TypeError. -/
def joinNames (sep : PStr) (l : List (Option PStr)) : M ω U PStr :=
  match l.findIdx? (·.isNone) with
  | some i => err "TypeError" ("sequence item " ++ toString i ++ ": expected str instance, NoneType found")
  | none => pure (join sep (l.map fun o => o.getD []))
/-- :2472-2489: the names of the required actions that were not seen; the others get their default converted, if it is a str and still there. -/
def defaults [DecidableEq U] (r : Seen) : List (Act U) → M ω U (List (Option PStr))
  | [] => pure []
  | a :: l =>
    if a.id ∈ r.all then defaults r l
    else if a.required then do
      let n ← actionName W a
      let ns ← defaults r l
      pure (n :: ns)
    else do
      let s ← peek
      match a.dflt, s.ns.lookup a.dest with
      | .str d, some v =>
        if W.same (.str d) v then do
          let v ← getValue W P a d
          setAttr a.dest v
        else pure ()
      | _, _ => pure ()
      defaults r l
/-- :2491-2493. -/
def requireAll [DecidableEq U] (r : Seen) : M ω U Unit := do
  let ns ← defaults W P r P.acts
  if ns = [] then pure ()
  else
    let t ← joinNames (cs ", ") ns
    raise (.arg none (cs "the following arguments are required: " ++ t))
/-- :2496-2501. -/
def requireGroups (r : Seen) : List (Group U) → M ω U Unit
  | [] => pure ()
  | g :: gs =>
    if g.required ∧ ∀ a ∈ g.acts, a.id ∉ r.nonDefault then do
      let ns ← mapX (actionName W) (g.acts.filter fun a => decide (a.help ≠ some SUPPRESS))
      let t ← joinNames (cs " ") ns
      raise (.arg none (cs "one of the arguments " ++ t ++ cs " is required"))
    else requireGroups r gs
def execute [DecidableEq U] (sub : Sub ω U) (p : Plan U) : M ω U Seen := do
  let r ← foldX (takeOne W P sub) {} (takesOf p.1)
  match p.2 with
  | some e => bad W e
  | none => pure r

/-! ### Files, :2506-2531 -/

/-- `_read_args_from_files`, :2506-2531, with `more` for the call of itself. -/
def readWith (chars : PStr) (more : List PStr → M ω U (List PStr)) : List PStr → M ω U (List PStr)
  | [] => pure []
  | s :: l => do
    match s with
    | [] => do
      let r ← readWith chars more l
      pure ([] :: r)
    | c :: name =>
      if c ∉ chars then do
        let r ← readWith chars more l
        pure ((c :: name) :: r)
      else
        let mine ← tryX (do
            let lines ← run (W.openLines name)
            finallyX (do
              let l ← mapX (fun s => run (W.convert P.id s)) lines
              more l.flatten) (run (W.close name)))
          fun e => if isExc W e "OSError" then some (raise (.arg none (W.excText e))) else none
        let r ← readWith chars more l
        pure (mine ++ r)
/-- `depth` bounds the files in files; when it is used up the model says RecursionError, as Python does somewhere. -/
def readFiles (chars : PStr) : Nat → List PStr → M ω U (List PStr)
  | _, [] => pure []
  | 0, _ :: _ => err "RecursionError" "~"
  | d + 1, l => readWith W P chars (readFiles chars d) l

/-! ### The methods -/

/-- `_parse_known_args`, :2199-2504. -/
def parseInner [DecidableEq U] (sub : Sub ω U) (depth : Nat) (intermixed : Bool) (args : List PStr) : M ω U (List PStr) := do
  let args ← match P.fromfile with
    | none => pure args
    | some c => readFiles W P c depth args
  match classify W P args with
  | .error e => raise e
  | .ok l =>
    let (p, extras) := plan P intermixed l
    let r ← execute W P sub p
    requireAll W P r
    requireGroups W r P.mutex
    pure extras
/-- :2173-2183: the defaults of the actions, then those of the parser, where the namespace has none. -/
def startNs (ns : NS U) : NS U :=
  let ns := P.acts.foldl (fun ns a =>
    if a.dest ≠ SUPPRESS ∧ (ns.lookup a.dest).isNone then match a.dflt with
      | .str s => if s = SUPPRESS then ns else put a.dest a.dflt ns
      | _ => put a.dest a.dflt ns
    else ns) ns
  P.defaults.foldl (fun ns p => if (ns.lookup p.1).isNone then put p.1 p.2 ns else ns) ns
/-- `_parse_known_args2`, :2161-2197, for the namespace in the state. If `error` comes back, the arguments are the extras. -/
def parseKnown2 [DecidableEq U] (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (intermixed : Bool) : M ω U (List PStr) := do
  let args ← match args with
    | none => run W.argv
    | some l => pure l
  change fun s => { s with ns := startNs P s.ns }
  let inner := parseInner W P sub depth intermixed args
  let extras ← if P.exitOnError then tryX inner fun e => match e with
      | .arg n m => some (do
        run (W.error P.id (argText n m))
        pure args)
      | _ => none
    else inner
  let s ← peek
  match s.unrec with
  | some l => do
    change fun s => { s with unrec := none }
    pure (extras ++ l)
  | none => pure extras
/-- `parse_known_args`, :2158-2159. -/
def parseKnown [DecidableEq U] (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) : M ω U (List PStr) := parseKnown2 W P sub depth args false
/-- `parse_known_intermixed_args`, :2721-2737. -/
def parseKnownIntermixed [DecidableEq U] (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) : M ω U (List PStr) :=
  match (positionals P).find? fun a => decide (a.nargs = .parser ∨ a.nargs = .rem) with
  | some a => err "TypeError" ("parse_intermixed_args: positional arg with nargs=" ++ if a.nargs = .rem then "..." else "A...")
  | none => parseKnown2 W P sub depth args true
/-- `parse_args`, :2148-2156, and `parse_intermixed_args`, :2711-2719: what comes after the call of the other method. -/
def noExtras (extras : List PStr) : M ω U Unit :=
  if extras = [] then pure ()
  else
    let msg := cs "unrecognized arguments: " ++ join [32] extras
    if P.exitOnError then run (W.error P.id msg) else raise (.arg none msg)
def parseArgs [DecidableEq U] (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) : M ω U Unit := do
  let e ← parseKnown W P sub depth args
  noExtras W P e
def parseIntermixed [DecidableEq U] (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) : M ω U Unit := do
  let e ← parseKnownIntermixed W P sub depth args
  noExtras W P e
end

/-- The subparsers: `parsers n` is the parser with the number `n`, and `level` bounds how deep they are inside each other. -/
def subs {ω U : Type} [DecidableEq U] (W : World ω U) (parsers : Nat → Parser U) (depth : Nat) : Nat → Sub ω U
  | 0, _, _ => fun w => (.error (.py "RecursionError" (cs "~")), w)
  | level + 1, n, args => fun w =>
    let r := parseKnown W (parsers n) (subs W parsers depth level) depth (some args) { ext := w }
    (r.1.map fun e => (r.2.ns, e), r.2.ext)
end PyLean.CoreLibs.ArgMod
