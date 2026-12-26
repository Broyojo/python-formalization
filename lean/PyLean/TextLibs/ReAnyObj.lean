import PyLean.JsonMod.AnyProg
import PyLean.TextLibs.ReParse

/-!
`Scanner.__init__` and `Scanner.scan` (Lib/re/__init__.py:394-433) and `PatternError.__init__` (Lib/re/_constants.py:37-53) of
CPython 3.15.2 over arbitrary objects: the lexicon, the phrases, the flags, the actions, the matches, the pattern and the
position are any objects, and every operation on one can raise, change anything and answer differently the next time
(JsonMod/AnyProg.lean).

`_parser.parse` and `_compiler.compile` are operations too. A parsed phrase is of any type `P`, and what `__init__` reads of
it is its number of groups and its width. An action that changes `self.lexicon` or scans again is inside: it is a call, which
may change the state, and `self.lexicon` is read again for each match.

Limits: the recursion limit, `MemoryError` and `__context__`.
-/

namespace PyLean.TextLibs.ReAny

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O P α β : Type}

/-! ### `PatternError.__init__` -/

structure PeWorld (σ O : Type) extends OWorld σ O where
  /-- `super().__init__(msg)`: the next class after `PatternError` in the MRO of `self`. -/
  superInit : O → O → JM σ O Unit

/-- `PatternError.__init__(self, msg, pattern=None, pos=None)`. -/
def peInitP (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit := do
  W.setattr self "msg" msg
  W.setattr self "pattern" pattern
  W.setattr self "pos" pos
  if W.isNone pattern = false ∧ W.isNone pos = false then
    let m ← W.text msg
    let p ← W.decimal 2 pos
    let text := m ++ cs " at position " ++ p
    let isStr ← W.isinst pattern "str"
    let nl := if isStr then W.str [10] else W.bytes [10]
    let n ← W.op (.meth "count") [pattern, nl, W.int 0, pos]
    let n ← W.op .add [n, W.int 1]
    W.setattr self "lineno" n
    let r ← W.op (.meth "rfind") [pattern, nl, W.int 0, pos]
    let c ← W.op .sub [pos, r]
    W.setattr self "colno" c
    let h ← W.op .contains [pattern, nl]
    if ← W.truth h then
      let l ← W.getattr self "lineno"
      let c ← W.getattr self "colno"
      let l ← W.decimal 2 l
      let c ← W.decimal 3 c
      W.superInit self (W.str (text ++ cs " (line " ++ l ++ cs ", column " ++ c ++ cs ")"))
    else W.superInit self (W.str text)
  else
    W.setattr self "lineno" W.none
    W.setattr self "colno" W.none
    W.superInit self msg

/-- The outcome `R` of `PatternError.__init__`: `msg`, `pattern` and `pos` are stored as they came, in this order. Without a
pattern or without a position, `lineno` and then `colno` are `None` and the text is `msg` itself. With both, the text starts with
`msg at position pos`; `lineno` is `pattern.count(newline, 0, pos) + 1` and `colno` is `pos - pattern.rfind(newline, 0, pos)`,
the newline being a `str` when the pattern is one and `bytes` for anything else; and when the newline is in the pattern, the
whole of it, ` (line lineno, column colno)` follows, from the two attributes read back. `super().__init__` gets the text last.
An exception of any step goes out, and what was stored before it stays. -/
def PeSteps (W : PeWorld σ O) (self msg pattern pos : O) (s : σ) (R : Out σ O Unit) : Prop :=
  let finish (text : O) (s : σ) : Prop := R = W.superInit self text s
  Then (W.setattr self "msg" msg s) R fun _ s => Then (W.setattr self "pattern" pattern s) R fun _ s =>
  Then (W.setattr self "pos" pos s) R fun _ s =>
  if W.isNone pattern = false ∧ W.isNone pos = false then
    Then (W.text msg s) R fun m s => Then (W.decimal 2 pos s) R fun p s =>
    let text := m ++ cs " at position " ++ p
    Then (W.isinst pattern "str" s) R fun isStr s =>
    let nl := if isStr then W.str (cs "\n") else W.bytes (cs "\n")
    Then (W.op (.meth "count") [pattern, nl, W.int 0, pos] s) R fun n s =>
    Then (W.op .add [n, W.int 1] s) R fun lineno s => Then (W.setattr self "lineno" lineno s) R fun _ s =>
    Then (W.op (.meth "rfind") [pattern, nl, W.int 0, pos] s) R fun r s =>
    Then (W.op .sub [pos, r] s) R fun colno s => Then (W.setattr self "colno" colno s) R fun _ s =>
    Then (W.op .contains [pattern, nl] s) R fun h s => Then (W.truth h s) R fun h s =>
    if h then
      Then (W.getattr self "lineno" s) R fun l s => Then (W.getattr self "colno" s) R fun c s =>
      Then (W.decimal 2 l s) R fun l s => Then (W.decimal 3 c s) R fun c s =>
      finish (W.str (text ++ cs " (line " ++ l ++ cs ", column " ++ c ++ cs ")")) s
    else finish (W.str text) s
  else
    Then (W.setattr self "lineno" W.none s) R fun _ s => Then (W.setattr self "colno" W.none s) R fun _ s => finish msg s

/-- `f` is `PatternError.__init__`. -/
def PeInitIs (f : {σ O : Type} → PeWorld σ O → O → O → O → O → JM σ O Unit) : Prop :=
  ∀ (σ O : Type) (W : PeWorld σ O) (self msg pattern pos : O) (s : σ), PeSteps W self msg pattern pos s (f W self msg pattern pos s)

theorem nl_eq : cs "\n" = [10] := rfl

theorem pe_iff (W : PeWorld σ O) (self msg pattern pos : O) (s : σ) (R : Out σ O Unit) :
    PeSteps W self msg pattern pos s R ↔ R = peInitP W self msg pattern pos s := by
  rw [← then_last (peInitP W self msg pattern pos s) R]
  simp only [peInitP, PeSteps, nl_eq, then_bind, then_ite, then_pure]
  simp only [then_last]

theorem peInit_unique {f : {σ O : Type} → PeWorld σ O → O → O → O → O → JM σ O Unit} (h : PeInitIs f) (W : PeWorld σ O)
    (self msg pattern pos : O) (s : σ) : f W self msg pattern pos s = peInitP W self msg pattern pos s :=
  (pe_iff W self msg pattern pos s _).1 (h σ O W self msg pattern pos s)

theorem peInit_is : PeInitIs peInitP := fun _ _ W self msg pattern pos s => (pe_iff W self msg pattern pos s _).2 rfl

/-! ### `Scanner.__init__` -/

/-- What `_compiler.compile` gets: the state `s` with its flags and the widths of its groups after group 0, and the `BRANCH`
over one `SUBPATTERN` for each phrase, with the number of its group and the parsed phrase. -/
structure Combined (O P : Type) where
  flags : O
  widths : List (Nat × Nat)
  alts : List (Nat × P)

structure ReWorld (σ O P : Type) extends OWorld σ O where
  /-- `_parser.parse(phrase, flags)`. -/
  parse : O → O → JM σ O P
  /-- `sub_pattern.state.groups`, the whole match included, and `sub_pattern.getwidth()`. -/
  groups : P → Nat
  width : P → Nat × Nat
  /-- `_compiler.compile(p)`. -/
  compile : Combined O P → JM σ O O

/-- A pass of the loop over the lexicon, Lib/re/__init__.py:403-411. -/
def phrasePass (W : ReWorld σ O P) (flags it : O) (ps : List (Nat × P)) : JM σ O (List (Nat × P) ⊕ List (Nat × P)) := do
  match ← W.next it with
  | none => return .inr ps
  | some x =>
    let (phrase, _) ← W.unpack2 x
    let sub ← W.parse phrase flags
    if W.groups sub ≠ 1 then raise (.py (.valueError "Cannot use capturing groups in re.Scanner")) else
    -- `s.opengroup()`: the state has group 0 and one for each phrase
    let gid := ps.length + 1
    if gid + 1 > Re.MAXGROUPS then raise (.py (.named "PatternError" "too many groups")) else
    return .inl (ps ++ [(gid, sub)])

/-- `Scanner.__init__(self, lexicon, flags)`, Lib/re/__init__.py:395-413. -/
def scannerInitP (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit := do
  let flags ← if ← W.isinst flags "RegexFlag" then W.getattr flags "value" else pure flags
  W.setattr self "lexicon" lexicon
  let it ← W.op .iter [lexicon]
  let ps ← whileX (phrasePass W flags it) n []
  let c ← W.compile { flags, widths := ps.map fun p => W.width p.2, alts := ps }
  W.setattr self "scanner" c

/-- The groups of the phrases: 1, 2, 3, ... -/
def numbered (subs : List P) : List (Nat × P) := subs.zipIdx.map fun (sub, i) => (i + 1, sub)

/-- The outcome `R` of `Scanner.__init__`. A `RegexFlag` is replaced by its `value`. `self.lexicon` is the lexicon as it came,
stored before anything of it is looked at. Then for each item in turn: it must unpack into two, the first is parsed with these flags, and
a phrase with a group of its own is the `ValueError`. Nothing is asked of the action. After the last item the compiler gets the flags, and the phrases as the
alternatives of one `BRANCH`, in their order, the `i`th in group `i`. What it gives is stored as `self.scanner`. An exception
of any step goes out. `n` bounds the passes: an iterator need not end. -/
def InitSteps (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) (s : σ) (R : Out σ O Unit) : Prop :=
  let rest (flags : O) (s : σ) : Prop :=
    Then (W.setattr self "lexicon" lexicon s) R fun _ s => Then (W.op .iter [lexicon] s) R fun it s =>
    LoopThen (fun (subs : List P) s again (done : List (Nat × P) → σ → Prop) =>
      Then (W.next it s) R fun x s =>
      match x with
      | none => done (numbered subs) s
      | some x => Then (W.unpack2 x s) R fun a s => Then (W.parse a.1 flags s) R fun sub s =>
        if W.groups sub ≠ 1 then R = (.error (.py (.valueError "Cannot use capturing groups in re.Scanner")), s) else
        if subs.length + 2 > Re.MAXGROUPS then R = (.error (.py (.named "PatternError" "too many groups")), s) else
        again (subs ++ [sub]) s) R
      (fun alts s => Then (W.compile { flags, widths := alts.map fun a => W.width a.2, alts } s) R fun c s =>
        R = W.setattr self "scanner" c s) n [] s
  Then (W.isinst flags "RegexFlag" s) R fun b s => if b then Then (W.getattr flags "value" s) R rest else rest flags s

/-- `f` is `Scanner.__init__`. -/
def InitIs (f : {σ O P : Type} → ReWorld σ O P → Nat → O → O → O → JM σ O Unit) : Prop :=
  ∀ (σ O P : Type) (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) (s : σ),
    InitSteps W n self lexicon flags s (f W n self lexicon flags s)

theorem numbered_snoc (subs : List P) (x : P) : numbered (subs ++ [x]) = numbered subs ++ [(subs.length + 1, x)] := by
  simp only [numbered, List.zipIdx_append, List.map_append, Nat.zero_add]; rfl

theorem numbered_length (subs : List P) : (numbered subs).length = subs.length := by simp [numbered]

theorem init_iff (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) (s : σ) (R : Out σ O Unit) :
    InitSteps W n self lexicon flags s R ↔ R = scannerInitP W n self lexicon flags s := by
  rw [← then_last (scannerInitP W n self lexicon flags s) R]
  have rest (flags : O) (s : σ) : (Then (W.setattr self "lexicon" lexicon s) R fun _ s => Then (W.op .iter [lexicon] s) R fun it s =>
      LoopThen (fun (subs : List P) s again (done : List (Nat × P) → σ → Prop) =>
        Then (W.next it s) R fun x s =>
        match x with
        | none => done (numbered subs) s
        | some x => Then (W.unpack2 x s) R fun a s => Then (W.parse a.1 flags s) R fun sub s =>
          if W.groups sub ≠ 1 then R = (.error (.py (.valueError "Cannot use capturing groups in re.Scanner")), s) else
          if subs.length + 2 > Re.MAXGROUPS then R = (.error (.py (.named "PatternError" "too many groups")), s) else
          again (subs ++ [sub]) s) R
        (fun alts s => Then (W.compile { flags, widths := alts.map fun a => W.width a.2, alts } s) R fun c s =>
          R = W.setattr self "scanner" c s) n [] s) ↔
      Then ((do
        W.setattr self "lexicon" lexicon
        let it ← W.op .iter [lexicon]
        let ps ← whileX (phrasePass W flags it) n []
        let c ← W.compile { flags, widths := ps.map fun p => W.width p.2, alts := ps }
        W.setattr self "scanner" c : JM σ O Unit) s) R fun a s => R = (.ok a, s) := by
    simp only [then_bind]
    refine then_congr fun _ s => then_congr fun it s => ?_
    simp only [then_last]
    refine loop_iff numbered (fun subs s again => ?_) n [] s
    simp only [phrasePass, then_bind]
    refine then_congr fun x s => ?_
    cases x with
    | none => simp only [then_pure, onward_inr]
    | some x =>
      simp only [then_bind, then_ite, then_raise, then_pure, onward_inl, numbered_snoc, numbered_length]
  simp only [scannerInitP, InitSteps, then_bind, then_ite, rest, then_pure]

theorem init_is : InitIs scannerInitP := fun _ _ _ W n self lexicon flags s => (init_iff W n self lexicon flags s _).2 rfl

theorem init_unique {f : {σ O P : Type} → ReWorld σ O P → Nat → O → O → O → JM σ O Unit} (h : InitIs f) (W : ReWorld σ O P)
    (n : Nat) (self lexicon flags : O) (s : σ) : f W n self lexicon flags s = scannerInitP W n self lexicon flags s :=
  (init_iff W n self lexicon flags s _).1 (h σ O P W n self lexicon flags s)

/-! ### `Scanner.scan` -/

/-- A question that runs nothing. -/
def ask (b : σ → Bool) : JM σ O Bool := fun s => (.ok (b s), s)

/-- A pass of the loop, Lib/re/__init__.py:419-432; the variables are `i` and `result`. -/
def scanPass (W : OWorld σ O) (self next : O) (v : O × List O) : JM σ O ((O × List O) ⊕ (O × List O)) := do
  let (i, result) := v
  let m ← W.call next []
  if ← W.truth m then
    let j ← W.op (.meth "end") [m]
    if ← eqB W i j then return .inr (i, result) else
    let lexicon ← W.getattr self "lexicon"
    let last ← W.getattr m "lastindex"
    let k ← W.op .sub [last, W.int 1]
    let item ← W.op .item [lexicon, k]
    let action ← W.op .item [item, W.int 1]
    let called ← if ← ask (W.callable action) then do
        W.setattr self "match" m
        let g ← W.op (.meth "group") [m]
        W.call action [self, g]
      else pure action
    return .inl (j, if W.isNone called then result else result ++ [called])
  else return .inr (i, result)

/-- `Scanner.scan(self, string)`, Lib/re/__init__.py:414-433. -/
def scanP (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O := do
  let p ← W.getattr self "scanner"
  let sc ← W.op (.meth "scanner") [p, string]
  let next ← W.getattr sc "prefixmatch"
  let (i, result) ← whileX (scanPass W self next) n (W.int 0, [])
  let rest ← W.op .slice [string, i, W.none]
  return W.tuple [W.list result, rest]

/-- The outcome `R` of `Scanner.scan`. `self.scanner.scanner(string).prefixmatch` is made once and called for each match. The
loop ends when it gives something false, or at a match whose end equals the end of the one before (0 at first), before any
action of it is looked at. Otherwise the action is item 1 of the item `m.lastindex - 1` of what `self.lexicon` is then. A
callable one is replaced by what `action(self, m.group())` gives, with `m` stored as `self.match` before. The result is appended unless it is `None`,
and the end of this match is the new end. At the end: the list, and `string[i:]` from the last end. An exception of any step
goes out, that of an action included. `n` bounds the passes. -/
def ScanSteps (W : OWorld σ O) (n : Nat) (self string : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (W.getattr self "scanner" s) R fun p s => Then (W.op (.meth "scanner") [p, string] s) R fun sc s =>
  Then (W.getattr sc "prefixmatch" s) R fun next s =>
  LoopThen (fun (v : O × List O) s again done =>
    Then (W.call next [] s) R fun m s => Then (W.truth m s) R fun found s =>
    if found then
      Then (W.op (.meth "end") [m] s) R fun j s => EqThen W v.1 j s R fun empty s =>
      if empty then done v s else
      Then (W.getattr self "lexicon" s) R fun lexicon s => Then (W.getattr m "lastindex" s) R fun last s =>
      Then (W.op .sub [last, W.int 1] s) R fun k s => Then (W.op .item [lexicon, k] s) R fun item s =>
      Then (W.op .item [item, W.int 1] s) R fun action s =>
      let append (x : O) (s : σ) : Prop := again (j, if W.isNone x then v.2 else v.2 ++ [x]) s
      if W.callable action s then
        Then (W.setattr self "match" m s) R fun _ s => Then (W.op (.meth "group") [m] s) R fun g s =>
        Then (W.call action [self, g] s) R append
      else append action s
    else done v s) R
    (fun v s => Then (W.op .slice [string, v.1, W.none] s) R fun rest s => R = (.ok (W.tuple [W.list v.2, rest]), s))
    n (W.int 0, []) s

/-- `f` is `Scanner.scan`. -/
def ScanIs (f : {σ O : Type} → OWorld σ O → Nat → O → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : OWorld σ O) (n : Nat) (self string : O) (s : σ), ScanSteps W n self string s (f W n self string s)

theorem then_ask (b : σ → Bool) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then ((ask b : JM σ O Bool) s) R k ↔ k (b s) s := then_ok _ _ _ _

theorem scan_iff (W : OWorld σ O) (n : Nat) (self string : O) (s : σ) (R : Out σ O O) :
    ScanSteps W n self string s R ↔ R = scanP W n self string s := by
  rw [← then_last (scanP W n self string s) R]
  simp only [scanP, ScanSteps, then_bind, then_pure]
  refine then_congr fun p s => then_congr fun sc s => then_congr fun next s => ?_
  refine loop_iff id (fun v s again => ?_) n (W.int 0, []) s
  obtain ⟨i, result⟩ := v
  simp only [scanPass, id, then_bind]
  refine then_congr fun m s => then_congr fun found s => ?_
  rw [then_ite]
  refine ite_iff ?_ (by simp only [then_pure, onward_inr])
  simp only [then_bind, eq_iff]
  refine then_congr fun j s => eq_congr fun empty s => ?_
  rw [then_ite]
  refine ite_iff (by simp only [then_pure, onward_inr]) ?_
  simp only [then_bind]
  refine then_congr fun lexicon s => then_congr fun last s => then_congr fun k s => then_congr fun item s =>
    then_congr fun action s => ?_
  rw [then_ask]
  simp only [then_ite, then_bind, then_pure, onward_inl]

theorem scan_is : ScanIs scanP := fun _ _ W n self string s => (scan_iff W n self string s _).2 rfl

theorem scan_unique {f : {σ O : Type} → OWorld σ O → Nat → O → O → JM σ O O} (h : ScanIs f) (W : OWorld σ O) (n : Nat)
    (self string : O) (s : σ) : f W n self string s = scanP W n self string s :=
  (scan_iff W n self string s _).1 (h σ O W n self string s)

end
end PyLean.TextLibs.ReAny
