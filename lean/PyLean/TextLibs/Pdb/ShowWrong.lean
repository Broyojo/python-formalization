import PyLean.TextLibs.Pdb.KeepLaw
import PyLean.TextLibs.Pdb.RunWrong

/-! Wrong functions for the laws of Pdb/ShowLaw.lean, LineLaw.lean and KeepLaw.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

structure Seen (α : Type) where
  rest : Shown α
  displaying : List (Option Nat × List (T × Val))
  aliases : List (T × T)
  mtimes : List (T × Int)
  tick : Nat
  colorize : Bool
  deriving DecidableEq
def seen {α : Type} (x : Except E α × P) : Seen α := ⟨shown x, x.2.displaying, x.2.aliases, x.2.mtimes, x.2.tick, x.2.colorize⟩
/-- A ValueError, and a KeyboardInterrupt, which is no Exception -/
def RV : Raised := ⟨err "ValueError" (cs "v"), true, [cs "ValueError: v\n"]⟩
def RK : Raised := ⟨⟨"KeyboardInterrupt", []⟩, false, [cs "KeyboardInterrupt\n"]⟩
/-- x is 1 in the frame 1 and 7 in another one, and 2 from the third call on; y is 3, whose repr raises; k is 4, whose repr is cut off; b and c raise. -/
def V1 : Env := { R1 with
  compile := fun t _ _ => if t = cs "(" then some ⟨⟨"SyntaxError", []⟩, true, [cs "SyntaxError: s\n"]⟩ else none
  evalV := fun i t f => if t = cs "x" then .ok (if 2 ≤ i then 2 else if f = 1 then 1 else 7) else if t = cs "y" then .ok 3 else if t = cs "k" then .ok 4 else if t = cs "z" then .ok 5 else if t = cs "w" then .ok 6 else if t = cs "b" then .error RV else .error RK
  reprV := fun _ n => if n = 3 then .error RV else if n = 4 then .error RK else .ok (cs "r" ++ Bd.num n)
  pretty := fun _ n => if n = 4 then .error RK else .ok (cs "p" ++ Bd.num n)
  neV := fun _ a b => if a = .obj 6 ∨ b = .obj 6 then .error RV else .ok (decide (a ≠ .obj 5))
  method_ := fun _ n => if n = 1 then .ok ⟨.ok true, .ok (cs "m")⟩ else if n = 4 then .error RK else .error RV
  code_ := fun _ n => if n = 1 ∨ n = 3 then .ok ⟨.ok true, .ok (cs "g")⟩ else if n = 5 then .ok ⟨.ok false, .ok (cs "g")⟩ else .error RV
  isType := fun _ n => .ok (n = 5)
  qual := fun _ _ => .ok (cs "mod", cs "Q")
  typeText := fun _ _ => .ok (cs "<class 'int'>")
  source := fun _ x => if x = .inl 3 then .error ⟨⟨"TypeError", []⟩, false, true, cs "t"⟩ else if x = .inl 4 then .error ⟨⟨"SyntaxError", []⟩, false, false, cs "s"⟩ else if x = .inr 2 then .error ⟨⟨"OSError", []⟩, true, false, cs "o"⟩ else .ok ([cs "a \n", cs "b\n"], 0)
  getlines := fun _ _ g => if g = 5 then .error ⟨"KeyboardInterrupt", []⟩ else .ok ((List.range 12).map fun i => Bd.num (i : Nat) ++ cs " \n")
  mtime := fun i f => if f = cs "/a.py" then .ok (if 1 ≤ i then 9 else 8) else .error RK
  params := fun f => if f = 1 then ⟨1, 1, true, true, [cs "a", cs "b", cs "c", cs "d", cs "e"]⟩ else ⟨2, 0, false, false, [cs "a"]⟩
  locals := fun _ f => if f = 1 then [(cs "a", 1), (cs "c", 3), (cs "__return__", 2)] else [(cs "a", 4)] }
def Z0 : P := { Q0 with lineno := none, mtimes := [(cs "/a.py", 8)], tbLines := [(1, some 3)], aliases := [(cs "p2", cs "x"), (cs "a", cs "b %1")]
                        displaying := [(some 0, [(cs "q", .obj 1)]), (some 1, [(cs "x", .obj 2), (cs "b", .failed (cs "** raised ValueError: v **"))])] }
def Z2 : P := { Z0 with cur := some 2, index := 2 }

/-! ### Values -/
theorem exc_wrong {p : Option Raised → C Unit} (r) (h : seen (p r Z0) ≠ seen (errorExc r Z0)) : ¬ExcLaw p := fun L => h (by rw [exc_only L])
/-- Without the stars -/
theorem exc_wrong1 : ¬ExcLaw (fun r => match r with | some r => message (formatExc r.lines) | none => errorExc none) := exc_wrong (some RV) (by decide +kernel)
/-- All lines, not the last -/
theorem exc_wrong2 : ¬ExcLaw (fun r => match r with | some r => error (strip r.lines.flatten) | none => errorExc none) := exc_wrong (some ⟨RV.e, true, [cs "  ^\n", cs "ValueError: v\n"]⟩) (by decide +kernel)
/-- Nothing when nothing was raised -/
theorem exc_wrong3 : ¬ExcLaw (fun r => match r with | some r => errorExc (some r) | none => pure ()) := exc_wrong none (by decide +kernel)
theorem getval_wrong {p : Env → T → C Nat} (a s) (h : seen (p V1 a s) ≠ seen (getval V1 a s)) : ¬GetvalLaw p := fun L => h (by rw [getval_only L])
/-- The exception is not told -/
theorem getval_wrong1 : ¬GetvalLaw (fun env a s => match getval env a s with | (r, s') => (r, { s' with out := s.out })) := getval_wrong (cs "b") Z0 (by decide +kernel)
/-- The exception is told and 0 given -/
theorem getval_wrong2 : ¬GetvalLaw (fun env a s => match getval env a s with | (.error _, s') => (.ok 0, s') | r => r) := getval_wrong (cs "b") Z0 (by decide +kernel)
/-- In the last frame -/
theorem getval_wrong3 : ¬GetvalLaw (fun env a s => match getval env a { s with cur := some 2 } with | (r, s') => (r, { s' with cur := s.cur })) := getval_wrong (cs "x") Z0 (by decide +kernel)
/-- An exception that is no Exception is not told -/
theorem getval_wrong4 : ¬GetvalLaw (fun env a s => match getval env a s with | (.error e, s') => (.error e, if e.cls = "KeyboardInterrupt" then { s' with out := s.out } else s') | r => r) := getval_wrong (cs "c") Z0 (by decide +kernel)
theorem except_wrong {p : Env → T → Option Nat → C Val} (a o s) (h : seen (p V1 a o s) ≠ seen (exceptO V1 a o s)) : ¬ExceptLaw p := fun L => h (by rw [except_only L])
/-- The frame is not read -/
theorem except_wrong1 : ¬ExceptLaw (fun env a _ => exceptO env a none) := except_wrong (cs "x") (some 2) Z0 (by decide +kernel)
/-- A KeyboardInterrupt goes on -/
theorem except_wrong2 : ¬ExceptLaw (fun env a o s => match exceptO env a o s with | (.ok (.failed t), s) => (if t = cs "** raised KeyboardInterrupt **" then (.error RK.e, s) else (.ok (.failed t), s)) | r => r) := except_wrong (cs "c") none Z0 (by decide +kernel)
/-- The exception is told -/
theorem except_wrong3 : ¬ExceptLaw (fun env a o s => match exceptO env a o s with | (.ok (.failed t), s) => (.ok (.failed t), complain t s) | r => r) := except_wrong (cs "b") none Z0 (by decide +kernel)
theorem msg_wrong {p : Env → T → (Nat → Nat → Except Raised T) → C Unit} (a f) (h : seen (p V1 a f Z0) ≠ seen (msgVal V1 a f Z0)) : ¬MsgLaw p := fun L => h (by rw [msg_only L])
/-- func is not read -/
theorem msg_wrong1 : ¬MsgLaw (fun env a _ => msgVal env a env.reprV) := msg_wrong (cs "x") V1.pretty (by decide +kernel)
/-- An exception of func goes on -/
theorem msg_wrong2 : ¬MsgLaw (fun env a f s => match getval env a s with | (.ok v, s') => (match f s'.tick v with | .error r => (.error r.e, tock s') | .ok _ => msgVal env a f s) | _ => msgVal env a f s) := msg_wrong (cs "y") V1.reprV (by decide +kernel)
/-- An exception of the expression goes on -/
theorem msg_wrong3 : ¬MsgLaw (fun env a f s => match getval env a s with | (.error e, s') => (.error e, s') | _ => msgVal env a f s) := msg_wrong (cs "b") V1.reprV (by decide +kernel)
theorem repr_wrong {p : Env → Val → T → C T} (v x) (h : seen (p V1 v x Z0) ≠ seen (safeRepr V1 v x Z0)) : ¬ReprLaw p := fun L => h (by rw [repr_only L])
/-- The expression is not named -/
theorem repr_wrong1 : ¬ReprLaw (fun env v _ => safeRepr env v []) := repr_wrong (.obj 3) (cs "y") (by decide +kernel)
/-- A KeyboardInterrupt becomes a text -/
theorem repr_wrong2 : ¬ReprLaw (fun env v x s => match safeRepr env v x s with | (.error _, s) => (.ok (cs "*** repr(" ++ x ++ cs ") failed: KeyboardInterrupt ***"), s) | r => r) := repr_wrong (.obj 4) (cs "k") (by decide +kernel)
/-- An _rstr in quotes -/
theorem repr_wrong3 : ¬ReprLaw (fun env v x => match v with | .failed t => pure (quoted t) | v => safeRepr env v x) := repr_wrong (.failed (cs "a")) [] (by decide +kernel)
/-- An Exception goes on -/
theorem repr_wrong4 : ¬ReprLaw (fun env v x s => match v with | .obj n => (match env.reprV s.tick n with | .error r => (.error r.e, tock s) | .ok t => (.ok t, tock s)) | v => safeRepr env v x s) := repr_wrong (.obj 3) [] (by decide +kernel)
theorem hook_wrong {p : Env → Option Nat → C Unit} (v) (h : seen (p V1 v Z0) ≠ seen (displayhook V1 v Z0)) : ¬HookLaw p := fun L => h (by rw [hook_only L])
/-- None is written -/
theorem hook_wrong1 : ¬HookLaw (fun env v => match v with | none => message (cs "None") | v => displayhook env v) := hook_wrong none (by decide +kernel)
/-- An exception of the repr is told -/
theorem hook_wrong2 : ¬HookLaw (fun env v s => match displayhook env v s with | (.error _, s) => (.ok (), complain (cs "ValueError: v") s) | r => r) := hook_wrong (some 3) (by decide +kernel)
/-- pprint -/
theorem hook_wrong3 : ¬HookLaw (fun env => displayhook { env with reprV := env.pretty }) := hook_wrong (some 1) (by decide +kernel)
theorem p_wrong {name func} {p q : Env → T → C Unit} (M : PLaw name func q) (env a) (h : seen (p env a Z0) ≠ seen (q env a Z0)) : ¬PLaw name func p := fun L => h (by rw [p_eq L M])
/-- pp for p, and p for pp -/
theorem p_wrong1 : ¬PLaw (cs "do_p") Env.reprV doPp := p_wrong p_proven V1 (cs "x") (by decide +kernel)
theorem pp_wrong1 : ¬PLaw (cs "do_pp") Env.pretty doP := p_wrong pp_proven V1 (cs "x") (by decide +kernel)
/-- Nothing for an empty argument -/
theorem p_wrong2 : ¬PLaw (cs "do_p") Env.reprV (fun env a => if a = [] then pure () else doP env a) := p_wrong p_proven V1 [] (by decide +kernel)
theorem pp_wrong2 : ¬PLaw (cs "do_pp") Env.pretty (fun env a => if a = [] then pure () else doPp env a) := p_wrong pp_proven V1 [] (by decide +kernel)
/-- What fails goes on -/
theorem p_wrong3 : ¬PLaw (cs "do_p") Env.reprV (fun env a s => match getval env a s with | (.error e, s') => if a = [] then doP env a s else (.error e, s') | _ => doP env a s) := p_wrong p_proven V1 (cs "b") (by decide +kernel)
theorem pp_wrong3 : ¬PLaw (cs "do_pp") Env.pretty (fun env a s => match getval env a s with | (.error e, s') => if a = [] then doPp env a s else (.error e, s') | _ => doPp env a s) := p_wrong pp_proven V1 (cs "b") (by decide +kernel)
theorem args_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (doArgs V1 a s)) : ¬ArgsLaw p := fun L => h (by rw [args_only L])
/-- Only the positional parameters -/
theorem args_wrong1 : ¬ArgsLaw (fun env => doArgs { env with params := fun f => { env.params f with kwonly := 0, varargs := false, varkw := false } }) := args_wrong [] Z0 (by decide +kernel)
/-- A parameter without a value is left out -/
theorem args_wrong2 : ¬ArgsLaw (fun env a s => if a = [] then each (fun i => do if ((env.params 1).names[i]?.bind fun n => dget n (env.locals 0 1)).isSome then argLine env 1 (env.params 1).names i) (List.range 4) s else doArgs env a s) := args_wrong [] Z0 (by decide +kernel)
/-- An argument is not looked at -/
theorem args_wrong3 : ¬ArgsLaw (fun env _ => doArgs env []) := args_wrong (cs "x") Z0 (by decide +kernel)
/-- A repr that is cut off ends it without a word -/
theorem args_wrong4 : ¬ArgsLaw (fun env a s => match doArgs env a s with | (.error _, s) => (.ok (), s) | r => r) := args_wrong [] Z2 (by decide +kernel)
theorem retval_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (doRetval V1 a s)) : ¬RetvalLaw p := fun L => h (by rw [retval_only L])
/-- None when there is no value -/
theorem retval_wrong1 : ¬RetvalLaw (fun env a s => match doRetval env a s with | (r, s') => if s.cur = some 2 then (.ok (), say (cs "None") s) else (r, s')) := retval_wrong [] Z2 (by decide +kernel)
/-- An argument is not looked at -/
theorem retval_wrong2 : ¬RetvalLaw (fun env _ => doRetval env []) := retval_wrong (cs "x") Z0 (by decide +kernel)
/-- pprint -/
theorem retval_wrong3 : ¬RetvalLaw (fun env => doRetval { env with reprV := env.pretty }) := retval_wrong [] Z0 (by decide +kernel)
theorem whatis_wrong {p : Env → T → C Unit} (a) (h : seen (p V1 a Z0) ≠ seen (doWhatis V1 a Z0)) : ¬WhatisLaw p := fun L => h (by rw [whatis_only L])
/-- A function before a method -/
theorem whatis_wrong1 : ¬WhatisLaw (fun env => doWhatis { env with method_ := env.code_ }) := whatis_wrong (cs "x") (by decide +kernel)
/-- A KeyboardInterrupt of the look is passed over -/
theorem whatis_wrong2 : ¬WhatisLaw (fun env => doWhatis { env with method_ := fun i v => match env.method_ i v with | .error r => .error { r with exc := true } | r => r }) := whatis_wrong (cs "k") (by decide +kernel)
/-- `__code__` that is false counts -/
theorem whatis_wrong3 : ¬WhatisLaw (fun env => doWhatis { env with code_ := fun i v => (env.code_ i v).map fun c => { c with truth := .ok true } }) := whatis_wrong (cs "z") (by decide +kernel)
/-- A class is shown by its type -/
theorem whatis_wrong4 : ¬WhatisLaw (fun env => doWhatis { env with isType := fun _ _ => .ok false }) := whatis_wrong (cs "z") (by decide +kernel)

/-! ### Lines -/
def endOf (x : Except SrcErr (List T × Int) × P) : Option (List T × Int) × String × T × Nat := (match x.1 with | .ok a => some a | .error _ => none, match x.1 with | .ok _ => "" | .error e => e.e.cls, match x.1 with | .ok _ => [] | .error e => e.text, x.2.tick)
theorem sourcelines_wrong {p : Env → Nat ⊕ Nat → P → Except SrcErr (List T × Int) × P} (x) (h : endOf (p V1 x Z0) ≠ endOf (sourcelines V1 x Z0)) : ¬SourcelinesLaw p := fun L => h (by rw [sourcelines_only L])
/-- 0 stays -/
theorem sourcelines_wrong1 : ¬SourcelinesLaw (fun env x s => (env.source s.tick x, tock s)) := sourcelines_wrong (.inr 1) (by decide +kernel)
/-- One more for each number -/
theorem sourcelines_wrong2 : ¬SourcelinesLaw (fun env x s => match env.source s.tick x with | .ok (l, n) => (.ok (l, n + 1), tock s) | .error e => (.error e, tock s)) := fun L => by
  have h := ((L { V1 with source := fun _ _ => .ok ([], 3) } (.inr 1) Z0).1 [] 3 rfl).2 (by decide)
  exact absurd (congrArg (fun x => (endOf x).1) h) (by decide +kernel)
/-- No lines for an exception -/
theorem sourcelines_wrong3 : ¬SourcelinesLaw (fun env x s => match sourcelines env x s with | (.error _, s) => (.ok ([], 1), s) | r => r) := sourcelines_wrong (.inl 3) (by decide +kernel)
theorem validate_wrong {p : Env → C Unit} (s) (h : seen (p V1 s) ≠ seen (validate V1 s)) : ¬ValidateLaw p := fun L => h (by rw [validate_only L])
def Zt : P := { Z0 with tick := 1 }
/-- The table keeps the old time, and each command warns -/
theorem validate_wrong1 : ¬ValidateLaw (fun env s => match validate env s with | (r, s') => (r, { s' with mtimes := s.mtimes })) := validate_wrong Zt (by decide +kernel)
/-- A file that is not in the table is taken in -/
theorem validate_wrong2 : ¬ValidateLaw (fun env s => match validate env s with | (r, s') => (r, { s' with mtimes := if s.mtimes = [] then [(cs "/a.py", 8)] else s'.mtimes })) := validate_wrong { Z0 with mtimes := [] } (by decide +kernel)
/-- A KeyboardInterrupt is passed over -/
theorem validate_wrong3 : ¬ValidateLaw (fun env s => match validate env s with | (_, s) => (.ok (), s)) := validate_wrong { Z0 with w := { Z0.w with fr := fun _ => { line := 1, code := ⟨cs "/b.py", [], 1, false, []⟩ } } } (by decide +kernel)
/-- A warning without a change -/
theorem validate_wrong4 : ¬ValidateLaw (fun env s => match validate env s with | (r, s') => (r, say (cs "edited") s')) := validate_wrong Z0 (by decide +kernel)
theorem printed_wrong {p : Env → List T → Int → Option (List Int) → Option Nat → C Unit} (l n b f s) (h : seen (p V1 l n b f s) ≠ seen (linesO V1 l n b f s)) : ¬PrintedLaw p := fun L => h (by rw [printed_only L])
/-- From 1 -/
theorem printed_wrong1 : ¬PrintedLaw (fun env l _ => linesO env l 1) := printed_wrong [cs "a\n"] 3 none none Z0 (by decide +kernel)
/-- Breakpoints are not shown -/
theorem printed_wrong2 : ¬PrintedLaw (fun env l n _ => linesO env l n none) := printed_wrong [cs "a\n"] 3 (some [3]) none Z0 (by decide +kernel)
/-- The line of the exception is not marked -/
theorem printed_wrong3 : ¬PrintedLaw (fun env l n b f s => match linesO env l n b f { s with tbLines := [] } with | (r, s') => (r, { s' with tbLines := s.tbLines })) := printed_wrong [cs "a\n"] 3 none (some 1) Z0 (by decide +kernel)
/-- The number that cannot be written is passed over -/
theorem printed_wrong4 : ¬PrintedLaw (fun env l n b f s => match linesO env l n b f s with | (_, s) => (.ok (), s)) := fun L => by
  obtain ⟨n, e, hl⟩ : ∃ n e, numE n = .error e := ⟨(10 : Int) ^ 4300, Bd.limitE, if_pos (by decide +kernel)⟩
  have g : Goes (printLine V1 [] (some (-1)) (some (-1))) (enum n [[]]) Z0 (.error e, Z0) := .stop (by rw [line_eq, hl])
  have h := (L V1 [[]] n none none Z0 _ _ (enum_numbered [[]] _)).1 rfl g
  have m := (printed_proven V1 [[]] n none none Z0 _ _ (enum_numbered [[]] _)).1 rfl g
  simp only [m] at h
  cases congrArg (fun x : Res => match x.1 with | .ok _ => true | .error _ => false) h
/-- Without colors -/
theorem printed_wrong5 : ¬PrintedLaw (fun env => linesO { env with color := id }) := printed_wrong [cs "a\n"] 3 none none { Z0 with colorize := true } (by decide +kernel)
/-- The frame 1 has no line -/
def V0 : Env := { V1 with noLine := fun f => f = 1 }
/-- '->' for a frame without a line -/
theorem printed_wrong6 : ¬PrintedLaw (fun env => linesO { env with noLine := fun _ => false }) := fun L =>
  absurd (congrArg (fun p => seen (p V0 [cs "a\n"] 2 none (some 1) Z0)) (printed_only L)) (by decide +kernel)
theorem list_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (doList V1 a s)) : ¬ListLaw p := fun L => h (by rw [list_only L])
/-- A second number that is less is no count -/
theorem list_wrong1 : ¬ListLaw (fun env a => if a = cs "4,2" then (fun s => listFrom env 4 2 (listed s)) else doList env a) := list_wrong (cs "4,2") Z0 (by decide +kernel)
/-- One number is the first line -/
theorem list_wrong2 : ¬ListLaw (fun env a => if a = cs "9" then (fun s => listFrom env 9 19 (listed s)) else doList env a) := list_wrong (cs "9") Z0 (by decide +kernel)
/-- lastcmd stays -/
theorem list_wrong3 : ¬ListLaw (fun env a s => match doList env a s with | (r, s') => (r, { s' with lastcmd := s.lastcmd })) := list_wrong [] Z0 (by decide +kernel)
/-- '.' goes on -/
theorem list_wrong4 : ¬ListLaw (fun env a => doList env (if a = cs "." then [] else a)) := list_wrong (cs ".") { Z0 with lineno := some 11 } (by decide +kernel)
/-- No '[EOF]', and self.lineno is last -/
theorem list_wrong5 : ¬ListLaw (fun env a s => match doList env a s with | (r, s') => (r, { s' with lineno := s'.lineno.map fun n => if n = 12 then 20 else n })) := list_wrong (cs "10,20") Z0 (by decide +kernel)
/-- None is read as a number -/
theorem list_wrong6 : ¬ListLaw (fun env => doList { env with noLine := fun _ => false }) := fun L => absurd (congrArg (fun p => seen (p V0 [] Z0)) (list_only L)) (by decide +kernel)
/-- The TypeError of a frame without a line is told -/
theorem list_wrong7 : ¬ListLaw (fun env a s => match doList env a s with | (.error e, s) => if e.cls = "TypeError" then (.ok (), complain (E.str e) s) else (.error e, s) | r => r) := fun L => absurd (congrArg (fun p => seen (p V0 (cs ".") Z0)) (list_only L)) (by decide +kernel)
theorem from_wrong {p : Env → Int → Int → C Unit} (a b s) (h : seen (p V1 a b s) ≠ seen (listFrom V1 a b s)) : ¬FromLaw p := fun L => h (by rw [from_only L])
/-- A KeyboardInterrupt goes on -/
theorem from_wrong1 : ¬FromLaw (fun env a b s => if s.cur = some 2 then (.error RK.e, tock s) else listFrom env a b s) := from_wrong 1 2 Z2 (by decide +kernel)
/-- The file is not looked at -/
theorem from_wrong2 : ¬FromLaw (fun env => listFrom { env with mtime := fun _ _ => .error RV }) := from_wrong 1 2 Z0 (by decide +kernel)
/-- One line too many -/
theorem from_wrong3 : ¬FromLaw (fun env a b => listFrom env (a - 1) b) := from_wrong 3 4 Z0 (by decide +kernel)
theorem longlist_wrong {p : Env → T → C Unit} (env a s) (h : seen (p env a s) ≠ seen (doLonglist env a s)) : ¬LonglistLaw p := fun L => h (by rw [longlist_only L])
/-- An argument is not looked at -/
theorem longlist_wrong1 : ¬LonglistLaw (fun env _ => doLonglist env []) := longlist_wrong V1 (cs "x") Z0 (by decide +kernel)
/-- An OSError goes on -/
theorem longlist_wrong2 : ¬LonglistLaw (fun env => doLonglist { env with source := fun i x => match env.source i x with | .error e => .error { e with os := false } | r => r }) := longlist_wrong V1 [] Z2 (by decide +kernel)
/-- Every exception is told -/
theorem longlist_wrong3 : ¬LonglistLaw (fun env => doLonglist { env with source := fun i x => match env.source i x with | .error e => .error { e with os := true } | r => r }) := longlist_wrong { V1 with source := fun _ _ => .error ⟨⟨"SyntaxError", []⟩, false, false, cs "s"⟩ } [] Z0 (by decide +kernel)
/-- The file is not looked at -/
theorem longlist_wrong4 : ¬LonglistLaw (fun env => doLonglist { env with mtime := fun _ _ => .error RV }) := longlist_wrong V1 [] Z0 (by decide +kernel)
/-- '->' for a frame without a line -/
theorem longlist_wrong5 : ¬LonglistLaw (fun env => doLonglist { env with noLine := fun _ => false }) := longlist_wrong { V0 with source := fun _ _ => .ok ([cs "a", cs "b"], 1) } [] Z0 (by decide +kernel)
theorem source_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (doSource V1 a s)) : ¬SourceLaw p := fun L => h (by rw [source_only L])
/-- A TypeError goes on -/
theorem source_wrong1 : ¬SourceLaw (fun env => doSource { env with source := fun i x => match env.source i x with | .error e => .error { e with type_ := false } | r => r }) := source_wrong (cs "y") Z0 (by decide +kernel)
/-- Every exception is told -/
theorem source_wrong2 : ¬SourceLaw (fun env => doSource { env with source := fun i x => match env.source i x with | .error e => .error { e with os := true } | r => r }) := source_wrong (cs "k") Z0 (by decide +kernel)
/-- The current line is marked, as longlist does it -/
theorem source_wrong3 : ¬SourceLaw (fun env a s => match getval env a s with
    | (.ok v, s') => (match sourcelines env (.inl v) s' with | (.ok (l, n), s') => linesO env l n none s.cur s' | _ => doSource env a s)
    | _ => doSource env a s) := source_wrong (cs "x") Z0 (by decide +kernel)
/-- What the expression raises goes on -/
theorem source_wrong4 : ¬SourceLaw (fun env a s => match getval env a s with | (.error e, s) => (.error e, s) | _ => doSource env a s) := source_wrong (cs "b") Z0 (by decide +kernel)

/-! ### display, aliases -/
theorem display_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (doDisplay V1 a s)) : ¬DisplayLaw p := fun L => h (by rw [display_only L])
/-- The value is not kept when its repr is cut off -/
theorem display_wrong1 : ¬DisplayLaw (fun env a s => match doDisplay env a s with | (.error e, s') => (.error e, { s' with displaying := s.displaying }) | r => r) := display_wrong (cs "k") Z0 (by decide +kernel)
/-- An expression that cannot be compiled is kept -/
theorem display_wrong2 : ¬DisplayLaw (fun env => doDisplay { env with compile := fun _ _ _ => none }) := display_wrong (cs "(") Z0 (by decide +kernel)
/-- The expressions of all frames -/
theorem display_wrong3 : ¬DisplayLaw (fun env a s => if a = [] ∧ s.displaying ≠ [] then (do message (cs "Currently displaying:"); each (displayLine env) (s.displaying.flatMap fun (x : Option Nat × List (T × Val)) => x.2)) s else doDisplay env a s) := display_wrong [] Z0 (by decide +kernel)
/-- 'No expression' for a frame without one, when another has one -/
theorem display_wrong4 : ¬DisplayLaw (fun env a s => if a = [] ∧ dget s.cur s.displaying = none then (.ok (), say (cs "No expression is being displayed") s) else doDisplay env a s) := display_wrong [] Z2 (by decide +kernel)
theorem undisplay_wrong {p : T → C Unit} (a s) (h : seen (p a s) ≠ seen (doUndisplay a s)) : ¬UndisplayLaw p := fun L => h (by rw [undisplay_only L])
/-- All frames are cleared -/
theorem undisplay_wrong1 : ¬UndisplayLaw (fun a s => if a = [] then (.ok (), { s with displaying := [] }) else doUndisplay a s) := undisplay_wrong [] Z0 (by decide +kernel)
/-- An unknown expression is passed over -/
theorem undisplay_wrong2 : ¬UndisplayLaw (fun a s => match doUndisplay a s with | (r, s') => (r, { s' with out := s.out })) := undisplay_wrong (cs "u") Z0 (by decide +kernel)
/-- One expression takes all of them away -/
theorem undisplay_wrong3 : ¬UndisplayLaw (fun a s => if (dget a (shownHere s)).isSome then doUndisplay [] s else doUndisplay a s) := undisplay_wrong (cs "x") Z0 (by decide +kernel)
theorem complete_wrong {names} {p q : T → T → Int → Int → P → List T} (M : CompleteLaw names q) (t) (h : p t [] 0 0 Z0 ≠ q t [] 0 0 Z0) : ¬CompleteLaw names p := fun L => h (by rw [complete_eq L M])
theorem sorted_two : [cs "a", cs "p2"] = Op.sortT [cs "p2", cs "a"] := ordered_iff.1 ⟨.swap .., by decide +kernel⟩
/-- The text is not looked at -/
theorem cundisplay_wrong1 : ¬CompleteLaw shownNames (fun _ => completeUndisplay []) := complete_wrong cundisplay_proven (cs "x") (by decide +kernel)
theorem cunalias_wrong1 : ¬CompleteLaw aliasNames (fun _ => completeUnalias []) := complete_wrong cunalias_proven (cs "a") (by decide +kernel)
/-- The names of all frames; and the aliases in order -/
theorem cundisplay_wrong2 : ¬CompleteLaw shownNames (fun t _ _ _ s => (s.displaying.flatMap fun (x : Option Nat × List (T × Val)) => x.2.map (·.1)).filter fun e => t.isPrefixOf e) := complete_wrong cundisplay_proven [] (by decide +kernel)
theorem cunalias_wrong2 : ¬CompleteLaw aliasNames (fun t l a b s => Op.sortT (completeUnalias t l a b s)) := complete_wrong cunalias_proven [] (by
    show Op.sortT [cs "p2", cs "a"] ≠ [cs "p2", cs "a"]
    rw [← sorted_two]; decide +kernel)
/-- The ends of the names; and the commands -/
theorem cundisplay_wrong3 : ¬CompleteLaw shownNames (fun t _ _ _ s => (shownNames s).filterMap fun e => if t.isPrefixOf e then some (e.drop t.length) else none) := complete_wrong cundisplay_proven (cs "x") (by decide +kernel)
theorem cunalias_wrong3 : ¬CompleteLaw aliasNames (fun t _ _ _ s => (s.aliases.map (·.2)).filter fun e => t.isPrefixOf e) := complete_wrong cunalias_proven [] (by decide +kernel)
theorem show_wrong {p : Env → C Unit} (s) (h : seen (p V1 s) ≠ seen (showDisplay V1 s)) : ¬ShowLaw p := fun L => h (by rw [show_only L])
/-- The new value is not kept -/
theorem show_wrong1 : ¬ShowLaw (fun env s => match showDisplay env s with | (r, s') => (r, { s' with displaying := s.displaying })) := show_wrong Z0 (by decide +kernel)
/-- Each value is shown -/
theorem show_wrong2 : ¬ShowLaw (fun env s => each (fun x => do let v ← getvalExcept env x.1; let a ← safeRepr env v x.1; message (cs "display " ++ x.1 ++ cs ": " ++ a)) (shownHere s) s) := show_wrong { Z0 with tick := 2 } (by decide +kernel)
/-- An exception of the comparison is passed over -/
theorem show_wrong3 : ¬ShowLaw (fun env s => match showDisplay env s with | (_, s) => (.ok (), s)) := show_wrong { Z0 with displaying := [(some 1, [(cs "w", .obj 1)])] } (by decide +kernel)
/-- One and the same object is compared -/
theorem show_wrong4 : ¬ShowLaw (fun env s => match showDisplay env s with | (r, s') => (r, if s.tick = 2 then tock s' else s')) := show_wrong { Z0 with tick := 2 } (by decide +kernel)
theorem status_only {p : Env → T → C Unit} (L : StatusLaw p) : p = frameStatus := by funext env a s; rw [L, status_proven]
theorem status_wrong {p : Env → T → C Unit} (a s) (h : seen (p V1 a s) ≠ seen (frameStatus V1 a s)) : ¬StatusLaw p := fun L => h (by rw [status_only L])
/-- The whole stack -/
theorem status_wrong1 : ¬StatusLaw (fun env _ s => (do printTrace env; validate env; showDisplay env : C Unit) s) := status_wrong [] Z0 (by decide +kernel)
/-- The file is not looked at -/
theorem status_wrong2 : ¬StatusLaw (fun env => frameStatus { env with mtime := fun _ _ => .error RV }) := status_wrong [] Zt (by decide +kernel)
/-- The expressions are not shown -/
theorem status_wrong3 : ¬StatusLaw (fun env _ s => (do printTrace env (some 0); validate env : C Unit) s) := status_wrong [] Z0 (by decide +kernel)
theorem alias_wrong {p : T → C Unit} (a) (h : seen (p a Z0) ≠ seen (doAlias a Z0)) : ¬AliasLaw p := fun L => h (by rw [alias_only L])
/-- In the order in which they were set -/
theorem alias_wrong1 : ¬AliasLaw (fun a s => if a = [] then each aliasLine s.aliases s else doAlias a s) := fun L => by
  have g := goes_each (fun k => fun s : P => (.ok (), say (k ++ cs " = " ++ (dget k s.aliases).getD []) s)) [cs "a", cs "p2"] Z0
  have h := (L [] Z0 [] (words_words [])).1 rfl [cs "a", cs "p2"] _ (ordered_iff.2 sorted_two) g
  exact absurd (congrArg seen h) (by decide +kernel)
/-- A skipped parameter is allowed -/
theorem alias_wrong2 : ¬AliasLaw (fun a s => match words a with | n :: x :: r => (.ok (), { s with aliases := dset n (spaced (x :: r)) s.aliases }) | _ => doAlias a s) := alias_wrong (cs "q x %2") (by decide +kernel)
/-- '%*' does not help -/
theorem alias_wrong3 : ¬AliasLaw (fun a s => match words a with | _ :: x :: r => (if skips (spaced (x :: r)) true [1, 2, 3, 4, 5, 6, 7, 8, 9] = true then error (cs "Replaceable parameters must be consecutive") s else doAlias a s) | _ => doAlias a s) := alias_wrong (cs "q %* %2") (by decide +kernel)
/-- An unknown name is passed over -/
theorem alias_wrong4 : ¬AliasLaw (fun a s => match doAlias a s with | (r, s') => (r, if a = cs "u" then s else s')) := alias_wrong (cs "u") (by decide +kernel)
theorem unalias_wrong {p : Env → T → C Unit} (a) (h : seen (p V1 a Z0) ≠ seen (doUnalias V1 a Z0)) : ¬UnaliasLaw p := fun L => h (by rw [unalias_only L])
/-- The whole argument is the name -/
theorem unalias_wrong1 : ¬UnaliasLaw (fun env a s => if a = [] then doUnalias env a s else (.ok (), { s with aliases := ddel a s.aliases })) := unalias_wrong (cs "a b") (by decide +kernel)
/-- An unknown name is told -/
theorem unalias_wrong2 : ¬UnaliasLaw (fun env a s => if a ≠ [] ∧ dget a s.aliases = none then (.ok (), complain (cs "Unknown alias") s) else doUnalias env a s) := unalias_wrong (cs "u") (by decide +kernel)
/-- An empty argument takes all away -/
theorem unalias_wrong3 : ¬UnaliasLaw (fun env a s => if a = [] then (.ok (), { s with aliases := [] }) else doUnalias env a s) := unalias_wrong [] (by decide +kernel)

/-! ### The statements of the entries -/
def ValueHere : Prop := ExcLaw errorExc ∧ GetvalLaw getval ∧ ExceptLaw exceptO ∧ MsgLaw msgVal ∧ ReprLaw safeRepr ∧ HookLaw displayhook
theorem valueHere : ValueHere := ⟨exc_proven, getval_proven, except_proven, msg_proven, repr_proven, hook_proven⟩
def PrintHere : Prop := PLaw (cs "do_p") Env.reprV doP ∧ PLaw (cs "do_pp") Env.pretty doPp ∧ ParamLaw argLine ∧ ArgsLaw doArgs ∧ RetvalLaw doRetval ∧ WhatisLaw doWhatis
theorem printHere : PrintHere := ⟨p_proven, pp_proven, param_proven, args_proven, retval_proven, whatis_proven⟩
def ListHere : Prop := SourcelinesLaw sourcelines ∧ ValidateLaw validate ∧ LineLaw printLine ∧ PrintedLaw linesO ∧ FromLaw listFrom ∧ ListLaw doList ∧ LonglistLaw doLonglist ∧ SourceLaw doSource
theorem listHere : ListHere := ⟨sourcelines_proven, validate_proven, line_proven, printed_proven, from_proven, list_proven, longlist_proven, source_proven⟩
def DisplayHere : Prop := KeptLaw displayLine ∧ DisplayLaw doDisplay ∧ UndisplayLaw doUndisplay ∧ CompleteLaw shownNames completeUndisplay ∧ DiffersLaw differs ∧ OneLaw showOne ∧ ShowLaw showDisplay ∧ StatusLaw frameStatus
theorem displayHere : DisplayHere := ⟨kept_proven, display_proven, undisplay_proven, cundisplay_proven, differs_proven, one_proven, show_proven, status_proven⟩
def AliasHere : Prop := AliasLaw doAlias ∧ UnaliasLaw doUnalias ∧ CompleteLaw aliasNames completeUnalias
theorem aliasHere : AliasHere := ⟨alias_proven, unalias_proven, cunalias_proven⟩
end PyLean.TextLibs.Pdb

namespace PyLean.TextLibs.Pdb
open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-! ### Two properties that do not hold -/
/-- list writes a line only with the number that it has in the file: each line of the output begins with the margin of a number from 1 on. Here: when the file has one line, and list writes something, that begins with the margin of 1. -/
def ListNumbers : Prop := ∀ env a s first last line, FirstLast a (some (first, some last)) → a ≠ [] → a ≠ cs "." → s.out = [] → last = 1 → (∀ i f g, env.getlines i f g = .ok [line]) → (∀ i f, env.mtime i f = .error RV) → s.cur ≠ none →
  (doList env a s).2.out = [] ∨ (margin (cs "1")).isPrefixOf (doList env a s).2.out = true
def listE : Env := { V1 with getlines := fun _ _ _ => .ok [cs "a\n"], mtime := fun _ _ => .error RV }
def listS : P := { Z0 with w := { Z0.w with breaks := [] } }
/-- `list -5,1` of a file with one line shows it as line -5. -/
theorem list_shown : (doList listE (cs "-5,1") listS).2.out = cs " -5  \ta\n" := by decide +kernel
theorem listNumbers_refuted : ¬ListNumbers := fun h => by
  have k := h listE (cs "-5,1") listS (-5) 1 (cs "a\n") (firstLast_iff.2 (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (by decide)
  rw [list_shown] at k
  exact absurd k (by decide +kernel)
/-- An Exception that inspect raises while it looks for the lines is told by do_source, and does not leave the debugger. -/
def SourceTold : Prop := ∀ env arg s v s1 e, arg ≠ [] → getval env arg s = (.ok v, s1) → env.source s1.tick (.inl v) = .error e → e.e.cls ≠ "KeyboardInterrupt" → e.e.cls ≠ "SystemExit" → ∃ s2, doSource env arg s = (.ok (), s2)
def tokenE : Env := { V1 with source := fun _ _ => .error ⟨⟨"TokenError", []⟩, false, false, []⟩ }
theorem tokenE_x : tokenE.evalV Z0.tick (cs "x") 1 = .ok 1 := by simp only [tokenE, V1, if_true]; rfl
theorem sourceTold_refuted : ¬SourceTold := fun h => by
  obtain ⟨s2, k⟩ := h tokenE (cs "x") Z0 1 (tock Z0) ⟨⟨"TokenError", []⟩, false, false, []⟩ (by decide +kernel) (((getval_proven tokenE (cs "x") Z0).2 1 rfl).1 1 tokenE_x) rfl (by decide) (by decide)
  have g : (match (doSource tokenE (cs "x") Z0).1 with | .ok _ => true | .error _ => false) = false := by decide +kernel
  rw [k] at g; cases g
end PyLean.TextLibs.Pdb
