import PyLean.TextLibs.GlobSel
import PyLean.TextLibs.GlobPure
import PyLean.TextLibs.GlobWalk

/-!
Properties of the `_GlobberBase` / `_StringGlobber` model (`GlobSel`): one whole-body statement
per method, for every globber, every operation callback (`lexists`, `scandir`, `concat_path`,
`stringify_path`, `is_dir`, `re.compile`, `match`) and every pattern part.
-/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg pathConv isOSErr isValErr fsdec fsenc)
open PyLean.TextLibs.Fnmatch (S reOpen reClose reEscape1)

/-! ### `compile` -/

theorem reEscape1_ne (c : Nat) : reEscape1 c ≠ [] := by
  unfold reEscape1; split <;> simp

theorem reEscapeS_ne (a : S) (h : a ≠ []) : reEscapeS a ≠ [] := by
  cases a with
  | nil => exact absurd rfl h
  | cons c r =>
    simp only [reEscapeS, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
    intro h1; exact absurd h1 (reEscape1_ne c)

theorem truth_eq (r : Recur) : r.truth = decide (r ≠ .no) := by cases r <;> rfl

/-- The separators `compile` gives `_compile_pattern`: `(sep, altsep)` for a true `altsep`, else the
characters of `sep`. -/
theorem gSeps_good (sep : S) (altsep : Option S) :
    ¬ badSeps (sepsOf (match altsep with
      | some a => if a ≠ [] then [sep, a] else sep.map (fun c => [c])
      | none => sep.map (fun c => [c]))) := by
  have hchars : ¬ badSeps (sepsOf (sep.map (fun c => [c]))) := by
    unfold sepsOf badSeps
    split
    · simp
    · rintro ⟨hl, hf⟩
      cases sep with
      | nil => simp at hl
      | cons c r =>
        simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hf
        exact reEscapeS_ne [c] (by simp) hf.1
  cases altsep with
  | none => exact hchars
  | some a =>
    by_cases ha : a ≠ []
    · simp only [ha, ne_eq, not_false_eq_true, ite_true]
      unfold sepsOf badSeps
      simp only [reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_eq_nil_iff, not_and]
      intro _ _; exact reEscapeS_ne a ha
    · simp only [ha, ite_false]; exact hchars

/-- `_GlobberBase.compile(pat, altsep)`, `Lib/glob.py:381-383`, for every globber and `str` pattern:
`re.compile` gets exactly the regex `translate(pat, recursive=bool(self.recursive),
include_hidden=True, seps=seps)` (the reviewed `TranslateSpec`/`CompileSpec` form, `segsL`) with
`seps` the tuple `(sep, altsep)` when `altsep` is true and the characters of `sep` otherwise, and
`re.IGNORECASE` exactly when `case_sensitive` is false; its result or exception is the value. The
separators are never the empty class, so nothing fails before `re.compile`. -/
def GCompileSpec : Prop :=
  ∀ (P E M : Type) (F : GFields) (O : GOps P E M) (pat : S) (altsep : Option S),
    let seps : List S := match altsep with
      | some a => if a ≠ [] then [F.sep, a] else F.sep.map (fun c => [c])
      | none => F.sep.map (fun c => [c])
    gCompile F O pat altsep =
      O.cp (reOpen ++ (segsL (pieces (sepsOf seps) true) (decide (F.recur ≠ .no)) true
        (splitParts (sepsOf seps) pat)).flatten ++ reClose) (!F.cs)

theorem gCompileSpec_proven : GCompileSpec := by
  intro P E M F O pat altsep
  have h := (compileSpec_proven M O.cp pat _ F.cs F.recur.truth).2 (gSeps_good F.sep altsep)
  simp only [gCompile]
  rw [← truth_eq]
  exact h

/-! ### `select_exists` -/

/-- `select_exists(path, exists)`, `Lib/glob.py:526-534`, a generator, for every `lexists`: with a
true `exists` it yields `path` without calling `lexists`; otherwise `lexists(path)`'s exception
ends it, and it yields `path` exactly when `lexists` is true. For `_StringGlobber`, `lexists` is
`os.path.lexists` (`Lib/glob.py:540`): whether `lstat(2)` of the path's bytes answers, a
conversion error (NUL, an unencodable `str`) counting as false (the reviewed `LexistsSpec`). -/
def SelectExistsSpec : Prop :=
  (∀ (P E M : Type) (O : GOps P E M) (path : P),
    selectExists O path true = ⟨[path], none⟩ ∧
    (∀ e, O.lexists path = .error e → selectExists O path false = ⟨[], some e⟩) ∧
    (O.lexists path = .ok true → selectExists O path false = ⟨[path], none⟩) ∧
    (O.lexists path = .ok false → selectExists O path false = ⟨[], none⟩)) ∧
  (∀ (M : Type) (so : SOs) (cp : S → Bool → Py M) (mt : M → PV → Option Nat → Py Bool) (v : PV),
    (∀ e, pathConv "lstat" (.val v) = .error e →
      (strOps so cp mt).lexists v = if isOSErr e || isValErr e then .ok false else .error e) ∧
    (∀ w b, pathConv "lstat" (.val v) = .ok (w, b) →
      (strOps so cp mt).lexists v = .ok (okB (so.lstat b))))

theorem selectExistsSpec_proven : SelectExistsSpec := by
  refine ⟨fun P E M O path => ⟨rfl, fun e he => ?_, fun h => ?_, fun h => ?_⟩, fun M so cp mt v =>
    ⟨fun e he => ?_, fun w b hc => ?_⟩⟩
  · simp [selectExists, he, GRun.raise]
  · simp [selectExists, h, GRun.yield1]
  · simp [selectExists, h, GRun.nil]
  · exact ((lexistsSpec_proven.2 so.g v none).1 e he)
  · exact ((lexistsSpec_proven.2 so.g v none).2.1 w b hc).1 rfl

/-! ### `special_selector` -/

/-- `special_selector(part, parts)`, `Lib/glob.py:402-412`, for every `self.selector` (`sr`), part
and rest of the parts (reversed): `self.selector(parts)`'s exception is raised; otherwise the
closure, called with `(path, exists)`, calls `concat_path(path, part + sep)` (`part` alone when no
part is left), raising its exception, and returns `select_next(new_path, exists)`. -/
def SpecialSelSpec : Prop :=
  ∀ (P E M : Type) (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S),
    (∀ e, sr rest = .error e → specialSel F O sr part rest = .error e) ∧
    (∀ next, sr rest = .ok next → specialSel F O sr part rest = .ok (fun path ex =>
      match O.concat path (if rest ≠ [] then part ++ F.sep else part) with
      | .error e => .error e
      | .ok p => next p ex))

theorem specialSelSpec_proven : SpecialSelSpec := by
  intro P E M F O sr part rest
  refine ⟨fun e he => ?_, fun next hn => ?_⟩
  · simp [specialSel, he, bind, Except.bind]
  · simp only [specialSel, hn, bind, Except.bind, pure, Except.pure]
    congr 1
    funext path ex
    split <;> simp_all

/-! ### `literal_selector` -/

/-- A part without `*`, `?` or `[`. -/
def litP (p : S) : Bool := !(p.any isMagic)

theorem magicSearch_none (h : S) : (magicSearch h = none) ↔ litP h = true := by
  have := magicSearch_isSome h
  unfold litP
  cases hm : magicSearch h <;> simp_all

theorem litLoop_eq (sep : S) : ∀ (part : S) (rest : List S),
    litLoop sep part rest =
      (part ++ (rest.takeWhile litP).flatMap (fun p => sep ++ p), rest.dropWhile litP)
  | part, [] => by simp [litLoop]
  | part, h :: t => by
    unfold litLoop
    by_cases hh : litP h = true
    · rw [if_pos ((magicSearch_none h).2 hh), litLoop_eq sep _ t]
      simp [List.takeWhile_cons, List.dropWhile_cons, hh, List.append_assoc]
    · rw [if_neg (fun hc => hh ((magicSearch_none h).1 hc))]
      simp [List.takeWhile_cons, List.dropWhile_cons, hh]

/-- `literal_selector(part, parts)`, `Lib/glob.py:414-431`, for every `self.selector` (`sr`), part
and rest: the longest run of following parts without `*`, `?`, `[` (`pre`, in pattern order) is
consumed and joined, each after `sep`; `sep` is appended when parts remain (`post`);
`self.selector(post)`'s exception is raised; otherwise the closure, called with `(path, exists)`,
calls `concat_path(path, joined)`, raising its exception, and returns
`select_next(new_path, exists=False)` whatever `exists` was. Literal parts include `'..'` and
`'.'` when they follow a literal part. -/
def LiteralSelSpec : Prop :=
  ∀ (P E M : Type) (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S),
    let lit : S → Bool := fun p => !(decide (42 ∈ p ∨ 63 ∈ p ∨ 91 ∈ p))
    let pre := rest.takeWhile lit
    let post := rest.dropWhile lit
    let joined := part ++ pre.flatMap (fun p => F.sep ++ p) ++ (if post ≠ [] then F.sep else [])
    (∀ e, sr post = .error e → literalSel F O sr part rest = .error e) ∧
    (∀ next, sr post = .ok next → literalSel F O sr part rest = .ok (fun path _ =>
      match O.concat path joined with
      | .error e => .error e
      | .ok p => next p false))

theorem litP_eq : litP = fun p : S => !(decide (42 ∈ p ∨ 63 ∈ p ∨ 91 ∈ p)) := by
  funext p
  unfold litP
  rw [any_isMagic]

theorem literalSelSpec_proven : LiteralSelSpec := by
  intro P E M F O sr part rest
  simp only [← litP_eq]
  refine ⟨fun e he => ?_, fun next hn => ?_⟩
  · simp only [literalSel, litLoop_eq, he, bind, Except.bind]
  · simp only [literalSel, litLoop_eq, hn, bind, Except.bind, pure, Except.pure]
    congr 1
    funext path ex
    by_cases hp : rest.dropWhile litP = []
    · simp only [hp, ne_eq, not_true_eq_false, ite_false, List.append_nil]
      split <;> simp_all
    · simp only [hp, ne_eq, not_false_eq_true, ite_true, List.append_assoc]
      split <;> simp_all

/-! ### `wildcard_selector` -/

/-- `wildcard_selector(part, parts)`, `Lib/glob.py:433-461`, for every globber, `self.selector`
(`sr`), part and rest: `match` is `None` for `'*'` and otherwise `self.compile(part)` (its exception
raised first; `GCompileSpec`); `dir_only` is whether parts remain, and only then
`self.selector(parts)` is called (its exception raised). The closure is a generator: `scandir(path)`
raising an `OSError` yields nothing, any other exception ends it; otherwise for each
`(entry, name, entry_path)` the iteration gives, in order: `match(name)` (when `match` is not
`None`; its exception ends the run, a non-match skips the entry); without `dir_only`, `entry_path`
is yielded; with it, `entry.is_dir()` (no arguments: following symlinks) raising an `OSError` or
false skips the entry, another exception ends the run; then `concat_path(entry_path, sep)` (its
exception ends the run) and everything `select_next(that, exists=True)` gives (its exception, at
the call or later, ends the run). The iteration's own exception ends the run after the entries. -/
def WildcardSelSpec : Prop :=
  ∀ (P E M : Type) (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S),
    (part ≠ [42] → ∀ e, gCompile F O part none = .error e → wildcardSel F O sr part rest = .error e) ∧
    (∀ m : Option M, (part = [42] ∧ m = none ∨ ∃ mm, part ≠ [42] ∧ gCompile F O part none = .ok mm ∧ m = some mm) →
      (rest ≠ [] → ∀ e, sr rest = .error e → wildcardSel F O sr part rest = .error e) ∧
      (∀ next : Option (Sel P), (rest = [] ∧ next = none ∨ ∃ sn, rest ≠ [] ∧ sr rest = .ok sn ∧ next = some sn) →
        wildcardSel F O sr part rest = .ok (fun path _ => .ok (
          match O.scandir path with
          | .error e => if isOSErr e then ⟨[], none⟩ else ⟨[], some e⟩
          | .ok (ents, stop) =>
            (GRun.forL ents (fun (x : E × PV × P) =>
              match (match m with | none => (.ok true : Py Bool) | some mm => O.mt mm x.2.1 none) with
              | .error e => ⟨[], some e⟩
              | .ok false => ⟨[], none⟩
              | .ok true =>
                match next with
                | none => ⟨[x.2.2], none⟩
                | some sn =>
                  match O.isDir x.1 none with
                  | .error e => if isOSErr e then ⟨[], none⟩ else ⟨[], some e⟩
                  | .ok false => ⟨[], none⟩
                  | .ok true =>
                    match O.concat x.2.2 F.sep with
                    | .error e => ⟨[], some e⟩
                    | .ok ep =>
                      match sn ep true with
                      | .error e => ⟨[], some e⟩
                      | .ok r => r)).seq ⟨[], stop⟩))))

theorem wildcardSelSpec_proven : WildcardSelSpec := by
  intro P E M F O sr part rest
  refine ⟨fun hp e he => ?_, fun m hm => ⟨fun hr e he => ?_, fun next hn => ?_⟩⟩
  · simp [wildcardSel, hp, he, bind, Except.bind, Functor.map, Except.map]
  · rcases hm with ⟨hp, rfl⟩ | ⟨mm, hp, hc, rfl⟩
    · simp [wildcardSel, hp, hr, he, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
    · simp [wildcardSel, hp, hc, hr, he, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  · have hw : ∀ (m : Option M) (next : Option (Sel P)),
        wildcardSel F O sr part rest = .ok (fun path _ => .ok (wildRun F O m next path)) →
        wildcardSel F O sr part rest = .ok (fun path _ => .ok (
          match O.scandir path with
          | .error e => if isOSErr e then ⟨[], none⟩ else ⟨[], some e⟩
          | .ok (ents, stop) =>
            (GRun.forL ents (fun (x : E × PV × P) =>
              match (match m with | none => (.ok true : Py Bool) | some mm => O.mt mm x.2.1 none) with
              | .error e => ⟨[], some e⟩
              | .ok false => ⟨[], none⟩
              | .ok true =>
                match next with
                | none => ⟨[x.2.2], none⟩
                | some sn =>
                  match O.isDir x.1 none with
                  | .error e => if isOSErr e then ⟨[], none⟩ else ⟨[], some e⟩
                  | .ok false => ⟨[], none⟩
                  | .ok true =>
                    match O.concat x.2.2 F.sep with
                    | .error e => ⟨[], some e⟩
                    | .ok ep =>
                      match sn ep true with
                      | .error e => ⟨[], some e⟩
                      | .ok r => r)).seq ⟨[], stop⟩)) := by
      intro m next h
      rw [h]
      congr 1
      funext path ex
      congr 1
      simp only [wildRun]
      cases hs : O.scandir path with
      | error e => rfl
      | ok v =>
        obtain ⟨ents, stop⟩ := v
        simp only
        congr 1
        congr 1
        funext x
        obtain ⟨entry, name, epath⟩ := x
        simp only [wildEnt, GRun.ofPy, GRun.nil, GRun.raise, GRun.yield1]
        rcases m with _ | mm
        · rcases next with _ | sn
          · rfl
          · simp only
            cases hd : O.isDir entry none with
            | error e => rfl
            | ok b =>
              cases b
              · rfl
              · simp only
                cases hc : O.concat epath F.sep with
                | error e => rfl
                | ok ep =>
                  simp only
                  cases sn ep true <;> rfl
        · simp only
          cases hmt : O.mt mm name none with
          | error e => rfl
          | ok b =>
            cases b
            · rfl
            · rcases next with _ | sn
              · rfl
              · simp only
                cases hd : O.isDir entry none with
                | error e => rfl
                | ok b =>
                  cases b
                  · rfl
                  · simp only
                    cases hc : O.concat epath F.sep with
                    | error e => rfl
                    | ok ep =>
                      simp only
                      cases sn ep true <;> rfl
    apply hw
    rcases hm with ⟨hp, rfl⟩ | ⟨mm, hp, hc, rfl⟩
    · rcases hn with ⟨hr, rfl⟩ | ⟨sn, hr, hs, rfl⟩
      · subst hr; simp [wildcardSel, hp, bind, Except.bind, pure, Except.pure]
      · simp [wildcardSel, hp, hr, hs, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
    · rcases hn with ⟨hr, rfl⟩ | ⟨sn, hr, hs, rfl⟩
      · subst hr; simp [wildcardSel, hp, hc, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
      · simp [wildcardSel, hp, hr, hc, hs, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]


/-! ### `recursive_selector` -/

theorem dropStars_eq : ∀ rest : List S, dropStars rest = rest.dropWhile (fun p => decide (p = [42, 42]))
  | [] => rfl
  | h :: t => by
    unfold dropStars
    by_cases hh : h = [42, 42]
    · simp [hh, dropStars_eq t]
    · simp [hh]

theorem isSpecial_eq (p : S) : isSpecial p = decide (p = [] ∨ p = [46] ∨ p = [46, 46]) := by
  unfold isSpecial
  by_cases h1 : p = [] <;> by_cases h2 : p = [46] <;> by_cases h3 : p = [46, 46] <;> simp_all

theorem recLoop_eq (sep : S) : ∀ (part : S) (rest : List S),
    recLoop sep part rest =
      (part ++ (rest.takeWhile (fun p => !decide (p = [] ∨ p = [46] ∨ p = [46, 46]))).flatMap (fun p => sep ++ p),
       rest.dropWhile (fun p => !decide (p = [] ∨ p = [46] ∨ p = [46, 46])))
  | part, [] => by simp [recLoop]
  | part, h :: t => by
    unfold recLoop
    rw [isSpecial_eq]
    by_cases hh : (h = [] ∨ h = [46] ∨ h = [46, 46])
    · rw [if_pos (by simpa using hh), List.takeWhile_cons, List.dropWhile_cons]
      simp [hh]
    · rw [if_neg (by simpa using hh), List.takeWhile_cons, List.dropWhile_cons, recLoop_eq sep _ t]
      simp [hh, List.append_assoc]

/-- `recursive_selector(part, parts)`, `Lib/glob.py:463-524` (as changed in 3.15: the path strings
come from `stringify_path`), for every globber, `self.selector` (`sr`), part and rest. Construction:
the following `'**'` parts are dropped; `follow_symlinks` is `self.recursive is not
_no_recurse_symlinks`; with it, the following parts up to the first `''`, `'.'` or `'..'` are joined
onto `part`, each after `sep`; `match` is `None` for `'**'`, else `self.compile(part)` (its
exception first); `dir_only` is whether parts remain; `self.selector(parts)`'s exception next.
The closure is a generator: `stringify_path(path)`, then `match(path_str, len(path_str))` (their
exceptions end the run); on a match everything `select_next(path, exists)` gives; then the stack
loop from `[path]` with `match_pos = len(path_str)`. The loop (`recStack`, bounded by `fuel` steps):
an empty stack ends the run; otherwise the top is popped and scanned (an `OSError` from `scandir`
skips it, another exception ends the run), and the entries run (`recEnts`), whose pushed paths go on
the stack in order, after which the loop goes on unless the entries' run raised. For each entry:
`entry.is_dir(follow_symlinks=follow_symlinks)` (an `OSError` counts as false, another exception
ends the run); a directory, or any entry without `dir_only`, gets `stringify_path(entry_path)`, then
with `dir_only` `concat_path(entry_path, sep)`, then `match(entry_path_str, match_pos)` (each
exception ends the run); on a match, with `dir_only` everything `select_next(path_with_sep,
exists=True)` gives, without it the path is yielded; a directory's path (with `sep` under
`dir_only`) is then pushed; the iteration's own exception ends the run after the entries. -/
def RecursiveSelSpec : Prop :=
  (∀ (P E M : Type) (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S),
    let rest1 := rest.dropWhile (fun p => decide (p = [42, 42]))
    let follow := decide (F.recur ≠ .noSym)
    let spl : S → Bool := fun p => decide (p = [] ∨ p = [46] ∨ p = [46, 46])
    let part2 :=
      if follow then part ++ (rest1.takeWhile (fun p => !spl p)).flatMap (fun p => F.sep ++ p) else part
    let rest2 := if follow then rest1.dropWhile (fun p => !spl p) else rest1
    (part2 ≠ [42, 42] → ∀ e, gCompile F O part2 none = .error e → recursiveSel F O sr part rest = .error e) ∧
    (∀ m : Option M,
      (part2 = [42, 42] ∧ m = none ∨ ∃ mm, part2 ≠ [42, 42] ∧ gCompile F O part2 none = .ok mm ∧ m = some mm) →
      (∀ e, sr rest2 = .error e → recursiveSel F O sr part rest = .error e) ∧
      (∀ next, sr rest2 = .ok next → recursiveSel F O sr part rest = .ok (fun path ex => .ok (
        pyCase (O.stringify path) GRun.raise fun ps =>
        pyCase (m.elim (.ok true) (fun mm => O.mt mm ps (some ps.s.length))) GRun.raise fun mb =>
          (if mb then pyCase (next path ex) GRun.raise id else GRun.nil).seq
            (recStack F O follow m (decide (rest2 ≠ [])) next ps.s.length O.fuel [path])))))) ∧
  (∀ (P E M : Type) (F : GFields) (O : GOps P E M) (follow : Bool) (m : Option M) (dirOnly : Bool)
    (next : Sel P) (pos : Nat),
    (∀ n, recStack F O follow m dirOnly next pos n [] = ⟨[], none⟩) ∧
    (∀ p st, recStack F O follow m dirOnly next pos 0 (p :: st) = ⟨[], some .modelFuel⟩) ∧
    (∀ n p st, recStack F O follow m dirOnly next pos (n + 1) (p :: st) =
      pyCase (O.scandir p)
        (fun e => if isOSErr e then recStack F O follow m dirOnly next pos n st else ⟨[], some e⟩)
        fun l =>
          let r := recEnts F O follow m dirOnly next pos l.1 l.2
          if r.1.exc = none then r.1.seq (recStack F O follow m dirOnly next pos n (r.2.reverse ++ st))
          else r.1) ∧
    (∀ stop, recEnts F O follow m dirOnly next pos [] stop = (⟨[], stop⟩, [])) ∧
    (∀ entry name epath es stop,
      recEnts F O follow m dirOnly next pos ((entry, name, epath) :: es) stop =
        let cont : Bool → GRun P × List P := fun d =>
          if d || !dirOnly then
            pyCase (O.stringify epath) (fun e => (⟨[], some e⟩, [])) fun s =>
            pyCase (if dirOnly then O.concat epath F.sep else .ok epath) (fun e => (⟨[], some e⟩, [])) fun ep =>
            pyCase (m.elim (.ok true) (fun mm => O.mt mm s (some pos))) (fun e => (⟨[], some e⟩, [])) fun mb =>
              let r : GRun P :=
                if mb then (if dirOnly then pyCase (next ep true) GRun.raise id else ⟨[ep], none⟩)
                else ⟨[], none⟩
              if r.exc = none then
                let rr := recEnts F O follow m dirOnly next pos es stop
                (⟨r.ys ++ rr.1.ys, rr.1.exc⟩, (if d then [ep] else []) ++ rr.2)
              else (r, [])
          else recEnts F O follow m dirOnly next pos es stop
        pyCase (O.isDir entry (some follow)) (fun e => if isOSErr e then cont false else (⟨[], some e⟩, [])) cont))

theorem recursiveSel_eq {P E M : Type} (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P))
    (part : S) (rest : List S) :
    recursiveSel F O sr part rest =
      (let rest1 := rest.dropWhile (fun p => decide (p = [42, 42]))
       let follow := decide (F.recur ≠ .noSym)
       let spl : S → Bool := fun p => decide (p = [] ∨ p = [46] ∨ p = [46, 46])
       let part2 :=
         if follow then part ++ (rest1.takeWhile (fun p => !spl p)).flatMap (fun p => F.sep ++ p) else part
       let rest2 := if follow then rest1.dropWhile (fun p => !spl p) else rest1
       do
        let m : Option M ← if part2 = [42, 42] then pure none else some <$> gCompile F O part2 none
        let next ← sr rest2
        return fun path ex => .ok (recRun F O follow m (decide (rest2 ≠ [])) next path ex)) := by
  simp only [recursiveSel, dropStars_eq]
  by_cases hf : F.recur = .noSym
  · simp [hf]
  · simp [hf, recLoop_eq]

theorem recursiveSelSpec_proven : RecursiveSelSpec := by
  refine ⟨fun P E M F O sr part rest => ?_, fun P E M F O follow m dirOnly next pos =>
    ⟨fun n => ?_, fun p st => rfl, fun n p st => rfl, fun stop => rfl, fun entry name epath es stop => rfl⟩⟩
  · intro rest1 follow spl part2 rest2
    have key : recursiveSel F O sr part rest = (do
        let m : Option M ← if part2 = [42, 42] then pure none else some <$> gCompile F O part2 none
        let next ← sr rest2
        return fun path ex => .ok (recRun F O follow m (decide (rest2 ≠ [])) next path ex)) :=
      recursiveSel_eq F O sr part rest
    rw [key]
    refine ⟨fun hp e he => ?_, fun m hm => ⟨fun e he => ?_, fun next hn => ?_⟩⟩
    · simp [hp, he, bind, Except.bind, Functor.map, Except.map]
    · rcases hm with ⟨hp, rfl⟩ | ⟨mm, hp, hc, rfl⟩
      · simp [hp, he, bind, Except.bind, pure, Except.pure]
      · simp [hp, hc, he, bind, Except.bind, Functor.map, Except.map]
    · rcases hm with ⟨hp, rfl⟩ | ⟨mm, hp, hc, rfl⟩
      · simp only [hp, ite_true, hn, bind, Except.bind, pure, Except.pure]
        rfl
      · simp only [hp, ite_false, hc, hn, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
        rfl
  · cases n <;> rfl

/-! ### `selector` -/

theorem specialSel_congr {P E M : Type} (F : GFields) (O : GOps P E M) (sr1 sr2 : List S → Py (Sel P))
    (part : S) (rest : List S) (h : ∀ l : List S, l.length ≤ rest.length → sr1 l = sr2 l) :
    specialSel F O sr1 part rest = specialSel F O sr2 part rest := by
  simp only [specialSel, h rest (Nat.le_refl _)]

theorem wildcardSel_congr {P E M : Type} (F : GFields) (O : GOps P E M) (sr1 sr2 : List S → Py (Sel P))
    (part : S) (rest : List S) (h : ∀ l : List S, l.length ≤ rest.length → sr1 l = sr2 l) :
    wildcardSel F O sr1 part rest = wildcardSel F O sr2 part rest := by
  simp only [wildcardSel, h rest (Nat.le_refl _)]

theorem literalSel_congr {P E M : Type} (F : GFields) (O : GOps P E M) (sr1 sr2 : List S → Py (Sel P))
    (part : S) (rest : List S) (h : ∀ l : List S, l.length ≤ rest.length → sr1 l = sr2 l) :
    literalSel F O sr1 part rest = literalSel F O sr2 part rest := by
  have hl := litLoop_len F.sep part rest
  simp only [literalSel, h _ hl]

theorem dropWhile_len {α : Type} (p : α → Bool) (l : List α) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix p).length_le

theorem recursiveSel_congr {P E M : Type} (F : GFields) (O : GOps P E M) (sr1 sr2 : List S → Py (Sel P))
    (part : S) (rest : List S) (h : ∀ l : List S, l.length ≤ rest.length → sr1 l = sr2 l) :
    recursiveSel F O sr1 part rest = recursiveSel F O sr2 part rest := by
  rw [recursiveSel_eq, recursiveSel_eq]
  have h1 := dropWhile_len (fun p : S => decide (p = [42, 42])) rest
  by_cases hf : F.recur = .noSym
  · simp only [hf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
      h _ h1]
  · have h2 := dropWhile_len (fun p : S => !decide (p = [] ∨ p = [46] ∨ p = [46, 46]))
      (rest.dropWhile (fun p : S => decide (p = [42, 42])))
    simp only [hf, ne_eq, not_false_eq_true, decide_true, ite_true, h _ (Nat.le_trans h2 h1)]

theorem selector_cons {P E M : Type} (F : GFields) (O : GOps P E M) (part : S) (rest : List S) :
    selector F O (part :: rest) =
      if F.recur.truth ∧ part = [42, 42] then recursiveSel F O (selector F O) part rest
      else if isSpecial part then specialSel F O (selector F O) part rest
      else if ¬ F.pedantic ∧ magicSearch part = none then literalSel F O (selector F O) part rest
      else wildcardSel F O (selector F O) part rest := by
  rw [selector]
  have h : ∀ l : List S, l.length ≤ rest.length →
      (fun l => if _h : l.length ≤ rest.length then selector F O l else .error .modelFuel) l =
        selector F O l := by
    intro l hl; simp only [hl, dite_true]
  rw [recursiveSel_congr F O _ _ part rest h, specialSel_congr F O _ _ part rest h,
    literalSel_congr F O _ _ part rest h, wildcardSel_congr F O _ _ part rest h]

/-- `selector(parts)`, `Lib/glob.py:385-400`, for every globber and every list of parts (reversed:
its head is `parts[-1]`): no parts gives `select_exists`; otherwise the last part is popped and
`'**'` with a true `self.recursive` goes to `recursive_selector`, else `''`, `'.'`, `'..'` to
`special_selector`, else a part without `*`, `?`, `[` (when not `case_pedantic`) to
`literal_selector`, else `wildcard_selector`, each called with the part and the rest (and
`self.selector` for the next parts). -/
def SelectorSpec : Prop :=
  ∀ (P E M : Type) (F : GFields) (O : GOps P E M),
    selector F O [] = .ok (fun path ex => .ok (selectExists O path ex)) ∧
    ∀ part rest,
      (F.recur ≠ .no → part = [42, 42] →
        selector F O (part :: rest) = recursiveSel F O (selector F O) part rest) ∧
      (¬ (F.recur ≠ .no ∧ part = [42, 42]) → (part = [] ∨ part = [46] ∨ part = [46, 46]) →
        selector F O (part :: rest) = specialSel F O (selector F O) part rest) ∧
      (¬ (F.recur ≠ .no ∧ part = [42, 42]) → ¬ (part = [] ∨ part = [46] ∨ part = [46, 46]) →
        F.pedantic = false → ¬ (42 ∈ part ∨ 63 ∈ part ∨ 91 ∈ part) →
        selector F O (part :: rest) = literalSel F O (selector F O) part rest) ∧
      (¬ (F.recur ≠ .no ∧ part = [42, 42]) → ¬ (part = [] ∨ part = [46] ∨ part = [46, 46]) →
        (F.pedantic = true ∨ (42 ∈ part ∨ 63 ∈ part ∨ 91 ∈ part)) →
        selector F O (part :: rest) = wildcardSel F O (selector F O) part rest)

theorem magicSearch_none_iff (p : S) : magicSearch p = none ↔ ¬ (42 ∈ p ∨ 63 ∈ p ∨ 91 ∈ p) := by
  rw [magicSearch_none, litP]
  rw [any_isMagic]
  simp

theorem selectorSpec_proven : SelectorSpec := by
  intro P E M F O
  refine ⟨by rw [selector], fun part rest => ⟨fun hr hp => ?_, fun hn hs => ?_, fun hn hs hped hm => ?_,
    fun hn hs hw => ?_⟩⟩
  · rw [selector_cons, truth_eq]; simp [hr, hp]
  · rw [selector_cons, truth_eq, isSpecial_eq]
    have : ¬ (decide (F.recur ≠ .no) = true ∧ part = [42, 42]) := by simpa using hn
    simp only [this, ite_false, hs, decide_true, ite_true]
  · rw [selector_cons, truth_eq, isSpecial_eq]
    have : ¬ (decide (F.recur ≠ .no) = true ∧ part = [42, 42]) := by simpa using hn
    have hm' := (magicSearch_none_iff part).2 hm
    simp only [this, ite_false, hs, decide_false, Bool.false_eq_true, hped, hm', not_false_eq_true,
      and_self, ite_true]
  · rw [selector_cons, truth_eq, isSpecial_eq]
    have : ¬ (decide (F.recur ≠ .no) = true ∧ part = [42, 42]) := by simpa using hn
    have hl : ¬ (¬ F.pedantic = true ∧ magicSearch part = none) := by
      rintro ⟨h1, h2⟩
      rcases hw with h | h
      · exact h1 h
      · exact (magicSearch_none_iff part).1 h2 h
    simp only [this, ite_false, hs, decide_false, Bool.false_eq_true, hl]

/-! ### `__init__` -/

/-- `_GlobberBase.__init__(sep, case_sensitive, case_pedantic=False, recursive=False)`,
`Lib/glob.py:347-351`: the four attributes are the arguments, with `case_pedantic` false and
`recursive` false by default; so a globber made with the defaults (as `Path.match` makes one) treats
`'**'` as a wildcard part (no recursion) and selects a part without `*`, `?`, `[` literally, while
`case_pedantic=True` sends such a part to `wildcard_selector`, and `recursive` decides `'**'`. -/
def InitSpec : Prop :=
  (∀ (sep : S) (cs ped : Bool) (rec : Recur),
    GFields.init sep cs ped rec = { sep := sep, cs := cs, pedantic := ped, recur := rec }) ∧
  (∀ (sep : S) (cs : Bool), GFields.init sep cs = { sep := sep, cs := cs, pedantic := false, recur := .no }) ∧
  (∀ (P E M : Type) (O : GOps P E M) (sep : S) (cs : Bool) (rest : List S),
    selector (GFields.init sep cs) O ([42, 42] :: rest) =
      wildcardSel (GFields.init sep cs) O (selector (GFields.init sep cs) O) [42, 42] rest) ∧
  (∀ (P E M : Type) (O : GOps P E M) (sep : S) (cs : Bool) (part : S) (rest : List S),
    ¬ (part = [] ∨ part = [46] ∨ part = [46, 46]) → ¬ (42 ∈ part ∨ 63 ∈ part ∨ 91 ∈ part) →
    selector (GFields.init sep cs) O (part :: rest) =
      literalSel (GFields.init sep cs) O (selector (GFields.init sep cs) O) part rest) ∧
  (∀ (P E M : Type) (O : GOps P E M) (sep : S) (cs : Bool) (rec : Recur) (part : S) (rest : List S),
    ¬ (part = [] ∨ part = [46] ∨ part = [46, 46]) →
    selector (GFields.init sep cs true rec) O (part :: rest) =
      if rec ≠ .no ∧ part = [42, 42] then
        recursiveSel (GFields.init sep cs true rec) O (selector (GFields.init sep cs true rec) O) part rest
      else wildcardSel (GFields.init sep cs true rec) O (selector (GFields.init sep cs true rec) O) part rest)

theorem initSpec_proven : InitSpec := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun P E M O sep cs rest => ?_,
    fun P E M O sep cs part rest hs hm => ?_, fun P E M O sep cs rec part rest hs => ?_⟩
  · exact ((selectorSpec_proven P E M _ O).2 [42, 42] rest).2.2.2 (by simp [GFields.init])
      (by simp) (Or.inr (Or.inl (by simp)))
  · exact ((selectorSpec_proven P E M _ O).2 part rest).2.2.1
      (by simp [GFields.init]) hs rfl hm
  · by_cases hr : rec ≠ .no ∧ part = [42, 42]
    · rw [if_pos hr]
      exact ((selectorSpec_proven P E M _ O).2 part rest).1 (by simpa [GFields.init] using hr.1) hr.2
    · rw [if_neg hr]
      exact ((selectorSpec_proven P E M _ O).2 part rest).2.2.2 (by simpa [GFields.init] using hr) hs
        (Or.inl rfl)

/-! ### `_StringGlobber.scandir` -/

theorem mapM_err {α β : Type} (f : α → Py β) : ∀ (pre : List α) (e : α) (post : List α) (x : PyExc),
    (∀ y ∈ pre, ∃ t, f y = .ok t) → f e = .error x → (pre ++ e :: post).mapM f = .error x
  | [], e, post, x, _, he => by simp [List.mapM_cons, he, bind, Except.bind]
  | y :: pre, e, post, x, hp, he => by
    obtain ⟨t, ht⟩ := hp y (by simp)
    have ih := mapM_err f pre e post x (fun z hz => hp z (by simp [hz])) he
    simp only [List.cons_append, List.mapM_cons, ht, bind, Except.bind]
    rw [ih]

/-- Two lists of the same length whose items are pairwise related. -/
inductive Pair2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pair2 R [] []
  | cons {a : α} {b : β} {l : List α} {m : List β} : R a b → Pair2 R l m → Pair2 R (a :: l) (b :: m)

theorem mapM_ok {α β : Type} (f : α → Py β) : ∀ (l : List α) (ts : List β),
    Pair2 (fun y t => f y = .ok t) l ts → l.mapM f = .ok ts
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | y :: l, t :: ts, h => by
    cases h with
    | cons h1 h2 =>
      simp only [List.mapM_cons, h1, bind, Except.bind, mapM_ok f l ts h2, pure, Except.pure]

/-- `_StringGlobber.scandir(path)`, `Lib/glob.py:544-549`, for every file system and `str` or
`bytes` path: the path conversion's error (`os.scandir`'s `path_converter`: NUL, an unencodable
`str`) is raised; `opendir(3)` failing raises its `OSError`; otherwise `list(scandir_it)` makes the
entries in order, so a failing entry construction (decoding the name, then the joined path, for a
`str` path) or a failed `readdir` (after the entries) raises out of `scandir` itself, before
anything is iterated; else the generator gives `(entry, entry.name, entry.path)` for every entry in
order and cannot raise, `entry.name` being the `d_name` (bytes, or decoded for a `str` path) and
`entry.path` the path's bytes, `/` unless they are empty or already end with `/`, then the name
(decoded for a `str` path). -/
def StrScandirSpec : Prop :=
  ∀ (so : SOs) (path : PV),
    (∀ e, pathConv "scandir" (.val path) = .error e → strScandir so path = .error e) ∧
    (∀ w b, pathConv "scandir" (.val path) = .ok (w, b) →
      let jn : List Nat → List Nat := fun nm =>
        b ++ (if b ≠ [] ∧ b.getLast? ≠ some 47 then [47] else []) ++ nm
      (∀ n, so.scandir b = .error n → strScandir so path = .error (oserr n)) ∧
      (∀ ents stop, so.scandir b = .ok (ents, stop) →
        (path.isb = true → strScandir so path =
          match stop with
          | some n => .error (oserr n)
          | none => .ok (ents.map (fun e => (e, ⟨true, e.name⟩, ⟨true, jn e.name⟩)), none)) ∧
        (path.isb = false →
          (∀ pre e post x, ents = pre ++ e :: post →
            (∀ y ∈ pre, (∃ a, fsdec y.name = .ok a) ∧ ∃ a, fsdec (jn y.name) = .ok a) →
            (fsdec e.name = .error x ∨ (∃ a, fsdec e.name = .ok a) ∧ fsdec (jn e.name) = .error x) →
            strScandir so path = .error x) ∧
          (∀ ds : List (S × S),
            Pair2 (fun e d => fsdec e.name = .ok d.1 ∧ fsdec (jn e.name) = .ok d.2) ents ds →
            strScandir so path =
              match stop with
              | some n => .error (oserr n)
              | none => .ok ((ents.zip ds).map (fun ed => (ed.1, ⟨false, ed.2.1⟩, ⟨false, ed.2.2⟩)), none)))))

theorem forall2_zip_map {α β γ : Type} (R : α → β → Prop) (f : α → β → γ) (g : α → Py γ)
    (hg : ∀ a b, R a b → g a = .ok (f a b)) : ∀ (l : List α) (ds : List β), Pair2 R l ds →
    Pair2 (fun y t => g y = .ok t) l ((l.zip ds).map (fun ed => f ed.1 ed.2))
  | [], [], _ => Pair2.nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: ds, h => by
    cases h with
    | cons h1 h2 =>
      exact Pair2.cons (hg a b h1) (forall2_zip_map R f g hg l ds h2)

theorem strScandirSpec_proven : StrScandirSpec := by
  intro so path
  refine ⟨fun e he => ?_, fun w b hc => ?_⟩
  · simp [strScandir, he, bind, Except.bind]
  · intro jn
    have hj : ∀ nm, joinPF b nm = jn nm := fun _ => rfl
    refine ⟨fun n hn => ?_, fun ents stop hs => ⟨fun hb => ?_, fun hb => ⟨fun pre e post x he hp hx => ?_,
      fun ds hds => ?_⟩⟩⟩
    · simp [strScandir, hc, hn, bind, Except.bind]
    · have hm : ents.mapM (mkEntry path.isb b) =
          .ok (ents.map (fun e => (e, ⟨true, e.name⟩, ⟨true, jn e.name⟩))) := by
        apply mapM_ok
        have hall : ∀ l : List SEnt, Pair2 (fun y t => mkEntry path.isb b y = .ok t) l
            (l.map (fun e => (e, ⟨true, e.name⟩, ⟨true, jn e.name⟩))) := by
          intro l
          induction l with
          | nil => exact Pair2.nil
          | cons a l ih => exact Pair2.cons (by simp only [mkEntry, hb, hj, ite_true]) ih
        exact hall ents
      simp only [strScandir, hc, hs, hm, bind, Except.bind, pure, Except.pure]
      cases stop <;> rfl
    · have hm : ents.mapM (mkEntry path.isb b) = .error x := by
        rw [he]
        apply mapM_err
        · intro y hy
          obtain ⟨⟨a1, h1⟩, a2, h2⟩ := hp y hy
          exact ⟨(y, ⟨false, a1⟩, ⟨false, a2⟩), by simp only [mkEntry, hb, hj, h1, h2,
            Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]⟩
        · rcases hx with h | ⟨⟨a, h1⟩, h2⟩
          · simp only [mkEntry, hb, h, Bool.false_eq_true, ite_false, bind, Except.bind]
          · simp only [mkEntry, hb, hj, h1, h2, Bool.false_eq_true, ite_false, bind, Except.bind]
      simp only [strScandir, hc, hs, hm, bind, Except.bind]
    · have hm : ents.mapM (mkEntry path.isb b) =
          .ok ((ents.zip ds).map (fun ed => (ed.1, ⟨false, ed.2.1⟩, ⟨false, ed.2.2⟩))) := by
        apply mapM_ok
        apply forall2_zip_map _ (fun e d => (e, (⟨false, d.1⟩ : PV), (⟨false, d.2⟩ : PV))) _ _ ents ds hds
        intro a d hd
        simp only [mkEntry, hb, hj, hd.1, hd.2, Bool.false_eq_true, ite_false, bind, Except.bind,
          pure, Except.pure]
      simp only [strScandir, hc, hs, hm, bind, Except.bind, pure, Except.pure]
      cases stop <;> rfl

end PyLean.TextLibs.Glob
