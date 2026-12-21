import PyLean.CoreLibs.Warn.Capi

/-!
Properties of the C API of Python/_warnings.c (`Capi.lean`), CPython 3.15.2: each entry point
against the Python-level function its documentation names (`warnings.warn`, whose C model is
`cWarn`, and `warnings.warn_explicit`, `cWarnExplicit`), with the decoding and formatting errors
in source order; `get_source_line` against `str.splitlines()`; the fork hooks; the unawaited
coroutine warnings.
-/

namespace PyLean.CoreLibs.Warn

open PyLean

/-! ## fork -/

/-- After `os.fork()` from thread `t`, the child's warnings lock is the parent's (owner and
recursion level) when `t` held it, and free otherwise; so the child can always take it (it never
inherits a lock owned by a thread that does not exist in the child), and the static flag is
cleared. -/
def ForkSpec : Prop :=
  ∀ (t : Nat) (l : LockSt),
    forkChild t l = (if l.owner = some t then l else ⟨none, 0⟩) ∧
    (cAcquire t (forkChild t l)).isSome = true ∧
    (cAfterFork (cBeforeFork t l) t l).2 = false

theorem fork_proven : ForkSpec := by
  intro t l
  obtain ⟨o, lv⟩ := l
  cases o with
  | none => simp [forkChild, cAfterFork, cBeforeFork, cAcquire]
  | some u =>
    by_cases h : u = t
    · subst h; simp [forkChild, cAfterFork, cBeforeFork, cAcquire]
    · simp [forkChild, cAfterFork, cBeforeFork, cAcquire, h]

/-! ## `get_source_line` -/

/-- A line of `str.splitlines(True)` without its line break (`\r\n` or one `Unaw.isLB`
character). -/
def dropEnd (l : List Char) : List Char :=
  match l.reverse with
  | '\n' :: '\r' :: r => r.reverse
  | c :: r => if Unaw.isLB c then r.reverse else l
  | [] => []

theorem dropEnd_noLB (cur : List Char) (h : ∀ c ∈ cur, Unaw.isLB c = false) : dropEnd cur = cur := by
  unfold dropEnd
  cases hr : cur.reverse with
  | nil => simp at hr; simp [hr]
  | cons c r =>
    have hc : c ∈ cur := by rw [← List.mem_reverse, hr]; exact List.mem_cons_self
    have hlb := h c hc
    have hcur : cur = (c :: r).reverse := by rw [← hr, List.reverse_reverse]
    split
    · simp_all [Unaw.isLB]
    · rename_i c' r' heq
      injection heq with h1 h2
      subst h1; subst h2
      simp [hlb, hcur]
    · simp_all

theorem dropEnd_append_lb (cur : List Char) (c : Char) (h : ∀ x ∈ cur, Unaw.isLB x = false)
    (hc : Unaw.isLB c = true) : dropEnd (cur ++ [c]) = cur := by
  unfold dropEnd
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  cases hr : cur.reverse with
  | nil =>
    have h0 : cur = [] := by simpa using hr
    subst h0
    split
    · rename_i r' heq; injection heq with h1 h2; cases h2
    · rename_i c' r' heq; injection heq with h1 h2; subst h1; subst h2; simp [hc]
    · rename_i heq; cases heq
  | cons d r =>
    have hd : d ∈ cur := by rw [← List.mem_reverse, hr]; exact List.mem_cons_self
    have hdlb := h d hd
    have hcur : cur = (d :: r).reverse := by rw [← hr, List.reverse_reverse]
    split
    · rename_i r' heq
      injection heq with h1 h2; injection h2 with h3 h4
      subst h3; simp [Unaw.isLB] at hdlb
    · rename_i c' r' heq
      injection heq with h1 h2; subst h1; subst h2
      simp [hc, hcur]
    · rename_i heq; cases heq

theorem dropEnd_crlf (cur : List Char) : dropEnd (cur ++ ['\r', '\n']) = cur := by
  unfold dropEnd
  rw [List.reverse_append]
  simp

/-- `str.splitlines()` is `str.splitlines(True)` with each line's break removed. -/
theorem splitNoEnds_eq : ∀ (n : Nat) (cs cur : List Char), cs.length ≤ n →
    (∀ c ∈ cur, Unaw.isLB c = false) →
    splitNoEnds cs cur = (Unaw.splitKeepAux cs cur).map dropEnd
  | _, [], cur, _, h => by
    simp only [splitNoEnds, Unaw.splitKeepAux]
    split <;> simp [dropEnd_noLB cur h]
  | 0, _ :: _, _, hl, _ => by simp at hl
  | n + 1, c :: cs, cur, hl, h => by
    simp only [List.length_cons] at hl
    by_cases hcrlf : ∃ ds, c = '\r' ∧ cs = '\n' :: ds
    · obtain ⟨ds, rfl, rfl⟩ := hcrlf
      simp only [splitNoEnds, Unaw.splitKeepAux, List.map_cons, dropEnd_crlf]
      rw [splitNoEnds_eq n ds [] (by simp at hl; omega) (by simp)]
    · have e1 : splitNoEnds (c :: cs) cur =
          if Unaw.isLB c then cur :: splitNoEnds cs [] else splitNoEnds cs (cur ++ [c]) := by
        rw [splitNoEnds.eq_def]
        split
        · rename_i heq; cases heq
        · rename_i heq
          injection heq with h1 h2
          exact absurd ⟨_, h1, h2⟩ hcrlf
        · rename_i heq; injection heq with h1 h2; subst h1; subst h2; rfl
      have e2 : Unaw.splitKeepAux (c :: cs) cur =
          if Unaw.isLB c then (cur ++ [c]) :: Unaw.splitKeepAux cs [] else Unaw.splitKeepAux cs (cur ++ [c]) := by
        rw [Unaw.splitKeepAux.eq_def]
        split
        · rename_i heq; cases heq
        · rename_i heq
          injection heq with h1 h2
          exact absurd ⟨_, h1, h2⟩ hcrlf
        · rename_i heq; injection heq with h1 h2; subst h1; subst h2; rfl
      rw [e1, e2]
      by_cases hlb : Unaw.isLB c = true
      · simp only [hlb, ite_true, List.map_cons, dropEnd_append_lb cur c h hlb]
        rw [splitNoEnds_eq n cs [] (by omega) (by simp)]
      · simp only [hlb, Bool.false_eq_true, ite_false]
        apply splitNoEnds_eq n cs (cur ++ [c]) (by omega)
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact h x hx
        · subst hx; simpa using hlb

/-- The module name `get_source_line` passes: `__spec__.name` when `__spec__` is present and has
a `name` that is not `None` (a missing `name`, or an `AttributeError` from it, falls back; another
error propagates), else `__name__`; `.ok none` when there is neither. -/
def nmSpec (G : GsEnv) : Py (Option NmO) :=
  let byName : Py (Option NmO) := match G.name with
    | .val n => .ok (some n)
    | .missing => .ok none
    | .raises e => .error e
  match G.spec with
  | .raises e => .error e
  | .missing => byName
  | .val s => (optAttr G.hier s).bind fun r => match r with
    | some (.str x) => .ok (some (.str x))
    | some (.obj k) => .ok (some (.obj k))
    | _ => byName

/-- Line `lineno` (from 1) of `source.splitlines(True)` without its line break, `None` out of
range. -/
def lineSpec (src : String) (lineno : Int) : Option String :=
  if lineno < 1 then none
  else ((Unaw.splitKeep src.toList)[(lineno - 1).toNat]?).map (fun l => String.ofList (dropEnd l))

/-- `get_source_line(module_globals, lineno)`: `_bless_my_loader(module_globals)` first (its
exception propagates); then the module name (`nmSpec`), and with none the result is `None` before
the loader's `get_source` is looked up; a lookup error other than an `AttributeError` propagates;
`get_source(name)` raising an `ImportError` (or subclass) gives `None`, any other exception
propagates; a `None` source gives `None`; a source that is not a str raises `TypeError`;
otherwise the result is `lineSpec source lineno`. -/
def GetSourceLineSpec : Prop :=
  ∀ (G : GsEnv) (lineno : Int),
    cGetSourceLine G lineno =
      (G.bless.bind fun loader => (nmSpec G).bind fun o => match o with
        | none => .ok none
        | some mn => (optAttr G.hier loader).bind fun g => match g with
          | none => .ok none
          | some getSource => match getSource mn with
            | .error e => if isA G.hier e "ImportError" then .ok none else .error e
            | .ok .none => .ok none
            | .ok (.obj tp) => .error (mustBeStr tp)
            | .ok (.str src) => .ok (lineSpec src lineno))

theorem cModName_eq (G : GsEnv) : cModName G = nmSpec G := by
  obtain ⟨H, bless, spec, name⟩ := G
  unfold cModName nmSpec
  cases spec with
  | raises e => rfl
  | missing => cases name <;> rfl
  | val sp =>
    simp only [Except.map, Except.bind]
    cases optAttr H sp with
    | error e => rfl
    | ok r =>
      rcases r with _ | (_ | x | k) <;> simp only <;> cases name <;> rfl

theorem lineSpec_eq (src : String) (lineno : Int) :
    (let ls := splitNoEnds src.toList []
     if lineno < 1 ∨ lineno > ls.length then (Except.ok none : Py (Option String))
     else .ok (some (String.ofList (ls.getD (lineno - 1).toNat [])))) = .ok (lineSpec src lineno) := by
  have hsplit : splitNoEnds src.toList [] = (Unaw.splitKeep src.toList).map dropEnd :=
    splitNoEnds_eq _ src.toList [] (Nat.le_refl _) (by simp)
  simp only [hsplit, List.length_map, lineSpec]
  generalize Unaw.splitKeep src.toList = L
  by_cases h1 : lineno < 1
  · simp [h1]
  · by_cases h2 : lineno > (L.length : Int)
    · have hge : L.length ≤ (lineno - 1).toNat := by omega
      generalize (lineno - 1).toNat = i at hge
      rw [if_pos (Or.inr h2), if_neg h1, List.getElem?_eq_none hge]
      rfl
    · have hlt : (lineno - 1).toNat < L.length := by omega
      generalize (lineno - 1).toNat = i at hlt
      rw [if_neg (by omega), if_neg h1, List.getElem?_eq_getElem hlt]
      simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt]

theorem getSourceLine_proven : GetSourceLineSpec := by
  intro G lineno
  unfold cGetSourceLine
  rw [cModName_eq]
  cases G.bless with
  | error e => rfl
  | ok loader =>
    simp only [Except.bind]
    cases nmSpec G with
    | error e => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some mn =>
        simp only
        cases optAttr G.hier loader with
        | error e => rfl
        | ok g =>
          cases g with
          | none => rfl
          | some gs =>
            simp only
            cases gs mn with
            | error e => rfl
            | ok so =>
              cases so with
              | none => rfl
              | obj tp => rfl
              | str src => exact lineSpec_eq src lineno

/-! ## The `do_warn` family -/

theorem ssize_ok (s : Int) (h1 : -ssizeMax - 1 ≤ s) (h2 : s ≤ ssizeMax) :
    ¬ (s > ssizeMax ∨ s < -ssizeMax - 1) := by omega

/-- C `warnings.warn(text, category, s)` for a category the call accepts and `s` within
`Py_ssize_t`: `setup_context` with no prefixes, then `warn_explicit`. -/
theorem cWarn_cls (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (t : String)
    (k : Nat) (n fq : String) (s : Int) (h1 : -ssizeMax - 1 ≤ s) (h2 : s ≤ ssizeMax) :
    cWarn W E K fs ver (.str t .own) (.cls k n fq true) s (.tuple []) =
      finish ((cSetup W s none).map (fun x => (k, x))) W (.str t .own)
        (fun call reg => cWarnExplicit E K fs ver call reg) (onceReg K.once) := by
  unfold cWarn cWarnSetup
  simp only [ssize_ok s h1 h2, if_false]
  simp [bind, Except.bind, pure, Except.pure, cGetCategory, Except.map, cSetup]

/-- `warn_unicode(category, message, s, source)` is C `warnings.warn(message, category, s,
source=source)` with `RuntimeWarning` (`rw`) for a `NULL` category, for every `Py_ssize_t`
stack level (counted from the Python frame running the C caller) and every category (nothing
checks it is a Warning subclass, so it is passed as `warnings.warn` passes an accepted one:
`n` and `fq` are any names). The result records `source` exactly when the warning was shown
through `_showwarnmsg`. -/
def WarnUnicodeSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (cat : Option Nat)
    (t : String) (s : Int) (src : Option Nat) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    warnUnicode rw W E K fs ver cat t s src =
      withSrc E src (cWarn W E K fs ver (.str t .own) (.cls (cat.getD rw) n fq true) s (.tuple []))

theorem warnUnicode_proven : WarnUnicodeSpec := by
  intro rw W E K fs ver cat t s src n fq h1 h2
  rw [cWarn_cls W E K fs ver t _ n fq s h1 h2]
  cases cat <;> rfl

/-- `PyErr_WarnEx(category, text, s)`: a `text` that is not UTF-8 fails with the strict decoder's
`UnicodeDecodeError` before anything else runs; otherwise it is C `warnings.warn(text, category or
RuntimeWarning, s)` with no `source`. -/
def PyErrWarnExSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (cat : Option Nat)
    (text : List Nat) (s : Int) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    pyErrWarnEx rw W E K fs ver cat text s =
      match UnicodeObj.utf8Decode text .strict with
      | .error e => errC K e
      | .ok t => withSrc E none (cWarn W E K fs ver (.str (UnicodeObj.toLeanString t) .own)
          (.cls (cat.getD rw) n fq true) s (.tuple []))

theorem pyErrWarnEx_proven : PyErrWarnExSpec := by
  intro rw W E K fs ver cat text s n fq h1 h2
  unfold pyErrWarnEx fromCStr
  cases UnicodeObj.utf8Decode text .strict with
  | error e => rfl
  | ok t => exact warnUnicode_proven rw W E K fs ver cat _ s none n fq h1 h2

/-- `PyUnicode_FromFormatV` for the conversions modelled: a non-ASCII byte anywhere in the
format string fails first (naming the first such byte, before any `%R` / `%S` runs); otherwise
the conversions in order, the first raising `str()` / `repr()` propagating, the text the
concatenation. -/
def fmtSpec (ps : List FPiece) : Py String :=
  match (ps.flatMap FPiece.lits).find? (fun b => decide (128 ≤ b)) with
  | some b => .error (nonAsciiErr b)
  | none => (ps.mapM fmtStep).map String.join

theorem fmtLoop_eq : ∀ (ps : List FPiece) (acc : String),
    fmtLoop ps acc = (ps.mapM fmtStep).map (fun ts => acc ++ String.join ts)
  | [], acc => by simp [fmtLoop, List.mapM_nil, Except.map, pure, Except.pure]
  | p :: ps, acc => by
    simp only [fmtLoop, List.mapM_cons]
    cases fmtStep p with
    | error e => rfl
    | ok t =>
      simp only [bind, Except.bind]
      rw [fmtLoop_eq ps (acc ++ t)]
      cases ps.mapM fmtStep with
      | error e => rfl
      | ok ts => simp [Except.map, pure, Except.pure, String.join_cons, String.append_assoc]

theorem fromFormat_eq (ps : List FPiece) : fromFormat ps = fmtSpec ps := by
  unfold fromFormat fmtSpec
  cases (ps.flatMap FPiece.lits).find? (fun b => decide (128 ≤ b)) with
  | some b => rfl
  | none =>
    simp only
    rw [fmtLoop_eq]; cases ps.mapM fmtStep <;> simp [Except.map]

/-- `_PyErr_WarnFormatV(source, category, s, format, args)`: the formatting errors of `fmtSpec`
before anything else; otherwise C `warnings.warn(message, category or RuntimeWarning, s,
source=source)`. -/
def WarnFormatVSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (src : Option Nat)
    (cat : Option Nat) (s : Int) (ps : List FPiece) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    warnFormatV rw W E K fs ver src cat s ps =
      match fmtSpec ps with
      | .error e => errC K e
      | .ok t => withSrc E src (cWarn W E K fs ver (.str t .own) (.cls (cat.getD rw) n fq true) s (.tuple []))

theorem warnFormatV_proven : WarnFormatVSpec := by
  intro rw W E K fs ver src cat s ps n fq h1 h2
  unfold warnFormatV
  rw [fromFormat_eq]
  cases fmtSpec ps with
  | error e => rfl
  | ok t => exact warnUnicode_proven rw W E K fs ver cat t s src n fq h1 h2

/-- `PyErr_WarnFormat(category, s, format, ...)`: `fmtSpec`'s errors, else C
`warnings.warn(message, category or RuntimeWarning, s)` with no `source`. -/
def PyErrWarnFormatSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (cat : Option Nat) (s : Int) (ps : List FPiece) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    pyErrWarnFormat rw W E K fs ver cat s ps =
      match fmtSpec ps with
      | .error e => errC K e
      | .ok t => withSrc E none (cWarn W E K fs ver (.str t .own) (.cls (cat.getD rw) n fq true) s (.tuple []))

theorem pyErrWarnFormat_proven : PyErrWarnFormatSpec := by
  intro rw W E K fs ver cat s ps n fq h1 h2
  exact warnFormatV_proven rw W E K fs ver none cat s ps n fq h1 h2

/-- `_PyErr_WarnFormat(source, category, s, format, ...)`: `fmtSpec`'s errors, else C
`warnings.warn(message, category or RuntimeWarning, s, source=source)`. -/
def PrivWarnFormatSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (src : Option Nat)
    (cat : Option Nat) (s : Int) (ps : List FPiece) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    privWarnFormat rw W E K fs ver src cat s ps =
      match fmtSpec ps with
      | .error e => errC K e
      | .ok t => withSrc E src (cWarn W E K fs ver (.str t .own) (.cls (cat.getD rw) n fq true) s (.tuple []))

theorem privWarnFormat_proven : PrivWarnFormatSpec := by
  intro rw W E K fs ver src cat s ps n fq h1 h2
  exact warnFormatV_proven rw W E K fs ver src cat s ps n fq h1 h2

/-- `PyErr_ResourceWarning(source, s, format, ...)`: `fmtSpec`'s errors, else C
`warnings.warn(message, ResourceWarning, s, source=source)`. -/
def PyErrResourceWarningSpec : Prop :=
  ∀ (rw resw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (src : Option Nat) (s : Int) (ps : List FPiece) (n fq : String),
    -ssizeMax - 1 ≤ s → s ≤ ssizeMax →
    pyErrResourceWarning rw resw W E K fs ver src s ps =
      match fmtSpec ps with
      | .error e => errC K e
      | .ok t => withSrc E src (cWarn W E K fs ver (.str t .own) (.cls resw n fq true) s (.tuple []))

theorem pyErrResourceWarning_proven : PyErrResourceWarningSpec := by
  intro rw resw W E K fs ver src s ps n fq h1 h2
  exact warnFormatV_proven rw W E K fs ver src (some resw) s ps n fq h1 h2

/-! ## The `warn_explicit` family -/

/-- C `warnings.warn_explicit(message, category, filename, lineno, module=..., registry=...)`
from Python: the clinic call (`lineno` an `int`, no `module_globals`). -/
def pyLevelWarnExplicit (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (mk : Nat → Py Unit)
    (cat : Nat) (m : XMsg) (fn : String) (ln : Int) (mod : ModArg) (reg : RegArg) : XRes :=
  let c : Call := match m with
    | .str t => ⟨t, cat, fn, .int ln, mod, mk cat, .none, .ok (), false, .own⟩
    | .warn k t => ⟨t, k, fn, .int ln, mod, .ok (), .none, .ok (), true, .own⟩
  let r := cWarnExplicit E K fs ver c reg
  ⟨r, if isShown r.out && !cFallback E then some none else none⟩

/-- `PyErr_WarnExplicitObject(category, message, filename, lineno, module, registry)` is
`warnings.warn_explicit(message, category, filename, lineno, module, registry)` ("a
straightforward wrapper", Doc/c-api/exceptions.rst) with `RuntimeWarning` for a `NULL`
category, the `module` argument omitted for `NULL` and `registry=None` for `NULL`, for every C
`int` line. -/
def PyErrWarnExplicitObjectSpec : Prop :=
  ∀ (rw : Nat) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (mk : Nat → Py Unit)
    (cat : Option Nat) (m : XMsg) (fn : String) (ln : Int) (mod : ModArg) (reg : RegArg),
    pyErrWarnExplicitObject rw E K fs ver mk cat m fn ln mod reg =
      pyLevelWarnExplicit E K fs ver mk (cat.getD rw) m fn ln mod reg

theorem pyErrWarnExplicitObject_proven : PyErrWarnExplicitObjectSpec := by
  intro rw E K fs ver mk cat m fn ln mod reg
  cases cat <;> cases m <;> rfl

/-- `PyErr_WarnExplicit(category, text, filename, lineno, module, registry)`: `text` (strict
UTF-8), then `filename` (the filesystem codec), then `module` (strict UTF-8, when not `NULL`) are
decoded, the first failure returned before anything else; otherwise it is
`warnings.warn_explicit(text, category or RuntimeWarning, filename, lineno, module, registry)`. -/
def PyErrWarnExplicitSpec : Prop :=
  ∀ (rw : Nat) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (mk : Nat → Py Unit)
    (fsDec : List Nat → Py String) (cat : Option Nat) (text fn : List Nat) (ln : Int)
    (mod : Option (List Nat)) (reg : RegArg),
    pyErrWarnExplicit rw E K fs ver mk fsDec cat text fn ln mod reg =
      match UnicodeObj.utf8Decode text .strict, fsDec fn,
          (match mod with
           | none => .ok .omitted
           | some b => (UnicodeObj.utf8Decode b .strict).map (fun s => ModArg.some (UnicodeObj.toLeanString s)) : Py ModArg) with
      | .error e, _, _ => errX K e
      | .ok _, .error e, _ => errX K e
      | .ok _, .ok _, .error e => errX K e
      | .ok t, .ok f, .ok m => pyLevelWarnExplicit E K fs ver mk (cat.getD rw) (.str (UnicodeObj.toLeanString t)) f ln m reg

theorem pyErrWarnExplicit_proven : PyErrWarnExplicitSpec := by
  intro rw E K fs ver mk fsDec cat text fn ln mod reg
  unfold pyErrWarnExplicit fromCStr
  cases UnicodeObj.utf8Decode text .strict with
  | error e => rfl
  | ok t =>
    simp only [Except.map]
    cases fsDec fn with
    | error e => rfl
    | ok f =>
      cases mod with
      | none => exact pyErrWarnExplicitObject_proven rw E K fs ver mk cat _ f ln _ reg
      | some b =>
        simp only
        cases UnicodeObj.utf8Decode b .strict with
        | error e => rfl
        | ok s => exact pyErrWarnExplicitObject_proven rw E K fs ver mk cat _ f ln _ reg

/-- `PyErr_WarnExplicitFormat(category, filename, lineno, module, registry, format, ...)`:
`filename`, then `module`, then the format (`fmtSpec`), the first failure returned; otherwise, for
a category that is not `NULL`, `warnings.warn_explicit(message, category, filename, lineno, module,
registry)`; for a `NULL` category, a registry that is neither a dict nor `None` raises
`TypeError("'registry' must be a dict or None")` (`warn_explicit`'s check, before the category is
used), and any other registry crashes the process in `PyObject_CallOneArg(NULL, message)`
(modelled as the outcome named SIGSEGV; `warnExplicitFormatNull_refuted`). -/
def PyErrWarnExplicitFormatSpec : Prop :=
  ∀ (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (mk : Nat → Py Unit)
    (fsDec : List Nat → Py String) (cat : Option Nat) (fn : List Nat) (ln : Int)
    (mod : Option (List Nat)) (reg : RegArg) (ps : List FPiece),
    pyErrWarnExplicitFormat E K fs ver mk fsDec cat fn ln mod reg ps =
      match fsDec fn,
          (match mod with
           | none => .ok .omitted
           | some b => (UnicodeObj.utf8Decode b .strict).map (fun s => ModArg.some (UnicodeObj.toLeanString s)) : Py ModArg),
          fmtSpec ps with
      | .error e, _, _ => errX K e
      | .ok _, .error e, _ => errX K e
      | .ok _, .ok _, .error e => errX K e
      | .ok f, .ok m, .ok t =>
        match cat with
        | some k => pyLevelWarnExplicit E K fs ver mk k (.str t) f ln m reg
        | none =>
          match reg with
          | .obj | .mapping _ => errX K (.typeError "'registry' must be a dict or None")
          | .none | .dict _ => errX K (.named "SIGSEGV" "PyObject_CallOneArg(NULL, message)")

theorem pyErrWarnExplicitFormat_proven : PyErrWarnExplicitFormatSpec := by
  intro E K fs ver mk fsDec cat fn ln mod reg ps
  unfold pyErrWarnExplicitFormat
  rw [fromFormat_eq]
  cases fsDec fn with
  | error e => rfl
  | ok f =>
    cases mod with
    | none =>
      simp only
      cases fmtSpec ps with
      | error e => rfl
      | ok t =>
        cases cat with
        | none => cases reg <;> rfl
        | some k => rfl
    | some b =>
      simp only [fromCStr, Except.map]
      cases UnicodeObj.utf8Decode b .strict with
      | error e => rfl
      | ok s =>
        cases fmtSpec ps with
        | error e => rfl
        | ok t =>
        cases cat with
        | none => cases reg <;> rfl
        | some k => rfl

/-- "Similar to `PyErr_WarnExplicit`, but uses `PyUnicode_FromFormat`" (Doc/c-api/exceptions.rst):
for a format with no conversion and the same text, `PyErr_WarnExplicitFormat` and
`PyErr_WarnExplicit` agree for every category, `NULL` included. -/
def WarnExplicitFormatNull : Prop :=
  ∀ (rw : Nat) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (mk : Nat → Py Unit)
    (fsDec : List Nat → Py String) (cat : Option Nat) (text fn : List Nat) (ln : Int)
    (mod : Option (List Nat)) (reg : RegArg),
    (∀ b ∈ text, 0 < b ∧ b < 128 ∧ b ≠ 37) →
    (pyErrWarnExplicitFormat E K fs ver mk fsDec cat fn ln mod reg [.lit text]).r.out =
      (pyErrWarnExplicit rw E K fs ver mk fsDec cat text fn ln mod reg).r.out

/-- `PyErr_WarnExplicitFormat(NULL, "f.py", 1, "m", NULL, "x")` crashes (SIGSEGV on 3.15.2),
`PyErr_WarnExplicit(NULL, "x", "f.py", 1, "m", NULL)` warns a `RuntimeWarning` (here ignored by
the default action). -/
theorem warnExplicitFormatNull_refuted : ¬ WarnExplicitFormatNull := by
  intro h
  let E : Env := { isSub := fun _ _ => .ok true, isSubPy := fun _ _ => false,
                   matchFilename := fun _ _ => .ok true, shw := .call (.ok ()) (.ok ()),
                   hier := builtinHier, importW := .ok () }
  let K : WCfg := ⟨false, false, .val (.str "ignore"), .dict []⟩
  have := h 9 E K [] 1 (fun _ => .ok ()) (fun _ => .ok "f.py") none [120] [102] 1 (some [109]) .none
    (by intro b hb; simp at hb; subst hb; decide)
  revert this
  decide

/-! ## Unawaited coroutines -/

/-- `_PyErr_WarnUnawaitedAgenMethod(agen, method)`: the message `coroutine method <repr(method)>
of <repr(agen.__qualname__)> was never awaited` (a raising `repr` fails first), warned as C
`warnings.warn(message, RuntimeWarning, 1, source=agen)`; any failure goes to
`sys.unraisablehook` with `Exception ignored while finalizing async generator <repr(agen)>`
(`None` when that `repr` raises), and the pending exception is the one before the call. -/
def UnawaitedAgenSpec : Prop :=
  ∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (agen : Nat)
    (mr qr ar : Py String) (pending : Option PyExc) (n fq : String),
    let r : CRes := match mr, qr with
      | .error e, _ => errC K e
      | .ok _, .error e => errC K e
      | .ok a, .ok b => withSrc E (some agen) (cWarn W E K fs ver
          (.str ("coroutine method " ++ a ++ " of " ++ b ++ " was never awaited") .own)
          (.cls rw n fq true) 1 (.tuple []))
    cUnawaitedAgen rw W E K fs ver agen mr qr ar pending =
      (r, (match r.w.out with
        | .error e => [⟨e, match ar with
            | .ok x => some (agenPfx ++ x)
            | .error _ => none⟩]
        | .ok _ => []), pending)

theorem lits_ascii (s : String) : (∀ c ∈ s.toList, c.toNat < 128) →
    (litS s).lits.find? (fun b => decide (128 ≤ b)) = none := by
  intro h
  simp only [litS, FPiece.lits, List.find?_eq_none]
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have := h c hc
  simp; omega

theorem fmtStep_litS (s : String) : fmtStep (litS s) = .ok s := by
  simp [fmtStep, litS, List.map_map]
  apply String.ext
  simp [Function.comp_def, Char.ofNat_toNat]

theorem unawaitedAgen_proven : UnawaitedAgenSpec := by
  intro rw W E K fs ver agen mr qr ar pending n fq
  simp only [cUnawaitedAgen]
  have hfmt : fmtSpec [litS "coroutine method ", .R mr, litS " of ", .R qr, litS " was never awaited"] =
      (match mr, qr with
       | .error e, _ => .error e
       | .ok _, .error e => .error e
       | .ok a, .ok b => .ok ("coroutine method " ++ a ++ " of " ++ b ++ " was never awaited")) := by
    unfold fmtSpec
    have : (([litS "coroutine method ", .R mr, litS " of ", .R qr, litS " was never awaited"] : List FPiece).flatMap
        FPiece.lits).find? (fun b => decide (128 ≤ b)) = none := by
      simp only [List.flatMap_cons, List.flatMap_nil, FPiece.lits, litS, List.append_nil, List.nil_append,
        List.find?_append]
      decide
    rw [this]
    simp only [List.mapM_cons, List.mapM_nil, fmtStep_litS]
    simp only [fmtStep]
    cases mr with
    | error e => rfl
    | ok a =>
      cases qr with
      | error e => rfl
      | ok b => simp [bind, Except.bind, pure, Except.pure, Except.map, String.join_cons, String.append_assoc]
  have hp := privWarnFormat_proven rw W E K fs ver (some agen) (some rw) 1
    [litS "coroutine method ", .R mr, litS " of ", .R qr, litS " was never awaited"] n fq
    (by simp [ssizeMax]) (by simp [ssizeMax])
  rw [hp, hfmt]
  cases mr with
  | error e => rfl
  | ok a => cases qr <;> rfl

/-- `_PyErr_WarnUnawaitedCoroutine(coro)`: `warnings._warn_unawaited_coroutine(coro)` first
(looked up after importing `warnings`; an `ImportError` from the import or an `AttributeError`
from the lookup means "not found"); every exception from the import, the lookup or the call goes
to `sys.unraisablehook` with `Exception ignored while finalizing coroutine <repr(coro)>`; when
the call returned or raised a `RuntimeWarning` (or subclass: an `error` filter), that is all;
otherwise the fallback `coroutine '<str(cr_qualname)>' was never awaited` is warned as C
`warnings.warn(message, RuntimeWarning, 1, source=coro)` and its failure goes to the hook too.
The fallback message is the one `_warn_unawaited_coroutine` warns (category `RuntimeWarning`)
for a coroutine without `cr_origin`. -/
def UnawaitedCoroSpec : Prop :=
  (∀ (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int) (coro : Nat)
    (fnAttr : AttrR Unit) (call : Py Unit) (qs cr : Py String) (n fq : String),
    let hook := fun (e : PyExc) => (⟨e, match cr with
      | .ok x => some (coroPfx ++ x)
      | .error _ => none⟩ : Unr)
    let first : Bool × List Unr := match getWarningsAttr E.hier true E.importW true fnAttr with
      | .error e => (false, [hook e])
      | .ok none => (false, [])
      | .ok (some ()) => match call with
        | .ok () => (true, [])
        | .error e => (isA E.hier e "RuntimeWarning", [hook e])
    let fb : CRes := match qs with
      | .error e => errC K e
      | .ok q => withSrc E (some coro) (cWarn W E K fs ver
          (.str ("coroutine '" ++ q ++ "' was never awaited") .own) (.cls rw n fq true) 1 (.tuple []))
    cUnawaitedCoro rw W E K fs ver coro fnAttr call qs cr =
      if first.1 then (none, first.2)
      else (some fb, first.2 ++ match fb.w.out with
        | .error e => [hook e]
        | .ok _ => [])) ∧
  (∀ (U : Unaw.UEnv) (q : String),
    Unaw.warnUnawaited U ⟨q, none⟩ = U.warn ("coroutine '" ++ q ++ "' was never awaited") "RuntimeWarning" 2 true)

theorem rstripNL_awaited (q : String) :
    Unaw.rstripNL ("coroutine '" ++ q ++ "' was never awaited\n") = "coroutine '" ++ q ++ "' was never awaited" := by
  unfold Unaw.rstripNL
  apply String.ext
  simp [List.reverse_append, List.dropWhile]

theorem unawaitedCoro_proven : UnawaitedCoroSpec := by
  refine ⟨?_, ?_⟩
  · intro rw W E K fs ver coro fnAttr call qs cr n fq
    have hfmt : fmtSpec [litS "coroutine '", .S qs, litS "' was never awaited"] =
        (match qs with
         | .error e => .error e
         | .ok q => .ok ("coroutine '" ++ q ++ "' was never awaited")) := by
      unfold fmtSpec
      have : (([litS "coroutine '", .S qs, litS "' was never awaited"] : List FPiece).flatMap
          FPiece.lits).find? (fun b => decide (128 ≤ b)) = none := by
        simp only [List.flatMap_cons, List.flatMap_nil, FPiece.lits, litS, List.append_nil, List.nil_append,
          List.find?_append]
        decide
      rw [this]
      simp only [List.mapM_cons, List.mapM_nil, fmtStep_litS]
      simp only [fmtStep]
      cases qs with
      | error e => rfl
      | ok q => simp [bind, Except.bind, pure, Except.pure, Except.map, String.join_cons, String.append_assoc]
    have hp := privWarnFormat_proven rw W E K fs ver (some coro) (some rw) 1
      [litS "coroutine '", .S qs, litS "' was never awaited"] n fq (by simp [ssizeMax]) (by simp [ssizeMax])
    simp only [cUnawaitedCoro]
    rw [hp, hfmt]
    cases hg : getWarningsAttr E.hier true E.importW true fnAttr with
    | error e => cases qs <;> rfl
    | ok o =>
      cases o with
      | none => cases qs <;> rfl
      | some u =>
        cases call with
        | ok _ => rfl
        | error e =>
          cases hr : isA E.hier e "RuntimeWarning" <;> cases qs <;> cases cr <;> (try simp [hr, unr]) <;> rfl
  · intro U q
    simp only [Unaw.warnUnawaited, bind, Except.bind, pure, Except.pure, List.foldl, String.join_cons,
      String.join_nil, String.append_empty]
    rw [rstripNL_awaited]

end PyLean.CoreLibs.Warn
