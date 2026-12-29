import PyLean.TextLibs.Dt.Help
import PyLean.TextLibs.Pdb.AttachWrong

/-! Wrong functions for the laws of the helpers of Lib/doctest.py; that each law leaves one result; and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### register_optionflag and _extract_future_flags -/
/-- A flag that is there gets a new number. -/
theorem register_wrong1 : ¬RegisterLaw (fun n f => (2 ^ f.length, f ++ [(n, 2 ^ f.length)])) := fun L => absurd ((L [1] [([1], 1)]).1 1 (by decide)) (by decide)
/-- The number is the place, no power of two. -/
theorem register_wrong2 : ¬RegisterLaw (fun n f => match f.lookup n with | some i => (i, f) | none => (f.length, f ++ [(n, f.length)])) := fun L => absurd ((L [1] []).2 (by decide)) (by decide)
/-- The new flag is not kept. -/
theorem register_wrong3 : ¬RegisterLaw (fun n f => ((registerFlag n f).1, f)) := fun L => absurd ((L [1] []).2 (by decide)) (by decide)
/-- The first number is 2. -/
theorem register_wrong4 : ¬RegisterLaw (fun n f => match f.lookup n with | some i => (i, f) | none => (2 ^ (f.length + 1), f ++ [(n, 2 ^ (f.length + 1))])) := fun L => absurd ((L [1] []).2 (by decide)) (by decide)
theorem future_only {p} (L : FutureLaw p) (features globs) (h : ∀ f ∈ features, f.2.1 ≠ .none) : p features globs = futureFlags features globs :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ((L _ _ h i).trans (future_proven _ _ h i).symm)
def F2 : Features := [([1], .obj 1, 2), ([2], .obj 2, 6)]
theorem future_wrong {p} (globs) (d : p F2 globs ≠ futureFlags F2 globs) : ¬FutureLaw p := fun L => d (future_only L _ _ (by decide))
/-- Any value under the name counts. -/
theorem future_wrong1 : ¬FutureLaw (fun f g => f.foldl (fun a f => if (g.lookup f.1).isSome = true then a ||| f.2.2 else a) 0) := future_wrong [([1], .obj 9)] (by decide +kernel)
/-- The flags are added. -/
theorem future_wrong2 : ¬FutureLaw (fun f g => f.foldl (fun a f => if (g.lookup f.1).getD .none = f.2.1 then a + f.2.2 else a) 0) := future_wrong [([1], .obj 1), ([2], .obj 2)] (by decide +kernel)
/-- A feature under another name counts too. -/
theorem future_wrong3 : ¬FutureLaw (fun f g => f.foldl (fun a f => if f.2.1 ∈ g.map (·.2) then a ||| f.2.2 else a) 0) := future_wrong [([7], .obj 1)] (by decide +kernel)

/-! ### The texts -/
theorem indent_only {p} (L : IndentLaw p) (s i) : p s i = indentT s i := by
  obtain ⟨a, ha, h1⟩ := L s i; obtain ⟨b, hb, h2⟩ := indent_proven s i
  rw [h1, h2, parts_iff.1 ha, parts_iff.1 hb]
theorem indent_wrong {p} (s i) (d : p s i ≠ indentT s i) : ¬IndentLaw p := fun L => d (indent_only L s i)
/-- An empty line gets blanks too. -/
theorem indent_wrong1 : ¬IndentLaw (fun s i => joinC 10 ((splitC 10 s).map (List.replicate i.toNat 32 ++ ·))) := indent_wrong (cs "a\n") 4 (by decide)
/-- Only the first line -/
theorem indent_wrong2 : ¬IndentLaw (fun s i => List.replicate i.toNat 32 ++ s) := indent_wrong (cs "a\nb") 4 (by decide)
/-- A line of blanks gets none. -/
theorem indent_wrong3 : ¬IndentLaw (fun s i => joinC 10 ((splitC 10 s).map fun l => if Bd.strip l = [] then l else List.replicate i.toNat 32 ++ l)) := indent_wrong (cs " ") 4 (by decide +kernel)
/-- The default is 4 blanks. -/
def IndentArgs (p : T → Option Int → T) : Prop := ∃ q, IndentLaw q ∧ ∀ s x i, Arg x 4 i → p s x = q s i
def indentA (s : T) (x : Option Int) : T := indentT s (dflt x 4)
theorem indentArgs_proven : IndentArgs indentA := ⟨_, indent_proven, fun _ _ _ h => by rw [arg_iff.1 h]; rfl⟩
theorem indentArgs_wrong : ¬IndentArgs (fun s x => indentT s (dflt x 2)) := fun ⟨_, hq, h⟩ => absurd ((h (cs "a") none 4 (arg_iff.2 rfl)).trans (indent_only hq _ _)) (by decide)
theorem stripped_only {line r : T} (h : Stripped line r) : r = Pdb.rstrip line := by
  obtain ⟨b, h1, h2, h3⟩ := h
  have := (takeWhile_stop (p := UnicodeObj.isSpace) (w := b.reverse) (r := r.reverse) (fun c hc => h2 c (List.mem_reverse.1 hc)) (fun c hc => h3 c (by rwa [List.head?_reverse] at hc))).2
  unfold Pdb.rstrip; rw [h1, List.reverse_append, this, List.reverse_reverse]
theorem comment_only {p} (L : CommentLaw p) (line) : p line = commentLine line := by
  obtain ⟨r, h, h1, h2⟩ := L line; rw [stripped_only h] at h1 h2; unfold commentLine
  by_cases e : Pdb.rstrip line = []
  · rw [h1 e]; simp [e]
  · rw [h2 e]; simp [e]
theorem comment_wrong {p : T → T} (l) (d : p l ≠ commentLine l) : ¬CommentLaw p := fun L => d (comment_only L l)
/-- A blank is left behind the '#' of an empty line. -/
theorem comment_wrong1 : ¬CommentLaw (fun l => cs "# " ++ Pdb.rstrip l) := comment_wrong [] (by decide +kernel)
/-- The blanks at the end stay. -/
theorem comment_wrong2 : ¬CommentLaw (fun l => if l = [] then cs "#" else cs "# " ++ l) := comment_wrong (cs "a ") (by decide +kernel)
/-- The indentation goes too. -/
theorem comment_wrong3 : ¬CommentLaw (fun l => commentLine (Bd.strip l)) := comment_wrong (cs " a") (by decide +kernel)
theorem details_only {p} (L : DetailsLaw p) (msg) : p msg = stripDetails msg := by
  have key : ∀ q, DetailsLaw q → q msg = ((msg.takeWhile (fun c => c != 10 && c != 58)).reverse.takeWhile (· != 46)).reverse := fun q L => by
    obtain ⟨a, r, h1, h2, h3, h4, h5, h6⟩ := L msg
    have e1 : msg.takeWhile (fun c => c != 10 && c != 58) = a ++ q msg := by
      conv => lhs; rw [h1]
      exact (takeWhile_stop (fun c hc => by simp; exact ⟨fun e => h2 (e ▸ hc), fun e => h3 (e ▸ hc)⟩) fun c hc => by rcases h4 c hc with rfl | rfl <;> rfl).1
    rw [e1, List.reverse_append, (takeWhile_stop (w := (q msg).reverse) (fun c hc => by simp; exact fun e => h5 (e ▸ List.mem_reverse.1 hc)) fun c hc => by rw [List.head?_reverse] at hc; simp [h6 c hc]).1, List.reverse_reverse]
  rw [key p L, key _ details_proven]
theorem details_wrong {p : T → T} (l) (d : p l ≠ stripDetails l) : ¬DetailsLaw p := fun L => d (details_only L l)
/-- The module stays. -/
theorem details_wrong1 : ¬DetailsLaw (fun m => (m.takeWhile (· != 10)).takeWhile (· != 58)) := details_wrong (cs "a.E: x") (by decide +kernel)
/-- The line end is not looked at. -/
theorem details_wrong2 : ¬DetailsLaw (fun m => ((m.takeWhile (· != 58)).reverse.takeWhile (· != 46)).reverse) := details_wrong (cs "E\nb: c") (by decide +kernel)
/-- The last dot of the whole line counts, that of the message too. -/
theorem details_wrong3 : ¬DetailsLaw (fun m => (((m.takeWhile (· != 10)).reverse.takeWhile (· != 46)).reverse).takeWhile (· != 58)) := details_wrong (cs "E: a.b") (by decide +kernel)

/-! ### _ellipsis_match -/
theorem split_whole : ∀ x : T, ¬dots <:+: x → splitDots x = [x] := fun x => by
  fun_induction splitDots x with
  | case1 r ih => intro h; exact absurd ⟨[], r, rfl⟩ h
  | case2 c r hc w ws e ih => intro h; rw [ih fun q => h (List.infix_cons_iff.2 (.inr q))] at e; cases e; rfl
  | case3 c r hc e ih => exact absurd e (split_ne r)
  | case4 => intro _; rfl
theorem split_part : ∀ x r : T, ¬dots <:+: x ++ [46, 46] → splitDots (x ++ (dots ++ r)) = x :: splitDots r
  | [], r, _ => by simp [dots, splitDots]
  | c :: x, r, h => by
    have h1 : ¬dots <:+: x ++ [46, 46] := fun q => h (List.infix_cons_iff.2 (.inr q))
    have ih := split_part x r h1
    show splitDots (c :: (x ++ (dots ++ r))) = _
    rw [splitDots, ih]
    intro r' h2 h3
    refine h (List.infix_cons_iff.2 (.inl ?_))
    match x, h3 with
    | [], _ => exact ⟨[], by rw [h2]; rfl⟩
    | [a], h3 => simp [dots] at h3; exact ⟨[46], by rw [h2, h3.1]; rfl⟩
    | a :: b :: x, h3 => simp at h3; exact ⟨x ++ [46, 46], by rw [h2, h3.1, h3.2.1]; rfl⟩
theorem cut_only : ∀ (ws : List T) (want : T), Cut want ws → ws = splitDots want
  | [], _, h => absurd rfl h.1
  | [w], want, h => by rw [h.2.1]; exact (split_whole w (h.2.2.1 w List.mem_cons_self)).symm
  | w :: v :: ws, want, ⟨_, h2, h3, h4⟩ => by
    have ih := cut_only (v :: ws) (dotted (v :: ws)) ⟨by simp, rfl, fun x hx => h3 x (List.mem_cons_of_mem _ hx), fun x hx => h4 x (by rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_of_mem _ hx)⟩
    rw [h2, dotted_cons w (by simp), List.append_assoc, split_part w _ (h4 w (by rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_self)), ← ih]
def EllipsisHere : Prop := EllipsisLaw ellipsisMatch
theorem ellipsisHere : EllipsisHere := ellipsis_proven
theorem ellipsis_only {p} (L : EllipsisLaw p) (want got) : p want got = ellipsisMatch want got := by
  obtain ⟨a, ha, h1⟩ := L want got; obtain ⟨b, hb, h2⟩ := ellipsis_proven want got
  rw [cut_only _ _ ha] at h1; rw [cut_only _ _ hb] at h2; exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
theorem ellipsis_wrong {p : T → T → Bool} (a b) (d : p a b ≠ ellipsisMatch a b) : ¬EllipsisLaw p := fun L => d (ellipsis_only L a b)
/-- The two ends may lie over each other: 'aa...aa' would fit 'aaa'. -/
theorem ellipsis_wrong1 : ¬EllipsisLaw (fun want got => match splitDots want with
  | a :: x :: l => a.isPrefixOf got && ((x :: l).getLast?.getD []).isSuffixOf got && allFound ((x :: l).dropLast) (got.drop a.length)
  | _ => decide (want = got)) := ellipsis_wrong (cs "aa...aa") (cs "aaa") (by decide +kernel)
/-- The parts are looked for anywhere: got may begin with something else. -/
theorem ellipsis_wrong2 : ¬EllipsisLaw (fun want got => if (splitDots want).length = 1 then decide (want = got) else allFound (splitDots want) got) := ellipsis_wrong (cs "b...") (cs "ab") (by decide +kernel)
/-- A text without '...' may stand anywhere in got. -/
theorem ellipsis_wrong3 : ¬EllipsisLaw (fun want got => (splitDots want).length = 1 && allFound [want] got || ellipsisMatch want got) := ellipsis_wrong (cs "a") (cs "ab") (by decide +kernel)
/-- The order of the parts is not looked at. -/
theorem ellipsis_wrong4 : ¬EllipsisLaw (fun want got => ellipsisMatch want got || (splitDots want).all fun w => allFound [w] got) := ellipsis_wrong (cs "...b...a...") (cs "ab") (by decide +kernel)
theorem nItems_wrong1 : ¬NItemsLaw fun _ l => Bd.num l.length ++ cs " items" := fun L => absurd ((L Unit [()]).1 rfl) (by decide)
/-- One and none are both without the s. -/
theorem nItems_wrong2 : ¬NItemsLaw fun _ l => Bd.num l.length ++ cs " item" ++ if l.length ≤ 1 then [] else cs "s" := fun L => absurd ((L Unit []).2 (by decide)) (by decide)
theorem nItems_wrong3 : ¬NItemsLaw fun _ l => if l = [] then cs "no items" else nItems l := fun L => absurd ((L Unit []).2 (by decide)) (by decide)

/-! ### TestResults -/
def ResultsNewLaw (p : V → V → V → Option V → M V) : Prop := ∀ a b c x d, Arg x (.int 0) d → ∀ w s, ResultsNewAt a b c d w s (p a b c x w s)
theorem resultsNew_wrong {p} (x w) (d : look [] (p (.meth []) (.int 1) (.int 2) x w ab) ≠ look [] (resultsNewA (.meth []) (.int 1) (.int 2) x w ab)) : ¬ResultsNewLaw p := fun L => off [] (resultsNew_iff.1 (L _ _ _ x _ (arg_iff.2 rfl) w ab)) d
/-- The default is None. -/
theorem resultsNew_wrong1 : ¬ResultsNewLaw (fun a b c x => resultsNew a b c (dflt x .none)) := resultsNew_wrong none (tell [o 1]) (by decide +kernel)
/-- attempted and failed are exchanged. -/
theorem resultsNew_wrong2 : ¬ResultsNewLaw (fun a b c x => resultsNewA a c b x) := resultsNew_wrong none (tell [o 1]) (by decide +kernel)
/-- skipped is dropped. -/
theorem resultsNew_wrong3 : ¬ResultsNewLaw (fun a b c _ => resultsNewA a b c none) := resultsNew_wrong (some (.int 5)) (tell [o 1]) (by decide +kernel)
/-- The class is always TestResults. -/
theorem resultsNew_wrong4 : ¬ResultsNewLaw (fun _ b c x => resultsNewA (.meth (cs "TestResults")) b c x) := resultsNew_wrong none (tell [o 1]) (by decide +kernel)
def ResultsReprLaw (p : M V) : Prop := ∀ w s, ResultsReprAt w s (p w s)
def resS (v : V) : S := have_ [("self.failed", .int 1), ("self.attempted", .obj 2), ("self.skipped", v)]
theorem resultsRepr_wrong {p} (v w) (d : look [] (p w (resS v)) ≠ look [] (resultsRepr w (resS v))) : ¬ResultsReprLaw p := fun L => off [] (resultsRepr_iff.1 (L _ _)) d
/-- skipped is told when it is 0 too. -/
theorem resultsRepr_wrong1 : ¬ResultsReprLaw (do
    let a ← shown (← tr "self.failed"); let b ← shown (← tr "self.attempted"); let c ← shown (← tr "self.skipped")
    return .str (cs "TestResults(failed=" ++ a ++ cs ", attempted=" ++ b ++ cs ", skipped=" ++ c ++ cs ")")) := resultsRepr_wrong (.int 0) (tell [.ok (st "x")]) (by decide +kernel)
/-- skipped is never told. -/
theorem resultsRepr_wrong2 : ¬ResultsReprLaw (call "super().__repr__") := resultsRepr_wrong (.int 3) (tell [.ok (st "x")]) (by decide +kernel)
/-- The repr of each, not its text -/
theorem resultsRepr_wrong3 : ¬ResultsReprLaw (altered (renamed "format" fun c => { c with fn := cs "repr" }) resultsRepr) := resultsRepr_wrong (.int 3) (tell [.ok (st "x")]) (by decide +kernel)

/-! ### _normalize_module and _load_testfile -/
def NormalizeLaw (p : V → Option V → M V) : Prop := ∀ a x b, Arg x (.int 2) b → ∀ w s, NormalizeAt a b w s (p a x w s)
def no : A := .ok (.bool false)
def AE : A := .error (builtinX "AttributeError" [])
def KE : A := .error (builtinX "KeyError" ["LookupError"])
theorem normalize_wrong {p} (a x w) (d : look [] (p a x w ab) ≠ look [] (normalizeModuleA a x w ab)) : ¬NormalizeLaw p := fun L => off [] (normalize_iff.1 (L _ x _ (arg_iff.2 rfl) w ab)) d
/-- The default depth is 1. -/
theorem normalize_wrong1 : ¬NormalizeLaw (fun a x => normalizeModule a (dflt x (.int 1))) := normalize_wrong .none none (tell [no]) (by decide +kernel)
/-- A KeyError goes on. -/
theorem normalize_wrong2 : ¬NormalizeLaw (fun a x => do
    if a = .none then
      if (← call "inspect.ismodule" [a]).truth = true then return a else
      tryX (do call "sys.modules[]" [← call "sys._getframemodulename" [dflt x (.int 2)]]) ["AttributeError"] fun _ => do
        let frame ← call "sys._getframe" [dflt x (.int 2)]
        call "sys.modules[]" [← call "f_globals['__name__']" [frame]]
    else normalizeModuleA a x) := normalize_wrong .none none (tell [no, o 1, KE]) (by decide +kernel)
/-- Without _getframemodulename the answer is None. -/
theorem normalize_wrong3 : ¬NormalizeLaw (fun a x => do
    if a = .none then
      if (← call "inspect.ismodule" [a]).truth = true then return a else
      tryX (do call "sys.modules[]" [← call "sys._getframemodulename" [dflt x (.int 2)]]) ["AttributeError", "KeyError"] fun _ => return .none
    else normalizeModuleA a x) := normalize_wrong .none none (tell [no, AE]) (by decide +kernel)
/-- The import is without a fromlist, and gives the package at the top. -/
theorem normalize_wrong4 : ¬NormalizeLaw (fun a x => altered (renamed "__import__" fun c => { c with args := c.args.take 3 }) (normalizeModuleA a x)) := normalize_wrong (st "a.b") none (tell [no]) (by decide +kernel)
/-- Another object is None. -/
theorem normalize_wrong5 : ¬NormalizeLaw (fun a x => tryX (normalizeModuleA a x) ["TypeError"] fun _ => return .none) := normalize_wrong (.obj 1) none (tell [no]) (by decide +kernel)
def LoadLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, LoadAt a b c d w s (p a b c d w s)
theorem load_wrong {p} (r w) (d : look [] (p (st "f") (.obj 9) (.bool r) (st "e") w ab) ≠ look [] (loadTestfile (st "f") (.obj 9) (.bool r) (st "e") w ab)) : ¬LoadLaw p := fun L => off [] (load_iff.1 (L _ _ _ _ w ab)) d
def yes : A := .ok (.bool true)
/-- The depth is 2. -/
theorem load_wrong1 : ¬LoadLaw (fun a b c d => altered (renamed "_normalize_module" fun x => { x with args := [b, .int 2] }) (loadTestfile a b c d)) := load_wrong true (tell []) (by decide +kernel)
/-- The name that is given back is the one that was given. -/
theorem load_wrong2 : ¬LoadLaw (fun a b c d => do let v ← loadTestfile a b c d; match v with | .cons t _ => return V.list [t, a] | v => return v) := load_wrong true (tell [o 1, .ok (st "/f"), o 2, yes]) (by decide +kernel)
/-- The encoding is dropped when the loader reads. -/
theorem load_wrong3 : ¬LoadLaw (fun a b c d => altered (renamed "TextIOWrapper" fun x => { x with kw := [(cs "newline", .none)] }) (loadTestfile a b c d)) := load_wrong true (tell [o 1, .ok (st "/f"), o 2, yes]) (by decide +kernel)
/-- The loader of __spec__ is not asked for. -/
theorem load_wrong4 : ¬LoadLaw (fun a b c d w s => match loadTestfile a b c d w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.args ≠ [.obj 1, st "__spec__"] })) := load_wrong true (tell [o 1, .ok (st "/f")]) (by decide +kernel)
/-- The file stays open when the reading raises. -/
theorem load_wrong5 : ¬LoadLaw (fun a b c d w s => match loadTestfile a b c d w s with | (.error e, s) => (.error e, { s with log := s.log.filter fun c => c.fn ≠ cs "__exit__" }) | r => r) := load_wrong false (tell [o 1, o 2, .error RT]) (by decide +kernel)

/-! ### _exception_traceback, _SpoofOut, _OutputRedirectingPdb -/
def TracebackLaw (p : V → M V) : Prop := ∀ a w s, TracebackAt a w s (p a w s)
theorem traceback_wrong {p} (w) (d : look [] (p (V.list [.int 1, .int 2, .int 3]) w ab) ≠ look [] (exceptionTraceback (V.list [.int 1, .int 2, .int 3]) w ab)) : ¬TracebackLaw p := fun L => off [] (traceback_iff.1 (L _ w ab)) d
/-- The text goes to sys.stderr. -/
theorem traceback_wrong1 : ¬TracebackLaw (fun a => altered (renamed "traceback.print_exception" fun c => { c with kw := [] }) (exceptionTraceback a)) := traceback_wrong (tell [o 1]) (by decide +kernel)
/-- The traceback is dropped. -/
theorem traceback_wrong2 : ¬TracebackLaw (fun a => altered (renamed "traceback.print_exception" fun c => { c with args := c.args.take 2 }) (exceptionTraceback a)) := traceback_wrong (tell [o 1]) (by decide +kernel)
/-- An exception of print_exception is passed over. -/
theorem traceback_wrong3 : ¬TracebackLaw (fun a => tryX (exceptionTraceback a) ["Exception"] fun _ => return .str []) := traceback_wrong (tell [o 1, .error RT]) (by decide +kernel)
def SpoofValueLaw (p : M V) : Prop := ∀ w s, SpoofValueAt w s (p w s)
theorem spoofValue_wrong {p} (w) (d : look [] (p w ab) ≠ look [] (spoofValue w ab)) : ¬SpoofValueLaw p := fun L => off [] (spoofValue_iff.1 (L w ab)) d
/-- A line end is put behind nothing too. -/
theorem spoofValue_wrong1 : ¬SpoofValueLaw (do let t ← text (← call "StringIO.getvalue" [me]); return .str (if t.getLast? ≠ some 10 then t ++ [10] else t)) := spoofValue_wrong (tell [.ok (st "")]) (by decide +kernel)
/-- One is put behind each text. -/
theorem spoofValue_wrong2 : ¬SpoofValueLaw (do let t ← text (← call "StringIO.getvalue" [me]); return .str (t ++ [10])) := spoofValue_wrong (tell [.ok (st "a\n")]) (by decide +kernel)
/-- None is put. -/
theorem spoofValue_wrong3 : ¬SpoofValueLaw (call "StringIO.getvalue" [me]) := spoofValue_wrong (tell [.ok (st "a")]) (by decide +kernel)
def SpoofTruncateLaw (p : Option V → M V) : Prop := ∀ x a, Arg x .none a → ∀ w s, SpoofTruncateAt a w s (p x w s)
theorem spoofTruncate_wrong {p} (x w) (d : look [] (p x w ab) ≠ look [] (spoofTruncateA x w ab)) : ¬SpoofTruncateLaw p := fun L => off [] (spoofTruncate_iff.1 (L x _ (arg_iff.2 rfl) w ab)) d
/-- The default is 0. -/
theorem spoofTruncate_wrong1 : ¬SpoofTruncateLaw (fun x => spoofTruncate (dflt x (.int 0))) := spoofTruncate_wrong none (tell []) (by decide +kernel)
/-- 0 is as None. -/
theorem spoofTruncate_wrong2 : ¬SpoofTruncateLaw (fun x => if (dflt x .none).truth = true then spoofTruncateA x else spoofTruncate .none) := spoofTruncate_wrong (some (.int 0)) (tell []) (by decide +kernel)
/-- The size goes to StringIO.truncate, and the place stays. -/
theorem spoofTruncate_wrong3 : ¬SpoofTruncateLaw (fun x => do let _ ← call "StringIO.truncate" [me, dflt x .none]; return .none) := spoofTruncate_wrong (some (.int 0)) (tell []) (by decide +kernel)
def outNs : List String := ["self._OutputRedirectingPdb__out", "self._OutputRedirectingPdb__debugger_used", "self.use_rawinput", "sys.stdout"]
def RedirectInitLaw (p : V → M V) : Prop := ∀ a w s, RedirectInitAt a w s (p a w s)
theorem redirectInit_wrong {p} (w) (d : look outNs (p (.obj 1) w ab) ≠ look outNs (redirectInit (.obj 1) w ab)) : ¬RedirectInitLaw p := fun L => off outNs (redirectInit_iff.1 (L _ w ab)) d
/-- The debugger counts as used from the start. -/
theorem redirectInit_wrong1 : ¬RedirectInitLaw (fun a => clAfter (redirectInit a) [("self._OutputRedirectingPdb__debugger_used", .bool true)]) := redirectInit_wrong (tell []) (by decide +kernel)
/-- The handler for SIGINT stays that of pdb. -/
theorem redirectInit_wrong2 : ¬RedirectInitLaw (fun a => altered (renamed "super().__init__" fun c => { c with kw := [(cs "stdout", a), (cs "nosigint", .bool false)] }) (redirectInit a)) := redirectInit_wrong (tell []) (by decide +kernel)
/-- use_rawinput stays as Pdb has it. -/
theorem redirectInit_wrong3 : ¬RedirectInitLaw (fun a => clAfter (redirectInit a) [("self.use_rawinput", .int 0)]) := redirectInit_wrong (tell []) (by decide +kernel)
def RedirectTraceLaw (p : Option V → Option V → M V) : Prop := ∀ x y a b, Arg x .none a → Arg y .none b → ∀ w s, RedirectTraceAt a b w s (p x y w s)
theorem redirectTrace_wrong {p} (x y w) (d : look outNs (p x y w ab) ≠ look outNs (redirectTraceA x y w ab)) : ¬RedirectTraceLaw p := fun L => off outNs (redirectTrace_iff.1 (L x y _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)) d
/-- The commands are dropped. -/
theorem redirectTrace_wrong1 : ¬RedirectTraceLaw (fun x _ => redirectTraceA x none) := redirectTrace_wrong none (some (.obj 1)) (tell []) (by decide +kernel)
/-- The frame is that of set_trace itself. -/
theorem redirectTrace_wrong2 : ¬RedirectTraceLaw (fun x y => do set "self._OutputRedirectingPdb__debugger_used" (.bool true); let f ← call "sys._getframe"; redirectTraceA (some (dflt x f)) y) := redirectTrace_wrong none none (tell [o 1]) (by decide +kernel)
/-- That the debugger was used is not kept. -/
theorem redirectTrace_wrong3 : ¬RedirectTraceLaw (fun x y => clAfter (redirectTraceA x y) [("self._OutputRedirectingPdb__debugger_used", .bool false)]) := redirectTrace_wrong none none (tell []) (by decide +kernel)
/-- The commands are an empty list by default. -/
theorem redirectTrace_wrong4 : ¬RedirectTraceLaw (fun x y => redirectTrace (dflt x .none) (dflt y .nil)) := redirectTrace_wrong none none (tell []) (by decide +kernel)
def RedirectContinueLaw (p : M V) : Prop := ∀ w s, RedirectContinueAt w s (p w s)
def usedS (b : Bool) : S := have_ [("self._OutputRedirectingPdb__debugger_used", .bool b), ("self._OutputRedirectingPdb__out", .obj 1), ("sys.stdout", .obj 2)]
theorem redirectContinue_wrong {p} (b w) (d : look outNs (p w (usedS b)) ≠ look outNs (redirectContinue w (usedS b))) : ¬RedirectContinueLaw p := fun L => off outNs (redirectContinue_iff.1 (L w (usedS b))) d
/-- It always goes to Pdb. -/
theorem redirectContinue_wrong1 : ¬RedirectContinueLaw (do let _ ← call "pdb.Pdb.set_continue" [me]; return .none) := redirectContinue_wrong false (tell []) (by decide +kernel)
theorem redirectContinue_wrong2 : ¬RedirectContinueLaw (return .none) := redirectContinue_wrong true (tell []) (by decide +kernel)
/-- The answer of Pdb is given back. -/
theorem redirectContinue_wrong3 : ¬RedirectContinueLaw (do if (← orp "self._OutputRedirectingPdb__debugger_used").truth = true then call "pdb.Pdb.set_continue" [me] else return .none) := redirectContinue_wrong true (tell [o 1]) (by decide +kernel)
def RedirectDispatchLaw (p : List V → M V) : Prop := ∀ a w s, RedirectDispatchAt a w s (p a w s)
theorem redirectDispatch_wrong {p} (w) (d : look outNs (p [.int 1] w (usedS true)) ≠ look outNs (redirectDispatch [.int 1] w (usedS true))) : ¬RedirectDispatchLaw p := fun L => off outNs (redirectDispatch_iff.1 (L _ w (usedS true))) d
/-- sys.stdout stays the stream when the call raises. -/
theorem redirectDispatch_wrong1 : ¬RedirectDispatchLaw (fun a => do
    let save ← stdoutM; set "sys.stdout" (← orp "self._OutputRedirectingPdb__out"); let v ← call "pdb.Pdb.trace_dispatch" (me :: a); set "sys.stdout" save; return v) := redirectDispatch_wrong (tell [.error RT]) (by decide +kernel)
/-- The answer, the function for the next event, is dropped. -/
theorem redirectDispatch_wrong2 : ¬RedirectDispatchLaw (fun a => do let _ ← redirectDispatch a; return .none) := redirectDispatch_wrong (tell [o 1]) (by decide +kernel)
/-- The arguments are dropped. -/
theorem redirectDispatch_wrong3 : ¬RedirectDispatchLaw (fun _ => redirectDispatch []) := redirectDispatch_wrong (tell []) (by decide +kernel)

/-! ### _module_relative_path -/
def RelativeLaw (p : V → T → M V) : Prop := ∀ a b w s, RelativeAt a b w s (p a b w s)
def argS (l : List V) : S := have_ [("sys.argv", V.list l)]
theorem relative_wrong {p} (t w l) (d : look [] (p (.obj 1) (cs t) w (argS l)) ≠ look [] (relativePath (.obj 1) (cs t) w (argS l))) : ¬RelativeLaw p := fun L => off [] (relative_iff.1 (L _ _ w (argS l))) d
/-- A path from the root is taken. -/
theorem relative_wrong1 : ¬RelativeLaw (fun a b => if b.head? = some 47 then relativePath a (b.drop 1) else relativePath a b) := relative_wrong "/a" (tell [yes]) [] (by decide +kernel)
/-- An empty name at sys.argv[0] is split like any other. -/
theorem relative_wrong2 : ¬RelativeLaw (fun a b => do
    let v ← relativePath a b
    match ← modA "sys" "argv" with | .cons (.str []) _ => (do let _ ← call "os.path.split" [st ""]; return v) | _ => return v) := relative_wrong "a" (tell [yes, .ok (st "a"), no, .ok (st "__main__")]) [st ""] (by decide +kernel)
/-- __path__ is not looked at. -/
theorem relative_wrong3 : ¬RelativeLaw (fun a b w s => match relativePath a b w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.args ≠ [a, st "__path__"] })) := relative_wrong "a" (tell [yes, .ok (st "a"), no, .ok (st "m")]) [] (by decide +kernel)
/-- The path stays as it is, without the join of its parts. -/
theorem relative_wrong4 : ¬RelativeLaw (fun a b => altered (fun c => if c.args = [st "a", st "b"] then { c with args := [st "a/b"] } else c) (relativePath a b)) := relative_wrong "a/b" (tell [yes]) [] (by decide +kernel)
/-- What is no module is taken for one. -/
theorem relative_wrong5 : ¬RelativeLaw (fun a b => tryX (relativePath a b) ["TypeError"] fun _ => return .str b) := relative_wrong "a" (tell [no, .ok (st "x")]) [] (by decide +kernel)

/-- Without sys.argv the error is that for an attribute of a class. -/
theorem relative_wrong6 : ¬RelativeLaw (fun a b w s => match relativePath a b w s with | (.error e, s) => (.error (if e = modX "sys" "argv" then noAttr (cs "sys.argv") "sys" else e), s) | r => r) :=
  fun L => off [] (relative_iff.1 (L (.obj 1) (cs "a") (tell [yes, .ok (st "a"), no, .ok (st "__main__")]) ab)) (by decide +kernel)
/-- A __name__ that is a tuple is shown as it is, and not taken apart. -/
theorem relative_wrong7 : ¬RelativeLaw (fun a b w s => match relativePath a b w s with | (.error e, s) => (.error (if e = fewX then ⟨e.mro, cs "Can't resolve paths relative to the module () (it has no __file__)"⟩ else e), s) | r => r) :=
  relative_wrong "a" (tell [yes, .ok (st "a"), no, .ok (tupleV []), no, .ok (tupleV [])]) [] (by decide +kernel)
/-- Of a tuple of two the first is shown, and the other forgotten. -/
theorem relative_wrong8 : ¬RelativeLaw (fun a b => tryX (relativePath a b) ["TypeError"] fun e => raise (if e = manyX 2 then builtinX "ValueError" [] e.text else e)) :=
  relative_wrong "a" (tell [yes, .ok (st "a"), no, .ok (tupleV [st "a", st "b"]), no, .ok (tupleV [st "a", st "b"])]) [] (by decide +kernel)

/-! ### The statements of the entries -/
def FlagsHere : Prop := RegisterLaw registerFlag ∧ FutureLaw futureFlags
theorem flagsHere : FlagsHere := ⟨register_proven, future_proven⟩
def TextsHere : Prop := IndentArgs indentA ∧ CommentLaw commentLine ∧ DetailsLaw stripDetails ∧ NItemsLaw fun _ => nItems
theorem textsHere : TextsHere := ⟨indentArgs_proven, comment_proven, details_proven, nItems_proven⟩
def ResultsHere : Prop := ResultsNewLaw resultsNewA ∧ ResultsReprLaw resultsRepr
theorem resultsHere : ResultsHere := ⟨fun _ _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact resultsNew_iff.2 rfl, fun _ _ => resultsRepr_iff.2 rfl⟩
def ModulesHere : Prop := NormalizeLaw normalizeModuleA ∧ LoadLaw loadTestfile ∧ RelativeLaw relativePath
theorem modulesHere : ModulesHere := ⟨fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact normalize_iff.2 rfl, fun _ _ _ _ _ _ => load_iff.2 rfl, fun _ _ _ _ => relative_iff.2 rfl⟩
def StreamsHere : Prop := TracebackLaw exceptionTraceback ∧ SpoofValueLaw spoofValue ∧ SpoofTruncateLaw spoofTruncateA ∧ RedirectInitLaw redirectInit ∧ RedirectTraceLaw redirectTraceA ∧ RedirectContinueLaw redirectContinue ∧ RedirectDispatchLaw redirectDispatch
theorem streamsHere : StreamsHere := ⟨fun _ _ _ => traceback_iff.2 rfl, fun _ _ => spoofValue_iff.2 rfl, fun _ _ h _ _ => by rw [arg_iff.1 h]; exact spoofTruncate_iff.2 rfl, fun _ _ _ => redirectInit_iff.2 rfl,
  fun _ _ _ _ h k _ _ => by rw [arg_iff.1 h, arg_iff.1 k]; exact redirectTrace_iff.2 rfl, fun _ _ => redirectContinue_iff.2 rfl, fun _ _ _ => redirectDispatch_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
