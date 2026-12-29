import PyLean.TextLibs.Pyd.Kinds

/-! Lib/pydoc.py: modules and their first lines, and the finding of objects (:313-464, 1639-1710), with the laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `with c as x: m x`: the body has run, and c is told how it ended -/
def withM (c : V) (m : V → M V) : M V := do let x ← call "__enter__" [c]; fun w s => leavingF c w (m x w s)
def Within (c : V) (P : V → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := On (w.ask "__enter__" [c] s) y fun e s => ∀ x, P e s x → FileLeft c w x y
theorem within_iff {c} {P : V → S → R V → Prop} {m : V → M V} {w s y} (h : ∀ e s x, P e s x ↔ x = m e w s) : Within c P w s y ↔ y = withM c m w s := by
  unfold Within withM; simp only [bind_run, ask_run, h, forall_eq]; exact on_iff fun _ _ => fileLeft_iff

/-! ### ispackage, source_synopsis (:313-346) -/
def initIn (path : V) : List String → M V
  | [] => return .bool false
  | e :: l => do if (← call "os.path.isfile" [← call "os.path.join" [path, st ("__init__" ++ e)]]).truth = true then return .bool true else initIn path l
def isPackage (path : V) : M V := do
  let _ ← call "warnings.warn" [st "The pydoc.ispackage() function is deprecated", .meth (cs "DeprecationWarning")] [(cs "stacklevel", .int 2)]
  if (← call "os.path.isdir" [path]).truth = true then initIn path [".py", ".pyc"] else return .bool false
/-- After the warning: a directory with a file `__init__.py` or, asked for behind it, `__init__.pyc` -/
def IsPackageAt (path : V) (w : World) (s : S) (y : R V) : Prop :=
  let Has (name : String) (s : S) (N : S → Prop) : Prop := On (w.ask "os.path.join" [path, .str (cs name)] s) y fun p s => On (w.ask "os.path.isfile" [p] s) y fun b s => (b.truth = true → y = (.ok (.bool true), s)) ∧ (¬b.truth = true → N s)
  On (w.ask "warnings.warn" [.str (cs "The pydoc.ispackage() function is deprecated"), .meth (cs "DeprecationWarning")] s [(cs "stacklevel", .int 2)]) y fun _ s => On (w.ask "os.path.isdir" [path] s) y fun d s =>
    (d.truth = true → Has "__init__.py" s fun s => Has "__init__.pyc" s fun s => y = (.ok (.bool false), s)) ∧ (¬d.truth = true → y = (.ok (.bool false), s))
theorem isPackage_iff {p w s y} : IsPackageAt p w s y ↔ y = isPackage p w s := by
  unfold isPackage initIn initIn initIn; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl)) Iff.rfl
/-- `docstring.strip().split('\n')[0].strip()` -/
def firstLine (t : T) : T := Bd.strip ((splitC 10 (Bd.strip t)).headD [])
def literal (t : T) : M V := do
  let c ← call "warnings.catch_warnings"
  match ← withM c (fun _ => do let _ ← call "warnings.simplefilter" [st "ignore", .meth (cs "SyntaxWarning")]; call "ast.literal_eval" [.str t]) with
  | .str d => return .str (firstLine d)
  | _ => return .none
def tok (k : String) : V := .meth (cs k)
/-- The loop over the tokens; behind them stands None, or the exception that the tokenizer raises there. -/
def tokensGo (last : V) : List V → T → M V
  | [], _ => if last = .none then return .none else raiseV last
  | x :: l, acc => do
    let (k, t) ← pair x
    let t ← text t
    if k = tok "STRING" then tokensGo last l (acc ++ t)
    else if k = tok "NEWLINE" then literal acc
    else if k = tok "OP" ∧ (t = [40] ∨ t = [41]) then tokensGo last l (acc ++ t)
    else if k = tok "COMMENT" ∨ k = tok "NL" ∨ k = tok "ENCODING" then tokensGo last l acc
    else return .none
def sourceSynopsis (file : V) : M V := tryX (do
  let (l, last) ← pair (← call "tokenize.generate_tokens" [← readP file "readline"])
  tokensGo last (← listM l) []) ["TokenError", "UnicodeDecodeError", "SyntaxError"] fun _ => return .none
/-- r is the first line of t without the white space around t and around the line. -/
def FirstLine (t r : T) : Prop := ∃ u l m, Inner t u ∧ Parts 10 u (l :: m) ∧ Inner l r
theorem firstLine_iff {t r} : FirstLine t r ↔ r = firstLine t := by
  unfold FirstLine firstLine; simp only [inner_iff, parts_iff]
  constructor
  · rintro ⟨_, l, m, rfl, h, rfl⟩; rw [← h]; rfl
  · rintro rfl
    cases h : splitC 10 (Bd.strip t) with
    | nil => exact absurd h (splitC_ne _ _)
    | cons l m => exact ⟨_, l, m, rfl, h.symm, rfl⟩
/-- The strings, as Python reads them with the SyntaxWarnings off: the first line of a text, None for another value -/
def LiteralAt (t : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.catch_warnings" [] s) y fun c s =>
  Step (Within c (fun _ s x => On (w.ask "warnings.simplefilter" [.str (cs "ignore"), .meth (cs "SyntaxWarning")] s) x fun _ s => x = w.ask "ast.literal_eval" [.str t] s) w s) y fun d s =>
    (∀ u, d = .str u → ∀ r, FirstLine u r → y = (.ok (.str r), s)) ∧ ((∀ u, d ≠ .str u) → y = (.ok .none, s))
theorem literal_iff {t w s y} : LiteralAt t w s y ↔ y = literal t w s := by
  unfold literal LiteralAt; simp only [bind_run, ask_run, the_iff fun _ => firstLine_iff]
  refine on_iff fun _ _ => step_iff (fun _ => within_iff fun _ _ _ => on_iff fun _ _ => Iff.rfl) fun d _ => ?_
  cases d with
  | str u => exact ⟨fun h => h.1 u rfl, fun h => ⟨fun _ e => by cases e; exact h, fun n => absurd rfl (n u)⟩⟩
  | _ => exact ⟨fun h => h.2 fun _ e => (by cases e), fun h => ⟨fun _ e => (by cases e), fun _ => h⟩⟩
/-- Strings and parentheses are put together up to the end of the first statement; comments and empty lines are left out; any other token ends it with None. -/
def TokensAt (last : V) (w : World) (y : R V) : List V → T → S → Prop
  | [], _, s => (last = .none → y = (.ok .none, s)) ∧ (¬last = .none → Raised last s y)
  | x :: l, acc, s => IsPair x s y fun k t => IsText t s y fun t =>
    (k = .meth (cs "STRING") ∨ (k = .meth (cs "OP") ∧ (t = cs "(" ∨ t = cs ")")) → TokensAt last w y l (acc ++ t) s) ∧
    (k = .meth (cs "NEWLINE") → LiteralAt acc w s y) ∧
    (k = .meth (cs "COMMENT") ∨ k = .meth (cs "NL") ∨ k = .meth (cs "ENCODING") → TokensAt last w y l acc s) ∧
    (¬(k = .meth (cs "STRING") ∨ (k = .meth (cs "OP") ∧ (t = cs "(" ∨ t = cs ")")) ∨ k = .meth (cs "NEWLINE") ∨ k = .meth (cs "COMMENT") ∨ k = .meth (cs "NL") ∨ k = .meth (cs "ENCODING")) → y = (.ok .none, s))
theorem tokens_iff {last w y} : ∀ l acc s, TokensAt last w y l acc s ↔ y = tokensGo last l acc w s
  | [], acc, s => by unfold TokensAt tokensGo; rw [ite_run]; exact if_iff Iff.rfl raised_v
  | x :: l, acc, s => by
    unfold TokensAt tokensGo; simp only [bind_run, ite_run]
    refine isPair_iff fun k t => isText_iff fun t => ?_
    have e1 : cs "(" = [40] := rfl
    have e2 : cs ")" = [41] := rfl
    rw [e1, e2, tokens_iff l (acc ++ t) s, tokens_iff l acc s, literal_iff]
    unfold tok
    by_cases h1 : k = .meth (cs "STRING")
    · subst h1; simp [cs]
    · by_cases h2 : k = .meth (cs "NEWLINE")
      · subst h2; simp [cs]
      · by_cases h3 : k = .meth (cs "OP") ∧ (t = [40] ∨ t = [41])
        · obtain ⟨rfl, h3⟩ := h3; simp [cs, h3]
        · by_cases h4 : k = .meth (cs "COMMENT") ∨ k = .meth (cs "NL") ∨ k = .meth (cs "ENCODING")
          · simp only [h1, h2, h3, h4, false_or, false_implies, true_or, or_true, true_implies, not_true_eq_false, true_and, and_true, if_false, if_true]
          · simp only [h1, h2, h3, h4, or_false, false_implies, not_false_eq_true, true_implies, true_and, if_false]; exact Iff.rfl
/-- A TokenError, UnicodeDecodeError or SyntaxError anywhere is no first line; other exceptions go on. -/
def SourceSynopsisAt (file : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => ReadP file "readline" w s x fun r s => On (w.ask "tokenize.generate_tokens" [r] s) x fun p s => IsPair p s x fun l last => IsList l s x fun l => TokensAt last w x l [] s)
  ["TokenError", "UnicodeDecodeError", "SyntaxError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem sourceSynopsis_iff {f w s y} : SourceSynopsisAt f w s y ↔ y = sourceSynopsis f w s := by
  unfold sourceSynopsis; simp only [try_else]
  exact tried_iff (fun _ => by simp only [bind_run, ask_run]; exact readP_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => tokens_iff _ _ _) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### synopsis (:348-385) -/
/-- `t.splitlines()[0]` -/
def line0 (t : T) : M T := if t = [] then raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")) else return t.takeWhile fun c => !UnicodeObj.isLinebreak c
/-- `m.__doc__` for a module; None, numbers and texts have the docstring of their type, which is left out here. -/
def readDoc (m : V) : M V := if plain m = true then raise badShape else readA m "__doc__"
def ReadDoc (m : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (plain m = true → y = (.error badShape, s)) ∧ (¬plain m = true → Read m "__doc__" w s y K)
theorem readDoc_iff {m w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ReadDoc m w s y K ↔ y = Then (readDoc m w s) k := by
  unfold readDoc ReadDoc; rw [ite_run, then_ite]; exact if_iff Iff.rfl (read_iff h)
def docLine (module : V) : M V := do if (← readDoc module).truth = true then return .str (← line0 (← asText (← readDoc module) "splitlines")) else return .none
def endsAny (t : T) (l : List T) : Prop := ∃ x ∈ l, x <:+ t
instance (t l) : Decidable (endsAny t l) := inferInstanceAs (Decidable (∃ x ∈ l, x <:+ t))
def binSynopsis (loader : String) (filename : V) : M (Option V) := do
  let ld ← call loader [st "__temp__", filename]
  let spec ← call "importlib.util.spec_from_file_location" [st "__temp__", filename] [(cs "loader", ld)]
  match ← tryX (do return some (← call "importlib._bootstrap._load" [spec])) ["BaseException"] fun _ => return none with
  | none => return none
  | some module => do let _ ← call "del sys.modules" [st "__temp__"]; return some (← docLine module)
def srcSynopsis (filename : V) : M (Option V) := do
  match ← tryX (do return some (← call "tokenize.open" [filename])) ["OSError"] fun _ => return none with
  | none => return none
  | some file => return some (← withM file fun _ => call "source_synopsis" [file])
def keep (cache filename mtime : V) (r : Option V) : M V := match r with
  | none => return .none
  | some r => do let _ ← call "setitem" [cache, filename, V.list [mtime, r]]; return r
def renew (filename cache mtime : V) : M V := do
  let t ← asText filename "endswith"
  if endsAny t (← textsM (← modA "importlib.machinery" "BYTECODE_SUFFIXES")) then keep cache filename mtime (← binSynopsis "importlib.machinery.SourcelessFileLoader" filename)
  else if endsAny t (← textsM (← modA "importlib.machinery" "EXTENSION_SUFFIXES")) then keep cache filename mtime (← binSynopsis "importlib.machinery.ExtensionFileLoader" filename)
  else keep cache filename mtime (← srcSynopsis filename)
def synopsis (filename cache : V) : M V := do
  let mtime ← readP (← call "os.stat" [filename]) "st_mtime"
  let (last, result) ← pair (← call "cache.get" [cache, filename, V.list [.none, .none]])
  if (← (if last = .none then return .bool true else ltM last mtime)).truth = true then renew filename cache mtime
  else return result
def synopsisA (filename : V) (cache : Option V) : M V := synopsis filename (dflt cache (.meth (cs "synopsis.cache")))
/-- The text up to the first of the characters that end a line -/
def Line0 (t r : T) : Prop := (∀ c ∈ r, UnicodeObj.isLinebreak c = false) ∧ ∃ u, t = r ++ u ∧ ∀ c, u.head? = some c → UnicodeObj.isLinebreak c = true
theorem line0_iff {t r} : Line0 t r ↔ r = t.takeWhile fun c => !UnicodeObj.isLinebreak c := by
  constructor
  · rintro ⟨h1, u, rfl, h2⟩; exact (takeWhile_stop (p := fun c => !UnicodeObj.isLinebreak c) (fun c hc => by simp [h1 c hc]) fun c hc => by simp [h2 c hc]).1.symm
  · rintro rfl
    refine ⟨fun c hc => by simpa using Pdb.mem_takeWhile hc, t.dropWhile fun c => !UnicodeObj.isLinebreak c, (List.takeWhile_append_dropWhile).symm, fun c hc => ?_⟩
    have := List.head?_dropWhile_not (p := fun c => !UnicodeObj.isLinebreak c) (l := t); rw [hc] at this; simpa using this
/-- What is found is kept with the time, and given. -/
def KeptAt (cache filename mtime r : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "setitem" [cache, filename, V.list [mtime, r]] s) y fun _ s => y = (.ok r, s)
def DocLineAt (module : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadDoc module w s y fun d s => (d.truth = true → ReadDoc module w s y fun d s => AsText d "splitlines" s y fun t =>
    (t = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧ (¬t = [] → ∀ r, Line0 t r → K (.str r) s)) ∧ (¬d.truth = true → K .none s)
/-- A file that has to be imported: any exception of this gives None, which is not kept; the module leaves sys.modules, and its docstring gives the first line. -/
def BinAt (loader : String) (filename cache mtime : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask loader [.str (cs "__temp__"), filename] s) y fun ld s =>
  On (w.ask "importlib.util.spec_from_file_location" [.str (cs "__temp__"), filename] s [(cs "loader", ld)]) y fun spec s =>
  Or (w.ask "importlib._bootstrap._load" [spec] s) ["BaseException"] y (fun _ s => y = (.ok .none, s)) fun module s => On (w.ask "del sys.modules" [.str (cs "__temp__")] s) y fun _ s =>
  DocLineAt module w s y fun r s => KeptAt cache filename mtime r w s y
/-- A file of text: an OSError at its opening gives None, which is not kept; else source_synopsis gives the line, and the file is closed. -/
def SrcAt (filename cache mtime : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "tokenize.open" [filename] s) ["OSError"] y (fun _ s => y = (.ok .none, s)) fun file s =>
  Step (Within file (fun _ s x => x = w.ask "source_synopsis" [file] s) w s) y fun r s => KeptAt cache filename mtime r w s y
/-- The end of the name says how the file is read. -/
def NewAt (filename cache mtime : V) (w : World) (s : S) (y : R V) : Prop := AsText filename "endswith" s y fun t => OfMod s "importlib.machinery" "BYTECODE_SUFFIXES" y fun b => IsTexts b s y fun b =>
    ((∃ x ∈ b, x <:+ t) → BinAt "importlib.machinery.SourcelessFileLoader" filename cache mtime w s y) ∧ (¬(∃ x ∈ b, x <:+ t) → OfMod s "importlib.machinery" "EXTENSION_SUFFIXES" y fun e => IsTexts e s y fun e =>
      ((∃ x ∈ e, x <:+ t) → BinAt "importlib.machinery.ExtensionFileLoader" filename cache mtime w s y) ∧ (¬(∃ x ∈ e, x <:+ t) → SrcAt filename cache mtime w s y))
/-- What is kept is given while the file is not newer. -/
def SynopsisAt (filename cache : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.stat" [filename] s) y fun o s => ReadP o "st_mtime" w s y fun mtime s =>
  On (w.ask "cache.get" [cache, filename, V.list [.none, .none]] s) y fun p s => IsPair p s y fun last result =>
  (last = .none → NewAt filename cache mtime w s y) ∧ (¬last = .none → Step (LessAt last mtime w s) y fun b s => (b.truth = true → NewAt filename cache mtime w s y) ∧ (¬b.truth = true → y = (.ok result, s)))
theorem docLine_iff {m w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : DocLineAt m w s y K ↔ y = Then (docLine m w s) k := by
  unfold docLine DocLineAt; simp only [bind_run, ite_run, then_then, then_ite, the_iff fun _ => line0_iff]
  refine readDoc_iff fun _ _ => if_iff (readDoc_iff fun _ _ => asText_iff fun t => ?_) (h _ _)
  unfold line0; rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _ _)
theorem bin_iff {l f c m w s y} : BinAt l f c m w s y ↔ y = Then (binSynopsis l f w s) fun r => keep c f m r w := by
  unfold binSynopsis; simp only [bind_run, ask_run, then_then]
  refine on_iff fun _ _ => on_iff fun spec s => ?_
  have e : tryX (do return some (← call "importlib._bootstrap._load" [spec])) ["BaseException"] (fun _ => return none) w s = Else (w.ask "importlib._bootstrap._load" [spec] s) ["BaseException"] (fun _ s => (.ok none, s)) fun m s => (.ok (some m), s) := by
    unfold tryX; simp only [bind_run, ask_run]; rcases w.ask "importlib._bootstrap._load" [spec] s with ⟨_ | _, _⟩ <;> rfl
  rw [e]
  have k : ∀ (r : R V) (g : Option V → S → R V), Then (Else r ["BaseException"] (fun _ s => (.ok none, s)) fun m s => (.ok (some m), s)) g = Else r ["BaseException"] (fun _ s => g none s) fun m s => g (some m) s := fun r g => by
    rcases r with ⟨_ | _, _⟩
    · unfold Else; simp only; split <;> rfl
    · rfl
  rw [k]
  refine or_iff (fun _ _ => Iff.rfl) fun m _ => ?_
  simp only [bind_run, ask_run, then_then]
  exact on_iff fun _ _ => docLine_iff fun r _ => by show KeptAt _ _ _ _ _ _ _ ↔ y = (do let _ ← call "setitem" [c, f, V.list [_, r]]; return r : M V) w _; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
theorem src_iff {f c m w s y} : SrcAt f c m w s y ↔ y = Then (srcSynopsis f w s) fun r => keep c f m r w := by
  unfold srcSynopsis; simp only [bind_run, then_then]
  have e : tryX (do return some (← call "tokenize.open" [f])) ["OSError"] (fun _ => return none) w s = Else (w.ask "tokenize.open" [f] s) ["OSError"] (fun _ s => (.ok none, s)) fun m s => (.ok (some m), s) := by
    unfold tryX; simp only [bind_run, ask_run]; rcases w.ask "tokenize.open" [f] s with ⟨_ | _, _⟩ <;> rfl
  rw [e]
  have k : ∀ (r : R V) (g : Option V → S → R V), Then (Else r ["OSError"] (fun _ s => (.ok none, s)) fun m s => (.ok (some m), s)) g = Else r ["OSError"] (fun _ s => g none s) fun m s => g (some m) s := fun r g => by
    rcases r with ⟨_ | _, _⟩
    · unfold Else; simp only; split <;> rfl
    · rfl
  rw [k]
  refine or_iff (fun _ _ => Iff.rfl) fun file _ => ?_
  simp only [bind_run, then_then]
  exact step_iff (fun _ => within_iff fun _ _ _ => Iff.rfl) fun r _ => by show KeptAt _ _ _ _ _ _ _ ↔ y = (do let _ ← call "setitem" [c, f, V.list [_, r]]; return r : M V) w _; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
theorem new_iff {f c m w s y} : NewAt f c m w s y ↔ y = renew f c m w s := by
  unfold renew; simp only [bind_run, ite_run]
  exact asText_iff fun t => ofMod_iff fun _ => isTexts_iff fun b => if_iff (c := endsAny t b) bin_iff (ofMod_iff fun _ => isTexts_iff fun e => if_iff (c := endsAny t e) bin_iff src_iff)
theorem synopsis_iff {f c w s y} : SynopsisAt f c w s y ↔ y = synopsis f c w s := by
  unfold synopsis; simp only [bind_run, ite_run, ask_run, then_ite, pure_run, then_ok]
  refine on_iff fun _ _ => readP_iff fun m _ => on_iff fun _ _ => isPair_iff fun last res => ?_
  refine if_iff ?_ (step_iff (fun _ => less_iff) fun _ _ => if_iff new_iff Iff.rfl)
  exact new_iff.trans (by rw [if_pos (show (V.bool true).truth = true by decide)])

/-! ### ErrorDuringImport, importfile, safeimport (:387-464) -/
def exOf : V → Option X
  | .cons m (.cons (.str t) .nil) => (textsOf m).map fun l => ⟨l, t⟩
  | _ => none
def unpack3X (n : Nat) : X := valueX (if n < 3 then cs "not enough values to unpack (expected 3, got " ++ (Bd.num n ++ cs ")") else cs "too many values to unpack (expected 3, got " ++ (Bd.num n ++ cs ")"))
/-- exc_info is a tuple, marked as in Dt/Help.lean, an exception, or another value. -/
def importErr (filename info : V) : M V := do
  match tupleOf info with
  | some l =>
    let _ ← call "warnings.warn" [st "A tuple value for exc_info is deprecated, use an exception instance", .meth (cs "DeprecationWarning")]
    match l with
    | [a, b, c] => do puts [(cs "self.exc", a), (cs "self.value", b), (cs "self.tb", c), (cs "self.filename", filename)]; return .none
    | l => raise (unpack3X l.length)
  | none => match exOf info with
    | some e => do puts [(cs "self.exc", .meth (e.mro.headD [])), (cs "self.value", info), (cs "self.tb", tbOf e), (cs "self.filename", filename)]; return .none
    | none => raise (builtinX "AssertionError" [])
/-- `v.__name__`, which is the name for a class that is known by it -/
def nameOf (v : V) : M V := match v with | .meth n => return .str n | v => readP v "__name__"
def importErrStr : M V := do
  let exc ← nameOf (← getA (cs "self.exc") "ErrorDuringImport")
  let f ← strM (← getA (cs "self.filename") "ErrorDuringImport")
  let e ← strM exc
  return .str (cs "problem in " ++ (f ++ (cs " - " ++ (e ++ (cs ": " ++ (← strM (← getA (cs "self.value") "ErrorDuringImport")))))))
/-- A tuple is taken apart into three, after a warning; of an exception its class, itself and its traceback are kept; any other value is an AssertionError. -/
def ImportErrAt (filename info : V) (w : World) (s : S) (y : R V) : Prop :=
  let Kept (a b c : V) (s : S) : Prop := y = (.ok .none, s.put [(cs "self.exc", a), (cs "self.value", b), (cs "self.tb", c), (cs "self.filename", filename)])
  (∀ l, tupleOf info = some l → On (w.ask "warnings.warn" [.str (cs "A tuple value for exc_info is deprecated, use an exception instance"), .meth (cs "DeprecationWarning")] s) y fun _ s =>
    (∀ a b c, l = [a, b, c] → Kept a b c s) ∧ (l.length < 3 → y = (.error (valueX (cs "not enough values to unpack (expected 3, got " ++ (Bd.num l.length ++ cs ")"))), s)) ∧
    (3 < l.length → y = (.error (valueX (cs "too many values to unpack (expected 3, got " ++ (Bd.num l.length ++ cs ")"))), s))) ∧
  (tupleOf info = none → (∀ e, info = excObj e → Kept (.meth (e.mro.headD [])) info (tbOf e) s) ∧ ((∀ e, info ≠ excObj e) → y = (.error (builtinX "AssertionError" []), s)))
theorem textsOf_map (l : List T) : textsOf (V.list (l.map .str)) = some l := by
  unfold textsOf; rw [members_list]
  show (l.map V.str).mapM _ = _
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
theorem exOf_iff {v e} : exOf v = some e ↔ v = excObj e := by
  constructor
  · intro h; unfold exOf at h; split at h
    · rename_i m t
      obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.1 h; subst h2
      unfold textsOf at h1
      cases hm : m.members with
      | none => rw [hm] at h1; cases h1
      | some q => rw [hm] at h1; rw [members_some hm, texts_eq h1]; rfl
    · cases h
  · rintro rfl
    unfold exOf excObj V.list
    show (textsOf (V.list (e.mro.map .str))).map _ = _
    rw [textsOf_map]; rfl
theorem importErr_iff {f i w s y} : ImportErrAt f i w s y ↔ y = importErr f i w s := by
  unfold ImportErrAt importErr
  cases h : tupleOf i with
  | some l =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, bind_run, ask_run]
    refine on_iff fun _ s => ?_
    match l with
    | [] => exact ⟨fun h => h.2.1 (by decide), fun h => ⟨fun _ _ _ e => (by cases e), fun _ => h, fun e => absurd e (by decide)⟩⟩
    | [a] => exact ⟨fun h => h.2.1 (by simp), fun h => ⟨fun _ _ _ e => (by cases e), fun _ => h, fun e => absurd e (by simp)⟩⟩
    | [a, b] => exact ⟨fun h => h.2.1 (by simp), fun h => ⟨fun _ _ _ e => (by cases e), fun _ => h, fun e => absurd e (by simp)⟩⟩
    | [a, b, c] => exact ⟨fun h => h.1 a b c rfl, fun h => ⟨fun _ _ _ e => (by cases e; exact h), fun e => absurd e (by simp), fun e => absurd e (by simp)⟩⟩
    | a :: b :: c :: d :: l =>
      have n : ¬(a :: b :: c :: d :: l).length < 3 := by simp
      have e : (raise (unpack3X (a :: b :: c :: d :: l).length) : M V) w s = (.error (valueX (cs "too many values to unpack (expected 3, got " ++ (Bd.num (a :: b :: c :: d :: l).length ++ cs ")"))), s) := by unfold unpack3X; rw [if_neg n]; rfl
      show _ ↔ y = (raise (unpack3X (a :: b :: c :: d :: l).length) : M V) w s
      rw [e]
      exact ⟨fun h => h.2.2 (by simp), fun h => ⟨fun _ _ _ e => (by cases e), fun e => absurd e n, fun _ => h⟩⟩
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]
    cases q : exOf i with
    | some e =>
      have := exOf_iff.1 q; subst this
      exact ⟨fun h => h.1 e rfl, fun h => ⟨fun e2 p => by have := exOf_iff.2 p; rw [q] at this; cases this; exact h, fun n => absurd rfl (n e)⟩⟩
    | none =>
      have n : ∀ e, i ≠ excObj e := fun e p => by rw [exOf_iff.2 p] at q; cases q
      exact ⟨fun h => h.2 n, fun h => ⟨fun e p => absurd p (n e), fun _ => h⟩⟩
def NameOf (v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (∀ n, v = .meth n → K (.str n) s) ∧ ((∀ n, v ≠ .meth n) → ReadP v "__name__" w s y K)
theorem nameOf_iff {v w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NameOf v w s y K ↔ y = Then (nameOf v w s) k := by
  by_cases q : ∃ n, v = .meth n
  · obtain ⟨n, rfl⟩ := q; exact ⟨fun l => (h _ _).1 (l.1 n rfl), fun l => ⟨fun _ p => (by cases p; exact (h _ _).2 l), fun m => absurd rfl (m n)⟩⟩
  · have n : ∀ n, v ≠ .meth n := fun t p => q ⟨t, p⟩
    have e : nameOf v = readP v "__name__" := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e]; exact ⟨fun l => (readP_iff h).1 (l.2 n), fun l => ⟨fun t p => absurd p (n t), fun _ => (readP_iff h).2 l⟩⟩
/-- The name of the class is read; then the filename, this name and the value, each read and written as by str before the next one is read: Python compiles a `%` with a tuple behind it in this way. -/
def ImportErrStrAt (w : World) (s : S) (y : R V) : Prop := Get s "self.exc" "ErrorDuringImport" y fun c => NameOf c w s y fun e s => Get s "self.filename" "ErrorDuringImport" y fun f =>
  Str f w s y fun f s => Str e w s y fun e s => Get s "self.value" "ErrorDuringImport" y fun v => Str v w s y fun v s => y = (.ok (.str (cs "problem in " ++ (f ++ (cs " - " ++ (e ++ (cs ": " ++ v)))))), s)
theorem importErrStr_iff {w s y} : ImportErrStrAt w s y ↔ y = importErrStr w s := by
  unfold importErrStr; simp only [bind_run]
  exact get_iff fun _ => nameOf_iff fun _ _ => get_iff fun _ => str_iff fun _ _ => str_iff fun _ _ => get_iff fun _ => str_iff fun _ _ => Iff.rfl

/-- `raise ErrorDuringImport(filename, err)` -/
def raiseEdi (filename : V) (e : X) : M V := do raiseV (← call "ErrorDuringImport" [filename, excObj e])
def RaiseEdi (filename : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ErrorDuringImport" [filename, excObj e] s) y fun v s => Raised v s y
theorem raiseEdi_iff {f e w s y} : RaiseEdi f e w s y ↔ y = raiseEdi f e w s := by unfold raiseEdi; simp only [bind_run, ask_run]; exact on_iff fun _ _ => raised_v
def bytesOf (v : V) : Option T := match v with | .cons (.meth n) (.cons (.str t) .nil) => if n = cs "bytes" then some t else none | _ => none
def importFile (path : V) : M V := do
  let magic ← modA "importlib.util" "MAGIC_NUMBER"
  match bytesOf magic with
  | none => raise badShape
  | some m =>
    let file ← call "open" [path, st "rb"]
    let got ← withM file fun file => call "read" [file, .int m.length]
    let filename ← call "os.path.basename" [path]
    let (name, _) ← pair (← call "os.path.splitext" [filename])
    let loader ← (if magic = got then call "importlib._bootstrap_external.SourcelessFileLoader" [name, path] else call "importlib._bootstrap_external.SourceFileLoader" [name, path])
    let spec ← call "importlib.util.spec_from_file_location" [name, path] [(cs "loader", loader)]
    tryX (call "importlib._bootstrap._load" [spec]) ["BaseException"] fun e => raiseEdi path e
def Magic (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ m, bytesOf v = some m → K m) ∧ (bytesOf v = none → y = (.error badShape, s))
/-- The file is bytecode when it begins with the magic number; the loader for it, or for source, gives the module. Any exception of this step, a SystemExit too, becomes an ErrorDuringImport. -/
def ImportFileAt (path : V) (w : World) (s : S) (y : R V) : Prop := OfMod s "importlib.util" "MAGIC_NUMBER" y fun magic => Magic magic s y fun m => On (w.ask "open" [path, .str (cs "rb")] s) y fun file s =>
  Step (Within file (fun file s x => x = w.ask "read" [file, .int m.length] s) w s) y fun got s => On (w.ask "os.path.basename" [path] s) y fun filename s => On (w.ask "os.path.splitext" [filename] s) y fun p s => IsPair p s y fun name _ =>
  Step (Choice (magic = got) (w.ask "importlib._bootstrap_external.SourcelessFileLoader" [name, path] s) (w.ask "importlib._bootstrap_external.SourceFileLoader" [name, path] s)) y fun loader s =>
  On (w.ask "importlib.util.spec_from_file_location" [name, path] s [(cs "loader", loader)]) y fun spec s =>
  Or (w.ask "importlib._bootstrap._load" [spec] s) ["BaseException"] y (fun e s => RaiseEdi path e w s y) fun v s => y = (.ok v, s)
theorem importFile_iff {p w s y} : ImportFileAt p w s y ↔ y = importFile p w s := by
  unfold importFile; simp only [bind_run]
  refine ofMod_iff fun magic => ?_
  unfold Magic
  cases bytesOf magic with
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact Iff.rfl
  | some m =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, bind_run, ite_run, ask_run, try_else]
    exact on_iff fun _ _ => step_iff (fun _ => within_iff fun _ _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => step_iff (fun _ => choice_iff) fun _ _ => on_iff fun _ _ => or_iff (fun _ _ => raiseEdi_iff) fun _ _ => Iff.rfl

/-- `cache[key] = sys.modules[key]; del sys.modules[key]` -/
def moveOut (cache : V) (key : T) : M V := do
  let m ← call "sys.modules[]" [.str key]
  let _ ← call "setitem" [cache, .str key, m]
  call "del sys.modules" [.str key]
def forget (path : T) (cache : V) : M V := do
  if (← call "in sys.modules" [.str path]).truth = true then
    if (← call "in sys.builtin_module_names" [.str path]).truth = true then return .none
    else do
      let l ← textsM (← call "iter sys.modules")
      eachP (moveOut cache) (path :: l.filter fun m => decide (path ++ [46] <+: m))
  else return .none
def notImported (path : T) (e : X) : M V := do
  if (← call "in sys.modules" [.str path]).truth = true then raiseEdi (← readP (← call "sys.modules[]" [.str path]) "__file__") e
  else if e.mro.head? = some (cs "SyntaxError") then raiseEdi (← readA (excObj e) "filename") e
  else if e.is "ImportError" = true then
    if (← eqM (← readA (excObj e) "name") (.str path)).truth = true then return .none else raiseEdi (.str path) e
  else raiseEdi (.str path) e
def safeImport (path : T) (force cache : V) : M V := tryX (do
  let _ ← (if force.truth = true then forget path cache else return .none)
  call "importlib.import_module" [.str path]) ["BaseException"] fun e => notImported path e
def safeImportA (path : T) (force cache : Option V) : M V := safeImport path (dflt force (.int 0)) (dflt cache (.meth (cs "safeimport.cache")))
/-- A module that is there, and is not built in, is put into the cache and taken from sys.modules, and then those whose names begin with its name and a dot. -/
def ForgetAt (path : T) (cache : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "in sys.modules" [.str path] s) y fun a s => (a.truth = true → On (w.ask "in sys.builtin_module_names" [.str path] s) y fun b s =>
  (b.truth = true → y = (.ok .none, s)) ∧ (¬b.truth = true → On (w.ask "iter sys.modules" [] s) y fun l s => IsTexts l s y fun l =>
    Every (fun key s y => On (w.ask "sys.modules[]" [.str key] s) y fun m s => On (w.ask "setitem" [cache, .str key, m] s) y fun _ s => y = w.ask "del sys.modules" [.str key] s) y (path :: l.filter fun m => decide (path ++ cs "." <+: m)) s)) ∧
  (¬a.truth = true → y = (.ok .none, s))
theorem forget_iff {p c w s y} : ForgetAt p c w s y ↔ y = forget p c w s := by
  unfold forget; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => isTexts_iff fun _ => every_iff (w := w) (f := moveOut c) (fun key s z => by unfold moveOut; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) _ _)) Iff.rfl
/-- What an exception becomes: an error with the file of the module when this is there; with the filename of a SyntaxError (no subclass); None for an ImportError with the name of the module; else an error with the path. -/
def NotImportedAt (path : T) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "in sys.modules" [.str path] s) y fun a s =>
  (a.truth = true → On (w.ask "sys.modules[]" [.str path] s) y fun m s => ReadP m "__file__" w s y fun f s => RaiseEdi f e w s y) ∧
  (¬a.truth = true → (e.mro.head? = some (cs "SyntaxError") → Read (excObj e) "filename" w s y fun f s => RaiseEdi f e w s y) ∧
    (¬e.mro.head? = some (cs "SyntaxError") → (e.is "ImportError" = true → Read (excObj e) "name" w s y fun n s => Compared n (.str path) w s y fun b s => (b.truth = true → y = (.ok .none, s)) ∧ (¬b.truth = true → RaiseEdi (.str path) e w s y)) ∧
      (¬e.is "ImportError" = true → RaiseEdi (.str path) e w s y)))
theorem notImported_iff {p e w s y} : NotImportedAt p e w s y ↔ y = notImported p e w s := by
  unfold notImported; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => raiseEdi_iff) (if_iff (read_iff fun _ _ => raiseEdi_iff) (if_iff (read_iff fun _ _ => compared_iff fun _ _ => if_iff Iff.rfl raiseEdi_iff) raiseEdi_iff))
def SafeImportAt (path : T) (force cache : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => Step (fun z => (force.truth = true → ForgetAt path cache w s z) ∧ (¬force.truth = true → z = (.ok .none, s))) x fun _ s => x = w.ask "importlib.import_module" [.str path] s)
  ["BaseException"] y (fun e s => NotImportedAt path e w s y) fun v s => y = (.ok v, s)
theorem safeImport_iff {p f c w s y} : SafeImportAt p f c w s y ↔ y = safeImport p f c w s := by
  unfold safeImport; simp only [try_else]
  exact tried_iff (fun _ => by simp only [bind_run, ite_run]; exact step_iff (fun _ => if_iff forget_iff Iff.rfl) fun _ _ => Iff.rfl) (fun _ _ => notImported_iff) fun _ _ => Iff.rfl

/-! ### describe, locate, resolve (:1639-1710) -/
def withKind (kind : String) (o : V) : M V := do concatM (cs kind) (← readP o "__name__")
def memberOf (kind : String) (o : V) : M V := do
  let m ← strM (← readP (← readP o "__objclass__") "__module__")
  let c ← strM (← readP (← readP o "__objclass__") "__name__")
  return .str (cs kind ++ (m ++ (46 :: (c ++ (46 :: (← strM (← readP o "__name__")))))))
def typeNamed (o : V) : M V := do readP (← call "type" [o]) "__name__"
/-- `if f(o): return A`, one after the other -/
def firstKind (o : V) (E : M V) : List (String × M V) → M V
  | [] => E
  | (f, A) :: l => do if (← call f [o]).truth = true then A else firstKind o E l
def describe (o : V) : M V := firstKind o (typeNamed o) [
  ("inspect.ismodule", do
    if (← call "in sys.builtin_module_names" [← readP o "__name__"]).truth = true then withKind "built-in module " o
    else if (← call "hasattr" [o, st "__path__"]).truth = true then withKind "package " o else withKind "module " o),
  ("inspect.isbuiltin", withKind "built-in function " o), ("inspect.isgetsetdescriptor", memberOf "getset descriptor " o), ("inspect.ismemberdescriptor", memberOf "member descriptor " o),
  ("inspect.isclass", withKind "class " o), ("inspect.isfunction", withKind "function " o), ("inspect.ismethod", withKind "method " o), ("inspect.ismethodwrapper", withKind "method wrapper " o),
  ("inspect.ismethoddescriptor", tryX (withKind "method descriptor " o) ["AttributeError"] fun _ => typeNamed o)]
def WithKind (kind : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun n s => ConcatAt (cs kind) n w s y
/-- Each of the three is written as by str before the next one is read. -/
def MemberOf (kind : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__objclass__" w s y fun c s => ReadP c "__module__" w s y fun m s => Str m w s y fun m s =>
  ReadP o "__objclass__" w s y fun c s => ReadP c "__name__" w s y fun c s => Str c w s y fun c s => ReadP o "__name__" w s y fun n s => Str n w s y fun n s => y = (.ok (.str (cs kind ++ (m ++ (cs "." ++ (c ++ (cs "." ++ n)))))), s)
def TypeNamed (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => ReadP t "__name__" w s y fun n s => y = (.ok n, s)
theorem withKind_iff {k o w s y} : WithKind k o w s y ↔ y = withKind k o w s := by unfold withKind; simp only [bind_run]; exact readP_iff fun _ _ => concat_iff
theorem memberOf_iff {k o w s y} : MemberOf k o w s y ↔ y = memberOf k o w s := by
  unfold memberOf; simp only [bind_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl
theorem typeNamed_iff {o w s y} : TypeNamed o w s y ↔ y = typeNamed o w s := by unfold typeNamed; simp only [bind_run, ask_run]; exact on_iff fun _ _ => readP_run
/-- The questions one after the other; the first that is true says how the name is written, and the name of the type stands behind all. -/
def DescribeAt (o : V) (w : World) (s : S) (y : R V) : Prop :=
  let If (f : String) (A N : S → Prop) (s : S) : Prop := On (w.ask f [o] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → N s)
  let Kind (k : String) (s : S) : Prop := WithKind k o w s y
  (If "inspect.ismodule" (fun s => ReadP o "__name__" w s y fun n s => On (w.ask "in sys.builtin_module_names" [n] s) y fun b s => (b.truth = true → Kind "built-in module " s) ∧
      (¬b.truth = true → On (w.ask "hasattr" [o, .str (cs "__path__")] s) y fun p s => (p.truth = true → Kind "package " s) ∧ (¬p.truth = true → Kind "module " s))) <|
    If "inspect.isbuiltin" (Kind "built-in function ") <| If "inspect.isgetsetdescriptor" (fun s => MemberOf "getset descriptor " o w s y) <| If "inspect.ismemberdescriptor" (fun s => MemberOf "member descriptor " o w s y) <|
    If "inspect.isclass" (Kind "class ") <| If "inspect.isfunction" (Kind "function ") <| If "inspect.ismethod" (Kind "method ") <| If "inspect.ismethodwrapper" (Kind "method wrapper ") <|
    If "inspect.ismethoddescriptor" (fun s => Tried (WithKind "method descriptor " o w s) ["AttributeError"] y (fun _ s => TypeNamed o w s y) fun v s => y = (.ok v, s)) fun s => TypeNamed o w s y) s
theorem describe_iff {o w s y} : DescribeAt o w s y ↔ y = describe o w s := by
  unfold describe; simp only [firstKind, bind_run, ite_run, ask_run, try_else]
  refine on_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff withKind_iff withKind_iff)) (on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff memberOf_iff (on_iff fun _ _ => if_iff memberOf_iff
    (on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff withKind_iff (on_iff fun _ _ => if_iff
    (tried_iff (fun _ => withKind_iff) (fun _ _ => typeNamed_iff) fun _ _ => Iff.rfl) typeNamed_iff))))))))
/-- The module of the longest start of the name that can be imported, and the parts behind it -/
def descend (force : V) : V → List T → List T → M (V × List T)
  | m, _, [] => return (m, [])
  | m, done, p :: l => do
    let next ← call "safeimport" [.str (joinC 46 (done ++ [p])), force]
    if next.truth = true then descend force next (done ++ [p]) l else return (m, p :: l)
def walk : V → List T → M V
  | o, [] => return o
  | o, p :: l => fun w s => Else (w.ask "getattr" [o, .str p] s) ["AttributeError"] (fun _ s => (.ok .none, s)) fun v s => walk v l w s
def locate (path force : V) : M V := do
  let t ← asText path "split"
  let (m, rest) ← descend force .none [] ((splitC 46 t).filter (· ≠ []))
  walk (if m.truth = true then m else .meth (cs "builtins")) rest
def locateA (path : V) (force : Option V) : M V := locate path (dflt force (.int 0))
/-- Longer and longer starts of the name are imported while this gives a module. -/
def Descend (force : V) (w : World) (y : R V) (K : V → List T → S → Prop) : V → List T → List T → S → Prop
  | m, _, [], s => K m [] s
  | m, done, p :: l, s => On (w.ask "safeimport" [.str (joinC 46 (done ++ [p])), force] s) y fun next s => (next.truth = true → Descend force w y K next (done ++ [p]) l s) ∧ (¬next.truth = true → K m (p :: l) s)
def Walk (w : World) (y : R V) : V → List T → S → Prop
  | o, [], s => y = (.ok o, s)
  | o, p :: l, s => Or (w.ask "getattr" [o, .str p] s) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun v s => Walk w y v l s
/-- The parts behind the module are attributes of it, or of builtins when there is no module; an AttributeError gives None. -/
def LocateAt (path force : V) (w : World) (s : S) (y : R V) : Prop := AsText path "split" s y fun t => ∀ ls, Parts 46 t ls → Descend force w y (fun m rest s => (m.truth = true → Walk w y m rest s) ∧ (¬m.truth = true → Walk w y (.meth (cs "builtins")) rest s)) .none [] (ls.filter (· ≠ [])) s
theorem descend_iff {f w y K} {k : V × List T → S → R V} (h : ∀ m r s, K m r s ↔ y = k (m, r) s) : ∀ l m d s, Descend f w y K m d l s ↔ y = Then (descend f m d l w s) k
  | [], m, d, s => h _ _ _
  | p :: l, m, d, s => by unfold Descend descend; simp only [bind_run, ite_run, ask_run, then_then, then_ite]; exact on_iff fun _ _ => if_iff (descend_iff h l _ _ _) (h _ _ _)
theorem walk_iff {w y} : ∀ l o s, Walk w y o l s ↔ y = walk o l w s
  | [], _, _ => Iff.rfl
  | p :: l, o, s => by unfold Walk walk; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => walk_iff l _ _
theorem locate_iff {p f w s y} : LocateAt p f w s y ↔ y = locate p f w s := by
  unfold locate LocateAt; simp only [bind_run, the_iff fun _ => parts_iff]
  refine asText_iff fun _ => descend_iff (fun m r s => ?_) _ _ _ _
  refine (if_iff (walk_iff r m s) (walk_iff r _ s)).trans ?_
  by_cases h : m.truth = true <;> simp [h]
def noDocX (t : T) : X := builtinX "ImportError" [] (cs "No Python documentation found for " ++ (UnicodeObj.unicodeRepr t ++ cs ".\nUse help() to get the interactive help utility.\nUse help(str) for help on the str class."))
def resolve (thing force : V) : M V := match thing with
  | .str t => do let o ← call "locate" [thing, force]; if o = .none then raise (noDocX t) else return V.list [o, thing]
  | thing => do match ← call "getattr" [thing, st "__name__", .none] with | .str n => return V.list [thing, .str n] | _ => return V.list [thing, .none]
def resolveA (thing : V) (force : Option V) : M V := resolve thing (dflt force (.int 0))
/-- A text is located, and an ImportError when there is nothing; any other thing comes back with its name when this is a text. -/
def ResolveAt (thing force : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ t, thing = .str t → On (w.ask "locate" [thing, force] s) y fun o s => (o = .none → y = (.error (noDocX t), s)) ∧ (¬o = .none → y = (.ok (V.list [o, thing]), s))) ∧
  ((∀ t, thing ≠ .str t) → On (w.ask "getattr" [thing, .str (cs "__name__"), .none] s) y fun n s => (∀ t, n = .str t → y = (.ok (V.list [thing, n]), s)) ∧ ((∀ t, n ≠ .str t) → y = (.ok (V.list [thing, .none]), s)))
theorem resolve_iff {t f w s y} : ResolveAt t f w s y ↔ y = resolve t f w s := by
  by_cases q : ∃ x, t = .str x
  · obtain ⟨x, rfl⟩ := q
    unfold resolve; simp only [bind_run, ite_run, ask_run]
    have k := on_iff (r := w.ask "locate" [.str x, f] s) (y := y) (K := fun o s => (o = .none → y = (.error (noDocX x), s)) ∧ (¬o = .none → y = (.ok (V.list [o, .str x]), s))) fun _ _ => if_iff Iff.rfl Iff.rfl
    exact ⟨fun l => k.1 (l.1 x rfl), fun l => ⟨fun _ p => (by cases p; exact k.2 l), fun n => absurd rfl (n x)⟩⟩
  · have n : ∀ x, t ≠ .str x := fun x p => q ⟨x, p⟩
    have e : resolve t f = (do match ← call "getattr" [t, st "__name__", .none] with | .str n => return V.list [t, .str n] | _ => return V.list [t, .none]) := by cases t <;> first | exact absurd rfl (n _) | rfl
    rw [e]; simp only [bind_run, ask_run]
    have k := on_iff (r := w.ask "getattr" [t, .str (cs "__name__"), .none] s) (y := y) (K := fun n s => (∀ x, n = .str x → y = (.ok (V.list [t, n]), s)) ∧ ((∀ x, n ≠ .str x) → y = (.ok (V.list [t, .none]), s)))
      (k := fun n s => (match n with | .str n => return V.list [t, .str n] | _ => return V.list [t, .none] : M V) w s) fun a s => by
        cases a with
        | str u => exact ⟨fun h => h.1 u rfl, fun h => ⟨fun _ _ => h, fun n => absurd rfl (n u)⟩⟩
        | _ => exact ⟨fun h => h.2 fun _ e => (by cases e), fun h => ⟨fun _ e => (by cases e), fun _ => h⟩⟩
    exact ⟨fun l => k.1 (l.2 n), fun l => ⟨fun x p => absurd p (n x), fun _ => k.2 l⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
