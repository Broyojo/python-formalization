import PyLean.TextLibs.Rt.Log2

/-! Wrong functions for the laws of Log.lean and Log2.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))

def frame (t : T) : St := stOf [(0, "f_code", .obj 1), (1, "co_filename", .str t)]
def tellFile (F : T → T → Bool) (src : T) (k : V) : Mv V := do match ← attrV "co_filename" (← attrV "f_code" k) with | .str t => return .bool (F src t) | _ => unmodelled
theorem internal_at {f : T → V → Mv V} (h : InternalLaw f) (src t : T) : gave (see (f src (.obj 0) (frame t))) = [0, 1, if t == src || (hasSub (cs "importlib") t && hasSub (cs "_bootstrap") t) then 1 else 0] := by
  obtain ⟨b, e, hb⟩ := h src (frame t) 0 1 t rfl rfl
  have : b = (t == src || (hasSub (cs "importlib") t && hasSub (cs "_bootstrap") t)) := by
    rw [Bool.eq_iff_iff, hb, Bool.or_eq_true, Bool.and_eq_true, hasSub_iff, hasSub_iff, beq_iff_eq]
  rw [e, this]; rfl
/-- One of the two words is enough; only the file of the module; the words must be its beginning; a file that ends with that of the module -/
theorem internal_wrong : ¬InternalLaw (tellFile fun src t => t == src || hasSub (cs "importlib") t || hasSub (cs "_bootstrap") t) ∧ ¬InternalLaw (tellFile fun src t => t == src) ∧ ¬InternalLaw (tellFile fun src t => t == src || ((cs "importlib").isPrefixOf t && hasSub (cs "_bootstrap") t)) ∧
    ¬InternalLaw (tellFile fun src t => src.isSuffixOf t || (hasSub (cs "importlib") t && hasSub (cs "_bootstrap") t)) :=
  ⟨fun h => no internal_at h (cs "l.py") (cs "importlib/x.py"), fun h => no internal_at h (cs "l.py") (cs "importlib/_bootstrap.py"), fun h => no internal_at h (cs "l.py") (cs "<frozen importlib._bootstrap>"), fun h => no internal_at h (cs "l.py") (cs "/xl.py")⟩

def isOkU (r : Except V Unit × Heap) : Bool := match r.1 with | .ok _ => true | .error _ => false
def style (t : T) : St := stOf [(0, "_fmt", .str t), (0, "validation_pattern", .name "validation_pattern"), (0, "default_format", .str (cs "%(message)s"))]
theorem percent_at {f : V → Mv Unit} (h : PercentLaw f) (t : T) (ht : Ascii t) : isOkU (see (f (.obj 0) (style t))) = searchField t := by
  obtain ⟨h1, h2⟩ := h (style t) 0 t ht rfl rfl rfl
  rw [← search_iff] at h1 h2
  cases hs : searchField t with
  | true => rw [h1 hs]; rfl
  | false => rw [h2 (by simp [hs])]; rfl
def checkFmt (F : T → Bool) (k : V) : Mv Unit := do match ← attrV "_fmt" k with | .str t => if F t = true then pure () else raise (.exc "ValueError" [.str (cs "Invalid format '" ++ t ++ cs "' for '%' style")]) | _ => unmodelled
/-- A field only at the start; any `%(`; no flags, widths and precisions; every format passes -/
theorem percent_wrong : ¬PercentLaw (checkFmt fieldAt) ∧ ¬PercentLaw (checkFmt (hasSub (cs "%("))) ∧ ¬PercentLaw (checkFmt fun t => hasSub (cs ")s") t && hasSub (cs "%(") t) ∧ ¬PercentLaw (fun _ => pure ()) :=
  ⟨fun h => no percent_at h (cs "a %(m)s") (by decide), fun h => no percent_at h (cs "%()s") (by decide), fun h => no percent_at h (cs "%(m)-5.3d") (by decide), fun h => no percent_at h (cs "message") (by decide)⟩

def isOkV (r : Except V V × St) : Bool := match r.1 with | .ok _ => true | .error _ => false
theorem ident_at {f : V → Mv V} (h : IdentLaw f) (t : T) (ht : Ascii t) : isOkV (f (.str t) (stOf [])) = identB t := by
  obtain ⟨h1, h2⟩ := h (stOf []) t ht
  rw [← ident_iff] at h1 h2
  cases hs : identB t with
  | true => rw [h1 hs]; rfl
  | false => rw [h2 (by simp [hs])]; rfl
def checkIdent (F : T → Bool) (k : V) : Mv V := do match k with | .str t => if F t = true then pure (.bool true) else raise (.exc "ValueError" [.str (cs "Not a valid Python identifier: " ++ UnicodeObj.unicodeRepr t)]) | _ => unmodelled
/-- A digit may be the first; the start of the text is enough; the line end is refused; small letters only -/
theorem ident_wrong : ¬IdentLaw (checkIdent fun t => !t.isEmpty && t.all isWord) ∧ ¬IdentLaw (checkIdent fun t => identB (t.take 1)) ∧ ¬IdentLaw (checkIdent fun t => identB t && t.all isWord) ∧ ¬IdentLaw (checkIdent fun t => identB t && t.all fun c => !(65 ≤ c && c ≤ 90)) :=
  ⟨fun h => no ident_at h (cs "1a") (by decide), fun h => no ident_at h (cs "a-b") (by decide), fun h => no ident_at h (cs "a\n") (by decide), fun h => no ident_at h (cs "aB") (by decide)⟩

def tabs : St := stOf [(0, "facility_names", tabV [(cs "user", 1), (cs "local7", 23)]), (0, "priority_names", tabV [(cs "err", 3), (cs "user", 5)])]
theorem prio_at {g : F3} (h : PriorityLaw g) (f p : V) (nf np : Nat) (hf : Means [(cs "user", 1), (cs "local7", 23)] f nf) (hp : Means [(cs "err", 3), (cs "user", 5)] p np) (hs : np < 8) : gave (see (g (.obj 0, f, p) tabs)) = [0, 2, 0, 8 * nf + np] := by
  obtain ⟨r, e, _, h8⟩ := (h tabs 0 _ _ f p rfl rfl).1 nf np hf hp
  rw [e, h8 hs]; simp only [see, gave, enc]; rw [if_neg (by omega)]; rfl
theorem prio_bit {g : F3} (h : PriorityLaw g) (nf np i : Nat) : (match (g (.obj 0, .int nf, .int np) tabs).1 with | .ok (.int r) => r.toNat.testBit i | _ => false) = ((decide (3 ≤ i) && nf.testBit (i - 3)) || np.testBit i) := by
  obtain ⟨r, e, hb, _⟩ := (h tabs 0 _ _ (.int nf) (.int np) rfl rfl).1 nf np (.inl rfl) (.inl rfl)
  rw [e]; exact hb i
/-- `+` in the place of `|`; without the shift; the shift of the priority; a name of the facility in the table of the priorities -/
theorem priority_wrong : ¬PriorityLaw (fun a => do match a.2.1, a.2.2 with | .int f, .int p => return .int (8 * f + p) | _, _ => Lh.encodePriority Wy a) ∧ ¬PriorityLaw (fun a => do match a.2.1, a.2.2 with | .int f, .int p => return .int (orI f p) | _, _ => Lh.encodePriority Wy a) ∧
    ¬PriorityLaw (fun a => do match a.2.1, a.2.2 with | .int f, .int p => return .int (orI f (p * 8)) | _, _ => Lh.encodePriority Wy a) ∧ ¬PriorityLaw (fun a => do Lh.encodePriority Wy (a.1, ← (do match a.2.1 with | .str t => (match dictGetT t [(.str (cs "err"), .int 3), (.str (cs "user"), .int 5)] with | some v => pure v | none => unmodelled) | v => pure v : Mv V), a.2.2)) :=
  ⟨fun h => no prio_bit h 1 8 3, fun h => no prio_at h (.int 1) (.int 3) 1 3 (.inl rfl) (.inl rfl) (by decide), fun h => no prio_at h (.int 1) (.int 3) 1 3 (.inl rfl) (.inl rfl) (by decide), fun h => no prio_at h (.str (cs "user")) (.int 3) 1 3 (.inr ⟨_, rfl, by decide⟩) (.inl rfl) (by decide)⟩

def recs : St := stOf [(0, "linefmt", .name "linefmt")]
def named : V → T | .int n => [n.toNat] | _ => []
theorem buff_at {f : (V → T) → (V × V → Mv V) → (V × V → Mv V) → Nat → V × V → Mv V} (h : BuffLaw f) (l : List V) (hl : l.length < 9) : gave (see (f named (fun _ => pure (.str (cs "<"))) (fun _ => pure (.str (cs ">"))) 9 (.obj 0, .lst l) recs)) = 0 :: enc (.str (if l.isEmpty = true then [] else cs "<" ++ l.flatMap named ++ cs ">")) := by
  rw [(h named recs 0 9 l hl rfl).1 (cs "<") (cs ">")]; cases l <;> rfl
def buffOf (F : List V → T → T → T) : (V → T) → (V × V → Mv V) → (V × V → Mv V) → Nat → V × V → Mv V := fun _ hd ft _ a => do match a.2, ← hd a, ← ft a with | .lst l, .str h, .str t => return .str (F l h t) | _, _, _ => unmodelled
/-- Header and footer for no records; no footer; a line end after each; the last record first -/
theorem buff_wrong : ¬BuffLaw (buffOf fun l h t => h ++ l.flatMap named ++ t) ∧ ¬BuffLaw (buffOf fun l h t => if l.isEmpty then [] else h ++ l.flatMap named) ∧ ¬BuffLaw (buffOf fun l h t => if l.isEmpty then [] else h ++ (l.flatMap fun x => named x ++ [10]) ++ t) ∧ ¬BuffLaw (buffOf fun l h t => if l.isEmpty then [] else h ++ l.reverse.flatMap named ++ t) :=
  ⟨fun h => no buff_at h [] (by decide), fun h => no buff_at h [.int 1] (by decide), fun h => no buff_at h [.int 1] (by decide), fun h => no buff_at h [.int 1, .int 2] (by decide)⟩

def writes (t : T) : V → V → V → T := fun _ _ _ => t
def excOf (F : T → T) : (V → V → V → T) → V × V → Mv V := fun X a => match a.2 with | .tup [a, b, c] => pure (.str (F (X a b c))) | _ => unmodelled
theorem exception_at {f : (V → V → V → T) → V × V → Mv V} (h : ExceptionLaw f) (y : T) : gave (see (f (writes (y ++ [10])) (.none, .tup [.none, .none, .none]) (stOf []))) = 0 :: enc (.str y) := by
  have := (h (writes (y ++ [10])) (stOf []) .none .none .none .none).1 y rfl
  simp only [gave, see, this]
/-- With its line end; without all line ends at the end; without the white space at the end; only the last line -/
theorem exception_wrong : ¬ExceptionLaw (excOf id) ∧ ¬ExceptionLaw (excOf fun t => (t.reverse.dropWhile (· == 10)).reverse) ∧ ¬ExceptionLaw (excOf fun t => (t.reverse.dropWhile fun c => c == 10 || c == 32).reverse) ∧ ¬ExceptionLaw (excOf fun t => (t.dropLast.reverse.takeWhile (· != 10)).reverse) :=
  ⟨fun h => no exception_at h (cs "E: x"), fun h => no exception_at h (cs "E: \n"), fun h => no exception_at h (cs "E: "), fun h => no exception_at h (cs "T\nE")⟩

def text1 (F : T → T) : V → Mv V := fun v => match v with | .str t => pure (.str (F t)) | _ => unmodelled
theorem base_at {f : V → Mv V} (h : BaseLaw f) (a r z : T) (h1 : a = [] ∨ a.getLast? = some 47) (h2 : 47 ∉ r) (h3 : ∀ c ∈ z, c = 47) (h4 : r = [] → a = []) : gave (see (f (.str (a ++ r ++ z)) (stOf []))) = 0 :: enc (.str r) := by rw [h (stOf []) a r z h1 h2 h3 h4]; rfl
/-- `os.path.basename` itself; only one separator taken away; the path without the separators at its end; the first name -/
theorem base_wrong : ¬BaseLaw (text1 baseName) ∧ ¬BaseLaw (text1 fun t => baseName (if t.getLast? = some 47 then t.dropLast else t)) ∧ ¬BaseLaw (text1 fun t => (t.reverse.dropWhile (· == 47)).reverse) ∧ ¬BaseLaw (text1 fun t => (t.dropWhile (· == 47)).takeWhile (· != 47)) :=
  ⟨fun h => no base_at h (cs "a/") (cs "b") (cs "/") (by decide) (by decide) (by decide) (by decide), fun h => no base_at h (cs "a/") (cs "b") (cs "//") (by decide) (by decide) (by decide) (by decide),
    fun h => no base_at h (cs "a/") (cs "b") (cs "/") (by decide) (by decide) (by decide) (by decide), fun h => no base_at h (cs "a/") (cs "b") (cs "/") (by decide) (by decide) (by decide) (by decide)⟩

def text2 (F : T → T → Bool) : (T → T) → V → V → Mv V := fun real a b => match a, b with | .str a, .str b => pure (.bool (F (real a) (real b))) | _, _ => unmodelled
theorem inside_at {f : (T → T) → V → V → Mv V} (h : InsideLaw f) (l m : List T) (hl : Names l) (hm : Names m) : gave (see (f id (.str (absOf l)) (.str (absOf m)) (stOf []))) = [0, 1, if l.isPrefixOf m then 1 else 0] := by
  obtain ⟨b, e, hb⟩ := h id (stOf []) (absOf l) (absOf m) l m hl hm rfl rfl
  have : b = l.isPrefixOf m := by
    rw [Bool.eq_iff_iff, hb, List.isPrefixOf_iff_prefix]; exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  rw [e, this]; rfl
instance (l : List T) : Decidable (Names l) := inferInstanceAs (Decidable (∀ c ∈ l, c ≠ [] ∧ 47 ∉ c))
/-- The texts without a separator behind them, so that `/a/bc` is in `/a/b`; turned round; a real part only; the same text only -/
theorem inside_wrong : ¬InsideLaw (text2 fun a b => a.isPrefixOf b) ∧ ¬InsideLaw (text2 fun a b => (b ++ [47]).isPrefixOf (a ++ [47])) ∧ ¬InsideLaw (text2 fun a b => (a ++ [47]).isPrefixOf b) ∧ ¬InsideLaw (text2 (· == ·)) :=
  ⟨fun h => no inside_at h [cs "a", cs "b"] [cs "a", cs "bc"] (by decide) (by decide), fun h => no inside_at h [cs "a"] [cs "a", cs "b"] (by decide) (by decide), fun h => no inside_at h [cs "a"] [cs "a"] (by decide) (by decide), fun h => no inside_at h [cs "a"] [cs "a", cs "b"] (by decide) (by decide)⟩
end PyLean.TextLibs.Rt
