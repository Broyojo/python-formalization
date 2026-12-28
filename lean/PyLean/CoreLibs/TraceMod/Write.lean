import PyLean.CoreLibs.TraceMod.SourceWrong
import PyLean.CoreLibs.PstatsMod.Sort
import PyLean.CoreLibs.PstatsMod.Report

/-! Lib/trace.py, CPython 3.15.2: `CoverageResults.write_results`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-! ### Sorting tuples of texts -/

/-- `<` of two tuples of texts: the first place where they differ decides. -/
def ltKey : List Txt → List Txt → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: l, b :: m => if a = b then ltKey l m else ltTxt a b
/-- `a` before the first item that is not less than it -/
def insertKey {K : Type} (key : K → List Txt) (a : K) : List K → List K
  | [] => [a]
  | b :: l => if ltKey (key b) (key a) then b :: insertKey key a l else a :: b :: l
/-- `sorted(l)`: a stable sort; which one makes no difference -/
def sortKey {K : Type} (key : K → List Txt) (l : List K) : List K := l.foldr (insertKey key) []
/-- The same items, in the order of `<` -/
def Sorted {K : Type} (key : K → List Txt) (l r : List K) : Prop := r.Perm l ∧ r.Pairwise fun a b => ltKey (key b) (key a) = false
theorem ltKey_asymm : ∀ a b, ltKey a b = true → ltKey b a = false
  | _, [], h => by simp [ltKey] at h
  | [], _ :: _, _ => rfl
  | a :: l, b :: m, h => by
    unfold ltKey at h ⊢
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h ⊢; exact ltKey_asymm l m h
    · rw [if_neg hab] at h; rw [if_neg (Ne.symm hab)]; exact ltTxt_asymm _ _ h
theorem ltKey_neg : ∀ a b c, ltKey a b = false → ltKey b c = false → ltKey a c = false
  | a, b, [], _, _ => by unfold ltKey; rfl
  | [], [], c :: n, _, h => by simp [ltKey] at h
  | [], b :: m, c :: n, h, _ => by simp [ltKey] at h
  | a :: l, [], c :: n, _, h => by simp [ltKey] at h
  | a :: l, b :: m, c :: n, h1, h2 => by
    unfold ltKey at h1 h2 ⊢
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac; simp only [ite_true] at h1 h2 ⊢; exact ltKey_neg l m n h1 h2
      · rw [if_neg hac] at h2 ⊢; exact h2
    · rw [if_neg hab] at h1
      by_cases hbc : b = c
      · subst hbc; rw [if_neg hab]; exact h1
      · rw [if_neg hbc] at h2
        have h3 := ltTxt_neg _ _ _ h1 h2
        by_cases hac : a = c
        · subst hac; exact absurd (ltTxt_total _ _ h1 h2) hab
        · rw [if_neg hac]; exact h3
theorem ltKey_total : ∀ a b, ltKey a b = false → ltKey b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [ltKey] at h
  | _ :: _, [], _, h => by simp [ltKey] at h
  | a :: l, b :: m, h1, h2 => by
    unfold ltKey at h1 h2
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h1 h2; rw [ltKey_total l m h1 h2]
    · rw [if_neg hab] at h1; rw [if_neg (Ne.symm hab)] at h2; exact absurd (ltTxt_total _ _ h1 h2) hab
theorem insert_perm {K : Type} (key : K → List Txt) (a : K) (l : List K) : (insertKey key a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    unfold insertKey; split
    · exact (List.Perm.cons b ih).trans (.swap a b l)
    · exact .refl _
theorem sorted_sort {K : Type} (key : K → List Txt) (l : List K) : Sorted key l (sortKey key l) := by
  induction l with
  | nil => exact ⟨.refl _, .nil⟩
  | cons a l ih =>
    refine ⟨(insert_perm key a _).trans (.cons a ih.1), ?_⟩
    have h := ih.2
    show (insertKey key a (sortKey key l)).Pairwise _
    generalize sortKey key l = m at h
    clear ih
    induction m with
    | nil => simp [insertKey]
    | cons b m ih =>
      unfold insertKey
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      split
      · rename_i hb
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih h2⟩
        rcases List.mem_cons.1 ((insert_perm key a m).mem_iff.1 hx) with rfl | hx
        · exact ltKey_asymm _ _ hb
        · exact h1 x hx
      · rename_i hb
        have hb : ltKey (key b) (key a) = false := by simpa using hb
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hb
        · exact ltKey_neg _ _ _ (h1 x hx) hb
theorem sorted_one {K : Type} (key : K → List Txt) {l r r' : List K} (hk : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) (h : Sorted key l r) (h' : Sorted key l r') : r = r' := by
  refine List.Perm.eq_of_pairwise (le := fun a b => ltKey (key b) (key a) = false) ?_ h.2 h'.2 (h.1.trans h'.1.symm)
  intro a b ha hb h1 h2
  exact hk a (h.1.mem_iff.1 ha) b (h'.1.mem_iff.1 hb) (ltKey_total _ _ h2 h1)

/-! ### The texts -/

def Fn.key (f : Fn) : List Txt := [f.file, f.mod.getD [], f.name]
def pairKey (p : Fn × Fn) : List Txt := p.1.key ++ p.2.key
/-- `'%s' % x` for a module: None has the text 'None'. -/
def modText (m : Option Txt) : Txt := m.getD (tx "None")
def nl1 : Txt := [10]
/-- `print(*args)` -/
def line1 (args : List Txt) : List Txt := piece args
/-- :221-227 -/
def calledTexts (l : List Fn) : List Txt :=
  if l.isEmpty then [] else line1 [] ++ line1 [tx "functions called:"] ++
    (sortKey Fn.key l).flatMap fun f => line1 [tx "filename: " ++ f.file ++ tx ", modulename: " ++ modText f.mod ++ tx ", funcname: " ++ f.name]
/-- The loop :233-243, with `lastfile` and `lastcfile` -/
def pairLoop : List (Fn × Fn) → Txt → Txt → List Txt
  | [], _, _ => []
  | (p, c) :: l, lastfile, lastcfile =>
    let head := if p.file ≠ lastfile then line1 [] ++ line1 [tx "***", p.file, tx "***"] else []
    let lastcfile := if p.file ≠ lastfile then [] else lastcfile
    let arrow := c.file ≠ p.file ∧ lastcfile ≠ c.file
    head ++ (if arrow then line1 [tx "  -->", c.file] else []) ++ line1 [tx "    " ++ modText p.mod ++ tx "." ++ p.name ++ tx " -> " ++ modText c.mod ++ tx "." ++ c.name] ++
      pairLoop l p.file (if arrow then c.file else lastcfile)
/-- :229-243 -/
def callerTexts (l : List (Fn × Fn)) : List Txt := if l.isEmpty then [] else line1 [] ++ line1 [tx "calling relationships:"] ++ pairLoop (sortKey pairKey l) [] []
/-- `per_file`, :247-250 -/
def perFile (counts : Dict Key Int) : Dict Txt (Dict Int Int) := counts.foldl (fun d p => d.set p.1.1 (((d.get p.1.1).getD []).set p.1.2 p.2)) []
/-- `f'{x:.1%}'` of a float: 100 times the value, with one digit -/
def percent (x : F64) : Txt :=
  let y := F64.mul x (F64.ofInt 100)
  if y.isNaN then tx "nan%" else
  let s : Txt := if y.sign then [45] else []
  if y.isInf then s ++ tx "inf%" else
  let m := halfEven (y.abs.toRat * 10)
  s ++ digits (m / 10) ++ [46, 48 + m % 10, 37]
/-- `n_lines, n_hits, filename`, by the name of the module -/
abbrev Sums := Dict Txt (Int × Int × Txt)
/-- :284-287 -/
def sumTexts (d : Sums) : List Txt := line1 [tx "lines   cov%   module   (path)"] ++
  (sortKey (fun p : Txt × (Int × Int × Txt) => [p.1]) d).flatMap fun p => line1 [rjust 5 (dec p.2.1) ++ tx "   " ++ percent (Num.div (.i p.2.2.1) p.2.1) ++ tx "   " ++ p.1 ++ tx "   (" ++ p.2.2.2 ++ tx ")"]

/-! ### The outside, and the function -/

/-- Outside: `sys.stdout`, `sys.stderr`, the files; `lnotab` and `writeFile` are `_find_executable_linenos` and `self.write_results_file`. -/
structure Disk (ω : Type) where
  out : Txt → ω → Option Exc × ω
  err : Txt → ω → Option Exc × ω
  truth : Nat → ω → R Bool × ω
  isfile : Txt → ω → R Bool × ω
  abspath : Txt → ω → R Txt × ω
  /-- `os.makedirs(name, exist_ok=...)` -/
  makedirs : Txt → Bool → ω → R Unit × ω
  path : ω → List Item
  lnotab : Txt → ω → R Lines × ω
  getlines : Txt → ω → R (List Txt) × ω
  openRead : Txt → ω → R Nat × ω
  detect : Nat → ω → R Txt × ω
  close : Nat → ω → Option Exc × ω
  writeFile : Txt → List Txt → Lines → Dict Int Int → Txt → ω → R (Int × Int) × ω
  openWrite : Ob → ω → R Nat × ω
  dump : Nat → Results Key Fn (Fn × Fn) → ω → R Unit × ω
  isOS : Exc → Bool
  str : Exc → ω → R Txt × ω
/-- The arguments, with the defaults of the signature; `coverdir` is None or a text. -/
structure WArgs where
  missing : Ob := .num 1
  summary : Ob := .num 0
  coverdir : Option Txt := none
  ignoreMissing : Ob := .num 0
/-- What runs: a value or an exception -/
def M (ω α : Type) := ω → R α × ω
instance {ω : Type} : Monad (M ω) where
  pure a := fun w => (.ok a, w)
  bind m k := fun w => match m w with | (.ok a, w) => k a w | (.error e, w) => (.error e, w)
/-- `os.path.dirname`, `os.path.join` of texts on POSIX; the name behind `.pyc` without its last letter -/
def dirnameT (p : Txt) : Txt := match PyLean.TextLibs.Path.dirnameP (.val ⟨false, p⟩) with | .ok v => v.s | .error _ => []
def joinT (a b : Txt) : Txt := if starts [47] b then b else if a.isEmpty || (tx "/").isSuffixOf a then a ++ b else a ++ 47 :: b
def sourceName (f : Txt) : Txt := if (tx ".pyc").isSuffixOf f then f.dropLast else f
section
variable {ω : Type} (W : Disk ω)
def of {α : Type} (m : ω → R α × ω) : M ω α := m
def truthD (x : Ob) : M ω Bool := fun w => match x with
  | .none => (.ok false, w) | .num n => (.ok (decide (n ≠ 0)), w) | .txt t => (.ok (!t.isEmpty), w) | .obj n => W.truth n w
/-- These texts, one `write` after another -/
def outs : List Txt → M ω Unit
  | [] => pure ()
  | t :: l => fun w => match W.out t w with | (some e, w) => (.error e, w) | (none, w) => outs l w
/-- `with open(filename, 'rb') as fp: encoding, _ = tokenize.detect_encoding(fp.readline)` -/
def encodingOf (name : Txt) : M ω Txt := do
  let f ← of (W.openRead name)
  fun w => let r := W.detect f w
    match W.close f r.2 with
    | (some e, w) => (.error e, w)
    | (none, w) => (r.1, w)
/-- The directory and the name of the module, :263-269 -/
def place (a : WArgs) (name : Txt) : M ω (Txt × Txt) := match a.coverdir with
  | none => do let p ← of (W.abspath name); return (dirnameT p, modnameT name)
  | some d => do
    of (W.makedirs d true)
    let m ← fun w => (fullmodname name (W.path w), w)
    return (d, m)
/-- The body of the loop, :255-281 -/
def oneFile (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) : M ω Sums := do
  if isIgnored name then return sums
  let name := sourceName name
  if ← truthD W a.ignoreMissing then
    if !(← of (W.isfile name)) then return sums
  let (dir, module) ← place W a name
  let lnotab ← if ← truthD W a.missing then of (W.lnotab name) else pure []
  let source ← of (W.getlines name)
  let encoding ← encodingOf W name
  let (hits, lines) ← of (W.writeFile (joinT dir (module ++ tx ".cover")) source lnotab hit encoding)
  if ← truthD W a.summary then
    return if lines ≠ 0 then sums.set module (lines, hits, name) else sums
  return sums
def allFiles (a : WArgs) : Dict Txt (Dict Int Int) → Sums → M ω Sums
  | [], sums => pure sums
  | (f, hit) :: l, sums => do allFiles a l (← oneFile W a f hit sums)
/-- The body of the `try`, :292-294 -/
def tryWrite (s : Results Key Fn (Fn × Fn)) (outfile : Ob) (w : ω) : R Unit × ω := match W.openWrite outfile w with
    | (.error e, w) => (.error e, w)
    | (.ok f, w) => let r := W.dump f s w
      match W.close f r.2 with
      | (some e, w) => (.error e, w)
      | (none, w) => (r.1, w)
/-- The `try`, :291-297 -/
def saveBody (s : Results Key Fn (Fn × Fn)) (outfile : Ob) : M ω Unit := fun w =>
  match tryWrite W s outfile w with
  | (.error e, w) => if W.isOS e then match W.str e w with
      | (.error e, w) => (.error e, w)
      | (.ok t, w) => match W.err (tx "Can't save counts files because " ++ t) w with
        | (some e, w) => (.error e, w)
        | (none, w) => match W.err [10] w with
          | (some e, w) => (.error e, w)
          | (none, w) => (.ok (), w)
    else (.error e, w)
  | r => r
/-- :289-297 -/
def save (s : Results Key Fn (Fn × Fn)) (outfile : Ob) : M ω Unit := do
  if ← truthD W outfile then saveBody W s outfile
/-- `CoverageResults.write_results`, :203-297; it returns None. -/
def writeResults (s : Results Key Fn (Fn × Fn)) (outfile : Ob) (a : WArgs) : M ω Unit := do
  outs W (calledTexts s.called.keys)
  outs W (callerTexts s.callers.keys)
  let sums ← allFiles W a (perFile s.counts) []
  if ← truthD W a.summary then
    if !sums.isEmpty then outs W (sumTexts sums)
  save W s outfile

/-! ### The law -/

/-- `m` runs in the state `w`. Its exception is the outcome `x`; if it has a value, `k` holds with the value and the new state. -/
def Then {α β : Type} (x : R β × ω) (m : ω → R α × ω) (w : ω) (k : α → ω → Prop) : Prop :=
  (∀ e v, m w = (.error e, v) → x = (.error e, v)) ∧ ∀ a v, m w = (.ok a, v) → k a v
end
/-- Texts for the functions: nothing if there are none, else an empty line, the heading, and a line for each in the order of the tuples -/
def CalledTexts (l : List Fn) (t : List Txt) : Prop := (l = [] ∧ t = []) ∨ (l ≠ [] ∧ ∃ r, Sorted Fn.key l r ∧
  t = [[10], tx "functions called:", [10]] ++ r.flatMap fun f => [tx "filename: " ++ f.file ++ tx ", modulename: " ++ modText f.mod ++ tx ", funcname: " ++ f.name, [10]])
/-- The file of the caller in the pair before; '' at first -/
def fileBefore (pre : List (Fn × Fn)) : Txt := match pre.getLast? with | some q => q.1.file | none => []
/-- The file of the called function that was shown last behind an arrow, since the file of the caller is `p`; '' if there was none -/
def shownBefore (pre : List (Fn × Fn)) (p : Txt) : Txt := match (pre.reverse.takeWhile fun q => q.1.file = p).find? fun q => q.2.file ≠ p with | some q => q.2.file | none => []
/-- The texts for the pair `(p, c)` with the pairs `pre` before it: a heading if the file of the caller is a new one; an arrow with the file of the called function if that is another file and was not the last one shown; then the pair. -/
def Block (pre : List (Fn × Fn)) (p c : Fn) : List Txt :=
  (if p.file = fileBefore pre then [] else [[10], tx "***", [32], p.file, [32], tx "***", [10]]) ++
  (if c.file = p.file ∨ c.file = shownBefore pre p.file then [] else [tx "  -->", [32], c.file, [10]]) ++
  [tx "    " ++ modText p.mod ++ tx "." ++ p.name ++ tx " -> " ++ modText c.mod ++ tx "." ++ c.name, [10]]
def blockAt (r : List (Fn × Fn)) (i : Nat) : List Txt := match r[i]? with | some (p, c) => Block (r.take i) p c | none => []
def CallerTexts (l : List (Fn × Fn)) (t : List Txt) : Prop := (l = [] ∧ t = []) ∨ (l ≠ [] ∧ ∃ r, Sorted pairKey l r ∧
  t = [[10], tx "calling relationships:", [10]] ++ (List.range r.length).flatMap (blockAt r))
/-- The files in the order in which they come up first, each with its lines and their counts -/
def Grouped (counts : Dict Key Int) (d : Dict Txt (Dict Int Int)) : Prop :=
  d = (List.foldl addTo [] (counts.map fun p => p.1.1)).map fun f => (f, (counts.filter fun p => p.1.1 = f).map fun p => (p.1.2, p.2))
/-- The table of a summary: a heading, and for each module in alphabetical order the number of lines, the part that ran, the name and the file -/
def SumTexts (d : Sums) (t : List Txt) : Prop := ∃ r, Sorted (fun p : Txt × (Int × Int × Txt) => [p.1]) d r ∧
  t = [tx "lines   cov%   module   (path)", [10]] ++ r.flatMap fun p => [rjust 5 (dec p.2.1) ++ tx "   " ++ percent (Num.div (.i p.2.2.1) p.2.1) ++ tx "   " ++ p.1 ++ tx "   (" ++ p.2.2.2 ++ tx ")", [10]]
section
variable {ω : Type} (W : Disk ω)
/-- With the directory and the name of the module: the executable lines, with `show_missing`; the source; its encoding, for which the file is opened, and closed in any case; `write_results_file` with all that. With `summary` the module is kept if it has lines. -/
def Finish (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (dir module : Txt) (x : R Sums × ω) (w : ω) : Prop :=
  Then x (truthD W a.missing) w fun m w => Then x (if m = true then W.lnotab name else fun w => (.ok [], w)) w fun lnotab w => Then x (W.getlines name) w fun source w =>
    Then x (W.openRead name) w fun f w => ∀ y u, W.detect f w = (y, u) → (∀ e v, W.close f u = (some e, v) → x = (.error e, v)) ∧ ∀ v, W.close f u = (none, v) → Then x (fun _ => (y, v)) v fun encoding w =>
      Then x (W.writeFile (joinT dir (module ++ tx ".cover")) source lnotab hit encoding) w fun (n : Int × Int) w => Then x (truthD W a.summary) w fun s w =>
        (s = true ∧ n.2 ≠ 0 → x = (.ok (sums.set module (n.2, n.1, name)), w)) ∧ (¬(s = true ∧ n.2 ≠ 0) → x = (.ok sums, w))
/-- One file, with the outcome `x`: the table of the modules afterwards. A name in angle brackets is passed over; `.pyc` is read as `.py`; with `ignore_missing_files` a file that is not there is passed over. The results go beside the file, under the name `Stem`, or into `coverdir`, which is made, under the full name (`FullLaw`). `Finish` says the rest. -/
def FileSteps (a : WArgs) (raw : Txt) (hit : Dict Int Int) (sums : Sums) (x : R Sums × ω) (w : ω) : Prop :=
  ((∃ m, raw = 60 :: m ++ [62]) ∨ raw = [60, 62] → x = (.ok sums, w)) ∧
  (¬((∃ m, raw = 60 :: m ++ [62]) ∨ raw = [60, 62]) → ∀ name, (∀ b, raw = b ++ tx ".pyc" → name = b ++ tx ".py") → ((∀ b, raw ≠ b ++ tx ".pyc") → name = raw) →
    let go (w : ω) : Prop :=
      (a.coverdir = none → Then x (W.abspath name) w fun p w => ∀ m, Stem name m → Finish W a name hit sums (dirnameT p) m x w) ∧
      ∀ d, a.coverdir = some d → Then x (W.makedirs d true) w fun _ w => Then x (fun w => (fullmodname name (W.path w), w)) w fun m w => Finish W a name hit sums d m x w
    Then x (truthD W a.ignoreMissing) w fun i w => (i = false → go w) ∧ (i = true → Then x (W.isfile name) w fun there w => (there = false → x = (.ok sums, w)) ∧ (there = true → go w)))
/-- One file after another; an exception ends it. -/
inductive FilesRun (a : WArgs) : Dict Txt (Dict Int Int) → Sums → ω → R Sums → ω → Prop
  | nil (s w) : FilesRun a [] s w (.ok s) w
  | stop (f h l s w e v) : FileSteps W a f h s (.error e, v) w → FilesRun a ((f, h) :: l) s w (.error e) v
  | next (f h l s w t v r u) : FileSteps W a f h s (.ok t, v) w → FilesRun a l t v r u → FilesRun a ((f, h) :: l) s w r u
/-- With an `outfile` the three dicts are written to it; it is closed in any case. An OSError of any of that is told on stderr. -/
def SaveSteps (s : Results Key Fn (Fn × Fn)) (outfile : Ob) (x : R Unit × ω) (w : ω) : Prop := Then x (truthD W outfile) w fun b w => (b = false → x = (.ok (), w)) ∧
  (b = true → ∀ y v, ((∃ e, W.openWrite outfile w = (.error e, v) ∧ y = .error e) ∨ ∃ f u z t, W.openWrite outfile w = (.ok f, u) ∧ W.dump f s u = (z, t) ∧ ((∃ e, W.close f t = (some e, v) ∧ y = .error e) ∨ W.close f t = (none, v) ∧ y = z)) →
    (y = .ok () → x = (.ok (), v)) ∧ ∀ e, y = .error e → (W.isOS e = false → x = (.error e, v)) ∧
      (W.isOS e = true → Then x (W.str e) v fun t w => ∀ q u, Steps [W.err (tx "Can't save counts files because " ++ t), W.err [10]] w q u → x = (ended q, u)))
end
abbrev WriteFn := ∀ {ω : Type}, Disk ω → Results Key Fn (Fn × Fn) → Ob → WArgs → ω → R Unit × ω
/-- A function as `file_module_function_of` gives it has no module exactly if it has no file. -/
def Good (f : Fn) : Prop := f.mod = none ↔ f.file = []
def WriteLaw (f : WriteFn) : Prop := ∀ (ω : Type) (W : Disk ω) (s : Results Key Fn (Fn × Fn)) outfile a w, s.counts.keys.Nodup → (∀ x ∈ s.called.keys, Good x) → (∀ p ∈ s.callers.keys, Good p.1 ∧ Good p.2) →
  let x := f W s outfile a w
  ∀ t1 t2 d, CalledTexts s.called.keys t1 → CallerTexts s.callers.keys t2 → Grouped s.counts d → ∀ q v, Steps ((t1 ++ t2).map W.out) w q v →
    (∀ e, q = some e → x = (.error e, v)) ∧ (q = none → ∀ r u, FilesRun W a d [] v r u → (∀ e, r = .error e → x = (.error e, u)) ∧
      ∀ sums, r = .ok sums → Then x (truthD W a.summary) u fun b w =>
        (b = false ∨ sums = [] → SaveSteps W s outfile x w) ∧
        (b = true → sums ≠ [] → ∀ t, SumTexts sums t → ∀ q v, Steps (t.map W.out) w q v → (∀ e, q = some e → x = (.error e, v)) ∧ (q = none → SaveSteps W s outfile x v)))
section
variable {ω : Type} (W : Disk ω)
theorem outs_eq (l : List Txt) {w x v} (h : Steps (l.map W.out) w x v) : outs W l w = (ended x, v) := by
  induction l generalizing w with
  | nil => cases h; rfl
  | cons t l ih =>
    cases h with
    | next _ _ _ v' _ _ g g' => simp only [outs, g, ih g']
    | stop _ _ _ e _ g => simp only [outs, g, ended]
theorem outs_append (a b : List Txt) (w : ω) : outs W (a ++ b) w = (outs W a >>= fun _ => outs W b) w := by
  induction a generalizing w with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, outs, bind]
    rcases W.out t w with ⟨_ | e, v⟩
    · exact ih v
    · rfl
theorem bind_ok {α β : Type} (m : M ω α) (k : α → M ω β) {w a v} (h : m w = (.ok a, v)) : (m >>= k) w = k a v := by show (match m w with | (.ok a, w) => k a w | (.error e, w) => (.error e, w)) = _; rw [h]
theorem bind_err {α β : Type} (m : M ω α) (k : α → M ω β) {w e v} (h : m w = (.error e, v)) : (m >>= k) w = (.error e, v) := by show (match m w with | (.ok a, w) => k a w | (.error e, w) => (.error e, w)) = _; rw [h]
/-- A step of a program is a step of the law. -/
theorem then_bind {α β : Type} (m : M ω α) (k : α → M ω β) (w : ω) (P : α → ω → Prop) (h : ∀ a v, m w = (.ok a, v) → (m >>= k) w = k a v → P a v) : Then ((m >>= k) w) m w P :=
  ⟨fun e v he => bind_err m k he, fun a v ha => h a v ha (bind_ok m k ha)⟩
end
theorem sorted_nil {K : Type} (key : K → List Txt) {r} (h : Sorted key [] r) : r = [] := List.Perm.eq_nil h.1
theorem good_key {a b : Fn} (ha : Good a) (hb : Good b) (h : a.key = b.key) : a = b := by
  obtain ⟨f, m, n⟩ := a; obtain ⟨f', m', n'⟩ := b
  simp only [Fn.key, List.cons.injEq, and_true] at h
  obtain ⟨rfl, h, rfl⟩ := h
  unfold Good at ha hb; dsimp only at ha hb
  cases m <;> cases m' <;> simp_all
theorem called_is {l t} (hg : ∀ x ∈ l, Good x) (h : CalledTexts l t) : calledTexts l = t := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hl, r, hr, rfl⟩
  · rfl
  · have : r = sortKey Fn.key l := sorted_one _ (fun a ha b hb => good_key (hg a ha) (hg b hb)) hr (sorted_sort _ _)
    subst this
    unfold calledTexts
    rw [if_neg (by simpa using hl)]
    rfl
theorem pairs_blocks (pre l : List (Fn × Fn)) : pairLoop l (fileBefore pre) (match pre.getLast? with | some q => shownBefore pre q.1.file | none => []) =
    (List.range l.length).flatMap fun i => blockAt (pre ++ l) (pre.length + i) := by
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨p, c⟩ := x
    have ih := ih (pre ++ [(p, c)])
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have tail : ((List.range l.length).flatMap fun i => blockAt (pre ++ (p, c) :: l) (pre.length + Nat.succ i)) =
        pairLoop l (fileBefore (pre ++ [(p, c)])) (match (pre ++ [(p, c)]).getLast? with | some q => shownBefore (pre ++ [(p, c)]) q.1.file | none => []) := by
      rw [ih]; congr 1; funext i; simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [tail]
    have hd : blockAt (pre ++ (p, c) :: l) (pre.length + 0) = Block pre p c := by simp [blockAt]
    rw [hd]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have h1 : fileBefore (pre ++ [(p, c)]) = p.file := by simp [fileBefore]
    have h3 : shownBefore pre p.file = if p.file ≠ fileBefore pre then [] else (match pre.getLast? with | some q => shownBefore pre q.1.file | none => []) := by
      rcases List.eq_nil_or_concat pre with rfl | ⟨a, q, rfl⟩
      · simp [shownBefore]
      · simp only [List.concat_eq_append, fileBefore, List.getLast?_append, List.getLast?_singleton, Option.some_or]
        by_cases hq : p.file = q.1.file
        · rw [if_neg (by simpa using hq), hq]
        · rw [if_pos hq]; simp [shownBefore, Ne.symm hq]
    have h2 : shownBefore (pre ++ [(p, c)]) p.file = if c.file ≠ p.file ∧ shownBefore pre p.file ≠ c.file then c.file else shownBefore pre p.file := by
      by_cases hc : c.file = p.file
      · rw [if_neg (by simp [hc])]; simp [shownBefore, hc]
      · by_cases hs : shownBefore pre p.file = c.file
        · rw [if_neg (by simp [hs]), hs]; simp [shownBefore, hc]
        · rw [if_pos ⟨hc, hs⟩]; simp [shownBefore, hc]
    rw [h1, h2]
    rw [pairLoop]
    simp only [← h3]
    unfold Block
    congr 1
    congr 1
    congr 1
    · by_cases h : p.file = fileBefore pre <;> simp [h, line1, piece]
    · by_cases h : c.file = p.file
      · simp [h]
      · by_cases h' : shownBefore pre p.file = c.file
        · simp [h, h']
        · simp [h, h', Ne.symm h', line1, piece]
theorem callers_is {l t} (hg : ∀ p ∈ l, Good p.1 ∧ Good p.2) (h : CallerTexts l t) : callerTexts l = t := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hl, r, hr, rfl⟩
  · rfl
  · have : r = sortKey pairKey l := sorted_one _ (fun a ha b hb h => by
      obtain ⟨h1, h2⟩ := List.append_inj h rfl
      exact Prod.ext (good_key (hg a ha).1 (hg b hb).1 h1) (good_key (hg a ha).2 (hg b hb).2 h2)) hr (sorted_sort _ _)
    subst this
    unfold callerTexts
    rw [if_neg (by simpa using hl)]
    have := pairs_blocks [] (sortKey pairKey l)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
    rw [show pairLoop (sortKey pairKey l) [] [] = _ from this]
    rfl

/-! ### The files -/

section
variable {K V : Type} [DecidableEq K]
theorem get_map (ns : List K) (h : K → V) (k : K) : Dict.get (ns.map fun f => (f, h f)) k = if k ∈ ns then some (h k) else none := by
  induction ns with
  | nil => rfl
  | cons f ns ih =>
    simp only [List.map_cons, Dict.get, ih, List.mem_cons]
    by_cases e : f = k
    · subst e; simp
    · simp [e, Ne.symm e]
theorem set_map (ns : List K) (hn : ns.Nodup) (h : K → V) (k : K) (v : V) :
    Dict.set (ns.map fun f => (f, h f)) k v = if k ∈ ns then ns.map fun f => (f, if f = k then v else h f) else (ns.map fun f => (f, h f)) ++ [(k, v)] := by
  induction ns with
  | nil => rfl
  | cons f ns ih =>
    have ih := ih (List.nodup_cons.1 hn).2
    have hf := (List.nodup_cons.1 hn).1
    simp only [List.map_cons, Dict.set, List.mem_cons]
    by_cases e : f = k
    · subst e
      simp only [ite_true, true_or]
      congr 1
      apply List.map_congr_left
      intro g hg
      rw [if_neg (by rintro rfl; exact hf hg)]
    · rw [if_neg e, ih]
      by_cases hk : k ∈ ns <;> simp [hk, e, Ne.symm e]
end
def hitsOf (counts : Dict Key Int) (f : Txt) : Dict Int Int := (counts.filter fun p => p.1.1 = f).map fun p => (p.1.2, p.2)
theorem perFile_snoc (l : Dict Key Int) (x : Key × Int) : perFile (l ++ [x]) = (perFile l).set x.1.1 ((((perFile l).get x.1.1).getD []).set x.1.2 x.2) := by
  unfold perFile; rw [List.foldl_append]; rfl
theorem grouped_rev (l : List (Key × Int)) (h : (Dict.keys l.reverse).Nodup) : Grouped l.reverse (perFile l.reverse) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons] at h ⊢
    generalize l.reverse = l at h ih ⊢
    have h' : (Dict.keys l).Nodup ∧ x.1 ∉ Dict.keys l := by
      unfold Dict.keys at h ⊢; rw [List.map_append, List.nodup_append] at h
      exact ⟨h.1, fun hx => h.2.2 _ hx x.1 (by simp) rfl⟩
    have ih := ih h'.1
    unfold Grouped at ih ⊢
    rw [perFile_snoc, ih, get_map, List.map_append, List.foldl_append]
    have hn : (List.foldl addTo [] (l.map fun p => p.1.1)).Nodup := addTo_nodup _ _ (by simp)
    have hm : ∀ f, f ∈ List.foldl addTo [] (l.map fun p => p.1.1) ↔ f ∈ l.map fun p => p.1.1 := fun f => by simpa using addTo_mem (l.map fun p => p.1.1) [] f
    rw [set_map _ hn]
    have hs : ∀ f, (((l ++ [x]).filter fun p => p.1.1 = f).map fun p => (p.1.2, p.2)) = ((l.filter fun p => p.1.1 = f).map fun p => (p.1.2, p.2)) ++ if x.1.1 = f then [(x.1.2, x.2)] else [] := by
      intro f; rw [List.filter_append, List.map_append]; congr 1; by_cases e : x.1.1 = f <;> simp [e]
    simp only [hs]
    have hk : x.1.2 ∉ Dict.keys ((l.filter fun p => p.1.1 = x.1.1).map fun p => (p.1.2, p.2)) := by
      intro hx
      unfold Dict.keys at hx
      rw [List.map_map] at hx
      obtain ⟨p, hp, he⟩ := List.mem_map.1 hx
      obtain ⟨hp, hf⟩ := List.mem_filter.1 hp
      exact h'.2 (List.mem_map.2 ⟨p, hp, Prod.ext (by simpa using hf) he⟩)
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    generalize hns : List.foldl addTo [] (l.map fun p => p.1.1) = ns at hn hm ⊢
    unfold addTo
    by_cases hx : x.1.1 ∈ ns
    · rw [if_pos hx, if_pos hx, if_pos hx]
      apply List.map_congr_left
      intro f _
      by_cases e : x.1.1 = f
      · subst e; simp only [ite_true, Option.getD_some]; rw [set_new _ _ _ hk]
      · simp [e, Ne.symm e]
    · rw [if_neg hx, if_neg hx, if_neg hx]
      rw [List.map_append]
      have h0 : (l.filter fun p => p.1.1 = x.1.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; simp only [decide_eq_true_eq]
        intro e; exact hx ((hm _).2 (List.mem_map.2 ⟨p, hp, e⟩))
      congr 1
      · apply List.map_congr_left
        intro f hf
        rw [if_neg (by rintro rfl; exact hx hf), List.append_nil]
      · simp [h0, Dict.set]
theorem grouped_is {counts d} (hn : (Dict.keys counts).Nodup) (h : Grouped counts d) : perFile counts = d := by
  have := grouped_rev counts.reverse (by simpa using hn)
  rw [List.reverse_reverse] at this
  exact Eq.trans this h.symm
theorem sums_is {d : Sums} {t} (hd : d.keys.Nodup) (h : SumTexts d t) : sumTexts d = t := by
  obtain ⟨r, hr, rfl⟩ := h
  have : r = sortKey (fun p : Txt × (Int × Int × Txt) => [p.1]) d := sorted_one _ (fun a ha b hb h => by
    have h : a.1 = b.1 := by simpa using h
    unfold Dict.keys at hd
    clear hr
    induction d with
    | nil => cases ha
    | cons x d ih =>
      have hd := List.nodup_cons.1 (show (x.1 :: d.map (·.1)).Nodup from hd)
      rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
      · exact ha'.trans hb'.symm
      · exact absurd (show x.1 ∈ d.map (·.1) from List.mem_map.2 ⟨b, hb', by rw [← h, ha']⟩) hd.1
      · exact absurd (show x.1 ∈ d.map (·.1) from List.mem_map.2 ⟨a, ha', by rw [h, hb']⟩) hd.1
      · exact ih hd.2 ha' hb') hr (sorted_sort _ _)
  subst this; rfl

/-! ### The law holds -/

section
variable {ω : Type} (W : Disk ω)
theorem then_of {α β : Type} {m : M ω α} {k : α → M ω β} {w : ω} {x : R β × ω} {P : α → ω → Prop} (hx : x = (m >>= k) w) (h : ∀ a v, x = k a v → P a v) : Then x m w P :=
  ⟨fun e v he => hx.trans (bind_err m k he), fun a v ha => h a v (hx.trans (bind_ok m k ha))⟩
theorem ignored_iff (raw : Txt) : isIgnored raw = true ↔ (∃ m, raw = 60 :: m ++ [62]) ∨ raw = [60, 62] := by
  rw [ignored_law raw]
  constructor
  · rintro ⟨⟨r, rfl⟩, q, h⟩
    cases q with
    | nil => simp at h
    | cons c q => simp only [List.cons_append, List.cons.injEq] at h; exact .inl ⟨q, by rw [h.2]; rfl⟩
  · rintro (⟨m, rfl⟩ | rfl)
    · exact ⟨⟨_, rfl⟩, 60 :: m, rfl⟩
    · exact ⟨⟨_, rfl⟩, [60], rfl⟩
theorem suffix_iff (p t : Txt) : p.isSuffixOf t = true ↔ ∃ b, t = b ++ p := by
  rw [List.isSuffixOf_iff_suffix]; exact ⟨fun ⟨b, h⟩ => ⟨b, h.symm⟩, fun ⟨b, h⟩ => ⟨b, h.symm⟩⟩
theorem source_is {raw name : Txt} (h1 : ∀ b, raw = b ++ tx ".pyc" → name = b ++ tx ".py") (h2 : (∀ b, raw ≠ b ++ tx ".pyc") → name = raw) : sourceName raw = name := by
  unfold sourceName
  by_cases h : (tx ".pyc").isSuffixOf raw = true
  · rw [if_pos h]
    obtain ⟨b, rfl⟩ := (suffix_iff _ _).1 h
    rw [h1 b rfl, show tx ".pyc" = tx ".py" ++ [99] from rfl, ← List.append_assoc, List.dropLast_concat]
  · rw [if_neg h]
    exact (h2 fun b hb => h ((suffix_iff _ _).2 ⟨b, hb⟩)).symm
/-- The parts of `oneFile` after the names, and after the executable lines -/
def finish2 (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (q : Txt × Txt) (lnotab : Lines) : M ω Sums := do
  let source ← of (W.getlines name)
  let encoding ← encodingOf W name
  let (hits, lines) ← of (W.writeFile (joinT q.1 (q.2 ++ tx ".cover")) source lnotab hit encoding)
  if ← truthD W a.summary then
    return if lines ≠ 0 then sums.set q.2 (lines, hits, name) else sums
  return sums
def finish (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (q : Txt × Txt) : M ω Sums :=
  truthD W a.missing >>= fun m => (if m = true then W.lnotab name else fun w => (.ok [], w) : M ω Lines) >>= finish2 W a name hit sums q
theorem finish_is (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (q : Txt × Txt) : finish W a name hit sums q = (do
    let lnotab ← if ← truthD W a.missing then of (W.lnotab name) else pure []
    finish2 W a name hit sums q lnotab) := by
  unfold finish; congr 1; funext m; cases m <;> rfl
theorem finish_steps (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (dir module : Txt) (x : R Sums × ω) (u : ω) (hx : x = finish W a name hit sums (dir, module) u) : Finish W a name hit sums dir module x u := by
  refine then_of hx fun m v hx => ?_
  refine then_of hx fun lnotab v hx => ?_
  refine then_of (m := of (W.getlines name)) hx fun source v hx => ?_
  have hx2 : ∃ k, x = (encodingOf W name >>= k) v ∧ ∀ e v, k e v = (of (W.writeFile (joinT dir (module ++ tx ".cover")) source lnotab hit e) >>= fun (n : Int × Int) => truthD W a.summary >>= fun s =>
      if s = true then pure (if n.2 ≠ 0 then sums.set module (n.2, n.1, name) else sums) else pure sums) v := ⟨_, hx, fun e v => rfl⟩
  obtain ⟨k, hx, hk⟩ := hx2
  refine ⟨fun e v' he => hx.trans (bind_err _ _ (bind_err _ _ he)), fun f v' hv y u hd => ⟨fun e z hc => ?_, fun z hc => ?_⟩⟩
  · refine hx.trans (bind_err _ _ ((bind_ok _ _ hv).trans ?_)); dsimp only; rw [hd]; dsimp only; rw [hc]
  · have he : encodingOf W name v = (y, z) := (bind_ok _ _ hv).trans (by dsimp only; rw [hd]; dsimp only; rw [hc])
    refine ⟨fun e v'' h => by cases h; exact hx.trans (bind_err _ _ he), fun enc v'' h => ?_⟩
    cases h
    have hx := (hx.trans (bind_ok _ _ he)).trans (hk _ _)
    refine then_of (m := of _) hx fun n v hx => ?_
    refine then_of hx fun s v hx => ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [hx, hs.1, if_pos rfl, if_pos hs.2]; rfl
    · rw [hx]; cases s with
      | false => rfl
      | true => rw [if_pos rfl, if_neg (fun hh => hs ⟨rfl, hh⟩)]; rfl
theorem file_steps (a : WArgs) (raw : Txt) (hit : Dict Int Int) (sums : Sums) (w : ω) : FileSteps W a raw hit sums (oneFile W a raw hit sums w) w := by
  refine ⟨fun h => ?_, fun h name h1 h2 => ?_⟩
  · unfold oneFile; rw [if_pos ((ignored_iff raw).2 h)]; rfl
  have hi : isIgnored raw = false := by cases hi : isIgnored raw with | false => rfl | true => exact absurd ((ignored_iff raw).1 hi) h
  have hn := source_is h1 h2
  intro go
  have hgo : ∀ v, oneFile W a raw hit sums w = (place W a name >>= finish W a name hit sums) v → go v := by
    intro v hx
    have hf : ∀ dir module u, oneFile W a raw hit sums w = finish W a name hit sums (dir, module) u → Finish W a name hit sums dir module (oneFile W a raw hit sums w) u := fun dir module u hx => finish_steps W a name hit sums dir module _ u hx
    refine ⟨fun hc => ?_, fun d hc => ?_⟩
    · have hp : place W a name = (of (W.abspath name) >>= fun p => pure (dirnameT p, modnameT name)) := by unfold place; rw [hc]
      rw [hp] at hx
      refine ⟨fun e v' he => hx.trans (bind_err _ _ (bind_err _ _ he)), fun p v' hv m hm => ?_⟩
      obtain rfl := stem_unique hm (stem_text name)
      exact hf _ _ _ (hx.trans (bind_ok _ _ (bind_ok _ _ hv)))
    · have hp : place W a name = (of (W.makedirs d true) >>= fun _ => (fun w => (fullmodname name (W.path w), w) : M ω Txt) >>= fun m => pure (d, m)) := by unfold place; rw [hc]
      rw [hp] at hx
      refine ⟨fun e v' he => hx.trans (bind_err _ _ (bind_err _ _ he)), fun _ v' hv => ⟨fun e v'' he => hx.trans (bind_err _ _ ((bind_ok _ _ hv).trans (bind_err _ _ he))), fun m v'' hm => ?_⟩⟩
      exact hf _ _ _ (hx.trans (bind_ok _ _ ((bind_ok _ _ hv).trans (bind_ok _ _ hm))))
  have h0 : oneFile W a raw hit sums w = (truthD W a.ignoreMissing >>= fun i => if i = true then (of (W.isfile name) >>= fun b => if (!b) = true then pure sums else (place W a name >>= finish W a name hit sums)) else (place W a name >>= finish W a name hit sums)) w := by
    unfold oneFile
    rw [if_neg (by simp [hi]), hn, funext (finish_is W a name hit sums)]
    rfl
  refine then_of h0 fun i v hx => ⟨fun hi => ?_, fun hi => ?_⟩
  · subst hi; exact hgo v hx
  · subst hi
    refine then_of (m := of (W.isfile name)) hx fun b v hx => ⟨fun hb => ?_, fun hb => ?_⟩
    · subst hb; exact hx
    · subst hb; exact hgo v hx
end
end PyLean.CoreLibs.TraceMod
