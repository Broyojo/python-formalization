import PyLean.CoreLibs.GetoptObj.Law
import PyLean.CoreLibs.GetoptObj.Init

/-! The rows of Lib/getopt.py: each statement leaves one function, and wrong functions differ from it on an example. -/

namespace PyLean.CoreLibs.GetoptObj

open PyLean PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (HasArg shortHasArg beforeEq)

/-- The objects of the difftest: 5, 0, None, b'-a', b'', ['-'], [], an object that raises in each test, and one that is no option and raises
when it is asked for its truth. -/
def table : Behave Nat where
  starts := fun
    | 0 | 1 => some (.named "AttributeError" "'int' object has no attribute 'startswith'")
    | 2 => some (.named "AttributeError" "'NoneType' object has no attribute 'startswith'")
    | 3 | 4 => some (.typeError "startswith first arg must be bytes or a tuple of bytes, not str")
    | 5 | 6 => some (.named "AttributeError" "'list' object has no attribute 'startswith'")
    | 7 => some (.valueError "s")
    | _ => none
  slices := fun
    | 0 | 1 => some (.typeError "'int' object is not subscriptable")
    | 2 => some (.typeError "'NoneType' object is not subscriptable")
    | 7 => some (.named "RuntimeError" "eq")
    | _ => none
  truth := fun
    | 1 | 2 | 4 | 6 => .ok false
    | 7 | 8 => .error (.valueError "b")
    | _ => .ok true

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse (by simp)
  | .error _, .ok _ => isFalse (by simp)

abbrev ShortHasFn := Nat → PStr → Except Err HasArg
abbrev LongHasFn := {ω : Type} → Behave ω → PStr → List (Item ω) → Except Err (HasArg × PStr)
abbrev LongsFn := {ω : Type} → Behave ω → List (Got ω) → PStr → List (Item ω) → List (Item ω) → Res ω
abbrev ShortsFn := {ω : Type} → List (Got ω) → PStr → PStr → List (Item ω) → Res ω
abbrev GetoptFn := {ω : Type} → Behave ω → List (Item ω) → PStr → Longs ω → Res ω
abbrev GnuFn := {ω : Type} → Behave ω → Bool → List (Item ω) → PStr → Longs ω → Res ω

def IsShortHas (f : ShortHasFn) : Prop := ∀ c shorts r, ShortHasIs c shorts r ↔ r = f c shorts
def IsLongHas (f : LongHasFn) : Prop := ∀ (ω : Type) (B : Behave ω) opt longs r, LongHasIs B opt longs r ↔ r = f B opt longs
def IsLongs (f : LongsFn) : Prop := ∀ (ω : Type) (B : Behave ω) opts text longs args r, Longs1 B longs opts text args r ↔ r = f B opts text longs args
def IsShorts (f : ShortsFn) : Prop := ∀ (ω : Type) (opts : List (Got ω)) text shorts args r, Shorts1 shorts opts text args r ↔ r = f opts text shorts args
def IsGetopt (f : GetoptFn) : Prop := ∀ (ω : Type) (B : Behave ω) args shorts longs r, GetoptIs B args shorts longs r ↔ r = f B args shorts longs
def IsGnu (f : GnuFn) : Prop := ∀ (ω : Type) (B : Behave ω) posix args shorts longs r,
  GnuGetoptIs B posix args shorts longs r ↔ r = f B posix args shorts longs

theorem longHas_unique {f : LongHasFn} (h : IsLongHas f) {ω : Type} (B : Behave ω) (opt longs) : f B opt longs = longHas B opt longs :=
  (longHas_iff B opt longs _).1 ((h ω B opt longs _).2 rfl)
theorem shortHas_unique {f : ShortHasFn} (h : IsShortHas f) (c shorts) : f c shorts = shortHas c shorts :=
  (shortHas_iff c shorts _).1 ((h c shorts _).2 rfl)
theorem longs_unique {f : LongsFn} (h : IsLongs f) {ω : Type} (B : Behave ω) (opts text longs args) : f B opts text longs args = doLongs B opts text longs args :=
  (doLongs_iff B longs opts text args _).1 ((h ω B opts text longs args _).2 rfl)
theorem shorts_unique {f : ShortsFn} (h : IsShorts f) {ω : Type} (opts : List (Got ω)) (text shorts args) : f opts text shorts args = doShorts shorts opts text args :=
  (doShorts_iff shorts text opts args _).1 ((h ω opts text shorts args _).2 rfl)
theorem getopt_unique {f : GetoptFn} (h : IsGetopt f) {ω : Type} (B : Behave ω) (args shorts longs) : f B args shorts longs = getopt B args shorts longs :=
  (getopt_iff B args shorts longs _).1 ((h ω B args shorts longs _).2 rfl)
theorem gnu_unique {f : GnuFn} (h : IsGnu f) {ω : Type} (B : Behave ω) (posix args shorts longs) :
    f B posix args shorts longs = gnuGetopt B posix args shorts longs :=
  (gnuGetopt_iff B posix args shorts longs _).1 ((h ω B posix args shorts longs _).2 rfl)

namespace Wrong

/-- A colon can be a letter. -/
def colonLetter : ShortHasFn := fun c s => if c = 58 ∧ c ∈ s then .ok .no else shortHas c s
/-- `::` is not known. -/
def noOptional : ShortHasFn := fun c s => (shortHas c s).map fun k => if k = .maybe then .yes else k
/-- The last place of the letter counts. -/
def lastPlace : ShortHasFn := fun c s => shortHas c (s.drop (s.length - 1 - (s.reverse.idxOf c)))

/-- The first name that fits is taken. -/
def firstFit : LongHasFn := fun B opt l => match longHas B opt l, fits opt l with
  | .error (.getopt ..), m :: _ => longHas B m [.str m]
  | r, _ => r
/-- No abbreviations. -/
def exactOnly : LongHasFn := fun B opt l => match longHas B opt l with
  | .ok (k, n) => if n = opt then .ok (k, n) else .error (notRecognized opt)
  | r => r
/-- An exact name that begins another is ambiguous. -/
def strict : LongHasFn := fun B opt l => match longHas B opt l with
  | .ok r => if 2 ≤ (fits opt l).length then .error (notUnique opt (fits opt l)) else .ok r
  | r => r
/-- Items that are no strings are passed over. -/
def skipObj : LongHasFn := fun B opt l => longHas B opt ((strs l).map .str)

/-- An optional argument is taken from the next item. -/
def nextOptional : LongsFn := fun B opts text longs args => match longHas B (beforeEq text) longs, afterEq text, args with
  | .ok (.maybe, n), none, a :: args => append B opts n a args
  | _, _, _ => doLongs B opts text longs args
/-- A value for an option without argument is dropped. -/
def dropValue : LongsFn := fun B opts text longs args => match doLongs B opts text longs args with
  | .error _ => doLongs B opts (beforeEq text) longs args
  | r => r
/-- The name is returned as it was written. -/
def asWritten : LongsFn := fun B opts text longs args => match longHas B (beforeEq text) longs with
  | .ok (.no, _) => if afterEq text = none then append B opts (beforeEq text) (.str []) args else doLongs B opts text longs args
  | _ => doLongs B opts text longs args
/-- The next item is returned as it is, without `or ''`. -/
def noOr : LongsFn := fun B opts text longs args => doLongs { B with truth := fun _ => .ok true } opts text longs args

/-- An optional argument is taken from the next item. -/
def nextOptional1 : ShortsFn := fun opts text shorts args => match text, args with
  | [c], a :: rest => if shortHas c shorts = .ok .maybe then .ok (opts ++ [.opt [45, c] a], rest) else doShorts shorts opts text args
  | _, _ => doShorts shorts opts text args
/-- One letter in a word. -/
def oneLetter : ShortsFn := fun opts text shorts args => doShorts shorts opts (text.take 1) args
/-- A missing argument is empty. -/
def emptyArg : ShortsFn := fun opts text shorts args => doShorts shorts opts text (match args with | [] => [.str []] | l => l)

/-- `longopts` as a string is its letters. -/
def letters : GetoptFn := fun B args shorts longs => match longs with
  | .one s => getopt B args shorts (.many (.ok (s.map fun c => .str [c])))
  | l => getopt B args shorts l
/-- It goes on after an item that is no option. -/
def permute : GetoptFn := fun B args shorts longs => gnuGetopt B false args shorts longs
/-- `--` stays in the arguments. -/
def keepDashes : GetoptFn := fun B args shorts longs => match args with
  | .str [45, 45] :: _ => .ok ([], args)
  | _ => getopt B args shorts longs
def noLongs : GetoptFn := fun B args shorts _ => getopt B args shorts (.many (.ok []))

def noEnv : GnuFn := fun B _ args shorts longs => gnuGetopt B false args shorts longs
/-- The environment wins over a sign. -/
def envFirst : GnuFn := fun B posix args shorts longs => if posix then getopt B args shorts longs else gnuGetopt B false args shorts longs
def plainGetopt : GnuFn := fun B _ args shorts longs => getopt B args shorts longs
/-- `-` at the front is only dropped. -/
def noOrder : GnuFn := fun B posix args shorts longs => match shorts with
  | 45 :: s => gnuGetopt B false args s longs
  | _ => gnuGetopt B posix args shorts longs

end Wrong

open Wrong in
def ShortHasRow : Prop := IsShortHas shortHas ∧ ¬ IsShortHas colonLetter ∧ ¬ IsShortHas noOptional ∧ ¬ IsShortHas lastPlace
open Wrong in
def LongHasRow : Prop := IsLongHas longHas ∧ ¬ IsLongHas firstFit ∧ ¬ IsLongHas exactOnly ∧ ¬ IsLongHas strict ∧ ¬ IsLongHas skipObj
open Wrong in
def LongsRow : Prop := IsLongs doLongs ∧ ¬ IsLongs nextOptional ∧ ¬ IsLongs dropValue ∧ ¬ IsLongs asWritten ∧ ¬ IsLongs noOr
open Wrong in
def ShortsRow : Prop := IsShorts (fun opts text shorts args => doShorts shorts opts text args) ∧ ¬ IsShorts nextOptional1 ∧ ¬ IsShorts oneLetter ∧
  ¬ IsShorts emptyArg
open Wrong in
def GetoptRow : Prop := IsGetopt getopt ∧ ¬ IsGetopt letters ∧ ¬ IsGetopt permute ∧ ¬ IsGetopt keepDashes ∧ ¬ IsGetopt noLongs
open Wrong in
def GnuRow : Prop := IsGnu gnuGetopt ∧ ¬ IsGnu noEnv ∧ ¬ IsGnu envFirst ∧ ¬ IsGnu plainGetopt ∧ ¬ IsGnu noOrder

theorem shortHasRow_proven : ShortHasRow :=
  ⟨shortHas_iff, fun h => absurd (shortHas_unique h 58 (cs "a:")) (by decide +kernel), fun h => absurd (shortHas_unique h 97 (cs "a::")) (by decide +kernel),
    fun h => absurd (shortHas_unique h 97 (cs "a:ba")) (by decide +kernel)⟩

private def S (l : List String) : List (Item Nat) := l.map fun s => .str (cs s)

theorem longHasRow_proven : LongHasRow :=
  ⟨fun _ B opt longs r => longHas_iff B opt longs r,
    fun h => absurd (longHas_unique h table (cs "a") (S ["ab", "ac"])) (by decide +kernel),
    fun h => absurd (longHas_unique h table (cs "a") (S ["ab"])) (by decide +kernel),
    fun h => absurd (longHas_unique h table (cs "a") (S ["a", "ab"])) (by decide +kernel),
    fun h => absurd (longHas_unique h table (cs "a") (S ["a"] ++ [.obj 0])) (by decide +kernel)⟩

theorem longsRow_proven : LongsRow :=
  ⟨fun _ B opts text longs args r => doLongs_iff B longs opts text args r,
    fun h => absurd (longs_unique h table [] (cs "a") (S ["a=?"]) (S ["x"])) (by decide +kernel),
    fun h => absurd (longs_unique h table [] (cs "a=x") (S ["a"]) []) (by decide +kernel),
    fun h => absurd (longs_unique h table [] (cs "a") (S ["ab"]) []) (by decide +kernel),
    fun h => absurd (longs_unique h table [] (cs "a") (S ["a="]) [.obj 1]) (by decide +kernel)⟩

theorem shortsRow_proven : ShortsRow :=
  ⟨fun _ opts text shorts args r => doShorts_iff shorts text opts args r,
    fun h => absurd (shorts_unique h (ω := Nat) [] (cs "a") (cs "a::") (S ["x"])) (by decide +kernel),
    fun h => absurd (shorts_unique h (ω := Nat) [] (cs "ab") (cs "ab") []) (by decide +kernel),
    fun h => absurd (shorts_unique h (ω := Nat) [] (cs "a") (cs "a:") []) (by decide +kernel)⟩

theorem getoptRow_proven : GetoptRow :=
  ⟨fun _ B args shorts longs r => getopt_iff B args shorts longs r,
    fun h => absurd (getopt_unique h table (S ["--ab"]) [] (.one (cs "ab"))) (by decide +kernel),
    fun h => absurd (getopt_unique h table (S ["x", "-a"]) (cs "a") (.many (.ok []))) (by decide +kernel),
    fun h => absurd (getopt_unique h table (S ["--", "x"]) [] (.many (.ok []))) (by decide +kernel),
    fun h => absurd (getopt_unique h table (S ["--ab"]) [] (.one (cs "ab"))) (by decide +kernel)⟩

theorem gnuRow_proven : GnuRow :=
  ⟨fun _ B posix args shorts longs r => gnuGetopt_iff B posix args shorts longs r,
    fun h => absurd (gnu_unique h table true (S ["x", "-a"]) (cs "a") (.many (.ok []))) (by decide +kernel),
    fun h => absurd (gnu_unique h table true (S ["x", "-a"]) (cs "-a") (.many (.ok []))) (by decide +kernel),
    fun h => absurd (gnu_unique h table false (S ["x", "-a"]) (cs "a") (.many (.ok []))) (by decide +kernel),
    fun h => absurd (gnu_unique h table false (S ["x", "-a"]) (cs "-a") (.many (.ok []))) (by decide +kernel)⟩

/-- Options in the documented syntax come back, for both functions. -/
def SyntaxLaw : Prop := ReadsSyntax ∧ GnuReadsSyntax
theorem syntaxLaw_proven : SyntaxLaw := ⟨readsSyntax_proven, gnuReadsSyntax_proven⟩
def ModesLaw : Prop := PosixIsGetopt ∧ OrderIsMixed
theorem modesLaw_proven : ModesLaw := ⟨posixIsGetopt_proven, orderIsMixed_proven⟩

end PyLean.CoreLibs.GetoptObj
