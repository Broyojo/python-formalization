import PyLean.TextLibs.Rt.Run
import PyLean.TextLibs.Op.Option
import PyLean.TextLibs.Op.Parser
import PyLean.TextLibs.TextwrapFull
import PyLean.CoreLibs.HttpMod.Base

/-!
Lib/optparse.py on actual values: options, formatters and parsers are objects with the attributes that a body reads and sets, texts are texts.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- An ASCII text -/
def Ascii (t : T) : Prop := ∀ c ∈ t, c < 128
instance (t : T) : Decidable (Ascii t) := inferInstanceAs (Decidable (∀ c ∈ t, c < 128))
/-- An ASCII letter in lower case, and in upper case -/
def lowc (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def upc (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
theorem lower_ascii {t : T} (h : Ascii t) : lower t = t.map lowc := by
  unfold lower UnicodeObj.unicodeLower
  rw [if_pos (by unfold UnicodeObj.isAscii; simpa [Ascii] using h)]
  unfold UnicodeObj.asciiUpperOrLower; dsimp only; rw [if_pos rfl]; congr 1; funext c; simp [UnicodeObj.pyToLower, UnicodeObj.pyIsUpper, lowc]
theorem upper_ascii {t : T} (h : Ascii t) : upper t = t.map upc := by
  unfold upper UnicodeObj.unicodeUpper
  rw [if_pos (by unfold UnicodeObj.isAscii; simpa [Ascii] using h)]
  unfold UnicodeObj.asciiUpperOrLower; dsimp only; rw [if_neg (by simp)]; congr 1; funext c; simp [UnicodeObj.pyToUpper, UnicodeObj.pyIsLower, upc]

/-! ### `OptionParser.set_usage` -/

abbrev W0 : World St V := vW base cmps
abbrev F2 := V × V → Mv Unit
/-- The text begins with `usage: `, in letters of any case. -/
def Prefixed (t r : T) : Prop := ∃ p, t = p ++ r ∧ p.map lowc = cs "usage: "
/-- `set_usage(u)` sets the attribute `usage` and nothing else: None gives the usual text, SUPPRESS_USAGE gives None, an ASCII text that begins with `usage: ` in any case gives the rest behind it, and every other ASCII text is taken as it is. -/
def UsageLaw (f : F2) : Prop := ∀ (k : Nat) (s : St),
  see (f (.obj k, .none) s) = (.ok (), s.heap.set k "usage" (.str (cs "%prog [options]"))) ∧ see (f (.obj k, .name "SUPPRESS_USAGE") s) = (.ok (), s.heap.set k "usage" .none) ∧
  ∀ t, Ascii t → (∀ r, Prefixed t r → see (f (.obj k, .str t) s) = (.ok (), s.heap.set k "usage" (.str r))) ∧ ((¬∃ r, Prefixed t r) → see (f (.obj k, .str t) s) = (.ok (), s.heap.set k "usage" (.str t)))
def UsageReal : Prop := UsageLaw (setUsage W0)
theorem usage_text (k : Nat) (s : St) (t : T) : see (setUsage W0 (.obj k, .str t) s) = (.ok (), s.heap.set k "usage" (.str (if (cs "usage: ").isPrefixOf (lower t) = true then t.drop (bound t.length 7) else t))) := by
  unfold setUsage; run []
  split <;> simp only [see]
theorem usageReal_proven : UsageReal := by
  intro k s
  refine ⟨by unfold setUsage; run []; rfl, by unfold setUsage; run []; rfl, fun t ht => ⟨fun r ⟨p, e, hp⟩ => ?_, fun h => ?_⟩⟩
  · have hl : p.length = 7 := by have := congrArg List.length hp; simpa [cs] using this
    rw [usage_text, lower_ascii ht, e, List.map_append, hp, if_pos (by simp)]
    have : bound (p ++ r).length 7 = 7 := by unfold bound; simp [hl]
    rw [this, ← hl, List.drop_left]
  · rw [usage_text, lower_ascii ht, if_neg]
    intro hp; apply h
    obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 hp
    refine ⟨t.drop 7, t.take 7, (List.take_append_drop 7 t).symm, ?_⟩
    rw [List.map_take, ← e]; rfl

/-! ### `TitledHelpFormatter.format_heading` -/

abbrev G2 := V × V → Mv V
/-- The heading on a line, and below it a line of the same length: `=` at level 0, `-` at level 1. There is no sign for a deeper level (IndexError), and nothing changes. -/
def HeadingLaw (f : G2) : Prop := ∀ (k : Nat) (s : St) (h : T) (l : Nat), s.heap k "level" = some (.int l) →
  see (f (.obj k, .str h) s) = (match l with | 0 => .ok (.str (h ++ [10] ++ List.replicate h.length 61 ++ [10])) | 1 => .ok (.str (h ++ [10] ++ List.replicate h.length 45 ++ [10])) | _ => .error (bad "IndexError" (cs "string index out of range")), s.heap)
def HeadingReal : Prop := HeadingLaw (titledHeading W0)
theorem rep_one (n c : Nat) : (List.replicate n [c]).flatten = List.replicate n c := by induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
theorem headingReal_proven : HeadingReal := by
  intro k s h l hl
  unfold titledHeading
  match l, hl with
  | 0, hl => have : at_ (cs "=-") ((0 : Nat) : Int) = some 61 := rfl
             run [hl, this]; simp [see, cs, rep_one]
  | 1, hl => have : at_ (cs "=-") ((1 : Nat) : Int) = some 45 := rfl
             run [hl, this]; simp [see, cs, rep_one]
  | l + 2, hl =>
    have : at_ (cs "=-") (((l + 2 : Nat) : Int)) = none := by unfold at_; rw [if_pos (by omega)]; simp [cs]; omega
    run [hl, this]; rfl

/-! ### `Option._check_dest` -/

abbrev F1 := V → Mv Unit
def optT (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in _", [.str x, .tup l] => some (l.any fun | .str y => x == y | _ => false)
  | _, _ => none
rtable optT
abbrev Wd : World St V := vW base (alsoT optT cmps)
def STORES : V := .tup [.str (cs "store"), .str (cs "store_const"), .str (cs "store_true"), .str (cs "store_false"), .str (cs "append"), .str (cs "append_const"), .str (cs "count")]
/-- An option object with these attributes; its option strings are lists of texts -/
structure IsOpt (h : Heap) (k : Nat) (action : T) (type dest : V) (short long : List T) : Prop where
  a : h k "action" = some (.str action)
  s : h k "STORE_ACTIONS" = some STORES
  t : h k "type" = some type
  d : h k "dest" = some dest
  sh : h k "_short_opts" = some (.lst (short.map .str))
  lo : h k "_long_opts" = some (.lst (long.map .str))
/-- The option takes a place for its value: its action stores, or it has a type. -/
def Stores (action : T) (type : V) : Prop := action ∈ [cs "store", cs "store_const", cs "store_true", cs "store_false", cs "append", cs "append_const", cs "count"] ∨ type ≠ .none
/-- `_check_dest()`: a `dest` that is given stays. If there is none and the option stores something, it is the first long option string without its `--`, with `_` for `-`; without a long one it is the character of the first short one. Else it stays None. -/
def DestLaw (f : F1) : Prop := ∀ (s : St) (k : Nat) (action : T) (type : Option T) (dest : V) (short long : List T), IsOpt s.heap k action ((type.map V.str).getD .none) dest short long →
  (∀ d, dest = .str d → see (f (.obj k) s) = (.ok (), s.heap)) ∧
  (dest = .none → ¬Stores action ((type.map V.str).getD .none) → see (f (.obj k) s) = (.ok (), s.heap)) ∧
  (dest = .none → Stores action ((type.map V.str).getD .none) →
    (∀ r l, long = (45 :: 45 :: r) :: l → see (f (.obj k) s) = (.ok (), s.heap.set k "dest" (.str (r.map fun c => if c = 45 then 95 else c)))) ∧
    (∀ c l, long = [] → short = [45, c] :: l → see (f (.obj k) s) = (.ok (), s.heap.set k "dest" (.str [c]))))
def DestReal : Prop := DestLaw (checkDest Wd)
theorem wants_run {s : St} {k : Nat} {action : T} {type : Option T} {dest : V} {short long : List T} (h : IsOpt s.heap k action ((type.map V.str).getD .none) dest short long) :
    ∃ b, wantsDest Wd (.obj k) s = (.ok b, s) ∧ (b = true ↔ Stores action ((type.map V.str).getD .none)) := by
  unfold wantsDest
  by_cases hm : action ∈ [cs "store", cs "store_const", cs "store_true", cs "store_false", cs "append", cs "append_const", cs "count"]
  · refine ⟨true, ?_, by simp [Stores, hm]⟩
    run [h.a, h.s, STORES]
    rw [if_pos (by simpa [cs] using hm)]
  · refine ⟨type.isSome, ?_, by cases type <;> simp [Stores, hm]⟩
    run [h.a, h.s, STORES]
    rw [if_neg (by simpa [cs] using hm)]
    unfold lacks; run [h.t]
    cases type <;> rfl
theorem destReal_proven : DestReal := by
  intro s k action type dest short long h
  obtain ⟨b, hb, hs⟩ := wants_run h
  refine ⟨fun d hd => ?_, fun hd hn => ?_, fun hd hn => ⟨fun r l hl => ?_, fun c l hl hc => ?_⟩⟩
  · subst hd; unfold checkDest; run [hb]; unfold lacks; run [h.d]; rfl
  · subst hd; have : b = false := by simpa using mt hs.1 hn
    subst this; unfold checkDest; run [hb]; unfold lacks; run [h.d]; rfl
  · subst hd; have := hs.2 hn; subst this; subst hl
    unfold checkDest; run [hb]; unfold lacks; run [h.d, h.lo, List.map_cons, List.isEmpty_cons]
    simp [see, bound, swap, cs]
  · subst hd; have := hs.2 hn; subst this; subst hl; subst hc
    unfold checkDest; run [hb]; unfold lacks; run [h.d, h.lo, h.sh, List.map_nil, List.isEmpty_nil, List.map_cons]
    simp [see]

/-! ### `HelpFormatter._format_text` and `HelpFormatter.__init__` -/

open PyLean.TextLibs.Textwrap (Cfg fillM wrapM)
/-- An exception of the project as an object -/
def excV (e : PyExc) : V := .exc e.className [.str (cs e.message)]
def fillC (w : Int) (i : T) : Cfg := { width := w, initial := i, subsequent := i }
def wrapT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "import textwrap", [] => some (pure .none)
  | "textwrap.fill(_, _, initial_indent=_, subsequent_indent=_)", [.str t, .int w, .str i, .str j] => some (match fillM { width := w, initial := i, subsequent := j } t with | .ok r => pure (.str r) | .error e => raise (excV e))
  | "textwrap.wrap(_, _)", [.str t, .int w] => some (match wrapM { width := w } t with | .ok r => pure (.lst (r.map .str)) | .error e => raise (excV e))
  | _, _ => none
rtable wrapT
abbrev Wt : World St V := vW (also wrapT base) cmps
def res (h : Heap) : Py T → Except V V × Heap | .ok t => (.ok (.str t), h) | .error e => (.error (excV e), h)
/-- `_format_text(t)` is `textwrap.fill` of the text for a line of `width - current_indent` characters, but at least 11, where each line begins with `current_indent` spaces. Nothing changes. -/
def TextLaw (f : G2) : Prop := ∀ (s : St) (k : Nat) (w : Int) (i : Nat) (t : T), s.heap k "width" = some (.int w) → s.heap k "current_indent" = some (.int i) →
  see (f (.obj k, .str t) s) = res s.heap (fillM (fillC (if w - i < 11 then 11 else w - i) (spaces i)) t)
def TextReal : Prop := TextLaw (formatText Wt)
theorem textReal_proven : TextReal := by
  intro s k w i t h1 h2
  unfold formatText; run [h1, h2, Int.toNat_natCast]
  have e : max (w - i) 11 = if w - i < 11 then 11 else w - i := by split <;> omega
  have e2 : (List.replicate i (cs " ")).flatten = spaces i := rep_one i 32
  rw [e, e2]; unfold fillC
  cases fillM _ t <;> rfl

abbrev I5 := V × V × V × V × V → Mv Unit
/-- `os.environ['COLUMNS']` and `int(s)` of a text -/
def envT (env : Option T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "os.environ[_]", [.str x] => some (match env with | some t => pure (.str t) | none => raise (.exc "KeyError" [.str x]))
  | "int(_)", [.str t] => some (match PyLean.CoreLibs.HttpMod.intOfStr t with | some n => pure (.int n) | none => raise (bad "ValueError" (cs "invalid literal for int() with base 10: " ++ UnicodeObj.unicodeRepr t)))
  | "{}", [] => some newDict
  | _, _ => none
rtable envT
abbrev We (env : Option T) : World St V := vW (also (envT env) base) cmps
/-- The width of the terminal: COLUMNS if it is there and is an int, else 80 -/
def columns (env : Option T) : Int := ((env.bind PyLean.CoreLibs.HttpMod.intOfStr)).getD 80
/-- `HelpFormatter.__init__(inc, maxPos, width, short_first)` for ints and a width that is an int or None (COLUMNS or 80, less 2): the help begins at the column `maxPos`, but 20 before the right end if that is less, and that not before two indents. The other attributes have their first values; `option_strings` is a new empty dict; no other object changes. -/
def InitLaw (f : Option T → I5) : Prop := ∀ (env : Option T) (s : St) (k : Nat) (inc maxPos : Int) (width : Option Int) (short : V), k ≠ s.top →
  let w := width.getD (columns env - 2)
  let p := if maxPos ≤ w - 20 ∨ maxPos ≤ inc * 2 then maxPos else if inc * 2 ≤ w - 20 then w - 20 else inc * 2
  ∃ h, see (f env (.obj k, .int inc, .int maxPos, (width.map V.int).getD .none, short) s) = (.ok (), h) ∧
    (∀ a v, (a, v) ∈ ([("parser", .none), ("indent_increment", .int inc), ("width", .int w), ("help_position", .int p), ("max_help_position", .int p), ("current_indent", .int 0), ("level", .int 0), ("help_width", .none), ("short_first", short), ("default_tag", .str (cs "%default")), ("option_strings", .obj s.top), ("_short_opt_fmt", .str (cs "%s %s")), ("_long_opt_fmt", .str (cs "%s=%s"))] : List (String × V)) → h k a = some v) ∧
    h s.top "[]" = some (.dct []) ∧ ∀ n, n ≠ k → n ≠ s.top → h n = s.heap n
def InitReal : Prop := InitLaw fun env => helpInit (We env)
theorem width_run (env : Option T) (width : Option Int) (s : St) : widthOf (We env) ((width.map V.int).getD .none) s = (.ok (.int (width.getD (columns env - 2))), s) := by
  unfold widthOf
  cases width with
  | some w => rfl
  | none =>
    have key : tryX (do (We env).call "int(_)" [← (We env).call "os.environ[_]" [(We env).s "COLUMNS"]]) (onAny (We env) ["KeyError", "ValueError"] fun _ => return (We env).int 80) s = (.ok (.int (columns env)), s) := by
      unfold columns
      cases env with
      | none => rfl
      | some t =>
        have e : (do (We (some t)).call "int(_)" [← (We (some t)).call "os.environ[_]" [(We (some t)).s "COLUMNS"]] : Mv V) s = (We (some t)).call "int(_)" [.str t] s := rfl
        unfold tryX; rw [e]
        cases h : PyLean.CoreLibs.HttpMod.intOfStr t with
        | some n => run [h, Option.bind_some]
        | none => run [h, Option.bind_some]; rfl
    show (tryX _ _ >>= fun w => (We env).call "_ -= _" [w, (We env).int 2]) s = _
    rw [bind_run, key]; rfl
theorem initReal_proven : InitReal := by
  intro env s k inc maxPos width short hk
  dsimp only
  generalize hw : width.getD (columns env - 2) = w
  have e : (if maxPos ≤ w - 20 ∨ maxPos ≤ inc * 2 then maxPos else if inc * 2 ≤ w - 20 then w - 20 else inc * 2) = min maxPos (max (w - 20) (inc * 2)) := by
    split
    · omega
    · split <;> omega
  rw [e]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · unfold helpInit; run [width_run, hw]; rfl
  · intro a v m
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Heap.set, hk]
  · simp [Heap.set]
  · intro n h1 h2; funext a; simp [Heap.set, h1, h2]

/-! ### `_parse_num` -/

section
open PyLean.CoreLibs.HttpMod (digitVal digits stripBy asciiWs signOf)
/-- The prefix `0x`, `0o`, `0b` of the base, with at most one `_` after it, taken away -/
def bare (base : Nat) (s : T) : T := match s with
  | 48 :: x :: l => if (base = 16 ∧ (x = 120 ∨ x = 88)) ∨ (base = 8 ∧ (x = 111 ∨ x = 79)) ∨ (base = 2 ∧ (x = 98 ∨ x = 66)) then (match l with | 95 :: l => l | l => l) else s
  | s => s
/-- `int(s, base)`, for the bases 2, 8, 10 and 16 -/
def intB (base : Nat) (s : T) : Option Int :=
  let t := if s.all (· < 128) then s else UnicodeObj.transformDecimalAndSpace s
  let q := signOf (stripBy asciiWs t)
  let t := bare base q.2
  if base = 10 ∧ 4300 < (t.filter (· ≠ 95)).length then none else (digits base false 0 t).map fun n => if q.1 then -(n : Int) else n
def numT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_(_, _)", [.name "int", .str t, .int b] => some (match intB b.toNat t with | some n => pure (.int n) | none => raise (bad "ValueError" (cs "invalid literal for int() with base " ++ dec b ++ cs ": " ++ (UnicodeObj.unicodeRepr t).take 200)))
  | _, _ => none
rtable numT
abbrev Wn : World St V := vW (also numT base) cmps
/-- The number that the digits say: each counts as often as the base to the power of how many follow. -/
def posVal (b : Nat) : T → Nat | [] => 0 | c :: r => digitVal c * b ^ r.length + posVal b r
/-- An ASCII letter or digit -/
def Alnum (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)
def AllDigits (b : Nat) (l : T) : Prop := ∀ c ∈ l, digitVal c < b
/-- The outcome is the number of the digits `ds`, or ValueError if there are none or one of them is no digit of the base. -/
instance (b : Nat) (l : T) : Decidable (AllDigits b l) := inferInstanceAs (Decidable (∀ c ∈ l, digitVal c < b))
def Counts (b : Nat) (ds : T) (r : Except V V) : Prop := if ds ≠ [] ∧ AllDigits b ds then r = .ok (.int (posVal b ds)) else ∃ l, r = .error (.exc "ValueError" l)
/-- `_parse_num(t, int)` for a text of ASCII letters and digits: behind `0x` or `0X` it counts hexadecimal digits, behind `0b` or `0B` binary ones, where none at all are zero, behind `0o` or `0O` octal ones, behind another `0` octal ones, the 0 with them, and else decimal ones, up to the 4300 that int allows. -/
def NumLaw (f : G2) : Prop := ∀ (s : St) (ds : T), (∀ c ∈ ds, Alnum c) →
  let r (t : T) := (f (.str t, .name "int") s).1
  (∀ x, x = 120 ∨ x = 88 → Counts 16 ds (r (48 :: x :: ds))) ∧
  (∀ x, x = 98 ∨ x = 66 → r [48, x] = .ok (.int 0) ∧ (ds ≠ [] → (∀ c l, ds = 48 :: c :: l → c ≠ 98 ∧ c ≠ 66) → Counts 2 ds (r (48 :: x :: ds)))) ∧
  (∀ x, x = 111 ∨ x = 79 → Counts 8 ds (r (48 :: x :: ds))) ∧
  ((∀ c l, ds = c :: l → c ∉ [120, 88, 98, 66, 111, 79]) → Counts 8 (48 :: ds) (r (48 :: ds))) ∧
  (ds.head? ≠ some 48 → ds.length ≤ 4300 → Counts 10 ds (r ds))
def NumReal : Prop := NumLaw (parseNum Wn)

theorem bare_two (b x : Nat) (l : T) : bare b (48 :: x :: l) = if (b = 16 ∧ (x = 120 ∨ x = 88)) ∨ (b = 8 ∧ (x = 111 ∨ x = 79)) ∨ (b = 2 ∧ (x = 98 ∨ x = 66)) then (match l with | 95 :: l => l | l => l) else 48 :: x :: l := rfl
theorem alnum_lt {l : T} (h : ∀ c ∈ l, Alnum c) : l.all (· < 128) = true := by
  rw [List.all_eq_true]; intro c m; rcases h c m with h | h | h <;> simp <;> omega
theorem strip_alnum {l : T} (h : ∀ c ∈ l, Alnum c) : stripBy asciiWs l = l := by
  have ws : ∀ c, Alnum c → asciiWs c = false := by intro c h; unfold asciiWs; rcases h with h | h | h <;> simp <;> omega
  have dr : ∀ l : T, (∀ c ∈ l, Alnum c) → l.dropWhile asciiWs = l := by
    intro l h; cases l with
    | nil => rfl
    | cons c l => rw [List.dropWhile_cons_of_neg]; simp [ws c (h c List.mem_cons_self)]
  unfold stripBy; rw [dr l h, dr l.reverse (by simpa using h), List.reverse_reverse]
theorem sign_alnum {l : T} (h : ∀ c ∈ l, Alnum c) : signOf l = (false, l) := by
  unfold signOf; split
  · exact absurd (h 43 List.mem_cons_self) (by unfold Alnum; omega)
  · exact absurd (h 45 List.mem_cons_self) (by unfold Alnum; omega)
  · rfl
theorem digits_all (b : Nat) : ∀ (l : T) (last : Bool) (n : Nat), (∀ c ∈ l, Alnum c) → l ≠ [] ∨ last = true → digits b last n l = if (l.all fun c => decide (digitVal c < b)) = true then some (n * b ^ l.length + posVal b l) else none
  | [], last, n, _, h => by rcases h with h | h; exact absurd rfl h; subst h; simp [digits, posVal]
  | c :: l, last, n, h, _ => by
    have h95 : c ≠ 95 := by have := h c List.mem_cons_self; unfold Alnum at this; omega
    rw [digits, if_neg h95]
    by_cases hc : digitVal c < b
    · rw [if_pos hc, digits_all b l true _ (fun c m => h c (List.mem_cons_of_mem _ m)) (.inr rfl)]
      simp only [List.all_cons, hc, decide_true, Bool.true_and, List.length_cons, posVal]
      congr 2; rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc]
    · rw [if_neg hc]; simp [hc]
theorem intB_plain (b : Nat) {t ds : T} (h : ∀ c ∈ t, Alnum c) (hd : ∀ c ∈ ds, Alnum c) (e : bare b t = ds) (hl : b = 10 → ds.length ≤ 4300) (hn : ds ≠ []) : intB b t = if (ds.all fun c => decide (digitVal c < b)) = true then some ((posVal b ds : Nat) : Int) else none := by
  unfold intB
  simp only [alnum_lt h, if_true, strip_alnum h, sign_alnum h, e]
  rw [if_neg, digits_all b ds false 0 hd (.inl hn)]
  · by_cases c : (ds.all fun c => decide (digitVal c < b)) = true
    · rw [if_pos c, if_pos c]; simp
    · rw [if_neg c, if_neg c]; simp
  · rintro ⟨h1, h2⟩; have := hl h1; have := List.length_filter_le (fun c => decide (c ≠ 95)) ds; omega
theorem call_counts (s : St) {b : Nat} {t ds : T} (h : ∀ c ∈ t, Alnum c) (hd : ∀ c ∈ ds, Alnum c) (e : bare b t = ds) (hl : b = 10 → ds.length ≤ 4300) (hn : ds ≠ []) :
    Counts b ds (((numT "_(_, _)" [.name "int", .str t, .int b]).getD unmodelled) s).1 := by
  have : numT "_(_, _)" [.name "int", .str t, .int b] = some (match intB ((b : Int).toNat) t with | some n => pure (.int n) | none => raise (bad "ValueError" (cs "invalid literal for int() with base " ++ dec b ++ cs ": " ++ (UnicodeObj.unicodeRepr t).take 200))) := rfl
  rw [this, Option.getD_some, Int.toNat_natCast, intB_plain b h hd e hl hn]
  unfold Counts AllDigits
  by_cases c : (ds.all fun c => decide (digitVal c < b)) = true
  · rw [if_pos c, if_pos ⟨hn, by simpa using c⟩]; rfl
  · rw [if_neg c, if_neg (fun x => c (by simpa using x.2))]; exact ⟨_, rfl⟩
theorem num_eq (s : St) (t : T) (h : Ascii t) : parseNum Wn (.str t, .name "int") s =
    if (t.take 2).map lowc = cs "0x" then ((numT "_(_, _)" [.name "int", .str t, .int 16]).getD unmodelled) s
    else if (t.take 2).map lowc = cs "0b" then ((numT "_(_, _)" [.name "int", .str (if t.drop 2 = [] then cs "0" else t.drop 2), .int 2]).getD unmodelled) s
    else if t.take 1 = cs "0" then ((numT "_(_, _)" [.name "int", .str t, .int 8]).getD unmodelled) s
    else ((numT "_(_, _)" [.name "int", .str t, .int 10]).getD unmodelled) s := by
  have b2 : t.take (bound t.length 2) = t.take 2 := by
    unfold bound; rw [if_pos (by omega)]; rcases Nat.le_total t.length 2 with h | h
    · rw [show min (2 : Int).toNat t.length = t.length from Nat.min_eq_right h, List.take_length, List.take_of_length_le h]
    · rw [show min (2 : Int).toNat t.length = 2 from Nat.min_eq_left h]
  have b1 : t.take (bound t.length 1) = t.take 1 := by
    unfold bound; rw [if_pos (by omega)]; rcases Nat.le_total t.length 1 with h | h
    · rw [show min (1 : Int).toNat t.length = t.length from Nat.min_eq_right h, List.take_length, List.take_of_length_le h]
    · rw [show min (1 : Int).toNat t.length = 1 from Nat.min_eq_left h]
  have d2 : t.drop (bound t.length 2) = t.drop 2 := by
    unfold bound; rw [if_pos (by omega)]; rcases Nat.le_total t.length 2 with h | h
    · rw [show min (2 : Int).toNat t.length = t.length from Nat.min_eq_right h, List.drop_length, List.drop_of_length_le h]
    · rw [show min (2 : Int).toNat t.length = 2 from Nat.min_eq_left h]
  have hl : lower (t.take 2) = (t.take 2).map lowc := lower_ascii fun c m => h c (List.mem_of_mem_take m)
  have bg : ∀ x : String, begins Wn (.str t) x s = (.ok ((t.take 2).map lowc == cs x), s) := by
    intro x; unfold begins; run [b2, hl]
  unfold parseNum
  simp only [bind_run, bg, beq_iff_eq, ite_run]
  split
  · rfl
  · split
    · run [d2]; cases hd : t.drop 2 <;> simp <;> rfl
    · run [b1, beq_iff_eq]
theorem numReal_proven : NumReal := by
  intro s ds hd
  dsimp only
  have asc : ∀ {l : T}, (∀ c ∈ l, Alnum c) → Ascii l := fun h c m => by rcases h c m with h | h | h <;> omega
  have a0 : Alnum 48 := by unfold Alnum; omega
  have co : ∀ {a : Nat} {l : T}, Alnum a → (∀ c ∈ l, Alnum c) → ∀ c ∈ a :: l, Alnum c := fun h1 h2 c m => by rcases List.mem_cons.1 m with rfl | m; exact h1; exact h2 c m
  refine ⟨fun x hx => ?_, fun x hx => ⟨?_, fun hn hq => ?_⟩, fun x hx => ?_, fun hq => ?_, fun hh hl => ?_⟩
  · have ax : Alnum x := by unfold Alnum; omega
    have al := co a0 (co ax hd)
    rw [num_eq s _ (asc al), if_pos (by rcases hx with rfl | rfl <;> rfl)]
    have e : bare 16 (48 :: x :: ds) = ds := by
      rw [bare_two, if_pos (.inl ⟨rfl, hx⟩)]; split
      · exact absurd (hd 95 List.mem_cons_self) (by unfold Alnum; omega)
      · rfl
    by_cases hn : ds = []
    · subst hn; unfold Counts; rw [if_neg (by simp)]
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    · exact call_counts s (b := 16) al hd e (by omega) hn
  · rw [num_eq s _ (by rcases hx with rfl | rfl <;> decide), if_neg (by rcases hx with rfl | rfl <;> decide), if_pos (by rcases hx with rfl | rfl <;> rfl)]; rfl
  · have ax : Alnum x := by unfold Alnum; omega
    rw [num_eq s _ (asc (co a0 (co ax hd))), if_neg (by rcases hx with rfl | rfl <;> simp [lowc, cs]), if_pos (by rcases hx with rfl | rfl <;> rfl)]
    show Counts 2 ds (((numT "_(_, _)" [.name "int", .str (if ds = [] then cs "0" else ds), .int 2]).getD unmodelled) s).1
    rw [if_neg hn]
    refine call_counts s (b := 2) hd hd ?_ (by omega) hn
    unfold bare; split
    · rename_i c l; rw [if_neg]; have := hq c l rfl; omega
    · rfl
  · have ax : Alnum x := by unfold Alnum; omega
    have al := co a0 (co ax hd)
    rw [num_eq s _ (asc al), if_neg (by rcases hx with rfl | rfl <;> simp [lowc, cs]), if_neg (by rcases hx with rfl | rfl <;> simp [lowc, cs]), if_pos (show List.take 1 (48 :: _) = cs "0" from rfl)]
    have e : bare 8 (48 :: x :: ds) = ds := by
      rw [bare_two, if_pos (.inr (.inl ⟨rfl, hx⟩))]; split
      · exact absurd (hd 95 List.mem_cons_self) (by unfold Alnum; omega)
      · rfl
    by_cases hn : ds = []
    · subst hn; unfold Counts; rw [if_neg (by simp)]
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    · exact call_counts s (b := 8) al hd e (by omega) hn
  · have al := co a0 hd
    have k : ∀ c l, ds = c :: l → lowc c ≠ 120 ∧ lowc c ≠ 98 := by
      intro c l e; have := hq c l e; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this; unfold lowc; split <;> omega
    rw [num_eq s _ (asc al), if_neg, if_neg, if_pos (show List.take 1 (48 :: _) = cs "0" from rfl)]
    · refine call_counts s (b := 8) al al ?_ (by omega) (by simp)
      cases ds with
      | nil => rfl
      | cons c l => rw [bare_two, if_neg]; (have := hq c l rfl); simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this; omega
    · cases ds with
      | nil => simp [cs]
      | cons c l => have := (k c l rfl).2; simp [cs, this]
    · cases ds with
      | nil => simp [cs]
      | cons c l => have := (k c l rfl).1; simp [cs, this]
  · have np : ∀ y : Nat, (ds.take 2).map lowc ≠ [48, y] := by
      intro y e; cases ds with
      | nil => simp at e
      | cons c l => have : lowc c = 48 := by cases l <;> simp at e; exact e.1
                    apply hh; simp; unfold lowc at this; split at this <;> omega
    by_cases hn : ds = []
    · subst hn; unfold Counts; rw [if_neg (by simp)]; exact ⟨_, rfl⟩
    · rw [num_eq s _ (asc hd), if_neg (show _ ≠ cs "0x" from np 120), if_neg (show _ ≠ cs "0b" from np 98), if_neg]
      · refine call_counts s (b := 10) hd hd ?_ (fun _ => hl) hn
        unfold bare; split
        · simp at hh
        · rfl
      · intro e; cases ds with
        | nil => simp [cs] at e
        | cons c l => apply hh; simpa [cs] using e
end

/-! ### `Option._set_opt_strings` -/

/-- A short option string: `-` and one other character -/
def ShortOpt (t : T) : Prop := ∃ c, c ≠ 45 ∧ t = [45, c]
/-- A long one: `--` and a text that does not begin with `-` -/
def LongOpt (t : T) : Prop := ∃ c r, c ≠ 45 ∧ t = 45 :: 45 :: c :: r
/-- What the OptionError says about a text that is neither -/
def badText (t : T) : T :=
  if t.length < 2 then cs "invalid option string " ++ UnicodeObj.unicodeRepr t ++ cs ": must be at least two characters long"
  else if t.length = 2 then cs "invalid short option string " ++ UnicodeObj.unicodeRepr t ++ cs ": must be of the form -x, (x any non-dash char)"
  else cs "invalid long option string " ++ UnicodeObj.unicodeRepr t ++ cs ": must start with --, followed by non-dash"
def optC (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_ % _", [.str f, .str t] => some (match pct f [.str t] with | some x => pure (.str x) | none => unmodelled)
  | "_[_:_]", [.str t, .int 0, .int 2] => some (pure (.str (t.take 2)))
  | _, _ => none
rtable optC
abbrev Wo : World St V := vW (also optC base) (alsoT optT cmps)
/-- `_set_opt_strings(opts)` for an option whose two lists are the objects `a` and `b`. If every text is a short or a long option string, the short ones come behind what is in the first list and the long ones behind that of the second, in their order, and nothing else changes. Else the first text that is neither is an OptionError about this text; the ones before it have been stored. -/
def SetOptLaw (f : Nat → F2) : Prop := ∀ (s : St) (k a b n : Nat) (S L : List V) (opts : List T), opts.length < n → a ≠ b → (k = a → False) → (k = b → False) →
  s.heap k "_short_opts" = some (.obj a) → s.heap k "_long_opts" = some (.obj b) → s.heap a "[]" = some (.lst S) → s.heap b "[]" = some (.lst L) →
  let Done (l : List T) (h : Heap) : Prop := h a "[]" = some (.lst (S ++ (l.filter fun t => t.length = 2).map .str)) ∧ h b "[]" = some (.lst (L ++ (l.filter fun t => t.length ≠ 2).map .str)) ∧ ∀ m x, (m, x) ≠ (a, "[]") → (m, x) ≠ (b, "[]") → h m x = s.heap m x
  ((∀ t ∈ opts, ShortOpt t ∨ LongOpt t) → ∃ h, see (f n (.obj k, .lst (opts.map .str)) s) = (.ok (), h) ∧ Done opts h) ∧
  ∀ g x r, opts = g ++ x :: r → (∀ t ∈ g, ShortOpt t ∨ LongOpt t) → ¬(ShortOpt x ∨ LongOpt x) → ∃ h, see (f n (.obj k, .lst (opts.map .str)) s) = (.error (.exc "OptionError" [.str (badText x), .obj k]), h) ∧ Done g h
def SetOptReal : Prop := SetOptLaw (setOptStrings Wo)
theorem str_len (t : T) (s : St) : numV "len(_)" [.str t] s = (.ok (t.length : Int), s) := rfl
theorem short_ok {c : Nat} (hc : c ≠ 45) (s : St) : shortOk Wo (.str [45, c]) s = (.ok true, s) := by unfold shortOk; run []; simp [hc]
theorem long_ok {c : Nat} (r : T) (hc : c ≠ 45) (s : St) : longOk Wo (.str (45 :: 45 :: c :: r)) s = (.ok true, s) := by unfold longOk; run []; simp [hc, cs]
theorem one_short {s : St} {k a : Nat} {S : List V} (c : Nat) (hc : c ≠ 45) (h1 : s.heap k "_short_opts" = some (.obj a)) (h2 : s.heap a "[]" = some (.lst S)) :
    setOptString Wo (.obj k) (.str [45, c]) s = (.ok (), { s with heap := s.heap.set a "[]" (.lst (S ++ [.str [45, c]])) }) := by
  unfold setOptString; run [str_len, short_ok hc, h1, h2]
  rw [if_neg (by simp), if_pos (by simp)]
theorem one_long {s : St} {k b : Nat} {S : List V} (c : Nat) (r : T) (hc : c ≠ 45) (h1 : s.heap k "_long_opts" = some (.obj b)) (h2 : s.heap b "[]" = some (.lst S)) :
    setOptString Wo (.obj k) (.str (45 :: 45 :: c :: r)) s = (.ok (), { s with heap := s.heap.set b "[]" (.lst (S ++ [.str (45 :: 45 :: c :: r)])) }) := by
  unfold setOptString; run [str_len, long_ok r hc, h1, h2]
  rw [if_neg (by simp; omega), if_neg (by simp; omega)]
theorem one_bad {s : St} {k : Nat} {x : T} (hx : ¬(ShortOpt x ∨ LongOpt x)) : setOptString Wo (.obj k) (.str x) s = (.error (.exc "OptionError" [.str (badText x), .obj k]), s) := by
  unfold setOptString badText badF bad_ fmt; run [str_len]
  by_cases h1 : x.length < 2
  · rw [if_pos (by omega), if_pos h1]; rfl
  · rw [if_neg (by omega), if_neg h1]
    by_cases h2 : x.length = 2
    · rw [if_pos (by omega), if_pos h2]
      obtain ⟨p, q, rfl⟩ : ∃ p q, x = [p, q] := by match x, h2 with | [p, q], _ => exact ⟨p, q, rfl⟩
      unfold shortOk; run []
      by_cases h3 : p = 45
      · subst h3; have : q = 45 := by simpa [ShortOpt, LongOpt] using hx
        subst this; rfl
      · simp [h3]; rfl
    · rw [if_neg (by omega), if_neg h2]
      obtain ⟨p, q, c, r, rfl⟩ : ∃ p q c r, x = p :: q :: c :: r := by
        rcases x with _ | ⟨p, _ | ⟨q, _ | ⟨c, r⟩⟩⟩ <;> simp at h1 h2
        exact ⟨p, q, c, r, rfl⟩
      unfold longOk; run [List.take_succ_cons, List.take_zero]
      by_cases h3 : p = 45 ∧ q = 45
      · obtain ⟨rfl, rfl⟩ := h3; have : c = 45 := by simpa [ShortOpt, LongOpt] using hx
        subst this; rfl
      · have : ([p, q] == cs "--") = false := by simpa [cs] using h3
        rw [this]; rfl
theorem setOpt_loop {k a b i : Nat} (hab : a ≠ b) (ha : k = a → False) (hb : k = b → False) (r : List T) : ∀ (g : List T) (n : Nat) (s : St) (S L : List V), g.length + r.length < n → (∀ t ∈ g, ShortOpt t ∨ LongOpt t) →
    s.heap k "_short_opts" = some (.obj a) → s.heap k "_long_opts" = some (.obj b) → s.heap a "[]" = some (.lst S) → s.heap b "[]" = some (.lst L) → s.its i = (g ++ r).map .str →
    ∃ s' m, r.length < m ∧ forX Wo (fun _ o => setOptString Wo (.obj k) o) (.it i) n () s = forX Wo (fun _ o => setOptString Wo (.obj k) o) (.it i) m () s' ∧ s'.its i = r.map .str ∧
      s'.heap a "[]" = some (.lst (S ++ (g.filter fun t => t.length = 2).map .str)) ∧ s'.heap b "[]" = some (.lst (L ++ (g.filter fun t => t.length ≠ 2).map .str)) ∧ ∀ m x, (m, x) ≠ (a, "[]") → (m, x) ≠ (b, "[]") → s'.heap m x = s.heap m x
  | [], n, s, S, L, hn, _, h1, h2, h3, h4, h5 => ⟨s, n, by simpa using hn, rfl, by simpa using h5, by simpa using h3, by simpa using h4, fun _ _ _ _ => rfl⟩
  | t :: g, 0, _, _, _, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | t :: g, n + 1, s, S, L, hn, hg, h1, h2, h3, h4, h5 => by
    have h5 : s.its i = .str t :: (g ++ r).map .str := h5
    rw [for_cons (W := Wo) rfl h5]
    have hn2 : g.length + r.length < n := by simp at hn; omega
    have hg' : ∀ t ∈ g, ShortOpt t ∨ LongOpt t := fun t m => hg t (List.mem_cons_of_mem _ m)
    rcases hg t List.mem_cons_self with ⟨c, hc, rfl⟩ | ⟨c, q, hc, rfl⟩
    · rw [one_short (s := pop s i _) c hc h1 h3]
      dsimp only
      obtain ⟨s', m, q1, q2, q3, q4, q5, q6⟩ := setOpt_loop (i := i) hab ha hb r g n { pop s i ((g ++ r).map .str) with heap := s.heap.set a "[]" (.lst (S ++ [.str [45, c]])) } (S ++ [.str [45, c]]) L hn2 hg'
        (by simp [Heap.set, h1]) (by simp [Heap.set, h2]) (by simp [Heap.set]) (by simp [Heap.set, h4, Ne.symm hab]) (by simp [pop])
      refine ⟨s', m, q1, q2, q3, by rw [q4]; simp, by rw [q5]; simp, fun m x h1 h2 => ?_⟩
      rw [q6 m x h1 h2]; simp only [Heap.set]; rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h1 rfl
    · rw [one_long (s := pop s i _) c q hc h2 h4]
      dsimp only
      obtain ⟨s', m, q1, q2, q3, q4, q5, q6⟩ := setOpt_loop (i := i) hab ha hb r g n { pop s i ((g ++ r).map .str) with heap := s.heap.set b "[]" (.lst (L ++ [.str (45 :: 45 :: c :: q)])) } S (L ++ [.str (45 :: 45 :: c :: q)]) hn2 hg'
        (by simp [Heap.set, h1]) (by simp [Heap.set, h2]) (by simp [Heap.set, h3, hab]) (by simp [Heap.set]) (by simp [pop])
      refine ⟨s', m, q1, q2, q3, by rw [q4]; simp, by rw [q5]; simp, fun m x h1 h2 => ?_⟩
      rw [q6 m x h1 h2]; simp only [Heap.set]; rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h2 rfl
theorem setOptReal_proven : SetOptReal := by
  intro s k a b n S L opts hn hab ha hb h1 h2 h3 h4
  have start : ∀ l : List T, setOptStrings Wo n (.obj k, .lst (l.map .str)) s = forX Wo (fun _ o => setOptString Wo (.obj k) o) (.it s.top) n () (begun s (l.map .str)) := fun l => rfl
  dsimp only
  constructor
  · intro hg
    obtain ⟨s', m, q1, q2, q3, q4, q5, q6⟩ := setOpt_loop (i := s.top) hab ha hb [] opts n (begun s (opts.map .str)) S L (by simpa using hn) hg h1 h2 h3 h4 (by simp)
    refine ⟨s'.heap, ?_, q4, q5, q6⟩
    obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by simp at q1; omega⟩
    rw [start, q2, for_nil rfl (by simpa using q3)]; rfl
  · intro g x r e hg hx
    subst e
    obtain ⟨s', m, q1, q2, q3, q4, q5, q6⟩ := setOpt_loop (i := s.top) hab ha hb (x :: r) g n (begun s ((g ++ x :: r).map .str)) S L (by simpa using hn) hg h1 h2 h3 h4 (by simp)
    refine ⟨s'.heap, ?_, q4, q5, q6⟩
    obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by simp at q1; omega⟩
    rw [start, q2, for_cons (W := Wo) rfl (by simpa using q3), one_bad hx]; rfl

/-! ### `HelpFormatter.format_option_strings` -/

/-- `takes_value()` of an option is its mirrored body. -/
def takesT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.takes_value()", [o] => some (takesValue W0 o)
  | _, _ => none
rtable takesT
abbrev Ws : World St V := vW (also takesT base) cmps
/-- The texts with a comma and a space between two of them -/
def commaed : List T → T | [] => [] | [t] => t | t :: l => t ++ [44, 32] ++ commaed l
/-- `format_option_strings(option)`: the short and the long option strings, the short ones first if `short_first` is true, with `, ` between two. If the option has a type, each has behind it the text between the two places of its format (`d1` for the short ones and `d2` for the long ones) and the metavar, or without a metavar the dest in upper case (an ASCII text). Nothing changes. -/
def StringsLaw (f : Nat → G2) : Prop := ∀ (s : St) (k o n : Nat) (short long : List T) (type : Option T) (meta_ : Option T) (dest d1 d2 : T) (first : Bool), short.length < n → long.length < n → Ascii dest → 37 ∉ d1 → 37 ∉ d2 →
  s.heap o "_short_opts" = some (.lst (short.map .str)) → s.heap o "_long_opts" = some (.lst (long.map .str)) → s.heap o "type" = some ((type.map V.str).getD .none) → s.heap o "metavar" = some ((meta_.map V.str).getD .none) → s.heap o "dest" = some (.str dest) →
  s.heap k "_short_opt_fmt" = some (.str (cs "%s" ++ d1 ++ cs "%s")) → s.heap k "_long_opt_fmt" = some (.str (cs "%s" ++ d2 ++ cs "%s")) → s.heap k "short_first" = some (.bool first) →
  let m := if meta_.getD [] = [] then dest.map upc else meta_.getD []
  let sh := if type = none then short else short.map (· ++ d1 ++ m)
  let lo := if type = none then long else long.map (· ++ d2 ++ m)
  see (f n (.obj k, .obj o) s) = (.ok (.str (commaed (if first = true then sh ++ lo else lo ++ sh))), s.heap)
def StringsReal : Prop := StringsLaw (optionStrings Ws)
theorem commaed_eq : ∀ l : List T, List.intercalate [44, 32] l = commaed l
  | [] => rfl
  | [t] => by simp [List.intercalate, commaed]
  | t :: u :: l => by rw [commaed, ← commaed_eq (u :: l)]; simp [List.intercalate, List.intersperse]; simp
theorem fmt_two (d x m : T) (h : 37 ∉ d) : pct (cs "%s" ++ d ++ cs "%s") [.str x, .str m] = some (x ++ d ++ m) := by
  show pct (37 :: 115 :: (d ++ cs "%s")) [.str x, .str m] = _
  rw [pct]
  have : pct (d ++ cs "%s") [.str m] = some (d ++ m) := by rw [pct_lit d _ _ h]; simp [cs, pct, strV]
  rw [this]; simp [strV]
theorem meta_run (s : St) (k o n : Nat) (l : List T) (m d : T) (f a : String) (hn : l.length < n) (h1 : s.heap o a = some (.lst (l.map .str))) (h2 : s.heap k f = some (.str (cs "%s" ++ d ++ cs "%s"))) (hd : 37 ∉ d) :
    ∃ s', withMeta Ws n (.obj k) (.obj o) (.str m) f a s = (.ok (.lst (l.map fun x => .str (x ++ d ++ m))), s') ∧ s'.heap = s.heap := by
  obtain ⟨s', e, e2⟩ := for_map (W := Ws) rfl (body := fun r x => do return r ++ [← Ws.call "_ % _" [← Ws.attr f (.obj k), Ws.tup [x, .str m]]]) (G := fun x => V.str (x ++ d ++ m)) s.heap (fun b t s1 hs => by run [hs, h2, pctM, fmt_two d t m hd])
    s.top l n [] (begun s (l.map .str)) hn rfl (by simp)
  refine ⟨s', ?_, e2⟩
  have ha : Ws.attr a (.obj o) s = (.ok (.lst (l.map .str)), s) := by run [h1]
  have ho : ∀ body : List V → V → Mv (List V), over Ws n (.lst (l.map .str)) [] body s = forX Ws body (.it s.top) n [] (begun s (l.map .str)) := fun _ => rfl
  unfold withMeta; rw [bind_run, ha]; dsimp only; rw [bind_run, ho, e]; rfl
theorem stringsReal_proven : StringsReal := by
  intro s k o n short long type meta_ dest d1 d2 first hn1 hn2 hd h1 h2 a1 a2 a3 a4 a5 b1 b2 b3
  dsimp only
  have tv : asks Ws "_.takes_value()" [.obj o] s = (.ok type.isSome, s) := by
    run []; unfold takesValue lacks; run [a3]; cases type <;> rfl
  have jo : ∀ (l : List T) (s : St), (joinM (cs ", ") (l.map .str) s) = (.ok (.str (commaed l)), s) := by
    intro l s; unfold joinM; rw [strs_map]; exact congrArg (fun t => ((.ok (.str t), s) : Rv V)) (commaed_eq l)
  unfold optionStrings; simp only [bind_run, ite_run, tv]
  cases type with
  | none =>
    run [Option.isSome_none, a1, a2, b3, join, ← List.map_append, jo]
    cases first <;> rfl
  | some ty =>
    have q : ∀ (l : List T) (d m : T), (l.map fun x => V.str (x ++ d ++ m)) = (l.map (· ++ d ++ m)).map .str := by intro l d m; rw [List.map_map]; rfl
    have go : ∀ m : T, ∃ s1 s2, withMeta Ws n (.obj k) (.obj o) (.str m) "_short_opt_fmt" "_short_opts" s = (.ok (.lst ((short.map (· ++ d1 ++ m)).map .str)), s1) ∧
        withMeta Ws n (.obj k) (.obj o) (.str m) "_long_opt_fmt" "_long_opts" s1 = (.ok (.lst ((long.map (· ++ d2 ++ m)).map .str)), s2) ∧ s2.heap = s.heap := by
      intro m
      obtain ⟨s1, e1, h1'⟩ := meta_run s k o n short m d1 "_short_opt_fmt" "_short_opts" hn1 a1 b1 h1
      obtain ⟨s2, e2, h2'⟩ := meta_run s1 k o n long m d2 "_long_opt_fmt" "_long_opts" hn2 (by rw [h1']; exact a2) (by rw [h1']; exact b2) h2
      exact ⟨s1, s2, by rw [e1, q], by rw [e2, q], by rw [h2', h1']⟩
    rcases meta_ with _ | _ | ⟨c, m⟩
    · obtain ⟨s1, s2, e1, e2, hs⟩ := go (dest.map upc)
      run [Option.isSome_some, a4, a5, upper_ascii hd, Option.map_none, e1, e2, hs, b3, join, ← List.map_append, jo]
      cases first <;> simp [see, hs]
    · obtain ⟨s1, s2, e1, e2, hs⟩ := go (dest.map upc)
      run [Option.isSome_some, a4, a5, upper_ascii hd, Option.map_some, List.isEmpty_nil, e1, e2, hs, b3, join, ← List.map_append, jo]
      cases first <;> simp [see, hs]
    · obtain ⟨s1, s2, e1, e2, hs⟩ := go (c :: m)
      run [Option.isSome_some, a4, a5, upper_ascii hd, Option.map_some, List.isEmpty_cons, e1, e2, hs, b3, join, ← List.map_append, jo]
      cases first <;> simp [see, hs]

/-! ### `HelpFormatter.format_option` -/

/-- `t.replace(a, b)` for a text `a` that is not empty: from the left, each place where `a` stands -/
def replaceT (a b : T) : Nat → T → T
  | 0, t => t
  | _, [] => []
  | n + 1, c :: t => if a.isPrefixOf (c :: t) = true then b ++ replaceT a b n ((c :: t).drop a.length) else c :: replaceT a b n t
def dictGet (k : Nat) : List (V × V) → Option V
  | [] => none
  | (.obj j, v) :: l => if j = k then some v else dictGet k l
  | _ :: l => dictGet k l
def dictGetT (t : T) : List (V × V) → Option V
  | [] => none
  | (.str j, v) :: l => if j = t then some v else dictGetT t l
  | _ :: l => dictGetT t l
/-- `d[o]` for an option `o`, and `d.get(t)` for a text or None -/
def atObj (d o : Nat) : Mv V := fun s => match s.heap d "[]" with | some (.dct l) => (match dictGet o l with | some v => (.ok v, s) | none => (.error (.exc "KeyError" [.obj o]), s)) | _ => (.error (.exc "unmodelled" []), s)
def helpT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_[_]", [.obj d, .obj o] => some (atObj d o)
  | "_.get(_)", [.dct l, .str t] => some (pure ((dictGetT t l).getD .none))
  | "_.get(_)", [.dct _, .none] => some (pure .none)
  | "str(_)", [v] => some (match strV v with | some t => pure (.str t) | none => unmodelled)
  | "_.replace(_, _)", [.str t, .str (c :: a), .str b] => some (pure (.str (replaceT (c :: a) b t.length t)))
  | _, _ => none
rtable helpT
abbrev Wx : World St V := vW (also helpT (also wrapT base)) (alsoT optT cmps)
/-- `expand_default` of the formatter is its mirrored body. -/
def expT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.expand_default(_)", [f, o] => some (expandDefault Wx (f, o))
  | _, _ => none
rtable expT
abbrev Wf : World St V := vW (also expT (also helpT (also wrapT base))) (alsoT optT cmps)
/-- The lines `L`, each at the column `p` -/
def column (p : Nat) (L : List T) : T := L.flatMap fun l => spaces p ++ l ++ [10]
/-- `format_option(option)` for option strings `opts` that `store_option_strings` has stored, with the help at the column `p` and an indent of `c`: the option strings begin at the column `c`. If at least two columns are left before `p`, the help begins on the same line at `p`, else it begins on the next line; every further line of it begins at `p`. The help is what `expand_default` makes of the option's help, wrapped by `textwrap.wrap` to `help_width`; if that has no line (a help of white space only) it is an IndexError. Without a help the line with the option strings is all, with the spaces up to `p` if there is room for them. Nothing changes. -/
def OptionLaw (f : Nat → G2) : Prop := ∀ (s : St) (k o d n p c : Nat) (hw : Int) (opts : T) (l : List (V × V)) (help : Option T), opts ≠ [] → opts.getLast? ≠ some 10 →
  s.heap k "option_strings" = some (.obj d) → s.heap d "[]" = some (.dct l) → dictGet o l = some (.str opts) → s.heap k "help_position" = some (.int p) → s.heap k "current_indent" = some (.int c) → s.heap k "help_width" = some (.int hw) →
  s.heap o "help" = some ((help.map V.str).getD .none) →
  let room := c + opts.length + 2 ≤ p
  (help.getD [] = [] → see (f n (.obj k, .obj o) s) = (.ok (.str (if room then spaces c ++ opts ++ spaces (p - c - opts.length) ++ [10] else spaces c ++ opts ++ [10])), s.heap)) ∧
  (help.getD [] ≠ [] → ∀ t, expandDefault Wx (.obj k, .obj o) s = (.ok (.str t), s) → ∀ L, wrapM { width := hw } t = .ok L → L.length < n →
    see (f n (.obj k, .obj o) s) = match L with
      | [] => (.error (bad "IndexError" (cs "list index out of range")), s.heap)
      | x :: L => (.ok (.str (if room then spaces c ++ opts ++ spaces (p - c - opts.length) ++ x ++ [10] ++ column p L else spaces c ++ opts ++ [10] ++ column p (x :: L))), s.heap))
def OptionReal : Prop := OptionLaw (formatOption Wf)
theorem join0 (l : List T) (s : St) : joinM (cs "") (l.map .str) s = (.ok (.str l.flatten), s) := by
  have : List.intercalate (cs "") l = l.flatten := by
    rw [List.intercalate]; induction l with
    | nil => rfl
    | cons a l ih => cases l with
      | nil => rfl
      | cons b l => rw [List.intersperse_cons₂, List.flatten_cons, List.flatten_cons, ih]; rfl
  unfold joinM; rw [strs_map]; exact congrArg (fun t => ((.ok (.str t), s) : Rv V)) this
theorem pct_help (p : Nat) (x : T) : pct (cs "%*s%s\n") [.int p, .str (cs ""), .str x] = some (spaces p ++ x ++ [10]) := by
  simp [cs, pct, strV, spaces]
theorem line_run {s : St} {k o d p c : Nat} {opts : T} {l : List (V × V)} (h1 : s.heap k "option_strings" = some (.obj d)) (h2 : s.heap d "[]" = some (.dct l)) (h3 : dictGet o l = some (.str opts)) (h4 : s.heap k "help_position" = some (.int p)) (h5 : s.heap k "current_indent" = some (.int c)) :
    optLine Wf (.obj k) (.obj o) s = (.ok (if c + opts.length + 2 ≤ p then (.str (spaces c ++ opts ++ spaces (p - c - opts.length)), .int 0) else (.str (spaces c ++ opts ++ [10]), .int p)), s) := by
  have ha : atObj d o s = (.ok (.str opts), s) := by unfold atObj; rw [h2]; dsimp only; rw [h3]
  have hl : numV "len(_)" [.str opts] s = (.ok (opts.length : Int), s) := rfl
  unfold optLine fmt; run [h1, ha, h4, h5, hl, decide_eq_true_eq]
  by_cases h : c + opts.length + 2 ≤ p
  · rw [if_neg (by omega), if_pos h]
    have : pctM (cs "%*s%-*s  ") [.int c, .str (cs ""), .int ((p : Int) - c - 2), .str opts] s = (.ok (.str (spaces c ++ opts ++ spaces (p - c - opts.length))), s) := by
      have e : pct (cs "%*s%-*s  ") [.int c, .str (cs ""), .int ((p : Int) - c - 2), .str opts] = some (spaces c ++ opts ++ spaces (p - c - opts.length)) := by
        have e1 : spaces (p - c - opts.length) = spaces (((p : Int) - c - 2).natAbs - opts.length) ++ [32, 32] := by
          unfold spaces; rw [show ([32, 32] : T) = List.replicate 2 32 from rfl, List.replicate_append_replicate]; congr 1; omega
        rw [e1]; simp [cs, pct, spaces]
      unfold pctM; rw [e]; rfl
    rw [this]
  · rw [if_pos (by omega), if_neg h]
    have : pctM (cs "%*s%s\n") [.int c, .str (cs ""), .str opts] s = (.ok (.str (spaces c ++ opts ++ [10])), s) := by unfold pctM; rw [pct_help]; rfl
    rw [this]; dsimp only; rw [h4]
theorem at_last (q : T) (c : Nat) : at_ (q ++ [c]) (-1) = some c := by
  unfold at_; rw [if_neg (by omega), if_pos (by simp; omega), show ((((q ++ [c]).length : Nat) : Int) + -1).toNat = q.length by simp; omega]; simp
theorem optionReal_proven : OptionReal := by
  intro s k o d n p c hw opts l help ho ho2 h1 h2 h3 h4 h5 h6 h7
  dsimp only
  have ln := line_run h1 h2 h3 h4 h5
  have p1 : ∀ (s : St) (p : Nat) (x : T), pctM (cs "%*s%s\n") [.int p, .str (cs ""), .str x] s = (.ok (.str (spaces p ++ x ++ [10])), s) := by intro s p x; unfold pctM; rw [pct_help]; rfl
  constructor
  · intro hh
    have j2 : ∀ a b s, joinM (cs "") [.str a, .str b] s = (.ok (.str (a ++ b)), s) := by intro a b s; have := join0 [a, b] s; simpa using this
    have j1 : ∀ a s, joinM (cs "") [.str a] s = (.ok (.str a), s) := by intro a s; have := join0 [a] s; simpa using this
    have room : c + opts.length + 2 ≤ p → ∃ q, spaces c ++ opts ++ spaces (p - c - opts.length) = q ++ [32] := fun h => ⟨spaces c ++ opts ++ spaces (p - c - opts.length - 1), by
      rw [List.append_assoc _ _ [32]]; congr 1; unfold spaces; rw [show ([32] : T) = List.replicate 1 32 from rfl, List.replicate_append_replicate]; congr 1; omega⟩
    have fin : ∀ hv, s.heap o "help" = some hv → truthM hv s = (.ok false, s) → see (formatOption Wf n (.obj k, .obj o) s) = (.ok (.str (if c + opts.length + 2 ≤ p then spaces c ++ opts ++ spaces (p - c - opts.length) ++ [10] else spaces c ++ opts ++ [10])), s.heap) := by
      intro hv e1 e2
      unfold formatOption; simp only [bind_run, ln]
      by_cases h : c + opts.length + 2 ≤ p
      · simp only [if_pos h]; obtain ⟨q, hq⟩ := room h; rw [hq]
        run [e1, e2, at_last, join, j2]; rfl
      · simp only [if_neg h]
        run [e1, e2, at_last, join, j1]; rfl
    rcases help with _ | _ | ⟨x, t⟩
    · exact fin _ h7 rfl
    · exact fin _ h7 rfl
    · simp at hh
  · intro hh t ht L hL hn
    rcases help with _ | _ | ⟨x0, t0⟩
    · simp at hh
    · simp at hh
    have wr : (wrapT "textwrap.wrap(_, _)" [.str t, .int hw]) = some (pure (.lst (L.map .str))) := by
      show some (match wrapM { width := hw } t with | .ok r => pure (V.lst (r.map .str)) | .error e => raise (excV e) : Mv V) = _; rw [hL]
    have h7 : s.heap o "help" = some (.str (x0 :: t0)) := h7
    unfold formatOption; simp only [bind_run, ln]
    cases L with
    | nil =>
      have ia : at_ ([] : List V) 0 = none := rfl
      by_cases h : c + opts.length + 2 ≤ p
      · simp only [if_pos h]; run [h7, List.isEmpty_cons, ht, h6, wr, List.map_nil, ia]; rfl
      · simp only [if_neg h]; run [h7, List.isEmpty_cons, ht, h6, wr, List.map_nil, ia]; rfl
    | cons x L =>
      have hd : (List.map V.str (x :: L)).drop (bound (List.map V.str (x :: L)).length 1) = L.map .str := by
        rw [show bound (List.map V.str (x :: L)).length 1 = 1 by unfold bound; simp]; rfl
      obtain ⟨s', e, e2⟩ := for_map (W := Wf) rfl (body := fun r x => do return r ++ [← pctM (cs "%*s%s\n") [← attrV "help_position" (.obj k), V.str (cs ""), x]]) (G := fun x => V.str (spaces p ++ x ++ [10])) s.heap
        (fun b t s1 hs => by run [hs, h4, p1]) s.top L n [] (begun s (L.map .str)) (by simp at hn; omega) rfl (by simp)
      have ho : ∀ body : List V → V → Mv (List V), over Wf n (.lst (L.map .str)) [] body s = forX Wf body (.it s.top) n [] (begun s (L.map .str)) := fun _ => rfl
      have col : ∀ (a b : T) (s : St), joinM (cs "") (V.str a :: V.str b :: ([] ++ L.map fun x => V.str (spaces p ++ x ++ [10]))) s = (.ok (.str (a ++ b ++ column p L)), s) := by
        intro a b s
        have := join0 (a :: b :: L.map fun x => spaces p ++ x ++ [10]) s
        have e : (L.map fun x => V.str (spaces p ++ x ++ [10])) = (L.map fun x => spaces p ++ x ++ [10]).map .str := by rw [List.map_map]; rfl
        rw [List.nil_append, e]
        refine Eq.trans this ?_
        rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc]; rfl
      have p0 : pctM (cs "%*s%s\n") [.int 0, .str (cs ""), .str x] s = (.ok (.str (x ++ [10])), s) := p1 s 0 x
      by_cases h : c + opts.length + 2 ≤ p
      · simp only [if_pos h]
        run [h7, List.isEmpty_cons, ht, h6, wr, List.map_cons, fmt, p0]
        rw [← List.map_cons, hd, ho, e]; run [join]; refine Eq.trans (congrArg see (col _ _ s')) ?_; simp [see, e2]
      · simp only [if_neg h]
        run [h7, List.isEmpty_cons, ht, h6, wr, List.map_cons, fmt, p1]
        rw [← List.map_cons, hd, ho, e]; run [join]; refine Eq.trans (congrArg see (col _ _ s')) ?_; simp [see, e2, column]
end PyLean.TextLibs.Rt
