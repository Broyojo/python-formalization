import PyLean.TextLibs.Lc.Law

/-! Functions that the statements about Lib/locale.py refute. -/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (lift)

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

/-! ### On texts -/

/-- A 0 ends the intervals; `CHAR_MAX` is an interval; after a 0 the first comes again, not the last. -/
theorem intervals_wrong : ¬IntervalsSpec 127 (fun g => match g with | .run (0 :: _) _ => .ok none | g => g.next 127) ∧ ¬IntervalsSpec 127 (Gen.next 126) ∧
    ¬IntervalsSpec 127 (fun g => match g with | .run (0 :: _) (some 2) => .ok (some (3, .same 3)) | g => g.next 127) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h [3] [0] 1 (by decide)).2.2 (by decide) rfl; revert this; decide
  · have := (h [3] [127] 1 (by decide)).2.1 rfl (.inr rfl); revert this; decide
  · have := (h [3, 2] [0] 2 (by decide)).2.2 (by decide) rfl; revert this; decide
/-- The spaces at the end count as not a digit; the count is of the separators and not of their characters; the separator comes also before the first group; the last interval is used on after the list. -/
theorem group_wrong : ¬GroupSpec (fun max n sep g s => if s.getLast? = some 32 then .ok (s, 0) else groupStr max n sep g s) ∧ ¬GroupSpec (fun max n sep g s => do let x ← groupStr max n sep g s; return (x.1, 0)) ∧
    ¬GroupSpec (fun max n sep g s => if g = [] then .ok ([], 0) else groupStr max n sep g s) ∧ ¬GroupSpec (fun max n sep g s => if s = [] then .ok ([], 0) else groupStr max n sep g s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h 127 9 (cs ",") [0] (cs "1 ")).2.2.1 (by decide) (by decide) (by decide) rfl; revert this; decide
  · obtain ⟨l, r, gs, e, h1, h2, h3, _, h5⟩ := (h 127 9 (cs ",") [3] (cs "1234")).2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e' : (groupStr 127 9 (cs ",") [3] (cs "1234") >>= fun x => return (x.1, 0) : Py (T × Int)) = .ok (cs "1,234", 0) := by decide
    have e := e'.symm.trans e
    have hr : r = [] := Classical.not_not.1 fun h => by have := h3.1 h; revert this; decide
    subst hr
    match gs with
    | [] => simp [Sizes] at h5; rcases h5 with h5 | h5
            · subst h5; revert h1; decide
            · simp at h1; rw [← h1] at h5; exact h5.2 (by decide)
    | [x] => simp only [List.append_nil, join, List.flatten_cons, List.flatten_nil] at e h1; have := congrArg (fun x : Py (T × Int) => x.toOption.map Prod.fst) e; rw [← h1] at this; exact absurd (Option.some.inj this : cs "1,234" = cs "1234") (by decide)
    | x :: y :: z => have := congrArg (fun x : Py (T × Int) => x.toOption.map Prod.snd) e; simp [cs, Except.toOption] at this; omega
  · have := (h 127 9 (cs ",") [] (cs "1")).1 rfl; revert this; decide
  · have := (h 127 9 (cs ",") [3] []).2.1 (by decide) rfl; revert this; decide
/-- All spaces go; those at the end go first; a text of spaces that is too short is empty after it. -/
theorem strip_wrong : ¬StripSpec (fun s _ => stripPadding s (-1)) ∧ ¬StripSpec (fun s a => do return (← stripPadding s.reverse a).reverse) ∧
    ¬StripSpec (fun s a => if s.all (· = 32) = true ∧ (s.length : Int) < a then .ok [] else stripPadding s a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.1 (cs " 1"); revert this; decide
  · have := h.2.2 1 1 (cs "1") 1 (by decide) (by decide) (by decide) (by decide); revert this; decide
  · have := h.2.1 1 2 (by decide); revert this; decide
/-- The first `)` ends the key, whatever follows; the modifiers have no `*`; `%%` is no directive. -/
theorem scan_wrong : ¬ScanSpec (fun s => if s = cs "%(a)b)d" then s.map .inl else pieces s) ∧ ¬ScanSpec (fun s => if 42 ∈ s then s.map .inl else pieces s) ∧ ¬ScanSpec (fun s => if s = cs "%%" then s.map .inl else pieces s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (scan_proven _ _).2 ((h (cs "%(a)b)d") _).1 rfl); revert this; decide
  · have := (scan_proven _ _).2 ((h (cs "%*d") _).1 rfl); revert this; decide
  · have := (scan_proven _ _).2 ((h (cs "%%") _).1 rfl); revert this; decide
/-- None as the language is refused; the modifier stays before the encoding; an empty encoding counts as None; a list of three is taken. -/
theorem build_wrong : ¬BuildSpec (fun l => match l with | .seq [.none, _] => .error buildErr | l => build l) ∧ ¬BuildSpec (fun l => match l with | .seq [.str l, .str e] => .ok (.str (l ++ cs "." ++ e)) | l => build l) ∧
    ¬BuildSpec (fun l => match l with | .seq [.str l, .str []] => .ok (.str l) | l => build l) ∧ ¬BuildSpec (fun l => match l with | .seq [a, b, _] => build (.seq [a, b]) | l => build l) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2.2.1 (.str (cs "x")); revert this; decide
  · have := h.2.2.2.2.2.2.2.2.2.2 (cs "de") (cs "euro") (cs "x") (by decide); revert this; decide
  · have := h.2.2.2.2.2.2.2.2.2.1 (cs "de") [] (by decide); revert this; decide
  · have := h.2.2.1 [.str [], .none, .none] (by decide); revert this; decide

/-! ### With steps -/

/-- The log of the steps: their names, and what they get -/
abbrev L := List (String × T)
/-- A step that writes to the log, and gives `a`, or an exception if its name is in `fail` -/
def stp {α : Type} (fail : List String) (n : String) (x : T) (a : α) : M L α := fun s =>
  ((if fail.contains n = true then .error (if n = "sys" then .named "AttributeError" "no" else .named "Error" n) else .ok a), s ++ [(n, x)])
def d0 : Dict := [(cs "thousands_sep", .s (cs ".")), (cs "decimal_point", .s (cs ",")), (cs "grouping", .l [3, 0]), (cs "mon_thousands_sep", .s (cs "'")), (cs "mon_decimal_point", .s (cs ":")), (cs "mon_grouping", .l [2, 0]),
  (cs "frac_digits", .i 2), (cs "int_frac_digits", .i 1), (cs "currency_symbol", .s (cs "$")), (cs "int_curr_symbol", .s (cs "USD ")), (cs "p_cs_precedes", .i 1), (cs "n_cs_precedes", .i 0), (cs "p_sep_by_space", .i 0),
  (cs "n_sep_by_space", .i 1), (cs "p_sign_posn", .i 3), (cs "n_sign_posn", .i 0), (cs "negative_sign", .s (cs "-")), (cs "positive_sign", .s (cs "+"))]
def al : List (T × T) := [(cs "de_de", cs "de_DE.ISO8859-1"), (cs "de_de.utf8", cs "de_DE.UTF-8"), (cs "sr", cs "sr_RS.UTF-8"), (cs "sr@latin", cs "sr_RS.UTF-8@latin"), (cs "c", cs "C"), (cs "x@euro", cs "x_X@euro"), (cs "u", cs "UTF-8"),
  (cs "uz", cs "uz_UZ.UTF-8@cyrillic")]
/-- The value of a number is its text; one that starts with `-` is negative. -/
def W0 (num : T) (fail : List String) (name : T := cs "de_DE.UTF-8") (over : Dict := []) (w u : Bool := false) : World L T where
  conv := stp fail "conv" [] d0
  over := return over
  charMax := 127
  mod p a := match a with | .one v => stp fail "mod" (p ++ v) num | .many l => stp fail "mods" (p ++ l.flatten) num
  fill p l := stp fail "fill" (p ++ l.flatten) (p ++ l.flatten)
  neg v := stp fail "neg" v (decide (v.head? = some 45))
  fixed v n := stp fail "fixed" (n.toNat :: v) num
  int t := stp fail "int" t t
  float t := stp fail "float" t t
  print l := stp fail "print" (l.flatMap fun | .inl t => 34 :: t | .inr v => v) ()
  n9 := cs "123456789"
  pi := cs "3.14"
  gt a b := stp fail "gt" (a ++ b) (cs "1")
  lt a b := stp fail "lt" (a ++ b) (cs "0")
  sub a b := stp fail "sub" (a ++ b) (cs "1")
  lower t := t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
  alias k := al.lookup k
  encAlias k := [(cs "latin", cs "latin_1")].lookup k
  locEnc k := [(cs "latin_1", cs "ISO8859-1"), (cs "utf8", cs "UTF-8"), (cs "iso885915", cs "ISO8859-15")].lookup k
  normEnc e := stp fail "normenc" e e
  setl c l := match l with
    | .none => stp fail "get" [c.toNat] name
    | .str t => stp fail "set" (c.toNat :: t) t
    | _ => stp fail "set()" [c.toNat] []
  sysDefault := stp fail "sys" [] (some (cs "en"), none)
  isMissing e := e.className = "AttributeError"
  isError e := e.className = "Error"
  env v := stp fail "env" v (if v = cs "LANGUAGE" then some (cs "de_de:en") else if v = cs "LANG" then some [] else none)
  ctype := 0
  all := 6
  warnDefault := stp fail "warnflag" [] w
  warn := stp fail "warn" [] ()
  utf8Mode := stp fail "utf8" [] u
  getencoding := stp fail "enc" [] (cs "ascii")
def w1 : World L T := W0 (cs "  1234.5") []

/-- `a < b` first; no subtraction; one comparison only. -/
theorem strcoll_wrong : ¬Only (CollSteps w1) (fun a => do let y ← w1.lt a.1 a.2; let x ← w1.gt a.1 a.2; w1.sub x y) ∧ ¬Only (CollSteps w1) (fun a => do let x ← w1.gt a.1 a.2; let _ ← w1.lt a.1 a.2; return x) ∧
    ¬Only (CollSteps w1) (fun a => w1.gt a.1 a.2) := ⟨bad strcoll_only w1, (cs "a", cs "b"), [], bad strcoll_only w1, (cs "a", cs "b"), [], bad strcoll_only w1, (cs "a", cs "b"), []⟩
theorem strxfrm_wrong : ¬Only (XfrmSteps (U := L)) (fun s : T => return s.reverse) := bad strxfrm_only, cs "ab", []
def wo : World L T := W0 (cs "1") [] (over := [(cs "grouping", .l []), (cs "x", .i 1)])
/-- The items that are overridden are not looked at; they alone are the dict; only keys that exist are overridden. -/
theorem localeconv_wrong : ¬Only (ConvSteps wo) (fun _ => wo.conv) ∧ ¬Only (ConvSteps wo) (fun _ => do let _ ← wo.conv; wo.over) ∧
    ¬Only (ConvSteps wo) (fun _ => do let d ← wo.conv; let o ← wo.over; return d.update (o.filter fun p => (d.lookup p.1).isSome)) := ⟨bad localeconv_only wo, (), [], bad localeconv_only wo, (), [], bad localeconv_only wo, (), []⟩
/-- The monetary keys are not used; the grouping always; the dict is asked for twice. -/
theorem groupSteps_wrong : ¬Only (GroupSteps w1 20) (fun a => group w1 20 a.1 false) ∧ ¬Only (GroupSteps w1 20) (fun a => group w1 20 a.1 true) ∧ ¬Only (GroupSteps w1 20) (fun a => do let _ ← w1.conv; group w1 20 a.1 a.2) :=
  ⟨bad group_only w1 20, (cs "12345", true), [], bad group_only w1 20, (cs "12345", false), [], bad group_only w1 20, (cs "12345", false), []⟩
/-- Without the padding taken; the decimal point stays; the digits behind it are grouped; the decimal point is the usual one for money. -/
theorem localize_wrong : ¬Only (LocSteps w1 20) (fun a => do let x ← localize_ w1 20 a.1 a.2.1 a.2.2; return if a.2.1 = true then 32 :: x else x) ∧
    ¬Only (LocSteps w1 20) (fun a => do let x ← group w1 20 a.1 a.2.2; return x.1) ∧ ¬Only (LocSteps w1 20) (fun a => localize_ w1 20 a.1 a.2.1 false) ∧ ¬Only (LocSteps w1 20) (fun a => localize_ w1 20 a.1 false a.2.2) :=
  ⟨bad localize__only w1 20, (cs " 1234.5", true, false), [], bad localize__only w1 20, (cs "1234.5", true, false), [], bad localize__only w1 20, (cs "1234.5", true, true), [], bad localize__only w1 20, (cs "1234.5", true, false), []⟩
/-- `%s` is localized too; more values are not given to `%`; the grouping is not looked at. -/
theorem format_wrong : ¬Only (FormatSteps w1 20) (fun a => do let t ← w1.mod a.1 (.one a.2.1); localize_ w1 20 t a.2.2.1 a.2.2.2.1) ∧ ¬Only (FormatSteps w1 20) (fun a => format w1 20 a.1 a.2.1 a.2.2.1 a.2.2.2.1 []) ∧
    ¬Only (FormatSteps w1 20) (fun a => format w1 20 a.1 a.2.1 false a.2.2.2.1 a.2.2.2.2) :=
  ⟨bad format_only w1 20, (cs "%s", cs "v", true, false, []), [], bad format_only w1 20, (cs "%*d", cs "v", true, false, [cs "w"]), [], bad format_only w1 20, (cs "%d", cs "v", true, false, []), []⟩
/-- Another number of digits; with grouping; the text of `%` as it is. -/
theorem str_wrong : ¬Only (StrSteps w1 20) (fun v => format w1 20 (cs "%.17g") v false false []) ∧ ¬Only (StrSteps w1 20) (fun v => format w1 20 (cs "%.12g") v true false []) ∧
    ¬Only (StrSteps w1 20) (fun v => w1.mod (cs "%.12g") (.one v)) := ⟨bad str_only w1 20, cs "v", [], bad str_only w1 20, cs "v", [], bad str_only w1 20, cs "v", []⟩
/-- `%%` takes a value; a star takes none; too few values give nothing; the whole mapping only once. -/
theorem formatString_wrong : ¬Only (StringSteps w1 20) (fun a => formatString w1 20 a.1 (match a.2.1 with | .tup (_ :: l) => .tup l | v => v) a.2.2.1 a.2.2.2) ∧
    ¬Only (StringSteps w1 20) (fun a => formatString w1 20 (a.1.filter (· ≠ 42)) a.2.1 a.2.2.1 a.2.2.2) ∧ ¬Only (StringSteps w1 20) (fun a => tryX (formatString w1 20 a.1 a.2.1 a.2.2.1 a.2.2.2) fun _ => some (pure [])) ∧
    ¬Only (StringSteps w1 20) (fun a => formatString w1 20 a.1 (match a.2.1 with | .map v => .one v | v => v) a.2.2.1 a.2.2.2) :=
  ⟨bad formatString_only w1 20, (cs "%%%d", .tup [cs "a", cs "b"], true, false), [], bad formatString_only w1 20, (cs "%*d", .tup [cs "a", cs "b"], true, false), [], bad formatString_only w1 20, (cs "%d", .tup [], true, false), [],
    bad formatString_only w1 20, (cs "%(a)d%(b)d", .map (cs "m"), true, false), []⟩
/-- The symbol always; the usual symbol for an international one; no grouping; the sign always first. -/
theorem currency_wrong : ¬Only (CurrencySteps w1 20) (fun a => currency w1 20 a.1 true a.2.2.1 a.2.2.2) ∧ ¬Only (CurrencySteps w1 20) (fun a => currency w1 20 a.1 a.2.1 a.2.2.1 false) ∧
    ¬Only (CurrencySteps w1 20) (fun a => currency w1 20 a.1 a.2.1 false a.2.2.2) ∧ ¬Only (CurrencySteps w1 20) (fun a => do let x ← currency w1 20 a.1 a.2.1 a.2.2.1 a.2.2.2; return x.filter fun c => c ≠ 40 ∧ c ≠ 41) :=
  ⟨bad currency_only w1 20, (cs "v", false, true, false), [], bad currency_only w1 20, (cs "v", true, true, true), [], bad currency_only w1 20, (cs "v", true, true, false), [], bad currency_only w1 20, (cs "-v", true, true, false), []⟩
/-- The decimal point first, so that the separator takes the dots; the separator stays; only the first one goes. -/
theorem delocalize_wrong : ¬Only (DelocSteps w1) (fun t => do let _ ← w1.conv; return subst 46 [] (subst 44 [46] t)) ∧ ¬Only (DelocSteps w1) (fun t => do let _ ← w1.conv; return subst 44 [46] t) ∧
    ¬Only (DelocSteps w1) (fun t => do let _ ← w1.conv; return subst 44 [46] (match cut 46 t with | some (a, b) => a ++ b | none => t)) :=
  ⟨bad delocalize_only w1, cs "1.234.567,8", [], bad delocalize_only w1, cs "1.234.567,8", [], bad delocalize_only w1, cs "1.234.567,8", []⟩
/-- The text as it is; always `float`; without `func`. -/
theorem atof_wrong : ¬Only (AtofSteps w1) (fun a => a.2 a.1) ∧ ¬Only (AtofSteps w1) (fun a => do w1.float (← delocalize w1 a.1)) ∧ ¬Only (AtofSteps w1) (fun a => delocalize w1 a.1) :=
  ⟨bad atof_only w1, (cs "1,5", w1.float), [], bad atof_only w1, (cs "1,5", w1.int), [], bad atof_only w1, (cs "1,5", w1.float), []⟩
theorem atoi_wrong : ¬Only (AtoiSteps w1) w1.int ∧ ¬Only (AtoiSteps w1) (fun t => do w1.float (← delocalize w1 t)) ∧ ¬Only (AtoiSteps w1) (delocalize w1) :=
  ⟨bad atoi_only w1, cs "1.500", [], bad atoi_only w1, cs "1.500", [], bad atoi_only w1, cs "1.500", []⟩
/-- `setlocale` is left out; it comes last; nothing happens. -/
theorem test_wrong : ¬Only (TestSteps w1 20) (fun _ => do let s ← formatString w1 20 (cs "%d") (.one w1.n9) true false; w1.print [.inl s]) ∧ ¬Only (TestSteps w1 20) (fun _ => do test w1 20; let _ ← w1.setl 6 (.str []); return ()) ∧
    ¬Only (TestSteps w1 20) (fun _ => return ()) := ⟨bad test_only w1 20, (), [], bad test_only w1 20, (), [], bad test_only w1 20, (), []⟩
/-- The encoding as it is; the old encoding stays; the alias is not looked for without `-` and `_`. -/
theorem replace_wrong : ¬Only (ReplSteps w1) (fun a => do let e ← w1.normEnc a.2; return a.1.takeWhile (· ≠ 46) ++ cs "." ++ e) ∧ ¬Only (ReplSteps w1) (fun a => replaceEncoding w1 (subst 46 [] a.1) a.2) ∧
    ¬Only (ReplSteps w1) (fun a => do let e ← w1.normEnc a.2; return a.1.takeWhile (· ≠ 46) ++ cs "." ++ (w1.locEnc (w1.lower e)).getD e) :=
  ⟨bad replace_only w1, (cs "de.x", cs "latin"), [], bad replace_only w1, (cs "de.x", cs "latin"), [], bad replace_only w1, (cs "de.x", cs "iso8859-15"), []⟩
/-- Always just `@modifier`; `@euro` also for UTF-8; ISO8859-1 stays. -/
theorem append_wrong : ¬Only (AppendSteps w1) (fun a => return a.1 ++ cs "@" ++ a.2) ∧ ¬Only (AppendSteps w1) (fun a => do let c ← appendModifier w1 a.1 a.2; return if c = a.1 then c ++ cs "@euro" else c) ∧
    ¬Only (AppendSteps w1) (fun a => if 46 ∈ a.1 ∧ a.1 ≠ cs "de.UTF-8" then return a.1 ++ cs "@" ++ a.2 else appendModifier w1 a.1 a.2) :=
  ⟨bad append_only w1, (cs "de", cs "euro"), [], bad append_only w1, (cs "de.UTF-8", cs "euro"), [], bad append_only w1, (cs "de.ISO8859-1", cs "euro"), []⟩
/-- The table alone; the encoding of the table and not of the name; a modifier that is not known is dropped; another modifier of the table is kept. -/
theorem normalize_wrong : ¬Only (NormSteps w1) (fun n => return (w1.alias (w1.lower n)).getD n) ∧ ¬Only (NormSteps w1) (fun n => match w1.alias (parts w1 n).1 with | some c => return c | none => normalize w1 n) ∧
    ¬Only (NormSteps w1) (fun n => do let c ← normalize w1 n; return c.takeWhile (· ≠ 64)) ∧ ¬Only (NormSteps w1) (fun n => if n = cs "uz@latin" then return cs "uz_UZ.UTF-8@cyrillic" else normalize w1 n) :=
  ⟨bad normalize_only w1, cs "de_DE.latin", [], bad normalize_only w1, cs "de_DE.latin", [], bad normalize_only w1, cs "de_DE@euro", [], bad normalize_only w1, cs "uz@latin", []⟩
/-- `C` is a language; the modifier is dropped; a name that is not known is given as it is. -/
theorem parse_wrong : ¬Only (ParseSteps w1) (fun n => do let c ← normalize w1 n; if c = cs "C" then return (some c, none) else parse w1 n) ∧
    ¬Only (ParseSteps w1) (fun n => do let p ← parse w1 n; return (p.1.map (·.takeWhile (· ≠ 64)), p.2)) ∧ ¬Only (ParseSteps w1) (fun n => tryX (parse w1 n) fun _ => some (pure (some n, none))) :=
  ⟨bad parse_only w1, cs "c", [], bad parse_only w1, cs "sr@latin", [], bad parse_only w1, cs "zz", []⟩
def we : World L T := W0 (cs "1") ["sys"]
def vars : List T := [cs "LC_ALL", cs "LANG", cs "LANGUAGE"]
/-- The system is not asked; the variables are not; an empty variable counts; all of LANGUAGE is the name. -/
theorem default_wrong : ¬Only (DefaultSteps w1) (fun v => do parse w1 (← findEnv w1 v)) ∧ ¬Only (DefaultSteps we) (fun _ => we.sysDefault) ∧ ¬Only (DefaultSteps we) (fun v => getdefault_ we (v.take 2)) ∧
    ¬Only (DefaultSteps we) (fun v => do let _ ← tryX (do return some (← we.sysDefault)) (fun _ => some (pure none)); let _ ← findEnv we v; parse we (cs "de_de:en")) :=
  ⟨bad default_only w1, vars, [], bad default_only we, vars, [], bad default_only we, vars, [], bad default_only we, vars, []⟩
def ws : World L T := W0 (cs "1") [] (cs "LC_CTYPE=C;LC_TIME=C.x")
/-- LC_ALL is taken; the category is always LC_CTYPE; the name is not parsed. -/
theorem getlocale_wrong : ¬Only (GetlocaleSteps ws) (fun c => do parse ws (← ws.setl c .none)) ∧ ¬Only (GetlocaleSteps ws) (fun _ => getlocale ws 0) ∧ ¬Only (GetlocaleSteps ws) (fun c => do return (some (← ws.setl c .none), none)) :=
  ⟨bad getlocale_only ws, 6, [], bad getlocale_only ws, 6, [], bad getlocale_only ws, 0, []⟩
/-- A text is normalized too; a pair is not; an empty sequence is refused. -/
theorem setlocale_wrong : ¬Only (SetlocaleSteps w1) (fun a => match a.2 with | .str t => do w1.setl a.1 (.str (← normalize w1 t)) | l => setlocale w1 a.1 l) ∧
    ¬Only (SetlocaleSteps w1) (fun a => do match ← lift (build a.2) with | .str t => w1.setl a.1 (.str t) | _ => setlocale w1 a.1 a.2) ∧
    ¬Only (SetlocaleSteps w1) (fun a => if a.2 = .seq [] then raise buildErr else setlocale w1 a.1 a.2) :=
  ⟨bad setlocale_only w1, (0, .str (cs "de_de")), [], bad setlocale_only w1, (0, .seq [.str (cs "de_de"), .none]), [], bad setlocale_only w1, (0, .seq []), []⟩
def wn : World L T := W0 (cs "1") ["set"] (w := true)
/-- The locale is not set; it is not set back; no warning. -/
theorem preferred_wrong : ¬Only (PrefSteps w1) (fun _ => getpreferred w1 false) ∧ ¬Only (PrefSteps w1) (fun _ => do let _ ← w1.warnDefault; let _ ← w1.utf8Mode; let _ ← w1.setl 0 .none; let _ ← w1.setl 0 (.str []); w1.getencoding) ∧
    ¬Only (PrefSteps wn) (fun d => do let _ ← wn.utf8Mode; if d = false then wn.getencoding else getpreferred wn d) := ⟨bad preferred_only w1, true, [], bad preferred_only w1, true, [], bad preferred_only wn, false, []⟩
def names : List (T × Int) := [(cs "x", 3), (cs "LC_CTYPE", 0), (cs "LC_ALL", 6), (cs "LC_TIME", 2)]
/-- LC_ALL is one of the categories; no locales after `setlocale`; nothing without LC_ALL. -/
theorem print_wrong : ¬Only (PrintSteps we vars) (fun n => do printLocale we n vars; showAll we [(cs "LC_ALL", 6)]) ∧ ¬Only (PrintSteps we vars) (fun n => printLocale wn n vars) ∧
    ¬Only (PrintSteps we vars) (fun n => if (n.lookup (cs "LC_ALL")).isNone = true then return () else printLocale we n vars) := ⟨bad print_only we vars, names, [], bad print_only we vars, names, [], bad print_only we vars, [], []⟩
end PyLean.TextLibs.Lc
