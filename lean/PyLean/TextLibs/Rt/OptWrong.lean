import PyLean.TextLibs.Rt.Opt

/-! Wrong functions for the laws of Opt.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.TextLibs.Textwrap (fillM wrapM)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def e0 : St := stOf []

/-- The text is taken as it is; only lower case is seen; SUPPRESS_USAGE is stored; eight characters go. -/
theorem usage_wrong : ¬UsageLaw (fun (k, u) => setUsage W0 (k, match u with | .str t => .str (32 :: t) | u => u)) ∧ ¬UsageLaw (fun (k, u) => match u with | .str t => W0.setattr "usage" k (.str (if (cs "usage: ").isPrefixOf t = true then t.drop 7 else t)) | u => setUsage W0 (k, u)) ∧
    ¬UsageLaw (fun (k, u) => match u with | .name _ => W0.setattr "usage" k u | u => setUsage W0 (k, u)) ∧ ¬UsageLaw (fun (k, u) => match u with | .str t => W0.setattr "usage" k (.str (if (cs "usage: ").isPrefixOf (lower t) = true then t.drop 8 else t)) | u => setUsage W0 (k, u)) :=
  ⟨fun h => no congrArg (left 0 "usage") (((h 0 e0).2.2 (cs "usage: x") (by decide)).1 (cs "x") ⟨cs "usage: ", rfl, rfl⟩), fun h => no congrArg (left 0 "usage") (((h 0 e0).2.2 (cs "Usage: x") (by decide)).1 (cs "x") ⟨cs "Usage: ", rfl, rfl⟩),
    fun h => no congrArg (left 0 "usage") (h 0 e0).2.1, fun h => no congrArg (left 0 "usage") (((h 0 e0).2.2 (cs "usage: x") (by decide)).1 (cs "x") ⟨cs "usage: ", rfl, rfl⟩)⟩

def lev (n : Int) : St := stOf [(0, "level", .int n)]
/-- Always `=`; one sign only; no line end; the last sign for a deeper level -/
theorem heading_wrong : ¬HeadingLaw (fun (k, h) => match h with | .str t => pure (.str (t ++ [10] ++ List.replicate t.length 61 ++ [10])) | _ => unmodelled) ∧ ¬HeadingLaw (fun (k, h) => do let l ← W0.attr "level" k; match h, l with | .str t, .int l => pure (.str (t ++ [10] ++ (if l = 0 then [61] else [45]) ++ [10])) | _, _ => unmodelled) ∧
    ¬HeadingLaw (fun a => do match ← titledHeading W0 a with | .str t => return .str t.dropLast | v => return v) ∧ ¬HeadingLaw (fun a => tryX (titledHeading W0 a) fun _ => some (match a.2 with | .str t => pure (.str (t ++ [10] ++ List.replicate t.length 45 ++ [10])) | _ => unmodelled)) :=
  ⟨fun h => no congrArg gave (h 0 (lev 1) (cs "ab") 1 rfl), fun h => no congrArg gave (h 0 (lev 1) (cs "ab") 1 rfl), fun h => no congrArg gave (h 0 (lev 1) (cs "ab") 1 rfl), fun h => no congrArg gave (h 0 (lev 2) (cs "ab") 2 rfl)⟩

def opt1 (a : String) (type : Option T) (dest : V) (short long : List T) : St := stOf [(0, "action", .str (cs a)), (0, "STORE_ACTIONS", STORES), (0, "type", (type.map V.str).getD .none), (0, "dest", dest), (0, "_short_opts", .lst (short.map .str)), (0, "_long_opts", .lst (long.map .str))]
theorem opt1_is (a : String) (type : Option T) (dest : V) (short long : List T) : IsOpt (opt1 a type dest short long).heap 0 (cs a) ((type.map V.str).getD .none) dest short long := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- `-` stays; the short option string first; a dest that is given is replaced; the last long one -/
theorem dest_wrong : ¬DestLaw (fun k => do checkDest Wd k; match ← Wd.attr "dest" k with | .str t => Wd.setattr "dest" k (.str (swap 95 45 t)) | _ => pure ()) ∧
    ¬DestLaw (fun k => do let l ← Wd.attr "_long_opts" k; Wd.setattr "_long_opts" k (.lst []); checkDest Wd k; Wd.setattr "_long_opts" k l) ∧ ¬DestLaw (fun k => do Wd.setattr "dest" k .none; checkDest Wd k) ∧
    ¬DestLaw (fun k => do let l ← Wd.attr "_long_opts" k; Wd.setattr "_long_opts" k (match l with | .lst l => .lst l.reverse | l => l); checkDest Wd k; Wd.setattr "_long_opts" k l) :=
  have st : Stores (cs "store") ((none : Option T).map V.str |>.getD .none) := .inl (by decide)
  ⟨fun h => no congrArg (left 0 "dest") (((h _ 0 _ none _ _ _ (opt1_is "store" none .none [cs "-x"] [cs "--a-b", cs "--c"])).2.2 rfl st).1 (cs "a-b") _ rfl),
    fun h => no congrArg (left 0 "dest") (((h _ 0 _ none _ _ _ (opt1_is "store" none .none [cs "-x"] [cs "--a-b", cs "--c"])).2.2 rfl st).1 (cs "a-b") _ rfl),
    fun h => no congrArg (left 0 "dest") ((h _ 0 _ none _ _ _ (opt1_is "store" none (.str (cs "q")) [cs "-x"] [cs "--a-b", cs "--c"])).1 _ rfl),
    fun h => no congrArg (left 0 "dest") (((h _ 0 _ none _ _ _ (opt1_is "store" none .none [cs "-x"] [cs "--a-b", cs "--c"])).2.2 rfl st).1 (cs "a-b") _ rfl)⟩

def fmt1 (w i : Int) : St := stOf [(0, "width", .int w), (0, "current_indent", .int i)]
/-- The whole width; no smallest width; the first line without its indent; a line end more -/
theorem text_wrong : ¬TextLaw (fun a => do let i ← Wt.attr "current_indent" a.1; let w ← Wt.attr "width" a.1; Wt.setattr "width" a.1 (← Wt.call "_ + _" [w, i]); let r ← formatText Wt a; Wt.setattr "width" a.1 w; return r) ∧
    ¬TextLaw (fun (k, t) => do match t, ← Wt.attr "width" k, ← Wt.attr "current_indent" k with | .str t, .int w, .int i => (match fillM (fillC (w - i) (spaces i.toNat)) t with | .ok r => pure (.str r) | .error e => raise (excV e)) | _, _, _ => unmodelled) ∧
    ¬TextLaw (fun a => do match ← formatText Wt a with | .str t => return .str (t.dropWhile (· = 32)) | v => return v) ∧ ¬TextLaw (fun a => do match ← formatText Wt a with | .str t => return .str (t ++ [10]) | v => return v) :=
  ⟨fun h => no congrArg gave (h (fmt1 14 2) 0 14 2 (cs "aa bb cc dd") rfl rfl), fun h => no congrArg gave (h (fmt1 8 2) 0 8 2 (cs "aaaa bbbb") rfl rfl), fun h => no congrArg gave (h (fmt1 14 2) 0 14 2 (cs "aa") rfl rfl), fun h => no congrArg gave (h (fmt1 14 2) 0 14 2 (cs "aa") rfl rfl)⟩

theorem init_at {f : Option T → I5} (h : InitLaw f) (env : Option T) (inc maxPos : Int) (width : Option Int) (a : String) (v : V) (m : (a, v) ∈ ([("width", .int (width.getD (columns env - 2))), ("help_position", .int (let w := width.getD (columns env - 2); if maxPos ≤ w - 20 ∨ maxPos ≤ inc * 2 then maxPos else if inc * 2 ≤ w - 20 then w - 20 else inc * 2))] : List (String × V))) :
    left 0 a (see (f env (.obj 0, .int inc, .int maxPos, (width.map V.int).getD .none, .int 1) e0)) = some (enc v) := by
  obtain ⟨H, h1, h2, _⟩ := h env e0 0 inc maxPos width (.int 1) (by decide)
  rw [h1]; have : H 0 a = some v := h2 a v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; rcases m with m | m <;> simp [m])
  simp [left, this]
/-- COLUMNS is not looked at; the two columns at the end are not left free; the help begins at `maxPos` always; a COLUMNS that is no number is an exception. -/
theorem init_wrong : ¬InitLaw (fun env => helpInit (We none)) ∧ ¬InitLaw (fun env a => helpInit (We env) (match a with | (k, i, m, .none, s) => (k, i, m, .int (columns env), s) | a => a)) ∧
    ¬InitLaw (fun env a => do helpInit (We env) a; (We env).setattr "help_position" a.1 a.2.2.1) ∧ ¬InitLaw (fun env a => do match env with | some t => (if PyLean.CoreLibs.HttpMod.intOfStr t = none then raise (bad "ValueError" t) else pure ()) | none => pure (); helpInit (We env) a) :=
  ⟨fun h => no init_at h (some (cs "50")) 2 24 none "width" _ (.head _), fun h => no init_at h none 2 24 none "width" _ (.head _), fun h => no init_at h none 2 24 (some 40) "help_position" _ (.tail _ (.head _)), fun h => no init_at h (some (cs "x")) 2 24 none "width" _ (.head _)⟩

def cod (r : Except V V) : List Nat := match r with | .ok v => 0 :: enc v | .error e => 1 :: enc e
def isOk (r : Except V V) : Bool := match r with | .ok _ => true | .error _ => false
theorem counts_ok {b : Nat} {ds : T} {r : Except V V} (h : Counts b ds r) (h1 : ds ≠ []) (h2 : AllDigits b ds) : cod r = 0 :: enc (.int (posVal b ds)) := by unfold Counts at h; rw [if_pos ⟨h1, h2⟩] at h; rw [h]; rfl
theorem counts_bad {b : Nat} {ds : T} {r : Except V V} (h : Counts b ds r) (h1 : ¬AllDigits b ds) : isOk r = false := by unfold Counts at h; rw [if_neg fun x => h1 x.2] at h; obtain ⟨l, h⟩ := h; rw [h]; rfl
/-- A `0` in front means nothing; upper case is not seen; `0b` alone is an error; a text that is no number is zero. -/
theorem num_wrong : ¬NumLaw (fun a => match a.1 with | .str (48 :: 49 :: t) => Wn.call "_(_, _)" [a.2, .str (49 :: t), .int 10] | _ => parseNum Wn a) ∧
    ¬NumLaw (fun a => match a.1 with | .str (48 :: 88 :: t) => Wn.call "_(_, _)" [a.2, a.1, .int 10] | _ => parseNum Wn a) ∧ ¬NumLaw (fun a => match a.1 with | .str [48, 98] => raise (bad "ValueError" []) | _ => parseNum Wn a) ∧
    ¬NumLaw (fun a => tryX (parseNum Wn a) fun _ => some (pure (.int 0))) :=
  ⟨fun h => no counts_ok ((h e0 (cs "10") (by unfold Alnum; decide)).2.2.2.1 (by intro c l e; cases e; decide)) (by decide) (by decide), fun h => no counts_ok ((h e0 (cs "1f") (by unfold Alnum; decide)).1 88 (.inr rfl)) (by decide) (by decide),
    fun h => no congrArg cod ((h e0 [] (by simp)).2.1 98 (.inl rfl)).1,
    fun h => no counts_bad ((h e0 (cs "1z") (by unfold Alnum; decide)).2.2.2.2 (by decide) (by decide)) (by decide)⟩

def lists : St := stOf [(0, "_short_opts", .obj 1), (0, "_long_opts", .obj 2), (1, "[]", .lst [.str (cs "-z")]), (2, "[]", .lst [])]
theorem set_at {f : Nat → F2} (h : SetOptLaw f) : left 1 "[]" (see (f 9 (.obj 0, .lst ([cs "-x", cs "--ab", cs "-y"].map .str)) lists)) = some (enc (.lst [.str (cs "-z"), .str (cs "-x"), .str (cs "-y")])) ∧ left 2 "[]" (see (f 9 (.obj 0, .lst ([cs "-x", cs "--ab", cs "-y"].map .str)) lists)) = some (enc (.lst [.str (cs "--ab")])) := by
  obtain ⟨H, h1, h2, h3, _⟩ := (h lists 0 1 2 9 _ _ [cs "-x", cs "--ab", cs "-y"] (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl).1 (by
    intro t m; simp at m; rcases m with rfl | rfl | rfl; exact .inl ⟨120, by decide, rfl⟩; exact .inr ⟨97, [98], by decide, rfl⟩; exact .inl ⟨121, by decide, rfl⟩)
  rw [h1]; exact ⟨(congrArg (Option.map enc) h2).trans (by decide +kernel), (congrArg (Option.map enc) h3).trans (by decide +kernel)⟩
theorem set_bad {f : Nat → F2} (h : SetOptLaw f) : errOf (see (f 9 (.obj 0, .lst ([cs "---"].map .str)) lists)) = some (enc (.exc "OptionError" [.str (badText (cs "---")), .obj 0])) := by
  obtain ⟨H, h1, _⟩ := (h lists 0 1 2 9 _ _ [cs "---"] (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl).2 [] (cs "---") [] rfl (by simp) (by
    rintro (⟨c, h, e⟩ | ⟨c, r, h, e⟩); simp [cs] at e; simp [cs] at e; exact h e.1.symm)
  rw [h1]; rfl
/-- All in the first list; the order turned round; a bad text is left out; only the first is stored. -/
theorem set_wrong : ¬SetOptLaw (fun n (k, o) => over Wo n o () fun _ x => do do_ Wo "_.append(_)" [← Wo.attr "_short_opts" k, x]) ∧ ¬SetOptLaw (fun n (k, o) => setOptStrings Wo n (k, match o with | .lst l => .lst l.reverse | o => o)) ∧
    ¬SetOptLaw (fun n (k, o) => over Wo n o () fun _ x => tryX (setOptString Wo k x) fun _ => some (pure ())) ∧ ¬SetOptLaw (fun n (k, o) => setOptStrings Wo n (k, match o with | .lst l => .lst (l.take 1) | o => o)) :=
  ⟨fun h => no (set_at h).1, fun h => no (set_at h).1, fun h => no set_bad h, fun h => no (set_at h).1⟩

def shown (type : Option T) (m : V) (first : Bool) : St := stOf [(1, "_short_opts", .lst [.str (cs "-x")]), (1, "_long_opts", .lst [.str (cs "--ab")]), (1, "type", (type.map V.str).getD .none), (1, "metavar", m), (1, "dest", .str (cs "ab")),
  (0, "_short_opt_fmt", .str (cs "%s %s")), (0, "_long_opt_fmt", .str (cs "%s=%s")), (0, "short_first", .bool first)]
theorem strings_at {f : Nat → G2} (h : StringsLaw f) (type meta_ : Option T) (first : Bool) : gave (see (f 9 (.obj 0, .obj 1) (shown type ((meta_.map V.str).getD .none) first))) = gave (see (optionStrings Ws 9 (.obj 0, .obj 1) (shown type ((meta_.map V.str).getD .none) first))) := by
  have a := fun {f} (h : StringsLaw f) => h (shown type ((meta_.map V.str).getD .none) first) 0 1 9 [cs "-x"] [cs "--ab"] type meta_ (cs "ab") (cs " ") (cs "=") first (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  rw [a h, a stringsReal_proven]
/-- The dest as it is; the long ones first always; the metavar though the option takes no value; without the space behind the comma -/
theorem strings_wrong : ¬StringsLaw (fun n (k, o) => do let m ← Ws.attr "metavar" o; let d ← Ws.attr "dest" o; Ws.setattr "metavar" o (if (← Ws.truth m) = true then m else d); let r ← optionStrings Ws n (k, o); Ws.setattr "metavar" o m; return r) ∧
    ¬StringsLaw (fun n (k, o) => do Ws.setattr "short_first" k (.bool false); optionStrings Ws n (k, o)) ∧ ¬StringsLaw (fun n (k, o) => do Ws.setattr "type" o (.str (cs "int")); optionStrings Ws n (k, o)) ∧
    ¬StringsLaw (fun n a => do match ← optionStrings Ws n a with | .str t => return .str (replaceT (cs ", ") (cs ",") 99 t) | v => return v) :=
  ⟨fun h => no (strings_at h (some (cs "int")) none true), fun h => no (strings_at h none none true), fun h => no (strings_at h none none true), fun h => no (strings_at h none none true)⟩

def helped (p : Nat) (help : V) : St := stOf [(0, "option_strings", .obj 2), (2, "[]", .dct [(.obj 1, .str (cs "-x A"))]), (0, "help_position", .int p), (0, "current_indent", .int 2), (0, "help_width", .int 11), (1, "help", help), (0, "parser", .none)]
theorem option_at {f : Nat → G2} (h : OptionLaw f) (p : Nat) : gave (see (f 9 (.obj 0, .obj 1) (helped p (.str (cs "aaaa bbbb cccc"))))) = 0 :: enc (.str (if 8 ≤ p then cs "  -x A" ++ spaces (p - 6) ++ cs "aaaa bbbb\n" ++ spaces p ++ cs "cccc\n" else cs "  -x A\n" ++ spaces p ++ cs "aaaa bbbb\n" ++ spaces p ++ cs "cccc\n")) := by
  have hw : wrapM { width := 11 } (cs "aaaa bbbb cccc") = .ok [cs "aaaa bbbb", cs "cccc"] := by decide +kernel
  rw [(h (helped p (.str (cs "aaaa bbbb cccc"))) 0 1 2 9 p 2 11 (cs "-x A") _ (some (cs "aaaa bbbb cccc")) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl).2 (by decide) (cs "aaaa bbbb cccc") rfl _ hw (by decide)]
  by_cases c : 8 ≤ p
  · simp only [if_pos c]; rw [if_pos (by simp [cs]; omega)]; simp only [gave, column]; rw [show p - 2 - (cs "-x A").length = p - 6 by simp [cs]; omega]; simp [cs, spaces]
  · simp only [if_neg c]; rw [if_neg (by simp [cs]; omega)]; simp [gave, column, cs, spaces]
/-- The help always on its own line; the further lines at the margin; only the first line of the help; one column before `p` -/
theorem option_wrong : ¬OptionLaw (fun n (k, o) => do match ← formatOption Wf n (k, o) with | .str t => return .str (t.take 6 ++ [10] ++ t.drop 6) | v => return v) ∧ ¬OptionLaw (fun n a => do match ← formatOption Wf n a with | .str t => return .str (replaceT (10 :: spaces 9) [10] 99 t) | v => return v) ∧
    ¬OptionLaw (fun n a => do match ← formatOption Wf n a with | .str t => return .str (t.takeWhile (· ≠ 10) ++ [10]) | v => return v) ∧ ¬OptionLaw (fun n (k, o) => do Wf.setattr "help_position" k (← Wf.call "_ - _" [← Wf.attr "help_position" k, .int 1]); formatOption Wf n (k, o)) :=
  ⟨fun h => no option_at h 9, fun h => no option_at h 9, fun h => no option_at h 9, fun h => no option_at h 9⟩
end PyLean.TextLibs.Rt
