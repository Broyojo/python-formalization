import PyLean.TextLibs.StringModTplThm

/-!
The `string.Template` methods for every class state: any `delimiter`, `idpattern`,
`braceidpattern`, `flags` and `pattern` (`TCls`), the compiled pattern being whatever
`_compile_pattern` left in the class (`.compiled p`, the state `__init_subclass__` leaves after
class creation, `InitSubclassSpec`), seen through the matches it finds (`scanOf p`). Each match
answers `group(name)` for the four names, an exception (`IndexError('no such group')` when the
pattern has no such group) being a possible answer, so a pattern lacking a group or with an
extra one is covered. The default-class reading (`SubstituteDefault` and the like, over the
documented `$`-syntax) stays as an additional instance.
-/

namespace PyLean.TextLibs.StringMod

open PyLean

/-! ## `pattern.sub` in closed form -/

/-- The text `pattern.sub(repl, s)` builds from the matches `ms` of `s` (in order) and their
replacements `rs`: before each match, the text from the end of the previous match (from `pos`
for the first) to its start, then its replacement; after the last, the rest of `s`. -/
def subText (s : Str) (pos : Nat) (ms : List TMatch) (rs : List Str) : Str :=
  (List.zipWith (fun (q : Nat × TMatch) r => (s.drop q.1).take (q.2.start - q.1) ++ r)
    ((pos :: ms.map TMatch.stop).zip ms) rs).flatten ++
  s.drop ((pos :: ms.map TMatch.stop).getLast (by simp))

theorem subWith_mapM (s : Str) (f : TMatch → Py Str) : ∀ (ms : List TMatch) (pos : Nat),
    subWith s f pos ms = (match ms.mapM f with
      | .error e => .error e
      | .ok rs => .ok (subText s pos ms rs))
  | [], pos => by simp [subWith, subText, List.mapM_nil, pure, Except.pure]
  | m :: ms, pos => by
    rw [List.mapM_cons]
    have ih := subWith_mapM s f ms m.stop
    show (f m >>= fun r => subWith s f m.stop ms >>= fun rest =>
      .ok ((s.drop pos).take (m.start - pos) ++ r ++ rest)) = _
    rw [ih]
    rcases f m with e | r
    · rfl
    · rcases ms.mapM f with e | rs
      · rfl
      · simp only [bind, Except.bind, pure, Except.pure, subText, List.map_cons, List.zip_cons_cons,
          List.zipWith_cons_cons, List.flatten_cons, List.getLast_cons_cons, List.append_assoc]

/-! ## `convert`, spelled out -/

/-- `convert` of `substitute`, `Lib/string/__init__.py:135-145`, over the match's answers:
`mo.group('named')` (its exception first); when that is a non-empty str it is the name, else
(`or`: None or '') `mo.group('braced')`; a name gives `str(mapping[name])` (the lookup's
exception, then `str()`'s); with no name, `mo.group('escaped')` not None gives `self.delimiter`;
else `mo.group('invalid')` not None calls `self._invalid(mo)` (`inv`), whose exception propagates
and whose return falls through to `ValueError('Unrecognized named group in pattern',
self.pattern)`, which is also raised when all four groups are None. -/
def subConvertSpec {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (inv : TMatch → Py Unit) (m : TMatch) : Py Str :=
  match m.named with
  | .error e => .error e
  | .ok nv =>
    match (match nv with
      | some (c :: cs) => .ok (some (c :: cs))
      | _ => m.braced : Py (Option Str)) with
    | .error e => .error e
    | .ok (some n) => get n >>= strV
    | .ok none =>
      match m.escaped with
      | .error e => .error e
      | .ok (some _) => .ok delim
      | .ok none =>
        match m.invalid with
        | .error e => .error e
        | .ok (some _) =>
          match inv m with
          | .error e => .error e
          | .ok () => .error unrecognized
        | .ok none => .error unrecognized

/-- `convert` of `safe_substitute`, `Lib/string/__init__.py:155-167`: as `subConvertSpec`, except
that a `KeyError` of the lookup or of `str()` gives `mo.group()` (the match's whole text; `keyOr`), an
invalid match gives `mo.group()` with no `_invalid` call, and other exceptions propagate. -/
def safeConvertSpec {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (m : TMatch) : Py Str :=
  match m.named with
  | .error e => .error e
  | .ok nv =>
    match (match nv with
      | some (c :: cs) => .ok (some (c :: cs))
      | _ => m.braced : Py (Option Str)) with
    | .error e => .error e
    | .ok (some n) => keyOr (get n >>= strV) m.whole
    | .ok none =>
      match m.escaped with
      | .error e => .error e
      | .ok (some _) => .ok delim
      | .ok none =>
        match m.invalid with
        | .error e => .error e
        | .ok (some _) => .ok m.whole
        | .ok none => .error unrecognized

theorem convertSubH_spec {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (inv : TMatch → Py Unit) (m : TMatch) :
    convertSubH strV get delim inv m = subConvertSpec strV get delim inv m := by
  unfold convertSubH subConvertSpec namedOrBraced
  rcases m.named with _ | _ | ⟨_ | ⟨_, _⟩⟩ <;> rcases m.braced with _ | _ | _ <;>
    rcases m.escaped with _ | _ | _ <;> rcases m.invalid with _ | _ | _ <;>
    rcases inv m with _ | _ <;> rfl

theorem convertSafe_spec {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (m : TMatch) : convertSafe strV get delim m = safeConvertSpec strV get delim m := by
  unfold convertSafe safeConvertSpec namedOrBraced
  rcases m.named with _ | _ | ⟨_ | ⟨_, _⟩⟩ <;> rcases m.braced with _ | _ | _ <;>
    rcases m.escaped with _ | _ | _ <;> rcases m.invalid with _ | _ | _ <;> rfl

/-! ## `substitute` and `safe_substitute` -/

/-- `Template.substitute(mapping, **kws)`, `Lib/string/__init__.py:128-146`, for every class
state (any `delimiter`, `idpattern`, `braceidpattern`, `flags`; the pattern `p` the class holds),
every scan of the compiled pattern, every `self._invalid`, mapping, keywords and template:
`self.pattern.sub(convert, self.template)` is the scan's exception for a template it refuses;
else `convert` (`subConvertSpec`, with the lookup of `LookupSpec` and the class's own
`delimiter`) is called on each match in order, the first exception propagating, and the result
is `subText`: the text between matches kept, each match replaced. -/
def SubstituteSpec : Prop :=
  ∀ (P V : Type) (cls : TCls P) (p : P) (scanOf : P → Pat) (strV : V → Py Str)
    (inv : Str → TMatch → Py Unit) (mapping : MapArg V) (kws : List (Str × V)) (t : TObj),
    cls.pattern = .compiled p →
    substituteH (scanOf p) strV cls.delimiter inv (tInit t) mapping kws =
      match (scanOf p).scan t with
      | .error e => .error e
      | .ok (s, ms) =>
        match ms.mapM (subConvertSpec strV (lookupOf mapping kws) cls.delimiter (inv s)) with
        | .error e => .error e
        | .ok rs => .ok (subText s 0 ms rs)

theorem substituteSpec_proven : SubstituteSpec := by
  intro P V cls p scanOf strV inv mapping kws t _
  show ((scanOf p).scan t >>= fun x => subWith x.1 _ 0 x.2) = _
  rcases (scanOf p).scan t with e | ⟨s, ms⟩
  · rfl
  · show subWith s (convertSubH strV (lookupOf mapping kws) cls.delimiter (inv s)) 0 ms = _
    rw [subWith_mapM]
    have : convertSubH strV (lookupOf mapping kws) cls.delimiter (inv s) =
        subConvertSpec strV (lookupOf mapping kws) cls.delimiter (inv s) :=
      funext (convertSubH_spec strV _ _ _)
    rw [this]

/-- `Template.safe_substitute(mapping, **kws)`, `Lib/string/__init__.py:148-168`, for every class
state, scan, mapping, keywords and template: as `SubstituteSpec` with `safeConvertSpec`. -/
def SafeSubstituteSpec : Prop :=
  ∀ (P V : Type) (cls : TCls P) (p : P) (scanOf : P → Pat) (strV : V → Py Str)
    (mapping : MapArg V) (kws : List (Str × V)) (t : TObj),
    cls.pattern = .compiled p →
    safeSubstitute (scanOf p) strV cls.delimiter (tInit t) mapping kws =
      match (scanOf p).scan t with
      | .error e => .error e
      | .ok (s, ms) =>
        match ms.mapM (safeConvertSpec strV (lookupOf mapping kws) cls.delimiter) with
        | .error e => .error e
        | .ok rs => .ok (subText s 0 ms rs)

theorem safeSubstituteSpec_proven : SafeSubstituteSpec := by
  intro P V cls p scanOf strV mapping kws t _
  show ((scanOf p).scan t >>= fun x => subWith x.1 _ 0 x.2) = _
  rcases (scanOf p).scan t with e | ⟨s, ms⟩
  · rfl
  · show subWith s (convertSafe strV (lookupOf mapping kws) cls.delimiter) 0 ms = _
    rw [subWith_mapM]
    have : convertSafe strV (lookupOf mapping kws) cls.delimiter =
        safeConvertSpec strV (lookupOf mapping kws) cls.delimiter :=
      funext (convertSafe_spec strV _ _)
    rw [this]

/-! ## `is_valid` and `get_identifiers` -/

/-- `Template.is_valid()`, `Lib/string/__init__.py:170-181`, for every class state, scan and
template: the scan's exception for a refused template; else the matches in order, each:
`mo.group('invalid')` (its exception propagates) not None returns False at once; else
`mo.group('named')`, `mo.group('braced')`, `mo.group('escaped')` in that order (`and` stops at the
first that is not None; each exception propagates), all three None raising
`ValueError('Unrecognized named group in pattern', self.pattern)`; True after the last match. -/
def IsValidSpec : Prop :=
  (∀ (P : Type) (cls : TCls P) (p : P) (scanOf : P → Pat) (t : TObj), cls.pattern = .compiled p →
    isValid (scanOf p) (tInit t) =
      match (scanOf p).scan t with
      | .error e => .error e
      | .ok (_, ms) => isValidLoop ms) ∧
  isValidLoop [] = .ok true ∧
  ∀ (m : TMatch) (ms : List TMatch), isValidLoop (m :: ms) =
    match m.invalid with
    | .error e => .error e
    | .ok (some _) => .ok false
    | .ok none =>
      match m.named with
      | .error e => .error e
      | .ok (some _) => isValidLoop ms
      | .ok none =>
        match m.braced with
        | .error e => .error e
        | .ok (some _) => isValidLoop ms
        | .ok none =>
          match m.escaped with
          | .error e => .error e
          | .ok (some _) => isValidLoop ms
          | .ok none => .error unrecognized

theorem isValidSpec_proven : IsValidSpec := by
  refine ⟨fun P cls p scanOf t _ => ?_, rfl, fun m ms => ?_⟩
  · show ((scanOf p).scan t >>= fun x => isValidLoop x.2) = _
    rcases (scanOf p).scan t with e | ⟨s, ms⟩ <;> rfl
  · rcases m with ⟨esc, nm, br, iv, a, b, c, d⟩
    rcases iv with _ | _ | _ <;> try rfl
    rcases nm with _ | _ | _ <;> try rfl
    rcases br with _ | _ | _ <;> try rfl
    rcases esc with _ | _ | _ <;> rfl

/-- `Template.get_identifiers()`, `Lib/string/__init__.py:183-197`, for every class state, scan and
template: the scan's exception for a refused template; else, from `ids = []`, the matches in order,
each: `named = mo.group('named') or mo.group('braced')` (a non-empty named group is kept, else the
braced group is asked; each exception propagates); a name not yet in `ids` is appended, a name
already there is skipped; with no name, `mo.group('invalid')` then `mo.group('escaped')` (each
exception propagating) both None raise `ValueError('Unrecognized named group in pattern',
self.pattern)`, else the match is skipped; `ids` after the last match. -/
def GetIdentifiersSpec : Prop :=
  (∀ (P : Type) (cls : TCls P) (p : P) (scanOf : P → Pat) (t : TObj), cls.pattern = .compiled p →
    getIdentifiers (scanOf p) (tInit t) =
      match (scanOf p).scan t with
      | .error e => .error e
      | .ok (_, ms) => getIdsLoop [] ms) ∧
  (∀ ids : List Str, getIdsLoop ids [] = .ok ids) ∧
  ∀ (ids : List Str) (m : TMatch) (ms : List TMatch), getIdsLoop ids (m :: ms) =
    match m.named with
    | .error e => .error e
    | .ok nv =>
      match (match nv with
        | some (c :: cs) => .ok (some (c :: cs))
        | _ => m.braced : Py (Option Str)) with
      | .error e => .error e
      | .ok (some n) => if n ∈ ids then getIdsLoop ids ms else getIdsLoop (ids ++ [n]) ms
      | .ok none =>
        match m.invalid with
        | .error e => .error e
        | .ok (some _) => getIdsLoop ids ms
        | .ok none =>
          match m.escaped with
          | .error e => .error e
          | .ok (some _) => getIdsLoop ids ms
          | .ok none => .error unrecognized

theorem getIdentifiersSpec_proven : GetIdentifiersSpec := by
  refine ⟨fun P cls p scanOf t _ => ?_, fun _ => rfl, fun ids m ms => ?_⟩
  · show ((scanOf p).scan t >>= fun x => getIdsLoop [] x.2) = _
    rcases (scanOf p).scan t with e | ⟨s, ms⟩ <;> rfl
  · rcases m with ⟨esc, nm, br, iv, a, b, c, d⟩
    have step : ∀ n : Str, (if n ∉ ids then getIdsLoop (ids ++ [n]) ms else getIdsLoop ids ms) =
        (if n ∈ ids then getIdsLoop ids ms else getIdsLoop (ids ++ [n]) ms) := by
      intro n; by_cases h : n ∈ ids <;> simp [h]
    rcases nm with e | _ | ⟨_ | ⟨x, xs⟩⟩
    · rfl
    · rcases br with _ | _ | w
      · rfl
      · rcases iv with _ | _ | _ <;> try rfl
        rcases esc with _ | _ | _ <;> rfl
      · exact step w
    · rcases br with _ | _ | w
      · rfl
      · rcases iv with _ | _ | _ <;> try rfl
        rcases esc with _ | _ | _ <;> rfl
      · exact step w
    · exact step (x :: xs)

/-! ## Instances, each run on 3.15.2 -/

/-- A match of the given span and group answers. -/
def mk (s e : Nat) (esc nm br iv : Option Str) (whole : Str) : TMatch :=
  { escaped := .ok esc, named := .ok nm, braced := .ok br, invalid := .ok iv, invStart := 0,
    whole := whole, start := s, stop := e }

/-- A pattern that finds the given matches in a str template. -/
def fixedPat (ms : List TMatch) : Pat where
  scan
    | .str s => .ok (s, ms)
    | _ => .error (.typeError "bad template")

/-- The class state of `class C(Template): delimiter = '%'` after creation. -/
def pctCls : TCls Unit :=
  { pattern := .compiled (), delimiter := L "%", idpattern := L "(?a:[_a-z][_a-z0-9]*)",
    braceidpattern := none, flags := some 2 }

/-- On 3.15.2: with `delimiter = '%'`, `Template('%%x%a').substitute(a='1')` is `'%x1'` and
`safe_substitute()` is `'%x%a'` (the delimiter is the class's, not `$`); with
`pattern = r'\$(?:(?P<escaped>\$)|(?P<named>[a-z]+)|\{(?P<braced>[a-z]*)\}|(?P<other>@)|(?P<invalid>))'`,
`'a$@b'` matches with all four groups None, so `substitute({})`, `safe_substitute({})`,
`is_valid()` and `get_identifiers()` all raise `ValueError('Unrecognized named group in
pattern', ...)`; with `idpattern = '[a-z]*'`, `'$1'` matches the named group as `''`, which `or`
drops for the (None) braced group, so `substitute({'': 'E'})` raises the same error (it would be
`'E1'` with `is not None`); a subclass whose `_invalid` returns lets `'$'` fall through to the same
error. -/
def TemplateClassInstances : Prop :=
    let pctMs := [mk 0 2 (some (L "%")) none none none (L "%%"), mk 3 5 none (some (L "a")) none none (L "%a")]
    let otherMs := [mk 1 3 none none none none (L "$@")]
    let emptyMs := [mk 0 1 none (some []) none none (L "$")]
    let invMs := [{ mk 0 1 none none none (some []) (L "$") with invStart := 1 }]
    substituteH (fixedPat pctMs) (fun x => .ok x) pctCls.delimiter (fun s m => .error (tInvalid s m))
      (tInit (.str (L "%%x%a"))) .sentinel [(L "a", L "1")] = .ok (L "%x1") ∧
    safeSubstitute (fixedPat pctMs) (fun x => .ok x) pctCls.delimiter
      (tInit (.str (L "%%x%a"))) .sentinel ([] : List (Str × Str)) = .ok (L "%x%a") ∧
    substitute (fixedPat otherMs) (fun x => .ok x) (L "$") (tInit (.str (L "a$@b")))
      (.given fun _ => .error (keyErr [])) ([] : List (Str × Str)) = .error unrecognized ∧
    safeSubstitute (fixedPat otherMs) (fun x => .ok x) (L "$") (tInit (.str (L "a$@b")))
      (.given fun _ => .error (keyErr [])) ([] : List (Str × Str)) = .error unrecognized ∧
    isValid (fixedPat otherMs) (tInit (.str (L "a$@b"))) = .error unrecognized ∧
    getIdentifiers (fixedPat otherMs) (tInit (.str (L "a$@b"))) = .error unrecognized ∧
    substitute (fixedPat emptyMs) (fun x => .ok x) (L "$") (tInit (.str (L "$1")))
      (.given fun k => if k = [] then .ok (L "E") else .error (keyErr k)) ([] : List (Str × Str)) =
      .error unrecognized ∧
    substituteH (fixedPat invMs) (fun x => .ok x) (L "$") (fun _ _ => .ok ())
      (tInit (.str (L "$"))) .sentinel ([] : List (Str × Str)) = .error unrecognized

theorem templateClassInstances_proven : TemplateClassInstances := by
  unfold TemplateClassInstances
  decide +kernel

/-! ## The rows -/

/-- `substitute` for every class state (`SubstituteSpec`), the default class against the
documented `$`-syntax (`SubstituteDefault`), and the runs of `TemplateClassInstances`. -/
def SubstituteExact : Prop := SubstituteSpec ∧ SubstituteDefault ∧ TemplateClassInstances

theorem substituteExact_proven : SubstituteExact :=
  ⟨substituteSpec_proven, substituteDefault_proven, templateClassInstances_proven⟩

/-- `safe_substitute` for every class state, the default class, and the runs. -/
def SafeSubstituteExact : Prop := SafeSubstituteSpec ∧ SafeSubstituteDefault ∧ TemplateClassInstances

theorem safeSubstituteExact_proven : SafeSubstituteExact :=
  ⟨safeSubstituteSpec_proven, safeSubstituteDefault_proven, templateClassInstances_proven⟩

/-- `is_valid` for every class state, the default class, and the runs. -/
def IsValidExact : Prop := IsValidSpec ∧ IsValidDefault ∧ TemplateClassInstances

theorem isValidExact_proven : IsValidExact :=
  ⟨isValidSpec_proven, isValidDefault_proven, templateClassInstances_proven⟩

/-- `get_identifiers` for every class state, the default class, and the runs. -/
def GetIdentifiersExact : Prop := GetIdentifiersSpec ∧ GetIdentifiersDefault ∧ TemplateClassInstances

theorem getIdentifiersExact_proven : GetIdentifiersExact :=
  ⟨getIdentifiersSpec_proven, getIdentifiersDefault_proven, templateClassInstances_proven⟩

end PyLean.TextLibs.StringMod
