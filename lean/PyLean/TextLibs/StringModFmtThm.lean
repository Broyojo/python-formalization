import PyLean.TextLibs.StringModFmt
import PyLean.TextLibs.StringModLines

/-!
Row theorems for `string.Formatter`, `Lib/string/__init__.py:206-323`. Every method is stated for
an arbitrary `self` (any subclass, every method overridable) and arbitrary fallible builtins.
-/

namespace PyLean.TextLibs.StringMod

open PyLean
open PyLean.UnicodeObj (markupNext parserItem fieldInteger fieldIntegerLoop fieldNameNext isFieldStop
  toDecimalDigit formatterParser)

/-! ## The first part of a field name, in primitive terms -/

/-- The part of a field name before the first `.` or `[`. -/
def firstText (fn : Str) : Str := fn.takeWhile (fun c => !(c == 91 || c == 46))

/-- The leading Unicode decimal digits (`Py_UNICODE_TODECIMAL` at least 0). -/
def decPrefix (f : Str) : Str := f.takeWhile (fun c => decide (toDecimalDigit c ≥ 0))

/-- The decimal value of digits. -/
def decValue (acc : Int) (ds : Str) : Int := ds.foldl (fun a c => a * 10 + toDecimalDigit c) acc

/-- What `_string.formatter_field_name_split(name)[0]` is: `''` for an empty first part; else, when
the leading decimal digits are worth more than `PY_SSIZE_T_MAX`, `ValueError('Too many decimal
digits in format string')` (also when other characters follow them); else an int when the whole
first part is decimal digits; else the first part as a str. -/
def firstKey (fn : Str) : Py FKey :=
  let f := firstText fn
  if f = [] then .ok (.str [])
  else if decValue 0 (decPrefix f) > ssizeMax then
    .error (.valueError "Too many decimal digits in format string")
  else if (decPrefix f).length = f.length then .ok (.int (decValue 0 f))
  else .ok (.str f)

theorem decValue_ge : ∀ (l : Str) (a : Int), (∀ c ∈ l, toDecimalDigit c ≥ 0) → 0 ≤ a →
    a ≤ decValue a l
  | [], a, _, _ => by simp [decValue]
  | c :: l, a, h, ha => by
    have hc := h c (by simp)
    have := decValue_ge l (a * 10 + toDecimalDigit c) (fun x hx => h x (by simp [hx])) (by omega)
    simp only [decValue, List.foldl_cons] at this ⊢
    omega

theorem decPrefix_digits (l : Str) : ∀ c ∈ decPrefix l, toDecimalDigit c ≥ 0 := by
  intro c hc
  have := mem_takeWhile_p hc
  simpa using this

theorem loop_spec : ∀ (l : Str) (acc : Int), 0 ≤ acc → acc ≤ ssizeMax →
    fieldIntegerLoop l acc =
      if decValue acc (decPrefix l) > ssizeMax then
        .error (.valueError "Too many decimal digits in format string")
      else if (decPrefix l).length = l.length then .ok (some (decValue acc (decPrefix l)).toNat)
      else .ok none
  | [], acc, h0, h1 => by
    simp [fieldIntegerLoop, decPrefix, decValue]; omega
  | c :: cs, acc, h0, h1 => by
    by_cases hd : toDecimalDigit c < 0
    · have hp : decPrefix (c :: cs) = [] := by simp [decPrefix, List.takeWhile_cons]; omega
      rw [hp]
      simp [fieldIntegerLoop, hd, decValue]
      omega
    · have hp : decPrefix (c :: cs) = c :: decPrefix cs := by
        simp [decPrefix, List.takeWhile_cons]; omega
      rw [hp]
      have hv : decValue acc (c :: decPrefix cs) = decValue (acc * 10 + toDecimalDigit c) (decPrefix cs) := rfl
      rw [hv]
      simp only [fieldIntegerLoop, hd, ↓reduceIte]
      by_cases ho : acc > (ssizeMax - toDecimalDigit c) / 10
      · have hbig : acc * 10 + toDecimalDigit c > ssizeMax := by omega
        have := decValue_ge (decPrefix cs) (acc * 10 + toDecimalDigit c) (decPrefix_digits cs) (by omega)
        rw [if_pos ho, if_pos (by omega)]
      · rw [if_neg ho, loop_spec cs (acc * 10 + toDecimalDigit c) (by omega) (by omega)]
        simp only [List.length_cons, Nat.add_right_cancel_iff]

theorem fnsFirst_spec (fn : Str) : fnsFirst fn = firstKey fn := by
  have hft : fn.takeWhile (fun c => !isFieldStop c) = firstText fn := rfl
  unfold fnsFirst firstKey
  rw [hft]
  by_cases he : firstText fn = []
  · rw [he]; simp [fieldInteger, bind, Except.bind]
  · have hne : (firstText fn).isEmpty = false := by
      cases h : firstText fn with
      | nil => exact absurd h he
      | cons _ _ => rfl
    simp only [fieldInteger, hne, Bool.false_eq_true, ↓reduceIte, he]
    rw [loop_spec _ 0 (by omega) (by decide)]
    by_cases ho : decValue 0 (decPrefix (firstText fn)) > ssizeMax
    · simp [ho, bind, Except.bind]
    · simp only [ho, ↓reduceIte]
      by_cases hl : (decPrefix (firstText fn)).length = (firstText fn).length
      · have hfull : decPrefix (firstText fn) = firstText fn := by
          have := List.takeWhile_prefix (p := fun c => decide (toDecimalDigit c ≥ 0)) (l := firstText fn)
          exact this.eq_of_length hl
        have hnn : 0 ≤ decValue 0 (firstText fn) := by
          have := decValue_ge (decPrefix (firstText fn)) 0 (decPrefix_digits _) (Int.le_refl 0)
          rw [hfull] at this; exact this
        simp only [hl, ↓reduceIte, bind, Except.bind, hfull]
        congr 2
        exact Int.toNat_of_nonneg hnn
      · simp [hl, bind, Except.bind]

/-! ## `get_value` -/

/-- `Formatter.get_value(key, args, kwargs)` for every key, args and kwargs: an int key indexes
`args`, a str key indexes `kwargs`, through the objects' own `__getitem__` (its exception, e.g.
`IndexError('tuple index out of range')` or `KeyError(key)`, propagates). -/
def GetValueSpec : Prop :=
  ∀ {O : Type} (B : FB O) (args kwargs : O),
    (∀ i : Int, fGetValue B (.int i) args kwargs = B.getitem args (.int i)) ∧
    (∀ s : Str, fGetValue B (.str s) args kwargs = B.getitem kwargs (.str s))

theorem getValueSpec_proven : GetValueSpec := fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## `convert_field` -/

/-- `Formatter.convert_field(value, conversion)` for every value and conversion: None returns the
value itself; `'s'`, `'r'`, `'a'` return the `str` of `str(value)`, `repr(value)`, `ascii(value)`
(their exception propagates); any other str (empty, longer, any other character) raises
`ValueError('Unknown conversion specifier ' + conversion)` with the text as it is. -/
def ConvertFieldSpec : Prop :=
  ∀ {O : Type} (B : FB O) (v : O),
    fConvertField B v none = .ok v ∧
    fConvertField B v (some (L "s")) = (B.str v).map B.ofStr ∧
    fConvertField B v (some (L "r")) = (B.repr v).map B.ofStr ∧
    fConvertField B v (some (L "a")) = (B.ascii v).map B.ofStr ∧
    ∀ c : Str, c ≠ L "s" → c ≠ L "r" → c ≠ L "a" →
      fConvertField B v (some c) =
        .error (.valueError ("Unknown conversion specifier " ++ UnicodeObj.toLeanString c))

theorem convertFieldSpec_proven : ConvertFieldSpec := by
  intro O B v
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [fConvertField, L, Functor.map]
  · simp [fConvertField, L, Functor.map]
  · simp [fConvertField, L, Functor.map]
  · intro c h1 h2 h3
    have h1' : c ≠ [115] := fun h => h1 (h.trans (by decide))
    have h2' : c ≠ [114] := fun h => h2 (h.trans (by decide))
    have h3' : c ≠ [97] := fun h => h3 (h.trans (by decide))
    simp [fConvertField, h1', h2', h3']

/-! ## `get_field` -/

/-- `Formatter.get_field(field_name, args, kwargs)` for every name and every `self`: the first part
is `firstKey` (its `ValueError` comes first, before any call); `self.get_value(first, args,
kwargs)` is called once (its exception propagates); then the rest of the name (from the first `.`
or `[`) is walked by the field-name iterator of `_string` (`fieldNameNext`, unicode_format.h:
274-311), each step followed at once by `getattr(obj, name)` or `obj[key]` (an int key for a
decimal index, else the str), the first exception of a step or a call ending it; the result is
the object and the first part. -/
def GetFieldSpec : Prop :=
  ∀ {O : Type} (B : FB O) (self : FSelf O) (fn : Str) (args kwargs : O),
    fGetField B self fn args kwargs =
      match firstKey fn with
      | .error e => .error e
      | .ok first =>
        match self.getValue first args kwargs with
        | .error e => .error e
        | .ok obj =>
          (fun o => (o, first)) <$>
            walkRest B ((fn.dropWhile (fun c => !(c == 91 || c == 46))).length + 1) obj
              (fn.dropWhile (fun c => !(c == 91 || c == 46)))

theorem getFieldSpec_proven : GetFieldSpec := by
  intro O B self fn args kwargs
  unfold fGetField
  rw [fnsFirst_spec]
  cases firstKey fn with
  | error e => rfl
  | ok first =>
    dsimp only
    have hr : fnsRest fn = fn.dropWhile (fun c => !(c == 91 || c == 46)) := rfl
    rw [hr]
    show (self.getValue first args kwargs >>= _) = _
    cases self.getValue first args kwargs with
    | error e => rfl
    | ok obj =>
      dsimp only
      show (walkRest B _ obj _ >>= _) = _
      cases walkRest B ((fn.dropWhile (fun c => !(c == 91 || c == 46))).length + 1) obj
        (fn.dropWhile (fun c => !(c == 91 || c == 46))) <;> rfl

/-! ## `_vformat` -/

def FKey.isInt : FKey → Bool
  | .int _ => true
  | .str _ => false

/-- The numbering of `_vformat`, `Lib/string/__init__.py:236-251`, in primitive terms: an empty
first part raises after a manual field (`auto_arg_index is False`), else gets `str(index)` as its
prefix and the index goes up by one; an int first part raises when the index is a true int (an
automatic field came before), else turns numbering off; any other first part changes nothing. -/
def renumberSpec (first : FKey) (fn : Str) (ai : AutoIdx) : Py (Str × AutoIdx) :=
  if first = .str [] then
    match ai with
    | .off =>
      .error (.valueError "cannot switch from manual field specification to automatic field numbering")
    | .idx n => .ok ((toString n).toList.map Char.toNat ++ fn, .idx (n + 1))
  else if first.isInt then
    if ai ≠ AutoIdx.off ∧ ai ≠ AutoIdx.idx 0 then
      .error (.valueError "cannot switch from automatic field numbering to manual field specification")
    else .ok (fn, .off)
  else .ok (fn, ai)

theorem renumber_spec (first : FKey) (fn : Str) (ai : AutoIdx) :
    renumber first fn ai = renumberSpec first fn ai := by
  unfold renumber renumberSpec
  cases first with
  | str s =>
    cases s with
    | nil => cases ai <;> simp [decStr, errManualToAuto]
    | cons c cs => simp [FKey.isInt]
  | int i =>
    cases ai with
    | idx n => cases n <;> simp [FKey.isInt, errAutoToManual]
    | off => simp [FKey.isInt]

/-- `Formatter._vformat(format_string, args, kwargs, used_args, recursion_depth, auto_arg_index)`
for every `self` and every input, step by step. Below depth 0 it raises
`ValueError('Max string recursion exceeded')` without calling `self.parse`. Otherwise
`self.parse(format_string)` is called once (its exception propagates) and its items are consumed
in order:
* an item without a field appends its literal text and goes on;
* an item with a field appends its literal text, then: the first part of the field name
  (`firstKey`, its `ValueError` first); the numbering (an empty first part takes
  `str(auto_arg_index)` as its prefix and increments it, or raises after a manual field; an int
  first part raises after an automatic field, else turns numbering off); `self.get_field` on the
  (renumbered) name; the key it returns added to `used_args` (a set: kept if present);
  `self.convert_field(obj, conversion)`; `self._vformat` on the format spec (None stays None)
  with depth one less and the current `auto_arg_index`, its `auto_arg_index` and `used_args`
  carried on; `self.format_field(obj, spec)` appended; each exception propagating at once;
* after the last item, the exception that ended the iteration, if any, is raised; else the
  result is the concatenation of the pieces, with the final `auto_arg_index` and `used_args`. -/
def VformatIExact : Prop :=
  ∀ {O : Type} (self : FSelf O) (args kwargs : O) (depth : Int),
    (∀ fs used ai, depth < 0 →
      fVformatI self fs args kwargs used depth ai = .error (.valueError "Max string recursion exceeded")) ∧
    (∀ fs used ai, ¬ depth < 0 →
      fVformatI self fs args kwargs used depth ai =
        match self.parse fs with
        | .error e => .error e
        | .ok run => vfLoop self args kwargs depth run.items run.stop [] ai used) ∧
    (∀ res ai used, vfLoop self args kwargs depth [] none res ai used = .ok (res.flatten, ai, used)) ∧
    (∀ e res ai used, vfLoop self args kwargs depth [] (some e) res ai used = .error e) ∧
    (∀ lit sp cv rest stop res ai used,
      vfLoop self args kwargs depth ((lit, none, sp, cv) :: rest) stop res ai used =
        vfLoop self args kwargs depth rest stop (if lit ≠ [] then res ++ [lit] else res) ai used) ∧
    (∀ lit fn sp cv rest stop res ai used,
      vfLoop self args kwargs depth ((lit, some fn, sp, cv) :: rest) stop res ai used =
        let res := if lit ≠ [] then res ++ [lit] else res
        match firstKey fn with
        | .error e => .error e
        | .ok first =>
          match renumberSpec first fn ai with
          | .error e => .error e
          | .ok (fn', ai') =>
            match self.getField fn' args kwargs with
            | .error e => .error e
            | .ok (obj, key) =>
              let used' := if key ∈ used then used else used ++ [key]
              match self.convertField obj cv with
              | .error e => .error e
              | .ok obj' =>
                match self.vformatI (sp.elim FS.none FS.str)
                    args kwargs used' (depth - 1) ai' with
                | .error e => .error e
                | .ok (spec, ai'', used'') =>
                  match self.formatField obj' spec with
                  | .error e => .error e
                  | .ok text => vfLoop self args kwargs depth rest stop (res ++ [text]) ai'' used'')

theorem vformatIExact_proven : VformatIExact := by
  intro O self args kwargs depth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fs used ai h; simp [fVformatI, h]
  · intro fs used ai h
    simp only [fVformatI, h, ↓reduceIte, bind, Except.bind]
    cases self.parse fs <;> rfl
  · intro res ai used; rfl
  · intro e res ai used; rfl
  · intro lit sp cv rest stop res ai used; rfl
  · intro lit fn sp cv rest stop res ai used
    have hfs : FS.ofOpt sp = sp.elim FS.none FS.str := by
      cases sp <;> rfl
    show (fnsFirst fn >>= _) = _
    rw [fnsFirst_spec]
    rcases firstKey fn with e | first
    · rfl
    · dsimp only
      show (renumber first fn ai >>= _) = _
      rw [renumber_spec]
      rcases renumberSpec first fn ai with e | ⟨fn', ai'⟩
      · rfl
      · dsimp only
        show (self.getField fn' args kwargs >>= _) = _
        rcases self.getField fn' args kwargs with e | ⟨obj, key⟩
        · rfl
        · dsimp only
          show (self.convertField obj cv >>= _) = _
          rcases self.convertField obj cv with e | obj'
          · rfl
          · dsimp only
            have hadd : addKey used key = (if key ∈ used then used else used ++ [key]) := rfl
            show (self.vformatI (FS.ofOpt sp) args kwargs (addKey used key) (depth - 1) ai' >>= _) = _
            rw [hfs, hadd]
            rcases self.vformatI (sp.elim FS.none FS.str) args kwargs
              (if key ∈ used then used else used ++ [key]) (depth - 1) ai' with e | ⟨spec, ai'', used''⟩
            · rfl
            · dsimp only
              show (self.formatField obj' spec >>= _) = _
              rcases self.formatField obj' spec with e | text <;> rfl

/-! ## `vformat` -/

/-- `Formatter.vformat(format_string, args, kwargs)` for every `self` and input: one call of
`self._vformat(format_string, args, kwargs, used_args, 2)` with a new empty set and
`auto_arg_index` 0 (its exception propagates); then one call of `self.check_unused_args` with the
set as `_vformat` left it, and the same args and kwargs (its exception propagates, its value is
dropped); the result is the text `_vformat` returned. -/
def VformatExact : Prop :=
  ∀ {O : Type} (self : FSelf O) (fs : FS) (args kwargs : O),
    fVformat self fs args kwargs =
      match self.vformatI fs args kwargs [] 2 (.idx 0) with
      | .error e => .error e
      | .ok (result, _, used) =>
        match self.checkUnused used args kwargs with
        | .error e => .error e
        | .ok () => .ok result

theorem vformatExact_proven : VformatExact := by
  intro O self fs args kwargs
  show (self.vformatI fs args kwargs [] 2 (.idx 0) >>= _) = _
  rcases self.vformatI fs args kwargs [] 2 (.idx 0) with e | ⟨result, ai, used⟩
  · rfl
  · dsimp only
    show (self.checkUnused used args kwargs >>= _) = _
    rcases self.checkUnused used args kwargs with e | ⟨⟩ <;> rfl

/-! ## `parse` -/

theorem parserRun_eager : ∀ (fuel : Nat) (s : Str) (acc : List Item),
    formatterParser fuel s acc =
      match (parserRun fuel s).stop with
      | none => .ok (acc ++ (parserRun fuel s).items)
      | some e => .error e
  | 0, _, _ => rfl
  | fuel + 1, s, acc => by
    simp only [formatterParser, parserRun, bind, Except.bind]
    rcases markupNext s with e | _ | ⟨lit, field, rest⟩
    · rfl
    · simp
    · simp only
      rw [parserRun_eager fuel rest]
      simp

theorem parserRun_shape : ∀ (fuel : Nat) (s : Str), ∀ it ∈ (parserRun fuel s).items,
    (it.2.1 = none ∧ it.2.2.1 = none ∧ it.2.2.2 = none) ∨
    (it.2.1.isSome ∧ it.2.2.1.isSome ∧ ∀ c ∈ it.2.2.2, c.length = 1)
  | 0, _ => by simp [parserRun]
  | fuel + 1, s => by
    intro it hit
    simp only [parserRun] at hit
    rcases hm : markupNext s with e | _ | ⟨lit, field, rest⟩ <;> rw [hm] at hit
    · simp at hit
    · simp at hit
    · simp only [List.mem_cons] at hit
      rcases hit with rfl | hit
      · cases field with
        | none => left; simp [parserItem]
        | some f =>
          right
          refine ⟨by simp [parserItem], by simp [parserItem], ?_⟩
          intro c hc
          simp only [parserItem] at hc
          split at hc
          · simp at hc
          · simp at hc; subst hc; rfl
      · exact parserRun_shape fuel rest it hit

/-- `Formatter.parse(format_string)`: `_string.formatter_parser`, which refuses anything but a str
(`TypeError('expected str, got NoneType')` and the like). For a str it returns an iterator whose
items, followed by the exception that stops it (if any), are exactly what the whole parse
(`formatterParser`, unicode_format.h:1103-1123, as `list()` gives it) returns: its list when
it succeeds, its exception when it fails, the items before the error being yielded first. Every
item has the documented shape: `(literal, None, None, None)`, or a field name and a format spec
(both str) with a conversion that is None or one character. -/
def ParseSpec : Prop :=
  fParse .none = .error (.typeError "expected str, got NoneType") ∧
  (∀ tp : String, fParse (.other tp) = .error (.typeError s!"expected str, got {tp}")) ∧
  ∀ s : Str, ∃ run : PRun, fParse (.str s) = .ok run ∧
    formatterParser (s.length + 1) s [] =
      (match run.stop with | none => .ok run.items | some e => .error e) ∧
    ∀ it ∈ run.items, (it.2.1 = none ∧ it.2.2.1 = none ∧ it.2.2.2 = none) ∨
      (it.2.1.isSome ∧ it.2.2.1.isSome ∧ ∀ c ∈ it.2.2.2, c.length = 1)

theorem parseSpec_proven : ParseSpec := by
  refine ⟨rfl, fun _ => rfl, fun s => ⟨_, rfl, ?_, parserRun_shape _ s⟩⟩
  rw [parserRun_eager]
  simp

/-! ## Instances, each run on 3.15.2 -/

/-- `_string.formatter_field_name_split(n)[0]` on 3.15.2: `'0.real'` → 0, `'٣'` → 3,
`'a[0]'` → `'a'`, `''` → `''`, `'1a'` → `'1a'`, `'9'*19` → `ValueError('Too many decimal digits in
format string')`, and so does `'9'*19 + 'a'`. -/
theorem firstKey_instances :
    firstKey (L "0.real") = .ok (.int 0) ∧
    firstKey [0x663] = .ok (.int 3) ∧
    firstKey (L "a[0]") = .ok (.str (L "a")) ∧
    firstKey [] = .ok (.str []) ∧
    firstKey (L "1a") = .ok (.str (L "1a")) ∧
    firstKey (List.replicate 19 57) = .error (.valueError "Too many decimal digits in format string") ∧
    firstKey (List.replicate 19 57 ++ L "a") =
      .error (.valueError "Too many decimal digits in format string") := by
  decide +kernel

end PyLean.TextLibs.StringMod
