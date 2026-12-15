import PyLean.TextLibs.ReCompilerTop

/-! Laws of `_hex_code`, `_code` and `compile`, `Lib/re/_compiler.py`, CPython 3.15.2. -/

namespace PyLean.TextLibs.Re.Compiler

open PyLean PyLean.TextLibs.Re

/-- Python's `|` on the values that occur: two non-negative `int`s, a negative one with a flag set,
two negative ones (run on 3.15.2: `5 | 2 == 7`, `-256 | 32 == -224`, `-256 | 256 == -256`,
`3 | -8 == -5`, `-6 | -3 == -1`, `-1 | 5 == -1`, `0 | 0 == 0`); and `flags & 128` (`128 & 128 == 128`,
`-128 & 128 == 128`, `-256 & 128 == 0`, `-129 & 128 == 0`, `(2**64 + 128) & 128 == 128`, `127 & 128 == 0`). -/
theorem intOr_debugBit_witness :
    intOr 5 2 = 7 ∧ intOr (-256) 32 = -224 ∧ intOr (-256) 256 = -256 ∧ intOr 3 (-8) = -5 ∧
    intOr (-6) (-3) = -1 ∧ intOr (-1) 5 = -1 ∧ intOr 0 0 = 0 ∧
    debugBit 128 = true ∧ debugBit (-128) = true ∧ debugBit (-256) = false ∧ debugBit (-129) = false ∧
    debugBit (2 ^ 64 + 128) = true ∧ debugBit 127 = false := by
  decide +kernel

/-- `|` of two non-negative `int`s is `Nat`'s `|||`. -/
theorem intOr_nat (a b : Nat) : intOr a b = ((a ||| b : Nat) : Int) := by
  simp [intOr]

/-- `_hex_code(code)`, `Lib/re/_compiler.py:605-606`: `[`, then for each word, in order and separated
by `, `, its sign (`-` for a negative word), `0x`, zeros up to 10 characters (`_sre.CODESIZE * 2 + 2`,
`CODESIZE` being 4) and its lowercase hexadecimal digits, then `]`. On 3.15.2,
`_hex_code([0, 255, 2**32-1, 2**40, -1, -255])` is
`'[0x00000000, 0x000000ff, 0xffffffff, 0x10000000000, -0x0000001, -0x00000ff]'` and
`_hex_code([])` is `'[]'`. -/
def HexCodeLaw : Prop :=
  CODESIZE * 2 + 2 = 10 ∧
  (∀ code : List Int, hexCode code = "[" ++ ", ".intercalate (code.map fun x =>
    (if x < 0 then "-" else "") ++ "0x" ++
      String.ofList (List.replicate (10 - ((if x < 0 then 1 else 0) + 2 + (Nat.toDigits 16 x.natAbs).length)) '0') ++
      String.ofList (Nat.toDigits 16 x.natAbs)) ++ "]") ∧
  hexCode [0, 255, 2 ^ 32 - 1, 2 ^ 40, -1, -255] =
    "[0x00000000, 0x000000ff, 0xffffffff, 0x10000000000, -0x0000001, -0x00000ff]" ∧
  hexCode [] = "[]"

theorem hexCodeLaw_proven : HexCodeLaw := by
  refine ⟨rfl, fun code => ?_, by decide +kernel, by decide +kernel⟩
  have hf : fmtX (CODESIZE * 2 + 2) = fun x =>
      (if x < 0 then "-" else "") ++ "0x" ++
        String.ofList (List.replicate (10 - ((if x < 0 then 1 else 0) + 2 + (Nat.toDigits 16 x.natAbs).length)) '0') ++
        String.ofList (Nat.toDigits 16 x.natAbs) := by
    funext x
    unfold fmtX CODESIZE
    have h1 : "-".length = 1 := by decide
    by_cases hx : x < 0 <;> simp [hx, h1]
  unfold hexCode
  rw [hf]

/-- `_code(p, flags)`, `Lib/re/_compiler.py:590-603`, for any `_compile_info` and `_compile`: `flags`
becomes `p.state.flags | flags` (Python's `|`), `_compile_info` runs first and its exception
propagates; then `_compile` with the same `flags`, its exception propagating; the result is what
`_compile_info` appended, then what `_compile` appended, then `SUCCESS` (1). With the models of the
callees, `_code` is the `codeOf` of `compilePat` (`codeG_codeOf`). -/
def CodeLaw : Prop :=
  (∀ (π : Type) (E : CodeEnv π) (p : π) (flags : Int),
    let f := intOr (E.stateFlags p) flags
    (∀ e, E.info p f = .error e → codeG E p flags = .error e) ∧
    (∀ a, E.info p f = .ok a →
      (∀ e, E.comp p f = .error e → codeG E p flags = .error e) ∧
      (∀ b, E.comp p f = .ok b → codeG E p flags = .ok (a ++ b ++ [1])))) ∧
  OP_SUCCESS = 1 ∧
  (∀ (p : Parsed) (flags : Nat),
    codeG ⟨fun p => (p.flags : Int), fun p f => .ok (compileInfo p.groupwidths p.p f.toNat),
      fun p f => compList p.groupwidths f.toNat p.p⟩ p flags = codeOf p flags)

theorem codeLaw_proven : CodeLaw := by
  refine ⟨fun π E p flags => ?_, rfl, fun p flags => ?_⟩
  · intro f
    refine ⟨fun e he => ?_, fun a ha => ⟨fun e he => ?_, fun b hb => ?_⟩⟩
    · simp only [codeG]; rw [show intOr (E.stateFlags p) flags = f from rfl, he]; rfl
    · simp only [codeG]; rw [show intOr (E.stateFlags p) flags = f from rfl, ha]
      simp only [bind, Except.bind, he]
    · simp only [codeG]; rw [show intOr (E.stateFlags p) flags = f from rfl, ha]
      simp only [bind, Except.bind, hb, pure, Except.pure, List.nil_append]
      rfl
  · have hor : intOr (p.flags : Int) (flags : Int) = ((p.flags ||| flags : Nat) : Int) := intOr_nat _ _
    simp only [codeG, codeOf, hor, Int.toNat_natCast, bind, Except.bind, pure, Except.pure,
      List.nil_append]

/-- `for k, i in groupindex.items(): indexgroup[i] = k`, `Lib/re/_compiler.py:776-777`, on a list whose
length is a `Py_ssize_t` (a type invariant): when every index fits the list (`-len <= i < len`), the
list with each key put at its index (a negative one counted from the end), in the dict's order, so a
later key at the same index wins; otherwise the first item whose index does not fit raises
`IndexError` (`cannot fit 'int' into an index-sized integer` beyond a `Py_ssize_t`). -/
def FillLaw : Prop :=
  (∀ (gd : List (List Nat × Int)) (l : List (Option (List Nat))), l.length < 2 ^ 63 →
    (∀ x ∈ gd, -(l.length : Int) ≤ x.2 ∧ x.2 < l.length) →
    fillIndex l gd = .ok (gd.foldl (fun acc (x : List Nat × Int) =>
      acc.set (if x.2 < 0 then x.2 + (l.length : Int) else x.2).toNat (some x.1)) l)) ∧
  (∀ (pre : List (List Nat × Int)) (k : List Nat) (i : Int) rest (l : List (Option (List Nat))),
    l.length < 2 ^ 63 →
    (∀ x ∈ pre, -(l.length : Int) ≤ x.2 ∧ x.2 < l.length) → ¬(-(l.length : Int) ≤ i ∧ i < l.length) →
    fillIndex l (pre ++ (k, i) :: rest) = .error (.indexError
      (if i < -(2 ^ 63) ∨ i ≥ 2 ^ 63 then "cannot fit 'int' into an index-sized integer"
       else "list assignment index out of range")))

theorem setIdx_ok (l : List (Option (List Nat))) (i : Int) (k : List Nat) (hl : l.length < 2 ^ 63)
    (h : -(l.length : Int) ≤ i ∧ i < l.length) :
    setIdx l i k = .ok (l.set (if i < 0 then i + l.length else i).toNat (some k)) := by
  have hl' : (l.length : Int) < 2 ^ 63 := by exact_mod_cast hl
  have hfit : ¬(i < -(2 ^ 63) ∨ i ≥ 2 ^ 63) := by omega
  unfold setIdx
  rw [if_neg hfit]
  have hin : ¬((if i < 0 then i + l.length else i) < 0 ∨ (if i < 0 then i + l.length else i) ≥ l.length) := by
    split <;> omega
  simp only [hin, ite_false]

theorem setIdx_err (l : List (Option (List Nat))) (i : Int) (k : List Nat)
    (h : ¬(-(l.length : Int) ≤ i ∧ i < l.length)) :
    setIdx l i k = .error (.indexError
      (if i < -(2 ^ 63) ∨ i ≥ 2 ^ 63 then "cannot fit 'int' into an index-sized integer"
       else "list assignment index out of range")) := by
  unfold setIdx
  by_cases hfit : i < -(2 ^ 63) ∨ i ≥ 2 ^ 63
  · rw [if_pos hfit, if_pos hfit]
  · rw [if_neg hfit, if_neg hfit]
    have hout : (if i < 0 then i + l.length else i) < 0 ∨ (if i < 0 then i + l.length else i) ≥ l.length := by
      split <;> omega
    simp only [hout, ite_true]

theorem fillLaw_proven : FillLaw := by
  refine ⟨fun gd => ?_, fun pre => ?_⟩
  · induction gd with
    | nil => intro l _ _; rfl
    | cons x rest ih =>
      intro l hl hin
      obtain ⟨k, i⟩ := x
      have h0 := hin (k, i) List.mem_cons_self
      have hs := setIdx_ok l i k hl h0
      simp only [fillIndex, hs, List.foldl_cons]
      have hl2 : (l.set (if i < 0 then i + l.length else i).toNat (some k)).length = l.length :=
        List.length_set
      have := ih (l.set (if i < 0 then i + l.length else i).toNat (some k)) (by rw [hl2]; exact hl)
        (fun y hy => by rw [hl2]; exact hin y (List.mem_cons_of_mem _ hy))
      rw [this, hl2]
  · induction pre with
    | nil =>
      intro k i rest l _ _ hout
      simp only [List.nil_append, fillIndex, setIdx_err l i k hout]
    | cons x pre ih =>
      intro k i rest l hl hin hout
      obtain ⟨k0, i0⟩ := x
      have h0 := hin (k0, i0) List.mem_cons_self
      have hs := setIdx_ok l i0 k0 hl h0
      have hl2 : (l.set (if i0 < 0 then i0 + l.length else i0).toNat (some k0)).length = l.length :=
        List.length_set
      simp only [List.cons_append, fillIndex, hs]
      exact ih k i rest _ (by rw [hl2]; exact hl)
        (fun y hy => by rw [hl2]; exact hin y (List.mem_cons_of_mem _ hy)) (by rw [hl2]; exact hout)

/-- `compile(p, flags=0)`, `Lib/re/_compiler.py:757-782`, for any `_parser.parse`, `_code`, `print`,
`dis` and `_sre.compile`, each free to raise and to change the state of the world, in Python's order:
a `str` or `bytes` `p` (any subclass: `isstring`, `:587-588`) is the `pattern` and is parsed with
`flags` (its kind passed on), the parse's exception propagating; anything else is an already parsed
pattern and `pattern` is `None`. Then `_code(p, flags)` (exception propagates); under
`flags & SRE_FLAG_DEBUG` (bit 7 of the `int`), `print()` writes a newline and then `dis(code)` runs,
each exception propagating; then `indexgroup` is `p.state.groups` `None`s with each group name put at
its number (`FillLaw`), its `IndexError` propagating; and the result is exactly
`_sre.compile(pattern, flags | p.state.flags, code, p.state.groups - 1, p.state.groupdict,
tuple(indexgroup))`. -/
def CompilerCompileLaw : Prop :=
  FillLaw ∧
  ∀ (σ π β : Type) (C : CompEnv σ π β) (flags : Int) (s : σ),
    (∀ c t, compileG C (.str c t) flags s = match C.parse false t flags s with
      | (.error e, s') => (.error e, s')
      | (.ok q, s') => afterParse C (some (c, false, t)) q flags s') ∧
    (∀ c t, compileG C (.bytes c t) flags s = match C.parse true t flags s with
      | (.error e, s') => (.error e, s')
      | (.ok q, s') => afterParse C (some (c, true, t)) q flags s') ∧
    (∀ q, compileG C (.parsed q) flags s = afterParse C none q flags s) ∧
    ∀ pattern q,
      let sre (code : List Nat) (s1 : σ) : Py β × σ :=
        match fillIndex (List.replicate (C.groups q) none) (C.groupdict q) with
        | .error e => (.error e, s1)
        | .ok ig => C.sre ⟨pattern, intOr flags (C.stateFlags q), code, (C.groups q : Int) - 1,
            C.groupdict q, ig⟩ s1
      (∀ e s1, C.code q flags s = (.error e, s1) → afterParse C pattern q flags s = (.error e, s1)) ∧
      (∀ code s1, C.code q flags s = (.ok code, s1) →
        (debugBit flags = false → afterParse C pattern q flags s = sre code s1) ∧
        (debugBit flags = true →
          (∀ e s2, C.write "\n" s1 = (.error e, s2) → afterParse C pattern q flags s = (.error e, s2)) ∧
          (∀ s2, C.write "\n" s1 = (.ok (), s2) →
            (∀ e s3, C.dis code s2 = (.error e, s3) → afterParse C pattern q flags s = (.error e, s3)) ∧
            (∀ s3, C.dis code s2 = (.ok (), s3) → afterParse C pattern q flags s = sre code s3))))

theorem compilerCompileLaw_proven : CompilerCompileLaw := by
  refine ⟨fillLaw_proven, fun σ π β C flags s => ⟨fun c t => rfl, fun c t => rfl, fun q => rfl,
    fun pattern q => ?_⟩⟩
  intro sre
  refine ⟨fun e s1 he => ?_, fun code s1 hc => ⟨fun hd => ?_, fun hd => ⟨fun e s2 hw => ?_,
      fun s2 hw => ⟨fun e s3 hdis => ?_, fun s3 hdis => ?_⟩⟩⟩⟩
  · simp only [afterParse, he]
  · simp only [afterParse, hc, hd, Bool.false_eq_true, ite_false]
    rfl
  · simp only [afterParse, hc, hd, ite_true, hw]
  · simp only [afterParse, hc, hd, ite_true, hw, hdis]
  · simp only [afterParse, hc, hd, ite_true, hw, hdis]
    rfl

/-- A recording world for `compile_debug_witness`: the log of calls (`0` parse, `1` `_code` with its
flags, `2` `print()`, `3` `dis`), the parse of `(?P<x>a)(b)` having `state.flags` 32 (`UNICODE`), one group
per `(` plus group 0, and `groupdict` `{'x': 1}`; `_code` returns `[1]` and `_sre.compile` returns its arguments. -/
def recEnv : CompEnv (List Int) Nat SreArgs where
  parse _ t _ s := (.ok ((t.filter (· == 40)).length + 1), s ++ [0])
  code _ f s := (.ok [1], s ++ [1, f])
  stateFlags _ := 32
  groups q := q
  groupdict _ := [("x".toList.map Char.toNat, 1)]
  write _ s := (.ok (), s ++ [2])
  dis _ s := (.ok (), s ++ [3])
  sre a s := (.ok a, s)

/-- Run on 3.15.2 with `_code`, `dis` and `_sre.compile` replaced by recorders:
`_compiler.compile('(?P<x>a)(b)', 192)` calls `_code(p, 192)`, prints a newline, calls `dis([1])` and
returns `_sre.compile('(?P<x>a)(b)', 224, [1], 2, {'x': 1}, (None, 'x', None))`; `_compiler.compile('(?P<x>a)', 2)` has
no print and no `dis`: `_sre.compile('(?P<x>a)', 34, [1], 1, {'x': 1}, (None, 'x'))`. -/
theorem compile_debug_witness :
    compileG recEnv (.str "str" ("(?P<x>a)(b)".toList.map Char.toNat)) 192 [] =
      (.ok ⟨some ("str", false, "(?P<x>a)(b)".toList.map Char.toNat), 224, [1], 2,
        [("x".toList.map Char.toNat, 1)], [none, some ("x".toList.map Char.toNat), none]⟩, [0, 1, 192, 2, 3]) ∧
    compileG recEnv (.str "str" ("(?P<x>a)".toList.map Char.toNat)) 2 [] =
      (.ok ⟨some ("str", false, "(?P<x>a)".toList.map Char.toNat), 34, [1], 1,
        [("x".toList.map Char.toNat, 1)], [none, some ("x".toList.map Char.toNat)]⟩, [0, 1, 2]) := by
  decide +kernel

end PyLean.TextLibs.Re.Compiler
