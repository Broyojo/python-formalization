import PyLean.TextLibs.ReInfoExact

/-!
Each statement about a helper of `Lib/re/_compiler.py` holds for one function only, and wrong functions that are close to the
source are refuted: at least three for each of `_combine_flags`, `_mk_bitmap`, `_bytes_to_codes`, `_compile_charset`,
`_optimize_charset`, `_simple` and `_compile_info`.
-/

namespace PyLean.TextLibs.Re

open PyLean

/-! ### One function each -/

theorem combine_unique {g : FnCombine} (h : CombineFlagsIs g) : g = combineFlagsE := by
  funext f a d t
  exact (h f a d t _).2 fun i => combineFlagsE_bit f a d t i

theorem bitmap_unique {g : FnBitmap} (h : BitmapIs g) : g = mkBitmapE := by
  have h' := bitmapExact_proven.1
  funext bits c
  rcases Int.lt_trichotomy c 0 with hc | hc | hc
  · rw [h.2.2.1 bits c hc, h'.2.2.1 bits c hc]
  · subst hc
    rw [h.2.2.2, h'.2.2.2]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hc)
    have hn : 0 < n := by omega
    exact (h.2.1 bits n hn).trans (h'.2.1 bits n hn).symm

theorem codes_unique {g : FnCodes} (h : BytesToCodesIs g) : g = bytesToCodesE := by
  funext b
  rw [h b, bytesToCodesExact_proven.1 b]

theorem items_split (words : XItem → Option (List Nat)) : ∀ items : List XItem, (∃ w : List (List Nat), items.map words = w.map some) ∨
    ∃ (pre : List XItem) (w : List (List Nat)) (bad : XItem) (rest : List XItem), items = pre ++ bad :: rest ∧ pre.map words = w.map some ∧ words bad = none
  | [] => .inl ⟨[], rfl⟩
  | x :: items => by
    cases hx : words x with
    | none => exact .inr ⟨[], [], x, items, rfl, rfl, hx⟩
    | some u =>
      rcases items_split words items with ⟨w, h⟩ | ⟨pre, w, bad, rest, h1, h2, h3⟩
      · exact .inl ⟨u :: w, by simp [hx, h]⟩
      · exact .inr ⟨x :: pre, u :: w, bad, rest, by simp [h1], by simp [hx, h2], h3⟩

theorem charset_unique {g : FnCompileCharset} (h : CompileCharsetIs g) : g = compileCharsetE := by
  have h' := compileCharsetExact_proven.1
  funext items flags code
  rcases items_split (itemCode (flags.testBit 2) (flags.testBit 5)) items with ⟨w, e⟩ | ⟨pre, w, bad, rest, rfl, e, hb⟩
  · rw [(h flags code).1 items w e, (h' flags code).1 items w e]
  · rw [(h flags code).2 pre w bad rest e hb, (h' flags code).2 pre w bad rest e hb]

theorem optimize_unique {g : FnOptimize} (h : OptimizeIs g) : g = optimizeCharset := by
  funext cs f
  rw [h, optimizeExact_proven]

theorem simple_unique {g : List Node → Bool} (h : SimpleIs g) : g = simple := by
  funext p
  exact Bool.eq_iff_iff.2 ((h p).trans (simpleExact_proven p).symm)

theorem info_unique {g : FnInfo} (h : InfoIs g) : g = compileInfoE := by
  funext w p flags code
  obtain ⟨lo, hi⟩ := w
  obtain ⟨a1, a2, a3, a4⟩ := h lo hi p flags code
  obtain ⟨b1, b2, b3, b4⟩ := infoExact lo hi p flags code
  by_cases h0 : lo = 0
  · exact (a1 h0).trans (b1 h0).symm
  by_cases hc : flags.testBit 1 = true ∧ flags.testBit 2 = true
  · exact (a4 h0 (.inl hc)).trans (b4 h0 (.inl hc)).symm
  by_cases hp : (literalPrefix (treeSize p + 1) p flags [] none).1 = []
  · cases hs : firstSet p flags with
    | none => exact (a4 h0 (.inr ⟨hp, hs⟩)).trans (b4 h0 (.inr ⟨hp, hs⟩)).symm
    | some c => exact (a3 h0 hc hp c hs).trans (b3 h0 hc hp c hs).symm
  · exact (a2 h0 hc hp).trans (b2 h0 hc hp).symm

/-! ### `_combine_flags` -/

/-- The old type flags stay. -/
def combineKeep : FnCombine := fun f a d _ => pyAnd (pyOr f a) (~~~ d)
/-- The type flags are always cleared. -/
def combineClear : FnCombine := fun f a d t => pyAnd (pyOr (pyAnd f (~~~ t)) a) (~~~ d)
/-- `del_flags` is applied before `add_flags`. -/
def combineLate : FnCombine := fun f a d t => pyOr (pyAnd (if pyAnd a t ≠ 0 then pyAnd f (~~~ t) else f) (~~~ d)) a

theorem combineKeep_wrong : ¬ CombineFlagsIs combineKeep := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (combine_unique h) 32) 256) 0) 292) (by decide +kernel)
theorem combineClear_wrong : ¬ CombineFlagsIs combineClear := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (combine_unique h) 32) 2) 0) 292) (by decide +kernel)
theorem combineLate_wrong : ¬ CombineFlagsIs combineLate := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (combine_unique h) 0) 2) 2) 292) (by decide +kernel)

/-! ### `_mk_bitmap` -/

/-- The first byte is the highest bit. -/
def bitmapMsb : FnBitmap := fun bits c => mkBitmapE bits.reverse c
/-- The words are in the opposite order. -/
def bitmapBack : FnBitmap := fun bits c => (mkBitmapE bits c).map List.reverse
/-- A short last word is packed as it is, and does not fail. -/
def bitmapShort : FnBitmap := fun bits c => .ok (chunkWords c.toNat bitWord bits.length bits)

theorem bitmapMsb_wrong : ¬ BitmapIs bitmapMsb := fun h =>
  absurd (congrFun (congrFun (bitmap_unique h) [1, 0]) 2) (by decide +kernel)
theorem bitmapBack_wrong : ¬ BitmapIs bitmapBack := fun h =>
  absurd (congrFun (congrFun (bitmap_unique h) [1, 0, 0, 0]) 2) (by decide +kernel)
theorem bitmapShort_wrong : ¬ BitmapIs bitmapShort := fun h =>
  absurd (congrFun (congrFun (bitmap_unique h) [1, 0, 1]) 2) (by decide +kernel)

/-! ### `_bytes_to_codes` -/

/-- Big-endian words. -/
def codesBig : FnCodes := fun b => (bytesToCodesE b.reverse).map List.reverse
/-- The bytes that are left over are dropped. -/
def codesDrop : FnCodes := fun b => bytesToCodesE (b.take (b.length / 4 * 4))
/-- One word a byte. -/
def codesBytes : FnCodes := fun b => if b.length % 4 = 0 then .ok b else bytesToCodesE b

theorem codesBig_wrong : ¬ BytesToCodesIs codesBig := fun h =>
  absurd (congrFun (codes_unique h) [1, 0, 0, 0]) (by decide +kernel)
theorem codesDrop_wrong : ¬ BytesToCodesIs codesDrop := fun h =>
  absurd (congrFun (codes_unique h) [1, 0, 0, 0, 9]) (by decide +kernel)
theorem codesBytes_wrong : ¬ BytesToCodesIs codesBytes := fun h =>
  absurd (congrFun (codes_unique h) [1, 0, 0, 0]) (by decide +kernel)

/-! ### `_compile_charset` -/

/-- No `FAILURE` at the end. -/
def charsetOpen : FnCompileCharset := fun items flags code =>
  match compileCharsetE items flags code with
  | (.ok u, c) => (.ok u, c.dropLast)
  | r => r
/-- `UNICODE` is asked before `LOCALE`. -/
def charsetUni : FnCompileCharset := fun items flags code =>
  compileCharsetE items (if flags.testBit 5 then flags &&& 32 else flags) code
/-- `code` is put back when an item is refused. -/
def charsetUndo : FnCompileCharset := fun items flags code =>
  match compileCharsetE items flags code with
  | (.error e, _) => (.error e, code)
  | r => r
/-- An item that is refused is skipped. -/
def charsetSkip : FnCompileCharset := fun items flags code =>
  compileCharsetE (items.filter fun x => (itemCode (flags.testBit 2) (flags.testBit 5) x).isSome) flags code

theorem charsetOpen_wrong : ¬ CompileCharsetIs charsetOpen := fun h =>
  absurd (congrFun (congrFun (congrFun (charset_unique h) [.lit 97]) 0) []) (by decide +kernel)
theorem charsetUni_wrong : ¬ CompileCharsetIs charsetUni := fun h =>
  absurd (congrFun (congrFun (congrFun (charset_unique h) [.cat 4 "CATEGORY_WORD"]) 36) []) (by decide +kernel)
theorem charsetUndo_wrong : ¬ CompileCharsetIs charsetUndo := fun h =>
  absurd (congrFun (congrFun (congrFun (charset_unique h) [.other 2 "ANY"]) 0) []) (by decide +kernel)
theorem charsetSkip_wrong : ¬ CompileCharsetIs charsetSkip := fun h =>
  absurd (congrFun (congrFun (congrFun (charset_unique h) [.other 2 "ANY"]) 0) []) (by decide +kernel)

/-! ### `_optimize_charset` -/

/-- `fixup` for `K` and `k`, which are cased. -/
def kCase : CaseFns := { iscased := fun c => c == 107 || c == 75, tolower := fun c => if c = 75 then 107 else c, fixes := [] }

/-- Nothing is optimized. -/
def optNone : FnOptimize := fun cs _ => (cs, false)
/-- `[^\s\S]` is everything too. -/
def optAll : FnOptimize := fun cs f => if (expected cs f).1 = [] then ([.neg], false) else expected cs f
/-- Every set counts as cased under a `fixup`. -/
def optCased : FnOptimize := fun cs f => ((expected cs f).1, (expected cs f).2 || f.isSome)
/-- A cased set that did not get shorter is given back as it was, without the `fixup`. -/
def optLazy : FnOptimize := fun cs f => if (expected cs f).1.length < cs.length then expected cs f else (cs, (expected cs f).2)

theorem optNone_wrong : ¬ OptimizeIs optNone := fun h => absurd (h [.lit 97, .lit 98] none) (by decide +kernel)
theorem optAll_wrong : ¬ OptimizeIs optAll := fun h => absurd (h [.neg, .cat .space, .cat .notSpace] none) (by decide +kernel)
theorem optCased_wrong : ¬ OptimizeIs optCased := fun h => absurd (h [.lit 48] (some kCase)) (by decide +kernel)
theorem optLazy_wrong : ¬ OptimizeIs optLazy := fun h => absurd (h [.lit 75] (some kCase)) (by decide +kernel)

/-! ### `_simple` -/

/-- Nothing is simple. -/
def simpleNever : List Node → Bool := fun _ => false
/-- A group that captures is looked through too. -/
def simpleCapture : List Node → Bool
  | [.subpattern (some _) _ _ p] => simple p
  | p => simple p
/-- Any one item is simple. -/
def simpleOne : List Node → Bool := fun p => p.length == 1
/-- Every group that does not capture is simple. -/
def simpleGroup : List Node → Bool
  | [.subpattern none _ _ _] => true
  | p => simple p

theorem simpleNever_wrong : ¬ SimpleIs simpleNever := fun h => absurd ((h [.any]).2 .any) (by decide)
theorem simpleCapture_wrong : ¬ SimpleIs simpleCapture := fun h =>
  absurd (congrFun (simple_unique h) [.subpattern (some 1) 0 0 [.any]]) (by decide +kernel)
theorem simpleOne_wrong : ¬ SimpleIs simpleOne := fun h => absurd (congrFun (simple_unique h) [.failure]) (by decide +kernel)
theorem simpleGroup_wrong : ¬ SimpleIs simpleGroup := fun h =>
  absurd (congrFun (simple_unique h) [.subpattern none 0 0 []]) (by decide +kernel)

/-! ### `_compile_info` -/

/-- The word after `INFO` is changed. -/
def infoSkip (k : Nat → Nat) : FnInfo := fun w p flags code =>
  let r := compileInfoE w p flags code
  (r.1, r.2.set (code.length + 1) (k (r.2.getD (code.length + 1) 0)))
/-- The skip counts the word `INFO` too. -/
def infoSkip1 : FnInfo := infoSkip (· + 1)
/-- The skip is never filled in. -/
def infoSkip0 : FnInfo := infoSkip fun _ => 0
/-- The greatest width is not cut to `MAXCODE`. -/
def infoWide : FnInfo := fun w p flags code =>
  let r := compileInfoE w p flags code
  (r.1, r.2.set (code.length + 4) w.2)
/-- The whole pattern being the prefix is not marked. -/
def infoPart : FnInfo := fun w p flags code =>
  let r := compileInfoE w p flags code
  (r.1, r.2.set (code.length + 2) (min 1 (r.2.getD (code.length + 2) 0)))
/-- Without the overlap table. -/
def infoNoTable : FnInfo := fun w p flags code =>
  let r := compileInfoE w p flags code
  (r.1, r.2.take (r.2.length - (literalPrefix (treeSize p + 1) p flags [] none).1.length))

theorem infoSkip1_wrong : ¬ InfoIs infoSkip1 := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (info_unique h) (0, 1)) []) 0) []) (by decide +kernel)
theorem infoSkip0_wrong : ¬ InfoIs infoSkip0 := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (info_unique h) (0, 1)) []) 0) []) (by decide +kernel)
theorem infoWide_wrong : ¬ InfoIs infoWide := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (info_unique h) (0, 4294967296)) []) 0) []) (by decide +kernel)
theorem infoPart_wrong : ¬ InfoIs infoPart := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (info_unique h) (1, 1)) [.literal 97]) 0) []) (by decide +kernel)
theorem infoNoTable_wrong : ¬ InfoIs infoNoTable := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun (info_unique h) (1, 1)) [.literal 97]) 0) []) (by decide +kernel)

/-! ### Runs, as on 3.15.2 -/

/-- `_compile_info` for `abab`, with the table `0, 0, 1, 2`, and for `[ab]x`, whose charset is the range `a-b`. -/
theorem info_runs :
    compileInfoE (4, 4) [.literal 97, .literal 98, .literal 97, .literal 98] 0 [5] =
      (.ok (), [5, 14, 14, 3, 4, 4, 4, 4, 97, 98, 97, 98, 0, 0, 1, 2]) ∧
    firstSet [.in_ [.literal 97, .literal 98], .literal 120] 0 = some [.rng 97 98] ∧
    firstSet [.in_ [.negate]] 0 = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end PyLean.TextLibs.Re
