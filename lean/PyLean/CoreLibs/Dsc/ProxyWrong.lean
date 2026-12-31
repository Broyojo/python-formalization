import PyLean.CoreLibs.Dsc.Proxy
import PyLean.CoreLibs.Blt.EnvWrong

/-! Functions that a person could write in the place of those of Dsc/Proxy.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

/-- An outside over numbers that writes every call to the log; 90 as an argument raises. 1 to 9 are proxies, with the mappings 11 to 19: an exact dict up to 14, else another mapping. 0 is None, 30 a list, 31 a tuple, 32 no mapping, 21 a frozendict, 22 an OrderedDict. -/
def smallPx : PxEnv Nat Nat Lg where
  none := 0
  notImpl := 99
  mapping := (· + 10)
  tname := fun x _ => s!"T{x}"
  isProxy := fun x => 0 < x ∧ x < 10
  exactDict := fun x => 10 < x ∧ x < 15
  exactAnyDict := fun x => 10 < x ∧ x < 15 ∨ x = 21
  exactODict := (· = 22)
  isMapping := (· ≠ 32)
  isList := (· = 30)
  isTuple := (· = 31)
  size := fun x => rec1 "size" [x] 3
  getItem := fun x k => rec1 "item" [x, k] 40
  numberOr := fun x y => rec1 "or" [x, y] 41
  dictContains := fun x k => rec1 "dict in" [x, k] (k ≠ 0)
  seqContains := fun x k => rec1 "in" [x, k] (k ≠ 0)
  method := fun x n l => rec1 n (x :: l) 42
  iter := fun x => rec1 "iter" [x] 43
  hash := fun x => rec1 "hash" [x] 5
  str := fun x => rec1 "str" [x] 44
  repr := fun x => rec1 "repr" [x] "{}"
  richCompare := fun x y c => rec1 (if c = .eq then "==" else "!=") [x, y] 45
  dictCopy := fun x => rec1 "copy" [x] 46
  newProxy := fun m s => (47, { s with log := s.log ++ [("proxy", [m])] })

macro "refutePx" p:ident a:term:max k:term:max d:term:max w:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (pxLaws _ _ _ smallPx s0 $a $k $d $w 60 .eq).$p 9 (by decide +kernel) (q _ _ _ smallPx s0 $a $k $d $w 60 .eq).$p)
macro "refuteEq" a:term:max w:term:max c:term:max h:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) ((pxLaws _ _ _ smallPx s0 $a 0 0 $w 60 $c).equal $h) 9 (by decide +kernel) ((q _ _ _ smallPx s0 $a 0 0 $w 60 $c).equal $h))
/-- The proxy itself is asked -/
theorem pxLen_wrong : ¬PxLaw { pxFns with len := fun N p => op (N.size p) } := by refutePx len 1 0 0 0
/-- A missing key is None -/
theorem pxGetitem_wrong : ¬PxLaw { pxFns with getitem := fun N p k => op (N.method (N.mapping p) "get" [k, N.none]) } := by refutePx getitem 1 5 0 0
/-- The right side stays a proxy -/
theorem pxOr_wrong1 : ¬PxLaw { pxFns with or := fun N l r => op (N.numberOr (if N.isProxy l = true then N.mapping l else l) r) } := by refutePx or 1 0 0 2
/-- The proxy always stands on the left -/
theorem pxOr_wrong2 : ¬PxLaw { pxFns with or := fun N l r => if N.isProxy l = true then pxOr_ N l r else pxOr_ N r l } := by refutePx or 20 0 0 2
/-- The mapping of the left side is taken without the check -/
theorem pxOr_wrong3 : ¬PxLaw { pxFns with or := fun N l r => op (N.numberOr (N.mapping l) (if N.isProxy r = true then N.mapping r else r)) } := by refutePx or 20 0 0 2
/-- `|=` is `|` -/
theorem pxIor_wrong1 : ¬PxLaw { pxFns with ior := pxOr_ } := by refutePx ior 1 0 0 2
/-- The type in the text is the one of the other operand -/
theorem pxIor_wrong2 : ¬PxLaw { pxFns with ior := fun N p w => pxIor_ N w p } := by refutePx ior 1 0 0 2
/-- PySequence_Contains() always, so that a dict is asked the long way -/
theorem pxContains_wrong1 : ¬PxLaw { pxFns with contains := fun N p k => op (N.seqContains (N.mapping p) k) } := by refutePx contains 1 5 0 0
/-- PyDict_Contains() always, past the `__contains__` of a mapping -/
theorem pxContains_wrong2 : ¬PxLaw { pxFns with contains := fun N p k => op (N.dictContains (N.mapping p) k) } := by refutePx contains 6 5 0 0
/-- default dropped -/
theorem pxGet_wrong1 : ¬PxLaw { pxFns with get := fun N p l => pxGet_ N p (l.take 1) } := by refutePx get2 1 5 6 0
/-- The method gets no default when there is none -/
theorem pxGet_wrong2 : ¬PxLaw { pxFns with get := fun N p l => op (N.method (N.mapping p) "get" l) } := by refutePx get1 1 5 6 0
/-- Without a check of the number -/
theorem pxGet_wrong3 : ¬PxLaw { pxFns with get := fun N p l => op (N.method (N.mapping p) "get" l) } := by refutePx get0 1 5 6 0
theorem pxKeys_wrong : ¬PxLaw { pxFns with keys := pxIter_ } := by refutePx keys 1 0 0 0
theorem pxValues_wrong : ¬PxLaw { pxFns with values := pxItems_ } := by refutePx values 1 0 0 0
theorem pxItems_wrong : ¬PxLaw { pxFns with items := pxValues_ } := by refutePx items 1 0 0 0
/-- The copy is a proxy again -/
theorem pxCopy_wrong : ¬PxLaw { pxFns with copy := fun N p => do let m ← op (N.method (N.mapping p) "copy" []); make (N.newProxy m) } := by refutePx copy 1 0 0 0
/-- The iterator in the same direction -/
theorem pxReversed_wrong : ¬PxLaw { pxFns with reversed := pxIter_ } := by refutePx reversed 1 0 0 0
theorem pxIter_wrong : ¬PxLaw { pxFns with iter := pxKeys_ } := by refutePx iter 1 0 0 0
/-- A proxy is never hashable -/
theorem pxHash_wrong : ¬PxLaw { pxFns with hash := fun _ _ => fail "TypeError" "unhashable type: 'mappingproxy'" } := by refutePx hash 1 0 0 0
/-- str() is repr() of the proxy -/
theorem pxStr_wrong : ¬PxLaw { pxFns with str := fun N p => op (N.str p) } := by refutePx str 1 0 0 0
/-- repr() is that of the mapping -/
theorem pxRepr_wrong : ¬PxLaw { pxFns with repr := fun N p => op (N.repr (N.mapping p)) } := by refutePx repr 1 0 0 0
/-- The dict itself goes to a foreign `__eq__` -/
theorem pxCompare_wrong1 : ¬PxLaw { pxFns with compare := fun N p w c => if c = .eq ∨ c = .ne then op (N.richCompare (N.mapping p) w c) else return N.notImpl } := by refuteEq 1 50 .eq (.inl rfl)
/-- A copy each time -/
theorem pxCompare_wrong2 : ¬PxLaw { pxFns with compare := fun N p w c => pxCompare_ { N with exactAnyDict := fun _ => false } p w c } := by refuteEq 1 12 .eq (.inl rfl)
/-- != is asked as == -/
theorem pxCompare_wrong3 : ¬PxLaw { pxFns with compare := fun N p w _ => pxCompare_ N p w .eq } := by refuteEq 1 12 .ne (.inr rfl)
/-- `<` goes to the mapping -/
theorem pxCompare_wrong4 : ¬PxLaw { pxFns with compare := fun N p w c => op (N.richCompare (N.mapping p) w c) } :=
  fun q => no_law (s := s0) ((pxLaws _ _ _ smallPx s0 1 0 0 12 60 .lt).order (by decide) (by decide)) 9 (by decide +kernel) ((q _ _ _ smallPx s0 1 0 0 12 60 .lt).order (by decide) (by decide))
/-- A list has the slot of a mapping -/
theorem pxCheck_wrong1 : ¬PxLaw { pxFns with check := fun N m => pxCheck_ { N with isList := fun _ => false } m } := by refutePx check 1 30 0 0
theorem pxCheck_wrong2 : ¬PxLaw { pxFns with check := fun N m => pxCheck_ { N with isTuple := fun _ => false } m } := by refutePx check 1 31 0 0
/-- Only a dict will do -/
theorem pxCheck_wrong3 : ¬PxLaw { pxFns with check := fun N m => pxCheck_ { N with isMapping := N.exactDict } m } := by refutePx check 1 16 0 0
/-- The type is taken for the mapping -/
theorem pxNew_wrong1 : ¬PxLaw { pxFns with new := fun N t _ => pxNew_ N t t } := by refutePx new 1 12 0 0
/-- A proxy of a proxy is this proxy -/
theorem pxNew_wrong2 : ¬PxLaw { pxFns with new := fun N t m => if N.isProxy m = true then return m else pxNew_ N t m } := by refutePx new 1 2 0 0
/-- No check in the C API -/
theorem dictProxyNew_wrong : ¬PxLaw { pxFns with dictProxyNew := fun N m => make (N.newProxy m) } := by refutePx dictProxyNew 1 32 0 0
end PyLean.CoreLibs.Dsc
