import PyLean.CoreLibs.Sag.Proofs

/-! Functions that the laws of Sag refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Sag.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
deriving instance DecidableEq for End
abbrev S0 := List (List Nat)
abbrev D := St Nat S0
def note (s : D) (l : List Nat) : D := { s with out := s.out ++ [l] }
def fail (s : D) (e : Nat) : D := { s with exc := some e }
/-- The state is what was called. bad is the number of the call that fails: 1 calloc, 2 wcsdup, 3 append of the text [7], 4 the new list, 5 the str of the text [7], 6 the store, 7 path0 without an object, 8 the lookup of sys.path, 9 the insertion; 10 no path0, 11 no sys.path, 12 isolated. A str of a text is 100 and the sum of its codes, 9 is a list, 3 is path0, 4 is sys.path. -/
def W0 (bad : Nat) : World Nat Nat S0 where
  runtime s := s ++ [[1]]
  calloc s := (bad ≠ 1, s)
  wcsdup v s := (bad ≠ 2, s ++ [2 :: v])
  freeValue v s := s ++ [3 :: v]
  freeNode s := s ++ [[4]]
  append to v s := if bad = 3 ∧ v = [7] then (some 50, s) else (none, s ++ [(if to = .options then 5 else 6) :: v])
  newList n s := if bad = 4 then (none, fail s 40) else (some 9, note s [7, n.toNat])
  str v s := if bad = 5 ∧ v = [7] then (none, fail s 41) else (some (100 + v.sum), s)
  setItem o i v s := note s [8, o, i, v]
  setObject k v s := if bad = 6 then (-1, fail s 42) else (0, note s [9, k.length, v])
  setObjectStr k v s := if bad = 6 then (-1, fail s 42) else (0, note s [10, k.length, v])
  path0 l s := if bad = 7 then (-1, none, fail s 43) else if bad = 10 then (0, none, s) else (1, some 3, note s (11 :: l.map List.sum))
  getAttr k s := if bad = 8 then (-1, none, fail s 44) else if bad = 11 then (0, none, s) else (1, some 4, note s [12, k.length])
  insert l i v s := if bad = 9 then (-1, fail s 45) else (0, note s [13, l, i.toNat, v])
  isolated _ := if bad = 12 then 1 else 0
def s0 : D := ⟨none, []⟩
def args (l : List Wide) : Nat → Wide := fun i => l.getD i []
/-- Ordinary calls: an option is kept, two are read in their order, 'a:b', a script with an argument -/
theorem append_use : append_ (W0 0) [[5]] [6] [] = (0, [[5], [6]], [[1], [2, 6]]) := by decide +kernel
theorem read_use : readWarn_ (W0 0) ⟨[[5], [6]], [[8]]⟩ [] = (none, ⟨[], [[8]]⟩, [[5, 5], [5, 6], [3, 5], [4], [3, 6], [4]]) ∧ readX_ (W0 0) ⟨[[5], [6]], [[8]]⟩ [] = (none, ⟨[[5], [6]], []⟩, [[6, 8], [3, 8], [4]]) := by decide +kernel
theorem setPath_use : setPath_ (W0 0) [7, 58, 8] s0 = .done ⟨none, [[7, 2], [8, 9, 0, 107], [8, 9, 1, 108], [9, 4, 9]]⟩ := by decide +kernel
theorem setArgv_use : setArgv_ (W0 0) 2 (some (args [[7], [8]])) s0 = .done ⟨none, [[7, 2], [8, 9, 0, 107], [8, 9, 1, 108], [10, 4, 9], [11, 7, 8], [12, 4], [13, 4, 0, 3]]⟩ := by decide +kernel

/-! ### _alloc_preinit_entry(): the entry is lost when its text finds no memory, the runtime is not made, a failure is not looked at -/
theorem alloc_wrong1 : ¬Law { fns with alloc := fun W => alloc_ { W with freeNode := fun s => s } } := fun q => absurd (alloc_det q (W0 2) [6] []) (by decide +kernel)
theorem alloc_wrong2 : ¬Law { fns with alloc := fun W => alloc_ { W with runtime := fun s => s } } := fun q => absurd (alloc_det q (W0 0) [6] []) (by decide +kernel)
theorem alloc_wrong3 : ¬Law { fns with alloc := fun W => alloc_ { W with calloc := fun s => (true, (W.calloc s).2) } } := fun q => absurd (alloc_det q (W0 1) [6] []) (by decide +kernel)
/-! ### _append_preinit_entry(): in front, the old ones are lost, 0 without memory -/
theorem append_wrong1 : ¬Law { fns with append := fun W l v s => match alloc_ W v s with | (none, s) => (-1, l, s) | (some e, s) => (0, e :: l, s) } := fun q => absurd (append_det q (W0 0) [[5]] [6] []) (by decide +kernel)
theorem append_wrong2 : ¬Law { fns with append := fun W _ => append_ W [] } := fun q => absurd (append_det q (W0 0) [[5]] [6] []) (by decide +kernel)
theorem append_wrong3 : ¬Law { fns with append := fun W l v s => (0, (append_ W l v s).2) } := fun q => absurd (append_det q (W0 1) [[5]] [6] []) (by decide +kernel)
/-! ### _clear_preinit_entries(): nothing is freed, only the first entry is, the entries stay -/
theorem clear_wrong1 : ¬Law { fns with clear := fun _ _ s => ([], s) } := fun q => absurd (clear_det q (W0 0) [[5]] []) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W l => clear_ W (l.take 1) } := fun q => absurd (clear_det q (W0 0) [[5], [6]] []) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W l s => (l, (clear_ W l s).2) } := fun q => absurd (clear_det q (W0 0) [[5]] []) (by decide +kernel)
/-! ### The two that read: the entries stay, they are lost after an error, the texts go to the other place, an error is not looked at, the other list is read, the other list is cleared -/
theorem readWarn_wrong1 : ¬Law { fns with readWarn := fun W l s => let r := copy_ W .options l.warn s; (r.1, l, r.2) } := fun q => absurd (readWarn_det q (W0 0) ⟨[[5]], []⟩ []) (by decide +kernel)
theorem readWarn_wrong2 : ¬Law { fns with readWarn := fun W l s => let r := copy_ W .options l.warn s; (r.1, { l with warn := [] }, free_ W l.warn r.2) } := fun q => absurd (readWarn_det q (W0 3) ⟨[[5], [7]], []⟩ []) (by decide +kernel)
theorem readWarn_wrong3 : ¬Law { fns with readWarn := fun W l s => match copy_ W .xoptions l.warn s with | (some q, s) => (some q, l, s) | (none, s) => (none, { l with warn := [] }, free_ W l.warn s) } := fun q => absurd (readWarn_det q (W0 0) ⟨[[5]], []⟩ []) (by decide +kernel)
theorem readWarn_wrong4 : ¬Law { fns with readWarn := fun W l s => (none, (readWarn_ W l s).2) } := fun q => absurd (readWarn_det q (W0 3) ⟨[[7]], []⟩ []) (by decide +kernel)
theorem readWarn_wrong5 : ¬Law { fns with readWarn := fun W l s => match copy_ W .options l.xopt s with | (some q, s) => (some q, l, s) | (none, s) => (none, { l with xopt := [] }, free_ W l.xopt s) } := fun q => absurd (readWarn_det q (W0 0) ⟨[[5]], [[6]]⟩ []) (by decide +kernel)
theorem readWarn_wrong6 : ¬Law { fns with readWarn := fun W l s => match copy_ W .options l.warn s with | (some q, s) => (some q, l, s) | (none, s) => (none, { l with xopt := [] }, free_ W l.xopt s) } := fun q => absurd (readWarn_det q (W0 0) ⟨[[5]], [[6]]⟩ []) (by decide +kernel)
theorem readX_wrong1 : ¬Law { fns with readX := fun W l s => let r := copy_ W .xoptions l.xopt s; (r.1, l, r.2) } := fun q => absurd (readX_det q (W0 0) ⟨[], [[5]]⟩ []) (by decide +kernel)
theorem readX_wrong2 : ¬Law { fns with readX := fun W l => readX_ W { l with xopt := l.xopt.reverse } } := fun q => absurd (readX_det q (W0 0) ⟨[], [[5], [6]]⟩ []) (by decide +kernel)
theorem readX_wrong3 : ¬Law { fns with readX := fun W => readWarn_ W } := fun q => absurd (readX_det q (W0 0) ⟨[[6]], [[5]]⟩ []) (by decide +kernel)
theorem readX_wrong4 : ¬Law { fns with readX := fun W l s => (none, (readX_ W l s).2) } := fun q => absurd (readX_det q (W0 3) ⟨[], [[7]]⟩ []) (by decide +kernel)
/-- The copy-paste of its twin: config->xoptions gets the texts of _preinit_warnoptions. -/
theorem readX_wrong5 : ¬Law { fns with readX := fun W l s => match copy_ W .xoptions l.warn s with | (some q, s) => (some q, l, s) | (none, s) => (none, { l with warn := [] }, free_ W l.warn s) } := fun q => absurd (readX_det q (W0 0) ⟨[[6]], [[5]]⟩ []) (by decide +kernel)
theorem readX_wrong6 : ¬Law { fns with readX := fun W l s => match copy_ W .xoptions l.xopt s with | (some q, s) => (some q, l, s) | (none, s) => (none, { l with warn := [] }, free_ W l.warn s) } := fun q => absurd (readX_det q (W0 0) ⟨[[6]], [[5]]⟩ []) (by decide +kernel)
/-! ### makepathobject(): empty parts are left out, always ':', the last part is lost, a failure leaves the list -/
theorem makepath_wrong1 : ¬Law { fns with makepath := fun W p d s => if p = [d] then W.newList 0 s else makepath_ W p d s } := fun q => absurd (makepath_det q (W0 0) [58] 58 s0 (by decide)) (by decide +kernel)
theorem makepath_wrong2 : ¬Law { fns with makepath := fun W p _ => makepath_ W p 58 } := fun q => absurd (makepath_det q (W0 0) [5, 59, 6] 59 s0 (by decide)) (by decide +kernel)
theorem makepath_wrong3 : ¬Law { fns with makepath := fun W p d => makepath_ W (p.takeWhile (· ≠ d)) d } := fun q => absurd (makepath_det q (W0 0) [5, 58, 6] 58 s0 (by decide)) (by decide +kernel)
theorem makepath_wrong4 : ¬Law { fns with makepath := fun W p d s => let r := makepath_ W p d s; (r.1.or (some 9 >>= fun _ => (W.newList 0 s).1), r.2) } := fun q => absurd (makepath_det q (W0 5) [7] 58 s0 (by decide)) (by decide +kernel)
/-! ### PySys_SetPath(): an error is not looked at, another text, ';' divides -/
theorem setPath_wrong1 : ¬Law { fns with setPath := fun W => setPath_ { W with setObject := fun k v s => (0, (W.setObject k v s).2) } } := fun q => absurd (setPath_det q (W0 6) [5] s0) (by decide +kernel)
theorem setPath_wrong2 : ¬Law { fns with setPath := fun W p s => match setPath_ W p s with | .fatal f _ s => .fatal f (cs "can't assign sys.path") s | r => r } := fun q => absurd (setPath_det q (W0 4) [5] s0) (by decide +kernel)
theorem setPath_wrong3 : ¬Law { fns with setPath := fun W p s => match makepath_ W p 59 s with | (none, s) => .fatal (cs "PySys_SetPath") (cs "can't create sys.path") s | (some v, s) => .done (W.setObject (cs "path") v s).2 } := fun q => absurd (setPath_det q (W0 0) [5, 58, 6] s0) (by decide +kernel)
/-! ### make_sys_argv(): the first argument is left out, the list for a failure, one too few -/
theorem makeArgv_wrong1 : ¬Law { fns with makeArgv := fun W n a => makeArgv_ W n fun i => a (i + 1) } := fun q => absurd (makeArgv_det q (W0 0) 2 (args [[5], [6]]) s0) (by decide +kernel)
theorem makeArgv_wrong2 : ¬Law { fns with makeArgv := fun W n a s => let r := makeArgv_ W n a s; (r.1.or (W.newList n s).1, r.2) } := fun q => absurd (makeArgv_det q (W0 5) 1 (args [[7]]) s0) (by decide +kernel)
theorem makeArgv_wrong3 : ¬Law { fns with makeArgv := fun W n => makeArgv_ W (n - 1) } := fun q => absurd (makeArgv_det q (W0 0) 2 (args [[5], [6]]) s0) (by decide +kernel)
/-! ### PySys_SetArgvEx(): sys.path always changes, [] without arguments, path0 comes last, another text, no path0 is an error, a failure is not looked at -/
theorem setArgvEx_wrong1 : ¬Law { fns with setArgvEx := fun W n a _ => setArgvEx_ W n a 1 } := fun q => absurd (setArgvEx_det q (W0 0) 1 (some (args [[5]])) 0 s0) (by decide +kernel)
theorem setArgvEx_wrong2 : ¬Law { fns with setArgvEx := fun W n a u => setArgvEx_ { W with newList := fun k => W.newList (if n < 1 then 0 else k) } n a u } := fun q => absurd (setArgvEx_det q (W0 0) 0 (some (args [])) 0 s0) (by decide +kernel)
theorem setArgvEx_wrong3 : ¬Law { fns with setArgvEx := fun W => setArgvEx_ { W with insert := fun l _ => W.insert l 1 } } := fun q => absurd (setArgvEx_det q (W0 0) 1 (some (args [[5]])) 1 s0) (by decide +kernel)
theorem setArgvEx_wrong4 : ¬Law { fns with setArgvEx := fun W n a u s => match setArgvEx_ W n a u s with | .fatal f _ s => .fatal f (cs "can't assign sys.argv") s | r => r } := fun q => absurd (setArgvEx_det q (W0 4) 1 none 0 s0) (by decide +kernel)
theorem setArgvEx_wrong5 : ¬Law { fns with setArgvEx := fun W => setArgvEx_ { W with path0 := fun l s => let r := W.path0 l s; (if r.1 = 0 then -1 else r.1, r.2) } } := fun q => absurd (setArgvEx_det q (W0 10) 1 (some (args [[5]])) 1 s0) (by decide +kernel)
theorem setArgvEx_wrong6 : ¬Law { fns with setArgvEx := fun W => setArgvEx_ { W with insert := fun l i v s => (0, (W.insert l i v s).2) } } := fun q => absurd (setArgvEx_det q (W0 9) 1 (some (args [[5]])) 1 s0) (by decide +kernel)
/-! ### PySys_SetArgv(): the flag the other way round, sys.path always changes, it never does -/
theorem setArgv_wrong1 : ¬Law { fns with setArgv := fun W n a s => setArgvEx_ W n a (W.isolated s.out) s } := fun q => absurd (setArgv_det q (W0 0) 1 (some (args [[5]])) s0) (by decide +kernel)
theorem setArgv_wrong2 : ¬Law { fns with setArgv := fun W n a => setArgvEx_ W n a 1 } := fun q => absurd (setArgv_det q (W0 12) 1 (some (args [[5]])) s0) (by decide +kernel)
theorem setArgv_wrong3 : ¬Law { fns with setArgv := fun W n a => setArgvEx_ W n a 0 } := fun q => absurd (setArgv_det q (W0 0) 1 (some (args [[5]])) s0) (by decide +kernel)
end PyLean.CoreLibs.Sag.Wrong
