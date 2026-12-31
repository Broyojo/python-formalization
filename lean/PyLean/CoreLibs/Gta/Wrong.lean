import PyLean.CoreLibs.Gta.Deep
import PyLean.CoreLibs.Gta.Real

/-! Functions that a person could write in the place of these of Python/getargs.c, and that the laws refuse. The world is that of the difftest. -/

namespace PyLean.CoreLibs.Gta.Wrong

open PyLean.CoreLibs.Gta
open PyLean.CoreLibs.Gta.Real (Val Out R world)

abbrev X : World Nat Out := world {}
/-- Each warning is an error. -/
abbrev Xe : World Nat Out := world { error := true }
/-- 0 is None; 1 to 4 ints; 5 to 8 strs and bytes; 9 a bytearray; 10 to 13 tuples; 14 a list; 15 and 16 dicts; 17 and 18 objects of Python code; 19 the class str; 20 a buffer of such an object -/
def tab : List Val := [.none, .int 5, .int 300, .int (-3), .int 2147483648, .str none [97, 98], .str none [97, 0], .str none [8364], .bytes none [97, 98], .ba [97], .tup none [], .tup none [1], .tup none [5, 1], .tup none [11], .list [1],
  .dict none [], .dict none [(5, 0)], .obj 0 { buffer := some (.val 8) }, .obj 0 { index := some (.exc 1) }, .typ "str", .wrapper 17]
def s0 : R := { cur := none, mem := [], out := { tab := tab } }
def s1 : R := { s0 with cur := some (.out 7) }
/-- In 1 is a buffer that must be released, in 2 one without an object. -/
def sb : R := { s0 with mem := [(1, .buf ⟨some 20, some [97], true⟩), (2, .buf ⟨none, none, true⟩), (3, .num "Py_ssize_t" 2), (4, .room [])] }

/-- `PyArg_ParseTuple((('ab', 5),), "(ii):f", &x, &y)`: the place of the wrong item is told. -/
theorem example_nested : ((parseTuple_ X 20 (cs "(ii):f") [.adr 1, .adr 2] { s0 with out := { tab := tab.set 20 (.tup none [12]) } }).1, (parseTuple_ X 20 (cs "(ii):f") [.adr 1, .adr 2] { s0 with out := { tab := tab.set 20 (.tup none [12]) } }).2.cur) =
    (.no, some (.new "TypeError" (cs "'str' object cannot be interpreted as an integer"))) := by decide +kernel
/-- `PyArg_ParseTuple((('ab', 5),), "(UU):f", &x, &y)` -/
theorem example_place : (parseTuple_ X 20 (cs "(UU):f") [.adr 1, .adr 2] { s0 with out := { tab := tab.set 20 (.tup none [12]) } }).2.cur = some (.new "TypeError" (cs "f() argument 1, item 1 must be str, not int")) := by decide +kernel
instance (fr t) (y : Got Nat × R) (s : R) : Decidable (Fails fr t y s) := inferInstanceAs (Decidable (_ = _))
instance (n a fr t) (y : Got Nat × R) (s : R) : Decidable (Wrong X n a fr t y s) := inferInstanceAs (Decidable (_ = _))
instance (va g j fr) (y : Got Nat × R) (s : R) : Decidable (Done va g j fr y s) := inferInstanceAs (Decidable (_ = _))
/-- The text for one level and no name, with the 2 of the C function for the second item -/
theorem place (msg : B) (t : B) (h : ErrText 1 msg [2] none none t) : t = (b8 "argument 1, item 1" ++ 32 :: msg.take 256).take 511 := by
  obtain ⟨head, used, rfl, _, h2, rfl⟩ := h.2 rfl
  obtain ⟨a, _, _, _, b⟩ := h2 (by decide)
  have : used = [] ∨ used = [2] := by
    cases used with
    | nil => exact .inl rfl
    | cons x l => obtain ⟨r, e⟩ := a; simp at e; exact .inr (by rw [e.1, e.2.1])
  rcases this with rfl | rfl
  · exact absurd b (by decide +kernel)
  · rfl
/-- A world in which nothing of an object must be released, so that its bytes pass -/
abbrev Y : World Nat Out := { X with releases := fun _ _ => false }

theorem checkPositional_wrong1 : ¬Law { fns with checkPositional := fun f n _ ma s => checkPositional_ f n ma ma s } := fun q => absurd ((q.checkPositional (some ['f']) 0 1 2 s0).1 (by decide)) (by decide +kernel)
theorem checkPositional_wrong2 : ¬Law { fns with checkPositional := fun _ n mi ma s => checkPositional_ none n mi ma s } := fun q => absurd ((q.checkPositional (some ['f']) 0 1 2 s0).1 (by decide)) (by decide +kernel)
theorem checkPositional_wrong3 : ¬Law { fns with checkPositional := fun f n mi _ s => checkPositional_ f n mi n s } := fun q => absurd ((q.checkPositional (some ['f']) 3 1 2 s0).2.2 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem checkPositional_wrong4 : ¬Law { fns with checkPositional := fun f n mi ma s => if n = 0 then (true, s) else checkPositional_ f n mi ma s } := fun q => absurd ((q.checkPositional (some ['f']) 0 1 2 s0).1 (by decide)) (by decide +kernel)
theorem unpackStack_wrong1 : ¬Law { fns with unpackStack := fun a f mi ma o s => unpackStack_ a f mi ma o.reverse s } := fun q => absurd ((q.unpackStack (S := Out) [5, 6] (some ['f']) 1 2 [7, 8] s0 (by decide)).1 (by decide) (by decide)) (by decide +kernel)
theorem unpackStack_wrong2 : ¬Law { fns with unpackStack := fun a _ mi ma o s => unpackStack_ a none mi ma o s } := fun q => absurd ((q.unpackStack (S := Out) [5, 6] (some ['f']) 3 3 [7, 8, 9] s0 (by decide)).2.1 (by decide)) (by decide +kernel)
theorem unpackStack_wrong3 : ¬Law { fns with unpackStack := fun a f mi ma _ s => checkPositional_ f a.length mi ma s } := fun q => absurd ((q.unpackStack (S := Out) [5, 6] (some ['f']) 1 2 [7, 8] s0 (by decide)).1 (by decide) (by decide)) (by decide +kernel)
theorem unpackStack_wrong4 : ¬Law { fns with unpackStack := fun a f mi ma o s => (true, (unpackStack_ a f mi ma o s).2) } := fun q => absurd ((q.unpackStack (S := Out) [5, 6] (some ['f']) 3 3 [7, 8, 9] s0 (by decide)).2.1 (by decide)) (by decide +kernel)
theorem unpackArray_wrong1 : ¬Law { fns with unpackArray := fun a f mi ma o s => unpackStack_ a f mi ma o.reverse s } := fun q => absurd ((q.unpackArray (S := Out) [5, 6] (some ['f']) 1 2 [7, 8] s0 (by decide)).1 (by decide) (by decide)) (by decide +kernel)
theorem unpackArray_wrong2 : ¬Law { fns with unpackArray := fun a _ mi ma o s => unpackStack_ a none mi ma o s } := fun q => absurd ((q.unpackArray (S := Out) [5, 6] (some ['f']) 3 3 [7, 8, 9] s0 (by decide)).2.1 (by decide)) (by decide +kernel)
theorem unpackArray_wrong3 : ¬Law { fns with unpackArray := fun a f mi ma _ s => checkPositional_ f a.length mi ma s } := fun q => absurd ((q.unpackArray (S := Out) [5, 6] (some ['f']) 1 2 [7, 8] s0 (by decide)).1 (by decide) (by decide)) (by decide +kernel)
theorem unpackArray_wrong4 : ¬Law { fns with unpackArray := fun a f mi ma o s => (true, (unpackStack_ a f mi ma o s).2) } := fun q => absurd ((q.unpackArray (S := Out) [5, 6] (some ['f']) 3 3 [7, 8, 9] s0 (by decide)).2.1 (by decide)) (by decide +kernel)
theorem unpackTuple_wrong1 : ¬Law { fns with unpackTuple := fun W a f mi ma o s => unpackStack_ (W.items a s) f mi ma o s } := fun q => absurd ((q.unpackTuple X 14 (some ['f']) 0 2 [7, 8] s0 (by decide)).1 rfl) (by decide +kernel)
theorem unpackTuple_wrong2 : ¬Law { fns with unpackTuple := fun W a f mi ma o s => unpackTuple_ W a f mi ma o.reverse s } := fun q => absurd (((q.unpackTuple X 12 (some ['f']) 1 2 [7, 8] s0 (by decide)).2 rfl).1 (by decide) (by decide)) (by decide +kernel)
theorem unpackTuple_wrong3 : ¬Law { fns with unpackTuple := fun W a _ mi ma o s => unpackTuple_ W a none mi ma o s } := fun q => absurd (((q.unpackTuple X 11 (some ['f']) 2 2 [7, 8] s0 (by decide)).2 rfl).2.1 (by decide)) (by decide +kernel)
theorem noKeywords_wrong1 : ¬Law { fns with noKeywords := fun _ _ _ s => (true, s) } := fun q => absurd (((q.noKeywords X ['f'] (some 16) s0).2 16 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noKeywords_wrong2 : ¬Law { fns with noKeywords := fun W f x s => noKeywords_ W [] x s } := fun q => absurd (((q.noKeywords X ['f'] (some 16) s0).2 16 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noKeywords_wrong3 : ¬Law { fns with noKeywords := fun W f x s => if x.isNone then (false, s) else noKeywords_ W f x s } := fun q => absurd ((q.noKeywords X ['f'] none s0).1 rfl) (by decide +kernel)
theorem noKeywords_wrong4 : ¬Law { fns with noKeywords := fun W f x s => (noKeywords_ W f x s |>.1, s) } := fun q => absurd (((q.noKeywords X ['f'] (some 16) s0).2 16 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noKeywords_wrong5 : ¬Law { fns with noKeywords := fun W f x s => if (W.dictExact (x.getD W.none) s) = true then noKeywords_ W f x s else (true, s) } := fun q => absurd (((q.noKeywords X ['f'] (some 12) s0).2 12 rfl).1 rfl) (by decide +kernel)
theorem noPositional_wrong1 : ¬Law { fns with noPositional := fun _ _ _ s => (true, s) } := fun q => absurd (((q.noPositional X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noPositional_wrong2 : ¬Law { fns with noPositional := fun W f x s => noPositional_ W [] x s } := fun q => absurd (((q.noPositional X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noPositional_wrong3 : ¬Law { fns with noPositional := fun W f x s => if x.isNone then (false, s) else noPositional_ W f x s } := fun q => absurd ((q.noPositional X ['f'] none s0).1 rfl) (by decide +kernel)
theorem noPositional_wrong4 : ¬Law { fns with noPositional := fun W f x s => (noPositional_ W f x s |>.1, s) } := fun q => absurd (((q.noPositional X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noPositional_wrong5 : ¬Law { fns with noPositional := fun W f x s => if (W.tupleExact (x.getD W.none) s) = true then noPositional_ W f x s else (true, s) } := fun q => absurd (((q.noPositional X ['f'] (some 15) s0).2 15 rfl).1 rfl) (by decide +kernel)
theorem noKwnames_wrong1 : ¬Law { fns with noKwnames := fun _ _ _ s => (true, s) } := fun q => absurd (((q.noKwnames X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noKwnames_wrong2 : ¬Law { fns with noKwnames := fun W f x s => noKwnames_ W [] x s } := fun q => absurd (((q.noKwnames X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem noKwnames_wrong3 : ¬Law { fns with noKwnames := fun W f x s => if x.isNone then (false, s) else noKwnames_ W f x s } := fun q => absurd ((q.noKwnames X ['f'] none s0).1 rfl) (by decide +kernel)
theorem noKwnames_wrong4 : ¬Law { fns with noKwnames := fun W f x s => (noKwnames_ W f x s |>.1, s) } := fun q => absurd (((q.noKwnames X ['f'] (some 12) s0).2 12 rfl).2.2 rfl (by decide)) (by decide +kernel)
theorem validate_wrong1 : ¬Law { fns with validate := fun _ _ s => (true, s) } := fun q => absurd ((q.validate X 12 s0).1 rfl) (by decide +kernel)
theorem validate_wrong2 : ¬Law { fns with validate := fun W x s => if W.isDict x s = false then (true, s) else validateKeywords_ W x s } := fun q => absurd ((q.validate X 12 s0).1 rfl) (by decide +kernel)
theorem validate_wrong3 : ¬Law { fns with validate := fun W x s => if W.isDict x s = false then validateKeywords_ W x s else (true, s) } := fun q => absurd ((q.validate X 16 { s0 with out := { tab := tab.set 5 (.int 1) } }).2.2 rfl ⟨5, by decide, rfl⟩) (by decide +kernel)
theorem validate_wrong4 : ¬Law { fns with validate := fun W x s => if (W.keys x s).length = 0 then validateKeywords_ W x s else (false, s) } := fun q => absurd ((q.validate X 16 s0).2.1 rfl (by decide)) (by decide +kernel)
theorem badArgument_wrong1 : ¬Law { fns with badArgument := fun W f d e x s => s.format "TypeError" (f ++ cs "() " ++ d ++ cs " must be " ++ e ++ cs ", not " ++ typeName W x s) } := fun q => absurd (q.badArgument X ['f'] ['d'] (List.replicate 60 'e') 1 s0) (by decide +kernel)
theorem badArgument_wrong2 : ¬Law { fns with badArgument := fun W f d e x s => s.format "TypeError" (cutUtf8 200 f ++ cs "() " ++ cutUtf8 200 d ++ cs " must be " ++ cutUtf8 50 e ++ cs ", not " ++ cutUtf8 50 (W.tpName x s)) } := fun q => absurd (q.badArgument X ['f'] ['d'] ['e'] 0 s0) (by decide +kernel)
theorem badArgument_wrong3 : ¬Law { fns with badArgument := fun W f _ e x s => badArgument_ W f [] e x s } := fun q => absurd (q.badArgument X ['f'] ['d'] ['e'] 1 s0) (by decide +kernel)
theorem badArgument_wrong4 : ¬Law { fns with badArgument := fun W _ d e x s => badArgument_ W [] d e x s } := fun q => absurd (q.badArgument X ['f'] ['d'] ['e'] 1 s0) (by decide +kernel)
theorem converterr_wrong1 : ¬Law { fns with converterr := fun W n e x s => mustBe n e (called W x s) } := fun q => absurd ((q.converterr X 256 ['(', 'x'] 1 s0).1 _ rfl) (by decide +kernel)
theorem converterr_wrong2 : ¬Law { fns with converterr := fun W n e _ s => converterr_ W n e W.none s } := fun q => absurd ((q.converterr X 256 ['x'] 1 s0).2 (by simp)) (by decide +kernel)
theorem converterr_wrong3 : ¬Law { fns with converterr := fun W _ e x s => converterr_ W 256 e x s } := fun q => absurd ((q.converterr X 10 ['x'] 1 s0).2 (by simp)) (by decide +kernel)
theorem converterr_wrong4 : ¬Law { fns with converterr := fun W n e x s => snp n (b8 "must be " ++ utf8 e ++ b8 ", not " ++ utf8 (typeName W x s)) } := fun q => absurd ((q.converterr X 256 (List.replicate 60 'e') 1 s0).2 (by simp [List.replicate])) (by decide +kernel)
theorem convertcharerr_wrong1 : ¬Law { fns with convertcharerr := fun n e w _ => convertcharerr_ n e w 1 } := fun q => absurd (q.convertcharerr 256 ['e'] ['w'] 2) (by decide +kernel)
theorem convertcharerr_wrong2 : ¬Law { fns with convertcharerr := fun n e w l => convertcharerr_ n w e l } := fun q => absurd (q.convertcharerr 256 ['e'] ['w'] 2) (by decide +kernel)
theorem convertcharerr_wrong3 : ¬Law { fns with convertcharerr := fun _ e w l => convertcharerr_ 256 e w l } := fun q => absurd (q.convertcharerr 10 ['e'] ['w'] 2) (by decide +kernel)
theorem cleanupPtr_wrong1 : ¬Law { fns with cleanupPtr := fun _ s => s } := fun q => absurd (q.cleanupPtr (O := Nat) (S := Out) 1 s0) (by decide +kernel)
theorem cleanupPtr_wrong2 : ¬Law { fns with cleanupPtr := fun p s => s.put p .released } := fun q => absurd (q.cleanupPtr (O := Nat) (S := Out) 1 s0) (by decide +kernel)
theorem cleanupPtr_wrong3 : ¬Law { fns with cleanupPtr := fun p s => s.put (p + 1) .null } := fun q => absurd (q.cleanupPtr (O := Nat) (S := Out) 1 s0) (by decide +kernel)
theorem cleanupBuffer_wrong1 : ¬Law { fns with cleanupBuffer := fun _ _ s => s } := fun q => absurd ((q.cleanupBuffer X 1 sb).1 ⟨some 20, some [97], true⟩ (by decide) (by decide +kernel) (by decide)) (by decide +kernel)
theorem cleanupBuffer_wrong2 : ¬Law { fns with cleanupBuffer := fun _ p s => s.put p .released } := fun q => absurd ((q.cleanupBuffer X 1 sb).1 ⟨some 20, some [97], true⟩ (by decide) (by decide +kernel) (by decide)) (by decide +kernel)
theorem cleanupBuffer_wrong3 : ¬Law { fns with cleanupBuffer := fun W p s => match s.get p with | .buf b => (W.release b s).put p .released | _ => s } := fun q => absurd ((q.cleanupBuffer X 2 sb).2 (.inr (by intro b h; have : (Cell.buf ⟨none, none, true⟩ : Cell Nat) = .buf b := h; cases this; rfl))) (by decide +kernel)
theorem cleanupBuffer_wrong4 : ¬Law { fns with cleanupBuffer := fun W p s => match s.get p with | .buf b => W.release b s | _ => s } := fun q => absurd ((q.cleanupBuffer X 1 sb).1 ⟨some 20, some [97], true⟩ (by decide) (by decide +kernel) (by decide)) (by decide +kernel)
theorem addcleanup_wrong1 : ¬Law { fns with addcleanup := fun e fr => e :: fr } := fun q => absurd (q.addcleanup (.ptr 1) [.ptr 2]) (by decide +kernel)
theorem addcleanup_wrong2 : ¬Law { fns with addcleanup := fun _ fr => fr } := fun q => absurd (q.addcleanup (.ptr 1) [.ptr 2]) (by decide +kernel)
theorem addcleanup_wrong3 : ¬Law { fns with addcleanup := fun e _ => [e] } := fun q => absurd (q.addcleanup (.ptr 1) [.ptr 2]) (by decide +kernel)
theorem cleanreturn_wrong1 : ¬Law { fns with cleanreturn := fun _ r _ s => (r, s) } := fun q => absurd ((q.cleanreturn X [.ptr 1, .buf 1] sb).2) (by decide +kernel)
theorem cleanreturn_wrong2 : ¬Law { fns with cleanreturn := fun W r fr s => (r, (cleanreturn_ W false fr s).2) } := fun q => absurd ((q.cleanreturn X [.ptr 1, .buf 1] sb).1) (by decide +kernel)
theorem cleanreturn_wrong3 : ¬Law { fns with cleanreturn := fun W r fr s => cleanreturn_ W r fr.reverse s } := fun q => absurd ((q.cleanreturn X [.ptr 1, .buf 1] sb).2) (by decide +kernel)
theorem cleanreturn_wrong4 : ¬Law { fns with cleanreturn := fun W r fr s => cleanreturn_ W r (fr.take 1) s } := fun q => absurd ((q.cleanreturn X [.ptr 1, .conv 3 2] sb).2) (by decide +kernel)
theorem cleanreturn_wrong5 : ¬Law { fns with cleanreturn := fun W r fr s => (true, (cleanreturn_ W r fr s).2) } := fun q => absurd ((q.cleanreturn X [.ptr 1] sb).2) (by decide +kernel)
theorem getbuffer_wrong1 : ¬Law { fns with getbuffer := fun W x p s => match W.getBuffer x true p s with | (.error e, s) => (.error (cs "bytes-like object"), { s with cur := some e }) | (.ok b, s) => (.ok b, s) } := fun q => absurd ((q.getbuffer X 8 1 s0).2 _ _ rfl) (by decide +kernel)
theorem getbuffer_wrong2 : ¬Law { fns with getbuffer := fun W x p s => match getbuffer_ W x p s with | (.error m, s) => (.error m, s.clear) | r => r } := fun q => absurd ((q.getbuffer X 1 1 s0).1 _ _ rfl) (by decide +kernel)
theorem getbuffer_wrong3 : ¬Law { fns with getbuffer := fun W x p s => match getbuffer_ W x p s with | (.error _, s) => (.error (cs "bytes"), s) | r => r } := fun q => absurd ((q.getbuffer X 1 1 s0).1 _ _ rfl) (by decide +kernel)
theorem convertbuffer_wrong1 : ¬Law { fns with convertbuffer := fun W x p s => match getbuffer_ W x 0 (s.put p .null) with | (.error m, s) => (.error m, s) | (.ok v, s) => (.ok (v.data.getD []), s.put p (.str x (v.data.getD []))) } := fun q => absurd ((q.convertbuffer X 9 1 s0).1 rfl) (by decide +kernel)
theorem convertbuffer_wrong2 : ¬Law { fns with convertbuffer := fun W x p s => convertbuffer_ { W with release := fun _ s => s } x p s } := fun q => absurd (((q.convertbuffer Y 17 1 s0).2 rfl |>.2 _ _ rfl).1 _ rfl) (by decide +kernel)
theorem convertbuffer_wrong3 : ¬Law { fns with convertbuffer := fun W x p s => match convertbuffer_ W x p s with | (.error m, _) => (.error m, s) | r => r } := fun q => absurd ((q.convertbuffer X 9 1 s0).1 rfl) (by decide +kernel)
theorem convertbuffer_wrong4 : ¬Law { fns with convertbuffer := fun W x p s => match convertbuffer_ W x p s with | (.ok _, s) => (.ok [], s) | r => r } := fun q => absurd (((q.convertbuffer X 8 1 s0).2 rfl |>.2 _ _ rfl).1 _ rfl) (by decide +kernel)
theorem simple_wrong1 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'i' then intCall (W.asLong a s) (errSet { k with f := k.f.tail }) fun v s => done { { k with f := k.f.tail } with va := k.va.tail } (s.put (adr k.va) (.num "int" v)) else simple_ W n a k s } := fun q => absurd ((q.simple X 256 4 [.adr 1] [] s0).small 'i' "int" (-2147483648) 2147483647 "signed integer" [] (by decide) |>.2 2147483648 s0 rfl |>.2 (by decide) |>.2.1 (by decide)) (by decide +kernel)
theorem simple_wrong2 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'b' then small_ W a "unsigned char" (fun _ => false) "" (· > 255) "unsigned byte integer is greater than maximum" { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 3 [.adr 1] [] s0).small 'b' "unsigned char" 0 255 "unsigned byte integer" [] (by decide) |>.2 (-3) s0 rfl |>.2 (by decide) |>.1 (by decide)) (by decide +kernel)
theorem simple_wrong3 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'b' then small_ W a "unsigned char" (· < 0) "unsigned byte integer is less than minimum" (· > 300) "unsigned byte integer is greater than maximum" { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 2 [.adr 1] [] s0).small 'b' "unsigned char" 0 255 "unsigned byte integer" [] (by decide) |>.2 300 s0 rfl |>.2 (by decide) |>.2.1 (by decide)) (by decide +kernel)
theorem simple_wrong4 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'B' then bits_ { W with warn := fun _ _ _ s => (.ok (), s) } a "unsigned char" 1 { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple Xe 256 2 [.adr 1] [] s0).bits 'B' "unsigned char" 1 [] (by decide) |>.2 (44, 8) s0 (by decide +kernel) |>.2 (by decide) |>.1 (.new "DeprecationWarning" (cs "integer value out of range")) _ rfl) (by decide +kernel)
theorem simple_wrong5 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 's' then unitS { W with asUtf8 := fun o s => match W.asUtf8 o s with | (.ok b, s) => (.ok (b.takeWhile (· ≠ 0)), s) | r => r } n a false { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 6 [.adr 1] [] s0).text 's' [] (.inl rfl) (by intro c g h; cases h) |>.2 (by decide) |>.1 rfl |>.2 [97, 0] s0 rfl |>.1 (by decide)) (by decide +kernel)
theorem simple_wrong6 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'z' then unitS W n a false { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 0 [.adr 1] [] s0).text 'z' [] (.inr rfl) (by intro c g h; cases h) |>.1 rfl rfl) (by decide +kernel)
theorem simple_wrong7 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'y' then unitY { W with releases := fun _ _ => false } n a { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 9 [.adr 1] [] s0).bytes [] (by intro c g h; cases h) |>.1 rfl) (by decide +kernel)
theorem simple_wrong8 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 's' then unitS { W with asUtf8 := fun o s => (.ok (W.chars o s), s) } n a false { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 7 [.adr 1, .adr 2] [] s0).textHash 's' [] (.inl rfl) |>.2 (by decide) |>.1 rfl |>.2 [226, 130, 172] s0 rfl) (by decide +kernel)
theorem simple_wrong9 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'O' then done ⟨k.f.tail.tail, k.va.tail.tail, k.fr⟩ (s.put (adr k.va.tail) (.obj a)) else simple_ W n a k s } := fun q => absurd ((q.simple X 256 1 [.typ 19, .adr 1] [] s0).ofClass [] 19 [.adr 1] rfl |>.2 rfl) (by decide +kernel)
theorem simple_wrong10 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'O' then unitO { W with convert := fun f o p s => match W.convert f o p s with | (r, s) => (if r = 0x20000 then 1 else r, s) } n a { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 1 [.conv 3, .adr 1] [] s0).convert [] 3 [.adr 1] rfl _ _ rfl |>.2.1 rfl) (by decide +kernel)
theorem simple_wrong11 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'k' then bits_ W a "unsigned long" 8 { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 5 [.adr 1] [] s0).bitsLong 'k' "unsigned long" [] (by decide) |>.1 rfl) (by decide +kernel)
theorem simple_wrong12 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'p' then done { { k with f := k.f.tail } with va := k.va.tail } (s.put (adr k.va) (.num "int" 1)) else simple_ W n a k s } := fun q => absurd ((q.simple X 256 0 [.adr 1] [] s0).truth [] |>.2 false s0 rfl) (by decide +kernel)
theorem simple_wrong13 : ¬Law { fns with simple := fun W n a k s => simple_ W n a { k with fr := [] } s } := fun q => absurd ((q.simple X 256 8 [.adr 1] [.ptr 9] s0).bytesStar [] |>.2 _ _ rfl) (by decide +kernel)
theorem simple_wrong14 : ¬Law { fns with simple := fun W n a k s => if k.f.headD '\x00' = 'e' then unitE { W with bytesOf := fun o s => (W.bytesOf o s).take 1 } n a { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.simple X 256 5 [.adr 0, .adr 4, .adr 3] [] sb).encHash 's' [] (.inl rfl) |>.2 (by decide) |>.2.1 (by decide) rfl |>.2 _ _ rfl |>.2 rfl |>.2 (by decide) |>.2 (by decide +kernel) 2 (by decide +kernel) |>.1 (by decide +kernel)) (by decide +kernel)
theorem tuple_wrong1 : ¬Law { fns with tuple := fun W n item a k s => items_ item 0 (W.items a s) k s } := fun q => absurd ((q.tuple X 256 (item_ X 256 5) 12 ⟨cs "i)", [.adr 1, .adr 2], []⟩ s0).1 rfl |>.1 (by decide +kernel)) (by decide +kernel)
theorem tuple_wrong2 : ¬Law { fns with tuple := fun W n item a k s => tuple_ { W with warn := fun _ _ _ s => (.ok (), s) } n item a k s } := fun q => absurd ((q.tuple Xe 256 (item_ Xe 256 5) 14 ⟨cs "O)", [.adr 1, .adr 2], []⟩ s0).2 rfl |>.2 (by decide) |>.2 (by decide +kernel) |>.1 (.new "DeprecationWarning" (cs "argument must be 1-item tuple, not list")) s0 rfl) (by decide +kernel)
theorem tuple_wrong3 : ¬Law { fns with tuple := fun W n item a k s => tuple_ { W with isStr := fun _ _ => false } n item a k s } := fun q => absurd ((q.tuple X 256 (item_ X 256 5) 5 ⟨cs "ii)", [.adr 1, .adr 2], []⟩ s0).2 rfl |>.1 (by decide)) (by decide +kernel)
theorem tuple_wrong4 : ¬Law { fns with tuple := fun W n item a k s => match tuple_ W n item a k s with | (.bad m fr, s) => (.bad { m with levels := m.levels.map (· + 1) } fr, s) | r => r } := fun q => absurd ((q.tuple X 256 (item_ X 256 5) 12 ⟨cs "UU)", [.adr 1, .adr 2], []⟩ s0).1 rfl |>.2 (by decide +kernel) |>.2 _ _ rfl |>.1 _ _ _ rfl) (by decide +kernel)
theorem tuple_wrong5 : ¬Law { fns with tuple := fun W n item a k s => match tuple_ W n item a k s with | (.bad m fr, s) => (.bad { m with levels := [] } fr, s) | r => r } := fun q => absurd ((q.tuple X 256 (item_ X 256 5) 12 ⟨cs "UU)", [.adr 1, .adr 2], []⟩ s0).1 rfl |>.2 (by decide +kernel) |>.2 _ _ rfl |>.1 _ _ _ rfl) (by decide +kernel)
theorem item_wrong1 : ¬Law { fns with item := fun W n d a k s => if k.f.headD '\x00' = '(' then tuple_ W n (item_ W n (d - 1)) a { k with f := k.f.tail } s else simple_ W n a k s } := fun q => absurd ((q.item X 256 1 11 (cs "(i)") [.adr 1, .adr 2] [] s0).2 _ rfl (by decide +kernel) |>.1 ⟨[')'], [.adr 2], []⟩ (s0.put 1 (.num "int" 5)) (by decide +kernel)) (by decide +kernel)
theorem item_wrong2 : ¬Law { fns with item := fun W n _ a k s => simple_ W n a k s } := fun q => absurd ((q.item X 256 1 11 (cs "(i)") [.adr 1, .adr 2] [] s0).2 _ rfl (by decide +kernel) |>.1 ⟨[')'], [.adr 2], []⟩ (s0.put 1 (.num "int" 5)) (by decide +kernel)) (by decide +kernel)
theorem item_wrong3 : ¬Law { fns with item := fun W n d a k s => match item_ W n d a k s with | (.bad m _, s) => (.bad m [], s) | (.ok k, s) => (.ok { k with va := k.va.tail }, s) } := fun q => absurd ((q.item X 256 0 1 (cs "i") [.adr 1, .adr 2] [] s0).1 (by decide)) (by decide +kernel)
theorem item_wrong4 : ¬Law { fns with item := fun W n d a k s => match item_ W n d a k s with | (.bad _ fr, s) => (.ok { k with fr := fr }, s) | r => r } := fun q => absurd ((q.item X 256 1 1 (cs "(i)") [.adr 1, .adr 2] [] s0).2 _ rfl (by decide +kernel) |>.2 ⟨b8 "must be 1-item tuple, not int", []⟩ [] s0 (by decide +kernel)) (by decide +kernel)
theorem impl_wrong1 : ¬Law { fns with impl := fun W n c a f va o s => impl_ W n c a (f.filter (· ≠ '|')) va o s } := fun q => absurd (((q.impl X 256 none [] (cs "|i") [.adr 1] false s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.2 (by decide) (by decide) |>.1 (.inr ⟨'|', rfl, by decide⟩)) (by decide +kernel)
theorem impl_wrong2 : ¬Law { fns with impl := fun W n c a f va o s => impl_ W n c a (f.takeWhile (· ≠ ':')) va o s } := fun q => absurd (((q.impl X 256 none [] (cs "i:f") [.adr 1] false s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem impl_wrong3 : ¬Law { fns with impl := fun W n c a f va o s => impl_ W n c a (f.takeWhile (· ≠ ';')) va o s } := fun q => absurd (((q.impl X 256 none [] (cs "i;m") [.adr 1] false s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.1 _ rfl) (by decide +kernel)
theorem impl_wrong4 : ¬Law { fns with impl := fun W n c a f va o s => impl_ W n c a f va o s |>.1 |> fun r => (r, s) } := fun q => absurd (((q.impl X 256 none [1] (cs "i:f") [.adr 1] false s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.2 (by decide) (by decide) |>.2 _ _ rfl |>.1 (.inr ⟨':', rfl, by decide⟩)) (by decide +kernel)
theorem impl_wrong5 : ¬Law { fns with impl := fun W n c a f va o s => match impl_ W n c a f va o s with | (.fatal _, s) => (.no, s) | r => r } := fun q => absurd ((q.impl X 256 none [1] (cs "(i") [.adr 1] false s0).1 _ rfl) (by decide +kernel)
theorem impl_wrong6 : ¬Law { fns with impl := fun W n c a f va o s => if f = cs "i-" then (.yes, (impl_ W n c a (cs "i") va o s).2) else impl_ W n c a f va o s } := fun q => absurd (((q.impl X 256 none [1] (cs "i-") [.adr 1] false s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.2 (by decide) (by decide) |>.2 _ _ rfl |>.2 (by rintro (h | ⟨c, h, h'⟩) <;> cases h; revert h'; decide)) (by decide +kernel)
theorem impl_wrong7 : ¬Law { fns with impl := fun W n c a f va _ s => impl_ W n c a f va false s } := fun q => absurd (((q.impl X 256 (some 1) [] (cs "") [] true s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.2 (by decide)) (by decide +kernel)
theorem vgetargs1_wrong1 : ¬Law { fns with vgetargs1 := fun W n a f va _ s => vgetargs1_ W n a f va false s } := fun q => absurd ((q.vgetargs1 X 256 (some 1) (cs "i") [.adr 1] s0).1) (by decide +kernel)
theorem vgetargs1_wrong2 : ¬Law { fns with vgetargs1 := fun W n a f va o s => impl_ W n a (W.items (a.getD W.none) s) f va o s } := fun q => absurd (((q.vgetargs1 X 256 (some 14) (cs "i") [.adr 1] s0).2.2 _ rfl).1 rfl) (by decide +kernel)
theorem vgetargs1_wrong3 : ¬Law { fns with vgetargs1 := fun W n a f va o s => if a.isNone then (.yes, s) else vgetargs1_ W n a f va o s } := fun q => absurd ((q.vgetargs1 X 256 none (cs "i") [.adr 1] s0).2.1 rfl) (by decide +kernel)
theorem vgetargs1_wrong4 : ¬Law { fns with vgetargs1 := fun W n a f va o s => vgetargs1_ W 1 a f va o s } := fun q => absurd (((q.vgetargs1 X 256 (some 11) (cs "U") [.adr 1] s0).2.2 _ rfl).2 rfl) (by decide +kernel)
theorem parse_wrong1 : ¬Law { fns with parse := fun W a f va s => vgetargs1_ W 256 a f va false s } := fun q => absurd (((q.parse X (some 10) (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.2 (by decide)) (by decide +kernel)
theorem parse_wrong2 : ¬Law { fns with parse := fun W a f va s => (.yes, (parse_ W a f va s).2) } := fun q => absurd (((q.parse X (some 10) (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.2 (by decide)) (by decide +kernel)
theorem parse_wrong3 : ¬Law { fns with parse := fun W a f va s => parse_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd (((q.parse X none (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.2.1 rfl rfl |>.1 rfl) (by decide +kernel)
theorem parse_wrong4 : ¬Law { fns with parse := fun W a f va s => if a.isNone then (.no, s) else parse_ W a f va s } := fun q => absurd (((q.parse X none (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.1 rfl) (by decide +kernel)
theorem parseSizeT_wrong1 : ¬Law { fns with parseSizeT := fun W a f va s => vgetargs1_ W 256 a f va false s } := fun q => absurd (((q.parseSizeT X (some 10) (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.2 (by decide)) (by decide +kernel)
theorem parseSizeT_wrong2 : ¬Law { fns with parseSizeT := fun W a f va s => (.yes, (parse_ W a f va s).2) } := fun q => absurd (((q.parseSizeT X (some 10) (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.2 (by decide)) (by decide +kernel)
theorem parseSizeT_wrong3 : ¬Law { fns with parseSizeT := fun W a f va s => parse_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd (((q.parseSizeT X none (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.2.1 rfl rfl |>.1 rfl) (by decide +kernel)
theorem parseSizeT_wrong4 : ¬Law { fns with parseSizeT := fun W a f va s => if a.isNone then (.no, s) else parse_ W a f va s } := fun q => absurd (((q.parseSizeT X none (cs "") [] s0).2 _ rfl).2 (.inl (by decide)) |>.1 rfl |>.1 rfl |>.1 rfl) (by decide +kernel)
theorem parseTuple_wrong1 : ¬Law { fns with parseTuple := fun W a f va s => vgetargs1_ W 256 (some a) f va true s } := fun q => absurd ((((q.parseTuple X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem parseTuple_wrong2 : ¬Law { fns with parseTuple := fun W a f va s => impl_ W 256 (some a) (W.items a s) f va false s } := fun q => absurd ((q.parseTuple X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem parseTuple_wrong3 : ¬Law { fns with parseTuple := fun W a f va s => ((parseTuple_ W a f va s).1, s) } := fun q => absurd ((q.parseTuple X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem parseTuple_wrong4 : ¬Law { fns with parseTuple := fun W a f va s => parseTuple_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd ((((q.parseTuple X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem parseTupleSizeT_wrong1 : ¬Law { fns with parseTupleSizeT := fun W a f va s => vgetargs1_ W 256 (some a) f va true s } := fun q => absurd ((((q.parseTupleSizeT X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem parseTupleSizeT_wrong2 : ¬Law { fns with parseTupleSizeT := fun W a f va s => impl_ W 256 (some a) (W.items a s) f va false s } := fun q => absurd ((q.parseTupleSizeT X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem parseTupleSizeT_wrong3 : ¬Law { fns with parseTupleSizeT := fun W a f va s => ((parseTuple_ W a f va s).1, s) } := fun q => absurd ((q.parseTupleSizeT X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem parseTupleSizeT_wrong4 : ¬Law { fns with parseTupleSizeT := fun W a f va s => parseTuple_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd ((((q.parseTupleSizeT X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem vaParse_wrong1 : ¬Law { fns with vaParse := fun W a f va s => vgetargs1_ W 256 (some a) f va true s } := fun q => absurd ((((q.vaParse X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem vaParse_wrong2 : ¬Law { fns with vaParse := fun W a f va s => impl_ W 256 (some a) (W.items a s) f va false s } := fun q => absurd ((q.vaParse X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem vaParse_wrong3 : ¬Law { fns with vaParse := fun W a f va s => ((parseTuple_ W a f va s).1, s) } := fun q => absurd ((q.vaParse X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem vaParse_wrong4 : ¬Law { fns with vaParse := fun W a f va s => parseTuple_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd ((((q.vaParse X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem vaParseSizeT_wrong1 : ¬Law { fns with vaParseSizeT := fun W a f va s => vgetargs1_ W 256 (some a) f va true s } := fun q => absurd ((((q.vaParseSizeT X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem vaParseSizeT_wrong2 : ¬Law { fns with vaParseSizeT := fun W a f va s => impl_ W 256 (some a) (W.items a s) f va false s } := fun q => absurd ((q.vaParseSizeT X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem vaParseSizeT_wrong3 : ¬Law { fns with vaParseSizeT := fun W a f va s => ((parseTuple_ W a f va s).1, s) } := fun q => absurd ((q.vaParseSizeT X 14 (cs "i") [.adr 1] s0).1 rfl) (by decide +kernel)
theorem vaParseSizeT_wrong4 : ¬Law { fns with vaParseSizeT := fun W a f va s => parseTuple_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd ((((q.vaParseSizeT X 10 (cs "i:f") [.adr 1] s0).2 rfl).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.1 (by decide) |>.2 rfl) (by decide +kernel)
theorem parseStack_wrong1 : ¬Law { fns with parseStack := fun W a f va s => impl_ W 256 none (a.take 1) f va false s } := fun q => absurd (((q.parseStack X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
theorem parseStack_wrong2 : ¬Law { fns with parseStack := fun W a f va s => ((parseStack_ W a f va s).1, s) } := fun q => absurd (((q.parseStack X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
theorem parseStack_wrong3 : ¬Law { fns with parseStack := fun W a f va s => parseStack_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd (((q.parseStack X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
theorem parseArray_wrong1 : ¬Law { fns with parseArray := fun W a f va s => impl_ W 256 none (a.take 1) f va false s } := fun q => absurd (((q.parseArray X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
theorem parseArray_wrong2 : ¬Law { fns with parseArray := fun W a f va s => ((parseStack_ W a f va s).1, s) } := fun q => absurd (((q.parseArray X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
theorem parseArray_wrong3 : ¬Law { fns with parseArray := fun W a f va s => parseStack_ W a (f.takeWhile (· ≠ ':')) va s } := fun q => absurd (((q.parseArray X [1, 2] (cs "i:f") [.adr 1] s0).2 _ rfl).2 (.inl (by decide)) |>.2 rfl |>.2.1 (by decide) (by decide) |>.2 rfl) (by decide +kernel)
/-- the message of the format; the name; a '(' at the begin; the place; an exception that is set -/
theorem seterror_wrong1 : ¬Law { fns with seterror := fun i m l f _ s => seterror_ i m l f none s } := fun q => by
  obtain ⟨t, h, _, h1⟩ := (q.seterror (O := Nat) (S := Out) 1 [97] [] none (some ['m']) s0).2 rfl
  have h1 := h1 (by simp); rw [h.1 _ rfl] at h1; exact absurd h1 (by decide +kernel)
theorem seterror_wrong2 : ¬Law { fns with seterror := fun i m l _ g s => seterror_ i m l none g s } := fun q => by
  obtain ⟨t, h, _, h1⟩ := (q.seterror (O := Nat) (S := Out) 0 [97] [] (some ['f']) none s0).2 rfl
  obtain ⟨head, used, rfl, a, _, rfl⟩ := h.2 rfl
  have h1 := h1 (by simp); rw [a rfl] at h1; exact absurd h1 (by decide +kernel)
theorem seterror_wrong3 : ¬Law { fns with seterror := fun i m l f g s => seterror_ i (97 :: m) l f g s } := fun q => by
  obtain ⟨t, h, h1, _⟩ := (q.seterror (O := Nat) (S := Out) 1 [40] [] none (some ['m']) s0).2 rfl
  have h1 := h1 ⟨_, rfl⟩; rw [h.1 _ rfl] at h1; exact absurd h1 (by decide +kernel)
theorem seterror_wrong4 : ¬Law { fns with seterror := fun i m l f g s => seterror_ i m (l.map (· + 1)) f g s } := fun q => by
  obtain ⟨t, h, _, h1⟩ := (q.seterror (O := Nat) (S := Out) 1 [97] [2] none none s0).2 rfl
  have h1 := h1 (by simp); rw [place _ _ h] at h1; exact absurd h1 (by decide +kernel)
theorem seterror_wrong5 : ¬Law { fns with seterror := fun i m l f g s => seterror_ i m l f g s.clear } := fun q => absurd ((q.seterror (O := Nat) (S := Out) 1 [97] [] none none s1).1 (by decide)) (by decide +kernel)
end PyLean.CoreLibs.Gta.Wrong
namespace PyLean.CoreLibs.Gta
/-- Object 1 is a tuple of one object of a class with this name; the unit is `s`, as in time.strftime() with `U`. -/
def named (nm : T) : Real.R := (parseTuple_ (Real.world { names := [nm] }) 1 (cs "s:f") [.adr 1] { cur := none, mem := [], out := { tab := [.none, .tup none [2], .obj 0 {}] } }).2
/-- An argument of a wrong type is a TypeError, whatever the name of its class is. -/
def TypeNameTold : Prop := ∀ nm : T, ∃ t, (named nm).cur = some (.new "TypeError" t)
theorem typeNameTold_refuted : ¬TypeNameTold := fun h => by
  obtain ⟨t, h⟩ := h (List.replicate 49 'a' ++ ['\u00e9'])
  have : (match (named (List.replicate 49 'a' ++ ['\u00e9'])).cur with | some (.undecodable _) => true | _ => false) = true := by decide +kernel
  rw [h] at this; cases this
end PyLean.CoreLibs.Gta
