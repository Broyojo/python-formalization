import PyLean.TextLibs.Chs.Pair
import PyLean.TextLibs.Bom.Model
import PyLean.UnicodeObj.CodecsWrap

/-! Lib/encodings/charmap.py, hex_codec.py, base64_codec.py, quopri_codec.py, rot_13.py and undefined.py, CPython 3.15.2: the mirrors with their laws. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### charmap.py -/

/-- The arguments of IncrementalEncoder(errors='strict', mapping=None) and of the stream classes, which have a stream before them -/
structure ChcInit where
  self : V
  stream : List V := []
  errors : Option V
  mapping : Option V
/-- __init__ of the four classes (:25-27, :33-35, :42-44, :51-53); c is the class of codecs. -/
def chcInit (c : String) (a : ChcInit) : L V := do let e := dflt a.errors (st "strict"); let m := dflt a.mapping .none; let _ ← fn (c ++ ".__init__") (a.self :: (a.stream ++ [e])) []; let _ ← sets a.self "mapping" m; return V.none
def ChcInitAt (c : String) (a : ChcInit) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.errors (st "strict") e → ∀ m, Arg a.mapping .none m → On (w.ask (c ++ ".__init__") (a.self :: (a.stream ++ [e])) s []) y fun _ s => Put a.self "mapping" m w s y fun s => y = (.ok (V.none), s)
theorem chcInit_iff {c a w s y} : ChcInitAt c a w s y ↔ Gives (chcInit c a) w s y := by
  unfold ChcInitAt chcInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- encode(self, input, final=False) (:29-30) and decode() (:37-38): f(input, self.errors, self.mapping)[0]; a is self, input and final, here and in the other incremental methods. -/
def chcStep (f : String) (a : V × V × Option V) : L V := do let e ← rd a.1 "errors"; let m ← rd a.1 "mapping"; let r ← fn f [a.2.1, e, m] []; lift (itemAt r 0) >>= fun x => return x
def ChcStep (f : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "errors" w s y fun e s => ReadP a.1 "mapping" w s y fun m s => On (w.ask f [a.2.1, e, m] s []) y fun r s => ItemAt r 0 w s y fun x s => y = (.ok (x), s)
theorem chcStep_iff {f a w s y} : ChcStep f a w s y ↔ Gives (chcStep f a) w s y := by
  unfold ChcStep chcStep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- StreamWriter.encode(self, input, errors='strict') (:46-47) and StreamReader.decode() (:55-56); f is Codec.encode or Codec.decode, which are the functions of codecs. -/
def chcStream (f : String) (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "strict"); let m ← rd a.1 "mapping"; fn f [a.2.1, e, m] [] >>= fun r => return r
def ChcStream (f : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "strict") e → ReadP a.1 "mapping" w s y fun m s => On (w.ask f [a.2.1, e, m] s []) y fun r s => y = (.ok (r), s)
theorem chcStream_iff {f a w s y} : ChcStream f a w s y ↔ Gives (chcStream f a) w s y := by
  unfold ChcStream chcStream; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)

/-! ### hex_codec.py and base64_codec.py: the two functions and the methods of Codec are zcoCode and zcoMethod of Zco/Model.lean. -/

/-- IncrementalEncoder.encode(self, input, final=False) (hex_codec.py:28-30) and decode() (:33-35) -/
def chcWhole (f : String) (a : V × V × Option V) : L V := do let e ← rd a.1 "errors"; let _ ← zcoStrict e; fn f [a.2.1] [] >>= fun r => return r
def ChcWhole (f : String) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "errors" w s y fun e s => Behind (ZcoStrict e w s) y fun _ s => On (w.ask f [a.2.1] s []) y fun r s => y = (.ok (r), s)
theorem chcWhole_iff {f a w s y} : ChcWhole f a w s y ↔ Gives (chcWhole f a) w s y := by
  unfold ChcWhole chcWhole; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => zcoStrict_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

/-! ### quopri_codec.py -/

/-- quopri.encode has quotetabs=True. -/
def chqKw (enc : Bool) : Names := if enc = true then [(cs "quotetabs", .bool true)] else []
def chqName (enc : Bool) : String := if enc = true then "quopri.encode" else "quopri.decode"
/-- quopri_encode(input, errors='strict') (:10-15) and quopri_decode() (:17-22) -/
def chqCode (enc : Bool) (a : V × Option V) : L V := do let e := dflt a.2 (st "strict"); let _ ← zcoStrict e; let f ← fn "BytesIO" [a.1] []; let g ← fn "BytesIO" [] []; let _ ← fn (chqName enc) [f, g] (chqKw enc); let r ← me g "getvalue" [] []; let n ← lift (lenZ a.1); return V.list [r, .int n]
def ChqCode (enc : Bool) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2 (st "strict") e → Behind (ZcoStrict e w s) y fun _ s => On (w.ask "BytesIO" [a.1] s []) y fun f s => On (w.ask "BytesIO" [] s []) y fun g s => On (w.ask (if enc = true then "quopri.encode" else "quopri.decode") [f, g] s (if enc = true then [(cs "quotetabs", .bool true)] else [])) y fun _ s => MethK g "getvalue" [] [] w s y fun r s => LenZ a.1 w s y fun n s => y = (.ok (V.list [r, .int n]), s)
theorem chqCode_iff {enc a w s y} : ChqCode enc a w s y ↔ Gives (chqCode enc a) w s y := by
  unfold ChqCode chqCode chqName chqKw; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => zcoStrict_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure)
/-- Codec.encode(self, input, errors='strict') (:25-26) and decode() (:27-28) -/
def chqMethod (enc : Bool) (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "strict"); chqCode enc (a.2.1, some e) >>= fun r => return r
def ChqMethod (enc : Bool) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "strict") e → Behind (ChqCode enc (a.2.1, some e) w s) y fun r s => y = (.ok (r), s)
theorem chqMethod_iff {enc a w s y} : ChqMethod enc a w s y ↔ Gives (chqMethod enc a) w s y := by
  unfold ChqMethod chqMethod; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => chqCode_iff) fun _ _ => gives_pure)
/-- IncrementalEncoder.encode(self, input, final=False) (:31-32) and IncrementalDecoder.decode() (:35-36) -/
def chqWhole (enc : Bool) (a : V × V × Option V) : L V := do let e ← rd a.1 "errors"; let r ← chqCode enc (a.2.1, some e); lift (itemAt r 0) >>= fun x => return x
def ChqWhole (enc : Bool) (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "errors" w s y fun e s => Behind (ChqCode enc (a.2.1, some e) w s) y fun r s => ItemAt r 0 w s y fun x s => y = (.ok (x), s)
theorem chqWhole_iff {enc a w s y} : ChqWhole enc a w s y ↔ Gives (chqWhole enc a) w s y := by
  unfold ChqWhole chqWhole; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => chqCode_iff) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure

/-! ### rot_13.py -/

/-- rot13_map (:50-104): the letters of ASCII go on by 13 places, and the other numbers below 256 stand for themselves. -/
def rot13Map : List (Nat × Nat) := (List.range 256).map (fun c => (c, c)) ++
  [(65, 78), (66, 79), (67, 80), (68, 81), (69, 82), (70, 83), (71, 84), (72, 85), (73, 86), (74, 87), (75, 88), (76, 89), (77, 90), (78, 65), (79, 66), (80, 67), (81, 68), (82, 69), (83, 70), (84, 71), (85, 72), (86, 73), (87, 74), (88, 75), (89, 76), (90, 77),
   (97, 110), (98, 111), (99, 112), (100, 113), (101, 114), (102, 115), (103, 116), (104, 117), (105, 118), (106, 119), (107, 120), (108, 121), (109, 122), (110, 97), (111, 98), (112, 99), (113, 100), (114, 101), (115, 102), (116, 103), (117, 104), (118, 105), (119, 106), (120, 107), (121, 108), (122, 109)]
/-- A dict that got these pairs one after the other: the last one of a key counts. -/
def lastOf (m : List (Nat × Nat)) (c : Nat) : Option Nat := (m.reverse.find? fun p => p.1 == c).map (·.2)
/-- str.translate() with this dict: a character that is no key stays. -/
def rotText (t : T) : T := t.map fun c => (lastOf rot13Map c).getD c
/-- The argument input: the characters of a str or of an instance of a subclass, or the name of the class of another object -/
inductive RotIn where
  | text (t : T)
  | other (cls : String)
/-- str.translate(input, rot13_map) -/
def rotStr : RotIn → Py T
  | .text t => .ok (rotText t)
  | .other c => .error (.typeError ("descriptor 'translate' for 'str' objects doesn't apply to a '" ++ PyLean.UnicodeObj.tpCutS 100 c ++ "' object"))
/-- len(input), which comes behind str.translate() -/
def rotLen : RotIn → Nat
  | .text t => t.length
  | .other _ => 0
/-- Codec.encode(self, input, errors='strict') (:14-15) and decode() (:17-18) -/
def rotCode {σ ε : Type} (_self : σ) (i : RotIn) (_errors : Option ε) : Py (T × Nat) := (rotStr i).bind fun t => .ok (t, rotLen i)
/-- IncrementalEncoder.encode(self, input, final=False) (:21-22) and IncrementalDecoder.decode() (:25-26) -/
def rotStep {σ ε : Type} (_self : σ) (i : RotIn) (_final : Option ε) : Py T := rotStr i
/-- A letter of ASCII and the one 13 places on, where behind Z comes A again -/
def rotated (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then 65 + (c - 65 + 13) % 26 else if 97 ≤ c ∧ c ≤ 122 then 97 + (c - 97 + 13) % 26 else c
/-- self and errors are any objects: the law is the same for all. -/
def RotCode (f : {σ ε : Type} → σ → RotIn → Option ε → Py (T × Nat)) : Prop := ∀ (σ ε : Type) (self : σ) (e : Option ε), (∀ t, f self (.text t) e = .ok (t.map rotated, t.length)) ∧
  ∀ c, f self (.other c) e = .error (.typeError ("descriptor 'translate' for 'str' objects doesn't apply to a '" ++ PyLean.UnicodeObj.tpCutS 100 c ++ "' object"))
def RotStep (f : {σ ε : Type} → σ → RotIn → Option ε → Py T) : Prop := ∀ (σ ε : Type) (self : σ) (e : Option ε), (∀ t, f self (.text t) e = .ok (t.map rotated)) ∧
  ∀ c, f self (.other c) e = .error (.typeError ("descriptor 'translate' for 'str' objects doesn't apply to a '" ++ PyLean.UnicodeObj.tpCutS 100 c ++ "' object"))
theorem rot_low : ∀ c < 256, (lastOf rot13Map c).getD c = rotated c := by decide +kernel
theorem rot_keys : ∀ p ∈ rot13Map, p.1 < 256 := by decide +kernel
theorem rot_one (c : Nat) : (lastOf rot13Map c).getD c = rotated c := by
  by_cases h : c < 256
  · exact rot_low c h
  · have : rot13Map.reverse.find? (fun p => p.1 == c) = none := by
      rw [List.find?_eq_none]; intro p hp; have := rot_keys p (List.mem_reverse.1 hp); simp; omega
    unfold lastOf rotated; rw [this, if_neg (by omega), if_neg (by omega)]; rfl
theorem rotText_eq (t : T) : rotText t = t.map rotated := List.map_congr_left fun c _ => rot_one c
theorem rotCode_law : RotCode rotCode := fun _ _ _ _ => ⟨fun t => by rw [← rotText_eq]; rfl, fun _ => rfl⟩
theorem rotStep_law : RotStep rotStep := fun _ _ _ _ => ⟨fun t => by rw [← rotText_eq]; rfl, fun _ => rfl⟩
/-- Twice is as if nothing was done. -/
theorem rotated_twice (c : Nat) : rotated (rotated c) = c := by
  by_cases h : c < 256
  · revert c; decide +kernel
  · have : rotated c = c := by unfold rotated; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, this]
theorem rotated_text (t : T) : (t.map rotated).map rotated = t := by
  rw [List.map_map, show rotated ∘ rotated = id from funext rotated_twice, List.map_id]
/-- getregentry() (:36-46) -/
def rotEntry (_u : Unit) : L V := do let c ← fn "Codec" [] []; let e ← rd c "encode"; let c ← fn "Codec" [] []; let d ← rd c "decode"; fn "codecs.CodecInfo" [] ([(cs "name", st "rot-13"), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast false ++ [(cs "_is_text_encoding", .bool false)]) >>= fun r => return r
def RotEntry (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Codec" [] s []) y fun c s => ReadP c "encode" w s y fun e s => On (w.ask "Codec" [] s []) y fun c s => ReadP c "decode" w s y fun d s => On (w.ask "codecs.CodecInfo" [] s ([(cs "name", st "rot-13"), (cs "encode", e), (cs "decode", d), (cs "incrementalencoder", cls "IncrementalEncoder"), (cs "incrementaldecoder", cls "IncrementalDecoder")] ++ zcoLast false ++ [(cs "_is_text_encoding", .bool false)])) y fun r s => y = (.ok (r), s)
theorem rotEntry_iff {_u w s y} : RotEntry _u w s y ↔ Gives (rotEntry _u) w s y := by
  unfold RotEntry rotEntry; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- rot13(infile, outfile) (:108-109): outfile.write is looked up first. -/
def rotFile (a : V × V) : L V := do let f ← rd a.2 "write"; let t ← me a.1 "read" [] []; let r ← fn "codecs.encode" [t, st "rot-13"] []; let _ ← app f [r] []; return V.none
def RotFile (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "write" w s y fun f s => MethK a.1 "read" [] [] w s y fun t s => On (w.ask "codecs.encode" [t, st "rot-13"] s []) y fun r s => Called f [r] [] w s y fun _ s => y = (.ok (V.none), s)
theorem rotFile_iff {a w s y} : RotFile a w s y ↔ Gives (rotFile a) w s y := by
  unfold RotFile rotFile; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure

/-! ### undefined.py: the body of each of the four methods only raises. -/

/-- Codec.encode(self, input, errors='strict') (:18-19) and decode() (:21-22), encode(self, input, final=False) (:25-26) and decode() (:29-30) -/
def undefBody (_a : V × V × Option V) : L V := fail (builtinX "UnicodeError" ["ValueError"] (cs "undefined encoding"))
def UndefBody (_a : V × V × Option V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "UnicodeError" ["ValueError"] (cs "undefined encoding")), s)
theorem undefBody_iff {a w s y} : UndefBody a w s y ↔ Gives (undefBody a) w s y := gives_raise

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
