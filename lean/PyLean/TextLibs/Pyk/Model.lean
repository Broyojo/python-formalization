import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Cip.Model
import PyLean.LongObj.FromString

/-! The small files of Lib/_pyrepl, CPython 3.15.2: keymap.py, input.py, trace.py, utils.py and content.py: the mirrors with their laws. The line numbers are those of the file that the title before them names. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ## keymap.py -/

/-- _escapes (:50-62), after c.lower() -/
def pkEscapes : List (Nat × Nat) := [(92, 92), (39, 39), (34, 34), (97, 7), (98, 8), (101, 27), (102, 12), (110, 10), (114, 13), (116, 9), (118, 11)]
/-- The names of _keynames that stand for themselves (:64-101) -/
def pkSame : List String := ["backspace", "delete", "down", "end", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12", "f13", "f14", "f15", "f16", "f17", "f18", "f19", "f20", "home", "insert", "left", "page down", "page up", "right", "up"]
/-- _keynames (:64-101) -/
def pkNames : List (T × T) := [(cs "enter", [13]), (cs "escape", [27]), (cs "return", [13]), (cs "space", [32]), (cs "tab", [9])] ++ pkSame.map fun n => (cs n, cs n)
/-- The place i of a sequence of n members as a cut takes it: a negative one counts from the end -/
def pkClip (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n
/-- t[a:b] -/
def pkCut (t : T) (a b : Int) : T := (t.take (pkClip t.length b)).drop (pkClip t.length a)
/-- t.find(chr(c), a) -/
def pkFind (t : T) (c : Nat) (a : Int) : Int := if a > t.length then -1 else match (t.drop (pkClip t.length a)).findIdx? fun x => decide (x = c) with | some i => ((pkClip t.length a + i : Nat) : Int) | none => -1
/-- int(t, b) for a short text, or none for the ValueError -/
def pkInt (t : T) (b : Int) : Option Int := match LongObj.pyLongFromUnicodeObject (fun _ => .error .modelFuel) 4300 t b with | .ok v => some v.toInt | .error _ => none
/-- key[i] for a text. key[i] -/
def pkAt (k : T) (i : Int) : L Nat := do let j := (if i < 0 then i + k.length else i); optL (if j < 0 then none else k[j.toNat]?) (fun c => (return c)) (fail (builtinX "IndexError" ["LookupError"] (cs "string index out of range")))
def PkAt (k : T) (i : Int) (_ : World) (s : S) (y : R Nat) : Prop := (let j := (if i < 0 then i + k.length else i); (∀ c, (if j < 0 then none else k[j.toNat]?) = some c → y = (.ok (c), s)) ∧ ((if j < 0 then none else k[j.toNat]?) = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)))
theorem pkAt_iff {k i w s y} : PkAt k i w s y ↔ Gives (pkAt k i) w s y := by
  unfold PkAt pkAt; exact optL_iff (fun _ => gives_pure) (gives_raise)
/-- What _parse_single_key_sequence() holds: whether \C- and \M- were there, ret, and s -/
structure PkKey where
  ctrl : Bool := false
  meta_ : Bool := false
  out : T := []
  pos : Int
/-- raise KeySpecError("<a>%d of %s<z>" % (i, repr(key))) -/
def pkSpec (a : T) (i : Int) (k z : T) : L PkKey := do let r ← lift (repA (.str k)); fail (builtinX "KeySpecError" [] (a ++ cs (toString i) ++ cs " of " ++ r ++ z))
def PkSpec (a : T) (i : Int) (k z : T) (w : World) (s : S) (y : R PkKey) : Prop := RepW w y .whole (.str k) s fun r s => y = (.error (builtinX "KeySpecError" [] (a ++ cs (toString i) ++ cs " of " ++ r ++ z)), s)
theorem pkSpec_iff {a i k z w s y} : PkSpec a i k z w s y ↔ Gives (pkSpec a i k z) w s y := by
  unfold PkSpec pkSpec; exact step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- \C- or \M-, where b is whether it was there and r what comes after it (:128-151) -/
def pkMark (k : T) (q : PkKey) (b : Bool) (n : T) (r : PkKey) : L PkKey := do let c ← pkAt k (q.pos + 2); if ¬c = 45 then pkSpec (cs "\\" ++ n ++ cs " must be followed by `-' (char ") (q.pos + 2) k (cs ")") else do if b = true then pkSpec (cs "doubled \\" ++ n ++ cs "- (char ") (q.pos + 1) k (cs ")") else return r
def PkMark (k : T) (q : PkKey) (b : Bool) (n : T) (r : PkKey) (w : World) (s : S) (y : R PkKey) : Prop := Behind (PkAt k (q.pos + 2) w s) y fun c s => (¬c = 45 → PkSpec (cs "\\" ++ n ++ cs " must be followed by `-' (char ") (q.pos + 2) k (cs ")") w s y) ∧ (¬(¬c = 45) → (b = true → PkSpec (cs "doubled \\" ++ n ++ cs "- (char ") (q.pos + 1) k (cs ")") w s y) ∧ (¬b = true → y = (.ok (r), s)))
theorem pkMark_iff {k q b n r w s y} : PkMark k q b n r w s y ↔ Gives (pkMark k q b n r) w s y := by
  unfold PkMark pkMark; exact behind_iff (fun _ => pkAt_iff) fun _ _ => gives_if (pkSpec_iff) (gives_if (pkSpec_iff) (gives_pure))
/-- `ret = chr(int(n, b))` and `s += 4` (:152-159) -/
def pkCode (n : T) (b : Int) (q : PkKey) : L PkKey := optL (pkInt n b) (fun i => (do if 0 ≤ i ∧ i < 1114112 then return { q with out := [i.toNat], pos := q.pos + 4 } else fail (valueX (cs "chr() arg not in range(0x110000)")))) (do let r ← lift (repA (.str n)); fail (valueX (cs "invalid literal for int() with base " ++ cs (toString b) ++ cs ": " ++ r)))
def PkCode (n : T) (b : Int) (q : PkKey) (w : World) (s : S) (y : R PkKey) : Prop := (∀ i, (pkInt n b) = some i → (0 ≤ i ∧ i < 1114112 → y = (.ok ({ q with out := [i.toNat], pos := q.pos + 4 }), s)) ∧ (¬(0 ≤ i ∧ i < 1114112) → y = (.error (valueX (cs "chr() arg not in range(0x110000)")), s))) ∧ ((pkInt n b) = none → RepW w y .whole (.str n) s fun r s => y = (.error (valueX (cs "invalid literal for int() with base " ++ cs (toString b) ++ cs ": " ++ r)), s))
theorem pkCode_iff {n b q w s y} : PkCode n b q w s y ↔ Gives (pkCode n b q) w s y := by
  unfold PkCode pkCode; exact optL_iff (fun _ => gives_if (gives_pure) (gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- \<name> (:160-174) -/
def pkWord (k : T) (q : PkKey) : L PkKey := do let t := pkFind k 62 q.pos; if t = -1 then pkSpec (cs "unterminated \\< starting at char ") (q.pos + 1) k [] else do let n := lowerT' (pkCut k (q.pos + 2) t); optL (pkNames.find? fun p => decide (p.1 = n)) (fun p1 => (return { q with out := p1.2, pos := t + 1 })) (pkSpec (cs "unrecognised keyname `" ++ n ++ cs "' at char ") (q.pos + 2) k [])
def PkWord (k : T) (q : PkKey) (w : World) (s : S) (y : R PkKey) : Prop := (let t := pkFind k 62 q.pos; (t = -1 → PkSpec (cs "unterminated \\< starting at char ") (q.pos + 1) k [] w s y) ∧ (¬(t = -1) → (let n := lowerT' (pkCut k (q.pos + 2) t); (∀ p1, (pkNames.find? fun p => decide (p.1 = n)) = some p1 → y = (.ok ({ q with out := p1.2, pos := t + 1 }), s)) ∧ ((pkNames.find? fun p => decide (p.1 = n)) = none → PkSpec (cs "unrecognised keyname `" ++ n ++ cs "' at char ") (q.pos + 2) k [] w s y))))
theorem pkWord_iff {k q w s y} : PkWord k q w s y ↔ Gives (pkWord k q) w s y := by
  unfold PkWord pkWord; exact gives_if (pkSpec_iff) (optL_iff (fun _ => gives_pure) (pkSpec_iff))
/-- What stands after a backslash (:124-179) -/
def pkBack (k : T) (q : PkKey) : L PkKey := do let c ← pkAt k (q.pos + 1); let c := lowerT' [c]; optL (pkEscapes.find? fun p => decide ([p.1] = c)) (fun p1 => (return { q with out := [p1.2], pos := q.pos + 2 })) (do if c = [99] then pkMark k q q.ctrl (cs "C") { q with ctrl := true, pos := q.pos + 3 } else do if c = [109] then pkMark k q q.meta_ (cs "M") { q with meta_ := true, pos := q.pos + 3 } else do if UnicodeObj.unicodeIsDigit c = true then pkCode (pkCut k (q.pos + 1) (q.pos + 4)) 8 q else do if c = [120] then pkCode (pkCut k (q.pos + 2) (q.pos + 4)) 16 q else do if c = [60] then pkWord k q else do let r ← lift (repA (.str c)); pkSpec (cs "unknown backslash escape " ++ r ++ cs " at char ") (q.pos + 2) k [])
def PkBack (k : T) (q : PkKey) (w : World) (s : S) (y : R PkKey) : Prop := Behind (PkAt k (q.pos + 1) w s) y fun c s => (let c := lowerT' [c]; (∀ p1, (pkEscapes.find? fun p => decide ([p.1] = c)) = some p1 → y = (.ok ({ q with out := [p1.2], pos := q.pos + 2 }), s)) ∧ ((pkEscapes.find? fun p => decide ([p.1] = c)) = none → (c = [99] → PkMark k q q.ctrl (cs "C") { q with ctrl := true, pos := q.pos + 3 } w s y) ∧ (¬(c = [99]) → (c = [109] → PkMark k q q.meta_ (cs "M") { q with meta_ := true, pos := q.pos + 3 } w s y) ∧ (¬(c = [109]) → (UnicodeObj.unicodeIsDigit c = true → PkCode (pkCut k (q.pos + 1) (q.pos + 4)) 8 q w s y) ∧ (¬(UnicodeObj.unicodeIsDigit c = true) → (c = [120] → PkCode (pkCut k (q.pos + 2) (q.pos + 4)) 16 q w s y) ∧ (¬(c = [120]) → (c = [60] → PkWord k q w s y) ∧ (¬(c = [60]) → RepW w y .whole (.str c) s fun r s => PkSpec (cs "unknown backslash escape " ++ r ++ cs " at char ") (q.pos + 2) k [] w s y)))))))
theorem pkBack_iff {k q w s y} : PkBack k q w s y ↔ Gives (pkBack k q) w s y := by
  unfold PkBack pkBack; exact behind_iff (fun _ => pkAt_iff) fun _ _ => optL_iff (fun _ => gives_pure) (gives_if (pkMark_iff) (gives_if (pkMark_iff) (gives_if (pkCode_iff) (gives_if (pkCode_iff) (gives_if (pkWord_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => pkSpec_iff))))))
/-- One turn of the loop (:122-182) -/
def pkTurn (k : T) (q : PkKey) : L (PkKey ⊕ PkKey) := do if q.out = [] ∧ q.pos < k.length then do let c ← pkAt k q.pos; if c = 92 then do let q ← pkBack k q; return .inl q else return .inl { q with out := [c], pos := q.pos + 1 } else return .inr q
def PkTurn (k : T) (w : World) (q : PkKey) (s : S) (y : R (PkKey ⊕ PkKey)) : Prop := (q.out = [] ∧ q.pos < k.length → Behind (PkAt k q.pos w s) y fun c s => (c = 92 → Behind (PkBack k q w s) y fun q s => y = (.ok (.inl q), s)) ∧ (¬c = 92 → y = (.ok (.inl { q with out := [c], pos := q.pos + 1 }), s))) ∧ (¬(q.out = [] ∧ q.pos < k.length) → y = (.ok (.inr q), s))
theorem pkTurn_iff {k w q s y} : PkTurn k w q s y ↔ Gives (pkTurn k q) w s y := by
  unfold PkTurn pkTurn; exact gives_if (behind_iff (fun _ => pkAt_iff) fun _ _ => gives_if (behind_iff (fun _ => pkBack_iff) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- ret after \C- (:183-189) -/
def pkCtrl (q : PkKey) : L T := do if q.ctrl = true then do if q.out.length = 1 then return [q.out.headD 0 % 32] else do if q.out = cs "left" ∨ q.out = cs "right" then return (cs "ctrl " ++ q.out) else fail (builtinX "KeySpecError" [] (cs "\\C- followed by invalid key")) else return q.out
def PkCtrl (q : PkKey) (_ : World) (s : S) (y : R T) : Prop := (q.ctrl = true → (q.out.length = 1 → y = (.ok ([q.out.headD 0 % 32]), s)) ∧ (¬q.out.length = 1 → (q.out = cs "left" ∨ q.out = cs "right" → y = (.ok ((cs "ctrl " ++ q.out)), s)) ∧ (¬(q.out = cs "left" ∨ q.out = cs "right") → y = (.error (builtinX "KeySpecError" [] (cs "\\C- followed by invalid key")), s)))) ∧ (¬q.ctrl = true → y = (.ok (q.out), s))
theorem pkCtrl_iff {q w s y} : PkCtrl q w s y ↔ Gives (pkCtrl q) w s y := by
  unfold PkCtrl pkCtrl; exact gives_if (gives_if (gives_pure) (gives_if (gives_pure) (gives_raise))) (gives_pure)
/-- _parse_single_key_sequence(key, s), with the list as texts -/
def pkSingle (k : T) (i : Int) : L (List T × Int) := do let z := (⟨false, false, [], i⟩ : PkKey); let q ← loop (pkTurn k) z; let t ← pkCtrl q; return (if q.meta_ = true then [[27], t] else [t], q.pos)
def PkSingle (k : T) (i : Int) (w : World) (s : S) (y : R (List T × Int)) : Prop := (let z := (⟨false, false, [], i⟩ : PkKey); Behind (Runs (PkTurn k w) z s) y fun q s => Behind (PkCtrl q w s) y fun t s => y = (.ok ((if q.meta_ = true then [[27], t] else [t], q.pos)), s))
theorem pkSingle_iff {k i w s y} : PkSingle k i w s y ↔ Gives (pkSingle k i) w s y := by
  unfold PkSingle pkSingle; exact behind_iff (fun _ => gives_loop (At := PkTurn _ w) (step := pkTurn _) fun _ _ _ => pkTurn_iff) fun _ _ => behind_iff (fun _ => pkCtrl_iff) fun _ _ => gives_pure
/-- _parse_single_key_sequence(key, s) (:118-194) -/
def pkOne (k : T) (i : Int) : L V := do let r ← pkSingle k i; let l ← lift (newOf (r.1.map V.str)); return V.list [l, .int r.2]
def PkOne (k : T) (i : Int) (w : World) (s : S) (y : R V) : Prop := Behind (PkSingle k i w s) y fun r s => NewOf (r.1.map V.str) s y fun l s => y = (.ok (V.list [l, .int r.2]), s)
theorem pkOne_iff {k i w s y} : PkOne k i w s y ↔ Gives (pkOne k i) w s y := by
  unfold PkOne pkOne; exact behind_iff (fun _ => pkSingle_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- One turn of the loop of parse_keys() (:112-114) -/
def pkMore (k : T) (q : List T × Int) : L ((List T × Int) ⊕ List T) := do if q.2 < k.length then do let r ← pkSingle k q.2; return .inl (q.1 ++ r.1, r.2) else return .inr q.1
def PkMore (k : T) (w : World) (q : List T × Int) (s : S) (y : R ((List T × Int) ⊕ List T)) : Prop := (q.2 < k.length → Behind (PkSingle k q.2 w s) y fun r s => y = (.ok (.inl (q.1 ++ r.1, r.2)), s)) ∧ (¬(q.2 < k.length) → y = (.ok (.inr q.1), s))
theorem pkMore_iff {k w q s y} : PkMore k w q s y ↔ Gives (pkMore k q) w s y := by
  unfold PkMore pkMore; exact gives_if (behind_iff (fun _ => pkSingle_iff) fun _ _ => gives_pure) (gives_pure)
/-- parse_keys(keys) (:108-115) -/
def pkKeys (v : V) : L V := do let n ← lift (lenZ v); if n = 0 then lift (newOf []) >>= fun l => return l else optL (hmaText v) (fun k => (do let z := (([], 0) : List T × Int); let r ← loop (pkMore k) z; lift (newOf (r.map V.str)) >>= fun l => return l)) (fail badShape)
def PkKeys (v : V) (w : World) (s : S) (y : R V) : Prop := LenZ v w s y fun n s => (n = 0 → NewOf [] s y fun l s => y = (.ok (l), s)) ∧ (¬n = 0 → (∀ k, (hmaText v) = some k → (let z := (([], 0) : List T × Int); Behind (Runs (PkMore k w) z s) y fun r s => NewOf (r.map V.str) s y fun l s => y = (.ok (l), s))) ∧ ((hmaText v) = none → y = (.error badShape, s)))
theorem pkKeys_iff {v w s y} : PkKeys v w s y ↔ Gives (pkKeys v) w s y := by
  unfold PkKeys pkKeys; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (optL_iff (fun _ => behind_iff (fun _ => gives_loop (At := PkMore _ w) (step := pkMore _) fun _ _ _ => pkMore_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (gives_raise))

/-! ## input.py -/

/-- InputTranslator.push(self, evt) (:50-52) -/
def pkAbsPush (_o _e : V) : L V := return V.none
def PkAbsPush (_o _e : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (V.none), s)
theorem pkAbsPush_iff {_o _e w s y} : PkAbsPush _o _e w s y ↔ Gives (pkAbsPush _o _e) w s y := by
  unfold PkAbsPush pkAbsPush; exact gives_pure
/-- InputTranslator.get(self) (:54-56) -/
def pkAbsGet (_o : V) : L V := return V.none
def PkAbsGet (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (V.none), s)
theorem pkAbsGet_iff {_o w s y} : PkAbsGet _o w s y ↔ Gives (pkAbsGet _o) w s y := by
  unfold PkAbsGet pkAbsGet; exact gives_pure
/-- InputTranslator.empty(self) (:58-60) -/
def pkAbsEmpty (_o : V) : L V := return .bool true
def PkAbsEmpty (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem pkAbsEmpty_iff {_o w s y} : PkAbsEmpty _o w s y ↔ Gives (pkAbsEmpty _o) w s y := by
  unfold PkAbsEmpty pkAbsEmpty; exact gives_pure
/-- A list of texts -/
def pkTexts (v : V) : Option (List T) := (lstIn v).bind (List.mapM hmaText)
/-- d[k] = v for a dict whose keys are tuples of texts: a key that is there keeps its place -/
def pkPut (d : List (List T × V)) (k : List T) (v : V) : List (List T × V) := if d.any (fun p => decide (p.1 = k)) = true then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- The dict as a value -/
def pkDict (d : List (List T × V)) : V := dictOf (d.map fun p => (V.list (p.1.map V.str), p.2))
structure PkGiven where
  keymap : V
  verbose : Option V := none
  invalid : Option V := none
  char : Option V := none
/-- d (:71-74) -/
def pkTable (m : V) : L (List (List T × V)) := (forL m [] fun d x => (do let p ← lift (unpackS 2 x); let k ← fn "parse_keys" [p.getD 0 .none] []; optL (pkTexts k) (fun k1 => (return pkPut d k1 (p.getD 1 .none))) (fail badShape))) >>= fun d => return d
def PkTable (m : V) (w : World) (s : S) (y : R (List (List T × V))) : Prop := For m [] (fun d x s z' => UnpackS 2 x w s z' fun p s => On (w.ask "parse_keys" [p.getD 0 .none] s []) z' fun k s => (∀ k1, (pkTexts k) = some k1 → z' = (.ok (pkPut d k1 (p.getD 1 .none)), s)) ∧ ((pkTexts k) = none → z' = (.error badShape, s))) w s y fun d s => y = (.ok (d), s)
theorem pkTable_iff {m w s y} : PkTable m w s y ↔ Gives (pkTable m) w s y := by
  unfold PkTable pkTable; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) fun _ _ => gives_pure
/-- KeymapTranslator.__init__(self, keymap, verbose=False, invalid_cls=None, character_cls=None) (:64-79) -/
def pkInit (o : V) (a : PkGiven) : L V := do let b := dflt a.verbose (.bool false); let i := dflt a.invalid .none; let c := dflt a.char .none; let _ ← sets o "verbose" b; let _ ← sets o "keymap" a.keymap; let _ ← sets o "invalid_cls" i; let _ ← sets o "character_cls" c; let d ← pkTable a.keymap; let b ← flagL o "verbose"; let _ ← whenL b (do let _ ← fn "print" [pkDict d] []; return ()); let r ← fn "compile_keymap" [pkDict d, V.list []] []; let _ ← sets o "k" r; let _ ← sets o "ck" r; let q ← fn "deque" [] []; let _ ← sets o "results" q; let l ← lift (newOf []); let _ ← sets o "stack" l; return V.none
def PkInit (o : V) (a : PkGiven) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.verbose (.bool false) b → ∀ i, Arg a.invalid .none i → ∀ c, Arg a.char .none c → Put o "verbose" b w s y fun s => Put o "keymap" a.keymap w s y fun s => Put o "invalid_cls" i w s y fun s => Put o "character_cls" c w s y fun s => Behind (PkTable a.keymap w s) y fun d s => Behind (FlagL o "verbose" w s) y fun b s => Behind (WhenL b (fun s z' => On (w.ask "print" [pkDict d] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => On (w.ask "compile_keymap" [pkDict d, V.list []] s []) y fun r s => Put o "k" r w s y fun s => Put o "ck" r w s y fun s => On (w.ask "deque" [] s []) y fun q s => Put o "results" q w s y fun s => NewOf [] s y fun l s => Put o "stack" l w s y fun s => y = (.ok (V.none), s)
theorem pkInit_iff {o a w s y} : PkInit o a w s y ↔ Gives (pkInit o a) w s y := by
  unfold PkInit pkInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => pkTable_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)))
/-- `if self.verbose: print(...)` -/
def pkSays (o : V) (l : List V) : L Unit := do let b ← flagL o "verbose"; let _ ← whenL b (do let _ ← fn "print" l []; return ()); return ()
def PkSays (o : V) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "verbose" w s) y fun b s => Behind (WhenL b (fun s z' => On (w.ask "print" l s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (()), s)
theorem pkSays_iff {o l w s y} : PkSays o l w s y ↔ Gives (pkSays o l) w s y := by
  unfold PkSays pkSays; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- isinstance(d, dict) -/
def pkIsDict (d : V) : L Bool := do if isObj d = true then askF "isinstance" [d, cls "dict"] [] >>= fun b => return b else return (match d with | .dict .nil => true | .dict (.cons (.cons _ _) _) => true | _ => false)
def PkIsDict (d : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj d = true → Behind (AskF "isinstance" [d, cls "dict"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj d = true) → y = (.ok ((match d with | .dict .nil => true | .dict (.cons (.cons _ _) _) => true | _ => false)), s))
theorem pkIsDict_iff {d w s y} : PkIsDict d w s y ↔ Gives (pkIsDict d) w s y := by
  unfold PkIsDict pkIsDict; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- self.stack or len(key) > 1 or unicodedata.category(key) == "C" (:95) -/
def pkOdd (o k : V) : L Bool := do let b ← flagL o "stack"; if b = true then return true else do let n ← lift (lenZ k); if n > 1 then return true else do let c ← fn "unicodedata.category" [k] []; let b ← lift (eqZ c (st "C")); lift (truthM b) >>= fun b => return b
def PkOdd (o k : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "stack" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → LenZ k w s y fun n s => (n > 1 → y = (.ok (true), s)) ∧ (¬(n > 1) → On (w.ask "unicodedata.category" [k] s []) y fun c s => EqZ w y c (st "C") s fun b s => Truth b w s y fun b s => y = (.ok (b), s)))
theorem pkOdd_iff {o k w s y} : PkOdd o k w s y ↔ Gives (pkOdd o k) w s y := by
  unfold PkOdd pkOdd; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure))
/-- self.stack + [key] -/
def pkStacked (o k : V) : L V := do let a ← rd o "stack"; if isObj a = true then do let l ← lift (newOf [k]); lift (plusM "+" a l) >>= fun r => return r else lift (plusM "+" a (Ut.listV [k])) >>= fun r => return r
def PkStacked (o k : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "stack" w s y fun a s => (isObj a = true → NewOf [k] s y fun l s => PlusAt "+" a l w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj a = true) → PlusAt "+" a (Ut.listV [k]) w s y fun r s => y = (.ok (r), s))
theorem pkStacked_iff {o k w s y} : PkStacked o k w s y ↔ Gives (pkStacked o k) w s y := by
  unfold PkStacked pkStacked; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)
/-- :92-100, a key that the table does not have -/
def pkLost (o k : V) : L Unit := do let _ ← pkSays o [st "invalid"]; let b ← pkOdd o k; if b = true then do let r ← rd o "results"; let f ← rd r "append"; let c ← rd o "invalid_cls"; let l ← pkStacked o k; let _ ← app f [V.list [c, l]] []; return () else do let c ← rd o "character_cls"; let d ← rd o "k"; let _ ← lift (itemSet d k c); let r ← rd o "results"; let f ← rd r "append"; let c ← rd o "character_cls"; let l ← lift (newOf [k]); let _ ← app f [V.list [c, l]] []; return ()
def PkLost (o k : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (PkSays o [st "invalid"] w s) y fun _ s => Behind (PkOdd o k w s) y fun b s => (b = true → ReadP o "results" w s y fun r s => ReadP r "append" w s y fun f s => ReadP o "invalid_cls" w s y fun c s => Behind (PkStacked o k w s) y fun l s => Called f [V.list [c, l]] [] w s y fun _ s => y = (.ok (()), s)) ∧ (¬b = true → ReadP o "character_cls" w s y fun c s => ReadP o "k" w s y fun d s => ItemSet d k c w s y fun s => ReadP o "results" w s y fun r s => ReadP r "append" w s y fun f s => ReadP o "character_cls" w s y fun c s => NewOf [k] s y fun l s => Called f [V.list [c, l]] [] w s y fun _ s => y = (.ok (()), s))
theorem pkLost_iff {o k w s y} : PkLost o k w s y ↔ Gives (pkLost o k) w s y := by
  unfold PkLost pkLost; exact behind_iff (fun _ => pkSays_iff) fun _ _ => behind_iff (fun _ => pkOdd_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pkStacked_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- self.stack.append(key), where a list of the module is changed in place -/
def pkPushed (a k : V) : L Unit := do if isObj a = true then do let _ ← me a "append" [k] []; return () else do let _ ← fn "list.append" [a, k] []; return ()
def PkPushed (a k : V) (w : World) (s : S) (y : R Unit) : Prop := (isObj a = true → MethK a "append" [k] [] w s y fun _ s => y = (.ok (()), s)) ∧ (¬(isObj a = true) → On (w.ask "list.append" [a, k] s []) y fun _ s => y = (.ok (()), s))
theorem pkPushed_iff {a k w s y} : PkPushed a k w s y ↔ Gives (pkPushed a k) w s y := by
  unfold PkPushed pkPushed; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- KeymapTranslator.push(self, evt) (:81-106) -/
def pkPush (o e : V) : L V := do let b ← flagL o "verbose"; let _ ← whenL b (do let d ← rd e "data"; let _ ← fn "print" [st "pushed", d] [(cs "end", st "")]; return ()); let k ← rd e "data"; let d ← rd o "k"; let d ← me d "get" [k] []; let b ← pkIsDict d; if b = true then do let _ ← pkSays o [st "transition"]; let a ← rd o "stack"; let _ ← pkPushed a k; let _ ← sets o "k" d; return V.none else do if d = .none then do let _ ← pkLost o k; let l ← lift (newOf []); let _ ← sets o "stack" l; let c ← rd o "ck"; let _ ← sets o "k" c; return V.none else do let _ ← pkSays o [st "matched", d]; let r ← rd o "results"; let f ← rd r "append"; let l ← pkStacked o k; let _ ← app f [V.list [d, l]] []; let l ← lift (newOf []); let _ ← sets o "stack" l; let c ← rd o "ck"; let _ ← sets o "k" c; return V.none
def PkPush (o e : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "verbose" w s) y fun b s => Behind (WhenL b (fun s z' => ReadP e "data" w s z' fun d s => On (w.ask "print" [st "pushed", d] s [(cs "end", st "")]) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP e "data" w s y fun k s => ReadP o "k" w s y fun d s => MethK d "get" [k] [] w s y fun d s => Behind (PkIsDict d w s) y fun b s => (b = true → Behind (PkSays o [st "transition"] w s) y fun _ s => ReadP o "stack" w s y fun a s => Behind (PkPushed a k w s) y fun _ s => Put o "k" d w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → (d = .none → Behind (PkLost o k w s) y fun _ s => NewOf [] s y fun l s => Put o "stack" l w s y fun s => ReadP o "ck" w s y fun c s => Put o "k" c w s y fun s => y = (.ok (V.none), s)) ∧ (¬d = .none → Behind (PkSays o [st "matched", d] w s) y fun _ s => ReadP o "results" w s y fun r s => ReadP r "append" w s y fun f s => Behind (PkStacked o k w s) y fun l s => Called f [V.list [d, l]] [] w s y fun _ s => NewOf [] s y fun l s => Put o "stack" l w s y fun s => ReadP o "ck" w s y fun c s => Put o "k" c w s y fun s => y = (.ok (V.none), s)))
theorem pkPush_iff {o e w s y} : PkPush o e w s y ↔ Gives (pkPush o e) w s y := by
  unfold PkPush pkPush; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => pkIsDict_iff) fun _ _ => gives_if (behind_iff (fun _ => pkSays_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pkPushed_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_if (behind_iff (fun _ => pkLost_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => pkSays_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pkStacked_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- KeymapTranslator.get(self) (:108-112) -/
def pkGet (o : V) : L V := do let b ← flagL o "results"; if b = true then do let r ← rd o "results"; me r "popleft" [] [] >>= fun v => return v else return V.none
def PkGet (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "results" w s) y fun b s => (b = true → ReadP o "results" w s y fun r s => MethK r "popleft" [] [] w s y fun v s => y = (.ok (v), s)) ∧ (¬b = true → y = (.ok (V.none), s))
theorem pkGet_iff {o w s y} : PkGet o w s y ↔ Gives (pkGet o) w s y := by
  unfold PkGet pkGet; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- KeymapTranslator.empty(self) (:114-115) -/
def pkEmpty (o : V) : L V := do let b ← flagL o "results"; return .bool (!b)
def PkEmpty (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "results" w s) y fun b s => y = (.ok (.bool (!b)), s)
theorem pkEmpty_iff {o w s y} : PkEmpty o w s y ↔ Gives (pkEmpty o) w s y := by
  unfold PkEmpty pkEmpty; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure

/-! ## trace.py -/

structure PkTell where
  file : V
  line : V
  args : List V := []
  kw : Names := []
/-- line, formatted when there is something to put in (:31-32) -/
def pkLine (a : PkTell) : L V := do if a.args = [] ∧ a.kw = [] then return a.line else do if isObj a.line = true then me a.line "format" a.args a.kw >>= fun r => return r else do if (hmaText a.line).isSome = true then fn "str.format" (a.line :: a.args) a.kw >>= fun r => return r else fail (builtinX "AttributeError" [] (cs "'" ++ (kindName a.line ++ cs "' object has no attribute 'format'")))
def PkLine (a : PkTell) (w : World) (s : S) (y : R V) : Prop := (a.args = [] ∧ a.kw = [] → y = (.ok (a.line), s)) ∧ (¬(a.args = [] ∧ a.kw = []) → (isObj a.line = true → MethK a.line "format" a.args a.kw w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj a.line = true) → ((hmaText a.line).isSome = true → On (w.ask "str.format" (a.line :: a.args) s a.kw) y fun r s => y = (.ok (r), s)) ∧ (¬((hmaText a.line).isSome = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName a.line ++ cs "' object has no attribute 'format'"))), s))))
theorem pkLine_iff {a w s y} : PkLine a w s y ↔ Gives (pkLine a) w s y := by
  unfold PkLine pkLine; exact gives_if (gives_pure) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)))
/-- trace(line, *k, **kw) (:28-34), where a.file is trace_file -/
def pkTrace (a : PkTell) : L V := do if a.file = .none then return V.none else do let t ← pkLine a; let f ← rd a.file "write"; let t ← lift (plusM "+" t (st "\n")); let _ ← app f [t] []; let _ ← me a.file "flush" [] []; return V.none
def PkTrace (a : PkTell) (w : World) (s : S) (y : R V) : Prop := (a.file = .none → y = (.ok (V.none), s)) ∧ (¬a.file = .none → Behind (PkLine a w s) y fun t s => ReadP a.file "write" w s y fun f s => PlusAt "+" t (st "\n") w s y fun t s => Called f [t] [] w s y fun _ s => MethK a.file "flush" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem pkTrace_iff {a w s y} : PkTrace a w s y ↔ Gives (pkTrace a) w s y := by
  unfold PkTrace pkTrace; exact gives_if (gives_pure) (behind_iff (fun _ => pkLine_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- t[:i] for a list of any kind -/
def pkHead (i : Int) (α : Type) (l : List α) : List α := l.take (pkClip l.length i)
/-- trace_text(text, limit=60) (:37-40) -/
def pkShort (t : V) (q : Option V) : L V := do let m := dflt q (.int 60); let n ← lift (lenZ t); let b ← lift (gtZ (.int n) m); let b ← lift (truthM b); if b = true then optL (numOf m) (fun i => (do let x ← lift (Wh.cutM t "[:limit]" (pkHead i)); let x ← lift (plusM "+" x (st "...")); let r ← lift (repA x); return .str r)) (do if isObj m = true then fail badShape else fail (typeX (cs "slice indices must be integers or have an __index__ method"))) else do let r ← lift (repA t); return .str r
def PkShort (t : V) (q : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg q (.int 60) m → LenZ t w s y fun n s => GtZ (.int n) m w s y fun b s => Truth b w s y fun b s => (b = true → (∀ i, (numOf m) = some i → Wh.Cut t "[:limit]" (pkHead i) w s y fun x s => PlusAt "+" x (st "...") w s y fun x s => RepW w y .whole x s fun r s => y = (.ok (.str r), s)) ∧ ((numOf m) = none → (isObj m = true → y = (.error badShape, s)) ∧ (¬(isObj m = true) → y = (.error (typeX (cs "slice indices must be integers or have an __index__ method")), s)))) ∧ (¬b = true → RepW w y .whole t s fun r s => y = (.ok (.str r), s))
theorem pkShort_iff {t q w s y} : PkShort t q w s y ↔ Gives (pkShort t q) w s y := by
  unfold PkShort pkShort; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (optL_iff (fun _ => step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure) (gives_if (gives_raise) (gives_raise))) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure))

/-! ## utils.py -/

/-- THEME(**kwargs) (:29-31) -/
def pkTheme (k : Names) : L V := do let t ← fn "_colorize.get_theme" [] k; rd t "syntax" >>= fun r => return r
def PkTheme (k : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_colorize.get_theme" [] s k) y fun t s => ReadP t "syntax" w s y fun r s => y = (.ok (r), s)
theorem pkTheme_iff {k w s y} : PkTheme k w s y ↔ Gives (pkTheme k) w s y := by
  unfold PkTheme pkTheme; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- Span.from_re(cls, m, group) (:41-43) -/
def pkFromRe (c m g : V) : L V := do let p ← me m "span" [g] []; let a ← lift (itemAt p 0); let b ← lift (itemAt p 1); let b ← lift (subM b (.int 1)); app c [a, b] [] >>= fun r => return r
def PkFromRe (c m g : V) (w : World) (s : S) (y : R V) : Prop := MethK m "span" [g] [] w s y fun p s => ItemAt p 0 w s y fun a s => ItemAt p 1 w s y fun b s => SubAt b (.int 1) w s y fun b s => Called c [a, b] [] w s y fun r s => y = (.ok (r), s)
theorem pkFromRe_iff {c m g w s y} : PkFromRe c m g w s y ↔ Gives (pkFromRe c m g) w s y := by
  unfold PkFromRe pkFromRe; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- An int of a list, where a negative place counts from the end -/
def pkNth (l : List Int) (i : Int) : Option Int := if (if i < 0 then i + l.length else i) < 0 then none else l[(if i < 0 then i + l.length else i).toNat]?
/-- token.start[i] or token.end[i], an int -/
def pkPart (t : V) (n : String) (i : Nat) : L Int := do let p ← rd t n; let v ← lift (itemAt p i); optL (numOf v) (fun i => (return i)) (fail badShape)
def PkPart (t : V) (n : String) (i : Nat) (w : World) (s : S) (y : R Int) : Prop := ReadP t n w s y fun p s => ItemAt p i w s y fun v s => (∀ i, (numOf v) = some i → y = (.ok (i), s)) ∧ ((numOf v) = none → y = (.error badShape, s))
theorem pkPart_iff {t n i w s y} : PkPart t n i w s y ↔ Gives (pkPart t n i) w s y := by
  unfold PkPart pkPart; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- line_len[token.n[0] - 1] + token.n[1] -/
def pkPlace (l : List Int) (t : V) (n : String) : L Int := do let a ← pkPart t n 0; optL (pkNth l (a - 1)) (fun x => (do let b ← pkPart t n 1; return (x + b))) (fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range")))
def PkPlace (l : List Int) (t : V) (n : String) (w : World) (s : S) (y : R Int) : Prop := Behind (PkPart t n 0 w s) y fun a s => (∀ x, (pkNth l (a - 1)) = some x → Behind (PkPart t n 1 w s) y fun b s => y = (.ok ((x + b)), s)) ∧ ((pkNth l (a - 1)) = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))
theorem pkPlace_iff {l t n w s y} : PkPlace l t n w s y ↔ Gives (pkPlace l t n) w s y := by
  unfold PkPlace pkPlace; exact behind_iff (fun _ => pkPart_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => pkPart_iff) fun _ _ => gives_pure) (gives_raise)
/-- the condition of :49-50, where FSTRING_MIDDLE is 60 and TSTRING_MIDDLE 63 -/
def pkBrace (t : V) : L Bool := do let k ← rd t "type"; if k = .int 60 ∨ k = .int 63 then do let x ← rd t "string"; optL (hmaText x) (fun x1 => (return (decide (x1.getLast? = some 123) || decide (x1.getLast? = some 125)))) (fail badShape) else return false
def PkBrace (t : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP t "type" w s y fun k s => (k = .int 60 ∨ k = .int 63 → ReadP t "string" w s y fun x s => (∀ x1, (hmaText x) = some x1 → y = (.ok ((decide (x1.getLast? = some 123) || decide (x1.getLast? = some 125))), s)) ∧ ((hmaText x) = none → y = (.error badShape, s))) ∧ (¬(k = .int 60 ∨ k = .int 63) → y = (.ok (false), s))
theorem pkBrace_iff {t w s y} : PkBrace t w s y ↔ Gives (pkBrace t) w s y := by
  unfold PkBrace pkBrace; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_pure)
/-- Span.from_token(cls, token, line_len) (:46-56) -/
def pkFromToken (c t : V) (l : List Int) : L V := do let b ← pkBrace t; let i ← pkPlace l t "start"; let j ← pkPlace l t "end"; app c [.int i, .int (j + if b = true then 0 else -1)] [] >>= fun r => return r
def PkFromToken (c t : V) (l : List Int) (w : World) (s : S) (y : R V) : Prop := Behind (PkBrace t w s) y fun b s => Behind (PkPlace l t "start" w s) y fun i s => Behind (PkPlace l t "end" w s) y fun j s => Called c [.int i, .int (j + if b = true then 0 else -1)] [] w s y fun r s => y = (.ok (r), s)
theorem pkFromToken_iff {c t l w s y} : PkFromToken c t l w s y ↔ Gives (pkFromToken c t l) w s y := by
  unfold PkFromToken pkFromToken; exact behind_iff (fun _ => pkBrace_iff) fun _ _ => behind_iff (fun _ => pkPlace_iff) fun _ _ => behind_iff (fun _ => pkPlace_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- ord(c) -/
def pkOrd (c : V) : L Nat := do if isObj c = true then fail badShape else optL (hmaText c) (fun t => (do if t.length = 1 then return t.headD 0 else fail (typeX (cs "ord() expected a character, but string of length " ++ cs (toString t.length) ++ cs " found")))) (do if rawIn c = none then fail (typeX (cs "ord() expected string of length 1, but " ++ kindName c ++ cs " found")) else fail badShape)
def PkOrd (c : V) (_ : World) (s : S) (y : R Nat) : Prop := (isObj c = true → y = (.error badShape, s)) ∧ (¬(isObj c = true) → (∀ t, (hmaText c) = some t → (t.length = 1 → y = (.ok (t.headD 0), s)) ∧ (¬t.length = 1 → y = (.error (typeX (cs "ord() expected a character, but string of length " ++ cs (toString t.length) ++ cs " found")), s))) ∧ ((hmaText c) = none → (rawIn c = none → y = (.error (typeX (cs "ord() expected string of length 1, but " ++ kindName c ++ cs " found")), s)) ∧ (¬(rawIn c = none) → y = (.error badShape, s))))
theorem pkOrd_iff {c w s y} : PkOrd c w s y ↔ Gives (pkOrd c) w s y := by
  unfold PkOrd pkOrd; exact gives_if (gives_raise) (optL_iff (fun _ => gives_if (gives_pure) (gives_raise)) (gives_if (gives_raise) (gives_raise)))
/-- _ascii_control_repr(c) (:70-76) -/
def pkControl (c : V) : L V := do let n ← pkOrd c; if n < 32 then return .str [94, n + 64] else do if n = 127 then return st "^?" else return V.none
def PkControl (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (PkOrd c w s) y fun n s => (n < 32 → y = (.ok (.str [94, n + 64]), s)) ∧ (¬(n < 32) → (n = 127 → y = (.ok (st "^?"), s)) ∧ (¬n = 127 → y = (.ok (V.none), s)))
theorem pkControl_iff {c w s y} : PkControl c w s y ↔ Gives (pkControl c) w s y := by
  unfold PkControl pkControl; exact behind_iff (fun _ => pkOrd_iff) fun _ _ => gives_if (gives_pure) (gives_if (gives_pure) (gives_pure))
/-- str_width(c) (:79-92), where kept is the answer that functools.cache has for c -/
def pkWidth (kept : Option V) (c : V) : L V := optL kept (fun v => (return v)) (do let n ← pkOrd c; if n < 128 then return .int 1 else do let b ← askF "unicodedata.combining" [c] []; if b = true then return .int 0 else do let g ← fn "unicodedata.category" [c] []; let b ← lift (eqZ g (st "Cf")); let b ← lift (truthM b); if b = true ∧ n ≠ 173 then return .int 0 else do let g ← fn "unicodedata.east_asian_width" [c] []; if g = st "N" ∨ g = st "Na" ∨ g = st "H" ∨ g = st "A" then return .int 1 else return .int 2)
def PkWidth (kept : Option V) (c : V) (w : World) (s : S) (y : R V) : Prop := (∀ v, kept = some v → y = (.ok (v), s)) ∧ (kept = none → Behind (PkOrd c w s) y fun n s => (n < 128 → y = (.ok (.int 1), s)) ∧ (¬(n < 128) → Behind (AskF "unicodedata.combining" [c] [] w s) y fun b s => (b = true → y = (.ok (.int 0), s)) ∧ (¬b = true → On (w.ask "unicodedata.category" [c] s []) y fun g s => EqZ w y g (st "Cf") s fun b s => Truth b w s y fun b s => (b = true ∧ n ≠ 173 → y = (.ok (.int 0), s)) ∧ (¬(b = true ∧ n ≠ 173) → On (w.ask "unicodedata.east_asian_width" [c] s []) y fun g s => (g = st "N" ∨ g = st "Na" ∨ g = st "H" ∨ g = st "A" → y = (.ok (.int 1), s)) ∧ (¬(g = st "N" ∨ g = st "Na" ∨ g = st "H" ∨ g = st "A") → y = (.ok (.int 2), s))))))
theorem pkWidth_iff {kept c w s y} : PkWidth kept c w s y ↔ Gives (pkWidth kept c) w s y := by
  unfold PkWidth pkWidth; exact optL_iff (fun _ => gives_pure) (behind_iff (fun _ => pkOrd_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)))))
/-- How long the match of `\x1b\[[ -@]*[A-~]` is that begins with this escape, when there is one -/
def pkEscape (t : T) : Option Nat := match t with
  | 27 :: 91 :: l => match l.drop (l.takeWhile fun c => decide (32 ≤ c ∧ c ≤ 64)).length with | c :: _ => if 65 ≤ c ∧ c ≤ 126 then some (3 + (l.takeWhile fun c => decide (32 ≤ c ∧ c ≤ 64)).length) else none | [] => none
  | _ => none
/-- The lengths of the matches from the left that do not overlap, where the first k characters belong to one that is counted -/
def pkEscapesIn : Nat → T → Nat
  | _, [] => 0
  | k + 1, _ :: t => pkEscapesIn k t
  | 0, c :: t => match pkEscape (c :: t) with | some n => n + pkEscapesIn (n - 1) t | none => pkEscapesIn 0 t
/-- sum(str_width(i) for i in s) -/
def pkSum (t : T) : L Int := (forL (V.list (t.map fun c => .str [c])) 0 fun n c => (do match ← tryL (α := V) (fn "str_width" [c] [] >>= fun r => return r) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr r => (optL (numOf r) (fun i => (return (n + i))) (fail badShape)))) >>= fun n => return n
def PkSum (t : T) (w : World) (s : S) (y : R Int) : Prop := For (V.list (t.map fun c => .str [c])) 0 (fun n c s z' => Caught (fun z' : R V => On (w.ask "str_width" [c] s []) z' fun r s => z' = (.ok (r), s)) ["StopIteration"] z' (fun _e s => z' = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun r s => (∀ i, (numOf r) = some i → z' = (.ok ((n + i)), s)) ∧ ((numOf r) = none → z' = (.error badShape, s)))) w s y fun n s => y = (.ok (n), s)
theorem pkSum_iff {t w s y} : PkSum t w s y ↔ Gives (pkSum t) w s y := by
  unfold PkSum pkSum; exact for_iff (fun _ _ _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise))) fun _ _ => gives_pure
/-- wlen(s) (:95-102) -/
def pkLen (t : T) : L V := do if t.length = 1 ∧ t ≠ [26] then fn "str_width" [.str t] [] >>= fun r => return r else do let n ← pkSum t; return .int (n - pkEscapesIn 0 t + (t.filter fun c => decide (c = 26)).length)
def PkLen (t : T) (w : World) (s : S) (y : R V) : Prop := (t.length = 1 ∧ t ≠ [26] → On (w.ask "str_width" [.str t] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(t.length = 1 ∧ t ≠ [26]) → Behind (PkSum t w s) y fun n s => y = (.ok (.int (n - pkEscapesIn 0 t + (t.filter fun c => decide (c = 26)).length)), s))
theorem pkLen_iff {t w s y} : PkLen t w s y ↔ Gives (pkLen t) w s y := by
  unfold PkLen pkLen; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => pkSum_iff) fun _ _ => gives_pure)
/-- How many characters `\x01.*?\x02` takes after this \x01: none when a newline or the end comes before a \x02 -/
def pkClose : T → Option Nat
  | [] => none
  | c :: t => if c = 2 then some 1 else if c = 10 then none else (pkClose t).map (· + 1)
/-- s without the matches of `\x01.*?\x02`, where the first k characters belong to one -/
def pkBare : Nat → T → T
  | _, [] => []
  | k + 1, _ :: t => pkBare k t
  | 0, c :: t => if c = 1 then match pkClose t with | some n => pkBare n t | none => c :: pkBare 0 t else c :: pkBare 0 t
/-- unbracket() of a text -/
def pkPlain (t : T) (all : Bool) : T := if all = true then pkBare 0 t else t.filter fun c => decide (c ≠ 1 ∧ c ≠ 2)
/-- unbracket(s, including_content=False) (:105-113) -/
def pkUnbracket (t : T) (q : Option V) : L V := do let b := dflt q (.bool false); let b ← lift (truthM b); return .str (pkPlain t b)
def PkUnbracket (t : T) (q : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg q (.bool false) b → Truth b w s y fun b s => y = (.ok (.str (pkPlain t b)), s)
theorem pkUnbracket_iff {t q w s y} : PkUnbracket t q w s y ↔ Gives (pkUnbracket t q) w s y := by
  unfold PkUnbracket pkUnbracket; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- StyleRef.from_tag(cls, tag, sgr="") (:444-446) -/
def pkFromTag (c t : V) (q : Option V) : L V := do let g := dflt q (st ""); app c [] [(cs "tag", t), (cs "sgr", g)] >>= fun r => return r
def PkFromTag (c t : V) (q : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg q (st "") g → Called c [] [(cs "tag", t), (cs "sgr", g)] w s y fun r s => y = (.ok (r), s)
theorem pkFromTag_iff {c t q w s y} : PkFromTag c t q w s y ↔ Gives (pkFromTag c t q) w s y := by
  unfold PkFromTag pkFromTag; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- StyleRef.from_sgr(cls, sgr) (:448-452) -/
def pkFromSgr (c g : V) : L V := do let b ← lift (truthM g); if b = true then app c [] [(cs "sgr", g)] >>= fun r => return r else app c [] [] >>= fun r => return r
def PkFromSgr (c g : V) (w : World) (s : S) (y : R V) : Prop := Truth g w s y fun b s => (b = true → Called c [] [(cs "sgr", g)] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Called c [] [] w s y fun r s => y = (.ok (r), s))
theorem pkFromSgr_iff {c g w s y} : PkFromSgr c g w s y ↔ Gives (pkFromSgr c g) w s y := by
  unfold PkFromSgr pkFromSgr; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- StyleRef.is_plain(self) (:454-456) -/
def pkIsPlain (o : V) : L V := do let t ← rd o "tag"; if t = .none then do let b ← flagL o "sgr"; return .bool (!b) else return .bool false
def PkIsPlain (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "tag" w s y fun t s => (t = .none → Behind (FlagL o "sgr" w s) y fun b s => y = (.ok (.bool (!b)), s)) ∧ (¬t = .none → y = (.ok (.bool false), s))
theorem pkIsPlain_iff {o w s y} : PkIsPlain o w s y ↔ Gives (pkIsPlain o) w s y := by
  unfold PkIsPlain pkIsPlain; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)

/-! ## content.py -/

/-- SourceLine.cursor_on_line(self) (:73-75) -/
def pkOnLine (o : V) : L V := do let i ← rd o "cursor_index"; return .bool (decide (i ≠ .none))
def PkOnLine (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "cursor_index" w s y fun i s => y = (.ok (.bool (decide (i ≠ .none))), s)
theorem pkOnLine_iff {o w s y} : PkOnLine o w s y ↔ Gives (pkOnLine o) w s y := by
  unfold PkOnLine pkOnLine; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- What process_prompt() holds: prompt_text, visible_prompt and leading_lines -/
structure PkSeen where
  text : T
  seen : T
  lines : List V := []
/-- What stands before the first newline, and what stands after it, which is nothing when there is none -/
def pkUntil (t : T) : T := t.takeWhile fun c => decide (c ≠ 10)
def pkAfter (t : T) : T := (t.dropWhile fun c => decide (c ≠ 10)).drop 1
/-- One turn of the loop (:101-104) -/
def pkLead (_u : Unit) (q : PkSeen) : L (PkSeen ⊕ PkSeen) := do if 10 ∈ q.text then do let n ← fn "wlen" [.str (pkUntil q.seen)] []; let f ← fn "ContentFragment" [.str (pkUntil q.text), n] []; return .inl ⟨pkAfter q.text, pkAfter q.seen, q.lines ++ [f]⟩ else return .inr q
def PkLead (_u : Unit) (w : World) (q : PkSeen) (s : S) (y : R (PkSeen ⊕ PkSeen)) : Prop := (10 ∈ q.text → On (w.ask "wlen" [.str (pkUntil q.seen)] s []) y fun n s => On (w.ask "ContentFragment" [.str (pkUntil q.text), n] s []) y fun f s => y = (.ok (.inl ⟨pkAfter q.text, pkAfter q.seen, q.lines ++ [f]⟩), s)) ∧ (¬(10 ∈ q.text) → y = (.ok (.inr q), s))
theorem pkLead_iff {_u w q s y} : PkLead _u w q s y ↔ Gives (pkLead _u q) w s y := by
  unfold PkLead pkLead; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- process_prompt(prompt) (:94-106) -/
def pkPrompt (t : T) : L V := do let z := (⟨pkPlain t false, pkPlain t true, []⟩ : PkSeen); let q ← loop (pkLead ()) z; let n ← fn "wlen" [.str q.seen] []; fn "PromptContent" [V.list q.lines, .str q.text, n] [] >>= fun r => return r
def PkPrompt (t : T) (w : World) (s : S) (y : R V) : Prop := (let z := (⟨pkPlain t false, pkPlain t true, []⟩ : PkSeen); Behind (Runs (PkLead () w) z s) y fun q s => On (w.ask "wlen" [.str q.seen] s []) y fun n s => On (w.ask "PromptContent" [V.list q.lines, .str q.text, n] s []) y fun r s => y = (.ok (r), s))
theorem pkPrompt_iff {t w s y} : PkPrompt t w s y ↔ Gives (pkPrompt t) w s y := by
  unfold PkPrompt pkPrompt; exact behind_iff (fun _ => gives_loop (At := PkLead _ w) (step := pkLead _) fun _ _ _ => pkLead_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The style of a character (:130-132), where h is the theme, or None without colours -/
def pkStyle (h x : V) : L V := do if h = .none then fn "StyleRef" [] [] >>= fun r => return r else do let b ← flagL x "tag"; if b = true then do let t ← rd x "tag"; let u ← rd x "tag"; if isObj h = true then do let g ← lift (itemGet h u); fn "StyleRef.from_tag" [t, g] [] >>= fun r => return r else fail badShape else fn "StyleRef" [] [] >>= fun r => return r
def PkStyle (h x : V) (w : World) (s : S) (y : R V) : Prop := (h = .none → On (w.ask "StyleRef" [] s []) y fun r s => y = (.ok (r), s)) ∧ (¬h = .none → Behind (FlagL x "tag" w s) y fun b s => (b = true → ReadP x "tag" w s y fun t s => ReadP x "tag" w s y fun u s => (isObj h = true → ItemGet h u w s y fun g s => On (w.ask "StyleRef.from_tag" [t, g] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj h = true) → y = (.error badShape, s))) ∧ (¬b = true → On (w.ask "StyleRef" [] s []) y fun r s => y = (.ok (r), s)))
theorem pkStyle_iff {h x w s y} : PkStyle h x w s y ↔ Gives (pkStyle h x) w s y := by
  unfold PkStyle pkStyle; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- The characters as fragments -/
def pkBody (buf : V × V × V) (h : V) : L (List V) := do let p ← fn "iter_display_chars" [buf.1, buf.2.1, buf.2.2] []; (forL p [] fun l x => (do match ← tryL (α := V) (do let a ← rd x "text"; let n ← rd x "width"; let z ← pkStyle h x; fn "ContentFragment" [a, n, z] [] >>= fun f => return f) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr f => (return (l ++ [f])))) >>= fun l => return l
def PkBody (buf : V × V × V) (h : V) (w : World) (s : S) (y : R (List V)) : Prop := On (w.ask "iter_display_chars" [buf.1, buf.2.1, buf.2.2] s []) y fun p s => For p [] (fun l x s z' => Caught (fun z' : R V => ReadP x "text" w s z' fun a s => ReadP x "width" w s z' fun n s => Behind (PkStyle h x w s) z' fun z s => On (w.ask "ContentFragment" [a, n, z] s []) z' fun f s => z' = (.ok (f), s)) ["StopIteration"] z' (fun _e s => z' = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun f s => z' = (.ok ((l ++ [f])), s))) w s y fun l s => y = (.ok (l), s)
theorem pkBody_iff {buf h w s y} : PkBody buf h w s y ↔ Gives (pkBody buf h) w s y := by
  unfold PkBody pkBody; exact step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pkStyle_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)) fun _ _ => gives_pure
/-- build_body_fragments(buffer, colors, start_index) (:109-136) -/
def pkFragments (buf : V × V × V) : L V := do if buf.2.1 = .none then do let l ← pkBody buf .none; return V.list l else do let h ← fn "THEME" [] []; if h = .none then fail badShape else do let l ← pkBody buf h; return V.list l
def PkFragments (buf : V × V × V) (w : World) (s : S) (y : R V) : Prop := (buf.2.1 = .none → Behind (PkBody buf .none w s) y fun l s => y = (.ok (V.list l), s)) ∧ (¬buf.2.1 = .none → On (w.ask "THEME" [] s []) y fun h s => (h = .none → y = (.error badShape, s)) ∧ (¬h = .none → Behind (PkBody buf h w s) y fun l s => y = (.ok (V.list l), s)))
theorem pkFragments_iff {buf w s y} : PkFragments buf w s y ↔ Gives (pkFragments buf) w s y := by
  unfold PkFragments pkFragments; exact gives_if (behind_iff (fun _ => pkBody_iff) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => pkBody_iff) fun _ _ => gives_pure))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

