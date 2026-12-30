import PyLean.TextLibs.Mf.Code

/-! Lib/modulefinder.py: scan_opcodes and scan_code, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### scan_opcodes (:397-405) -/
def storeOf (n : V) : V := V.list [.str (cs "store"), V.list [n]]
/-- One import, as dis._find_imports() gives it: name, level, fromlist -/
def importOf (v : V) : M V := do let (n, l, f) ← unpack3 v; if (← isKind l 0) = true then return V.list [st "absolute_import", V.list [f, n]] else return V.list [st "relative_import", V.list [l, f, n]]
def ImportOf {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Unpack3 v w s y fun n l f s => IsKind l 0 w s y fun b s => (b = true → K (V.list [.str (cs "absolute_import"), V.list [f, n]]) s) ∧ (¬b = true → K (V.list [.str (cs "relative_import"), V.list [l, f, n]]) s)
theorem importOf_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ImportOf v w s y K ↔ y = Then (importOf v w s) k := by
  unfold ImportOf importOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact unpack3_iff fun _ _ _ _ => isKind_iff fun _ _ => if_iff (h _ _) (h _ _)
def importsOf : List V → M (List V) | [] => return [] | v :: l => do let x ← importOf v; let r ← importsOf l; return x :: r
def ImportsOf {β : Type} (w : World) (y : R β) : List V → S → (List V → S → Prop) → Prop | [], s, K => K [] s | v :: l, s, K => ImportOf v w s y fun x s => ImportsOf w y l s fun r s => K (x :: r) s
theorem importsOf_iff {β : Type} {w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ r s, K r s ↔ y = k r s) → (ImportsOf w y l s K ↔ y = Then (importsOf l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold ImportsOf importsOf; simp only [bind_run, then_then, pure_run, then_ok]; exact importOf_iff fun _ _ => importsOf_iff fun _ _ => h _ _
/-- `tuple(self.scan_opcodes(co))` -/
def scanOpcodes (co : V) : M V := do
  let l ← noStopM (do let a ← iterM (← call "dis._find_store_names" [co]); let b ← importsOf (← iterM (← call "dis._find_imports" [co])); return a.map storeOf ++ b)
  return V.list l
def ScanOpcodesAt (co : V) (w : World) (s : S) (y : R V) : Prop := ∀ r : R (List V), (On (w.ask "dis._find_store_names" [co] s) r fun v s => Iter v w s r fun a s => On (w.ask "dis._find_imports" [co] s) r fun v s => Iter v w s r fun l s => ImportsOf w r l s fun b s =>
    r = (.ok (a.map (fun n => V.list [.str (cs "store"), V.list [n]]) ++ b), s)) → ∀ z, NoStop r z → On z y fun l s => y = (.ok (V.list l), s)
theorem scanOpcodes_iff {a w s y} : ScanOpcodesAt a w s y ↔ y = scanOpcodes a w s := by
  unfold ScanOpcodesAt scanOpcodes; rw [bind_run, one_iff fun r => ?_, one_iff fun _ => noStop_iff]
  · exact on_iff fun _ _ => Iff.rfl
  · simp only [bind_run]; exact on_iff fun _ _ => iter_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => importsOf_iff fun _ _ => Iff.rfl

/-! ### scan_code (:407-453) -/
/-- `v != "*"`: a list, a tuple, bytes and a float always differ. -/
def noStar (v : V) : M Bool := if isObj v = true ∨ plain v = true then do truthM (← Ut.neM v (st "*")) else return true
def NoStar {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true ∨ plain v = true → NotSame v (.str (cs "*")) w s y fun e s => Truth e w s y K) ∧ (¬(isObj v = true ∨ plain v = true) → K true s)
theorem noStar_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : NoStar v w s y K ↔ y = Then (noStar v w s) k := by
  unfold NoStar noStar; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (notSame_iff fun _ _ => truth_iff h) (h _ _)
/-- `m.<n>.update(q.<n>)` -/
def upd (m q : V) (n : String) : M Unit := do let u ← readP (← readP m n) "update"; let _ ← callV u [← readP q n]; return ()
def Upd {β : Type} (m q : V) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP m n w s y fun d s => ReadP d "update" w s y fun u s => ReadP q n w s y fun v s => Called u [v] [] w s y fun _ s => K s
theorem upd_iff {β : Type} {m q n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Upd m q n w s y K ↔ y = Then (upd m q n w s) k := by
  unfold Upd upd; simp only [bind_run, then_then, pure_run, then_ok]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => h _
/-- `m.<n>[k] = 1` -/
def mark (m : V) (n : String) (k : V) : M Unit := do let _ ← itemSet (← readP m n) k (.int 1); return ()
def Mark {β : Type} (m : V) (n : String) (k : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP m n w s y fun d s => ItemSet d k (.int 1) w s y K
theorem mark_iff {β : Type} {m n q w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Mark m n q w s y K ↔ y = Then (mark m n q w s) k := by
  unfold Mark mark; simp only [bind_run, then_then, pure_run, then_ok]; exact readP_iff fun _ _ => itemSet_iff fun _ _ => h _
/-- What follows `from name import *` (:425-444) -/
def starred (o m name : V) : M Unit := do
  let mm ← (do if (← truthM (← readP m "__path__")) = true then do let g ← readP (← readP o "modules") "get"; callV g [← plusM "+" (← plusM "+" (← readP m "__name__") (st ".")) name] else return .none : M V)
  let mm ← (if mm = .none then do meth (← readP o "modules") "get" [name] else return mm)
  if mm = .none then mark m "starimports" name
  else do upd m mm "globalnames"; upd m mm "starimports"; if (← readP mm "__code__") = .none then mark m "starimports" name else return ()
def Starred {β : Type} (o m name : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop :=
  let Found : V → S → Prop := fun q s => (q = .none → Mark m "starimports" name w s y K) ∧ (¬q = .none → Upd m q "globalnames" w s y fun s => Upd m q "starimports" w s y fun s => ReadP q "__code__" w s y fun c s => (c = .none → Mark m "starimports" name w s y K) ∧ (¬c = .none → K s))
  let Global : S → Prop := fun s => ReadP o "modules" w s y fun d s => Meth d "get" [name] w s y Found
  ReadP m "__path__" w s y fun p s => Truth p w s y fun b s =>
    (b = true → ReadP o "modules" w s y fun d s => ReadP d "get" w s y fun g s => ReadP m "__name__" w s y fun n s => PlusAt "+" n (.str (cs ".")) w s y fun n s => PlusAt "+" n name w s y fun n s => Called g [n] [] w s y fun q s => (q = .none → Global s) ∧ (¬q = .none → Found q s)) ∧
    (¬b = true → Global s)
theorem starred_iff {β : Type} {o m n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Starred o m n w s y K ↔ y = Then (starred o m n w s) k := by
  unfold Starred starred; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have found : ∀ q s, ((q = .none → Mark m "starimports" n w s y K) ∧ (¬q = .none → Upd m q "globalnames" w s y fun s => Upd m q "starimports" w s y fun s => ReadP q "__code__" w s y fun c s => (c = .none → Mark m "starimports" n w s y K) ∧ (¬c = .none → K s))) ↔
      y = if q = .none then Then (mark m "starimports" n w s) k else Then (upd m q "globalnames" w s) fun _ s => Then (upd m q "starimports" w s) fun _ s => Then (readP q "__code__" w s) fun c s => if c = .none then Then (mark m "starimports" n w s) k else k () s :=
    fun _ _ => if_iff (mark_iff h) (upd_iff fun _ => upd_iff fun _ => readP_iff fun _ _ => if_iff (mark_iff h) (h _))
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => plusAt_iff fun _ _ => plusAt_iff fun _ _ => called_iff fun q _ => ?_) ?_
  · exact if_iff (readP_iff fun _ _ => meth_iff fun _ _ => found _ _) (found _ _)
  · simp only [if_true]; exact readP_iff fun _ _ => meth_iff fun _ _ => found _ _
/-- `self._safe_import_hook(name, m, fromlist, level=l)` -/
def safely (o n m f l : V) : M Unit := do let _ ← methK o "_safe_import_hook" [n, m, f] [(cs "level", l)]; return ()
def Safely {β : Type} (o n m f l : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := MethK o "_safe_import_hook" [n, m, f] [(cs "level", l)] w s y fun _ s => K s
theorem safely_iff {β : Type} {o n m f l w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Safely o n m f l w s y K ↔ y = Then (safely o n m f l w s) k := by unfold Safely safely; simp only [bind_run, then_then, pure_run, then_ok]; exact methK_iff fun _ _ => h _
/-- `"*" in v` -/
def starIn (v : V) : M Bool := if (rawIn v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else inC (st "*") v
def StarIn {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((rawIn v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawIn v).isSome = true → InC (.str (cs "*")) v w s y K)
theorem starIn_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : StarIn v w s y K ↔ y = Then (starIn v w s) k := by unfold StarIn starIn; rw [ite_run, then_ite]; exact if_iff Iff.rfl (inC_iff h)
/-- An absolute import -/
def absolute (o m args : V) : M Unit := do
  let (f, name) ← unpackTwo args
  if f = .none then safely o name m .none (.int 0)
  else do
    let star ← starIn f
    let l ← keepM noStar (← iterM f)
    safely o name m (← newM 0 (V.list l)) (.int 0)
    if star = true then starred o m name else return ()
def Absolute {β : Type} (o m args : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := UnpackTwo args w s y fun f name s => (f = .none → Safely o name m .none (.int 0) w s y K) ∧
  (¬f = .none → StarIn f w s y fun star s => Iter f w s y fun l s => Keep (fun v s K => NoStar v w s y K) l s fun l s => Safely o name m (newV s 0 (V.list l)) (.int 0) w s y fun s => (star = true → Starred o m name w s y K) ∧ (¬star = true → K s))
theorem absolute_iff {β : Type} {o m a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Absolute o m a w s y K ↔ y = Then (absolute o m a w s) k := by
  unfold Absolute absolute; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, newM_run]
  exact unpackTwo_iff fun _ _ _ => if_iff (safely_iff h) (starIn_iff fun _ _ => iter_iff fun _ _ => keep_iff (f := noStar) (fun _ _ _ _ h => noStar_iff h) fun _ _ => safely_iff fun _ => if_iff (starred_iff h) (h _))
/-- A relative import -/
def relative (o m args : V) : M Unit := do
  let (l, f, name) ← unpack3 args
  if (← truthM name) = true then safely o name m f l
  else do let p ← methK o "determine_parent" [m] [(cs "level", l)]; let h ← readP o "_safe_import_hook"; let n ← readP p "__name__"; let _ ← callV h [n, .none, f] [(cs "level", .int 0)]; return ()
def Relative {β : Type} (o m args : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Unpack3 args w s y fun l f name s => Truth name w s y fun b s => (b = true → Safely o name m f l w s y K) ∧
  (¬b = true → MethK o "determine_parent" [m] [(cs "level", l)] w s y fun p s => ReadP o "_safe_import_hook" w s y fun h s => ReadP p "__name__" w s y fun n s => Called h [n, .none, f] [(cs "level", .int 0)] w s y fun _ s => K s)
theorem relative_iff {β : Type} {o m a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Relative o m a w s y K ↔ y = Then (relative o m a w s) k := by
  unfold Relative relative; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact unpack3_iff fun _ _ _ _ => truth_iff fun _ _ => if_iff (safely_iff h) (methK_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => h _)
/-- `raise RuntimeError(what)` -/
def otherX (v : V) : M Unit := if plain v = true ∨ (rawIn v).isSome = true then do let t ← strA v; raise (builtinX "RuntimeError" [] t) else raise badShape
/-- One pair of the scanner -/
def scanOne (o m v : V) : M Unit := do
  let (what, args) ← unpackTwo v
  if (← isName what (cs "store")) = true then do let l ← unpackN 1 args; mark m "globalnames" (nthV l 0)
  else if (← isName what (cs "absolute_import")) = true then absolute o m args
  else if (← isName what (cs "relative_import")) = true then relative o m args
  else otherX what
def ScanOne {β : Type} (o m : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := UnpackTwo v w s y fun what args s => IsName what (cs "store") w s y fun b s =>
  (b = true → UnpackN 1 args w s y fun l s => Mark m "globalnames" (nthV l 0) w s y K) ∧ (¬b = true → IsName what (cs "absolute_import") w s y fun b s => (b = true → Absolute o m args w s y K) ∧ (¬b = true → IsName what (cs "relative_import") w s y fun b s =>
    (b = true → Relative o m args w s y K) ∧ (¬b = true → (plain what = true ∨ (rawIn what).isSome = true → StrA what w s y fun t s => y = (.error (builtinX "RuntimeError" [] t), s)) ∧ (¬(plain what = true ∨ (rawIn what).isSome = true) → y = (.error badShape, s)))))
theorem scanOne_iff {β : Type} {o m w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ScanOne o m w y v s K ↔ y = Then (scanOne o m v w s) k := by
  unfold ScanOne scanOne otherX; simp only [bind_run, ite_run, then_then, then_ite]
  exact unpackTwo_iff fun _ _ _ => isName_iff fun _ _ => if_iff (unpackN_iff fun _ _ => mark_iff h) (isName_iff fun _ _ => if_iff (absolute_iff h) (isName_iff fun _ _ => if_iff (relative_iff h) (if_iff (strA_iff fun _ _ => Iff.rfl) Iff.rfl)))
/-- One constant of the code -/
def scanConst (o co m c : V) : M Unit := do let t ← call "type" [co]; if (← isA "isinstance" [c, t]) = true then do let _ ← meth o "scan_code" [c, m]; return () else return ()
def ScanConst {β : Type} (o co m : V) (w : World) (y : R β) (c : V) (s : S) (K : S → Prop) : Prop := On (w.ask "type" [co] s) y fun t s => IsA "isinstance" [c, t] w s y fun b s => (b = true → Meth o "scan_code" [c, m] w s y fun _ s => K s) ∧ (¬b = true → K s)
theorem scanConst_iff {β : Type} {o co m w} {y : R β} (c s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ScanConst o co m w y c s K ↔ y = Then (scanConst o co m c w s) k := by
  unfold ScanConst scanConst; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (h _)
/-- a is self, co and m. -/
def scanCode (a : V × V × V) : M V := do
  let l ← iterM (← meth a.1 "scan_opcodes" [a.2.1]); Ut.eachM (scanOne a.1 a.2.2) l
  let l ← iterM (← readP a.2.1 "co_consts"); Ut.eachM (scanConst a.1 a.2.1 a.2.2) l; return .none
def ScanCodeAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "scan_opcodes" [a.2.1] w s y fun v s => Iter v w s y fun l s => Ut.Each (ScanOne a.1 a.2.2 w y) l s fun s =>
  ReadP a.2.1 "co_consts" w s y fun v s => Iter v w s y fun l s => Ut.Each (ScanConst a.1 a.2.1 a.2.2 w y) l s fun s => y = (.ok .none, s)
theorem scanCode_iff {a w s y} : ScanCodeAt a w s y ↔ y = scanCode a w s := by
  unfold ScanCodeAt scanCode; simp only [bind_run]
  exact meth_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => scanOne_iff v s K k h) fun _ => readP_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => scanConst_iff v s K k h) fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
