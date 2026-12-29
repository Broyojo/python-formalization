import PyLean.TextLibs.Tm.Trace

/-! Lib/tracemalloc.py:338-412: _normalize_filename, BaseFilter, Filter and DomainFilter, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _normalize_filename, BaseFilter (:338-350) -/
def normName (f : V) : M V := do
  let f ← call "os.path.normcase" [f]
  if (← textOr f (fun t => return decide (cs ".pyc" <:+ t)) (do truthM (← meth f "endswith" [st ".pyc"]))) = true then getM f (sliceW .none (.int (-1)) .none) else return f
def NormNameAt (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.normcase" [f] s) y fun f s =>
  let Go : Bool → S → Prop := fun b s => (b = true → GetM f (V.list [.meth (cs "slice"), .none, .int (-1), .none]) w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok f, s))
  TextOr f (fun t => ((∃ u, t = u ++ cs ".pyc") → Go true s) ∧ (¬(∃ u, t = u ++ cs ".pyc") → Go false s)) (Meth f "endswith" [.str (cs ".pyc")] w s y fun b s => Truth b w s y Go)
theorem get_last {v i w s} {y : R V} : (GetM v i w s y fun v s => y = (.ok v, s)) ↔ y = getM v i w s := (get_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem normName_iff {f w s y} : NormNameAt f w s y ↔ y = normName f w s := by
  unfold NormNameAt normName; rw [bind_run]
  refine on_iff fun f s => ?_
  have go : ∀ (b : Bool) s, ((b = true → GetM f (V.list [.meth (cs "slice"), .none, .int (-1), .none]) w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok f, s))) ↔ y = (if b = true then getM f (sliceW .none (.int (-1)) .none) else return f : M V) w s := fun _ _ => by rw [ite_run]; exact if_iff get_last Iff.rfl
  show _ ↔ y = (textOr f (fun t => (return decide (cs ".pyc" <:+ t) : M Bool)) (do truthM (← meth f "endswith" [st ".pyc"])) >>= fun b => (if b = true then getM f (sliceW .none (.int (-1)) .none) else return f : M V)) w s
  rw [bind_run]
  refine textOr_then (fun t => ?_) (by rw [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff go)
  have e : (∃ u, t = u ++ cs ".pyc") ↔ cs ".pyc" <:+ t := ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
  exact (and_congr (imp_congr e Iff.rfl) (imp_congr (not_congr e) Iff.rfl)).trans (dec_iff (p := cs ".pyc" <:+ t) (K := fun b s => (b = true → GetM f (V.list [.meth (cs "slice"), .none, .int (-1), .none]) w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok f, s))) go)
def baseInit (a : V × V) : M V := initA a.1 [("inclusive", a.2)]
def BaseInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := PutAll a.1 w y [("inclusive", a.2)] s
theorem baseInit_iff {a w s y} : BaseInitAt a w s y ↔ y = baseInit a w s := putAll_iff
/-- The body is constant: neither argument is looked at. -/
def baseMatch (_ : V × V) : M V := raise (builtinX "NotImplementedError" ["RuntimeError"] [])
def BaseMatchAt (_ : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.error ⟨[cs "NotImplementedError", cs "RuntimeError", cs "Exception", cs "BaseException", cs "object"], []⟩, s)
theorem baseMatch_iff {a w s y} : BaseMatchAt a w s y ↔ y = baseMatch a w s := Iff.rfl

/-! ### Filter (:353-398) -/
structure FilterArgs where
  inclusive : V
  pattern : V
  lineno : Option V := none
  frames : Option V := none
  domain : Option V := none
def filterInit (a : V × FilterArgs) : M V := do
  let _ ← call "super().__init__" [a.1, a.2.inclusive]
  let _ ← setV a.1 "inclusive" a.2.inclusive
  let p ← call "_normalize_filename" [a.2.pattern]
  initA a.1 [("_filename_pattern", p), ("lineno", dflt a.2.lineno .none), ("all_frames", dflt a.2.frames (.bool false)), ("domain", dflt a.2.domain .none)]
def FilterInitAt (a : V × FilterArgs) (w : World) (s : S) (y : R V) : Prop := ∀ lineno, Arg a.2.lineno .none lineno → ∀ frames, Arg a.2.frames (.bool false) frames → ∀ domain, Arg a.2.domain .none domain →
  On (w.ask "super().__init__" [a.1, a.2.inclusive] s) y fun _ s => Put a.1 "inclusive" a.2.inclusive w s y fun s => On (w.ask "_normalize_filename" [a.2.pattern] s) y fun p s =>
  PutAll a.1 w y [("_filename_pattern", p), ("lineno", lineno), ("all_frames", frames), ("domain", domain)] s
theorem filterInit_iff {a w s y} : FilterInitAt a w s y ↔ y = filterInit a w s := by
  unfold FilterInitAt filterInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run]
  exact on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => putAll_iff
/-- `return self.n` -/
def GiveAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok v, s)
theorem give_iff {n o w s y} : GiveAt n o w s y ↔ y = readP o n w s := Hs.readP_last
def filterPattern (o : V) : M V := readP o "_filename_pattern"
def FilterPatternAt (o : V) := GiveAt "_filename_pattern" o
def matchImpl (a : V × V × V) : M V := do
  let f ← call "_normalize_filename" [a.2.1]
  if (← truthM (← call "fnmatch.fnmatch" [f, ← readP a.1 "_filename_pattern"])) = true then do
    if (← readP a.1 "lineno") = .none then return .bool true else eqM a.2.2 (← readP a.1 "lineno")
  else return .bool false
def MatchImplAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_normalize_filename" [a.2.1] s) y fun f s => ReadP a.1 "_filename_pattern" w s y fun p s => On (w.ask "fnmatch.fnmatch" [f, p] s) y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP a.1 "lineno" w s y fun l s => (l = .none → y = (.ok (.bool true), s)) ∧ (¬l = .none → ReadP a.1 "lineno" w s y fun l s => Compared a.2.2 l w s y fun r s => y = (.ok r, s))) ∧ (¬b = true → y = (.ok (.bool false), s))
theorem matchImpl_iff {a w s y} : MatchImplAt a w s y ↔ y = matchImpl a w s := by
  unfold MatchImplAt matchImpl; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => compared_last)) Iff.rfl
/-- `i ^ b` for an int and a bool: only the last bit can change. -/
def flip (i : Int) (b : Bool) : Int := if b = true then (if i % 2 = 0 then i + 1 else i - 1) else i
def xorM (v : V) (b : Bool) : M V := match v with
  | .bool a => return .bool (a != b)
  | .int i => return .int (flip i b)
  | v => if plain v = true then raise (binX "^" v (.bool b)) else call "^" [v, .bool b]
def Xor (v : V) (b : Bool) (w : World) (s : S) (y : R V) : Prop := (∀ a, v = .bool a → (a = b → y = (.ok (.bool false), s)) ∧ (a ≠ b → y = (.ok (.bool true), s))) ∧
  (∀ i, v = .int i → (b = false → y = (.ok (.int i), s)) ∧ (b = true → (i % 2 = 0 → y = (.ok (.int (i + 1)), s)) ∧ (i % 2 ≠ 0 → y = (.ok (.int (i - 1)), s)))) ∧
  (numOf v = none → (plain v = true → y = (.error (binX "^" v (.bool b)), s)) ∧ (¬plain v = true → y = w.ask "^" [v, .bool b] s))
theorem xor_iff {v b w s y} : Xor v b w s y ↔ y = xorM v b w s := by
  have r : (∀ a, v ≠ .bool a) → (∀ i, v ≠ .int i) → numOf v = none → xorM v b = (if plain v = true then raise (binX "^" v (.bool b)) else call "^" [v, .bool b]) → (Xor v b w s y ↔ y = xorM v b w s) := fun h1 h2 n e => by
    unfold Xor; rw [e, ite_run]
    exact Iff.trans ⟨fun l => l.2.2 n, fun l => ⟨fun a q => absurd q (h1 a), fun i q => absurd q (h2 i), fun _ => l⟩⟩ (if_iff Iff.rfl Iff.rfl)
  cases v with
  | bool a =>
    refine Iff.trans ⟨fun l => l.1 a rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun _ q => (by cases q), fun q => by cases q⟩⟩ ?_
    cases a <;> cases b <;> simp [xorM] <;> rfl
  | int i =>
    refine Iff.trans ⟨fun l => l.2.1 i rfl, fun l => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    cases b <;> by_cases h : i % 2 = 0 <;> simp [xorM, flip, h] <;> rfl
  | _ => exact r (fun _ q => by cases q) (fun _ q => by cases q) rfl rfl
/-- `r ^ (not self.inclusive)` -/
def xorNot (o r : V) : M V := do let i ← truthM (← readP o "inclusive"); xorM r (!i)
def XorNot (o r : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "inclusive" w s y fun i s => Truth i w s y fun i s => (i = true → Xor r false w s y) ∧ (¬i = true → Xor r true w s y)
theorem xorNot_iff {o r w s y} : XorNot o r w s y ↔ y = xorNot o r w s := by
  unfold XorNot xorNot; simp only [bind_run]; refine readP_iff fun _ _ => truth_iff fun i _ => ?_
  cases i
  · exact ⟨fun l => xor_iff.1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => xor_iff.2 l⟩⟩
  · exact ⟨fun l => xor_iff.1 (l.1 rfl), fun l => ⟨fun _ => xor_iff.2 l, fun n => absurd rfl n⟩⟩
def matchFrame (a : V × V × V) : M V := do let r ← meth a.1 "_match_frame_impl" [a.2.1, a.2.2]; xorNot a.1 r
def MatchFrameAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "_match_frame_impl" [a.2.1, a.2.2] w s y fun r s => XorNot a.1 r w s y
theorem matchFrame_iff {a w s y} : MatchFrameAt a w s y ↔ y = matchFrame a w s := by unfold MatchFrameAt matchFrame; rw [bind_run]; exact meth_iff fun _ _ => xorNot_iff
/-- `any(f(x) for x in l)`, where f is what the generator does for one member -/
def anyOf (f : V → M V) : List V → M Bool | [] => return false | x :: l => do if (← truthM (← noStopM (f x))) = true then return true else anyOf f l
def AnyOf {β : Type} (F : V → S → R V → Prop) (w : World) (y : R β) (K : Bool → S → Prop) : List V → S → Prop
  | [], s => K false s
  | x :: l, s => ∀ r, F x s r → ∀ r', NoStop r r' → On r' y fun v s => Truth v w s y fun b s => (b = true → K true s) ∧ (¬b = true → AnyOf F w y K l s)
theorem anyOf_iff {β : Type} {F : V → S → R V → Prop} {f : V → M V} {w : World} {y : R β} {K} {k : Bool → S → R β} (g : ∀ x s r, F x s r ↔ r = f x w s) (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, AnyOf F w y K l s ↔ y = Then (anyOf f l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by
    unfold AnyOf anyOf; rw [one_iff fun _ => g _ _ _, one_iff fun _ => noStop_iff]; simp only [bind_run, ite_run, then_then, then_ite]
    exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (anyOf_iff g h)
/-- One frame in the generator of _match_traceback -/
def implOf (o p : V) : M V := do let (f, l) ← unpackTwo p; meth o "_match_frame_impl" [f, l]
def ImplOf (o p : V) (w : World) (s : S) (r : R V) : Prop := UnpackTwo p w s r fun f l s => Meth o "_match_frame_impl" [f, l] w s r fun v s => r = (.ok v, s)
theorem implOf_iff {o p w s r} : ImplOf o p w s r ↔ r = implOf o p w s := by unfold ImplOf implOf; rw [bind_run]; exact unpackTwo_iff fun _ _ _ => meth_last
def matchTb (a : V × V) : M V := do
  if (← truthM (← readP a.1 "all_frames")) = true then do
    if (← anyOf (implOf a.1) (← iterM a.2)) = true then readP a.1 "inclusive" else do return .bool (!(← truthM (← readP a.1 "inclusive")))
  else do let (f, l) ← unpackTwo (← getM a.2 (.int 0)); meth a.1 "_match_frame" [f, l]
def MatchTbAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "all_frames" w s y fun b s => Truth b w s y fun b s =>
  (b = true → Iter a.2 w s y fun l s => AnyOf (fun p s r => ImplOf a.1 p w s r) w y (fun b s => (b = true → ReadP a.1 "inclusive" w s y fun v s => y = (.ok v, s)) ∧
    (¬b = true → ReadP a.1 "inclusive" w s y fun v s => Truth v w s y fun i s => (i = true → y = (.ok (.bool false), s)) ∧ (¬i = true → y = (.ok (.bool true), s)))) l s) ∧
  (¬b = true → GetM a.2 (.int 0) w s y fun p s => UnpackTwo p w s y fun f l s => Meth a.1 "_match_frame" [f, l] w s y fun v s => y = (.ok v, s))
theorem matchTb_iff {a w s y} : MatchTbAt a w s y ↔ y = matchTb a w s := by
  unfold MatchTbAt matchTb; simp only [bind_run, ite_run]
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff (iter_iff fun _ _ => anyOf_iff (f := implOf a.1) (fun _ _ _ => implOf_iff) fun _ _ => if_iff Hs.readP_last (readP_iff fun _ _ => truth_iff fun i _ => ?_)) (get_iff fun _ _ => unpackTwo_iff fun _ _ _ => meth_last)
  cases i
  · exact ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun n => absurd rfl n⟩⟩
/-- `domain, size, traceback, total_nframe = v` -/
def few4 (n : Nat) : X := valueX (cs "not enough values to unpack (expected 4, got " ++ (Bd.num n ++ cs ")"))
def many4 (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected 4" ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")"))
def unpackFour (v : V) : M (V × V × V × V) := do
  if plain v = true ∧ itemsU v = none then raise (unpackX v) else do
    let l ← iterM v
    match l with | [a, b, c, d] => return (a, b, c, d) | l => raise (if l.length < 4 then few4 l.length else many4 v l.length)
def UnpackFour {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (unpackX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y fun l s =>
  (∀ a b c d, l = [a, b, c, d] → K a b c s) ∧ (l.length < 4 → y = (.error (few4 l.length), s)) ∧ (4 < l.length → y = (.error (many4 v l.length), s)))
theorem unpackFour_iff {β : Type} {v w s} {y : R β} {K} {k : V × V × V × V → S → R β} (h : ∀ a b c d s, K a b c s ↔ y = k (a, b, c, d) s) : UnpackFour v w s y K ↔ y = Then (unpackFour v w s) k := by
  unfold UnpackFour unpackFour; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil => exact ⟨fun l => (h _ _ _ _ _).1 (l.1 a b c d rfl), fun l => ⟨fun _ _ _ _ q => (by cases q; exact (h _ _ _ _ _).2 l), fun q => (by simp at q), fun q => by simp at q⟩⟩
  case cons.cons.cons.cons.cons =>
    refine Iff.trans ⟨fun l => l.2.2 (by simp), fun l => ⟨fun _ _ _ _ q => (by cases q), fun q => (by simp at q; omega), fun _ => l⟩⟩ ?_
    show _ ↔ y = (.error (if (a :: b :: c :: d :: e :: l).length < 4 then _ else _), s); rw [if_neg (by simp)]
  all_goals exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
def filterMatch (a : V × V) : M V := do
  let (domain, _, tb, _) ← unpackFour a.2
  let res ← meth a.1 "_match_traceback" [tb]
  if (← readP a.1 "domain") = .none then return res
  else if (← truthM (← readP a.1 "inclusive")) = true then do if (← truthM res) = true then eqM domain (← readP a.1 "domain") else return res
  else do if (← truthM res) = true then return res else neM domain (← readP a.1 "domain")
def FilterMatchAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackFour a.2 w s y fun domain _ tb s => Meth a.1 "_match_traceback" [tb] w s y fun res s => ReadP a.1 "domain" w s y fun d s => (d = .none → y = (.ok res, s)) ∧
  (¬d = .none → ReadP a.1 "inclusive" w s y fun i s => Truth i w s y fun i s =>
    (i = true → Truth res w s y fun b s => (b = true → ReadP a.1 "domain" w s y fun d s => Compared domain d w s y fun r s => y = (.ok r, s)) ∧ (¬b = true → y = (.ok res, s))) ∧
    (¬i = true → Truth res w s y fun b s => (b = true → y = (.ok res, s)) ∧ (¬b = true → ReadP a.1 "domain" w s y fun d s => NotSame domain d w s y fun r s => y = (.ok r, s))))
theorem notSame_last {a b w s} {y : R V} : (NotSame a b w s y fun v s => y = (.ok v, s)) ↔ y = neM a b w s := (notSame_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem filterMatch_iff {a w s y} : FilterMatchAt a w s y ↔ y = filterMatch a w s := by
  unfold FilterMatchAt filterMatch; simp only [bind_run, ite_run]
  exact unpackFour_iff fun _ _ _ _ _ => meth_iff fun _ _ => readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ =>
    if_iff (truth_iff fun _ _ => if_iff (readP_iff fun _ _ => compared_last) Iff.rfl) (truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => notSame_last)))

/-! ### DomainFilter (:401-412) -/
def domInit (a : V × V × V) : M V := do let _ ← call "super().__init__" [a.1, a.2.1]; initA a.1 [("_domain", a.2.2)]
def DomInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [a.1, a.2.1] s) y fun _ s => PutAll a.1 w y [("_domain", a.2.2)] s
theorem domInit_iff {a w s y} : DomInitAt a w s y ↔ y = domInit a w s := by unfold DomInitAt domInit; rw [bind_run]; exact on_iff fun _ _ => putAll_iff
def domGet (o : V) : M V := readP o "_domain"
def DomGetAt (o : V) := GiveAt "_domain" o
def domMatch (a : V × V) : M V := do let (domain, _, _, _) ← unpackFour a.2; let r ← eqM domain (← readP a.1 "domain"); xorNot a.1 r
def DomMatchAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackFour a.2 w s y fun domain _ _ s => ReadP a.1 "domain" w s y fun d s => Compared domain d w s y fun r s => XorNot a.1 r w s y
theorem domMatch_iff {a w s y} : DomMatchAt a w s y ↔ y = domMatch a w s := by unfold DomMatchAt domMatch; simp only [bind_run]; exact unpackFour_iff fun _ _ _ _ _ => readP_iff fun _ _ => compared_iff fun _ _ => xorNot_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
