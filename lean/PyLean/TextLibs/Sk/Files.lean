import PyLean.TextLibs.Sk.IO

/-! Lib/socket.py:248-276, 308-350, 470-481: __repr__, makefile and _check_sendfile_params, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### __repr__ (:248-276) -/
/-- An int, a bool, or a constant of the platform -/
def intP (P : Plat) : V → Option Int | .meth n => P n | v => numOf v
/-- `str(v)`: bytes have the text of their repr. -/
def strB (v : V) : M T := if (rawIn v).isSome = true then reprB v else strM v
def StrB {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((rawIn v).isSome = true → ReprB v w s y K) ∧ (¬(rawIn v).isSome = true → Str v w s y K)
theorem strB_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : StrB v w s y K ↔ y = Then (strB v w s) k := by unfold StrB strB; rw [ite_run, then_ite]; exact if_iff (reprB_iff h) (str_iff h)
/-- `%s`: the constants are members of an IntEnum, whose text is that of the int. -/
def strP (P : Plat) (v : V) : M T := match v with | .meth n => (match P n with | some i => numT i | none => strM (.meth n)) | v => strB v
def StrP {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ n i, v = .meth n → P n = some i → IsNumT i s y fun t => K t s) ∧ ((∀ n, v = .meth n → P n = none) → StrB v w s y K)
theorem num_iff {β : Type} {n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : IsNumT n s y K ↔ y = Then (numT n w s) k := by
  unfold IsNumT; rw [show numT n = if Long n then raise limitX else pure (Bd.num n) from rfl, ite_run, then_ite]; exact if_iff Iff.rfl (h _)
theorem strP_iff {β : Type} {P v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : StrP P v w s y K ↔ y = Then (strP P v w s) k := by
  unfold StrP strP; cases v with
  | meth n =>
    dsimp only; cases e : P n with
    | some i => exact Iff.trans ⟨fun g => g.1 n i rfl e, fun g => ⟨fun _ _ a b => (by cases a; rw [e] at b; cases b; exact g), fun q => absurd (e.symm.trans (q n rfl)) (by simp)⟩⟩ (num_iff fun _ => h _ _)
    | none => exact Iff.trans ⟨fun g => g.2 fun _ a => (by cases a; exact e), fun g => ⟨fun _ _ a b => (by cases a; rw [e] at b; cases b), fun _ => g⟩⟩ (strB_iff h)
  | _ => exact Iff.trans ⟨fun g => g.2 fun _ a => (by cases a), fun g => ⟨fun _ _ a => (by cases a), fun _ => g⟩⟩ (strB_iff h)
/-- `%i` of the i-th argument (Objects/unicode_format.c:323-416, mainformatlong): an int, also one of a subclass, is its own number, and no __int__ of it is called; a text, bytes and what else has no number are a TypeError without a call, also when they are of a subclass, and `int(v)` would read them. Any other object, and one of a subclass of float, gives a number by its __int__, or its __index__ where there is no __int__ (PyNumber_Long): this is the call `int`. A TypeError there, that of an answer that is no int among them, gets a text of its own. -/
def noIntX (k : Kinds) (i : Nat) (v : V) : X := typeX (cs "format argument " ++ (Bd.num i ++ (cs ": %i requires a real number, not " ++ k.fullOf v)))
/-- Is v an object whose class can have an __int__? A text, a tuple or an object with bytes in it (a bytes, a memoryview) has none, whatever its class is. -/
def asksInt (k : Kinds) (v : V) : Prop := isObj v = true ∧ ((isObj (k.see v) = true ∧ rawOf k v = none) ∨ (fltOf (k.see v)).isSome = true)
instance {k v} : Decidable (asksInt k v) := by unfold asksInt; infer_instance
def intI (P : Plat) (k : Kinds) (i : Nat) (v : V) : M T := match intP P (k.see v) with
  | some n => numT n
  | none => if asksInt k v then do match ← tryE (call "int" [v]) ["TypeError"] with | .inl _ => raise (noIntX k i v) | .inr r => (match numOf (k.see r) with | some n => numT n | none => raise (noIntX k i v))
    else match fltOf v with
    | some x => (match fltInt x with | .ok n => numT n | .error e => raise e)
    | none => raise (noIntX k i v)
def IntI {β : Type} (P : Plat) (k : Kinds) (i : Nat) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  let Wrong : S → Prop := fun s => y = (.error (typeX (cs "format argument " ++ (Bd.num i ++ (cs ": %i requires a real number, not " ++ k.fullOf v)))), s)
  (∀ n, intP P (k.see v) = some n → IsNumT n s y fun t => K t s) ∧ (intP P (k.see v) = none →
  (asksInt k v → Or (w.ask "int" [v] s) ["TypeError"] y (fun _ s => Wrong s) fun r s => (∀ n, numOf (k.see r) = some n → IsNumT n s y fun t => K t s) ∧ (numOf (k.see r) = none → Wrong s)) ∧
  (¬asksInt k v → (∀ x, fltOf v = some x → ∀ r, FltInt x r → (∀ n, r = .ok n → IsNumT n s y fun t => K t s) ∧ ∀ e, r = .error e → y = (.error e, s)) ∧ (fltOf v = none → Wrong s)))
theorem intI_iff {β : Type} {P q i v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : IntI P q i v w s y K ↔ y = Then (intI P q i v w s) k := by
  unfold IntI intI; dsimp only; rw [opt_two]; cases intP P (q.see v) with
  | some n => exact num_iff fun _ => h _ _
  | none =>
    dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ ?_
    · simp only [bind_run, tryE_run, then_then, then_else]
      refine or_iff (fun _ _ => Iff.rfl) fun r s => ?_
      rw [opt_two]; cases numOf (q.see r) with | some n => exact num_iff fun _ => h _ _ | none => exact Iff.rfl
    · rw [opt_two]; cases fltOf v with
      | none => exact Iff.rfl
      | some x =>
        dsimp only; rw [one_iff fun _ => fltInt_iff]; cases fltInt x with
        | ok n => exact Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (num_iff fun _ => h _ _)
        | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩
/-- `", laddr=%s" % str(v)` for a true answer v of the method n; an OSError or AttributeError anywhere there is nothing. -/
def addrM (o : V) (n lead : String) : M T := tryX (do let v ← meth o n; if (← truthM v) = true then do let t ← strB v; return cs lead ++ t else return []) ["OSError", "AttributeError"] fun _ => return []
def AddrAt {β : Type} (o : V) (n lead : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  Attempt (fun r : R T => Meth o n [] w s r fun v s => Truth v w s r fun b s => (b = true → StrB v w s r fun t s => r = (.ok (cs lead ++ t), s)) ∧ (¬b = true → r = (.ok [], s))) ["OSError", "AttributeError"] y (fun _ s => K [] s) K
theorem addr_iff {β : Type} {o n l w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : AddrAt o n l w s y K ↔ y = Then (addrM o n l w s) k := by
  unfold AddrAt addrM; rw [try_run, then_else]
  exact attempt_iff (fun _ => by simp only [bind_run, ite_run]; exact meth_iff fun _ _ => truth_iff fun _ _ => if_iff (strB_iff fun _ _ => Iff.rfl) Iff.rfl) (fun _ _ => h _ _) h
def headText (m q : T) (c : Bool) (fd f t p : T) : T := cs "<" ++ (m ++ (cs "." ++ (q ++ ((if c = true then cs " [closed]" else []) ++ (cs " fd=" ++ (fd ++ (cs ", family=" ++ (f ++ (cs ", type=" ++ (t ++ (cs ", proto=" ++ p)))))))))))
def sockRepr (a : Plat × Kinds × V) : M V := do
  let (P, k, o) := a
  if plain o = true then readP o "fileno" else do
  let c ← getOr o "_closed" (.bool false)
  let m ← readP (← readP o "__class__") "__module__"; let q ← readP (← readP o "__class__") "__qualname__"; let b ← truthM c
  let fd ← meth o "fileno"; let f ← readP o "family"; let t ← readP o "type"; let p ← readP o "proto"
  let m ← strP P m; let q ← strP P q; let fd ← intI P k 4 fd; let f ← strP P f; let t ← strP P t; let p ← intI P k 7 p
  let r := headText m q b fd f t p
  if (← truthM c) = true then return .str (r ++ cs ">") else do
    let l ← addrM o "getsockname" ", laddr="; let g ← addrM o "getpeername" ", raddr="; return .str (r ++ (l ++ (g ++ cs ">")))
def SockReprAt (a : Plat × Kinds × V) (w : World) (s : S) (y : R V) : Prop :=
  let P := a.1; let k := a.2.1; let o := a.2.2
  -- None, a number and a text have no _closed, and a class with a name
  (plain o = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ cs "' object has no attribute 'fileno'"))), s)) ∧ (¬plain o = true →
  GetOr o "_closed" (.bool false) w s y fun c s => ReadP o "__class__" w s y fun d s => ReadP d "__module__" w s y fun m s => ReadP o "__class__" w s y fun d s => ReadP d "__qualname__" w s y fun q s => Truth c w s y fun b s =>
  Meth o "fileno" [] w s y fun fd s => ReadP o "family" w s y fun f s => ReadP o "type" w s y fun t s => ReadP o "proto" w s y fun p s =>
  StrP P m w s y fun m s => StrP P q w s y fun q s => IntI P k 4 fd w s y fun fd s => StrP P f w s y fun f s => StrP P t w s y fun t s => IntI P k 7 p w s y fun p s =>
  ∀ r, r = cs "<" ++ m ++ cs "." ++ q ++ (if b = true then cs " [closed]" else []) ++ cs " fd=" ++ fd ++ cs ", family=" ++ f ++ cs ", type=" ++ t ++ cs ", proto=" ++ p →
  Truth c w s y fun b s => (b = true → y = (.ok (.str (r ++ cs ">")), s)) ∧
    (¬b = true → AddrAt o "getsockname" ", laddr=" w s y fun l s => AddrAt o "getpeername" ", raddr=" w s y fun g s => y = (.ok (.str (r ++ (l ++ (g ++ cs ">")))), s)))
theorem sockRepr_iff {a w s y} : SockReprAt a w s y ↔ y = sockRepr a w s := by
  obtain ⟨P, k, o⟩ := a
  unfold SockReprAt sockRepr; dsimp only; rw [ite_run]; refine if_iff2 (fun h => ?_) fun _ => ?_
  · unfold readP; rw [ite_run, if_pos h]; exact Iff.rfl
  simp only [bind_run, ite_run]
  refine getOr_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ =>
    strP_iff fun _ _ => strP_iff fun _ _ => intI_iff fun _ _ => strP_iff fun _ _ => strP_iff fun _ _ => intI_iff fun _ _ => ?_
  rw [one_iff fun _ => Iff.rfl]; unfold headText; simp only [List.append_assoc]
  exact truth_iff fun _ _ => if_iff Iff.rfl (addr_iff fun _ _ => addr_iff fun _ _ => Iff.rfl)

/-! ### makefile (:308-350) -/
def noBytesX : X := typeX (cs "a bytes-like object is required, not 'str'")
def noInX (v : V) : X := typeX (cs "argument of type '" ++ (kindName v ++ cs "' is not a container or iterable"))
/-- Is v no object that has to be asked for `==`? -/
def known (k : Kinds) (v : V) : Bool := !isObj (asText k v)
/-- The members of a container that is no text, when none of them has to be asked -/
def membersOf (k : Kinds) (m : V) : Option (List V) := match m with | .str _ => none | m => (Fi.itemsT m).bind fun l => if l.all (known k) = true then some l else none
/-- `c in m` for a letter c -/
def hasC (k : Kinds) (c : String) (m : V) : M Bool := if (rawIn m).isSome = true then raise noBytesX else if (fltOf m).isSome = true then raise (noInX m) else match membersOf k m with
  | some l => return l.any fun u => decide (asText k u = st c)
  | none => inM (st c) m
def HasC {β : Type} (k : Kinds) (c : String) (m : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((rawIn m).isSome = true → y = (.error noBytesX, s)) ∧ (¬(rawIn m).isSome = true →
  ((fltOf m).isSome = true → y = (.error (noInX m), s)) ∧ (¬(fltOf m).isSome = true → (∀ l, membersOf k m = some l → ((∃ u ∈ l, asText k u = .str (cs c)) → K true s) ∧ (¬(∃ u ∈ l, asText k u = .str (cs c)) → K false s)) ∧
    (membersOf k m = none → InAt (.str (cs c)) m w s y K)))
theorem hasC_iff {β : Type} {q c m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : HasC q c m w s y K ↔ y = Then (hasC q c m w s) k := by
  unfold HasC hasC; rw [ite_run, then_ite, ite_run, then_ite]; refine if_iff Iff.rfl (if_iff Iff.rfl ?_)
  rw [opt_two]; cases membersOf q m with
  | none => exact in_iff h
  | some l =>
    dsimp only; refine (dec_iff h).trans ?_
    rw [show decide (∃ u ∈ l, asText q u = .str (cs c)) = l.any fun u => decide (asText q u = st c) from by rw [Bool.eq_iff_iff, List.any_eq_true]; simp only [decide_eq_true_eq]; exact Iff.rfl]; exact Iff.rfl
/-- The exception for v as a member of a set, none when it can be hashed: a tuple is hashed by its members, and a TypeError of hash() gets another text (Objects/setobject.c:345-373). -/
def noSetX (k : Kinds) (v : V) : Option X := (hashOf k v).map fun e => if e.mro.head? = some (cs "TypeError") then typeX (cs "cannot use '" ++ (k.fullOf v ++ (cs "' as a set element (" ++ (e.text ++ cs ")")))) else e
def letters : List V := [st "r", st "w", st "b"]
def fitsM (k : Kinds) : List V → Bool → M Bool | [], b => return b | v :: l, b => match noSetX k v with | some e => raise e | none => fitsM k l (b && letters.contains (asText k v))
/-- `set(mode) <= {"r", "w", "b"}` -/
def modeFits (k : Kinds) (m : V) : M Bool := match Fi.itemsT (k.see m) with
  | some l => fitsM k l true
  | none => if isObj m = true then do fitsM k (← listU (← call "iter" [m])) true else raise (Fi.notIterX m)
/-- Of the members l the first that cannot be in a set raises; else the answer says whether each is one of the three letters. -/
def FitsAt {β : Type} (k : Kinds) (l : List V) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (∀ a v b e, l = a ++ v :: b → (∀ u ∈ a, noSetX k u = none) → noSetX k v = some e → y = (.error e, s)) ∧
  ((∀ u ∈ l, noSetX k u = none) → ((∀ u ∈ l, asText k u = .str (cs "r") ∨ asText k u = .str (cs "w") ∨ asText k u = .str (cs "b")) → K true s) ∧ (¬(∀ u ∈ l, asText k u = .str (cs "r") ∨ asText k u = .str (cs "w") ∨ asText k u = .str (cs "b")) → K false s))
theorem letter_iff {k u} : letters.contains (asText k u) = true ↔ (asText k u = .str (cs "r") ∨ asText k u = .str (cs "w") ∨ asText k u = .str (cs "b")) := by simp [letters, st]
theorem fits_iff {β : Type} {q w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) {l} : FitsAt q l s y K ↔ y = Then (fitsM q l true w s) k := by
  have run : ∀ l b, (∀ u ∈ l, noSetX q u = none) → fitsM q l b w s = (.ok (b && l.all fun u => letters.contains (asText q u)), s) := by
    intro l; induction l with
    | nil => intro b _; simp [fitsM]; rfl
    | cons v l ih => intro b g; unfold fitsM; rw [g v (by simp)]; dsimp only; rw [ih _ fun u hu => g u (by simp [hu])]; simp [Bool.and_assoc]
  have bad : ∀ a v b e c, (∀ u ∈ a, noSetX q u = none) → noSetX q v = some e → fitsM q (a ++ v :: b) c w s = (.error e, s) := by
    intro a; induction a with
    | nil => intro v b e c _ g; show fitsM q (v :: b) c w s = _; unfold fitsM; rw [g]; rfl
    | cons u a ih => intro v b e c g g'; show fitsM q (u :: (a ++ v :: b)) c w s = _; unfold fitsM; rw [g u (by simp)]; exact ih v b e _ (fun x hx => g x (by simp [hx])) g'
  by_cases all : ∀ u ∈ l, noSetX q u = none
  · rw [run l true all]
    have e : (∀ u ∈ l, asText q u = .str (cs "r") ∨ asText q u = .str (cs "w") ∨ asText q u = .str (cs "b")) ↔ (l.all fun u => letters.contains (asText q u)) = true := by rw [List.all_eq_true]; exact forall_congr' fun u => imp_congr Iff.rfl letter_iff.symm
    refine Iff.trans ⟨fun g => g.2 all, fun g => ⟨fun a v b x e1 _ e3 => (by rw [all v (by simp [e1])] at e3; cases e3), fun _ => g⟩⟩ ?_
    rw [e]; refine Iff.trans ?_ (h _ _); cases (l.all fun u => letters.contains (asText q u)) <;> simp
  · have : ∃ a v b x, l = a ++ v :: b ∧ (∀ u ∈ a, noSetX q u = none) ∧ noSetX q v = some x := by
      clear run bad h; induction l with
      | nil => exact absurd (fun _ hu => by cases hu) all
      | cons v l ih =>
        cases e : noSetX q v with
        | some x => exact ⟨[], v, l, x, rfl, fun _ hu => (by cases hu), e⟩
        | none =>
          obtain ⟨a, u, b, x, h1, h2, h3⟩ := ih fun g => all fun u hu => by rcases List.mem_cons.1 hu with rfl | hu; exact e; exact g u hu
          exact ⟨v :: a, u, b, x, by rw [h1]; rfl, fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact e; exact h2 z hz, h3⟩
    obtain ⟨a, v, b, x, h1, h2, h3⟩ := this
    subst h1; rw [bad a v b x true h2 h3]
    refine ⟨fun g => g.1 a v b x rfl h2 h3, fun g => ⟨fun a' v' b' x' e1 e2 e3 => ?_, fun g' => absurd g' all⟩⟩
    have := bad a' v' b' x' true e2 e3; rw [← e1, bad a v b x true h2 h3] at this; cases this; exact g
def ModeFits {β : Type} (k : Kinds) (m : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ l, Fi.itemsT (k.see m) = some l → FitsAt k l s y K) ∧ (Fi.itemsT (k.see m) = none →
  (isObj m = true → On (w.ask "iter" [m] s) y fun l s => IsList l s y fun l => FitsAt k l s y K) ∧ (¬isObj m = true → y = (.error (typeX (cs "'" ++ (kindName m ++ cs "' object is not iterable"))), s)))
theorem modeFits_iff {β : Type} {q m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ModeFits q m w s y K ↔ y = Then (modeFits q m w s) k := by
  unfold ModeFits modeFits; rw [opt_two]; cases Fi.itemsT (q.see m) with
  | some l => exact fits_iff h
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl; simp only [bind_run, then_then]; exact on_iff fun _ _ => list_iff fun _ => fits_iff h
structure MakeArgs where
  mode : Option V := none
  buffering : Option V := none
  encoding : Option V := none
  errors : Option V := none
  newline : Option V := none
def wrapM (mode b e r n : V) : M V := do
  let e ← call "io.text_encoding" [e]; let t ← call "io.TextIOWrapper" [b, e, r, n]; let _ ← setV t "mode" mode; return t
/-- -1 for None, and the default size for what is below 0 -/
def sizeM (P : Plat) (v : V) : M V := do let v := if v = .none then V.int (-1) else v; if (← neg P v) = true then readP (cls "io") "DEFAULT_BUFFER_SIZE" else return v
def SizeAt {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ∀ u, ((v = .none → u = .int (-1)) ∧ (¬v = .none → u = v)) → Neg P u w s y fun b s => (b = true → ReadP (.meth (cs "io")) "DEFAULT_BUFFER_SIZE" w s y K) ∧ (¬b = true → K u s)
theorem pick_iff {α : Type} {p : Prop} [Decidable p] {a b u : α} : ((p → u = a) ∧ (¬p → u = b)) ↔ u = if p then a else b := by by_cases h : p <;> simp [h]
theorem size_iff {β : Type} {P v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SizeAt P v w s y K ↔ y = Then (sizeM P v w s) k := by
  unfold SizeAt sizeM; rw [one_iff fun _ => pick_iff]; simp only [bind_run, then_then, ite_run, then_ite]; exact cmpP_iff fun _ _ => if_iff (readP_iff h) (h _ _)
def makefileM (a : Plat × Kinds × V × MakeArgs) : M V := do
  let (P, k, o, c) := a
  let mode := dflt c.mode (st "r"); let m := asText k mode
  if (← modeFits k mode) = true then do
    let wr ← hasC k "w" m; let rd ← (do let r ← hasC k "r" m; return r || !wr : M Bool); let bin ← hasC k "b" m
    let raw ← call "SocketIO" [o, .str ((if rd = true then cs "r" else []) ++ (if wr = true then cs "w" else []))]
    let _ ← setV o "_io_refs" (← plusM "+=" (← readP o "_io_refs") (.int 1))
    let n ← sizeM P (dflt c.buffering .none)
    if (← eqP P n (.int 0)) = true then do if bin = true then return raw else raise (valueX (cs "unbuffered streams must be binary"))
    else do
      let b ← (if rd = true ∧ wr = true then call "io.BufferedRWPair" [raw, raw, n] else call (if rd = true then "io.BufferedReader" else "io.BufferedWriter") [raw, n] : M V)
      if bin = true then return b else wrapM mode b (dflt c.encoding .none) (dflt c.errors .none) (dflt c.newline .none)
  else do let t ← reprB mode; raise (valueX (cs "invalid mode " ++ (t ++ cs " (only r, w, b allowed)")))
def MakefileAt (a : Plat × Kinds × V × MakeArgs) (w : World) (s : S) (y : R V) : Prop :=
  let P := a.1; let k := a.2.1; let o := a.2.2.1; let c := a.2.2.2
  ∀ mode, Arg c.mode (.str (cs "r")) mode → ∀ buffering, Arg c.buffering .none buffering → ∀ encoding, Arg c.encoding .none encoding → ∀ errors, Arg c.errors .none errors → ∀ newline, Arg c.newline .none newline →
  ∀ m, ((∀ t, k.see mode = .str t → m = .str t) ∧ ((∀ t, k.see mode ≠ .str t) → m = mode)) →
  ModeFits k mode w s y fun ok s =>
    (ok = true → HasC k "w" m w s y fun wr s => HasC k "r" m w s y fun r s => ∀ rd, rd = (r || !wr) → HasC k "b" m w s y fun bin s =>
      On (w.ask "SocketIO" [o, .str ((if rd = true then cs "r" else []) ++ (if wr = true then cs "w" else []))] s) y fun raw s => ReadP o "_io_refs" w s y fun n s => PlusAt "+=" n (.int 1) w s y fun n s => Put o "_io_refs" n w s y fun s =>
      SizeAt P buffering w s y fun n s => EqP P n (.int 0) w s y fun z s =>
        (z = true → (bin = true → y = (.ok raw, s)) ∧ (¬bin = true → y = (.error (valueX (cs "unbuffered streams must be binary")), s))) ∧
        (¬z = true →
          let Done : V → S → Prop := fun b s => (bin = true → y = (.ok b, s)) ∧ (¬bin = true → On (w.ask "io.text_encoding" [encoding] s) y fun e s => On (w.ask "io.TextIOWrapper" [b, e, errors, newline] s) y fun t s => Put t "mode" mode w s y fun s => y = (.ok t, s))
          (rd = true ∧ wr = true → On (w.ask "io.BufferedRWPair" [raw, raw, n] s) y Done) ∧ (¬(rd = true ∧ wr = true) → (rd = true → On (w.ask "io.BufferedReader" [raw, n] s) y Done) ∧ (¬rd = true → On (w.ask "io.BufferedWriter" [raw, n] s) y Done)))) ∧
    (¬ok = true → ReprB mode w s y fun t s => y = (.error (valueX (cs "invalid mode " ++ (t ++ cs " (only r, w, b allowed)"))), s))
theorem wrap_iff {m b e r n w s} {y : R V} : (On (w.ask "io.text_encoding" [e] s) y fun e s => On (w.ask "io.TextIOWrapper" [b, e, r, n] s) y fun t s => Put t "mode" m w s y fun s => y = (.ok t, s)) ↔ y = wrapM m b e r n w s := by
  unfold wrapM; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Iff.rfl
theorem makefile_iff {a w s y} : MakefileAt a w s y ↔ y = makefileM a w s := by
  obtain ⟨P, k, o, c⟩ := a
  unfold MakefileAt makefileM; dsimp only
  rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => asText_iff]; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine modeFits_iff fun _ _ => if_iff (hasC_iff fun wr _ => hasC_iff fun r _ => ?_) (reprB_iff fun _ _ => Iff.rfl)
  rw [one_iff fun _ => Iff.rfl]
  refine hasC_iff fun bin _ => on_iff fun raw _ => readP_iff fun _ _ => plusAt_iff fun _ _ => put_iff fun _ _ => size_iff fun n _ => eqP_iff fun _ _ => if_iff (if_iff Iff.rfl Iff.rfl) ?_
  refine if_iff (on_iff fun _ _ => if_iff Iff.rfl wrap_iff) ?_
  generalize (r || !wr) = rd; cases rd
  · exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun q => absurd q (by simp), fun _ => g⟩⟩ (on_iff fun _ _ => if_iff Iff.rfl wrap_iff)
  · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun q => absurd rfl q⟩⟩ (on_iff fun _ _ => if_iff Iff.rfl wrap_iff)

/-! ### _check_sendfile_params (:470-481) -/
/-- The bit i of an int, as two's complement without end -/
def bitI : Int → Nat → Bool | .ofNat n, i => n.testBit i | .negSucc n, i => !n.testBit i
/-- Is `a & n` not 0? -/
def meets (a : Int) (n : Nat) : Bool := (List.range n).any fun i => bitI a i && n.testBit i
theorem meets_iff {a n} : (∃ i, bitI a i = true ∧ n.testBit i = true) ↔ meets a n = true := by
  unfold meets; rw [List.any_eq_true]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, List.mem_range.2 (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h2)), by simp [h1, h2]⟩
  · rintro ⟨i, _, h⟩; exact ⟨i, by simpa using h⟩
def noAndX (v : V) : X := typeX (cs "unsupported operand type(s) for &: '" ++ (kindName v ++ cs "' and 'SocketKind'"))
/-- `v & SOCK_STREAM` as a condition -/
def streams (P : Plat) (v : V) : M Bool := if asks P v = true ∨ asks P (cls "SOCK_STREAM") = true then isA "&" [v, cls "SOCK_STREAM"] else match intP P v with
  | some i => return meets i ((P (cs "SOCK_STREAM")).getD 0).toNat
  | none => raise (noAndX v)
def Streams {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (asks P v = true ∨ asks P (.meth (cs "SOCK_STREAM")) = true → IsA "&" [v, .meth (cs "SOCK_STREAM")] w s y K) ∧
  (¬(asks P v = true ∨ asks P (.meth (cs "SOCK_STREAM")) = true) → (∀ i, intP P v = some i → ∀ n : Nat, n = ((P (cs "SOCK_STREAM")).getD 0).toNat →
    ((∃ b, bitI i b = true ∧ n.testBit b = true) → K true s) ∧ (¬(∃ b, bitI i b = true ∧ n.testBit b = true) → K false s)) ∧ (intP P v = none → y = (.error (noAndX v), s)))
theorem streams_iff {β : Type} {P v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Streams P v w s y K ↔ y = Then (streams P v w s) k := by
  unfold Streams streams; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  rw [opt_two]; cases intP P v with
  | none => exact Iff.rfl
  | some i => dsimp only; rw [one_iff fun _ => Iff.rfl, meets_iff]; refine Iff.trans ?_ (h _ _); cases meets i ((P (cs "SOCK_STREAM")).getD 0).toNat <;> simp
/-- `isinstance(v, int)`: an object is asked. -/
def isInt (P : Plat) (v : V) : M Bool := if asks P v = true then isA "isinstance" [v, cls "int"] else return (intP P v).isSome
def IsInt {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (asks P v = true → IsA "isinstance" [v, .meth (cs "int")] w s y K) ∧ (¬asks P v = true → K (intP P v).isSome s)
theorem isInt_iff {β : Type} {P v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsInt P v w s y K ↔ y = Then (isInt P v w s) k := by unfold IsInt isInt; rw [ite_run, then_ite]; exact if_iff (isA_iff h) (h _ _)
def gotT (t : T) : T := cs "count must be a positive integer (got " ++ (t ++ cs ")")
def checkM (a : Plat × Kinds × V × V × V × V) : M V := do
  let (P, k, o, file, _, count) := a
  if (← hasC k "b" (asText k (← getOr file "mode" (st "b")))) = true then do
    if (← streams P (← readP o "type")) = true then do
      if count = .none then return .none
      else do
        if (← isInt P count) = true then do if (← noneLeft P count) = true then do let t ← reprB count; raise (valueX (gotT t)) else return .none
        else do let t ← reprB count; raise (typeX (gotT t))
    else raise (valueX (cs "only SOCK_STREAM type sockets are supported"))
  else raise (valueX (cs "file should be opened in binary mode"))
def CheckAt (a : Plat × Kinds × V × V × V × V) (w : World) (s : S) (y : R V) : Prop :=
  let P := a.1; let k := a.2.1; let o := a.2.2.1; let file := a.2.2.2.1; let count := a.2.2.2.2.2
  GetOr file "mode" (.str (cs "b")) w s y fun v s => ∀ m, ((∀ t, k.see v = .str t → m = .str t) ∧ ((∀ t, k.see v ≠ .str t) → m = v)) → HasC k "b" m w s y fun b s => (¬b = true → y = (.error (valueX (cs "file should be opened in binary mode")), s)) ∧
    (b = true → ReadP o "type" w s y fun t s => Streams P t w s y fun b s => (¬b = true → y = (.error (valueX (cs "only SOCK_STREAM type sockets are supported")), s)) ∧
      (b = true → (count = .none → y = (.ok .none, s)) ∧ (¬count = .none → IsInt P count w s y fun b s =>
        (¬b = true → ReprB count w s y fun t s => y = (.error (typeX (cs "count must be a positive integer (got " ++ (t ++ cs ")"))), s)) ∧
        (b = true → NoneLeft P count w s y fun b s => (b = true → ReprB count w s y fun t s => y = (.error (valueX (cs "count must be a positive integer (got " ++ (t ++ cs ")"))), s)) ∧ (¬b = true → y = (.ok .none, s))))))
theorem check_iff {a w s y} : CheckAt a w s y ↔ y = checkM a w s := by
  obtain ⟨P, k, o, file, off, count⟩ := a
  unfold CheckAt checkM; simp only [bind_run, ite_run]
  refine getOr_iff fun _ _ => (one_iff fun _ => asText_iff).trans <| hasC_iff fun _ _ => and_comm.trans (if_iff ?_ Iff.rfl)
  refine readP_iff fun _ _ => streams_iff fun _ _ => and_comm.trans (if_iff (if_iff Iff.rfl ?_) Iff.rfl)
  refine isInt_iff fun _ _ => and_comm.trans (if_iff ?_ (reprB_iff fun _ _ => Iff.rfl))
  exact cmpP_iff fun _ _ => if_iff (reprB_iff fun _ _ => Iff.rfl) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
