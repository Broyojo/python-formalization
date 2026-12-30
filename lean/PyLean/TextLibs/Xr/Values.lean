import PyLean.TextLibs.Os.Walk
import PyLean.TextLibs.Ut.Nums

/-! Lib/xmlrpc/client.py: escape, the exceptions, DateTime and Binary (:148-406), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### Values -/
def attrX (v : V) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ (kindOf v ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))
def cls (n : String) : V := .meth (cs n)
def bytesV (t : T) : V := V.list [cls "bytes", .str t]
def arrayV (t : T) : V := V.list [cls "bytearray", .str t]
/-- An object that the module itself has made, such as the DateTime of _datetime: the name of its class and what it holds. A tuple, bytes and a bytearray are no such objects. -/
def isMade (v : V) : Bool := match v with | .cons (.meth n) _ => decide (n ≠ cs "tuple" ∧ n ≠ cs "bytes" ∧ n ≠ cs "bytearray") | _ => false
/-- The type of a value is known by the value. -/
def typed (v : V) : Bool := Os.known v
/-- What a value does is known too: it is None, a bool, an int, a text, bytes, a bytearray, a tuple, a list or a dict. Of an object that the module has made only the type is known, and it is asked as every other object is. -/
def known (v : V) : Bool := typed v && !isMade v
/-- The members of bytes or of a bytearray -/
def rawOf (v : V) : Option T := match v with | .cons (.meth n) (.cons (.str t) .nil) => if n = cs "bytes" ∨ n = cs "bytearray" then some t else none | _ => none
theorem raw_iff {v t} : rawOf v = some t ↔ v = bytesV t ∨ v = arrayV t := by
  constructor
  · intro h; unfold rawOf at h; split at h
    · split at h
      · rename_i q; cases h; rcases q with rfl | rfl; exact .inl rfl; exact .inr rfl
      · cases h
    · cases h
  · rintro (rfl | rfl) <;> rfl
/-- `v.replace(c, new)` for one character c: each c of a text becomes new. An object is asked. -/
def replaceV (c : Nat) (new : T) (v : V) : M V := match v with
  | .str t => return .str (t.flatMap fun x => if x = c then new else [x])
  | v => if known v = false then call "replace" [v, .str [c], .str new] else if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else raise (attrX v "replace")
def ReplaceV (c : Nat) (new : T) (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ t, v = .str t → x = (.ok (.str (t.flatMap fun x => if x = c then new else [x])), s)) ∧ ((∀ t, v ≠ .str t) →
  (known v = false → x = w.ask "replace" [v, .str [c], .str new] s) ∧ (¬known v = false → ((rawOf v).isSome = true → x = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true → x = (.error (attrX v "replace"), s))))
/-- The name of the class of self, which may be a subclass -/
def ownClass (c : String) (s : S) : T := match s.attrs (cs "self.__class__.__name__") with | some (.str t) => t | _ => cs c
def noOwn (n : String) (c : T) : X := builtinX "AttributeError" [] (cs "'" ++ (Dt.cut100 c ++ (cs "' object has no attribute '" ++ (cs (n.drop 5).toString ++ cs "'"))))
/-- `self.x`, where n is "self.x" -/
def ownA (n c : String) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (.error (noOwn n (ownClass c s)), s)
/-- The attribute n of self goes on in K; when there is none, the AttributeError has the name of the class of self and that of the attribute. -/
def Own {β : Type} (s : S) (n c : String) (y : R β) (K : V → Prop) : Prop := (∀ v, s.attrs (cs n) = some v → K v) ∧
  (s.attrs (cs n) = none → (∀ t, s.attrs (cs "self.__class__.__name__") = some (.str t) → y = (.error (noOwn n t), s)) ∧ ((∀ t, s.attrs (cs "self.__class__.__name__") ≠ some (.str t)) → y = (.error (noOwn n (cs c)), s)))
theorem own_iff' {β : Type} {n c : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, s.attrs (cs n) = some v → (K v ↔ y = k v s)) : Own s n c y K ↔ y = Then (ownA n c w s) k := by
  unfold Own ownA
  cases e : s.attrs (cs n) with
  | some v => exact ⟨fun q => (h v e).1 (q.1 v rfl), fun q => ⟨fun _ e' => (by cases e'; exact (h v e).2 q), fun e => by cases e⟩⟩
  | none =>
    refine (Iff.intro (fun q => q.2 rfl) fun q => ⟨fun _ e => (by cases e), fun _ => q⟩).trans ?_
    show _ ↔ y = (.error (noOwn n (ownClass c s)), s)
    unfold ownClass
    generalize s.attrs (cs "self.__class__.__name__") = z
    have no : (∀ t, z ≠ some (.str t)) → ((∀ t, z = some (.str t) → y = (.error (noOwn n t), s)) ∧ ((∀ t, z ≠ some (.str t)) → y = (.error (noOwn n (cs c)), s)) ↔ y = (.error (noOwn n (cs c)), s)) :=
      fun f => ⟨fun q => q.2 f, fun q => ⟨fun t e => absurd e (f t), fun _ => q⟩⟩
    cases z with
    | none => exact no fun _ e => by cases e
    | some v => cases v with
      | str t => exact ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun g => absurd rfl (g t)⟩⟩
      | _ => exact no fun _ e => by cases e
theorem own_iff {β : Type} {n c : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Own s n c y K ↔ y = Then (ownA n c w s) k := own_iff' fun v _ => h v
theorem ownA_some {n c w} {s : S} {v} (h : s.attrs (cs n) = some v) : ownA n c w s = (.ok v, s) := by unfold ownA; rw [h]
theorem text_or {α : Type} {v : V} {x : α} {A : T → α} {B : α} : ((∀ t, v = .str t → x = A t) ∧ ((∀ t, v ≠ .str t) → x = B)) ↔ x = match v with | .str t => A t | _ => B := by
  cases v with
  | str t => exact ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e t)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
theorem replaceV_iff {c n v w s x} : ReplaceV c n v w s x ↔ x = replaceV c n v w s := by
  have z : ((known v = false → x = w.ask "replace" [v, .str [c], .str n] s) ∧ (¬known v = false → ((rawOf v).isSome = true → x = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true → x = (.error (attrX v "replace"), s)))) ↔
      x = (if known v = false then call "replace" [v, .str [c], .str n] else if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else raise (attrX v "replace") : M V) w s := by
    simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
  unfold ReplaceV; rw [z, text_or]; cases v <;> rfl
/-- `isinstance(v, c)`: yes is the answer for a value that is no object. -/
def isA {β : Type} (yes : Bool) (v c : V) (a b : M β) : M β := if known v = true then (if yes = true then a else b) else do if (← call "isinstance" [v, c]).truth = true then a else b
def IsA {β : Type} (yes : Bool) (v c : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := (known v = true → (yes = true → A s) ∧ (¬yes = true → B s)) ∧
  (¬known v = true → On (w.ask "isinstance" [v, c] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → B s))
theorem isA_iff {β : Type} {yes v c w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IsA yes v c w s y A B ↔ y = isA yes v c a b w s := by
  unfold isA; simp only [ite_run, bind_run, ask_run]; exact if_iff (if_iff (h1 _) (h2 _)) (on_iff fun _ _ => if_iff (h1 _) (h2 _))
/-- `v.n(...)`, or `v.n` when n has a dot at its head: None, a number, a text or a container has no such thing; an object is asked. -/
def method (n : String) (v : V) (args : List V) (kw : List (T × V) := []) : M V := if known v = true then raise (attrX v (if n.startsWith "." then (n.drop 1).toString else n)) else call n (v :: args) kw
def Method (n : String) (v : V) (args : List V) (kw : List (T × V)) (w : World) (s : S) (x : R V) : Prop :=
  (known v = true → x = (.error (attrX v (if n.startsWith "." then (n.drop 1).toString else n)), s)) ∧ (¬known v = true → x = w.ask n (v :: args) s kw)
theorem method_iff {n v a k w s x} : Method n v a k w s x ↔ x = method n v a k w s := by unfold method; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl

/-- `self.n(args)`, called by another method of the class: a subclass that has its own n, which the state says under "own n", is asked; else it is the n of this class, whose body is m. -/
def through (n : String) (args : List V) (m : M V) : M V := fun w s => if (s.attrs (cs ("own " ++ n))).isSome = true then call n args [] w s else m w s
def Through (n : String) (args : List V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ((s.attrs (cs ("own " ++ n))).isSome = true → y = w.ask n args s) ∧ (¬(s.attrs (cs ("own " ++ n))).isSome = true → K s)
theorem through_iff {n a w s y} {K : S → Prop} {m : M V} (h : ∀ s, K s ↔ y = m w s) : Through n a w s y K ↔ y = through n a m w s := if_iff Iff.rfl (h s)

/-! ### escape (:149-152) -/
def escape (v : V) : M V := do replaceV 62 (cs "&gt;") (← replaceV 60 (cs "&lt;") (← replaceV 38 (cs "&amp;") v))
/-- For a text: &, < and > each become their entity, in one pass, so that the & of an entity is not written again. -/
def EscapeAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, v = .str t → y = (.ok (.str (t.flatMap fun c => if c = 38 then cs "&amp;" else if c = 60 then cs "&lt;" else if c = 62 then cs "&gt;" else [c])), s)) ∧
  ((∀ t, v ≠ .str t) → Got (ReplaceV 38 (cs "&amp;") v w s) y fun v s => Got (ReplaceV 60 (cs "&lt;") v w s) y fun v s => ReplaceV 62 (cs "&gt;") v w s y)
theorem escape_iff {v w s y} : EscapeAt v w s y ↔ y = escape v w s := by
  have k : (Got (ReplaceV 38 (cs "&amp;") v w s) y fun v s => Got (ReplaceV 60 (cs "&lt;") v w s) y fun v s => ReplaceV 62 (cs "&gt;") v w s y) ↔ y = escape v w s :=
    got_iff (fun _ => replaceV_iff) fun _ _ => got_iff (fun _ => replaceV_iff) fun _ _ => replaceV_iff
  unfold EscapeAt; rw [k, text_or]
  cases v with
  | str t =>
    show _ ↔ y = (.ok (.str (((t.flatMap _).flatMap _).flatMap _)), s)
    have : ((t.flatMap fun x => if x = 38 then cs "&amp;" else [x]).flatMap fun x => if x = 60 then cs "&lt;" else [x]).flatMap (fun x => if x = 62 then cs "&gt;" else [x]) =
        t.flatMap fun c => if c = 38 then cs "&amp;" else if c = 60 then cs "&lt;" else if c = 62 then cs "&gt;" else [c] := by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      congr 1; funext c
      by_cases h1 : c = 38
      · subst h1; decide +kernel
      · by_cases h2 : c = 60
        · subst h2; decide +kernel
        · by_cases h3 : c = 62
          · subst h3; decide +kernel
          · simp [h1, h2, h3]
    rw [this]
  | _ => exact Iff.rfl

/-! ### The exceptions (:187-241) -/
def protocolInit (url errcode errmsg headers : V) : M V := do
  puts [(cs "self.args", tupleV []), (cs "self.url", url), (cs "self.errcode", errcode), (cs "self.errmsg", errmsg), (cs "self.headers", headers)]
  return .none
/-- `self.__class__.__name__`: the class of the object may be a subclass -/
def classA (c : String) : M V := getA (cs "self.__class__.__name__") c
/-- `"<%s for %s: %s %s>" % (...)`: the compiler makes a formatted text of it (Python/ast_preprocess.c:319-345), so each attribute is read and written before the next is read. -/
def protocolRepr : M V := do
  let c ← strM (← classA "ProtocolError")
  let u ← strM (← ownA "self.url" "ProtocolError")
  let e ← strM (← ownA "self.errcode" "ProtocolError")
  let m ← strM (← ownA "self.errmsg" "ProtocolError")
  return .str (cs "<" ++ (c ++ (cs " for " ++ (u ++ (cs ": " ++ (e ++ (cs " " ++ (m ++ cs ">"))))))))
/-- Each attribute is read and made a text before the next one is read. -/
def ProtocolReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.__class__.__name__" "ProtocolError" y fun c => Str c w s y fun c s => Own s "self.url" "ProtocolError" y fun u => Str u w s y fun u s =>
  Own s "self.errcode" "ProtocolError" y fun e => Str e w s y fun e s => Own s "self.errmsg" "ProtocolError" y fun m => Str m w s y fun m s => y = (.ok (.str (cs "<" ++ (c ++ (cs " for " ++ (u ++ (cs ": " ++ (e ++ (cs " " ++ (m ++ cs ">")))))))) ), s)
theorem protocolRepr_iff {w s y} : ProtocolReprAt w s y ↔ y = protocolRepr w s := by
  unfold protocolRepr classA; simp only [bind_run]
  exact get_iff fun _ => str_iff fun _ _ => own_iff fun _ => str_iff fun _ _ => own_iff fun _ => str_iff fun _ _ => own_iff fun _ => str_iff fun _ _ => Iff.rfl
def faultInit (faultCode faultString : V) (_extra : List (T × V)) : M V := do
  puts [(cs "self.args", tupleV []), (cs "self.faultCode", faultCode), (cs "self.faultString", faultString)]
  return .none
def faultRepr : M V := do
  let c ← strM (← classA "Fault")
  let n ← strM (← ownA "self.faultCode" "Fault")
  let t ← reprM (← ownA "self.faultString" "Fault")
  return .str (cs "<" ++ (c ++ (cs " " ++ (n ++ (cs ": " ++ (t ++ cs ">"))))))
def FaultReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.__class__.__name__" "Fault" y fun c => Str c w s y fun c s => Own s "self.faultCode" "Fault" y fun n => Str n w s y fun n s =>
  Own s "self.faultString" "Fault" y fun t => Repr t w s y fun t s => y = (.ok (.str (cs "<" ++ (c ++ (cs " " ++ (n ++ (cs ": " ++ (t ++ cs ">"))))))), s)
theorem faultRepr_iff {w s y} : FaultReprAt w s y ↔ y = faultRepr w s := by
  unfold faultRepr classA; simp only [bind_run]
  exact get_iff fun _ => str_iff fun _ _ => own_iff fun _ => str_iff fun _ _ => own_iff fun _ => repr_iff fun _ _ => Iff.rfl

/-! ### _iso8601_format, _strftime (:251-268) -/
def isoText (v : V) : M V := do replaceV 45 [] (← method "isoformat" v [] [(cs "timespec", st "seconds")])
def isoFormat (v : V) : M V := do
  if (← method ".tzinfo" v []) ≠ .none then do isoText (← method "replace" v [] [(cs "tzinfo", .none)]) else isoText v
/-- The time zone, when there is one, is taken away by replace(tzinfo=None); then isoformat(timespec='seconds'), whose - are taken out. -/
def IsoAt (v : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".tzinfo" v [] [] w s) y fun z s =>
  let Rest (v : V) (s : S) : Prop := Got (Method "isoformat" v [] [(cs "timespec", st "seconds")] w s) y fun t s => ReplaceV 45 [] t w s y
  (z ≠ .none → Got (Method "replace" v [] [(cs "tzinfo", .none)] w s) y Rest) ∧ (¬z ≠ .none → Rest v s)
theorem iso_iff {v w s y} : IsoAt v w s y ↔ y = isoFormat v w s := by
  unfold isoFormat isoText; simp only [bind_run, ite_run]
  have r : ∀ v s, (Got (Method "isoformat" v [] [(cs "timespec", st "seconds")] w s) y fun t s => ReplaceV 45 [] t w s y) ↔ y = _ := fun v s => got_iff (fun _ => method_iff) fun _ _ => replaceV_iff
  exact got_iff (fun _ => method_iff) fun _ _ => if_iff (got_iff (fun _ => method_iff) r) (r v _)
def fewGot (n : Nat) : X := typeX (cs "not enough arguments for format string (got " ++ (Bd.num n ++ cs ")"))
/-- The name of the type of a value that is no object of the outside, as `%T` has it: that of a DateTime or a Binary that the module has made has the name of the module before it. -/
def typeT (v : V) : T := if isMade v = true then cs "xmlrpc.client." ++ kindOf v else kindOf v
def noReal (n : Nat) (v : V) : X := typeX (cs "format argument " ++ (Bd.num n ++ (cs ": %d requires a real number, not " ++ typeT v)))
/-- `'%0wd' % i`: the sign, zeros up to w places in all, and the digits -/
def pad (w : Nat) (i : Int) : T := let d := Bd.num i.natAbs; if i < 0 then 45 :: (List.replicate (w - 1 - d.length) 48 ++ d) else List.replicate (w - d.length) 48 ++ d
/-- t is the sign of i, some zeros and the digits of its size: it has w places, or it has more and no such zeros. -/
def Padded (w : Nat) (i : Int) (t : T) : Prop := ∃ z, t = (if i < 0 then [45] else []) ++ (List.replicate z 48 ++ Bd.num i.natAbs) ∧ (t.length = w ∨ (w < t.length ∧ z = 0))
theorem pad_iff {w i t} (hw : 0 < w) : Padded w i t ↔ t = pad w i := by
  unfold Padded pad
  constructor
  · rintro ⟨z, rfl, h⟩
    by_cases n : i < 0 <;> simp only [n, if_true, if_false, List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.nil_append, List.cons_append] at h ⊢ <;> congr <;> omega
  · rintro rfl
    by_cases n : i < 0
    · refine ⟨w - 1 - (Bd.num i.natAbs).length, by simp [n], ?_⟩
      simp only [n, if_true, List.length_append, List.length_cons, List.length_replicate]; omega
    · refine ⟨w - (Bd.num i.natAbs).length, by simp [n], ?_⟩
      simp only [n, if_false, List.length_append, List.length_replicate]; omega
/-- The int that `__int__` gives; True and False are 1 and 0. -/
def intOf (v : V) : M Int := match numOf v with | some i => return i | none => raise badShape
/-- The name of the type of an object with its module, as `%T` has it; the state says it. -/
def wholeName (v : V) (s : S) : T := match v with
  | .obj n => (match s.attrs (cs "full type of " ++ Bd.num n) with | some (.str t) => t | _ => cs "object")
  | v => kindOf v
def noRealC (n : Nat) (c : T) : X := typeX (cs "format argument " ++ (Bd.num n ++ (cs ": %d requires a real number, not " ++ c)))
/-- The number that %d takes for the n-th argument; an object is asked for it once, and a TypeError of its own becomes that of the text. -/
def intM (n : Nat) (v : V) : M Int := match v with
  | .int i => return i
  | .bool b => return if b = true then 1 else 0
  | .obj k => do intOf (← tryX (call "%d" [.obj k]) ["TypeError"] fun _ w s => raise (noRealC n (wholeName (.obj k) s)) w s)
  | v => raise (noReal n v)
def IntAt (n : Nat) (v : V) (w : World) (s : S) (x : R Int) : Prop := (∀ i, v = .int i → x = (.ok i, s)) ∧ (v = .bool true → x = (.ok 1, s)) ∧ (v = .bool false → x = (.ok 0, s)) ∧
  (∀ k, v = .obj k → Got (fun z => Tried (fun q => q = w.ask "%d" [v] s) ["TypeError"] z (fun _ s => z = (.error (noRealC n (wholeName v s)), s)) fun r s => z = (.ok r, s)) x fun r s => (∀ i, numOf r = some i → x = (.ok i, s)) ∧ (numOf r = none → x = (.error badShape, s))) ∧ ((∀ i, v ≠ .int i) → (∀ b, v ≠ .bool b) → (∀ k, v ≠ .obj k) → x = (.error (noReal n v), s))
theorem int_iff {n v w s x} : IntAt n v w s x ↔ x = intM n v w s := by
  unfold IntAt
  cases v with
  | int i => exact ⟨fun q => q.1 i rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), fun e => absurd rfl (e i)⟩⟩
  | bool b => cases b with
    | true => exact ⟨fun q => q.2.1 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q, fun e => (by cases e), fun _ e => (by cases e), fun _ e => absurd rfl (e true)⟩⟩
    | false => exact ⟨fun q => q.2.2.1 rfl, fun q => ⟨fun _ e => (by cases e), fun e => (by cases e), fun _ => q, fun _ e => (by cases e), fun _ e => absurd rfl (e false)⟩⟩
  | obj k =>
    have z : (Got (fun z => Tried (fun q => q = w.ask "%d" [.obj k] s) ["TypeError"] z (fun _ s => z = (.error (noRealC n (wholeName (.obj k) s)), s)) fun r s => z = (.ok r, s)) x fun r s => (∀ i, numOf r = some i → x = (.ok i, s)) ∧ (numOf r = none → x = (.error badShape, s))) ↔ x = intM n (.obj k) w s := by
      show _ ↔ x = (tryX (call "%d" [.obj k]) ["TypeError"] (fun _ w s => raise (noRealC n (wholeName (.obj k) s)) w s) >>= intOf : M Int) w s
      rw [bind_run, try_run]
      refine got_iff (fun _ => tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun r s => ?_
      unfold intOf
      cases numOf r with
      | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
      | some i => exact ⟨fun q => q.1 i rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
    exact ⟨fun q => z.1 (q.2.2.2.1 k rfl), fun q => ⟨fun _ e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => (by cases e; exact z.2 q), fun _ _ e => absurd rfl (e k)⟩⟩
  | _ => exact ⟨fun q => q.2.2.2.2 (fun _ e => (by cases e)) (fun _ e => (by cases e)) fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), fun _ _ _ => q⟩⟩
/-- `"%04d%02d%02dT%02d:%02d:%02d"`: the places of each number and what comes behind it -/
def places : List (Nat × T) := [(4, []), (2, []), (2, cs "T"), (2, cs ":"), (2, cs ":"), (2, [])]
def fieldsM : List (Nat × T) → List V → Nat → T → M V
  | [], [], _, a => return .str a
  | [], _ :: _, _, _ => raise badShape
  | _ :: _, [], n, _ => raise (fewGot n)
  | (p, z) :: f, v :: l, n, a => do
    let i ← intM (n + 1) v
    if Long i then raise limitX else fieldsM f l (n + 1) (a ++ (pad p i ++ z))
def FieldsAt (w : World) (y : R V) : List (Nat × T) → List V → Nat → T → S → Prop
  | [], [], _, a, s => y = (.ok (.str a), s)
  | [], _ :: _, _, _, s => y = (.error badShape, s)
  | _ :: _, [], n, _, s => y = (.error (fewGot n), s)
  | (p, z) :: f, v :: l, n, a, s => Got (IntAt (n + 1) v w s) y fun i s => (Long i → y = (.error limitX, s)) ∧ (¬Long i → ∀ t, Padded p i t → FieldsAt w y f l (n + 1) (a ++ (t ++ z)) s)
theorem fields_iff {w y} : ∀ f l n a s, (∀ x ∈ f, 0 < x.1) → (FieldsAt w y f l n a s ↔ y = fieldsM f l n a w s)
  | [], [], _, _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, _ => Iff.rfl
  | _ :: _, [], _, _, _, _ => Iff.rfl
  | (p, z) :: f, v :: l, n, a, s, h => by
    unfold FieldsAt fieldsM; simp only [bind_run, ite_run]
    refine got_iff (fun _ => int_iff) fun i s => if_iff Iff.rfl ?_
    have hp := h (p, z) (by simp)
    rw [← fields_iff f l (n + 1) (a ++ (pad p i ++ z)) s fun x m => h x (by simp [m])]
    exact ⟨fun q => q _ ((pad_iff hp).2 rfl), fun q t e => by rw [(pad_iff hp).1 e]; exact q⟩
/-- `"..." % value[:6]` -/
def stamp (v : V) : M V := match tupleOf v with
  | some l => fieldsM places (l.take 6) 0 []
  | none => do match tupleOf (← call "[:6]" [v]) with | some l => fieldsM places l 0 [] | none => raise badShape
def StampAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, v = Dt.tupleV l → FieldsAt w y places (l.take 6) 0 [] s) ∧
  ((∀ l, v ≠ Dt.tupleV l) → On (w.ask "[:6]" [v] s) y fun r s => (∀ l, r = Dt.tupleV l → FieldsAt w y places l 0 [] s) ∧ ((∀ l, r ≠ Dt.tupleV l) → y = (.error badShape, s)))
theorem tuple_iff {v : V} {y : R V} {A : List V → Prop} {B : Prop} {a : List V → R V} {b : R V} (h1 : ∀ l, A l ↔ y = a l) (h2 : B ↔ y = b) : ((∀ l, v = Dt.tupleV l → A l) ∧ ((∀ l, v ≠ Dt.tupleV l) → B)) ↔ y = match tupleOf v with | some l => a l | none => b := by
  cases h : tupleOf v with
  | some l => cases tupleOf_iff.1 h; exact ⟨fun q => (h1 l).1 (q.1 l rfl), fun q => ⟨fun m e => by have := tupleOf_iff.2 e; rw [h] at this; cases this; exact (h1 l).2 q, fun e => absurd rfl (e l)⟩⟩
  | none => exact ⟨fun q => h2.1 (q.2 fun l e => by rw [tupleOf_iff.2 e] at h; cases h), fun q => ⟨fun l e => (by rw [tupleOf_iff.2 e] at h; cases h), fun _ => h2.2 q⟩⟩
theorem stamp_iff {v w s y} : StampAt v w s y ↔ y = stamp v w s := by
  have hp : ∀ x ∈ places, 0 < x.1 := by decide +kernel
  have k := tuple_iff (v := v) (y := y) (A := fun l => FieldsAt w y places (l.take 6) 0 [] s) (B := On (w.ask "[:6]" [v] s) y fun r s => (∀ l, r = Dt.tupleV l → FieldsAt w y places l 0 [] s) ∧ ((∀ l, r ≠ Dt.tupleV l) → y = (.error badShape, s)))
    (a := fun l => fieldsM places (l.take 6) 0 [] w s) (b := Then (w.ask "[:6]" [v] s) fun r s => match tupleOf r with | some l => fieldsM places l 0 [] w s | none => (.error badShape, s))
    (fun l => fields_iff _ _ _ _ _ hp) (on_iff fun r s => tuple_iff (fun l => fields_iff _ _ _ _ _ hp) Iff.rfl)
  refine k.trans ?_
  unfold stamp; cases tupleOf v with
  | some l => exact Iff.rfl
  | none =>
    show (y = Then (w.ask "[:6]" [v] s) _) ↔ y = Then (w.ask "[:6]" [v] s) _
    refine iff_of_eq (congrArg (y = ·) (congrArg _ ?_)); funext r s; dsimp only; cases tupleOf r <;> rfl
/-- `if v`: an empty tuple and an empty bytearray are false too. -/
def ifV {β : Type} (v : V) (a b : M β) : M β := if v = Dt.tupleV [] ∨ v = arrayV [] then b else ifM v a b
def IfV {β : Type} (v : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := (v = Dt.tupleV [] ∨ v = arrayV [] → B s) ∧ (¬(v = Dt.tupleV [] ∨ v = arrayV []) → IsTrue v w s y A B)
theorem ifV_iff {β : Type} {v w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfV v w s y A B ↔ y = ifV v a b w s := by
  unfold ifV; rw [ite_run]; exact if_iff (h2 _) (ifM_iff h1 h2)
/-- `if v == 0` -/
def ifZero (v : V) (a b : M V) : M V := if known v = true then (if sameV v (.int 0) = true then a else b) else do ifV (← call "==" [v, .int 0]) a b
def IfZero (v : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (known v = true → (v = .int 0 ∨ v = .bool false → A s) ∧ (¬(v = .int 0 ∨ v = .bool false) → B s)) ∧ (¬known v = true → On (w.ask "==" [v, .int 0] s) y fun t s => IfV t w s y A B)
theorem zero_iff {v : V} : sameV v (.int 0) = true ↔ (v = .int 0 ∨ v = .bool false) := by
  unfold sameV numOf; cases v with
  | bool b => cases b <;> simp
  | _ => simp
theorem ifZero_iff {v w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfZero v w s y A B ↔ y = ifZero v a b w s := by
  unfold ifZero IfZero; simp only [ite_run, bind_run, ask_run, zero_iff]; exact if_iff (if_iff (h1 _) (h2 _)) (on_iff fun _ _ => ifV_iff h1 h2)
def strftime (v : V) : M V := isA false v (cls "datetime") (isoFormat v) (isA (tupleOf v).isSome v (Dt.tupleV [cls "tuple", cls "struct_time"]) (stamp v)
  (ifZero v (do stamp (← call "time.localtime" [← call "time.time"])) (do stamp (← call "time.localtime" [v]))))
/-- A datetime is written by _iso8601_format; a tuple or struct_time by its first six numbers; anything else is a time for localtime, and what equals 0 is now. -/
def StrftimeAt (v : V) (w : World) (s : S) (y : R V) : Prop := IsA false v (cls "datetime") w s y (IsoAt v w · y) fun s => IsA (tupleOf v).isSome v (Dt.tupleV [cls "tuple", cls "struct_time"]) w s y (StampAt v w · y) fun s =>
  let Local (v : V) (s : S) : Prop := On (w.ask "time.localtime" [v] s) y fun t s => StampAt t w s y
  IfZero v w s y (fun s => On (w.ask "time.time" [] s) y Local) (Local v)
theorem strftime_iff {v w s y} : StrftimeAt v w s y ↔ y = strftime v w s :=
  isA_iff (fun _ => iso_iff) fun _ => isA_iff (fun _ => stamp_iff) fun _ => ifZero_iff (fun _ => on_iff fun _ _ => on_iff fun _ _ => stamp_iff) fun _ => on_iff fun _ _ => stamp_iff

/-! ### DateTime (:270-350) -/
def dt (n : String) : M V := ownA n "DateTime"
def dateInit (value : V) : M V := do
  let v ← isA (isStr value) value (cls "str") (return value) (strftime value)
  set "self.value" v
  return .none
def DateInitAt (value : V) (w : World) (s : S) (y : R V) : Prop := Got (fun x => IsA (isStr value) value (cls "str") w s x (fun s => x = (.ok value, s)) fun s => StrftimeAt value w s x) y fun v s => y = (.ok .none, s.put [(cs "self.value", v)])
theorem dateInit_iff {v w s y} : DateInitAt v w s y ↔ y = dateInit v w s := by
  unfold dateInit; simp only [bind_run]; exact got_iff (fun _ => isA_iff (a := pure v) (fun _ => Iff.rfl) fun _ => strftime_iff) fun _ _ => Iff.rfl
def notImpl : V := cls "NotImplemented"
/-- `other.value`: the object itself has it in the state -/
def otherValue (o : V) : M V := if o = me then dt "self.value" else call ".value" [o]
def comparable (o : V) : M V := isA false o (cls "DateTime") (do let s ← dt "self.value"; return tupleV [s, ← otherValue o])
  (isA false o (cls "datetime") (do let s ← dt "self.value"; return tupleV [s, ← isoFormat o])
  (isA (isStr o) o (cls "str") (do return tupleV [← dt "self.value", o])
  (if known o = true then return tupleV [me, notImpl] else do
    if (← call "hasattr" [o, st "timetuple"]).truth = true then do let s ← call "self.timetuple"; return tupleV [s, ← call "timetuple" [o]]
    else return tupleV [me, notImpl])))
/-- With a DateTime: both values. With a datetime: the value and what _iso8601_format gives. With a text: the value and the text. With another thing that has a timetuple: both time tuples, that of self first. Else self and NotImplemented. -/
def ComparableAt (o : V) (w : World) (s : S) (y : R V) : Prop := IsA false o (cls "DateTime") w s y
  (fun s => Own s "self.value" "DateTime" y fun a => (o = me → y = (.ok (tupleV [a, a]), s)) ∧ (¬o = me → On (w.ask ".value" [o] s) y fun b s => y = (.ok (tupleV [a, b]), s)))
  fun s => IsA false o (cls "datetime") w s y (fun s => Own s "self.value" "DateTime" y fun a => Got (IsoAt o w s) y fun b s => y = (.ok (tupleV [a, b]), s))
  fun s => IsA (isStr o) o (cls "str") w s y (fun s => Own s "self.value" "DateTime" y fun a => y = (.ok (tupleV [a, o]), s))
  fun s => (known o = true → y = (.ok (tupleV [me, notImpl]), s)) ∧ (¬known o = true → On (w.ask "hasattr" [o, st "timetuple"] s) y fun h s =>
    (h.truth = true → On (w.ask "self.timetuple" [] s) y fun a s => On (w.ask "timetuple" [o] s) y fun b s => y = (.ok (tupleV [a, b]), s)) ∧ (¬h.truth = true → y = (.ok (tupleV [me, notImpl]), s)))
theorem comparable_iff {o w s y} : ComparableAt o w s y ↔ y = comparable o w s := by
  refine isA_iff (fun s => ?_) fun s => isA_iff (fun s => ?_) fun s => isA_iff (fun s => ?_) fun s => ?_
  · simp only [bind_run]
    refine own_iff' fun a h => ?_
    unfold otherValue dt; rw [ite_run, then_ite, ownA_some h]; exact if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)
  · exact own_iff fun _ => got_iff (fun _ => iso_iff) fun _ _ => Iff.rfl
  · exact own_iff fun _ => Iff.rfl
  · simp only [ite_run, bind_run, ask_run]
    exact if_iff Iff.rfl (on_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl)
inductive Op | lt | le | gt | ge | eq
def Op.sign : Op → String | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "=="
def Op.ints : Op → Int → Int → Bool | .lt, i, j => decide (i < j) | .le, i, j => decide (i ≤ j) | .gt, i, j => decide (j < i) | .ge, i, j => decide (j ≤ i) | .eq, i, j => decide (i = j)
def Op.texts : Op → T → T → Bool | .lt, t, u => decide (t < u) | .le, t, u => !decide (u < t) | .gt, t, u => decide (u < t) | .ge, t, u => !decide (t < u) | .eq, t, u => decide (t = u)
def noOrder (o : Op) (a b : V) : X := typeX (cs "'" ++ (cs o.sign ++ (cs "' not supported between instances of '" ++ (kindOf a ++ (cs "' and '" ++ (kindOf b ++ cs "'"))))))
/-- Two values that are no objects, of which one at least is None, a number, a float among them, or a text -/
def flatPair (a b : V) : Bool := known a && known b && ((plain a || (Dt.Ut.fltOf a).isSome) || (plain b || (Dt.Ut.fltOf b).isSome))
/-- How large a number is: none for a nan, which is in no order; -1 and 1 in front for the two infinities, below and above every other number; else 0 and the exact value. -/
def sizeOf (v : V) : Option (Option (Int × Rat)) := match Dt.Ut.fltOf v with
  | some x => some (if x.isNaN = true then none else if x.isInf = true then some (if x.sign = true then -1 else 1, 0) else some (0, x.toRat))
  | none => (numOf v).map fun i => some (0, (i : Rat))
/-- The sizes of two numbers of which one at least is a float -/
def floats (a b : V) : Option (Option (Int × Rat) × Option (Int × Rat)) := if (Dt.Ut.fltOf a).isSome = true ∨ (Dt.Ut.fltOf b).isSome = true then (match sizeOf a, sizeOf b with | some p, some q => some (p, q) | _, _ => none) else none
def Smaller (p q : Option (Int × Rat)) : Prop := ∃ a i b j, p = some (a, i) ∧ q = some (b, j) ∧ (a < b ∨ (a = b ∧ i < j))
def SameSize (p q : Option (Int × Rat)) : Prop := ∃ x, p = some x ∧ q = some x
def smaller (p q : Option (Int × Rat)) : Bool := match p, q with | some (a, i), some (b, j) => decide (a < b ∨ (a = b ∧ i < j)) | _, _ => false
def sameSize (p q : Option (Int × Rat)) : Bool := p.isSome && decide (p = q)
theorem smaller_iff {p q} : smaller p q = true ↔ Smaller p q := by
  unfold smaller Smaller
  rcases p with _ | ⟨a, i⟩ <;> rcases q with _ | ⟨b, j⟩ <;> simp only [decide_eq_true_eq, reduceCtorEq, false_and, and_false, exists_false, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h => ⟨a, i, b, j, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, _, _, ⟨e, f⟩, ⟨g, h⟩, k⟩ => by rw [e, f, g, h]; exact k⟩
theorem sameSize_iff {p q} : sameSize p q = true ↔ SameSize p q := by
  unfold sameSize SameSize
  rcases p with _ | p <;> rcases q with _ | q <;> simp [eq_comm]
def Op.sizes (o : Op) (p q : Option (Int × Rat)) : Bool := match o with | .lt => smaller p q | .le => smaller p q || sameSize p q | .gt => smaller q p | .ge => smaller q p || sameSize p q | .eq => sameSize p q
theorem sizes_iff (o : Op) (p q) : o.sizes p q = true ↔ match o with | .lt => Smaller p q | .le => Smaller p q ∨ SameSize p q | .gt => Smaller q p | .ge => Smaller q p ∨ SameSize p q | .eq => SameSize p q := by
  cases o <;> simp [Op.sizes, smaller_iff, sameSize_iff]
theorem flt_num {v : V} (h : (Dt.Ut.fltOf v).isSome = true) : numOf v = none ∧ ∀ t, v ≠ .str t := by
  cases v with
  | dict d => exact ⟨rfl, fun _ e => by cases e⟩
  | _ => simp [Dt.Ut.fltOf] at h
theorem floats_num {a b : V} {p} (h : floats a b = some p) : (numOf a = none ∨ numOf b = none) ∧ ∀ t u, ¬(a = .str t ∧ b = .str u) := by
  unfold floats at h; split at h
  · rename_i f
    rcases f with f | f
    · exact ⟨.inl (flt_num f).1, fun t _ e => (flt_num f).2 t e.1⟩
    · exact ⟨.inr (flt_num f).1, fun _ u e => (flt_num f).2 u e.2⟩
  · cases h
/-- `a op b` -/
def cmpM (o : Op) (a b : V) : M V := if flatPair a b = true then
    match numOf a, numOf b with
    | some i, some j => return .bool (o.ints i j)
    | _, _ => match floats a b with
      | some p => return .bool (o.sizes p.1 p.2)
      | none => match a, b with
        | .str t, .str u => return .bool (o.texts t u)
        | a, b => if o matches .eq then return .bool (decide (a = b)) else raise (noOrder o a b)
  else call o.sign [a, b]
/-- Two numbers by their size, True as 1 and False as 0, a float by its exact value and a nan in no order and not equal to itself; two texts by the first character that is another one, or by their ends; other values that are no objects are equal or not, and in no order; one of these and a container are not equal and in no order; else the comparison is a call: an object on either side is asked, and two containers compare by their members. -/
def CmpAt (o : Op) (a b : V) (w : World) (s : S) (y : R V) : Prop := (flatPair a b = true →
    (∀ i j, numOf a = some i → numOf b = some j → y = (.ok (.bool (o.ints i j)), s)) ∧
    (∀ t u, a = .str t → b = .str u → ∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ match o with | .lt => Before t u | .le => ¬Before u t | .gt => Before u t | .ge => ¬Before t u | .eq => t = u)) ∧
    (∀ p q, floats a b = some (p, q) → ∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ match o with | .lt => Smaller p q | .le => Smaller p q ∨ SameSize p q | .gt => Smaller q p | .ge => Smaller q p ∨ SameSize p q | .eq => SameSize p q)) ∧
    ((numOf a = none ∨ numOf b = none) → floats a b = none → (∀ t u, ¬(a = .str t ∧ b = .str u)) → (o = .eq → ∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ a = b)) ∧ (o ≠ .eq → y = (.error (noOrder o a b), s)))) ∧
  (¬(flatPair a b = true) → y = w.ask o.sign [a, b] s)
theorem texts_iff (o : Op) (t u : T) : o.texts t u = true ↔ match o with | .lt => Before t u | .le => ¬Before u t | .gt => Before u t | .ge => ¬Before t u | .eq => t = u := by
  cases o <;> simp [Op.texts, before_iff]
theorem cmp_iff {o a b w s y} : CmpAt o a b w s y ↔ y = cmpM o a b w s := by
  unfold CmpAt cmpM; rw [ite_run]
  have one : ∀ {x : Bool} {P : Prop}, (x = true ↔ P) → ((∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ P)) ↔ y = (.ok (.bool x), s)) := by
    intro x P h
    constructor
    · rintro ⟨r, e, q⟩; rw [e, Bool.eq_iff_iff.2 (q.trans h.symm)]
    · intro e; exact ⟨x, e, h⟩
  refine if_iff2 (fun _ => ?_) fun _ => Iff.rfl
  have z : ((o = .eq → ∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ a = b)) ∧ (o ≠ .eq → y = (.error (noOrder o a b), s))) ↔ y = (if o matches .eq then return .bool (decide (a = b)) else raise (noOrder o a b) : M V) w s := by
    cases o <;> simp [one (x := decide (a = b)) (P := a = b) (by simp)] <;> rfl
  by_cases hn : ∃ i j, numOf a = some i ∧ numOf b = some j
  · obtain ⟨i, j, ha, hb⟩ := hn
    rw [ha, hb]
    refine ⟨fun q => q.1 i j rfl rfl, fun q => ⟨fun _ _ e f => (by cases e; cases f; exact q), fun _ _ e => (by rw [e] at ha; cases ha), fun p q' e => ?_, fun e => by simp at e⟩⟩
    have := (floats_num e).1; rw [ha, hb] at this; simp at this
  have hn' : numOf a = none ∨ numOf b = none := by
    cases ha : numOf a with
    | none => exact .inl rfl
    | some i => cases hb : numOf b with
      | none => exact .inr rfl
      | some j => exact absurd ⟨i, j, ha, hb⟩ hn
  have m : ∀ (f : Int → Int → M V) (g : M V), (match numOf a, numOf b with | some i, some j => f i j | _, _ => g) = g := by
    intro f g; rcases hn' with h | h
    · rw [h]
    · rw [h]; cases numOf a <;> rfl
  rw [m]
  cases hf : floats a b with
  | some p =>
    obtain ⟨p, q⟩ := p
    exact (Iff.intro (fun l => l.2.2.1 p q rfl) fun l => ⟨fun i j e f => absurd ⟨i, j, e, f⟩ hn, fun t u e f => absurd ⟨e, f⟩ ((floats_num hf).2 t u), fun _ _ e => (by cases e; exact l), fun _ e => by cases e⟩).trans (one (sizes_iff o p q))
  | none =>
    by_cases h : ∃ t u, a = .str t ∧ b = .str u
    · obtain ⟨t, u, rfl, rfl⟩ := h
      exact (Iff.intro (fun q => q.2.1 t u rfl rfl) fun q => ⟨fun _ _ e => (by cases e), fun _ _ e f => (by cases e; cases f; exact q), fun _ _ e => (by cases e), fun _ _ n => absurd ⟨rfl, rfl⟩ (n t u)⟩).trans (one (texts_iff o t u))
    · have n : ∀ t u, ¬(a = .str t ∧ b = .str u) := fun t u e => h ⟨t, u, e⟩
      refine Iff.trans ⟨fun q => z.1 (q.2.2.2 hn' rfl n), fun q => ⟨fun i j e f => absurd ⟨i, j, e, f⟩ hn, fun t u e f => absurd ⟨e, f⟩ (n t u), fun _ _ e => (by cases e), fun _ _ _ => z.2 q⟩⟩ ?_
      cases a <;> cases b <;> first | exact Iff.rfl | (exact absurd ⟨rfl, rfl⟩ (n _ _))
def duoM (v : V) : M (V × V) := match tupleOf v with | some [a, b] => return (a, b) | _ => raise badShape
def IsDuo (v : V) (s : S) (y : R V) (K : V → V → Prop) : Prop := (∀ a b, v = Dt.tupleV [a, b] → K a b) ∧ ((∀ a b, v ≠ Dt.tupleV [a, b]) → y = (.error badShape, s))
theorem isDuo_iff {v s w y K} {k : V × V → S → R V} (h : ∀ a b, K a b ↔ y = k (a, b) s) : IsDuo v s y K ↔ y = Then (duoM v w s) k := by
  by_cases e : ∃ a b, v = Dt.tupleV [a, b]
  · obtain ⟨a, b, rfl⟩ := e
    have d : duoM (Dt.tupleV [a, b]) w s = (.ok (a, b), s) := by unfold duoM; rw [tupleOf_iff.2 rfl]; rfl
    rw [d]; exact ⟨fun q => (h a b).1 (q.1 a b rfl), fun q => ⟨fun c d e => (by have := (tupleOf_iff.2 rfl).symm.trans (e ▸ tupleOf_iff.2 rfl); cases this; exact (h _ _).2 q), fun n => absurd rfl (n a b)⟩⟩
  · have n : ∀ a b, v ≠ Dt.tupleV [a, b] := fun a b q => e ⟨a, b, q⟩
    have d : duoM v w s = (.error badShape, s) := by
      unfold duoM
      cases q : tupleOf v with
      | none => rfl
      | some l => match l, q with
        | [], _ => rfl
        | [_], _ => rfl
        | [a, b], q => exact absurd (tupleOf_iff.1 q) (n a b)
        | _ :: _ :: _ :: _, _ => rfl
    rw [d]; exact ⟨fun q => q.2 n, fun q => ⟨fun a b e => absurd e (n a b), fun _ => q⟩⟩
/-- `s, o = self.make_comparable(other)`, and then `s op o`, or NotImplemented when o is this -/
def compare (o : Op) (other : V) : M V := do
  let (a, b) ← duoM (← call "self.make_comparable" [other])
  if b = notImpl then return b else cmpM o a b
def CompareAt (o : Op) (other : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.make_comparable" [other] s) y fun p s => IsDuo p s y fun a b => (b = notImpl → y = (.ok notImpl, s)) ∧ (¬b = notImpl → CmpAt o a b w s y)
theorem compare_iff {o x w s y} : CompareAt o x w s y ↔ y = compare o x w s := by
  unfold compare; simp only [bind_run, ask_run]
  refine on_iff fun _ s => isDuo_iff fun a b => ?_
  simp only [ite_run]; exact if_iff2 (fun h => by rw [h]; exact Iff.rfl) fun _ => cmp_iff
def format_ : V := st "%Y%m%dT%H:%M:%S"
def timetuple : M V := do call "time.strptime" [← dt "self.value", format_]
def TimetupleAt (w : World) (s : S) (y : R V) : Prop := Own s "self.value" "DateTime" y fun v => y = w.ask "time.strptime" [v, st "%Y%m%dT%H:%M:%S"] s
theorem timetuple_iff {w s y} : TimetupleAt w s y ↔ y = timetuple w s := by unfold timetuple; rw [bind_run]; exact own_iff fun _ => Iff.rfl
def dateStr : M V := dt "self.value"
def DateStrAt (s : S) (y : R V) : Prop := Own s "self.value" "DateTime" y fun v => y = (.ok v, s)
theorem dateStr_iff {w s y} : DateStrAt s y ↔ y = dateStr w s := by
  unfold DateStrAt; rw [own_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl]
  have : ∀ r : R V, (Then r fun v s => (.ok v, s)) = r := by rintro ⟨_ | _, _⟩ <;> rfl
  rw [this]; exact Iff.rfl
def lowHex (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d
/-- `'%#x' % i` -/
def hexText (i : Int) : T := (if i < 0 then [45] else []) ++ (cs "0x" ++ (hexOf i.natAbs).map lowHex)
/-- t is 0x and digits of base 16 in small letters, no more of them than are needed, whose value is the size of i; a minus is before it when i is negative. -/
def HexOf (i : Int) (t : T) : Prop := ∃ ds : List Nat, t = (if i < 0 then cs "-" else []) ++ (cs "0x" ++ ds.map fun d => (cs "0123456789abcdef").getD d 0) ∧ (∀ d ∈ ds, d < 16) ∧ ofHex ds = i.natAbs ∧ 1 ≤ ds.length ∧ (ds.length = 1 ∨ 16 ^ (ds.length - 1) ≤ i.natAbs)
theorem lowHex_eq : ∀ d < 16, (cs "0123456789abcdef").getD d 0 = lowHex d := by decide +kernel
theorem hexText_iff {i t} : HexOf i t ↔ t = hexText i := by
  have m : ∀ {l : List Nat}, (∀ d ∈ l, d < 16) → (l.map fun d => (cs "0123456789abcdef").getD d 0) = l.map lowHex := fun h => List.map_congr_left fun d hd => lowHex_eq d (h d hd)
  obtain ⟨h1, h2, h3, h4⟩ := hexOf_spec i.natAbs
  constructor
  · rintro ⟨ds, rfl, k0, k1, k2, k3⟩
    have lt : i.natAbs < 16 ^ ds.length := k1 ▸ ofHex_lt k0
    have two : ∀ a b : Nat, 1 ≤ b → (a = 1 ∨ 16 ^ (a - 1) ≤ i.natAbs) → i.natAbs < 16 ^ b → a ≤ b := fun a b hb h k => by
      rcases h with rfl | h
      · exact hb
      · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 16)).1 (Nat.lt_of_le_of_lt h k); omega
    have e : ds = hexOf i.natAbs := ofHex_one (Nat.le_antisymm (two _ _ h2 k3 h3) (two _ _ k2 h4 lt)) k0 (hexOf_lt _) (k1.trans h1.symm)
    subst e; rw [m k0]; rfl
  · rintro rfl
    exact ⟨hexOf i.natAbs, by rw [m (hexOf_lt _)]; rfl, hexOf_lt _, h1, h2, h4⟩
def dateRepr : M V := do
  let c ← classA "DateTime"
  let v ← dt "self.value"
  let i ← number (← call "id" [me])
  let c ← strM c
  let v ← reprM v
  return .str (cs "<" ++ (c ++ (cs " " ++ (v ++ (cs " at " ++ (hexText i ++ cs ">"))))))
def DateReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.__class__.__name__" "DateTime" y fun c => Own s "self.value" "DateTime" y fun v => On (w.ask "id" [me] s) y fun i s => IsNumber i s y fun i =>
  Str c w s y fun c s => Repr v w s y fun v s => ∀ h, HexOf i h → y = (.ok (.str (cs "<" ++ (c ++ (cs " " ++ (v ++ (cs " at " ++ (h ++ cs ">"))))))), s)
theorem dateRepr_iff {w s y} : DateReprAt w s y ↔ y = dateRepr w s := by
  unfold dateRepr classA dt; simp only [bind_run, ask_run]
  refine get_iff fun _ => own_iff fun _ => on_iff fun _ _ => isNumber_iff fun i => str_iff fun _ _ => repr_iff fun _ _ => ?_
  exact ⟨fun q => q _ (hexText_iff.2 rfl), fun q h e => by rw [hexText_iff.1 e]; exact q⟩
/-- `str(data).strip()` -/
def dateDecode (data : V) : M V := do set "self.value" (.str (Bd.strip (← strM data))); return .none
def DateDecodeAt (data : V) (w : World) (s : S) (y : R V) : Prop := Str data w s y fun t s => y = (.ok .none, s.put [(cs "self.value", .str (Bd.strip t))])
theorem dateDecode_iff {d w s y} : DateDecodeAt d w s y ↔ y = dateDecode d w s := by unfold dateDecode; simp only [bind_run]; exact str_iff fun _ _ => Iff.rfl
def write (out v : V) : M V := method "write" out [v]
def dateEncode (out : V) : M V := do
  let _ ← write out (st "<value><dateTime.iso8601>")
  let _ ← write out (← dt "self.value")
  let _ ← write out (st "</dateTime.iso8601></value>\n")
  return .none
/-- The value is read after the first piece is written. -/
def DateEncodeAt (out : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "write" out [st "<value><dateTime.iso8601>"] [] w s) y fun _ s => Own s "self.value" "DateTime" y fun v =>
  Got (Method "write" out [v] [] w s) y fun _ s => Got (Method "write" out [st "</dateTime.iso8601></value>\n"] [] w s) y fun _ s => y = (.ok .none, s)
theorem dateEncode_iff {o w s y} : DateEncodeAt o w s y ↔ y = dateEncode o w s := by
  unfold dateEncode write; simp only [bind_run]
  exact got_iff (fun _ => method_iff) fun _ _ => own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
/-- A new DateTime or Binary, by what it holds -/
def made (c : String) (v : V) : V := V.list [cls c, v]
/-- DateTime() is made for the time now, and then gets the text of data. -/
def makeDate (data : V) : M V := do let _ ← strftime (.int 0); return made "DateTime" (.str (Bd.strip (← strM data)))
def MakeDateAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (StrftimeAt (.int 0) w s) y fun _ s => Str data w s y fun t s => y = (.ok (made "DateTime" (.str (Bd.strip t))), s)
theorem makeDate_iff {d w s y} : MakeDateAt d w s y ↔ y = makeDate d w s := by unfold makeDate; simp only [bind_run]; exact got_iff (fun _ => strftime_iff) fun _ _ => str_iff fun _ _ => Iff.rfl
def dateType (data : V) : M V := call "datetime.strptime" [data, format_]

/-! ### Binary (:361-406) -/
def bn : M V := ownA "self.data" "Binary"
def noBytes (n : T) : X := typeX (cs "expected bytes or bytearray, not " ++ n)
def notRaw (v : V) : M V := if known v = true then raise (noBytes (kindOf v)) else do raise (noBytes (← strM (← call ".__class__.__name__" [v])))
def binaryData (data : V) : M V := if data = .none then return bytesV [] else match rawOf data with
  | some t => return bytesV t
  | none => isA false data (Dt.tupleV [cls "bytes", cls "bytearray"]) (call "bytes" [data]) (notRaw data)
def binaryInit (data : V) : M V := do
  set "self.data" (← binaryData data)
  return .none
/-- None gives no bytes. Bytes and a bytearray are kept as bytes; an object that says that it is one is given to bytes(). Else a TypeError names the class. -/
def BinaryInitAt (data : V) (w : World) (s : S) (y : R V) : Prop := let Keep (v : V) (s : S) : Prop := y = (.ok .none, s.put [(cs "self.data", v)])
  (data = .none → Keep (bytesV []) s) ∧ (¬data = .none → (∀ t, data = bytesV t ∨ data = arrayV t → Keep (bytesV t) s) ∧ ((∀ t, ¬(data = bytesV t ∨ data = arrayV t)) →
    IsA false data (Dt.tupleV [cls "bytes", cls "bytearray"]) w s y (fun s => On (w.ask "bytes" [data] s) y Keep) fun s =>
      (known data = true → y = (.error (noBytes (kindOf data)), s)) ∧ (¬known data = true → On (w.ask ".__class__.__name__" [data] s) y fun n s => Str n w s y fun n s => y = (.error (noBytes n), s))))
theorem raw_or {v : V} {y : R V} {A : T → Prop} {B : Prop} {a : T → R V} {b : R V} (h1 : ∀ t, A t ↔ y = a t) (h2 : B ↔ y = b) : ((∀ t, v = bytesV t ∨ v = arrayV t → A t) ∧ ((∀ t, ¬(v = bytesV t ∨ v = arrayV t)) → B)) ↔ y = match rawOf v with | some t => a t | none => b := by
  cases h : rawOf v with
  | some t => exact ⟨fun q => (h1 t).1 (q.1 t (raw_iff.1 h)), fun q => ⟨fun u e => (by rw [raw_iff.2 e] at h; cases h; exact (h1 t).2 q), fun e => absurd (raw_iff.1 h) (e t)⟩⟩
  | none => exact ⟨fun q => h2.1 (q.2 fun t e => by rw [raw_iff.2 e] at h; cases h), fun q => ⟨fun t e => (by rw [raw_iff.2 e] at h; cases h), fun _ => h2.2 q⟩⟩
theorem then_isA {α β : Type} (yes : Bool) (v c : V) (a b : M α) (k : α → S → R β) (w s) : Then (isA yes v c a b w s) k = isA yes v c (fun w s => Then (a w s) k) (fun w s => Then (b w s) k) w s := by
  unfold isA; simp only [ite_run, bind_run, then_ite, then_then, ask_run]
theorem binaryInit_iff {d w s y} : BinaryInitAt d w s y ↔ y = binaryInit d w s := by
  unfold binaryInit binaryData; rw [bind_run, ite_run, then_ite]
  refine if_iff Iff.rfl ?_
  refine (raw_or (fun _ => Iff.rfl) (b := Then (isA false d (Dt.tupleV [cls "bytes", cls "bytearray"]) (call "bytes" [d]) (notRaw d) w s) fun v s => (.ok .none, s.put [(cs "self.data", v)])) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [then_isA]
    refine isA_iff (fun _ => on_iff fun _ _ => Iff.rfl) fun s => ?_
    unfold notRaw; rw [ite_run, then_ite]
    refine if_iff Iff.rfl ?_
    simp only [bind_run, then_then, ask_run]; exact on_iff fun _ _ => str_iff fun _ _ => Iff.rfl
  · cases rawOf d <;> rfl
/-- `str(self.data, "latin-1")`: each byte is the character with its number. -/
def binaryStr : M V := do
  let d ← bn
  match rawOf d with | some t => return .str t | none => if isStr d = true then raise (typeX (cs "decoding str is not supported")) else if known d = true then raise (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf d ++ cs " found"))) else call "str" [d, st "latin-1"]
def BinaryStrAt (w : World) (s : S) (y : R V) : Prop := Own s "self.data" "Binary" y fun d => (∀ t, d = bytesV t ∨ d = arrayV t → y = (.ok (.str t), s)) ∧ ((∀ t, ¬(d = bytesV t ∨ d = arrayV t)) →
  (isStr d = true → y = (.error (typeX (cs "decoding str is not supported")), s)) ∧ (¬isStr d = true → (known d = true → y = (.error (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf d ++ cs " found"))), s)) ∧ (¬known d = true → y = w.ask "str" [d, st "latin-1"] s)))
theorem binaryStr_iff {w s y} : BinaryStrAt w s y ↔ y = binaryStr w s := by
  unfold binaryStr; rw [bind_run]
  refine own_iff fun d => (raw_or (fun _ => Iff.rfl) (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases rawOf d with
  | some t => rfl
  | none => dsimp only; rw [ite_run, ite_run]; rfl
/-- A list, a tuple or a dict -/
def isBox (v : V) : Prop := known v = true ∧ plain v = false ∧ rawOf v = none
instance (v : V) : Decidable (isBox v) := by unfold isBox; infer_instance
/-- `a == b` for the data of a Binary: bytes and a bytearray are equal by their members, and to nothing else; None, numbers and texts by their value. When an object is on a side, or a container on both, the comparison is a call. -/
def eqRaw (a b : V) : M V := if known a = true ∧ known b = true ∧ ¬(isBox a ∧ isBox b) then return .bool (match rawOf a, rawOf b with | some t, some u => decide (t = u) | none, none => sameV a b | _, _ => false) else call "==" [a, b]
def EqRaw (a b : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known b = true ∧ ¬(isBox a ∧ isBox b) → ∃ r, y = (.ok (.bool r), s) ∧ (r = true ↔ Dt.Same a b ∨ ∃ t, (a = bytesV t ∨ a = arrayV t) ∧ (b = bytesV t ∨ b = arrayV t))) ∧
  (¬(known a = true ∧ known b = true ∧ ¬(isBox a ∧ isBox b)) → y = w.ask "==" [a, b] s)
theorem num_raw {v t} (h : rawOf v = some t) : numOf v = none := by rcases raw_iff.1 h with rfl | rfl <;> rfl
theorem eqRaw_iff {a b w s y} : EqRaw a b w s y ↔ y = eqRaw a b w s := by
  unfold EqRaw eqRaw; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  have h : ((match rawOf a, rawOf b with | some t, some u => decide (t = u) | none, none => sameV a b | _, _ => false) = true) ↔ (Dt.Same a b ∨ ∃ t, (a = bytesV t ∨ a = arrayV t) ∧ (b = bytesV t ∨ b = arrayV t)) := by
    simp only [← raw_iff]
    have e : Dt.Same a b ↔ sameV a b = true := (Dt.same_iff a b).trans ⟨fun q => q.elim id fun q => q ▸ Dt.sameV_refl a, .inl⟩
    have eq : (rawOf a).isSome ∨ (rawOf b).isSome → (Dt.Same a b ↔ a = b) := fun h => by
      constructor
      · rintro (q | ⟨i, p, q⟩)
        · exact q
        · rcases h with h | h <;> obtain ⟨t, h⟩ := Option.isSome_iff_exists.1 h
          · rw [num_raw h] at p; cases p
          · rw [num_raw h] at q; cases q
      · exact .inl
    cases ha : rawOf a <;> cases hb : rawOf b
    · simp [e]
    · rw [eq (.inr (by simp [hb]))]; simp; rintro rfl; rw [ha] at hb; cases hb
    · rw [eq (.inl (by simp [ha]))]; simp; rintro rfl; rw [ha] at hb; cases hb
    · rw [eq (.inl (by simp [ha]))]; simp; constructor
      · intro e; exact .inr e.symm
      · rintro (rfl | e); rw [ha] at hb; exact Option.some.inj hb; exact e.symm
  constructor
  · rintro ⟨r, e, q⟩; rw [e, Bool.eq_iff_iff.2 (q.trans h.symm)]; rfl
  · intro e; exact ⟨_, e, h⟩
def binaryEq (other : V) : M V := isA false other (cls "Binary") (do let o ← (if other = me then bn else call ".data" [other]); eqRaw (← bn) o) (do eqRaw (← bn) other)
/-- The data of another Binary is read before the own data. -/
def BinaryEqAt (other : V) (w : World) (s : S) (y : R V) : Prop := IsA false other (cls "Binary") w s y
  (fun s => (other = me → Own s "self.data" "Binary" y fun d => EqRaw d d w s y) ∧ (¬other = me → On (w.ask ".data" [other] s) y fun o s => Own s "self.data" "Binary" y fun d => EqRaw d o w s y))
  fun s => Own s "self.data" "Binary" y fun d => EqRaw d other w s y
theorem binaryEq_iff {o w s y} : BinaryEqAt o w s y ↔ y = binaryEq o w s := by
  refine isA_iff (fun s => ?_) fun _ => own_iff fun _ => eqRaw_iff
  simp only [bind_run, ite_run, then_ite]
  refine if_iff ?_ (on_iff fun _ _ => own_iff fun _ => eqRaw_iff)
  refine (own_iff' (w := w) (k := fun d s => eqRaw d d w s) fun a h => eqRaw_iff).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold bn
  cases h : s.attrs (cs "self.data") with
  | none => unfold ownA; rw [h]; rfl
  | some a => rw [ownA_some h, then_ok, then_ok, ownA_some h, then_ok]
def binaryDecode (data : V) : M V := do set "self.data" (← call "base64.decodebytes" [data]); return .none
def BinaryDecodeAt (data : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "base64.decodebytes" [data] s) y fun d s => y = (.ok .none, s.put [(cs "self.data", d)])
theorem binaryDecode_iff {d w s y} : BinaryDecodeAt d w s y ↔ y = binaryDecode d w s := on_iff fun _ _ => Iff.rfl
def hexTwo (c : Nat) : T := [lowHex (c / 16 % 16), lowHex (c % 16)]
def notAscii (c i : Nat) : X := builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (hexTwo c ++ (cs " in position " ++ (Bd.num i ++ cs ": ordinal not in range(128)"))))
/-- `v.decode("ascii")` -/
def asciiOf (v : V) : M V := match rawOf v with
  | some t => match t.find? (128 ≤ ·) with | some c => raise (notAscii c (t.takeWhile (· < 128)).length) | none => return .str t
  | none => method "decode" v [st "ascii"]
/-- The members of bytes, all under 128, are the characters; the first other one is an error with its place. An object is asked, and a text or a number has no decode. -/
def AsciiAt (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ t, v = bytesV t ∨ v = arrayV t → ((∀ c ∈ t, c < 128) → x = (.ok (.str t), s)) ∧
  (∀ a c b, t = a ++ c :: b → (∀ d ∈ a, d < 128) → 128 ≤ c → x = (.error (notAscii c a.length), s))) ∧ ((∀ t, ¬(v = bytesV t ∨ v = arrayV t)) → Method "decode" v [st "ascii"] [] w s x)
theorem ascii_split : ∀ t : T, (∀ c ∈ t, c < 128) ∨ ∃ a c b, t = a ++ c :: b ∧ (∀ d ∈ a, d < 128) ∧ 128 ≤ c
  | [] => .inl (by simp)
  | c :: t => by
    by_cases h : c < 128
    · rcases ascii_split t with q | ⟨a, d, b, rfl, q, e⟩
      · exact .inl (by simpa [h] using q)
      · exact .inr ⟨c :: a, d, b, rfl, by simpa [h] using q, e⟩
    · exact .inr ⟨[], c, t, rfl, by simp, by omega⟩
theorem ascii_yes {t : T} (h : ∀ c ∈ t, c < 128) : t.find? (128 ≤ ·) = none := by
  rw [List.find?_eq_none]; intro c m; have := h c m; simpa using this
theorem ascii_no : ∀ {a : T} {c b}, (∀ d ∈ a, d < 128) → 128 ≤ c → (a ++ c :: b).find? (128 ≤ ·) = some c ∧ ((a ++ c :: b).takeWhile (· < 128)) = a
  | [], c, b, _, h => by simp [h]
  | d :: a, c, b, q, h => by
    have k := q d (by simp)
    have := ascii_no (a := a) (b := b) (fun d m => q d (by simp [m])) h
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.find?_cons_of_neg (by simpa using k)]; exact this.1
    · rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using k), this.2]
theorem ascii_iff {v w s x} : AsciiAt v w s x ↔ x = asciiOf v w s := by
  refine (raw_or (fun t => (?_ : _ ↔ x = (match t.find? (128 ≤ ·) with | some c => raise (notAscii c (t.takeWhile (· < 128)).length) | none => return .str t : M V) w s)) method_iff).trans (iff_of_eq (congrArg (x = ·) ?_))
  · rcases ascii_split t with q | ⟨a, c, b, rfl, q, e⟩
    · rw [ascii_yes q]
      exact ⟨fun k => k.1 q, fun k => ⟨fun _ => k, fun a c b e _ h => absurd (q c (by simp [e])) (by omega)⟩⟩
    · rw [(ascii_no q e).1, (ascii_no q e).2]
      refine ⟨fun k => k.2 a c b rfl q e, fun k => ⟨fun z => absurd (z c (by simp)) (by omega), fun a' c' b' f q' e' => ?_⟩⟩
      have h1 := ascii_no (b := b) q e; have h2 := ascii_no (b := b') q' e'
      rw [f, h2.1, h2.2] at h1; cases h1.1; rw [h1.2]; exact k
  · unfold asciiOf; cases rawOf v <;> rfl
def binaryEncode (out : V) : M V := do
  let _ ← write out (st "<value><base64>\n")
  let e ← call "base64.encodebytes" [← bn]
  let _ ← write out (← asciiOf e)
  let _ ← write out (st "</base64></value>\n")
  return .none
/-- The data is read after the first piece is written. -/
def BinaryEncodeAt (out : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "write" out [st "<value><base64>\n"] [] w s) y fun _ s => Own s "self.data" "Binary" y fun d => On (w.ask "base64.encodebytes" [d] s) y fun e s =>
  Got (AsciiAt e w s) y fun t s => Got (Method "write" out [t] [] w s) y fun _ s => Got (Method "write" out [st "</base64></value>\n"] [] w s) y fun _ s => y = (.ok .none, s)
theorem binaryEncode_iff {o w s y} : BinaryEncodeAt o w s y ↔ y = binaryEncode o w s := by
  unfold binaryEncode write; simp only [bind_run, ask_run]
  exact got_iff (fun _ => method_iff) fun _ _ => own_iff fun _ => on_iff fun _ _ => got_iff (fun _ => ascii_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def makeBinary (data : V) : M V := do return made "Binary" (← call "base64.decodebytes" [data])
def MakeBinaryAt (data : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "base64.decodebytes" [data] s) y fun d s => y = (.ok (made "Binary" d), s)
theorem makeBinary_iff {d w s y} : MakeBinaryAt d w s y ↔ y = makeBinary d w s := on_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
