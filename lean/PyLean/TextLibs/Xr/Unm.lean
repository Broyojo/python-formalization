import PyLean.TextLibs.Xr.Marsh

/-! Lib/xmlrpc/client.py: Unmarshaller (:612-802), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def ua (n : String) : M V := ownA n "Unmarshaller"
/-- The members of a list, not of a tuple, of bytes or of an object that the module has made -/
def listOf (v : V) : Option (List V) := if (tupleOf v).isSome = true ∨ (rawOf v).isSome = true ∨ isMade v = true then none else v.members
/-- The list that the attribute n is -/
def listA (n : String) : M (List V) := fun w s => Then (ua n w s) fun v s => match listOf v with | some l => (.ok l, s) | none => (.error badShape, s)
/-- The attribute n of self is a list, whose members go on; __init__ makes _stack, _marks and _data lists, and no method changes this. -/
def ListOf {β : Type} (s : S) (n : String) (y : R β) (K : List V → Prop) : Prop := Own s n "Unmarshaller" y fun v => (∀ l, listOf v = some l → K l) ∧ (listOf v = none → y = (.error badShape, s))
theorem optR_iff {α β : Type} {o : Option α} {P : α → Prop} {Q : Prop} {y : R β} {p : α → R β} {q : R β} (h1 : ∀ a, P a ↔ y = p a) (h2 : Q ↔ y = q) : ((∀ a, o = some a → P a) ∧ (o = none → Q)) ↔ y = match o with | some a => p a | none => q := by
  cases o with
  | some a => exact ⟨fun h => (h1 a).1 (h.1 a rfl), fun h => ⟨fun _ e => (by cases e; exact (h1 a).2 h), fun e => by cases e⟩⟩
  | none => exact ⟨fun h => h2.1 (h.2 rfl), fun h => ⟨fun _ e => (by cases e), fun _ => h2.2 h⟩⟩
theorem listOf_iff {β : Type} {n w s} {y : R β} {K : List V → Prop} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : ListOf s n y K ↔ y = Then (listA n w s) k := by
  unfold listA ua; rw [then_then]
  refine own_iff fun v => (optR_iff (p := fun l => k l s) (q := (.error badShape, s)) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases listOf v <;> rfl
def putA (n : String) (v : V) : M V := fun _ s => (.ok .none, s.put [(cs n, v)])
/-- `self.n.append(v)` -/
def pushA (n : String) (v : V) : M V := do let l ← listA n; putA n (V.list (l ++ [v]))
def stackAppend : V := cls "self._stack.append"
/-- What a new Unmarshaller has; its append is that of its _stack. -/
def freshU : List (T × V) := [(cs "self._type", .none), (cs "self._stack", .nil), (cs "self._marks", .nil), (cs "self._data", .nil), (cs "self._value", .bool false), (cs "self._methodname", .none), (cs "self._encoding", st "utf-8"), (cs "self.append", stackAppend)]
def initU (use_datetime use_builtin_types : V) : M V := do
  puts freshU
  ifV use_builtin_types (do let _ ← putA "self._use_datetime" use_builtin_types; putA "self._use_bytes" use_builtin_types) (do let _ ← putA "self._use_datetime" use_datetime; putA "self._use_bytes" use_builtin_types)
/-- _use_datetime is use_builtin_types when this is true, else use_datetime. -/
def InitUAt (d b : V) (w : World) (s : S) (y : R V) : Prop := IfV b w (s.put freshU) y (fun s => y = (.ok .none, (s.put [(cs "self._use_datetime", b)]).put [(cs "self._use_bytes", b)])) fun s => y = (.ok .none, (s.put [(cs "self._use_datetime", d)]).put [(cs "self._use_bytes", b)])
theorem initU_iff {d b w s y} : InitUAt d b w s y ↔ y = initU d b w s := by
  unfold initU; rw [bind_run]
  show _ ↔ y = ifV b _ _ w (s.put freshU)
  exact ifV_iff (fun _ => by rw [bind_run]; exact Iff.rfl) fun _ => by rw [bind_run]; exact Iff.rfl
def errorX (n : String) (t : T) : X := ⟨[cs n, cs "Error", cs "Exception", cs "BaseException", cs "object"], t⟩
/-- `ResponseError(...)`; its text is its repr, by `__str__ = object.__str__` (:189). -/
def responseX (args : T) : X := errorX "ResponseError" (cs "ResponseError(" ++ (args ++ cs ")"))
/-- The Fault that is raised: its code and string are put under these names, as they are any values. -/
def raiseFault (code text : V) : M V := fun _ s => (.error (errorX "Fault" []), s.put [(cs "raised.faultCode", code), (cs "raised.faultString", text)])
def indexX : X := builtinX "IndexError" ["LookupError"] (cs "list index out of range")
def noMapping (v : V) : X := typeX (cs "Value after ** must be a mapping, not " ++ kindOf v)
def missing : Bool → Bool → X
  | false, false => typeX (cs "Fault.__init__() missing 2 required positional arguments: 'faultCode' and 'faultString'")
  | false, true => typeX (cs "Fault.__init__() missing 1 required positional argument: 'faultCode'")
  | _, _ => typeX (cs "Fault.__init__() missing 1 required positional argument: 'faultString'")
/-- Where the state has the text of the object n, when n is an instance of a subclass of str -/
def textSlot (n : Nat) : T := cs "text of " ++ Bd.num (n : Int)
/-- What a key of a dict is compared by: an instance of a subclass of str by its text, as it has the hash and the == of str; every other key by itself. -/
def keyText (s : S) (k : V) : V := match k with
  | .obj n => match s.attrs (textSlot n) with | some (.str t) => .str t | _ => k
  | _ => k
/-- The pairs of a dict, each key as `keyText` -/
def textKeys (s : S) (l : List (V × V)) : List (V × V) := l.map fun p => (keyText s p.1, p.2)
/-- `raise Fault(**d)`, for the pairs l of d -/
def faultOf (l : List (V × V)) : M V :=
  if ∃ p ∈ l, isStr p.1 = false then raise (typeX (cs "keywords must be strings"))
  else if ∃ p ∈ l, p.1 = st "self" then raise (typeX (cs "Fault.__init__() got multiple values for argument 'self'"))
  else match l.lookup (st "faultCode"), l.lookup (st "faultString") with
    | some c, some t => raiseFault c t
    | c, t => raise (missing c.isSome t.isSome)
def FaultOfAt (l : List (V × V)) (s : S) (y : R V) : Prop := ((∃ p ∈ l, isStr p.1 = false) → y = (.error (typeX (cs "keywords must be strings")), s)) ∧ (¬(∃ p ∈ l, isStr p.1 = false) →
  ((∃ p ∈ l, p.1 = st "self") → y = (.error (typeX (cs "Fault.__init__() got multiple values for argument 'self'")), s)) ∧ (¬(∃ p ∈ l, p.1 = st "self") →
    (∀ c t, l.lookup (st "faultCode") = some c → l.lookup (st "faultString") = some t → y = (.error (errorX "Fault" []), s.put [(cs "raised.faultCode", c), (cs "raised.faultString", t)])) ∧
    (∀ c, l.lookup (st "faultCode") = some c → l.lookup (st "faultString") = none → y = (.error (missing true false), s)) ∧
    (∀ t, l.lookup (st "faultCode") = none → l.lookup (st "faultString") = some t → y = (.error (missing false true), s)) ∧
    (l.lookup (st "faultCode") = none → l.lookup (st "faultString") = none → y = (.error (missing false false), s))))
theorem faultOf_iff {l w s y} : FaultOfAt l s y ↔ y = faultOf l w s := by
  unfold FaultOfAt faultOf; rw [ite_run, ite_run]
  refine if_iff Iff.rfl (if_iff Iff.rfl ?_)
  generalize l.lookup (st "faultCode") = a
  generalize l.lookup (st "faultString") = b
  cases a with
  | some c => cases b with
    | some t =>
      show _ ↔ y = (.error (errorX "Fault" []), s.put [(cs "raised.faultCode", c), (cs "raised.faultString", t)])
      exact ⟨fun q => q.1 _ _ rfl rfl, fun q => ⟨fun _ _ e f => (by cases e; cases f; exact q), fun _ _ f => (by cases f), fun _ e _ => (by cases e), fun e _ => by cases e⟩⟩
    | none =>
      show _ ↔ y = (.error (missing true false), s)
      generalize missing true false = x
      exact ⟨fun q => q.2.1 _ rfl rfl, fun q => ⟨fun _ _ _ f => (by cases f), fun _ _ _ => q, fun _ e _ => (by cases e), fun e _ => by cases e⟩⟩
  | none => cases b with
    | some t =>
      show _ ↔ y = (.error (missing false true), s)
      generalize missing false true = x
      exact ⟨fun q => q.2.2.1 _ rfl rfl, fun q => ⟨fun _ _ e _ => (by cases e), fun _ e _ => (by cases e), fun _ _ _ => q, fun _ f => by cases f⟩⟩
    | none =>
      show _ ↔ y = (.error (missing false false), s)
      generalize missing false false = x
      exact ⟨fun q => q.2.2.2 rfl rfl, fun q => ⟨fun _ _ e _ => (by cases e), fun _ e _ => (by cases e), fun _ _ f => (by cases f), fun _ _ => q⟩⟩
def faultFrom (l : List (V × V)) : M V := fun w s => faultOf (textKeys s l) w s
def raiseFrom (v : V) : M V := match pairsOf v with
  | some l => faultFrom l
  | none => if known v = true then raise (noMapping v) else do match pairsOf (← call "**" [v]) with | some l => faultFrom l | none => raise badShape
def RaiseFrom (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, pairsOf v = some l → FaultOfAt (textKeys s l) s y) ∧ (pairsOf v = none → (known v = true → y = (.error (noMapping v), s)) ∧
  (¬known v = true → On (w.ask "**" [v] s) y fun d s => (∀ l, pairsOf d = some l → FaultOfAt (textKeys s l) s y) ∧ (pairsOf d = none → y = (.error badShape, s))))
theorem raiseFrom_iff {v w s y} : RaiseFrom v w s y ↔ y = raiseFrom v w s := by
  have k : ∀ d s, ((∀ l, pairsOf d = some l → FaultOfAt (textKeys s l) s y) ∧ (pairsOf d = none → y = (.error badShape, s))) ↔ y = (match pairsOf d with | some l => faultFrom l | none => raise badShape : M V) w s := fun d s =>
    (optR_iff (p := fun l => faultFrom l w s) (q := (.error badShape, s)) (fun _ => faultOf_iff) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by cases pairsOf d <;> rfl)))
  refine (optR_iff (p := fun l => faultFrom l w s) (q := (if known v = true then raise (noMapping v) else do match pairsOf (← call "**" [v]) with | some l => faultFrom l | none => raise badShape : M V) w s) (fun _ => faultOf_iff) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rw [ite_run, bind_run, ask_run]; exact if_iff Iff.rfl (on_iff k)
  · unfold raiseFrom; cases pairsOf v <;> rfl
/-- `self._stack[0]`, and the rest of close -/
def closeEnd : M V := do
  match ← cmpM .eq (← ua "self._type") (st "fault") with
  | r => ifV r (do match ← listA "self._stack" with | v :: _ => raiseFrom v | [] => raise indexX) (do return Dt.tupleV (← listA "self._stack"))
def closeU : M V := do
  if (← ua "self._type") = .none then raise (responseX []) else ifV (← ua "self._marks") (raise (responseX [])) closeEnd
/-- No type yet, or an array or struct that is still open: ResponseError. For a fault the first value of the stack has the arguments of the Fault that is raised. Else the tuple of the stack. -/
def CloseAt (w : World) (s : S) (y : R V) : Prop := Own s "self._type" "Unmarshaller" y fun t => (t = .none → y = (.error (responseX []), s)) ∧ (¬t = .none → Own s "self._marks" "Unmarshaller" y fun m => IfV m w s y (fun s => y = (.error (responseX []), s)) fun s =>
  Own s "self._type" "Unmarshaller" y fun t => Got (CmpAt .eq t (st "fault") w s) y fun r s => IfV r w s y (fun s => ListOf s "self._stack" y fun l => (∀ v r, l = v :: r → RaiseFrom v w s y) ∧ (l = [] → y = (.error indexX, s))) fun s =>
    ListOf s "self._stack" y fun l => y = (.ok (Dt.tupleV l), s))
theorem closeEnd_iff {w s y} : (Own s "self._type" "Unmarshaller" y fun t => Got (CmpAt .eq t (st "fault") w s) y fun r s => IfV r w s y (fun s => ListOf s "self._stack" y fun l => (∀ v r, l = v :: r → RaiseFrom v w s y) ∧ (l = [] → y = (.error indexX, s))) fun s =>
    ListOf s "self._stack" y fun l => y = (.ok (Dt.tupleV l), s)) ↔ y = closeEnd w s := by
  unfold closeEnd ua; simp only [bind_run]
  refine own_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => ?_ <;> rw [bind_run]
  · refine listOf_iff fun l => ?_
    cases l with
    | nil => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ => q⟩⟩
    | cons v r => exact ⟨fun q => raiseFrom_iff.1 (q.1 v r rfl), fun q => ⟨fun _ _ e => (by cases e; exact raiseFrom_iff.2 q), fun e => by cases e⟩⟩
  · exact listOf_iff fun _ => Iff.rfl
theorem closeU_iff {w s y} : CloseAt w s y ↔ y = closeU w s := by
  unfold closeU ua; rw [bind_run]
  refine own_iff fun _ => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  rw [bind_run]; exact own_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => closeEnd_iff
def methodName : M V := ua "self._methodname"
def MethodNameAt (s : S) (y : R V) : Prop := Own s "self._methodname" "Unmarshaller" y fun v => y = (.ok v, s)
theorem methodName_iff {w s y} : MethodNameAt s y ↔ y = methodName w s := by
  unfold MethodNameAt; rw [own_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl]
  have : ∀ r : R V, (Then r fun v s => (.ok v, s)) = r := by rintro ⟨_ | _, _⟩ <;> rfl
  rw [this]; exact Iff.rfl

/-! ### start, data, end -/
/-- `tag.split(':')[-1]` -/
def lastPart (t : T) : T := (t.reverse.takeWhile (· ≠ 58)).reverse
/-- p has no colon and is the end of t behind a colon, or the whole of t. -/
def LastPart (t p : T) : Prop := 58 ∉ p ∧ (t = p ∨ ∃ a, t = a ++ 58 :: p)
theorem lastPart_split : ∀ r : T, ∃ b, r = r.takeWhile (· ≠ 58) ++ b ∧ (b = [] ∨ ∃ c, b = 58 :: c)
  | [] => ⟨[], rfl, .inl rfl⟩
  | c :: r => by
    by_cases h : c = 58
    · subst h; exact ⟨58 :: r, by simp, .inr ⟨r, rfl⟩⟩
    · obtain ⟨b, e, k⟩ := lastPart_split r
      exact ⟨b, by rw [List.takeWhile_cons_of_pos (by simpa using h), List.cons_append, ← e], k⟩
theorem take_no : ∀ {p b : T}, 58 ∉ p → (b = [] ∨ ∃ c, b = 58 :: c) → (p ++ b).takeWhile (· ≠ 58) = p
  | [], b, _, h => by rcases h with rfl | ⟨c, rfl⟩ <;> simp
  | c :: p, b, h, k => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using Ne.symm h.1), take_no h.2 k]
theorem lastPart_iff {t p : T} : LastPart t p ↔ p = lastPart t := by
  constructor
  · rintro ⟨h, k⟩
    have h' : 58 ∉ p.reverse := by simpa using h
    unfold lastPart
    rcases k with rfl | ⟨a, rfl⟩
    · have := take_no (b := []) h' (.inl rfl); rw [List.append_nil] at this; rw [this, List.reverse_reverse]
    · rw [show (a ++ 58 :: p).reverse = p.reverse ++ 58 :: a.reverse by simp, take_no h' (.inr ⟨_, rfl⟩), List.reverse_reverse]
  · rintro rfl
    obtain ⟨b, e, k⟩ := lastPart_split t.reverse
    have m : 58 ∉ t.reverse.takeWhile (· ≠ 58) := fun q => by have := List.all_eq_true.1 (List.all_takeWhile (p := (· ≠ 58)) (l := t.reverse)) _ q; simp at this
    refine ⟨by unfold lastPart; simpa using m, ?_⟩
    have e' := congrArg List.reverse e; rw [List.reverse_reverse, List.reverse_append] at e'
    rcases k with rfl | ⟨c, rfl⟩
    · exact .inl (by simpa [lastPart] using e')
    · exact .inr ⟨c.reverse, by simpa [lastPart] using e'⟩
inductive Tag | nil | boolean | int | double | decimal | string | array | struct | base64 | dateTime | value | params | fault | methodName
/-- `dispatch` -/
def tagOf (t : T) : Option Tag := (([("nil", .nil), ("boolean", .boolean), ("i1", .int), ("i2", .int), ("i4", .int), ("i8", .int), ("int", .int), ("biginteger", .int), ("double", .double), ("float", .double), ("bigdecimal", .decimal), ("string", .string), ("name", .string),
  ("array", .array), ("struct", .struct), ("base64", .base64), ("dateTime.iso8601", .dateTime), ("value", .value), ("params", .params), ("fault", .fault), ("methodName", .methodName)] : List (String × Tag)).map fun x => (cs x.1, x.2)).lookup t
def mark : M V := do let m ← listA "self._marks"; let l ← listA "self._stack"; putA "self._marks" (V.list (m ++ [.int l.length]))
def startEnd (tag : T) : M V := do
  let _ ← putA "self._data" .nil
  ifV (← ua "self._value") (if (tagOf tag).isNone = true then raise (responseX (UnicodeObj.unicodeRepr (cs "unknown tag " ++ UnicodeObj.unicodeRepr tag))) else putA "self._value" (.bool (decide (tag = cs "value")))) (putA "self._value" (.bool (decide (tag = cs "value"))))
def startU (tag : T) (_attrs : V) : M V := do
  let tag := lastPart tag
  if tag = cs "array" ∨ tag = cs "struct" then do let _ ← mark; startEnd tag else startEnd tag
/-- The tag counts from behind its last colon. For an array or struct the length of the stack is put at the end of the marks. Then _data is a new empty list, and a tag that has no handler inside of a value is an error; else _value says whether the tag is value. The attributes are not looked at. -/
def StartAt (tag : T) (w : World) (s : S) (y : R V) : Prop := ∀ t, LastPart tag t →
  let End (s : S) : Prop := Own (s.put [(cs "self._data", .nil)]) "self._value" "Unmarshaller" y fun v =>
    let Set (s : S) : Prop := (t = cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool true)])) ∧ (t ≠ cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool false)]))
    IfV v w (s.put [(cs "self._data", .nil)]) y (fun s => (tagOf t = none → y = (.error (responseX (UnicodeObj.unicodeRepr (cs "unknown tag " ++ UnicodeObj.unicodeRepr t))), s)) ∧ (tagOf t ≠ none → Set s)) Set
  (t = cs "array" ∨ t = cs "struct" → ListOf s "self._marks" y fun m => ListOf s "self._stack" y fun l => End (s.put [(cs "self._marks", V.list (m ++ [.int l.length]))])) ∧ (¬(t = cs "array" ∨ t = cs "struct") → End s)
theorem put_run {n v w s} : putA n v w s = (.ok .none, s.put [(cs n, v)]) := rfl
theorem isValue_iff {t : T} {s : S} {y : R V} {w} : ((t = cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool true)])) ∧ (t ≠ cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool false)]))) ↔ y = putA "self._value" (.bool (decide (t = cs "value"))) w s := by
  by_cases h : t = cs "value" <;> simp [h, put_run]
theorem startU_iff {tag a w s y} : StartAt tag w s y ↔ y = startU tag a w s := by
  have e : ∀ t s, (Own (s.put [(cs "self._data", .nil)]) "self._value" "Unmarshaller" y fun v => IfV v w (s.put [(cs "self._data", .nil)]) y (fun s => (tagOf t = none → y = (.error (responseX (UnicodeObj.unicodeRepr (cs "unknown tag " ++ UnicodeObj.unicodeRepr t))), s)) ∧
      (tagOf t ≠ none → (t = cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool true)])) ∧ (t ≠ cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool false)]))))
      fun s => (t = cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool true)])) ∧ (t ≠ cs "value" → y = (.ok .none, s.put [(cs "self._value", .bool false)]))) ↔ y = startEnd t w s := fun t s => by
    unfold startEnd ua; simp only [bind_run, put_run, then_ok]
    refine own_iff fun _ => ifV_iff (fun _ => ?_) fun _ => isValue_iff
    rw [ite_run]; simp only [Option.isNone_iff_eq_none]; exact if_iff Iff.rfl isValue_iff
  refine (Iff.intro (fun q => q _ (lastPart_iff.2 rfl)) fun q t h => by rw [lastPart_iff.1 h]; exact q).trans ?_
  unfold startU; dsimp only; rw [ite_run]
  refine if_iff ?_ (e _ _)
  unfold mark; simp only [bind_run, then_then]
  exact listOf_iff fun _ => listOf_iff fun _ => by simp only [put_run, then_ok]; exact e _ _
def dataU (text : V) : M V := pushA "self._data" text
def PushAt (n : String) (v : V) (s : S) (y : R V) : Prop := ListOf s n y fun l => y = (.ok .none, s.put [(cs n, V.list (l ++ [v]))])
theorem pushA_iff {n v w s y} : PushAt n v s y ↔ y = pushA n v w s := by unfold pushA; rw [bind_run]; exact listOf_iff fun _ => Iff.rfl

/-! ### The handlers -/
/-- `self.append(...)`: the attribute is read first, then the value is made by m. -/
def pushV (m : M V) : M V := do
  let f ← ua "self.append"
  let v ← m
  if f = stackAppend then pushA "self._stack" v else if known f = true then raise (noCall f) else call "call" [f, v]
def PushV (P : S → R V → Prop) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Own s "self.append" "Unmarshaller" y fun f => Got (P s) y fun v s =>
  Got (fun x => (f = stackAppend → PushAt "self._stack" v s x) ∧ (¬f = stackAppend → (known f = true → x = (.error (noCall f), s)) ∧ (¬known f = true → x = w.ask "call" [f, v] s))) y fun _ s => K s
theorem pushV_iff {P m w s y K} {k : S → R V} (h : ∀ s x, P s x ↔ x = m w s) (hk : ∀ s, K s ↔ y = k s) : PushV P w s y K ↔ y = Then (pushV m w s) fun _ s => k s := by
  unfold pushV ua; simp only [bind_run, then_then]
  exact own_iff fun _ => got_iff (h _) fun _ _ => got_iff (fun _ => by simp only [ite_run]; exact if_iff pushA_iff (if_iff Iff.rfl Iff.rfl)) fun _ _ => hk _
/-- `self._value = 0` -/
def noValue : M V := putA "self._value" (.int 0)
def Done (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self._value", .int 0)])
def one (m : M V) : M V := do let _ ← pushV m; noValue
theorem one_iff {P m w s y} (h : ∀ s x, P s x ↔ x = m w s) : PushV P w s y (Done · y) ↔ y = one m w s := by unfold one; rw [bind_run]; exact pushV_iff h fun _ => Iff.rfl
def endNil : M V := one (return .none)
def EndNilAt (w : World) (s : S) (y : R V) : Prop := PushV (fun s x => x = (.ok .none, s)) w s y (Done · y)
theorem endNil_iff {w s y} : EndNilAt w s y ↔ y = endNil w s := one_iff fun _ _ => Iff.rfl
def badBool : X := typeX (cs "bad boolean value")
def endBoolean (data : V) : M V := do ifV (← cmpM .eq data (st "0")) (one (return .bool false)) (do ifV (← cmpM .eq data (st "1")) (one (return .bool true)) (raise badBool))
def EndBooleanAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq data (st "0") w s) y fun r s => IfV r w s y (fun s => PushV (fun s x => x = (.ok (.bool false), s)) w s y (Done · y)) fun s =>
  Got (CmpAt .eq data (st "1") w s) y fun r s => IfV r w s y (fun s => PushV (fun s x => x = (.ok (.bool true), s)) w s y (Done · y)) fun s => y = (.error badBool, s)
theorem endBoolean_iff {d w s y} : EndBooleanAt d w s y ↔ y = endBoolean d w s := by
  unfold endBoolean; rw [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => one_iff fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => one_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
def endCall (n : String) (data : V) : M V := one (call n [data])
def EndCallAt (n : String) (data : V) (w : World) (s : S) (y : R V) : Prop := PushV (fun s x => x = w.ask n [data] s) w s y (Done · y)
theorem endCall_iff {n d w s y} : EndCallAt n d w s y ↔ y = endCall n d w s := one_iff fun _ _ => Iff.rfl
/-- `if self._encoding: data = data.decode(self._encoding)`. A text has no decode; bytes are decoded by a call. -/
def decoded (data : V) : M V := do
  ifV (← ua "self._encoding") (do let f ← (if known data = true ∧ rawOf data = none then raise (attrX data "decode") else return V.none); let _ := f; call "decode" [data, ← ua "self._encoding"]) (return data)
def DecodedAt (data : V) (w : World) (s : S) (x : R V) : Prop := Own s "self._encoding" "Unmarshaller" x fun e => IfV e w s x (fun s => (known data = true ∧ rawOf data = none → x = (.error (attrX data "decode"), s)) ∧
  (¬(known data = true ∧ rawOf data = none) → Own s "self._encoding" "Unmarshaller" x fun e => x = w.ask "decode" [data, e] s)) fun s => x = (.ok data, s)
theorem decoded_iff {d w s x} : DecodedAt d w s x ↔ x = decoded d w s := by
  unfold decoded ua; rw [bind_run]
  refine own_iff fun _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run, ite_run, then_ite]; exact if_iff Iff.rfl (own_iff fun _ => Iff.rfl)
def endString (data : V) : M V := do let d ← decoded data; one (return d)
def EndStringAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (DecodedAt data w s) y fun d s => PushV (fun s x => x = (.ok d, s)) w s y (Done · y)
theorem endString_iff {d w s y} : EndStringAt d w s y ↔ y = endString d w s := by unfold endString; rw [bind_run]; exact got_iff (fun _ => decoded_iff) fun _ _ => one_iff fun _ _ => Iff.rfl
def popX : X := builtinX "IndexError" ["LookupError"] (cs "pop from empty list")
/-- Where a slice from i begins in a list of n members: a negative i counts from the end. -/
def place (n : Nat) (i : Int) : Nat := if i < 0 then (n + i).toNat else min i.toNat n
/-- `mark = self._marks.pop()`, and what the stack has before it and from it on; f gives what takes the place of the latter. -/
def folded (f : List V → M V) : M V := do
  let m ← listA "self._marks"
  match m.getLast? with
  | none => raise popX
  | some k =>
    let _ ← putA "self._marks" (V.list m.dropLast)
    let k ← number k
    let l ← listA "self._stack"
    let v ← f (l.drop (place l.length k))
    let l ← listA "self._stack"
    let _ ← putA "self._stack" (V.list (l.take (place l.length k) ++ [v]))
    noValue
/-- The last mark k is taken away; without one there is an error. The stack keeps what is before k, and behind it has one value, that P makes of the rest. -/
def Folded (P : List V → S → R V → Prop) (s : S) (y : R V) : Prop := ListOf s "self._marks" y fun m => (m = [] → y = (.error popX, s)) ∧ ∀ r k, m = r ++ [k] → let s := s.put [(cs "self._marks", V.list r)]
  IsNumber k s y fun k => ListOf s "self._stack" y fun l => Got (P (l.drop (place l.length k)) s) y fun v s => ListOf s "self._stack" y fun l => Done (s.put [(cs "self._stack", V.list (l.take (place l.length k) ++ [v]))]) y
theorem folded_iff {P f w s y} (h : ∀ l s x, P l s x ↔ x = f l w s) : Folded P s y ↔ y = folded f w s := by
  unfold folded; rw [bind_run]
  refine listOf_iff fun m => ?_
  rcases List.eq_nil_or_concat m with rfl | ⟨r, k, e⟩
  · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun r k e => by simp at e⟩⟩
  · rw [List.concat_eq_append] at e; subst e
    rw [List.getLast?_concat, List.dropLast_concat]; simp only [bind_run, put_run, then_ok]
    refine (Iff.intro (fun q => q.2 r k rfl) fun q => ⟨fun e => by simp at e, fun r' k' e => ?_⟩).trans (isNumber_iff fun k => listOf_iff fun l => got_iff (h _ _) fun _ _ => listOf_iff fun _ => Iff.rfl)
    have h := List.append_inj' e rfl
    have h2 := (List.cons.inj h.2).1
    rw [← h.1, ← h2]; exact q
def endArray : M V := folded fun l => return V.list l
def EndArrayAt (s : S) (y : R V) : Prop := Folded (fun l s x => x = (.ok (V.list l), s)) s y
def noHash (v : V) : X := typeX (cs "cannot use '" ++ (kindOf v ++ (cs "' as a dict key (unhashable type: '" ++ (kindOf v ++ cs "')"))))
/-- `dict[k] = v`, where f k is what the key k is compared by: `keyText s` below -/
def store (f : V → V) (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | p :: l => if Dt.Ut.keyEq (f p.1) (f k) = true then (p.1, v) :: l else p :: store f k v l
/-- A key that is there already stays, with the new value; True and 1 are one key, and so are (1, 2) and (True, 2.0). Another key comes last. -/
def StoreAt (f : V → V) (l : List (V × V)) (k v : V) (r : List (V × V)) : Prop := (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, ¬Dt.Ut.KeyEq (f q.1) (f k)) → Dt.Ut.KeyEq (f p.1) (f k) → r = a ++ (p.1, v) :: b) ∧ ((∀ q ∈ l, ¬Dt.Ut.KeyEq (f q.1) (f k)) → r = l ++ [(k, v)])
theorem same_v {a b : V} : Dt.Same a b ↔ sameV a b = true := (Dt.same_iff a b).trans ⟨fun q => q.elim id fun q => q ▸ Dt.sameV_refl a, .inl⟩
/-- The equality of keys goes into tuples and knows floats. -/
theorem same_k {a b : V} : Dt.Ut.KeyEq a b ↔ Dt.Ut.keyEq a b = true := Dt.Ut.keyEq_iff
theorem first_or (f : V → V) (k : V) : ∀ l : List (V × V), (∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬Dt.Ut.KeyEq (f q.1) (f k)) ∧ Dt.Ut.KeyEq (f p.1) (f k)) ∨ ∀ q ∈ l, ¬Dt.Ut.KeyEq (f q.1) (f k)
  | [] => .inr (by simp)
  | c :: l => by
    by_cases hc : Dt.Ut.KeyEq (f c.1) (f k)
    · exact .inl ⟨[], c, l, rfl, by simp, hc⟩
    · rcases first_or f k l with ⟨a, p, b, e, n, m⟩ | n
      · exact .inl ⟨c :: a, p, b, by rw [e]; rfl, by intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exact hc; exact n d hd, m⟩
      · exact .inr (by intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exact hc; exact n d hd)
theorem store_iff {f k v} : ∀ {l r}, StoreAt f l k v r ↔ r = store f k v l
  | [], r => ⟨fun q => q.2 (by simp), fun q => ⟨fun a p b e => by simp at e, fun _ => q⟩⟩
  | p :: l, r => by
    unfold store
    by_cases h : Dt.Ut.keyEq (f p.1) (f k) = true
    · rw [if_pos h]
      refine ⟨fun q => q.1 [] p l rfl (by simp) (same_k.2 h), fun q => ⟨fun a p' b e n _ => ?_, fun n => absurd (same_k.2 h) (n p (by simp))⟩⟩
      cases a with
      | nil => cases e; exact q
      | cons c a => cases e; exact absurd (same_k.2 h) (n p (by simp))
    · rw [if_neg h]
      have ih := store_iff (f := f) (k := k) (v := v) (l := l) (r := store f k v l)
      have ih := ih.2 rfl
      have h' : ¬Dt.Ut.KeyEq (f p.1) (f k) := fun q => h (same_k.1 q)
      constructor
      · intro q
        rcases first_or f k l with ⟨a, p', b, e, n, m⟩ | n
        · rw [q.1 (p :: a) p' b (by rw [e]; rfl) (by intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exact h'; exact n c hc) m, ih.1 a p' b e n m]; rfl
        · rw [q.2 (by intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exact h'; exact n c hc), ih.2 n]; rfl
      · rintro rfl
        refine ⟨fun a p' b e n m => ?_, fun n => ?_⟩
        · cases a with
          | nil => cases e; exact absurd m h'
          | cons c a => cases e; rw [ih.1 a p' b rfl (fun q hq => n q (by simp [hq])) m]; rfl
        · rw [ih.2 fun q hq => n q (by simp [hq])]; rfl
def unhashX (n t : T) : X := typeX (cs "cannot use '" ++ (n ++ (cs "' as a dict key (" ++ (t ++ cs ")"))))
/-- The hash of an object k. An exception that is a TypeError and of no subclass of it gets another text (dict_unhashable_type, Objects/dictobject.c:2441-2460), where `%T`, the full name of the type of k, is asked of the outside. -/
def hashO (k : V) : M V := fun w s => match (call "hash" [k] : M V) w s with
  | (.ok v, s) => (.ok v, s)
  | (.error e, s) => (if e.mro.head? = some (cs "TypeError") then do raise (unhashX (← text (← call "%T" [k])) e.text) else raise e : M V) w s
def HashO (k : V) (w : World) (s : S) (x : R V) : Prop := (∀ v s', w.ask "hash" [k] s = (.ok v, s') → x = (.ok v, s')) ∧ ∀ e s', w.ask "hash" [k] s = (.error e, s') →
  (e.mro.head? = some (cs "TypeError") → On (w.ask "%T" [k] s') x fun n s => IsText n s x fun n => x = (.error (typeX (cs "cannot use '" ++ (n ++ (cs "' as a dict key (" ++ (e.text ++ cs ")"))))), s)) ∧ (¬e.mro.head? = some (cs "TypeError") → x = (.error e, s'))
theorem hashO_iff {k w s x} : HashO k w s x ↔ x = hashO k w s := by
  unfold HashO hashO; rw [ask_run]
  rcases w.ask "hash" [k] s with ⟨e | v, s'⟩
  · refine Iff.trans ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact q)⟩⟩ ?_
    dsimp only; rw [ite_run]; simp only [bind_run, ask_run]
    exact if_iff (on_iff fun _ _ => isText_iff fun _ => Iff.rfl) Iff.rfl
  · exact ⟨fun q => q.1 v s' rfl, fun q => ⟨fun _ _ h => (by cases h; exact q), fun _ _ h => by cases h⟩⟩
/-- `hash(k)`: a list, a dict and a bytearray have none; an object is asked, and is another key than every other thing. A tuple is not looked at here. -/
def hashK (k : V) : M V := if known k = false then hashO k else if (tupleOf k).isSome = true then raise badShape else if plain k = true ∨ kindOf k = cs "bytes" then return .none else raise (noHash k)
def HashK (k : V) (w : World) (s : S) (x : R V) : Prop := (known k = false → HashO k w s x) ∧ (¬known k = false → ((tupleOf k).isSome = true → x = (.error badShape, s)) ∧ (¬(tupleOf k).isSome = true →
  (plain k = true ∨ kindOf k = cs "bytes" → x = (.ok .none, s)) ∧ (¬(plain k = true ∨ kindOf k = cs "bytes") → x = (.error (noHash k), s))))
theorem hashK_iff {k w s x} : HashK k w s x ↔ x = hashK k w s := by unfold hashK; simp only [ite_run]; exact if_iff hashO_iff (if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
def pairUp : List V → List (V × V) → M V
  | [], a => return dictV a
  | [_], _ => raise indexX
  | k :: v :: l, a => do let _ ← hashK k; fun w s => pairUp l (store (keyText s) k v a) w s
/-- Keys and values take turns; a key without a value is an IndexError. -/
def PairUp (w : World) (x : R V) : List V → List (V × V) → S → Prop
  | [], a, s => x = (.ok (dictV a), s)
  | [_], _, s => x = (.error indexX, s)
  | k :: v :: l, a, s => Got (HashK k w s) x fun _ s => ∀ b, StoreAt (keyText s) a k v b → PairUp w x l b s
theorem pairUp_iff {w x} : ∀ l a s, PairUp w x l a s ↔ x = pairUp l a w s
  | [], _, _ => Iff.rfl
  | [_], _, _ => Iff.rfl
  | k :: v :: l, a, s => by unfold PairUp pairUp; rw [bind_run]; exact got_iff (fun _ => hashK_iff) fun _ _ => ⟨fun q => (pairUp_iff l _ _).1 (q _ (store_iff.2 rfl)), fun q b e => by rw [store_iff.1 e]; exact (pairUp_iff l _ _).2 q⟩
def endStruct : M V := folded fun l => pairUp l []
def EndStructAt (w : World) (s : S) (y : R V) : Prop := Folded (fun l s x => PairUp w x l [] s) s y
theorem endArray_iff {w s y} : EndArrayAt s y ↔ y = endArray w s := folded_iff fun _ _ _ => Iff.rfl
theorem endStruct_iff {w s y} : EndStructAt w s y ↔ y = endStruct w s := folded_iff fun _ _ _ => pairUp_iff _ _ _
def hexN : Nat → Nat → T | 0, _ => [] | n + 1, c => hexN n (c / 16) ++ [lowHex (c % 16)]
def escaped (c : Nat) : T := if c < 256 then cs "\\x" ++ hexN 2 c else if c < 65536 then cs "\\u" ++ hexN 4 c else cs "\\U" ++ hexN 8 c
/-- The error for n characters from place i on that are not ascii, the first of them c -/
def notAsciiText (c i n : Nat) : X := builtinX "UnicodeEncodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't encode character" ++ ((if n = 1 then cs " '" ++ (escaped c ++ (cs "' in position " ++ Bd.num i)) else cs "s in position " ++ (Bd.num i ++ (cs "-" ++ Bd.num (i + n - 1 : Nat)))) ++ cs ": ordinal not in range(128)"))
/-- `v.encode("ascii")` -/
def encodeA (v : V) : M V := match v with
  | .str t => match t.dropWhile (· < 128) with
    | [] => return bytesV t
    | c :: r => raise (notAsciiText c (t.takeWhile (· < 128)).length (1 + (r.takeWhile (128 ≤ ·)).length))
  | v => method "encode" v [st "ascii"]
/-- A text of characters under 128 is their bytes. Else the first run of others is named in the error. -/
def EncodeA (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ t, v = .str t → ((∀ c ∈ t, c < 128) → x = (.ok (bytesV t), s)) ∧ ∀ a c m b, t = a ++ c :: (m ++ b) → (∀ d ∈ a, d < 128) → 128 ≤ c → (∀ d ∈ m, 128 ≤ d) → (∀ d, b.head? = some d → d < 128) →
  x = (.error (notAsciiText c a.length (1 + m.length)), s)) ∧ ((∀ t, v ≠ .str t) → Method "encode" v [st "ascii"] [] w s x)
theorem run_split (p : Nat → Bool) : ∀ {a b : T}, (∀ d ∈ a, p d = true) → (∀ d, b.head? = some d → p d = false) → (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b
  | [], b, _, h => by cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons d b => have := h d rfl; exact ⟨by simp [this], by simp [this]⟩
  | d :: a, b, h, k => by
    have := run_split p (a := a) (fun d m => h d (by simp [m])) k
    have e := h d (by simp)
    exact ⟨by rw [List.cons_append, List.takeWhile_cons_of_pos e, this.1], by rw [List.cons_append, List.dropWhile_cons_of_pos e, this.2]⟩
theorem run_has (p : Nat → Bool) (t : T) : ∃ a b, t = a ++ b ∧ (∀ d ∈ a, p d = true) ∧ ∀ d, b.head? = some d → p d = false := by
  refine ⟨t.takeWhile p, t.dropWhile p, List.takeWhile_append_dropWhile.symm, fun d m => List.all_eq_true.1 List.all_takeWhile d m, fun d e => ?_⟩
  have := List.head?_dropWhile_not p t; rw [e] at this; simpa using this
theorem encodeA_iff {v w s x} : EncodeA v w s x ↔ x = encodeA v w s := by
  unfold EncodeA
  cases v with
  | str t =>
    refine (Iff.intro (fun q => q.1 t rfl) fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e t)⟩).trans ?_
    show _ ↔ x = (match t.dropWhile (· < 128) with
      | [] => return bytesV t
      | c :: r => raise (notAsciiText c (t.takeWhile (· < 128)).length (1 + (r.takeWhile (128 ≤ ·)).length)) : M V) w s
    obtain ⟨a, b, rfl, ha, hb⟩ := run_has (· < 128) t
    have e := run_split _ ha hb
    rw [e.1, e.2]
    cases b with
    | nil =>
      simp only [List.append_nil]
      refine ⟨fun q => q.1 (by simpa using ha), fun q => ⟨fun _ => q, fun a' c m b e _ h => ?_⟩⟩
      have := ha c (by rw [e]; simp); simp at this; omega
    | cons c r =>
      have hc : 128 ≤ c := by have := hb c rfl; simpa using this
      obtain ⟨m, b, rfl, hm, hb'⟩ := run_has (128 ≤ ·) r
      dsimp only; rw [(run_split _ hm hb').1]
      refine ⟨fun q => q.2 a c m b rfl (by simpa using ha) hc (by simpa using hm) (by simpa using hb'), fun q => ⟨fun h => absurd (h c (by simp)) (by omega), fun a' c' m' b' f h1 h2 h3 h4 => ?_⟩⟩
      have e2 := run_split (· < 128) (a := a') (b := c' :: (m' ++ b')) (by simpa using h1) (fun d e => by cases e; simpa using h2)
      rw [← f, e.1, e.2] at e2
      obtain ⟨h5, e3⟩ := e2
      obtain ⟨h6, e4⟩ := List.cons.inj e3
      subst h5; subst h6
      have e5 := (run_split (128 ≤ ·) hm hb').1; rw [e4, (run_split (128 ≤ ·) (by simpa using h3) (by simpa using h4)).1] at e5
      rw [e5]; exact q
  | _ => exact Iff.trans ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ method_iff
def endBase64 (data : V) : M V := do
  let d ← call "base64.decodebytes" [← encodeA data]
  ifV (← ua "self._use_bytes") (one (return d)) (one (return made "Binary" d))
def EndBase64At (data : V) (w : World) (s : S) (y : R V) : Prop := Got (EncodeA data w s) y fun e s => On (w.ask "base64.decodebytes" [e] s) y fun d s => Own s "self._use_bytes" "Unmarshaller" y fun u =>
  IfV u w s y (fun s => PushV (fun s x => x = (.ok d, s)) w s y (Done · y)) fun s => PushV (fun s x => x = (.ok (made "Binary" d), s)) w s y (Done · y)
theorem endBase64_iff {d w s y} : EndBase64At d w s y ↔ y = endBase64 d w s := by
  unfold endBase64 ua; simp only [bind_run, ask_run]
  exact got_iff (fun _ => encodeA_iff) fun _ _ => on_iff fun _ _ => own_iff fun _ => ifV_iff (fun _ => one_iff fun _ _ => Iff.rfl) fun _ => one_iff fun _ _ => Iff.rfl
def endDateTime (data : V) : M V := do
  let v ← makeDate data
  ifV (← ua "self._use_datetime") (do let d ← dateType data; let _ ← pushV (return d); return .none) (do let _ ← pushV (return v); return .none)
/-- _value stays as it is. -/
def EndDateTimeAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (MakeDateAt data w s) y fun v s => Own s "self._use_datetime" "Unmarshaller" y fun u =>
  IfV u w s y (fun s => On (w.ask "datetime.strptime" [data, st "%Y%m%dT%H:%M:%S"] s) y fun d s => PushV (fun s x => x = (.ok d, s)) w s y fun s => y = (.ok .none, s)) fun s => PushV (fun s x => x = (.ok v, s)) w s y fun s => y = (.ok .none, s)
theorem endDateTime_iff {d w s y} : EndDateTimeAt d w s y ↔ y = endDateTime d w s := by
  unfold endDateTime ua; simp only [bind_run]
  refine got_iff (fun _ => makeDate_iff) fun _ _ => own_iff fun _ => ifV_iff (fun _ => ?_) fun _ => ?_ <;> simp only [bind_run]
  · exact on_iff fun _ _ => pushV_iff (fun _ _ => Iff.rfl) fun _ => Iff.rfl
  · exact pushV_iff (fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- self.end_string is that of this class, or the own one of a subclass. -/
def endValue (data : V) : M V := do ifV (← ua "self._value") (do let _ ← through "self.end_string" [data] (endString data); return .none) (return .none)
def EndValueAt (data : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._value" "Unmarshaller" y fun v => IfV v w s y (fun s => Got (fun z => Through "self.end_string" [data] w s z (EndStringAt data w · z)) y fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem endValue_iff {d w s y} : EndValueAt d w s y ↔ y = endValue d w s := by unfold endValue ua; rw [bind_run]; exact own_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => through_iff fun _ => endString_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def endMethodName (data : V) : M V := do
  let d ← decoded data
  let _ ← putA "self._methodname" d
  putA "self._type" (st "methodName")
def EndMethodNameAt (data : V) (w : World) (s : S) (y : R V) : Prop := Got (DecodedAt data w s) y fun d s => y = (.ok .none, (s.put [(cs "self._methodname", d)]).put [(cs "self._type", st "methodName")])
theorem endMethodName_iff {d w s y} : EndMethodNameAt d w s y ↔ y = endMethodName d w s := by unfold endMethodName; rw [bind_run]; exact got_iff (fun _ => decoded_iff) fun _ _ => Iff.rfl
def endBy (data : V) : Tag → M V
  | .nil => endNil | .boolean => endBoolean data | .int => endCall "int" data | .double => endCall "float" data | .decimal => endCall "Decimal" data | .string => endString data | .array => endArray | .struct => endStruct
  | .base64 => endBase64 data | .dateTime => endDateTime data | .value => endValue data | .params => putA "self._type" (st "params") | .fault => putA "self._type" (st "fault") | .methodName => endMethodName data
def EndBy (data : V) (w : World) (s : S) (y : R V) : Tag → Prop
  | .nil => EndNilAt w s y | .boolean => EndBooleanAt data w s y | .int => EndCallAt "int" data w s y | .double => EndCallAt "float" data w s y | .decimal => EndCallAt "Decimal" data w s y | .string => EndStringAt data w s y
  | .array => EndArrayAt s y | .struct => EndStructAt w s y | .base64 => EndBase64At data w s y | .dateTime => EndDateTimeAt data w s y | .value => EndValueAt data w s y
  | .params => y = (.ok .none, s.put [(cs "self._type", st "params")]) | .fault => y = (.ok .none, s.put [(cs "self._type", st "fault")]) | .methodName => EndMethodNameAt data w s y
theorem endBy_iff {data w s y} : ∀ m, EndBy data w s y m ↔ y = endBy data m w s
  | .nil => endNil_iff | .boolean => endBoolean_iff | .int => endCall_iff | .double => endCall_iff | .decimal => endCall_iff | .string => endString_iff
  | .array => endArray_iff | .struct => endStruct_iff | .base64 => endBase64_iff | .dateTime => endDateTime_iff | .value => endValue_iff
  | .params => Iff.rfl | .fault => Iff.rfl | .methodName => endMethodName_iff
/-- The handler of the whole tag, or else of its last part -/
def handler (tag : T) : Option Tag := match tagOf tag with | some m => some m | none => tagOf (lastPart tag)
def endDispatch (tag : T) (data : V) : M V := match handler tag with | none => return .none | some m => endBy data m
def endU (tag : T) : M V := match handler tag with | none => return .none | some m => do endBy (← joinM (← listA "self._data")) m
/-- m is the handler of the tag, or, when there is none, that of what is behind its last colon. -/
def Handles (tag : T) (m : Tag) : Prop := tagOf tag = some m ∨ (tagOf tag = none ∧ ∃ p, LastPart tag p ∧ tagOf p = some m)
theorem handles_iff {tag m} : Handles tag m ↔ handler tag = some m := by
  unfold Handles handler; cases tagOf tag with
  | some k => simp
  | none => simp only [lastPart_iff]; simp
/-- A tag without a handler does nothing. -/
def EndDispatchAt (tag : T) (data : V) (w : World) (s : S) (y : R V) : Prop := (∀ m, Handles tag m → EndBy data w s y m) ∧ ((∀ m, ¬Handles tag m) → y = (.ok .none, s))
/-- The pieces of _data are joined only when there is a handler. -/
def EndAt (tag : T) (w : World) (s : S) (y : R V) : Prop := (∀ m, Handles tag m → ListOf s "self._data" y fun l => Got (JoinAt l w s) y fun d s => EndBy d w s y m) ∧ ((∀ m, ¬Handles tag m) → y = (.ok .none, s))
theorem handled {tag : T} {y : R V} {s : S} {P : Tag → Prop} {p : Tag → R V} (h : ∀ m, P m ↔ y = p m) : ((∀ m, Handles tag m → P m) ∧ ((∀ m, ¬Handles tag m) → y = (.ok .none, s))) ↔ y = match handler tag with | none => (.ok .none, s) | some m => p m := by
  simp only [handles_iff]; cases handler tag with
  | none => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some m => exact ⟨fun q => (h m).1 (q.1 m rfl), fun q => ⟨fun _ e => (by cases e; exact (h m).2 q), fun e => absurd rfl (e m)⟩⟩
theorem endDispatch_iff {tag d w s y} : EndDispatchAt tag d w s y ↔ y = endDispatch tag d w s := (handled (p := fun m => endBy d m w s) endBy_iff).trans (iff_of_eq (congrArg (y = ·) (by unfold endDispatch; cases handler tag <;> rfl)))
theorem endU_iff {tag w s y} : EndAt tag w s y ↔ y = endU tag w s := by
  refine (handled (p := fun m => (do endBy (← joinM (← listA "self._data")) m : M V) w s) fun m => ?_).trans (iff_of_eq (congrArg (y = ·) (by unfold endU; cases handler tag <;> rfl)))
  simp only [bind_run]; exact listOf_iff fun _ => got_iff (fun _ => join_iff) fun _ _ => endBy_iff m
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
