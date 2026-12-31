import PyLean.CoreLibs.Wkr.Deep

/-!
The world of the difftest of Objects/weakrefobject.c: objects with a class for each, whose special methods log their call and can raise or delete the name of their object, and callbacks that run
operations. An object goes when its name is deleted, or when the last reference to it is given back (`drop`).
-/

namespace PyLean.CoreLibs.Wkr.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Wkr

inductive V | k (n : Nat) | r (n : Nat) | cb (n : Nat) | i (n : Int) | s (t : String) | tup (l : List Int) | kwd (l : List (String × Int)) | none | ni | b (v : Bool) | res (t : String)
  deriving DecidableEq
/-- An exception by class and text -/
structure X where
  cls : String
  msg : String
  deriving DecidableEq
/-- What `__name__` of the class is: nothing, a str, another object, or a property that raises -/
inductive Name | no | str (t : String) | int | raises
/-- One class: which of its methods raise, the method that deletes the name of its object, and the answers -/
structure Cls where
  wr : Bool
  call : Bool
  iter : Bool
  tp : String
  full : String
  nm : Name
  hash : Int
  bad : List String
  last : String
  truth : Bool
  len : Int
  next : List Int
structure St where
  /-- the names that are left: objects and weak references -/
  objs : List Nat := []
  refs : List Nat := []
  /-- the objects that are on their way out or gone -/
  zero : List Nat := []
  wr : Array (Ty × Ref V) := #[]
  lists : List (Nat × List V) := []
  nexts : List Nat := []
  log : Array String := #[]

def lookupN {α : Type} (d : α) (n : Nat) (l : List (Nat × α)) : α := (l.lookup n).getD d
def shown : V → String
  | .k n => s!"k{n}" | .r n => s!"r{n}" | .cb n => s!"cb{n}" | .i n => s!"i{n}" | .s t => s!"s{t}" | .tup l => s!"t{l}" | .kwd l => "d" ++ String.join (l.map fun p => s!" {p.1}={p.2}") | .none => "None" | .ni => "NI" | .b v => toString v | .res t => s!"res:{t}"
def say (t : String) (s : St) : St := { s with log := s.log.push t }
def cls0 : Cls := ⟨false, false, false, "?", "?", .no, 0, [], "", false, 0, []⟩
/-- A special method of an object -/
def act (cs : Array Cls) (n : Nat) (m : String) (args : List V) (s : St) : Except X Unit × St :=
  let c := cs.getD n cls0
  let s := say (" ".intercalate (m :: shown (.k n) :: args.map shown)) s
  let s := if c.last = m then { s with objs := s.objs.filter (· ≠ n) } else s
  (if m ∈ c.bad then .error ⟨"Boom", m⟩ else .ok (), s)
def after {α : Type} (r : Except X Unit × St) (a : α) : Except X α × St := match r with | (.ok _, s) => (.ok a, s) | (.error e, s) => (.error e, s)
def other {α : Type} (s : St) : Except X α × St := (.error ⟨"TypeError", "?"⟩, s)
def cmpName : Cmp → String | .lt => "lt" | .le => "le" | .eq => "eq" | .ne => "ne" | .gt => "gt" | .ge => "ge"
/-- The method that a function of the C API calls, for one object, for two, and for two when only the second one has it -/
def methods : List (String × String) := [("PyObject_Str", "str"), ("PyNumber_Negative", "neg"), ("PyNumber_Positive", "pos"), ("PyNumber_Absolute", "abs"), ("PyNumber_Invert", "invert"), ("PyNumber_Long", "int"), ("PyNumber_Float", "float"), ("PyNumber_Index", "index"),
  ("PyObject_GetAttr", "getattr"), ("PyObject_GetItem", "getitem"), ("PyNumber_Add", "add"), ("PyNumber_Subtract", "sub"), ("PyNumber_Multiply", "mul"), ("PyNumber_FloorDivide", "floordiv"), ("PyNumber_TrueDivide", "truediv"), ("PyNumber_Remainder", "mod"), ("PyNumber_Divmod", "divmod"),
  ("PyNumber_Lshift", "lshift"), ("PyNumber_Rshift", "rshift"), ("PyNumber_And", "and"), ("PyNumber_Xor", "xor"), ("PyNumber_Or", "or"), ("PyNumber_MatrixMultiply", "matmul"), ("PyNumber_Power", "pow"),
  ("PyNumber_InPlaceAdd", "iadd"), ("PyNumber_InPlaceSubtract", "isub"), ("PyNumber_InPlaceMultiply", "imul"), ("PyNumber_InPlaceFloorDivide", "ifloordiv"), ("PyNumber_InPlaceTrueDivide", "itruediv"), ("PyNumber_InPlaceRemainder", "imod"), ("PyNumber_InPlaceLshift", "ilshift"),
  ("PyNumber_InPlaceRshift", "irshift"), ("PyNumber_InPlaceAnd", "iand"), ("PyNumber_InPlaceXor", "ixor"), ("PyNumber_InPlaceOr", "ior"), ("PyNumber_InPlaceMatrixMultiply", "imatmul"), ("PyNumber_InPlacePower", "ipow"), ("PyObject_Call", "call")]
def answer (m : String) : V := if m = "str" then .s "S" else if m = "int" then .i 7 else if m = "index" then .i 3 else .res m
def api (cs : Array Cls) (f : String) (args : List V) (s : St) : Except X V × St :=
  let m := (methods.lookup f).getD "?"
  match args with
  | .k n :: rest => after (act cs n m (match rest with | [y, .none] => if m = "pow" || m = "ipow" then [y] else rest | _ => rest) s) (answer m)
  | [x, .k n] | [x, .k n, .none] => after (act cs n ("r" ++ m) [x] s) (answer ("r" ++ m))
  | _ => other s
def onK {α : Type} (o : V) (s : St) (f : Nat → Except X α × St) : Except X α × St := match o with | .k n => f n | _ => other s
/-- `gone` is what happens when the last reference to an object is given back, and `call` calls a callback with a weak reference. -/
def world (cs : Array Cls) (gone : Nat → St → St) (call : Nat → V → St → Except X V × St) : World V X St where
  isWr o s := match o with | .r n => decide (n < s.wr.size) | _ => false
  ty o s := match o with | .r n => (s.wr.getD n (.ref, ⟨none, none, -1⟩)).1 | _ => .ref
  ref o s := match o with | .r n => (s.wr.getD n (.ref, ⟨none, none, -1⟩)).2 | _ => ⟨none, none, -1⟩
  putRef o x s := match o with | .r n => { s with wr := s.wr.setIfInBounds n ((s.wr.getD n (.ref, ⟨none, none, -1⟩)).1, x) } | _ => s
  newRef t x s := (.r s.wr.size, { s with wr := s.wr.push (t, x) })
  supports o _ := match o with | .k n => (cs.getD n cls0).wr | _ => false
  list o s := match o with | .k n => lookupN [] n s.lists | _ => []
  putList o l s := match o with | .k n => { s with lists := (n, l) :: s.lists.filter fun p => p.1 ≠ n } | _ => s
  zero o s := match o with | .k n => decide (n ∈ s.zero) | _ => false
  drop o s := match o with | .k n => if n ∈ s.objs ∨ n ∈ s.zero then s else gone n s | _ => s
  free _ s := s
  none := .none
  notImpl := .ni
  ofBool := .b
  tpName o s := match o with
    | .k n => (cs.getD n cls0).tp | .i _ => "int" | .none => "NoneType" | .s _ => "str"
    | .r n => match (s.wr.getD n (.ref, ⟨none, none, -1⟩)).1 with | .ref => "weakref.ReferenceType" | .proxy => "weakref.ProxyType" | .callable => "weakref.CallableProxyType" | .sub _ => "Sub"
    | _ => "?"
  fullName o _ := match o with | .k n => (cs.getD n cls0).full | .i _ => "int" | .none => "NoneType" | .s _ => "str" | _ => "?"
  addr o := match o with | .k n => 0xA000 + n | .r n => 0xB000 + n | _ => 0
  isStr o _ := match o with | .s _ => true | _ => false
  isIter o _ := match o with | .k n => (cs.getD n cls0).iter | _ => false
  callable o _ := match o with | .k n => (cs.getD n cls0).call | _ => false
  text o _ := match o with | .s t => t | _ => "?"
  hash o s := onK o s fun n => after (act cs n "hash" [] s) (let h := (cs.getD n cls0).hash; if h = -1 then -2 else h)
  name o s := onK o s fun n => match (cs.getD n cls0).nm with
    | .no => (.ok none, s)
    | .str t => after (act cs n "name" [] s) (some (.s t))
    | .int => after (act cs n "name" [] s) (some (.i 5))
    | .raises => let r := act cs n "name" [] s; (.error ⟨"Boom", "name"⟩, r.2)
  compare a b c s := match a with | .k n => after (act cs n (cmpName c) [b] s) (.res (cmpName c)) | _ => other s
  api f args s := api cs f args s
  method o m s := onK o s fun n => let m := if m = "__bytes__" then "bytes" else "reversed"; after (act cs n m [] s) (.res m)
  setAttr o a v s := onK o s fun n => act cs n (if v = none then "delattr" else "setattr") (a :: v.toList) s
  truth o s := onK o s fun n => after (act cs n "bool" [] s) (cs.getD n cls0).truth
  contains o v s := onK o s fun n => after (act cs n "contains" [v] s) (cs.getD n cls0).truth
  length o s := onK o s fun n => match act cs n "len" [] s with
    | (.ok _, s) => if (cs.getD n cls0).len < 0 then (.error ⟨"ValueError", "?"⟩, s) else (.ok (cs.getD n cls0).len, s)
    | (.error e, s) => (.error e, s)
  setItem o a v s := onK o s fun n => act cs n "setitem" [a, v] s
  delItem o a s := onK o s fun n => act cs n "delitem" [a] s
  iter o s := onK o s fun n => after (act cs n "iter" [] s) (.res "iter")
  next o s := onK o s fun n => match act cs n "next" [] s with
    | (.ok _, s) => match (cs.getD n cls0).next[s.nexts.count n]? with
      | some v => (.ok (some (.i v)), { s with nexts := n :: s.nexts })
      | none => (.ok none, s)
    | (.error e, s) => (.error e, s)
  call f r s := match f with | .cb n => call n r s | _ => other s
  unraisable e t o s := say s!"unraisable {e.cls} {match o with | some o => t.replace "%R" s!"<{shown o}>" | none => t}" s
  takeExc s := (none, s)
  putExc _ s := s
  newTuple _ s := (.ok (), s)
  file := "Objects/weakrefobject.c"

theorem kinds_same {W : World V X St} {s s' : St} (h : ∀ r, W.isWr r s = true → W.isWr r s' = true ∧ W.ty r s' = W.ty r s) (z : ∀ r, W.zero r s' = W.zero r s) (p : ∀ o, W.supports o s' = W.supports o s) : Kinds W s s' := ⟨h, z, p⟩
/-- The hypothesis of the laws of Deep holds for this world, whatever happens when an object goes and whatever the callbacks do. -/
theorem sane (cs : Array Cls) (gone : Nat → St → St) (call : Nat → V → St → Except X V × St) : Sane (world cs gone call) where
  putRef r x s i := by
    cases r with
    | r n =>
      have h : n < s.wr.size := of_decide_eq_true i
      refine ⟨⟨fun q j => ?_, fun _ => rfl, fun _ => rfl⟩, ?_, fun q ne => ?_, fun _ => rfl⟩
      · cases q with
        | r m =>
          have hm : m < s.wr.size := of_decide_eq_true j
          refine ⟨by simpa [world] using hm, ?_⟩
          by_cases e : m = n
          · subst e; simp [world, Array.getD, hm]
          · simp [world, Array.getD, hm, Array.getElem_setIfInBounds, Ne.symm e]
        | _ => cases j
      · simp [world, Array.getD, h]
      · cases q with
        | r m =>
          have e : n ≠ m := fun e => ne (by rw [e])
          by_cases hm : m < s.wr.size
          · simp [world, Array.getD, hm, Array.getElem_setIfInBounds, e]
          · simp [world, Array.getD, hm]
        | _ => rfl
    | _ => cases i
  putList o l s i := by
    cases o with
    | k n =>
      refine ⟨⟨fun q j => ⟨j, rfl⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, by simp [world, lookupN], fun p ne => ?_⟩
      cases p with
      | k m =>
        have e : m ≠ n := fun e => ne (by rw [e])
        have e' : (m == n) = false := by simpa using e
        show ((((n, l) :: s.lists.filter fun p => p.1 ≠ n).lookup m).getD []) = ((s.lists.lookup m).getD [])
        rw [List.lookup_cons, e']
        refine congrArg (fun x => Option.getD x []) ?_
        show List.lookup m (s.lists.filter fun p => p.1 ≠ n) = List.lookup m s.lists
        induction s.lists with
        | nil => rfl
        | cons p t ih =>
          by_cases h : p.1 = n
          · have h2 : (m == p.1) = false := by rw [h]; exact e'
            rw [List.filter_cons, if_neg (by simpa using h), ih]; obtain ⟨p1, p2⟩ := p; rw [List.lookup_cons, h2]
          · rw [List.filter_cons, if_pos (by simpa using h)]; obtain ⟨p1, p2⟩ := p; rw [List.lookup_cons, List.lookup_cons, ih]
      | _ => rfl
    | _ => cases i
  newRef t x s := by
    refine ⟨⟨fun q j => ?_, fun _ => rfl, fun _ => rfl⟩, by simp [world], by simp [world], by simp [world, Array.getD], by simp [world, Array.getD], fun q j => ?_, fun _ => rfl⟩
    all_goals
      cases q with
      | r m =>
        have hm : m < s.wr.size := of_decide_eq_true j
        have h2 : m < s.wr.size + 1 := Nat.lt_succ_of_lt hm
        simp [world, Array.getD, hm, h2, Array.getElem_push]
      | _ => first | cases j | rfl
  takeExc s := ⟨⟨fun _ j => ⟨j, rfl⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  newTuple n s := ⟨s, rfl, ⟨fun _ j => ⟨j, rfl⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
/-- An object without a weak reference: the first call of ref() begins here, and `fresh` and `leaves` give a Chain again. -/
theorem start (cs : Array Cls) (gone : Nat → St → St) (call : Nat → V → St → Except X V × St) (o : V) (s : St) (h : (world cs gone call).list o s = []) : Chain (world cs gone call) o [] [] [] s :=
  ⟨h, fun r m => (by rw [h] at m; cases m), by rw [h]; exact List.nodup_nil, .inl rfl, .inl rfl, nofun⟩
end PyLean.CoreLibs.Wkr.Real
