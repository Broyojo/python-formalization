import PyLean.TextLibs.Ut.MockWrong
import PyLean.TextLibs.Ut.Kall

/-! The laws of _Call, _CallList, _calls_repr and ANY (Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def klNs : List String := ["self._mock_name", "self._mock_parent", "self._mock_from_kall"]
def klS (name : V) (parent : V := .none) (kall : V := .bool true) : S := have_ [("self._mock_name", name), ("self._mock_parent", parent), ("self._mock_from_kall", kall)]

/-! ### Making -/
def KallNewL (p : NewArgs → M V) : Prop := Obeys KallNewAt p
theorem kallNew_law : KallNewL kallNew := obeys fun _ _ _ _ => kallNew_iff
theorem kallNew_wrong {p} (a w) (d : look klNs (p a w ab) ≠ look klNs (kallNew a w ab)) : ¬KallNewL p := not_obeys (At := KallNewAt) (fun _ _ _ _ => kallNew_iff) klNs a w ab d
def newA (v : V) (n t : Option V := none) : NewArgs := { c := cls "_Call", value := some v, name := n, two := t }
/-- Another default of name -/
theorem kallNew_wrong1 : ¬KallNewL (fun a => kallNew { a with name := some (dflt a.name .none) }) := kallNew_wrong (newA .nil) w0 (by decide +kernel)
/-- two is dropped. -/
theorem kallNew_wrong2 : ¬KallNewL (fun a => kallNew { a with two := none }) := kallNew_wrong (newA .nil none (some (.bool true))) w0 (by decide +kernel)
/-- (name, kwargs) is taken for (name, args). -/
theorem kallNew_wrong3 : ¬KallNewL (fun a => match a.value with
    | some (.cons f (.cons g .nil)) => (do if (← askM "isinstance" f (cls "str")) = true then return V.list [a.c, V.list [f, g, .dict .nil]] else kallNew a)
    | _ => kallNew a) := kallNew_wrong (newA (V.list [st "n", .dict .nil])) (tell [yes, no]) (by decide +kernel)
/-- A text is a name, and not taken apart. -/
theorem kallNew_wrong4 : ¬KallNewL (fun a => match a.value with | some (.str t) => return V.list [a.c, V.list [.str t, .nil, .dict .nil]] | _ => kallNew a) := kallNew_wrong (newA (st "abcd")) w0 (by decide +kernel)
/-- More than three members are an error. -/
theorem kallNew_wrong5 : ¬KallNewL (fun a => match itemsU (dflt a.value .nil) with | some (_ :: _ :: _ :: _ :: _) => raise (valueX (cs "too many values")) | _ => kallNew a) := kallNew_wrong (newA (V.list [.none, .none, .none, .none])) w0 (by decide +kernel)
/-- `_Call(from_kall=False)` is the empty tuple. -/
theorem kallNew_wrong6 : ¬KallNewL (fun a => if a.kall = some (.bool false) then return V.list [a.c, .nil] else kallNew a) := kallNew_wrong { c := cls "_Call", kall := some (.bool false) } w0 (by decide +kernel)
/-- With a parent the tuple has two members. -/
theorem kallNew_wrong7 : ¬KallNewL (fun a => kallNew { a with two := if dflt a.parent .none = .none then a.two else some (.bool true) }) := kallNew_wrong { c := cls "_Call", parent := some (.obj 1) } w0 (by decide +kernel)
def KallInitL (p : KallInitArgs → M V) : Prop := Obeys KallInitAt p
theorem kallInit_law : KallInitL kallInit := obeys fun _ _ _ _ => kallInit_iff
theorem kallInit_wrong {p} (a) (d : look klNs (p a w0 ab) ≠ look klNs (kallInit a w0 ab)) : ¬KallInitL p := not_obeys (At := KallInitAt) (fun _ _ _ _ => kallInit_iff) klNs a w0 ab d
/-- The default of name in __new__ -/
theorem kallInit_wrong1 : ¬KallInitL (fun a => kallInit { a with name := some (dflt a.name (st "")) }) := kallInit_wrong {} (by decide +kernel)
theorem kallInit_wrong2 : ¬KallInitL (fun a => kallInit { a with kall := some (dflt a.kall (.bool false)) }) := kallInit_wrong {} (by decide +kernel)
theorem kallInit_wrong3 : ¬KallInitL (fun a => kallInit { a with parent := none }) := kallInit_wrong { parent := some (.obj 1) } (by decide +kernel)
/-- Without a name it is the one in value. -/
theorem kallInit_wrong4 : ¬KallInitL (fun a => kallInit { a with name := match a.name, a.value with | none, some (.cons n (.cons _ (.cons _ .nil))) => some n | n, _ => n }) := kallInit_wrong { value := some (V.list [st "f", .nil, .dict .nil]) } (by decide +kernel)
/-- two says what _mock_from_kall is. -/
theorem kallInit_wrong5 : ¬KallInitL (fun a => kallInit { a with kall := some (dflt a.kall (dflt a.two (.bool true))) }) := kallInit_wrong { two := some (.bool false) } (by decide +kernel)

/-! ### Comparing -/
def KallEqL (p : EqArgs → M V) : Prop := Obeys KallEqAt p
theorem kallEq_law : KallEqL kallEq := obeys fun _ _ _ _ => kallEq_iff
theorem kallEq_wrong {p} (a w s) (d : look klNs (p a w s) ≠ look klNs (kallEq a w s)) : ¬KallEqL p := not_obeys (At := KallEqAt) (fun _ _ _ _ => kallEq_iff) klNs a w s d
/-- False for what has no length -/
theorem kallEq_wrong1 : ¬KallEqL (fun a => do let r ← kallEq a; if r = cls "NotImplemented" then return .bool false else return r) := kallEq_wrong ([.nil, .dict .nil], .none, .none) w0 (klS .none) (by decide +kernel)
/-- A call without a name is not equal to one with a name. -/
theorem kallEq_wrong2 : ¬KallEqL (fun a => match a.1, itemsU a.2.1 with
    | [.str [], _, _], some [.str (_ :: _), _, _] => (do let _ ← parentsDiffer a.2.2; return .bool false)
    | _, _ => kallEq a) := kallEq_wrong ([st "", .nil, .dict .nil], V.list [st "f", .nil, .dict .nil], .none) w0 (klS .none) (by decide +kernel)
/-- The parents are not looked at. -/
theorem kallEq_wrong3 : ¬KallEqL (fun a => fun w s => let r := kallEq (a.1, a.2.1, .none) w (s.put [(cs "self._mock_parent", .none)]); (r.1, { r.2 with attrs := s.attrs })) :=
  kallEq_wrong ([st "f", .nil, .dict .nil], V.list [st "f", .nil, .dict .nil], .int 2) w0 (klS (st "f") (.int 1)) (by decide +kernel)
/-- The side of self is asked first, so ANY in the other gets no question. -/
theorem kallEq_wrong4 : ¬KallEqL (fun a => altered (renamed "==" fun c => { c with args := c.args.reverse }) (kallEq a)) := kallEq_wrong ([.obj 1, .dict .nil], V.list [.obj 2, .dict .nil], .none) (tell [no, yes]) (klS .none) (by decide +kernel)
/-- kwargs are not compared. -/
theorem kallEq_wrong5 : ¬KallEqL (fun a => match a.1, itemsU a.2.1 with
    | [p, _], some [_, p', _] => (do let _ ← parentsDiffer a.2.2; return .bool (← memberEq p' p))
    | _, _ => kallEq a) := kallEq_wrong ([.nil, .int 1], V.list [st "", .nil, .int 2], .none) w0 (klS .none) (by decide +kernel)
/-- More than three members: an exception -/
theorem kallEq_wrong6 : ¬KallEqL (fun a => match itemsU a.2.1 with | some (_ :: _ :: _ :: _ :: _) => raise (unpack3X 4) | _ => kallEq a) := kallEq_wrong ([.nil, .dict .nil], V.list [.none, .none, .none, .none], .none) w0 (klS .none) (by decide +kernel)

/-! ### Calling and naming -/
def KallCallL (p : List V × Names → M V) : Prop := Obeys KallCallAt p
theorem kallCall_law : KallCallL fun a => kallCall a.1 a.2 := obeys fun _ _ _ _ => kallCall_iff
def klA : List V × Names := ([.int 1], [(cs "k", .int 2)])
theorem kallCall_wrong {p} (w s) (d : look klNs (p klA w s) ≠ look klNs (kallCall klA.1 klA.2 w s)) : ¬KallCallL p := not_obeys (f := fun a : List V × Names => kallCall a.1 a.2) (fun _ _ _ _ => kallCall_iff) klNs klA w s d
theorem kallCall_wrong1 : ¬KallCallL (fun a => kallCall a.1 []) := kallCall_wrong w0 (klS .none) (by decide +kernel)
/-- The parent is dropped. -/
theorem kallCall_wrong2 : ¬KallCallL (fun a => altered (renamed "_Call" fun c => { c with kw := c.kw.take 1 }) (kallCall a.1 a.2)) := kallCall_wrong w0 (klS (st "f")) (by decide +kernel)
/-- The name of the new object is that of self. -/
theorem kallCall_wrong3 : ¬KallCallL (fun a => altered (renamed "_Call" fun c => { c with kw := (cs "name", st "f") :: c.kw.drop 1 }) (kallCall a.1 a.2)) := kallCall_wrong w0 (klS (st "f")) (by decide +kernel)
/-- The empty name counts as none. -/
theorem kallCall_wrong4 : ¬KallCallL (fun a => do if (← lackM "self._mock_name").tru = false then call "_Call" [V.list [st "", V.list a.1, dictV a.2]] [(cs "name", st "()")] else kallCall a.1 a.2) := kallCall_wrong w0 (klS (st "")) (by decide +kernel)
def KallAttrL (p : V → M V) : Prop := Obeys KallAttrAt p
theorem kallAttr_law : KallAttrL kallAttr := obeys fun _ _ _ _ => kallAttr_iff
theorem kallAttr_wrong {p} (s) (d : look klNs (p (st "a") w0 s) ≠ look klNs (kallAttr (st "a") w0 s)) : ¬KallAttrL p := not_obeys (At := KallAttrAt) (fun _ _ _ _ => kallAttr_iff) klNs (st "a") w0 s d
/-- The new object stands for a call. -/
theorem kallAttr_wrong1 : ¬KallAttrL (fun a => altered (renamed "_Call" fun c => { c with kw := c.kw.filter fun x => x.1 ≠ cs "from_kall" }) (kallAttr a)) := kallAttr_wrong (klS .none) (by decide +kernel)
theorem kallAttr_wrong2 : ¬KallAttrL (fun a => call "_Call" [] [(cs "name", a), (cs "from_kall", .bool false)]) := kallAttr_wrong (klS (st "f")) (by decide +kernel)
/-- The first name has a parent too. -/
theorem kallAttr_wrong3 : ¬KallAttrL (fun a => altered (renamed "_Call" fun c => { c with kw := [(cs "name", a), (cs "parent", me), (cs "from_kall", .bool false)] }) (kallAttr a)) := kallAttr_wrong (klS .none) (by decide +kernel)
def KallGetL (p : T → M V) : Prop := Obeys KallGetAt p
theorem kallGet_law : KallGetL kallGet := obeys fun _ _ _ _ => kallGet_iff
theorem kallGet_wrong {p} (a) (d : look klNs (p a w0 ab) ≠ look klNs (kallGet a w0 ab)) : ¬KallGetL p := not_obeys (At := KallGetAt) (fun _ _ _ _ => kallGet_iff) klNs a w0 ab d
/-- count and index are the methods of tuple. -/
theorem kallGet_wrong1 : ¬KallGetL (fun a => if a = cs "count" ∨ a = cs "index" then call "tuple.__getattribute__" [me, .str a] else kallGet a) := kallGet_wrong (cs "count") (by decide +kernel)
/-- All dunder names are refused. -/
theorem kallGet_wrong2 : ¬KallGetL (fun a => if isMagicT a = true then raise (builtinX "AttributeError" []) else kallGet a) := kallGet_wrong (cs "__class__") (by decide +kernel)
theorem kallGet_wrong3 : ¬KallGetL (fun a => tryX (kallGet a) ["AttributeError"] fun _ => raise (noField (cs "_Call") "count")) := kallGet_wrong (cs "count") (by decide +kernel)

/-! ### args, kwargs, the text and the list -/
def KallArgsL (p : List V → M V) : Prop := Obeys KallArgsAt p
theorem kallArgs_law : KallArgsL kallArgs := obeys fun _ _ _ _ => kallArgs_iff
theorem kallArgs_wrong {p} (l) (d : look klNs (p l w0 ab) ≠ look klNs (kallArgs l w0 ab)) : ¬KallArgsL p := not_obeys (At := KallArgsAt) (fun _ _ _ _ => kallArgs_iff) klNs l w0 ab d
theorem kallArgs_wrong1 : ¬KallArgsL (fun l => return V.list (l.drop 1)) := kallArgs_wrong [.nil, .dict .nil] (by decide +kernel)
theorem kallArgs_wrong2 : ¬KallArgsL (fun l => return V.list (l.take 2)) := kallArgs_wrong [st "f", .nil, .dict .nil] (by decide +kernel)
/-- The last two members, however many there are -/
theorem kallArgs_wrong3 : ¬KallArgsL (fun l => return V.list (l.drop (l.length - 2))) := kallArgs_wrong [.none, .none, .none, .none] (by decide +kernel)
def ArgsOfL (p : M V) : Prop := Obeys (fun _ : Unit => ArgsOfAt) fun _ => p
def KwargsOfL (p : M V) : Prop := Obeys (fun _ : Unit => KwargsOfAt) fun _ => p
theorem argsOf_law : ArgsOfL argsOf := obeys fun _ _ _ _ => argsOf_iff
theorem kwargsOf_law : KwargsOfL kwargsOf := obeys fun _ _ _ _ => kwargsOf_iff
theorem argsOf_wrong {p} (w) (d : look klNs (p w ab) ≠ look klNs (argsOf w ab)) : ¬ArgsOfL p := not_obeys (At := fun _ : Unit => ArgsOfAt) (f := fun _ => argsOf) (fun _ _ _ _ => argsOf_iff) klNs () w ab d
theorem kwargsOf_wrong {p} (w) (d : look klNs (p w ab) ≠ look klNs (kwargsOf w ab)) : ¬KwargsOfL p := not_obeys (At := fun _ : Unit => KwargsOfAt) (f := fun _ => kwargsOf) (fun _ _ _ _ => kwargsOf_iff) klNs () w ab d
def klTwoW : World := tell [.ok (V.list [.obj 5, .obj 6])]
theorem argsOf_wrong1 : ¬ArgsOfL kwargsOf := argsOf_wrong klTwoW (by decide +kernel)
theorem argsOf_wrong2 : ¬ArgsOfL (call "self._get_call_arguments") := argsOf_wrong klTwoW (by decide +kernel)
theorem argsOf_wrong3 : ¬ArgsOfL (quiet argsOf) := argsOf_wrong (tell [.error RT]) (by decide +kernel)
theorem kwargsOf_wrong1 : ¬KwargsOfL argsOf := kwargsOf_wrong klTwoW (by decide +kernel)
theorem kwargsOf_wrong2 : ¬KwargsOfL (call "self._get_call_arguments") := kwargsOf_wrong klTwoW (by decide +kernel)
theorem kwargsOf_wrong3 : ¬KwargsOfL (quiet kwargsOf) := kwargsOf_wrong (tell [.error RT]) (by decide +kernel)
def KallTextL (p : List V → M V) : Prop := Obeys KallTextAt p
theorem kallText_law : KallTextL kallText := obeys fun _ _ _ _ => kallText_iff
theorem kallText_wrong {p} (l s) (d : look klNs (p l w0 s) ≠ look klNs (kallText l w0 s)) : ¬KallTextL p := not_obeys (At := KallTextAt) (fun _ _ _ _ => kallText_iff) klNs l w0 s d
/-- `call.` before each name: 'call.().x' -/
theorem kallText_wrong1 : ¬KallTextL (fun l => match l with
    | [.str (c :: t), a, k] => (do if (← truthM (← lackM "self._mock_from_kall")) = true then call "_format_call_signature" [.str (cs "call." ++ (c :: t)), a, k] else kallText l)
    | l => kallText l) := kallText_wrong [st "().x", .nil, .dict .nil] (klS (st "().x")) (by decide +kernel)
/-- What is no call is written with its arguments too. -/
theorem kallText_wrong2 : ¬KallTextL (fun l => fun w s => kallText l w (s.put [(cs "self._mock_from_kall", .bool true)])) := kallText_wrong [st "", .nil, .dict .nil] (klS (st "a.b") .none (.bool false)) (by decide +kernel)
/-- Without `call.` for what is a call -/
theorem kallText_wrong3 : ¬KallTextL (fun l => match l with
    | [.str (c :: t), a, k] => (do if (← truthM (← lackM "self._mock_from_kall")) = true then call "_format_call_signature" [.str (c :: t), a, k] else kallText l)
    | l => kallText l) := kallText_wrong [st "f", .nil, .dict .nil] (klS (st "f")) (by decide +kernel)
/-- 'None' for the object call itself -/
theorem kallText_wrong4 : ¬KallTextL (fun l => do if (← lackM "self._mock_name") = .none then return st "None" else kallText l) := kallText_wrong [st "", .nil, .dict .nil] (klS .none .none (.bool false)) (by decide +kernel)
def CallListL (thing : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom ListStepAt (thing, []) p
theorem callList_law : ∀ thing, CallListL thing fun n => loopM listStep n (thing, []) := fun _ => loop_from listStep_iff _
theorem callList_wrong {thing} {p : Nat → World → S → Option (R V)} (n w) (d : (seen klNs (p n w ab)).isSome = true ∧ (seen klNs (loopM listStep n (thing, []) w ab)).isSome = true ∧ seen klNs (p n w ab) ≠ seen klNs (loopM listStep n (thing, []) w ab)) : ¬CallListL thing p :=
  loop_wrong (p := fun n _ => p n) listStep_iff klNs n (thing, []) w ab d
/-- One object, a call, without a parent -/
def oneW : World := tell [yes, ok]
/-- The order of the parents: the last call comes first. -/
theorem callList_wrong1 : ¬CallListL (.obj 1) (always (do
    for x in [V.obj 1, .obj 2] do let _ ← readA x "_mock_from_kall"; let _ ← readA x "_mock_parent"
    call "_CallList" [listV [.obj 1, .obj 2]])) := callList_wrong 9 (tell [yes, o 2, yes, ok]) (by decide +kernel)
/-- Only the call itself -/
theorem callList_wrong2 : ¬CallListL (.obj 1) (always (call "_CallList" [listV [.obj 1]])) := callList_wrong 9 oneW (by decide +kernel)
/-- What is no call is in the list too. -/
theorem callList_wrong3 : ¬CallListL (.obj 1) (always (do let _ ← readA (.obj 1) "_mock_from_kall"; let _ ← readA (.obj 1) "_mock_parent"; call "_CallList" [listV [.obj 1]])) := callList_wrong 9 (tell [no, ok]) (by decide +kernel)
/-- A plain list -/
theorem callList_wrong4 : ¬CallListL (.obj 1) (always (do let _ ← readA (.obj 1) "_mock_from_kall"; let _ ← readA (.obj 1) "_mock_parent"; return listV [.obj 1])) := callList_wrong 9 oneW (by decide +kernel)

/-! ### _CallList, _calls_repr, ANY -/
def ListHasL (p : List V × V → M V) : Prop := Obeys ListHasAt p
theorem listHas_law : ListHasL listHas := obeys fun _ _ _ _ => listHas_iff
def hasA : List V × V := ([.int 1, .int 2, .int 3], listV [.int 2, .int 3])
theorem listHas_wrong {p} (a w) (d : look klNs (p a w ab) ≠ look klNs (listHas a w ab)) : ¬ListHasL p := not_obeys (At := ListHasAt) (fun _ _ _ _ => listHas_iff) klNs a w ab d
/-- As for a list: is it a member? -/
theorem listHas_wrong1 : ¬ListHasL (fun a => call "list.__contains__" [me, a.2]) := listHas_wrong hasA (tell [yes, no, yes]) (by decide +kernel)
/-- The last place is left out: range(0, len_self - len_value). -/
theorem listHas_wrong2 : ¬ListHasL (fun a => do if (← askM "isinstance" a.2 (cls "list")) = true then (do let n ← lenM a.2; anySub a.1 a.2 n.toNat (List.range (a.1.length - n.toNat))) else call "list.__contains__" [me, a.2]) := listHas_wrong hasA (tell [yes, no, yes]) (by decide +kernel)
/-- Each member may stand anywhere, not one behind the other. -/
theorem listHas_wrong3 : ¬ListHasL (fun a => do if (← askM "isinstance" a.2 (cls "list")) = true then return .bool ((membersOf (inner a.2)).all fun v => a.1.contains v) else call "list.__contains__" [me, a.2]) := listHas_wrong ([.int 1, .int 2], listV [.int 2, .int 1]) (tell [yes, no]) (by decide +kernel)
/-- The empty list is in no list. -/
theorem listHas_wrong4 : ¬ListHasL (fun a => do if a.2 = listV [] then (do let _ ← askM "isinstance" a.2 (cls "list"); return .bool false) else listHas a) := listHas_wrong ([], listV []) (tell [yes, yes]) (by decide +kernel)
def ListTextL (p : List V → M V) : Prop := Obeys ListTextAt p
theorem listText_law : ListTextL listText := obeys fun _ _ _ _ => listText_iff
theorem listText_wrong {p} (w) (d : look klNs (p [.int 1] w ab) ≠ look klNs (listText [.int 1] w ab)) : ¬ListTextL p := not_obeys (At := ListTextAt) (fun _ _ _ _ => listText_iff) klNs [.int 1] w ab d
/-- Without list(): pformat asks for the text of self again. -/
theorem listText_wrong1 : ¬ListTextL (fun _ => call "pprint.pformat" [me]) := listText_wrong w0 (by decide +kernel)
theorem listText_wrong2 : ¬ListTextL (fun l => call "repr" [listV l]) := listText_wrong w0 (by decide +kernel)
theorem listText_wrong3 : ¬ListTextL (fun l => quiet (listText l)) := listText_wrong (tell [.error RT]) (by decide +kernel)
def CallsReprL (p : V → M V) : Prop := Obeys CallsReprAt p
theorem callsRepr_law : CallsReprL callsRepr := obeys fun _ _ _ _ => callsRepr_iff
theorem callsRepr_wrong {p} (w) (d : look klNs (p (.obj 1) w ab) ≠ look klNs (callsRepr (.obj 1) w ab)) : ¬CallsReprL p := not_obeys (At := CallsReprAt) (fun _ _ _ _ => callsRepr_iff) klNs (.obj 1) w ab d
def klReprW : World := tell [yes, o 2, .ok (st "[call()]")]
theorem callsRepr_wrong1 : ¬CallsReprL (fun a => do let t ← shown (← call "safe_repr" [← readA a "mock_calls"]); return .str (cs "\nCalls: " ++ (t ++ cs "."))) := callsRepr_wrong (tell [no, ok]) (by decide +kernel)
theorem callsRepr_wrong2 : ¬CallsReprL (fun a => do if (← truthM (← readA a "mock_calls")) = true then (do let t ← shown (← call "safe_repr" [← readA a "mock_calls"]); return .str (cs "\nCalls: " ++ t)) else return st "") := callsRepr_wrong klReprW (by decide +kernel)
theorem callsRepr_wrong3 : ¬CallsReprL (fun a => altered (renamed "getattr" fun c => { c with args := [a, st "call_args_list"] }) (callsRepr a)) := callsRepr_wrong klReprW (by decide +kernel)
/-- ANY: equal to all, and never unequal, without a look at the other -/
def AnyL (p q : V → M V) (r : M V) : Prop := (∀ v, GivesL (.bool true) (p v)) ∧ (∀ v, GivesL (.bool false) (q v)) ∧ GivesL (st "<ANY>") r
theorem anyObj_law : AnyL anyEq anyNe anyText := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem gives_wrong {v : V} {p : M V} (d : look klNs (p w0 ab) ≠ look klNs ((.ok v, ab) : R V)) : ¬GivesL v p := fun h => d (by rw [h w0 ab])
theorem anyObj_wrong1 : ¬AnyL (fun v => return .bool (decide (v ≠ .none))) anyNe anyText := fun h => gives_wrong (by decide +kernel) (h.1 .none)
theorem anyObj_wrong2 : ¬AnyL (fun v => call "==" [cls "ANY", v]) anyNe anyText := fun h => gives_wrong (by decide +kernel) (h.1 .none)
theorem anyObj_wrong3 : ¬AnyL (fun _ => return cls "NotImplemented") anyNe anyText := fun h => gives_wrong (by decide +kernel) (h.1 .none)
theorem anyObj_wrong4 : ¬AnyL anyEq (fun _ => return .bool true) anyText := fun h => gives_wrong (by decide +kernel) (h.2.1 .none)
theorem anyObj_wrong5 : ¬AnyL anyEq (fun v => return .bool (decide (v = .none))) anyText := fun h => gives_wrong (by decide +kernel) (h.2.1 .none)
theorem anyObj_wrong6 : ¬AnyL anyEq (fun v => call "!=" [cls "ANY", v]) anyText := fun h => gives_wrong (by decide +kernel) (h.2.1 .none)
theorem anyObj_wrong7 : ¬AnyL anyEq anyNe (return st "ANY") := fun h => gives_wrong (by decide +kernel) h.2.2
theorem anyObj_wrong8 : ¬AnyL anyEq anyNe (call "object.__repr__" [cls "ANY"]) := fun h => gives_wrong (by decide +kernel) h.2.2
theorem anyObj_wrong9 : ¬AnyL anyEq anyNe (return st "sentinel.ANY") := fun h => gives_wrong (by decide +kernel) h.2.2

/-! ### What the entries say -/
def KallMadeHere : Prop := KallNewL kallNew ∧ KallInitL kallInit ∧ (KallCallL fun a => kallCall a.1 a.2) ∧ KallAttrL kallAttr ∧ KallGetL kallGet
theorem kallMadeHere : KallMadeHere := ⟨kallNew_law, kallInit_law, kallCall_law, kallAttr_law, kallGet_law⟩
def KallEqHere : Prop := KallEqL kallEq
theorem kallEqHere : KallEqHere := kallEq_law
def KallReadHere : Prop := KallArgsL kallArgs ∧ ArgsOfL argsOf ∧ KwargsOfL kwargsOf ∧ KallTextL kallText ∧ ∀ thing, CallListL thing fun n => loopM listStep n (thing, [])
theorem kallReadHere : KallReadHere := ⟨kallArgs_law, argsOf_law, kwargsOf_law, kallText_law, callList_law⟩
def KallListsHere : Prop := ListHasL listHas ∧ ListTextL listText ∧ CallsReprL callsRepr ∧ AnyL anyEq anyNe anyText
theorem kallListsHere : KallListsHere := ⟨listHas_law, listText_law, callsRepr_law, anyObj_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
