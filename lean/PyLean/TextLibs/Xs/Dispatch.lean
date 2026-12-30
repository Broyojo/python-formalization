import PyLean.TextLibs.Xs.Base

/-! Lib/xmlrpc/server.py: resolve_dotted_attribute, list_public_methods and SimpleXMLRPCDispatcher (:124-422), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### resolve_dotted_attribute (:124-146) -/
/-- `v.startswith('_')` -/
def under (v : V) : M V := match textOf v with
  | some t => return .bool (decide (t.head? = some 95))
  | none => if (rawOf v).isSome = true then raise (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else method "startswith" v [st "_"]
instance (t : T) : Decidable (∃ r, t = 95 :: r) := decidable_of_iff (t.head? = some 95) (by cases t with | nil => simp | cons c r => simp)
def UnderAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → y = (.ok (.bool (decide (∃ r, t = 95 :: r))), s)) ∧ (textOf v = none →
  ((rawOf v).isSome = true → y = (.error (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawOf v).isSome = true → Method "startswith" v [st "_"] [] w s y))
theorem under_iff {v w s y} : UnderAt v w s y ↔ y = under v w s := by
  refine (optR_iff (p := fun t => (.ok (.bool (decide (t.head? = some 95))), s)) (fun t => ?_) (if_iff Iff.rfl method_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
  · refine iff_of_eq (congrArg (fun b => y = (.ok (.bool b), s)) (decide_eq_decide.2 ?_))
    cases t with | nil => simp | cons c r => simp
  · unfold under; cases textOf v with | some t => rfl | none => dsimp only; rw [ite_run]; rfl
/-- `attr.split('.')` -/
def splitDot (v : V) : M V := match textOf v with
  | some t => return V.list ((Dt.splitC 46 t).map .str)
  | none => if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else method "split" v [st "."]
def SplitDot (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → ∀ l, Dt.Parts 46 t l → y = (.ok (V.list (l.map .str)), s)) ∧ (textOf v = none →
  ((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true → Method "split" v [st "."] [] w s y))
theorem splitDot_iff {v w s y} : SplitDot v w s y ↔ y = splitDot v w s := by
  refine (optR_iff (p := fun t => (.ok (V.list ((Dt.splitC 46 t).map .str)), s)) (fun t => ⟨fun q => q _ (Dt.parts_iff.2 rfl), fun q l h => by rw [Dt.parts_iff.1 h]; exact q⟩) (if_iff Iff.rfl method_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold splitDot; cases textOf v with | some t => rfl | none => dsimp only; rw [ite_run]; rfl
def privateX (t : T) : X := builtinX "AttributeError" [] (cs "attempt to access private attribute \"" ++ (t ++ cs "\""))
def oneStep (i obj : V) : M V := do ifV (← under i) (do raise (privateX (← Dt.pctM strM i))) (call "getattr" [obj, i])
def OneStep (w : World) (i obj : V) (s : S) (y : R V) : Prop := Got (UnderAt i w s) y fun u s => IfV u w s y (fun s => Dt.PctAt (fun v K => Str v w s y K) i s y fun t s => y = (.error (privateX t), s)) fun s => y = w.ask "getattr" [obj, i] s
theorem oneStep_iff {w i o s y} : OneStep w i o s y ↔ y = oneStep i o w s := by
  unfold oneStep; rw [bind_run]
  exact got_iff (fun _ => under_iff) fun _ _ => ifV_iff (fun s => by rw [bind_run]; exact Dt.pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- The loop over the one name `[attr]` is one step. -/
def resolve (n : Nat) (obj attr allow : V) : M V := do ifV allow (do forA (← splitDot attr) oneStep n obj) (oneStep attr obj)
/-- With a true allow_dotted_names the parts of attr between the dots are looked up one after another, each in what the last one gave; else attr as one name. A name that begins with '_' is an AttributeError, before it is looked up and after the parts before it were. -/
def ResolveAt (n : Nat) (obj attr allow : V) (w : World) (s : S) (y : R V) : Prop := IfV allow w s y (fun s => Got (SplitDot attr w s) y fun l s => ForA l (OneStep w) n obj w s y) fun s => OneStep w attr obj s y
theorem resolve_iff {n o a d w s y} : ResolveAt n o a d w s y ↔ y = resolve n o a d w s :=
  ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => splitDot_iff) fun _ _ => forA_iff fun _ _ _ _ => oneStep_iff) fun _ => oneStep_iff
theorem resolve_le {n o a d} : Le (resolve n o a d) (resolve (n + 1) o a d) := le_ifV (le_bind (le_refl _) fun _ => forA_le fun _ _ => le_refl _) (le_refl _)

/-! ### list_public_methods (:148-154) -/
/-- `callable(v)`: a value that is known is not; an object is asked. -/
def canCall (v : V) : M Bool := if known v = true then return false else do return (← call "callable" [v]).truth
def CanCall (v : V) (w : World) (s : S) (y : R Bool) : Prop := (known v = true → y = (.ok false, s)) ∧ (¬known v = true → On (w.ask "callable" [v] s) y fun b s => y = (.ok b.truth, s))
theorem canCall_iff {v w s y} : CanCall v w s y ↔ y = canCall v w s := by unfold canCall; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)
def keepIf (obj member : V) (l : List V) : M (List V) := do ifV (← under member) (return l) (do if (← canCall (← call "getattr" [obj, member])) = true then return l ++ [member] else return l)
def KeepIf (obj : V) (w : World) (member : V) (l : List V) (s : S) (y : R (List V)) : Prop := Got (UnderAt member w s) y fun u s => IfV u w s y (fun s => y = (.ok l, s)) fun s =>
  On (w.ask "getattr" [obj, member] s) y fun a s => Got (CanCall a w s) y fun b s => (b = true → y = (.ok (l ++ [member]), s)) ∧ (¬b = true → y = (.ok l, s))
theorem keepIf_iff {o m l w s y} : KeepIf o w m l s y ↔ y = keepIf o m l w s := by
  unfold keepIf; rw [bind_run]
  exact got_iff (fun _ => under_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => canCall_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def publicOf (obj : V) : M (List V) := do match listOf (← call "dir" [obj]) with | some l => overA (keepIf obj) l [] | none => raise badShape
/-- The members of dir(obj) in their order that do not begin with '_' and whose value can be called; a name with '_' is not looked up. dir gives a list. -/
def PublicOf (obj : V) (w : World) (s : S) (y : R (List V)) : Prop := On (w.ask "dir" [obj] s) y fun d s => (∀ l, listOf d = some l → OverA (KeepIf obj w) y l [] s) ∧ (listOf d = none → y = (.error badShape, s))
theorem publicOf_iff {o w s y} : PublicOf o w s y ↔ y = publicOf o w s := by
  unfold publicOf; rw [bind_run]
  exact on_iff fun d s => (optR_iff (p := fun l => overA (keepIf o) l [] w s) (q := (.error badShape, s)) (fun l => overA_iff (Body := KeepIf o w) (body := keepIf o) (fun _ _ _ _ => keepIf_iff) l _ _) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by cases listOf d <;> rfl)))
def listPublic (obj : V) : M V := do return V.list (← publicOf obj)
def ListPublicAt (obj : V) (w : World) (s : S) (y : R V) : Prop := Got (PublicOf obj w s) y fun l s => y = (.ok (V.list l), s)
theorem listPublic_iff {o w s y} : ListPublicAt o w s y ↔ y = listPublic o w s := by unfold listPublic; rw [bind_run]; exact got_iff (fun _ => publicOf_iff) fun _ _ => Iff.rfl

/-! ### __init__ and the registering (:165-242) -/
abbrev sd (n : String) : M V := ownA n "SimpleXMLRPCDispatcher"
abbrev Sd {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s n "SimpleXMLRPCDispatcher" y K
def dispInit (allow_none encoding use_builtin_types : V) : M V := do
  puts [(cs "self.funcs", dictV []), (cs "the dict self.funcs", cls "a new dict"), (cs "self.instance", .none), (cs "self.allow_none", allow_none)]
  let e ← ifV encoding (return encoding) (return st "utf-8")
  let _ ← putA "self.encoding" e
  putA "self.use_builtin_types" use_builtin_types
/-- No function, in a new dict, and no instance; a false encoding is 'utf-8'. -/
def DispInitAt (a e b : V) (w : World) (s : S) (y : R V) : Prop := IfV e w (s.put [(cs "self.funcs", dictV []), (cs "the dict self.funcs", cls "a new dict"), (cs "self.instance", .none), (cs "self.allow_none", a)]) y
  (fun s => y = (.ok .none, s.put [(cs "self.encoding", e), (cs "self.use_builtin_types", b)])) fun s => y = (.ok .none, s.put [(cs "self.encoding", st "utf-8"), (cs "self.use_builtin_types", b)])
theorem ifV_then {α β : Type} {v : V} {a b : M α} {k : α → M β} {w s} : (ifV v a b >>= k) w s = ifV v (a >>= k) (b >>= k) w s := by
  unfold ifV; rw [bind_run, ite_run, ite_run, then_ite]
  by_cases c : v = Dt.tupleV [] ∨ v = arrayV []
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c]; unfold ifM
  split
  · simp only [bind_run, then_then]; congr 1; funext t s; rw [ite_run, ite_run, then_ite]; rfl
  · rw [ite_run, ite_run, then_ite]; rfl
theorem dispInit_iff {a e b w s y} : DispInitAt a e b w s y ↔ y = dispInit a e b w s := by
  unfold dispInit; rw [bind_run]
  show _ ↔ y = (ifV e (return e) (return st "utf-8") >>= fun e => _) w _
  rw [ifV_then]
  exact ifV_iff (fun s => by show _ ↔ y = (.ok .none, (s.put _).put _); rw [put_put]; rfl) fun s => by show _ ↔ y = (.ok .none, (s.put _).put _); rw [put_put]; rfl
/-- The instance takes the place of the one before it. -/
def registerInstance (instance_ allow_dotted_names : V) : M V := fun _ s => (.ok .none, s.put [(cs "self.instance", instance_), (cs "self.allow_dotted_names", allow_dotted_names)])
/-- `partial(self.register_function, name=name)` -/
def partialOf (name : V) : V := V.list [cls "partial", cls "self.register_function", dictV [(st "name", name)]]
def registerFunction (function name : V) : M V :=
  if function = .none then return partialOf name
  else if name = .none then do let k ← method ".__name__" function []; let _ ← putIn "self.funcs" "SimpleXMLRPCDispatcher" k function; return function
  else do let _ ← putIn "self.funcs" "SimpleXMLRPCDispatcher" name function; return function
/-- Without a function the answer is a decorator that has the name, and nothing is registered; else the function is put into funcs, under its __name__ when no name is given, and is the answer. -/
def RegisterFunctionAt (f n : V) (w : World) (s : S) (y : R V) : Prop := (f = .none → y = (.ok (partialOf n), s)) ∧ (¬f = .none →
  (n = .none → Got (Method ".__name__" f [] [] w s) y fun k s => Got (PutIn "self.funcs" "SimpleXMLRPCDispatcher" k f w s) y fun _ s => y = (.ok f, s)) ∧
  (¬n = .none → Got (PutIn "self.funcs" "SimpleXMLRPCDispatcher" n f w s) y fun _ s => y = (.ok f, s)))
theorem registerFunction_iff {f n w s y} : RegisterFunctionAt f n w s y ↔ y = registerFunction f n w s := by
  unfold registerFunction; simp only [ite_run]
  exact if_iff Iff.rfl (if_iff (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => putIn_iff) fun _ _ => Iff.rfl) (by rw [bind_run]; exact got_iff (fun _ => putIn_iff) fun _ _ => Iff.rfl))
def introspection : List (V × V) := [(st "system.listMethods", cls "self.system_listMethods"), (st "system.methodSignature", cls "self.system_methodSignature"), (st "system.methodHelp", cls "self.system_methodHelp")]
def storeAll (f : V → V) : List (V × V) → List (V × V) → List (V × V) | [], a => a | p :: l, a => storeAll f l (store f p.1 p.2 a)
/-- The pairs are put in one after another. -/
def StoreAll (f : V → V) : List (V × V) → List (V × V) → List (V × V) → Prop | [], a, r => r = a | p :: l, a, r => ∃ b, StoreAt f a p.1 p.2 b ∧ StoreAll f l b r
theorem storeAll_iff {f : V → V} {r : List (V × V)} : ∀ {l a : List (V × V)}, StoreAll f l a r ↔ r = storeAll f l a
  | [], _ => Iff.rfl
  | p :: l, a => ⟨fun ⟨b, h, k⟩ => (by rw [store_iff.1 h] at k; exact (storeAll_iff (l := l)).1 k), fun h => ⟨_, store_iff.2 rfl, (storeAll_iff (l := l)).2 h⟩⟩
def addNames (new : List (V × V)) : M V := do let l ← dictA "self.funcs" "SimpleXMLRPCDispatcher"; fun _ s => (.ok .none, s.put [(cs "self.funcs", dictV (storeAll (keyText s) new l))])
def registerIntrospection : M V := addNames introspection
def registerMulticall : M V := addNames [(st "system.multicall", cls "self.system_multicall")]
/-- These names are put into funcs with their methods of self; what was under one of them goes. -/
def AddNames (new : List (V × V)) (_ : World) (s : S) (y : R V) : Prop := DictOf "self.funcs" "SimpleXMLRPCDispatcher" s y fun l => ∀ r, StoreAll (keyText s) new l r → y = (.ok .none, s.put [(cs "self.funcs", dictV r)])
theorem addNames_iff {new w s y} : AddNames new w s y ↔ y = addNames new w s := by
  unfold addNames; rw [bind_run]; exact dictA_iff fun l => ⟨fun h => h _ (storeAll_iff.2 rfl), fun h _ q => by rw [storeAll_iff.1 q]; exact h⟩

/-! ### _marshaled_dispatch (:244-277) -/
/-- `response.encode(self.encoding, 'xmlcharrefreplace')` -/
def respond (enc : M V) (r : V) : M V := if known r = true ∧ textOf r = none then raise (attrX r "encode") else do call "encode" [r, ← enc, st "xmlcharrefreplace"]
def Respond (n c : String) (r : V) (w : World) (s : S) (y : R V) : Prop := (known r = true ∧ textOf r = none → y = (.error (attrX r "encode"), s)) ∧ (¬(known r = true ∧ textOf r = none) → Own s n c y fun e => y = w.ask "encode" [r, e, st "xmlcharrefreplace"] s)
theorem respond_iff {n c r w s y} : Respond n c r w s y ↔ y = respond (ownA n c) r w s := by unfold respond; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact own_iff fun _ => Iff.rfl)
/-- `dumps(Fault(1, "%s:%s" % (type(exc), exc)), encoding=self.encoding, allow_none=self.allow_none)` -/
def dumpExc (c : String) (e : X) : M V := do
  let t ← twoTexts e
  let enc ← ownA "self.encoding" c
  let a ← ownA "self.allow_none" c
  call "dumps" [madeTwo "Fault" (.int 1) (.str t)] [(cs "encoding", enc), (cs "allow_none", a)]
def DumpExc (c : String) (e : X) (w : World) (s : S) (y : R V) : Prop := TwoTexts e w s y fun t s => Own s "self.encoding" c y fun enc => Own s "self.allow_none" c y fun a => y = w.ask "dumps" [madeTwo "Fault" (.int 1) (.str t)] s [(cs "encoding", enc), (cs "allow_none", a)]
theorem dumpExc_iff {c e w s y} : DumpExc c e w s y ↔ y = dumpExc c e w s := by unfold dumpExc; simp only [bind_run]; exact twoTexts_iff fun _ _ => own_iff fun _ => own_iff fun _ => Iff.rfl
/-- Who answers: dispatch_method, when it is not None -/
def askFor (dm method params : V) : M V := if dm ≠ .none then applyV dm [method, params] else call "self._dispatch" [method, params]
def answered (data dispatch_method : V) : M V := do
  let p ← call "loads" [data] [(cs "use_builtin_types", ← sd "self.use_builtin_types")]
  let (params, method) ← unpack2 p
  let r ← askFor dispatch_method method params
  let a ← sd "self.allow_none"
  let e ← sd "self.encoding"
  call "dumps" [Dt.tupleV [r]] [(cs "methodresponse", .int 1), (cs "allow_none", a), (cs "encoding", e)]
def Answered (data dm : V) (w : World) (s : S) (y : R V) : Prop := Sd s "self.use_builtin_types" y fun b => On (w.ask "loads" [data] s [(cs "use_builtin_types", b)]) y fun p s => Unpack2 p w s y fun params m s =>
  Got (fun z => (dm ≠ .none → ApplyAt dm [m, params] w s z) ∧ (¬dm ≠ .none → z = w.ask "self._dispatch" [m, params] s)) y fun r s =>
  Sd s "self.allow_none" y fun a => Sd s "self.encoding" y fun e => y = w.ask "dumps" [Dt.tupleV [r]] s [(cs "methodresponse", .int 1), (cs "allow_none", a), (cs "encoding", e)]
theorem answered_iff {d m w s y} : Answered d m w s y ↔ y = answered d m w s := by
  unfold answered; simp only [bind_run]
  exact own_iff fun _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => by unfold askFor; rw [ite_run]; exact if_iff apply_iff Iff.rfl) fun _ _ => own_iff fun _ => own_iff fun _ => Iff.rfl
def onAny (e : X) : M V := if e.is "Fault" = true then do
    let a ← sd "self.allow_none"
    let enc ← sd "self.encoding"
    call "dumps" [excObj e] [(cs "allow_none", a), (cs "encoding", enc)]
  else dumpExc "SimpleXMLRPCDispatcher" e
def marshaled (data dispatch_method : V) : M V := do respond (sd "self.encoding") (← tryX (answered data dispatch_method) ["Fault", "BaseException"] onAny)
/-- The request is loaded; its method and parameters go to dispatch_method, when there is one, else to _dispatch of self; the answer is dumped as a tuple of one member. A Fault of any of these is dumped itself, every other exception, a KeyboardInterrupt too, as a Fault with the code 1 and the texts of its type and of itself. An exception of this second dumps goes on. The text is encoded. -/
def MarshaledAt (data dm : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (Answered data dm w s) ["Fault", "BaseException"] z
    (fun e s => (e.is "Fault" = true → Sd s "self.allow_none" z fun a => Sd s "self.encoding" z fun enc => z = w.ask "dumps" [excObj e] s [(cs "allow_none", a), (cs "encoding", enc)]) ∧ (¬e.is "Fault" = true → DumpExc "SimpleXMLRPCDispatcher" e w s z))
    fun r s => z = (.ok r, s)) y fun r s => Respond "self.encoding" "SimpleXMLRPCDispatcher" r w s y
theorem marshaled_iff {d m w s y} : MarshaledAt d m w s y ↔ y = marshaled d m w s := by
  unfold marshaled; rw [bind_run]
  refine got_iff (fun z => ?_) fun _ _ => respond_iff
  rw [try_run]
  exact tried_iff (fun _ => answered_iff) (fun e s => by unfold onAny; rw [ite_run]; exact if_iff (by simp only [bind_run]; exact own_iff fun _ => own_iff fun _ => Iff.rfl) dumpExc_iff) fun _ _ => Iff.rfl

/-! ### The system methods (:279-370) -/
/-- The members of a set, in the order in which they came -/
def addTo (x : V) (l : List V) : M (List V) := do let _ ← hashAs "set element" x; fun _ s => (.ok (if l.any (fun q => Dt.Ut.keyEq (keyText s q) (keyText s x)) = true then l else l ++ [x]), s)
def AddTo (w : World) (x : V) (l : List V) (s : S) (y : R (List V)) : Prop := Got (HashAs "set element" x w s) y fun _ s => ((∃ q ∈ l, Dt.Ut.KeyEq (keyText s q) (keyText s x)) → y = (.ok l, s)) ∧ (¬(∃ q ∈ l, Dt.Ut.KeyEq (keyText s q) (keyText s x)) → y = (.ok (l ++ [x]), s))
theorem addTo_iff {x l w s y} : AddTo w x l s y ↔ y = addTo x l w s := by
  unfold addTo; rw [bind_run]
  refine got_iff (fun _ => hashAs_iff) fun _ s => ?_
  have e : (∃ q ∈ l, Dt.Ut.KeyEq (keyText s q) (keyText s x)) ↔ l.any (fun q => Dt.Ut.keyEq (keyText s q) (keyText s x)) = true := by simp only [List.any_eq_true, same_k]
  rw [e]; by_cases h : l.any (fun q => Dt.Ut.keyEq (keyText s q) (keyText s x)) = true
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun n => absurd n h, fun _ => q⟩⟩
def strs : List V → Option (List T) | [] => some [] | .str t :: l => (strs l).map (t :: ·) | _ => none
theorem strs_iff {l : List V} {ts : List T} : strs l = some ts ↔ l = ts.map .str := by
  induction l generalizing ts with
  | nil => cases ts <;> simp [strs]
  | cons v l ih => cases v with
    | str t => cases ts with
      | nil => simp [strs]
      | cons u ts => simp only [strs, Option.map_eq_some_iff, List.cons.injEq, List.map_cons, V.str.injEq]; exact ⟨fun ⟨_, h, e, f⟩ => ⟨e, f ▸ ih.1 h⟩, fun ⟨e, h⟩ => ⟨ts, ih.2 h, e, rfl⟩⟩
    | _ => cases ts <;> simp [strs]
/-- `sorted(methods)` -/
def sortedM (l : List V) : M V := match strs l with | some ts => return V.list ((ts.foldr Pdb.Out.ins []).map .str) | none => call "sorted" [V.list (cls "set" :: l)]
def SortedAt (l : List V) (w : World) (s : S) (y : R V) : Prop := (∀ ts : List T, l = ts.map .str → ∀ m : List T, m.Pairwise (· < ·) → (∀ t, t ∈ m ↔ t ∈ ts) → y = (.ok (V.list (m.map .str)), s)) ∧ ((∀ ts : List T, l ≠ ts.map .str) → y = w.ask "sorted" [V.list (cls "set" :: l)] s)
theorem sorted_iff {l w s y} : SortedAt l w s y ↔ y = sortedM l w s := by
  unfold SortedAt sortedM
  cases h : strs l with
  | some ts =>
    have e := strs_iff.1 h
    have up : (ts.foldr Pdb.Out.ins []).Pairwise (· < ·) := by clear h e; induction ts with | nil => exact List.Pairwise.nil | cons a l ih => exact ins_up ih
    have mem : ∀ t, t ∈ ts.foldr Pdb.Out.ins [] ↔ t ∈ ts := fun t => by clear h e up; induction ts with | nil => simp | cons a l ih => rw [List.foldr_cons, ins_mem, ih, List.mem_cons]
    refine ⟨fun q => q.1 ts e _ up mem, fun q => ⟨fun ts' e' m u i => ?_, fun n => absurd e (n ts)⟩⟩
    have : ts' = ts := Option.some.inj ((strs_iff.2 e').symm.trans h)
    subst this; rw [up_one u up fun t => (i t).trans (mem t).symm]; exact q
  | none => exact ⟨fun q => q.2 fun ts e => (by rw [strs_iff.2 e] at h; cases h), fun q => ⟨fun ts e => (by rw [strs_iff.2 e] at h; cases h), fun _ => q⟩⟩
def setOf (n : Nat) (v : V) (l : List V) : M (List V) := forA v addTo n l
def listMethods (n : Nat) : M V := do
  let f ← dictA "self.funcs" "SimpleXMLRPCDispatcher"
  let l ← overA addTo (f.map Prod.fst) []
  if (← sd "self.instance") = .none then sortedM l else do
    if (← call "hasattr" [← sd "self.instance", st "_listMethods"]).truth = true then do sortedM (← setOf n (← method "_listMethods" (← sd "self.instance") []) l)
    else if (← call "hasattr" [← sd "self.instance", st "_dispatch"]).truth = true then sortedM l
    else do sortedM (← overA addTo (← publicOf (← sd "self.instance")) l)
/-- The names in funcs, with what _listMethods() of the instance gives, or else, when the instance has no _dispatch, with its public methods; each once. When all are texts they are sorted; else sorted is asked for the set. -/
def ListMethodsAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := DictOf "self.funcs" "SimpleXMLRPCDispatcher" s y fun f => Got (fun z => OverA (AddTo w) z (f.map Prod.fst) [] s) y fun l s => Sd s "self.instance" y fun i =>
  (i = .none → SortedAt l w s y) ∧ (¬i = .none → Sd s "self.instance" y fun i => On (w.ask "hasattr" [i, st "_listMethods"] s) y fun h s =>
    (h.truth = true → Sd s "self.instance" y fun i => Got (Method "_listMethods" i [] [] w s) y fun v s => Got (ForA v (AddTo w) n l w s) y fun l s => SortedAt l w s y) ∧
    (¬h.truth = true → Sd s "self.instance" y fun i => On (w.ask "hasattr" [i, st "_dispatch"] s) y fun h s => (h.truth = true → SortedAt l w s y) ∧
      (¬h.truth = true → Sd s "self.instance" y fun i => Got (PublicOf i w s) y fun p s => Got (fun z => OverA (AddTo w) z p l s) y fun l s => SortedAt l w s y)))
theorem listMethods_iff {n w s y} : ListMethodsAt n w s y ↔ y = listMethods n w s := by
  unfold listMethods; simp only [bind_run]
  refine dictA_iff fun _ => got_iff (fun _ => overA_iff (Body := AddTo w) (body := addTo) (fun _ _ _ _ => addTo_iff) _ _ _) fun _ _ => own_iff fun _ => ?_
  rw [ite_run]; refine if_iff sorted_iff ?_
  simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff ?_ ?_
  · simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => forA_iff (Body := AddTo w) (body := addTo) fun _ _ _ _ => addTo_iff) fun _ _ => sorted_iff
  · simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
    rw [ite_run]; refine if_iff sorted_iff ?_
    simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => publicOf_iff) fun _ _ => got_iff (fun _ => overA_iff (Body := AddTo w) (body := addTo) (fun _ _ _ _ => addTo_iff) _ _ _) fun _ _ => sorted_iff
theorem listMethods_settled : Settled listMethods := settled fun n => by
  unfold listMethods
  refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite ?_ (le_refl _))
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _
/-- The body is one constant; the name is not looked at. -/
def methodSignature (_ : V) : M V := return st "signatures not supported"
def keyErr (k : V) : M V := do raise (builtinX "KeyError" ["LookupError"] (← reprM k))
def docOf (v : V) : M V := if v = .none then return st "" else call "getdoc" [v]
def resolved (n : Nat) (name : V) : M V := do
  let i ← sd "self.instance"
  resolve n i name (← sd "self.allow_dotted_names")
def Resolved (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := Sd s "self.instance" y fun i => Sd s "self.allow_dotted_names" y fun a => ResolveAt n i name a w s y
theorem resolved_iff {n k w s y} : Resolved n k w s y ↔ y = resolved n k w s := by unfold resolved; simp only [bind_run]; exact own_iff fun _ => own_iff fun _ => resolve_iff
def methodHelp (n : Nat) (name : V) : M V := do
  match ← getIn "self.funcs" "SimpleXMLRPCDispatcher" name with
  | some _ => match ← getIn "self.funcs" "SimpleXMLRPCDispatcher" name with
    | some f => docOf f
    | none => keyErr name
  | none => do
    if (← sd "self.instance") = .none then return st "" else do
      if (← call "hasattr" [← sd "self.instance", st "_methodHelp"]).truth = true then do method "_methodHelp" (← sd "self.instance") [name]
      else if (← call "hasattr" [← sd "self.instance", st "_dispatch"]).truth = true then return st ""
      else do docOf (← tryX (resolved n name) ["AttributeError"] fun _ => return .none)
def DocOf (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (st ""), s)) ∧ (¬v = .none → y = w.ask "getdoc" [v] s)
theorem docOf_iff {v w s y} : DocOf v w s y ↔ y = docOf v w s := by unfold docOf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The documentation of the function in funcs; else what _methodHelp(name) of the instance gives; else, when the instance has no _dispatch, the documentation of the attribute with this name, where an AttributeError counts as no method. Without a method the empty text. A name in funcs is looked up a second time. -/
def MethodHelpAt (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (GetIn "self.funcs" "SimpleXMLRPCDispatcher" name w s) y fun o s =>
  (∀ f, o = some f → Got (GetIn "self.funcs" "SimpleXMLRPCDispatcher" name w s) y fun o s => (∀ f, o = some f → DocOf f w s y) ∧ (o = none → Dt.Repr name w s y fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s))) ∧
  (o = none → Sd s "self.instance" y fun i => (i = .none → y = (.ok (st ""), s)) ∧ (¬i = .none → Sd s "self.instance" y fun i => On (w.ask "hasattr" [i, st "_methodHelp"] s) y fun h s =>
    (h.truth = true → Sd s "self.instance" y fun i => Method "_methodHelp" i [name] [] w s y) ∧ (¬h.truth = true → Sd s "self.instance" y fun i => On (w.ask "hasattr" [i, st "_dispatch"] s) y fun h s =>
      (h.truth = true → y = (.ok (st ""), s)) ∧ (¬h.truth = true → Tried (Resolved n name w s) ["AttributeError"] y (fun _ s => y = (.ok (st ""), s)) fun f s => DocOf f w s y))))
theorem else_ok {α β : Type} {r : R α} {c} {g : X → S → R α} {k : α → S → R β} {g' : X → S → R β} (h : ∀ e s, Then (g e s) k = g' e s) : Then (Else r c g fun a s => (.ok a, s)) k = Else r c g' k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; dsimp only; split
    · exact h _ _
    · rfl
  · rfl
theorem methodHelp_iff {n k w s y} : MethodHelpAt n k w s y ↔ y = methodHelp n k w s := by
  unfold methodHelp; rw [bind_run]
  refine got_iff (fun _ => getIn_iff) fun o s => ?_
  cases o with
  | some f =>
    refine Iff.trans ⟨fun q => q.1 f rfl, fun q => ⟨fun _ _ => q, fun e => by cases e⟩⟩ ?_
    dsimp only; rw [bind_run]
    refine got_iff (fun _ => getIn_iff) fun o s => ?_
    cases o with
    | some f => exact ⟨fun q => docOf_iff.1 (q.1 f rfl), fun q => ⟨fun _ e => (by cases e; exact docOf_iff.2 q), fun e => by cases e⟩⟩
    | none => refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ (by dsimp only; unfold keyErr; rw [bind_run]; exact Dt.repr_iff fun _ _ => Iff.rfl)
  | none =>
    refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
    dsimp only; simp only [bind_run]; refine own_iff fun _ => ?_
    rw [ite_run]; refine if_iff Iff.rfl ?_
    simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
    rw [ite_run]; refine if_iff (by simp only [bind_run]; exact own_iff fun _ => method_iff) ?_
    simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
    rw [ite_run]; refine if_iff Iff.rfl ?_
    rw [bind_run, try_run, else_ok (g' := fun _ s => (.ok (st ""), s)) fun _ _ => rfl]
    exact tried_iff (fun _ => resolved_iff) (fun _ _ => Iff.rfl) fun _ _ => docOf_iff
theorem resolved_le {n k} : Le (resolved n k) (resolved (n + 1) k) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => resolve_le
theorem methodHelp_settled (k : V) : Settled fun n => methodHelp n k := settled fun n => by
  unfold methodHelp
  refine le_bind (le_refl _) fun o => ?_
  cases o with
  | some f => exact le_refl _
  | none => exact le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _)
      (le_bind (le_try (by decide +kernel) resolved_le fun _ => le_refl _) fun _ => le_refl _)))
/-- `v['k']` for a call of a multicall -/
def partOf (v : V) (k : String) : M V :=
  if (listOf v).isSome = true then raise (noIndexX "list" (st k)) else if (tupleOf v).isSome = true then raise (noIndexX "tuple" (st k))
  else if (textOf v).isSome = true then raise (typeX (cs "string indices must be integers, not 'str'"))
  else if (rawOf v).isSome = true then raise (noIndexX (if kindOf v = cs "bytes" then "byte" else "bytearray") (st k))
  else if v = .none ∨ (numOf v).isSome = true then raise (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))) else keyOf v k
def PartOf (v : V) (k : String) (w : World) (s : S) (y : R V) : Prop := ((listOf v).isSome = true → y = (.error (noIndexX "list" (st k)), s)) ∧ (¬(listOf v).isSome = true → ((tupleOf v).isSome = true → y = (.error (noIndexX "tuple" (st k)), s)) ∧ (¬(tupleOf v).isSome = true →
  ((textOf v).isSome = true → y = (.error (typeX (cs "string indices must be integers, not 'str'")), s)) ∧ (¬(textOf v).isSome = true → ((rawOf v).isSome = true → y = (.error (noIndexX (if kindOf v = cs "bytes" then "byte" else "bytearray") (st k)), s)) ∧ (¬(rawOf v).isSome = true →
  (v = .none ∨ (numOf v).isSome = true → y = (.error (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true) → KeyAt v k w s y)))))
theorem partOf_iff {v k w s y} : PartOf v k w s y ↔ y = partOf v k w s := by unfold partOf; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl key_iff))))
/-- What stands in the results for an exception of a call -/
def faultPart (e : X) : M V := if e.is "Fault" = true then do
    let c ← call ".faultCode" [excObj e]
    let t ← call ".faultString" [excObj e]
    return dictV [(st "faultCode", c), (st "faultString", t)]
  else do return dictV [(st "faultCode", .int 1), (st "faultString", .str (← twoTexts e))]
def oneCall (c : V) (results : List V) : M (List V) := do
  let name ← partOf c "methodName"
  let params ← partOf c "params"
  let r ← tryX (do return V.list [← call "self._dispatch" [name, params]]) ["Fault", "BaseException"] faultPart
  return results ++ [r]
def OneCall (w : World) (c : V) (results : List V) (s : S) (y : R (List V)) : Prop := Got (PartOf c "methodName" w s) y fun name s => Got (PartOf c "params" w s) y fun params s =>
  Or (w.ask "self._dispatch" [name, params] s) ["Fault", "BaseException"] y
    (fun e s => (e.is "Fault" = true → On (w.ask ".faultCode" [excObj e] s) y fun c s => On (w.ask ".faultString" [excObj e] s) y fun t s => y = (.ok (results ++ [dictV [(st "faultCode", c), (st "faultString", t)]]), s)) ∧
      (¬e.is "Fault" = true → TwoTexts e w s y fun t s => y = (.ok (results ++ [dictV [(st "faultCode", .int 1), (st "faultString", .str t)]]), s)))
    fun r s => y = (.ok (results ++ [V.list [r]]), s)
theorem else_wrap {α β γ : Type} {r : R α} {c} {f : α → S → R β} {g : X → S → R β} {k : β → S → R γ} (hf : ∀ a s, ∃ b, f a s = (.ok b, s)) :
    Then (Else (Then r f) c g fun a s => (.ok a, s)) k = Else r c (fun e s => Then (g e s) k) fun a s => Then (f a s) k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else Then; dsimp only; by_cases h : c.any e.is = true
    · simp only [h, if_true]
    · simp only [h, if_false]; rfl
  · obtain ⟨b, h⟩ := hf a s
    show Then (Else (f a s) c g _) k = Then (f a s) k
    rw [h]; rfl
theorem oneCall_iff {c l w s y} : OneCall w c l s y ↔ y = oneCall c l w s := by
  unfold oneCall; simp only [bind_run]
  refine got_iff (fun _ => partOf_iff) fun _ _ => got_iff (fun _ => partOf_iff) fun _ _ => ?_
  rw [try_run, bind_run, else_wrap (f := fun a s => (pure (V.list [a]) : M V) w s) fun a s => ⟨V.list [a], rfl⟩]
  refine or_iff (fun e s => ?_) fun _ _ => Iff.rfl
  unfold faultPart; rw [ite_run, then_ite]
  exact if_iff (by simp only [bind_run, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (by simp only [bind_run, then_then]; exact twoTexts_iff fun _ _ => Iff.rfl)
def multicall (n : Nat) (call_list : V) : M V := do return V.list (← forA call_list oneCall n [])
/-- For each call in its order, one after another: the answer of _dispatch in a list of its own; for a Fault a dict of its code and text; for every other exception a dict with the code 1 and the texts of its type and of itself. So one failure does not end the others; only a call without a 'methodName' or 'params' does. -/
def MulticallAt (n : Nat) (l : V) (w : World) (s : S) (y : R V) : Prop := Got (ForA l (OneCall w) n [] w s) y fun r s => y = (.ok (V.list r), s)
theorem multicall_iff {n l w s y} : MulticallAt n l w s y ↔ y = multicall n l w s := by unfold multicall; rw [bind_run]; exact got_iff (fun _ => forA_iff fun _ _ _ _ => oneCall_iff) fun _ _ => Iff.rfl
theorem multicall_settled (l : V) : Settled fun n => multicall n l := settled fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _

/-! ### _dispatch (:372-422) -/
def unsupported (name : V) : M V := do raise (⟨[cs "Exception", cs "BaseException", cs "object"], cs "method \"" ++ ((← Dt.pctM strM name) ++ cs "\" is not supported")⟩)
def Unsupported (name : V) (w : World) (s : S) (y : R V) : Prop := Dt.PctAt (fun v K => Str v w s y K) name s y fun t s => y = (.error ⟨[cs "Exception", cs "BaseException", cs "object"], cs "method \"" ++ (t ++ cs "\" is not supported")⟩, s)
theorem unsupported_iff {v w s y} : Unsupported v w s y ↔ y = unsupported v w s := by unfold unsupported; rw [bind_run]; exact Dt.pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl
def onInstance (n : Nat) (name params : V) : M V := do
  if (← sd "self.instance") = .none then unsupported name else do
    if (← call "hasattr" [← sd "self.instance", st "_dispatch"]).truth = true then do method "_dispatch" (← sd "self.instance") [name, params]
    else do
      let f ← tryX (resolved n name) ["AttributeError"] fun _ => return .none
      if f = .none then unsupported name else starCall n f params
def dispatch (n : Nat) (name params : V) : M V := do
  match ← tryX (getIn "self.funcs" "SimpleXMLRPCDispatcher" name) ["KeyError"] (fun _ => return none) with
  | some f => if f = .none then unsupported name else starCall n f params
  | none => onInstance n name params
def OnInstance (n : Nat) (name params : V) (w : World) (y : R V) (s : S) : Prop := Sd s "self.instance" y fun i => (i = .none → Unsupported name w s y) ∧ (¬i = .none → Sd s "self.instance" y fun i => On (w.ask "hasattr" [i, st "_dispatch"] s) y fun h s =>
  (h.truth = true → Sd s "self.instance" y fun i => Method "_dispatch" i [name, params] [] w s y) ∧
  (¬h.truth = true → Tried (Resolved n name w s) ["AttributeError"] y (fun _ s => Unsupported name w s y) fun f s => (f = .none → Unsupported name w s y) ∧ (¬f = .none → StarCall n f params w s y)))
/-- A name in funcs is first: its function is called with the parameters, and the instance is not looked at; when None is registered under it, the name is not supported. Else the instance, when there is one: its _dispatch(name, params), when it has one, else its attribute with this name, called with the parameters. An AttributeError of the lookup, but not one of the call, and an attribute that is None mean that the name is not supported, which is an Exception with the name. A KeyError that the hash of the name raises counts as a name that is not there. -/
def DispatchAt (n : Nat) (name params : V) (w : World) (s : S) (y : R V) : Prop := Tried (GetIn "self.funcs" "SimpleXMLRPCDispatcher" name w s) ["KeyError"] y (fun _ s => OnInstance n name params w y s) fun o s =>
  (∀ f, o = some f → (f = .none → Unsupported name w s y) ∧ (¬f = .none → StarCall n f params w s y)) ∧ (o = none → OnInstance n name params w y s)
theorem onInstance_iff {n k p w y s} : OnInstance n k p w y s ↔ y = onInstance n k p w s := by
  unfold onInstance; simp only [bind_run]; refine own_iff fun _ => ?_
  rw [ite_run]; refine if_iff unsupported_iff ?_
  simp only [bind_run]; refine own_iff fun _ => on_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff (by simp only [bind_run]; exact own_iff fun _ => method_iff) ?_
  rw [bind_run, try_run]
  refine Iff.trans ?_ (iff_of_eq (congrArg (y = ·) (else_ok (g := fun _ s => (pure V.none : M V) w s) (k := fun a s => (if a = V.none then unsupported k else starCall n a p : M V) w s) (g' := fun _ s => unsupported k w s) fun _ _ => rfl).symm))
  exact tried_iff (fun _ => resolved_iff) (fun _ _ => unsupported_iff) fun _ _ => by rw [ite_run]; exact if_iff unsupported_iff starCall_iff
theorem dispatch_iff {n k p w s y} : DispatchAt n k p w s y ↔ y = dispatch n k p w s := by
  unfold dispatch; rw [bind_run, try_run]
  refine Iff.trans ?_ (iff_of_eq (congrArg (y = ·) (else_ok (g := fun _ s => (pure none : M (Option V)) w s) (k := fun o s => (match o with | some f => if f = V.none then unsupported k else starCall n f p | none => onInstance n k p : M V) w s) (g' := fun _ s => onInstance n k p w s) fun _ _ => rfl).symm))
  refine tried_iff (fun _ => getIn_iff) (fun _ _ => onInstance_iff) fun o s => ?_
  cases o with
  | some f => exact Iff.trans ⟨fun q => q.1 f rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ (by dsimp only; rw [ite_run]; exact if_iff unsupported_iff starCall_iff)
  | none => exact Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ onInstance_iff
theorem dispatch_settled (k p : V) : Settled fun n => dispatch n k p := settled fun n => by
  unfold dispatch
  refine le_bind (le_refl _) fun o => ?_
  cases o with
  | some f => exact le_ite (le_refl _) starCall_le
  | none => exact le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_try (by decide +kernel) resolved_le fun _ => le_refl _) fun _ => le_ite (le_refl _) starCall_le))
theorem resolve_settled (o a d : V) : Settled fun n => resolve n o a d := settled fun _ => resolve_le
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
