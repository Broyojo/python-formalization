import PyLean.TextLibs.Xr.ProxyWrong
import PyLean.TextLibs.Xs.Dispatch

/-! The laws of the dispatcher of Lib/xmlrpc/server.py for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def ResolveLaw (p : Nat → V → V → O → M V) : Prop := (∀ n obj attr o allow, Arg o (.bool true) allow → ∀ w s, ResolveAt n obj attr allow w s (p n obj attr o w s)) ∧ ∀ obj attr o, Settled fun n => p n obj attr o
def DispInitLaw (p : O → O → O → M V) : Prop := ∀ a e b a' e' b', Arg a (.bool false) a' → Arg e .none e' → Arg b (.bool false) b' → ∀ w s, DispInitAt a' e' b' w s (p a e b w s)
/-- Both are kept, and nothing is asked. -/
def RegisterInstanceLaw (p : V → O → M V) : Prop := ∀ i o a, Arg o (.bool false) a → ∀ w s, p i o w s = (.ok .none, s.put [(cs "self.instance", i), (cs "self.allow_dotted_names", a)])
def RegisterFunctionLaw (p : O → O → M V) : Prop := ∀ f n f' n', Arg f .none f' → Arg n .none n' → ∀ w s, RegisterFunctionAt f' n' w s (p f n w s)
/-- The path is not looked at. -/
def MarshaledLaw (p : V → O → O → M V) : Prop := ∀ d m m' path, Arg m .none m' → ∀ w s, MarshaledAt d m' w s (p d m path w s)
def ListMethodsLaw (p : Nat → M V) : Prop := (∀ n w s, ListMethodsAt n w s (p n w s)) ∧ Settled p
/-- One constant, for every name, and nothing changes. -/
def SignatureLaw (p : V → M V) : Prop := ∀ name w s, p name w s = (.ok (st "signatures not supported"), s)
def MethodHelpLaw (p : Nat → V → M V) : Prop := (∀ n k w s, MethodHelpAt n k w s (p n k w s)) ∧ ∀ k, Settled fun n => p n k
def MulticallLaw (p : Nat → V → M V) : Prop := (∀ n k w s, MulticallAt n k w s (p n k w s)) ∧ ∀ k, Settled fun n => p n k
def names3 : List (V × V) := [(st "system.listMethods", cls "self.system_listMethods"), (st "system.methodSignature", cls "self.system_methodSignature"), (st "system.methodHelp", cls "self.system_methodHelp")]
def name1 : List (V × V) := [(st "system.multicall", cls "self.system_multicall")]
def resolveA (n : Nat) (obj attr : V) (o : O) : M V := resolve n obj attr (o.getD (.bool true))
def dispInitA (a e b : O) : M V := dispInit (a.getD (.bool false)) (e.getD .none) (b.getD (.bool false))
def registerInstanceA (i : V) (o : O) : M V := registerInstance i (o.getD (.bool false))
def registerFunctionA (f n : O) : M V := registerFunction (f.getD .none) (n.getD .none)
def marshaledA (d : V) (m _path : O) : M V := marshaled d (m.getD .none)
def DispatchHere : Prop := ResolveLaw resolveA ∧ L1 ListPublicAt listPublic ∧ DispInitLaw dispInitA ∧ RegisterInstanceLaw registerInstanceA ∧ RegisterFunctionLaw registerFunctionA ∧ L0 (AddNames names3) registerIntrospection ∧ L0 (AddNames name1) registerMulticall ∧
  MarshaledLaw marshaledA ∧ ListMethodsLaw listMethods ∧ SignatureLaw methodSignature ∧ MethodHelpLaw methodHelp ∧ MulticallLaw multicall ∧ Ln DispatchAt dispatch
theorem dispatchHere : DispatchHere := ⟨⟨fun _ _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact resolve_iff.2 rfl, fun _ _ _ => resolve_settled _ _ _⟩, fun _ _ _ => listPublic_iff.2 rfl,
  fun _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact dispInit_iff.2 rfl, fun _ _ _ h _ _ => by rw [arg_iff.1 h]; rfl, fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact registerFunction_iff.2 rfl,
  fun _ _ => addNames_iff.2 rfl, fun _ _ => addNames_iff.2 rfl, fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact marshaled_iff.2 rfl, ⟨fun _ _ _ => listMethods_iff.2 rfl, listMethods_settled⟩, fun _ _ _ => rfl,
  ⟨fun _ _ _ _ => methodHelp_iff.2 rfl, methodHelp_settled⟩, ⟨fun _ _ _ _ => multicall_iff.2 rfl, multicall_settled⟩, fun _ _ _ _ _ => dispatch_iff.2 rfl, fun _ _ => dispatch_settled _ _⟩

def okS (t : String) : A := .ok (st t)
def attrE : X := builtinX "AttributeError" [] (cs "no")
/-! ### resolve_dotted_attribute and list_public_methods -/
theorem resolve_wrong {p : Nat → V → V → O → M V} (attr : V) (o : O) (w) (d : look [] (p 9 (.obj 1) attr o w (have_ [])) ≠ look [] (resolveA 9 (.obj 1) attr o w (have_ []))) : ¬ResolveLaw p := fun L => law_wrong (fun _ _ _ => resolve_iff) [] _ _ d (L.1 _ _ _ o _ (arg_iff.2 rfl) _ _)
theorem resolve_wrong1 : ¬ResolveLaw (fun n a b o => resolve n a b (o.getD (.bool false))) := resolve_wrong (st "a.b") none (tell [ok (.obj 2), ok (.obj 3)]) (by decide +kernel)
/-- Only the whole name is looked at for '_', so that a private part is given. -/
theorem resolve_wrong2 : ¬ResolveLaw (fun n obj attr o => do ifV (← under attr) (do raise (privateX (← Dt.pctM strM attr))) (do ifV (o.getD (.bool true)) (do forA (← splitDot attr) (fun i x => call "getattr" [x, i]) n obj) (call "getattr" [obj, attr]))) :=
  resolve_wrong (st "a._b") none (tell [ok (.obj 2), ok (.obj 3)]) (by decide +kernel)
/-- Each part is looked up in the first object. -/
theorem resolve_wrong3 : ¬ResolveLaw (fun n obj attr o => do ifV (o.getD (.bool true)) (do forA (← splitDot attr) (fun i _ => oneStep i obj) n obj) (oneStep attr obj)) := resolve_wrong (st "a.b") none (tell [ok (.obj 2), ok (.obj 3)]) (by decide +kernel)
theorem resolve_wrong4 : ¬ResolveLaw (fun n obj attr o => tryX (resolveA n obj attr o) ["AttributeError"] fun _ => return .none) := resolve_wrong (st "_a") none (tell []) (by decide +kernel)
/-- With dots not allowed a name with a dot is an error. -/
theorem resolve_wrong5 : ¬ResolveLaw (fun n obj attr o => if o = some (.bool false) ∧ attr = st "a.b" then raise attrE else resolveA n obj attr o) := resolve_wrong (st "a.b") (some (.bool false)) (tell [ok (.obj 2)]) (by decide +kernel)
def dirW (l : List V) (yes : Bool) : World := ⟨fun c s => (if c.fn = cs "dir" then .ok (V.list l) else if c.fn = cs "getattr" then .ok (.obj 2) else .ok (.bool yes), s.attrs), fun _ _ => ([], none)⟩
theorem listPublic_wrong1 : ¬L1 ListPublicAt (fun o => do return V.list ((listOf (← call "dir" [o])).getD [])) := no1 listPublic_iff (.obj 1) [] (dirW [st "_a", st "b"] true) (have_ []) (by decide +kernel)
/-- An attribute that cannot be called is a method too. -/
theorem listPublic_wrong2 : ¬L1 ListPublicAt (fun o => do match listOf (← call "dir" [o]) with | some l => (do return V.list (← overA (fun m l => do ifV (← under m) (return l) (do let _ ← canCall (← call "getattr" [o, m]); return l ++ [m])) l [])) | none => raise badShape) := no1 listPublic_iff (.obj 1) [] (dirW [st "a"] false) (have_ []) (by decide +kernel)
/-- A private name is looked up first. -/
theorem listPublic_wrong3 : ¬L1 ListPublicAt (fun o => do let l ← listPublic o; let _ ← call "getattr" [o, st "_a"]; return l) := no1 listPublic_iff (.obj 1) [] (dirW [st "_a"] true) (have_ []) (by decide +kernel)
/-- An attribute that raises is passed over. -/
theorem listPublic_wrong4 : ¬L1 ListPublicAt (fun o => tryX (listPublic o) ["AttributeError"] fun _ => return .nil) := no1 listPublic_iff (.obj 1) [] (tell [ok (V.list [st "a"]), .error attrE]) (have_ []) (by decide +kernel)

/-! ### __init__ and the registering -/
def dN : List String := ["the dict self.funcs", "self.funcs", "self.instance", "self.allow_none", "self.encoding", "self.use_builtin_types", "self.allow_dotted_names", "text of 5"]
theorem dispInit_wrong {p : O → O → O → M V} (a e b : O) (d : look dN (p a e b (tell []) (have_ [])) ≠ look dN (dispInitA a e b (tell []) (have_ []))) : ¬DispInitLaw p :=
  fun L => law_wrong (fun _ _ _ => dispInit_iff) dN _ _ d (L a e b _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
theorem dispInit_wrong1 : ¬DispInitLaw (fun a e b => dispInitA (some (a.getD (.bool true))) e b) := dispInit_wrong none none none (by decide +kernel)
theorem dispInit_wrong2 : ¬DispInitLaw (fun a e b => do let r ← dispInitA a e b; let _ ← putA "self.encoding" (e.getD (st "utf-8")); return r) := dispInit_wrong none (some (st "")) none (by decide +kernel)
theorem dispInit_wrong3 : ¬DispInitLaw (fun a e _ => dispInitA a e none) := dispInit_wrong none none (some (.bool true)) (by decide +kernel)
theorem dispInit_wrong4 : ¬DispInitLaw (fun a e b => do let r ← dispInitA a e b; let _ ← putA "self.encoding" (st "utf-8"); return r) := dispInit_wrong none (some (st "latin-1")) none (by decide +kernel)
/-- A dict of the class is emptied. -/
theorem dispInit_wrong5 : ¬DispInitLaw (fun a e b => emptied "self.funcs" (dispInitA a e b)) := dispInit_wrong none none none (by decide +kernel)
theorem registerInstance_wrong {p : V → O → M V} (i : V) (o : O) (d : look dN (p i o (tell []) (have_ [("self.instance", .obj 3)])) ≠ look dN (registerInstanceA i o (tell []) (have_ [("self.instance", .obj 3)]))) : ¬RegisterInstanceLaw p := fun L => off dN (L i o _ (arg_iff.2 rfl) _ _) d
theorem registerInstance_wrong1 : ¬RegisterInstanceLaw (fun i o => registerInstance i (o.getD (.bool true))) := registerInstance_wrong (.obj 1) none (by decide +kernel)
/-- An instance that is there stays. -/
theorem registerInstance_wrong2 : ¬RegisterInstanceLaw (fun i o => do let r ← registerInstanceA i o; let _ ← putA "self.instance" (.obj 3); return r) := registerInstance_wrong (.obj 1) none (by decide +kernel)
theorem registerInstance_wrong3 : ¬RegisterInstanceLaw (fun i o => do let _ ← registerInstanceA i o; return i) := registerInstance_wrong (.obj 1) none (by decide +kernel)
def fS (l : List (V × V)) (more : List (String × V) := []) : S := have_ (more ++ [("self.funcs", dictV l), ("self.instance", .none), ("self.allow_none", .int 1), ("self.encoding", st "x"), ("self.use_builtin_types", .int 2)])
theorem registerFunction_wrong {p : O → O → M V} (f n : O) (w s) (d : look dN (p f n w s) ≠ look dN (registerFunctionA f n w s)) : ¬RegisterFunctionLaw p := fun L => law_wrong (fun _ _ _ => registerFunction_iff) dN _ _ d (L f n _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The decorator loses the name. -/
theorem registerFunction_wrong1 : ¬RegisterFunctionLaw (fun f n => if f = none then return partialOf .none else registerFunctionA f n) := registerFunction_wrong none (some (st "a")) (tell []) (fS []) (by decide +kernel)
/-- As a decorator it would put None in the place of the function. -/
theorem registerFunction_wrong2 : ¬RegisterFunctionLaw (fun f n => do let _ ← registerFunctionA f n; return .none) := registerFunction_wrong (some (.obj 1)) (some (st "a")) (tell []) (fS []) (by decide +kernel)
theorem registerFunction_wrong3 : ¬RegisterFunctionLaw (fun f _ => registerFunctionA f none) := registerFunction_wrong (some (.obj 1)) (some (st "a")) (tell [ok (st "b")]) (fS []) (by decide +kernel)
/-- An empty name is taken for no name. -/
theorem registerFunction_wrong4 : ¬RegisterFunctionLaw (fun f n => registerFunctionA f (if n = some (st "") then none else n)) := registerFunction_wrong (some (.obj 1)) (some (st "")) (tell [ok (st "b")]) (fS []) (by decide +kernel)
/-- A name that is there stays with its function. -/
theorem registerFunction_wrong5 : ¬RegisterFunctionLaw (fun f n w s => if n = some (st "a") then (.ok (f.getD .none), s) else registerFunctionA f n w s) := registerFunction_wrong (some (.obj 1)) (some (st "a")) (tell []) (fS [(st "a", .obj 3)]) (by decide +kernel)
theorem introspection_wrong1 : ¬L0 (AddNames names3) (addNames (names3.take 2)) := no0 addNames_iff dN (tell []) (fS []) (by decide +kernel)
/-- The dict is a new one with these alone. -/
theorem introspection_wrong2 : ¬L0 (AddNames names3) (putA "self.funcs" (dictV names3)) := no0 addNames_iff dN (tell []) (fS [(st "a", .obj 3)]) (by decide +kernel)
theorem introspection_wrong3 : ¬L0 (AddNames names3) (addNames [(st "listMethods", cls "self.system_listMethods"), (st "methodSignature", cls "self.system_methodSignature"), (st "methodHelp", cls "self.system_methodHelp")]) := no0 addNames_iff dN (tell []) (fS []) (by decide +kernel)
theorem registerMulticall_wrong1 : ¬L0 (AddNames name1) (addNames [(st "system.multiCall", cls "self.system_multicall")]) := no0 addNames_iff dN (tell []) (fS []) (by decide +kernel)
theorem registerMulticall_wrong2 : ¬L0 (AddNames name1) (putA "self.funcs" (dictV name1)) := no0 addNames_iff dN (tell []) (fS [(st "a", .obj 3)]) (by decide +kernel)
/-- An instance of a subclass of str with the same text is another key. -/
theorem registerMulticall_wrong3 : ¬L0 (AddNames name1) (unseen "text of " registerMulticall) := no0 addNames_iff dN (tell []) (fS [(.obj 5, .obj 3)] [("text of 5", st "system.multicall")]) (by decide +kernel)

/-! ### _marshaled_dispatch -/
theorem marshaled_wrong {p : V → O → O → M V} (m : O) (w) (d : look dN (p (st "x") m none w (fS [])) ≠ look dN (marshaledA (st "x") m none w (fS []))) : ¬MarshaledLaw p := fun L => law_wrong (fun _ _ _ => marshaled_iff) dN _ _ d (L _ m _ none (arg_iff.2 rfl) _ _)
def reqA : A := ok (Dt.tupleV [Dt.tupleV [.int 1], st "f"])
def fault1 : A := .error (errorX "Fault" [])
/-- A dispatch_method is not used. -/
theorem marshaled_wrong1 : ¬MarshaledLaw (fun d _ p => marshaledA d none p) := marshaled_wrong (some (.obj 7)) (tell [reqA, ok (.int 5), okS "a", okS "b"]) (by decide +kernel)
/-- An answer that cannot be dumped is no Fault but an error of the server. -/
theorem marshaled_wrong2 : ¬MarshaledLaw (fun d m p => fun w s => match (call "loads" [d] [(cs "use_builtin_types", .int 2)] : M V) w s with | (.error e, s) => (.error e, s) | _ => marshaledA d m p w s) := marshaled_wrong none (tell [boom, okS "", okS "a", okS "b"]) (by decide +kernel)
/-- The answer is not put into a tuple. -/
theorem marshaled_wrong3 : ¬MarshaledLaw (fun d m p => relog "dumps" (fun c => { c with args := c.args.map fun a => ((tupleOf a).bind List.head?).getD a }) (marshaledA d m p)) := marshaled_wrong none (tell [reqA, ok (.int 5), okS "a", okS "b"]) (by decide +kernel)
/-- A KeyboardInterrupt ends the server. -/
theorem marshaled_wrong4 : ¬MarshaledLaw (fun d m _ => do respond (sd "self.encoding") (← tryX (answered d (m.getD .none)) ["Fault", "Exception"] onAny)) := marshaled_wrong none (tell [reqA, .error KI, ok (.obj 9), okS "c", okS "a", okS "b"]) (by decide +kernel)
/-- A Fault is told as the exception of its class, with the code 1. -/
theorem marshaled_wrong5 : ¬MarshaledLaw (fun d m _ => do respond (sd "self.encoding") (← tryX (answered d (m.getD .none)) ["BaseException"] (dumpExc "SimpleXMLRPCDispatcher"))) := marshaled_wrong none (tell [reqA, fault1, okS "a", okS "b"]) (by decide +kernel)
theorem marshaled_wrong6 : ¬MarshaledLaw (fun d m p => relog "encode" (fun c => { c with args := c.args.take 2 }) (marshaledA d m p)) := marshaled_wrong none (tell [reqA, ok (.int 5), okS "a", okS "b"]) (by decide +kernel)
theorem marshaled_wrong7 : ¬MarshaledLaw (fun d m p => relog "dumps" (fun c => { c with args := c.args.map fun a => if isMade a = true then madeTwo "Fault" (.int 0) (st ":x") else a }) (marshaledA d m p)) := marshaled_wrong none (tell [boom, okS "", okS "a", okS "b"]) (by decide +kernel)

/-! ### The system methods -/
theorem listMethods_wrong {p : Nat → M V} (w s) (d : look dN (p 9 w s) ≠ look dN (listMethods 9 w s)) : ¬ListMethodsLaw p := fun L => law_wrong (fun _ _ _ => listMethods_iff) dN _ _ d (L.1 _ _ _)
def two : List (V × V) := [(st "b", .obj 1), (st "a", .obj 2)]
/-- The names of the instance are left out. -/
theorem listMethods_wrong1 : ¬ListMethodsLaw (fun n w s => listMethods n w (s.put [(cs "self.instance", .none)])) := listMethods_wrong (tell [ok (.bool true), ok (V.list [st "c"])]) (fS two [("self.instance", .obj 3)]) (by decide +kernel)
theorem listMethods_wrong2 : ¬ListMethodsLaw (fun _ => do return V.list ((← dictA "self.funcs" "SimpleXMLRPCDispatcher").map Prod.fst)) := listMethods_wrong (tell []) (fS two) (by decide +kernel)
/-- A name that funcs and the instance have is there twice. -/
theorem listMethods_wrong3 : ¬ListMethodsLaw (fun n => do let r ← listMethods n; match listOf r with | some (a :: l) => return V.list (a :: a :: l) | _ => return r) := listMethods_wrong (tell [ok (.bool true), ok (V.list [st "a"])]) (fS two [("self.instance", .obj 3)]) (by decide +kernel)
/-- An instance with a _dispatch is listed by dir. -/
theorem listMethods_wrong4 : ¬ListMethodsLaw (fun _ => do
    let f ← dictA "self.funcs" "SimpleXMLRPCDispatcher"
    let _ ← call "hasattr" [← sd "self.instance", st "_listMethods"]
    sortedM (← overA addTo (← publicOf (← sd "self.instance")) (f.map Prod.fst))) := listMethods_wrong (tell [ok (.bool false), ok (.bool true)]) (fS two [("self.instance", .obj 3)]) (by decide +kernel)
/-- A list as a name is passed over. -/
theorem listMethods_wrong5 : ¬ListMethodsLaw (fun n => tryX (listMethods n) ["TypeError"] fun _ => return V.list [st "a", st "b"]) := listMethods_wrong (tell [ok (.bool true), ok (V.list [.nil])]) (fS two [("self.instance", .obj 3)]) (by decide +kernel)
theorem signature_wrong {p : V → M V} (k) (d : look [] (p k (tell []) (fS [])) ≠ look [] (methodSignature k (tell []) (fS []))) : ¬SignatureLaw p := fun L => off [] (L k _ _) d
theorem signature_wrong1 : ¬SignatureLaw (fun _ => return st "undef") := signature_wrong .none (by decide +kernel)
theorem signature_wrong2 : ¬SignatureLaw (fun k => do let r ← getIn "self.funcs" "SimpleXMLRPCDispatcher" k; if r = none then raise attrE else methodSignature k) := signature_wrong (st "a") (by decide +kernel)
theorem signature_wrong3 : ¬SignatureLaw (fun k => do let _ ← strM k; methodSignature k) := signature_wrong (.obj 1) (by decide +kernel)
theorem methodHelp_wrong {p : Nat → V → M V} (k w s) (d : look dN (p 9 k w s) ≠ look dN (methodHelp 9 k w s)) : ¬MethodHelpLaw p := fun L => law_wrong (fun _ _ _ => methodHelp_iff) dN _ _ d (L.1 _ k _ _)
def onI : S := fS two [("self.instance", .obj 3), ("self.allow_dotted_names", .bool false)]
/-- The instance is asked first. -/
theorem methodHelp_wrong1 : ¬MethodHelpLaw (fun n k w s => methodHelp n k w { s with attrs := fun m => if m = cs "self.funcs" then some (dictV []) else s.attrs m }) := methodHelp_wrong (st "a") (tell []) onI (by decide +kernel)
/-- An attribute that is not there is an error. -/
theorem methodHelp_wrong2 : ¬MethodHelpLaw (fun n k => do
    let _ ← getIn "self.funcs" "SimpleXMLRPCDispatcher" k
    let _ ← call "hasattr" [← sd "self.instance", st "_methodHelp"]
    let _ ← call "hasattr" [← sd "self.instance", st "_dispatch"]
    docOf (← resolved n k)) := methodHelp_wrong (st "c") (tell [ok (.bool false), ok (.bool false), .error attrE]) onI (by decide +kernel)
/-- An unknown name is an error. -/
theorem methodHelp_wrong3 : ¬MethodHelpLaw (fun n k => do let r ← methodHelp n k; if r = st "" then keyErr k else return r) := methodHelp_wrong (st "c") (tell []) (fS two) (by decide +kernel)
/-- None is written for a method without a text. -/
theorem methodHelp_wrong4 : ¬MethodHelpLaw (fun n k => do let r ← methodHelp n k; if r = st "" then return st "None" else return r) := methodHelp_wrong (st "c") (tell []) (fS two) (by decide +kernel)
theorem methodHelp_wrong5 : ¬MethodHelpLaw (fun n k w s => methodHelp n k w (s.put [(cs "self.allow_dotted_names", .bool true)])) := methodHelp_wrong (st "c.d") (tell [ok (.bool false), ok (.bool false), ok (.obj 4)]) onI (by decide +kernel)
theorem multicall_wrong {p : Nat → V → M V} (l w) (d : look dN (p 9 l w (fS [])) ≠ look dN (multicall 9 l w (fS []))) : ¬MulticallLaw p := fun L => law_wrong (fun _ _ _ => multicall_iff) dN _ _ d (L.1 _ l _ _)
def callOf (n : String) : V := dictV [(st "methodName", st n), (st "params", Dt.tupleV [.int 1])]
def twoCalls : V := V.list [callOf "a", callOf "b"]
def collect (f : V → V) (h : X → M V) (n : Nat) (l : V) : M V := do return V.list (← forA l (fun c r => do
    let name ← partOf c "methodName"
    let params ← partOf c "params"
    return r ++ [← tryX (do return f (← call "self._dispatch" [name, params])) ["Fault", "BaseException"] h]) n [])
/-- An answer is not in a list of its own, and looks like a fault when it is a dict. -/
theorem multicall_wrong1 : ¬MulticallLaw (collect id faultPart) := multicall_wrong twoCalls (tell [ok (.int 1), ok (.int 2)]) (by decide +kernel)
/-- The first failure ends the others. -/
theorem multicall_wrong2 : ¬MulticallLaw (collect (fun v => V.list [v]) raise) := multicall_wrong twoCalls (tell [boom]) (by decide +kernel)
/-- A Fault has the code 1. -/
theorem multicall_wrong3 : ¬MulticallLaw (collect (fun v => V.list [v]) fun e => do return dictV [(st "faultCode", .int 1), (st "faultString", .str (← twoTexts e))]) := multicall_wrong twoCalls (tell [fault1, ok (.int 9), ok (st "m"), ok (.int 2)]) (by decide +kernel)
theorem multicall_wrong4 : ¬MulticallLaw (fun n l => do let r ← multicall n l; return V.list ((listOf r).getD []).reverse) := multicall_wrong twoCalls (tell [ok (.int 1), ok (.int 2)]) (by decide +kernel)
/-- A call without a name is a fault among the results. -/
theorem multicall_wrong5 : ¬MulticallLaw (fun n l => tryX (multicall n l) ["KeyError"] fun _ => return V.list [dictV [(st "faultCode", .int 1), (st "faultString", st "KeyError")]]) := multicall_wrong (V.list [dictV []]) (tell []) (by decide +kernel)

/-! ### _dispatch -/
def args1 : V := Dt.tupleV [.int 1, .int 2]
theorem dispatch_wrong {p : Nat → V → V → M V} (name params : V) (w s) (d : look dN (p 9 name params w s) ≠ look dN (dispatch 9 name params w s)) : ¬Ln DispatchAt p := noN dispatch_iff 9 name params dN w s d
/-- The parameters go to the function as one tuple. -/
theorem dispatch_wrong1 : ¬Ln DispatchAt (fun n k p => dispatch n k (Dt.tupleV [p])) := dispatch_wrong (st "a") args1 (tell []) (fS two) (by decide +kernel)
/-- The instance goes before the functions. -/
theorem dispatch_wrong2 : ¬Ln DispatchAt onInstance := dispatch_wrong (st "a") args1 (tell [ok (.bool true)]) onI (by decide +kernel)
/-- An AttributeError of the called method is taken for a method that is not there. -/
theorem dispatch_wrong3 : ¬Ln DispatchAt (fun n k p => tryX (dispatch n k p) ["AttributeError"] fun _ => unsupported k) := dispatch_wrong (st "a") args1 (tell [.error attrE]) (fS two) (by decide +kernel)
/-- A function None is passed over, and the instance asked. -/
theorem dispatch_wrong4 : ¬Ln DispatchAt (fun n k p => do match ← getIn "self.funcs" "SimpleXMLRPCDispatcher" k with | some f => (if f = .none then onInstance n k p else starCall n f p) | none => onInstance n k p) := dispatch_wrong (st "a") args1 (tell [ok (.bool true)]) (fS [(st "a", .none)] [("self.instance", .obj 3)]) (by decide +kernel)
/-- `'...%s...' % method` with a tuple as method is written whole. -/
theorem dispatch_wrong5 : ¬Ln DispatchAt (fun n k p => if k = Dt.tupleV [st "a", st "b"] then raise ⟨[cs "Exception", cs "BaseException", cs "object"], cs "method \"('a', 'b')\" is not supported"⟩ else dispatch n k p) := dispatch_wrong (Dt.tupleV [st "a", st "b"]) args1 (tell []) (fS two) (by decide +kernel)
/-- The exception is a Fault. -/
theorem dispatch_wrong6 : ¬Ln DispatchAt (fun n k p => tryX (dispatch n k p) ["Exception"] fun _ => raise (errorX "Fault" [])) := dispatch_wrong (st "c") args1 (tell []) (fS two) (by decide +kernel)
/-- Dots are always allowed. -/
theorem dispatch_wrong7 : ¬Ln DispatchAt (fun n k p w s => dispatch n k p w (s.put [(cs "self.allow_dotted_names", .bool true)])) := dispatch_wrong (st "c.d") args1 (tell [ok (.bool false), ok (.obj 4)]) onI (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
