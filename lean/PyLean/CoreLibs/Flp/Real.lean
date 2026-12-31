import PyLean.CoreLibs.Flp.Model
import PyLean.CoreLibs.Blt.EnvDiff

/-! The world of the difftest difftest/corelibs_flp.py: an object is its place in the table of the case. -/

namespace PyLean.CoreLibs.Flp.Real

abbrev O := Nat
/-- What `__eq__()` of a stand-in does: an answer, an exception, or a change of a fast local of a frame before it says False -/
inductive Eq | no | yes | raise (e : Nat) | poke (f i : Nat) (v : Option O)
/-- name: a str that is a name of a variable, the same object as there; ssub: a subclass of str with `__eq__` and `__hash__`; obj: an object with the hash of a text, or one that raises; dict: with the kind 0 for dict, 1 a subclass, 2 its keys() raises, 3 its keys() gives a list, 4 its `__getitem__()` raises -/
inductive Val
  | none | bool (b : Bool) | ni | int (n : Int) | str (t : String) | ssub (t : String) (eq : Eq) | obj (hash : Except Nat String) (eq : Eq) (repr : Option Nat) | list | cell | frame | proxy (f : O)
  | dict (l : List (O × O)) (kind arg : Nat) (keys : List O)
structure Out where
  tab : List Val
  code : List (O × List O × List Nat)
  log : List String := []
abbrev R := St O Out
abbrev X := Exc O

def valOf (o : O) (s : R) : Val := s.out.tab.getD o .none
def note (t : String) (s : R) : R := { s with out := { s.out with log := t :: s.out.log } }
/-- The exception number k of the table of exceptions -/
def raised (k : Nat) : X := .out (1000 + k)
def typeName : Val → String
  | .none => "NoneType" | .bool _ => "bool" | .ni => "NotImplementedType" | .int _ => "int" | .str _ => "str" | .ssub .. => "SSub" | .obj .. => "Obj" | .list => "list" | .cell => "cell" | .frame => "frame" | .proxy _ => "FrameLocalsProxy" | .dict _ 0 _ _ => "dict" | .dict .. => "DSub"
def textHash (t : String) : Int := t.toList.foldl (fun n c => n * 1114112 + c.toNat + 1) 7
/-- hash() without the call of a `__hash__()` that is logged; an unhashable object is a TypeError. -/
def hashOf (v : Val) : Except X Int := match v with
  | .str t => .ok (textHash t) | .ssub t _ => .ok (textHash t) | .obj (.ok t) _ _ => .ok (textHash t) | .obj (.error k) _ _ => .error (raised k)
  | .int n => .ok (-1 - n.natAbs * 2 - (if n < 0 then 1 else 0)) | .none => .ok 1 | .bool b => .ok (if b then -3 else -1) | .ni => .ok 2 | .cell => .ok 3 | .frame => .ok 4
  | v => .error (.msg "TypeError" (cs s!"unhashable type: '{typeName v}'"))
def hash (o : O) (s : R) : Except X Int × R := match valOf o s with
  | .ssub t e => (hashOf (.ssub t e), note s!"hash {o}" s)
  | .obj h e r => (hashOf (.obj h e r), note s!"hash {o}" s)
  | v => (hashOf v, s)
def ask (o other : O) (e : Eq) (s : R) : Except X Bool × R :=
  let s := note s!"eq {o} {other}" s
  match e with
  | .no => (.ok false, s) | .yes => (.ok true, s) | .raise k => (.error (raised k), s)
  | .poke f i v => (.ok false, s.on f fun r => { r with fast := r.fast.set i v })
/-- a == b, as PyObject_RichCompareBool() does it: a subclass on the right side is asked first. -/
def eqv (a b : O) (s : R) : Except X Bool × R := if a = b then (.ok true, s) else match valOf a s, valOf b s with
  | .str _, .ssub _ e => ask b a e s
  | .ssub _ e, _ => ask a b e s
  | .obj _ e _, _ => ask a b e s
  | _, .ssub _ e => ask b a e s
  | _, .obj _ e _ => ask b a e s
  | .str t, .str u => (.ok (t == u), s)
  | .int n, .int m => (.ok (n == m), s)
  | .int n, .bool m => (.ok (n == if m then 1 else 0), s)
  | .bool n, .int m => (.ok (m == if n then 1 else 0), s)
  | .proxy f, .proxy g => (.ok (f == g), s)
  | .list, .list => (.ok true, s)
  | _, _ => (.ok false, s)
def known (o : O) (s : R) : Int := match hashOf (valOf o s) with | .ok h => h | .error _ => 0
/-- The search in a dict for a key whose hash is known -/
def look (key : O) (h : Int) : List (O × O) → Nat → R → Except X (Option Nat) × R
  | [], _, s => (.ok none, s)
  | (k, _) :: d, j, s =>
    if known k s ≠ h then look key h d (j + 1) s else match eqv k key s with
    | (.error e, s) => (.error e, s)
    | (.ok true, s) => (.ok (some j), s)
    | (.ok false, s) => look key h d (j + 1) s
def find (d : List (O × O)) (key : O) (s : R) : Except X (Option Nat) × R := match hash key s with
  | (.error e, s) => (.error e, s)
  | (.ok h, s) => look key h d 0 s
def insertAll : List (O × O) → List (O × O) → R → Except X (List (O × O)) × R
  | [], d, s => (.ok d, s)
  | (k, v) :: l, d, s => match look k (known k s) d 0 s with
    | (.error e, s) => (.error e, s)
    | (.ok r, s) => insertAll l (dictPut d r k v) s
/-- dict_equal(a, b) -/
def equalItems (b : List (O × O)) : List (O × O) → R → Except X Bool × R
  | [], s => (.ok true, s)
  | (k, v) :: l, s => match look k (known k s) b 0 s with
    | (.error e, s) => (.error e, s)
    | (.ok r, s) => match r.bind fun j => b[j]? with
      | none => (.ok false, s)
      | some (_, w) => match eqv w v s with
        | (.error e, s) => (.error e, s)
        | (.ok true, s) => equalItems b l s
        | (.ok false, s) => (.ok false, s)
def noKeys (o : O) (s : R) : X := .msg "AttributeError" (cs s!"'{typeName (valOf o s)}' object has no attribute 'keys'")
/-- An answer True, False is the object 1, 2 of the table. -/
def compare (d : List (O × O)) (o : O) (op : Nat) (s : R) : Except X O × R := match valOf o s with
  | .dict l kind _ _ =>
    if op = 2 ∨ op = 3 then
      let (a, b) := if kind = 0 then (d, l) else (l, d)
      let r := if a.length ≠ b.length then (.ok false, s) else equalItems b a s
      match r with
      | (.error e, s) => (.error e, s)
      | (.ok r, s) => (.ok (if r = (op = 2 : Bool) then 1 else 2), s)
    else (.error (.msg "TypeError" (cs s!"'{["<", "<=", "", "", ">", ">="].getD op ""}' not supported between instances of 'dict' and '{typeName (valOf o s)}'")), s)
  | _ => (.ok 3, s)

def world : Nat → World O Out → World O Out
  | 0, W => W
  | n + 1, W =>
    let V := world n W
    let repr (o : O) (s : R) : Except X T × R := match valOf o s with
      | .none => (.ok (cs "None"), s) | .bool b => (.ok (cs (if b then "True" else "False")), s) | .int n => (.ok (cs (toString n)), s) | .str t => (.ok (cs (Blt.EnvDiff.reprStr t)), s) | .ssub t _ => (.ok (cs (Blt.EnvDiff.reprStr t)), s) | .list => (.ok (cs "[]"), s)
      | .obj _ _ none => (.ok (cs s!"<o{o}>"), note s!"repr {o}" s) | .obj _ _ (some k) => (.error (raised k), note s!"repr {o}" s)
      | .proxy f => match repr_ V o f s with | (.ok (.str t), s) => (.ok t, s) | (.ok _, s) => (.ok (cs "?"), s) | (.error e, s) => (.error e, s)
      | v => (.ok (cs (typeName v)), s)
    { W with
      repr := repr
      reprDict := fun d s =>
        let rec go : List (O × O) → List String → R → Except X T × R
          | [], acc, s => (.ok (cs ("{" ++ ", ".intercalate acc ++ "}")), s)
          | (k, v) :: l, acc, s => match repr k s with
            | (.error e, s) => (.error e, s)
            | (.ok a, s) => match repr v s with
              | (.error e, s) => (.error e, s)
              | (.ok b, s) => go l (acc ++ [String.ofList a ++ ": " ++ String.ofList b]) s
        go d [] s }
/-- The name of the class as %T gives it -/
def name (v : Val) : T := cs (match v with | .obj .. => "odd.Obj" | .ssub .. => "odd.SSub" | .dict _ (_ + 1) _ _ => "odd.DSub" | v => typeName v)
/-- The table and the codes of a case do not change. -/
def base (tab : List Val) (code : List (O × List O × List Nat)) : World O Out :=
  let val (o : O) : Val := tab.getD o .none
  { none := 0
    names := fun f => ((code.lookup f).getD ([], [])).1
    kinds := fun f => ((code.lookup f).getD ([], [])).2
    nameHash := fun o => match hashOf (val o) with | .ok h => h | .error _ => 0
    isCell := fun o => match val o with | .cell => true | _ => false
    immortal := fun o => match val o with | .none => true | .bool _ => true | .ni => true | .int n => decide (0 ≤ n ∧ n ≤ 100) | _ => false
    isFrame := fun o => match val o with | .frame => true | _ => false
    proxy := fun o => match val o with | .proxy f => some f | _ => none
    isDict := fun o => match val o with | .dict .. => true | _ => false
    typeName := fun o => name (val o)
    isKeyError := fun e => e = 1001 ∨ e = 1002
    hash := hash
    eq := eqv
    repr := fun _ s => (.ok (cs "TOO DEEP"), s)
    find := find
    keys := fun o s => match valOf o s with
      | .dict _ 2 k _ => (.error (raised k), note s!"keys {o}" s)
      | .dict _ 3 _ l => (.ok l, note s!"keys {o}" s)
      | .dict l _ _ _ => (.ok (l.map (·.1)), s)
      | _ => (.error (noKeys o s), s)
    item := fun o key s => match valOf o s with
      | .dict _ 4 k _ => (.error (raised k), note s!"item {o} {key}" s)
      | .dict l _ _ _ => match hash key s with
        | (.error (.msg _ t), s) => (.error (.msg "TypeError" (cs "cannot use '" ++ name (val key) ++ cs "' as a dict key (" ++ t ++ cs ")")), s)
        | (.error e, s) => (.error (if e = raised 3 then .msg "TypeError" (cs "cannot use '" ++ name (val key) ++ cs "' as a dict key (d)") else e), s)
        | (.ok h, s) => match look key h l 0 s with
        | (.error e, s) => (.error e, s)
        | (.ok r, s) => match r.bind fun j => l[j]? with | some (_, v) => (.ok v, s) | none => (.error (.key key), s)
      | _ => (.ok 0, s)
    update := fun d o s => match valOf o s with
      | .dict l kind _ _ => if d = [] ∧ kind = 0 then (.ok l, s) else insertAll l d s
      | _ => (.error (noKeys o s), s)
    compare := compare
    reprDict := fun _ s => (.ok (cs "TOO DEEP"), s) }
def real (tab : List Val) (code : List (O × List O × List Nat)) : World O Out := world 6 (base tab code)
end PyLean.CoreLibs.Flp.Real
