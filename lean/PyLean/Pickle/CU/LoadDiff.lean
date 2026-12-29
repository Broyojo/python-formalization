import PyLean.Pickle.CU.CallsDiff
import PyLean.Pickle.CU.Load

/-! The handler of `difftest/pickle_uobj_diff.py`: operations on one `Unpickler`, and `pickle.load` and `pickle.loads`. All opcodes run here, through the table of `Load.lean`; those that have no mirror in `Pickle/CU` are short versions for right input. -/

namespace PyLean.Pickle.CU.L
open Lean PyLean PyLean.Pickle.CU.O
open PyLean.Pickle.CW hiding W

def log (l : List Json) (w : W) : W := { w with log := w.log.push (Json.arr l.toArray) }
/-- The objects 0 to 8 -/
def base : List Ob := [.none, .cls "Y", .fn, .cls "A", .cls "B", .int 5, .inst C.longName [], .module "mm", .module "nn"]
def str (t : String) (w : W) : Nat × W := new (.str (t.toList.map Char.toNat)) w
def textOf (w : W) (o : Nat) : Option String := match get w o with | .str c => some (String.ofList (c.map Char.ofNat)) | _ => none

/-! The file: `view false` is an object of the class Buf, which logs. -/
structure File where
  missing : List String
  raising : Option String
  hook : Option String
  wrap : Bool
/-- A call of `load` or `__init__` from inside: the unpickler is running, and it has a file or not. -/
def nested (k name : String) (file : Bool) (w : W) : W :=
  let u : U := { newU with read := if file then some 0 else Option.none, running := true }
  let e := if k = "load" then (loadMethod (failU stuck) name u w).1.map fun _ => ()
    else (init (fun u s => (u, s)) (fun _ => failU stuck) ⟨fun _ _ => failU stuck, fun _ => failU stuck⟩ 0 {} u w).1
  log ["nested", resJ (e.map fun _ => Json.null)] w
def IOF (f : File) (name : String) : IO W :=
  let give (n : Nat) (w : W) : Nat × W :=
    let b := (w.data.drop w.pos).take n
    let w := { w with pos := w.pos + b.length }
    let w := match f.hook with | some "read-load" => nested "load" name true w | some "read-init" => nested "init" name true w | _ => w
    new (if f.wrap then .view false b else .bytes b) w
  let bytes (w : W) (o : Nat) : Bytes := match get w o with | .bytes b | .view _ b => b | _ => []
  { bytesOf := fun o w => bytes w o, isBytes := fun _ => !f.wrap
    getBuf := fun o p w => match get w o with
      | .view _ b => (.ok b.length, p, log ["buf"] w)
      | .bytes b => (.ok b.length, p, w)
      | x => (.error (D.pyE "TypeError" ("a bytes-like object is required, not '" ++ tyName x ++ "'")), p, w)
    release := fun o p w => (p, match get w o with | .view _ _ => log ["release"] w | _ => w)
    read := fun _ n p w => let x := give n w; (.ok x.1, p, x.2)
    readline := fun _ p w => let x := give (match (w.data.drop w.pos).findIdx? (· = 10) with | some i => i + 1 | none => w.data.length) w; (.ok x.1, p, x.2)
    peek := fun _ _ p w => (.error stuck, p, w), readinto := fun _ _ p w => (.error stuck, p, w), asSsize := fun _ => .error stuck
    typeRepr := fun _ p w => (.ok "<class 'm.Buf'>", p, w), newBytes := fun b => new (.bytes b), newByteArray := fun b => new (.barr b), notImplemented := fun _ => false }

/-! `find_class` -/
def attr (o : Nat) (n : String) (w : W) : Except Exc Nat := match get w o, n with
  | .module "mm", "Y" => .ok 1 | .module "mm", "f" => .ok 2 | .module "mm", "A" => .ok 3 | .module "nn", "Y" => .ok 1 | .cls "A", "B" => .ok 4 | .cls "B", "n" => .ok 5
  | .module "nn", "boom" => .error (.user 3)
  | .module m, _ => .error (.py (.named "AttributeError" ("module '" ++ m ++ "' has no attribute '" ++ n ++ "'")))
  | .cls c, _ => .error (.py (.named "AttributeError" ("type object '" ++ c ++ "' has no attribute '" ++ n ++ "'")))
  | x, _ => .error (.py (.named "AttributeError" ("'" ++ tyName x ++ "' object has no attribute '" ++ n ++ "'")))
def names : List ((String × String) × List Nat × Nat) := [(("mm", "bad"), [], 5), (("mm", "badlong"), [], 6)]
/-- `interned` holds here the strings whose `__repr__` raises. -/
def FF : FEnv W := {
  audit := fun m n p w => (if textOf w n = some "audit" then .error (.user 5) else .ok (), p, log ["audit", showO w m, showO w n] w)
  nameMap := fun m n p w =>
    let pair (f : W → Nat × W) (g : W → Nat × W) := let a := f w; let b := g a.2; let c := new (.tuple [a.1, b.1]) b.2; ((.ok (some c.1) : Except Exc (Option Nat)), p, c.2)
    match get w m, get w n with
    | .list _, _ | _, .list _ => (.error (D.pyE "TypeError" "cannot use 'tuple' as a dict key (unhashable type: 'list')"), p, w)
    | _, _ => match textOf w m, textOf w n with
      | some "mm", some "old" => pair (str "nn") (str "Y")
      | some "mm", some "olddot" => pair (str "mm") (str "A.B")
      | some "mm", some "one" => let a := str "mm" w; let c := new (.tuple [a.1]) a.2; (.ok (some c.1), p, c.2)
      | some "mm", some "pair" => pair (str "mm") (fun w => (5, w))
      | some "mm", some "long" => pair (fun w => (6, w)) (str "x")
      | some a, some b => (.ok ((names.find? (·.1 = (a, b))).map (·.2.2)), p, w)
      | _, _ => (.ok none, p, w)
  importMap := fun m p w => match get w m with
    | .list _ => (.error stuck, p, w)
    | _ => match textOf w m with
      | some "oldm" => let x := str "mm" w; (.ok (some x.1), p, x.2)
      | some "badm" => (.ok (some 5), p, w)
      | some "badl" => (.ok (some 6), p, w)
      | _ => (.ok none, p, w)
  tupleOf := fun _ => none, isText := fun _ => false, typeName := fun _ => ""
  importMod := fun m p w => (match textOf w m with
    | some "mm" => .ok 7
    | some "nn" => .ok 8
    | some "" => .error (.py (.valueError "Empty module name"))
    | some n => .error (D.pyE "ModuleNotFoundError" ("No module named '" ++ n ++ "'"))
    | none => .error (D.pyE "TypeError" "module name must be a string"), p, w)
  dotted := fun n p w => match textOf w n with
    | some t => let r := (t.splitOn ".").foldl (fun (r : List Nat × W) x => let y := str x r.2; (r.1 ++ [y.1], y.2)) ([], w); (.ok r.1, p, r.2)
    | none => (.error (D.pyE "TypeError" ("must be str, not " ++ tyName (get w n))), p, w)
  attrPath := fun m l p w => (l.foldl (fun r n => r.bind fun o => attr o ((textOf w n).getD "") w) (.ok m), p, w)
  getAttr := fun m n p w => (match textOf w n with | some t => attr m t w | none => .error (D.pyE "TypeError" ("attribute name must be string, not '" ++ tyName (get w n) ++ "'")), p, w)
  repr := fun o p w => (if w.interned.contains o then .error (.user 6) else .ok ("'" ++ (textOf w o).getD "" ++ "'"), p, w) }
def find (m n : Nat) : M W Nat := fun u w =>
  -- A pair of the mapping is made when it is looked up; its views are those of the world after that.
  let E := { FF with nameMap := fun m n p w => FF.nameMap m n p w }
  let w1 := (FF.nameMap m n u.pub (FF.audit m n u.pub w).2.2).2.2
  let w2 := (FF.importMap m u.pub w1).2.2
  findClassMethod { E with tupleOf := fun o => match get w1 o with | .tuple l => some l | _ => none, isText := fun o => (textOf w2 o).isSome, typeName := fun o => tyName (get w2 o) } m n u w

/-! The opcodes -/
def EC (w : W) : Env W := { C.EE w with
  hasAttr := fun _ _ p w => (.ok false, p, w)
  callMethod := fun _ _ _ p w => let x := new (.inst "Y" []) w; (.ok x.1, p, x.2)
  callObj := fun c a p w => match get w c with
    | .fn => (.ok a, p, w)
    | .cls _ => let x := new (.inst "Y" []) w; (.ok x.1, p, x.2)
    | x => (.error (D.pyE "TypeError" ("'" ++ tyName x ++ "' object is not callable")), p, w)
  tpNew := fun _ _ _ p w => let x := new (.inst "Y" []) w; (.ok x.1, p, x.2) }
def withE (f : Env W → M W Unit) : M W Unit := fun u w => f (EC w) u w
def num (b : Bytes) : Int := ((String.ofList ((b.filter fun c => c = 45 ∨ 48 ≤ c ∧ c ≤ 57).map fun c => Char.ofNat c.toNat)).toInt?).getD 0
/-- Two's complement, little endian -/
def signed (b : Bytes) : Int := if b ≠ [] ∧ 2 * le b ≥ 256 ^ b.length then (le b : Int) - (256 : Int) ^ b.length else le b
def pushO (o : Ob) : M W Unit := pushNew (new o)
def chars (b : Bytes) : List Nat := match decodeUtf8SP b with | .ok l => l | .error _ => []
def fill (i : Nat) : M W Unit := fun u w =>
  let rec go : List Nat → List (Nat × Nat) → List (Nat × Nat)
    | k :: v :: l, d => go l (C.put w d k v)
    | _, d => d
  match u.stack.drop (u.stack.length - i) with
  | d :: r => (.ok (), { u with stack := d :: r }, C.setOb d (.dict (go (above i u) (C.ofDict w d))) w)
  | [] => underflow u w
def runF (I : IO W) (plain : Bool) (name : String) (arg : Option Nat) : M W Unit :=
  let into := readIntoFromFile I
  let skip := skipConsumed I
  let ff := readFromFile I skip into (setStringInput I)
  let rd := readN I (readImpl I ff)
  let rdInto := readInto I skip into
  let rl := readline I ff
  -- `persistent_load` may be the method of the base class.
  let E1 := { O.E true false with call1 := fun f pid p w => match f with
    | 100 => if plain then ((persistentLoad pid newU w).1, p, w) else (.ok pid, p, log ["pers", showO w pid] w)
    | 101 => (.ok pid, p, log ["attr", showO w pid] w)
    | _ => (.error (D.pyE "TypeError" "'int' object is not callable"), p, w) }
  let k := arg.getD 0
  let inst := fun c a => (fun u w => instantiate (EC w) c a u w : M W Nat)
  let app := fun x => withE fun E => doAppend E x
  let line (g : Bytes → M W Unit) : M W Unit := bindU rl fun n => fun u w => g (u.line.take (n - 1)) u w
  match name with
  | "load_none" => push 0
  | "load_binint" => bindU (rd 4) fun b => pushO (.int (signed b))
  | "load_binint1" => bindU (rd 1) fun b => pushO (.int (le b))
  | "load_binint2" => bindU (rd 2) fun b => pushO (.int (le b))
  | "load_int" => line fun b => pushO (if b = [48, 49] then .bool true else if b = [48, 48] then .bool false else .int (num b))
  | "load_long" => line fun b => pushO (.int (num b))
  | "load_counted_long" => bindU (rd k) fun b => bindU (rd (le b)) fun d => pushO (.int (signed d))
  | "load_float" => loadFloat E1 rl
  | "load_binfloat" => loadBinfloat E1 rd
  | "load_counted_binbytes" => loadBinBytes I rd rdInto k
  | "load_counted_bytearray" => loadByteArray I rd rdInto
  | "load_next_buffer" => loadNextBuffer E1
  | "load_readonly_buffer" => loadReadonlyBuffer E1
  | "load_counted_binstring" => loadBinstring E1 rd k
  | "load_string" => loadString E1 rl
  | "load_unicode" => line fun b => pushO (.str (chars b))
  | "load_counted_binunicode" => bindU (rd k) fun b => bindU (rd (le b)) fun d => pushO (.str (chars d))
  | "load_counted_tuple" => fun u w => if u.stack.length < k then underflow u w else tupleFrom (u.stack.length - k) u w
  | "load_tuple" => bindU mark tupleFrom
  | "load_empty_list" => pushO (.list [])
  | "load_list" => bindU mark fun i u w => pushO (.list (above i u)) (cutTo i u) w
  | "load_empty_dict" => pushO (.dict [])
  | "load_dict" => bindU mark fun i u w =>
    let a := above i u
    bindU (pushO (.dict [])) (fun _ u w => fill (i + 1) { u with stack := a.reverse ++ u.stack } w) (cutTo i u) w
  | "load_empty_set" => pushO (.set [])
  | "load_additems" => withE fun E => loadAdditems E mark
  | "load_frozenset" => bindU mark fun i u w => pushO (.fset ((above i u).foldl (fun l x => if l.any (C.same w x) then l else l ++ [x]) [])) (cutTo i u) w
  | "load_obj" => withE fun E => loadObj E mark inst
  | "load_inst" => withE fun E => loadInst E E1.ascii mark rl find inst
  | "load_newobj" => withE fun E => loadNewobj E (newobjError E) (k = 1)
  | "load_global" => line fun m => line fun n => bindU (ask fun p w => let a := new (.str (chars m)) w; let b := new (.str (chars n)) a.2; (.ok (a.1, b.1), p, b.2)) fun x => bindU (find x.1 x.2) push
  | "load_stack_global" => bindU pop fun n => bindU pop fun m u w => if (textOf w m).isNone ∨ (textOf w n).isNone then failU (unp "STACK_GLOBAL requires str") u w else bindU (find m n) push u w
  | "load_append" => loadAppend app
  | "load_appends" => loadAppends mark app
  | "load_build" => withE fun E => loadBuild E 1000
  | "load_dup" => bindU top push
  | "load_binget" => bindU (rd 1) fun b => bindU (memoGet (le b)) push
  | "load_long_binget" => bindU (rd 4) fun b => bindU (memoGet (le b)) push
  | "load_get" => loadGet E1 rl memoGet
  | "load_mark" => fun u w => (.ok (), { u with marks := u.stack.length :: u.marks, markSet := true, fence := u.stack.length }, w)
  | "load_binput" => loadBinput rd memoPut
  | "load_long_binput" => loadLongBinput rd memoPut
  | "load_put" => line fun b => bindU top fun o => memoPut (num b).toNat o
  | "load_memoize" => loadMemoize memoPut
  | "load_pop" => fun u w => if u.marks.head? = some u.stack.length then bindU mark (fun _ u w => (.ok (), u, w)) u w else bindU pop (fun _ u w => (.ok (), u, w)) u w
  | "load_pop_mark" => bindU mark fun i u w => (.ok (), cutTo i u, w)
  | "load_setitem" => fun u w => fill (u.stack.length - 2) u w
  | "load_setitems" => bindU mark fill
  | "load_persid" => loadPersid E1 rl
  | "load_binpersid" => loadBinpersid E1
  | "load_reduce" => withE loadReduce
  | "load_proto" => bindU (rd 1) fun b u w => if le b ≤ 5 then (.ok (), { u with proto := le b }, w) else failU (.py (.valueError ("unsupported pickle protocol: " ++ toString (le b)))) u w
  | "load_frame" => loadFrame rd
  | "load_extension" => withE fun E => loadExtension E rd find k
  | "load_bool" => pushO (.bool (k = 1))
  | _ => failU stuck

/-- `cls`: where `persistent_load` comes from. 100 is the method of the class. -/
def env (f : File) (cls name : String) (data : Nat) : LEnv W × Nat :=
  let I := IOF f name
  let skip := skipConsumed I
  ({ getPers := fun p w => (match p.persAttr with | some a => .ok a | none => if cls = "prop" then .error (.user 4) else .ok 100, p, w)
     isUnp := fun e => match e with | .py (.named "UnpicklingError" _) => true | _ => false
     read := readN I (readImpl I (readFromFile I skip (readIntoFromFile I) (setStringInput I))), run := runF I (cls ≠ "meth"), skip }, data + 2)
def argsOf (j : Json) : Except String (Args × Option String) := do
  let fix := match j.getObjVal? "fix" with | .ok (.bool b) => some b | _ => none
  let b := D.optS j "buffers"
  return ({ fix, encoding := D.optS j "encoding", errors := D.optS j "errors", buffers := b.map fun k => if k = "None" then 0 else if k = "int" then 5 else 9 }, b)
def sets (b : Option String) : Sets W := {
  enc := setInputEncoding
  buffers := setBuffers 0 fun o p w => if o = 5 then (.error (D.pyE "TypeError" "'int' object is not iterable"), p, w)
    else if b = some "raise" then (.error (.user 88), p, log ["iter"] w) else (.ok 9, p, { log ["iter"] w with bufs := ["barr", "bytes"] }) }
def fileOf (j : Json) : Except String (File × Bytes) := do
  return (⟨← strs j "missing", D.optS j "raising", D.optS j "hook", ← (← j.getObjVal? "wrap").getBool?⟩, ← D.runs (← j.getObjVal? "data"))
def stream (f : File) (name : String) (data : Bytes) (_ : Nat) : M W Unit := fun u w =>
  setInputStream (fun n p w =>
    let w := log ["get", n] w
    let w := if n = "peek" then (match f.hook with | some "get-load" => nested "load" name false w | some "get-init" => nested "init" name false w | _ => w) else w
    (if f.raising = some n then .error (.user 66) else .ok (if n ∈ "peek" :: "readinto" :: f.missing then none else some 0), p, w)) u { w with data, pos := 0 }
/-- An object of `tp_alloc`: all fields are zero. -/
def raw : U := { newU with pub := ⟨⟨none, 0, 0, none⟩, none⟩, frame := some 0 }

def run (j : Json) : Except String Json := do
  let mut w : W := { objs := base.toArray }
  let m := str "mm" w
  let y := str "Y" m.2
  let t := new (.tuple [m.1, y.1]) y.2
  w := { t.2 with registry := [(1, t.1), (256, t.1), (65536, t.1)] }
  let cls ← (← j.getObjVal? "cls").getStr?
  let name := if cls = "long" then C.longName else "U"
  let noFile : File := ⟨[], none, none, false⟩
  let mut u := raw
  let mut f := noFile
  let mut n := 0
  let mut half := false
  let mut out : Array Json := #[]
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let op ← (← o.getObjVal? "op").getStr?
    match op with
    | "init" =>
      let (g, data) ← fileOf (← o.getObjVal? "file")
      let (a, b) ← argsOf o
      let z := init (clearU (IOF f name)) (stream g name data) (sets b) 0 a u w
      out := out.push (resJ (z.1.map fun _ => .null))
      u := z.2.1
      w := z.2.2
      f := g
      n := data.length
      half := !z.1.isOk && u.read.isSome
    | "load" =>
      if half then out := out.push "half" else
        let E := env f cls name n
        let z := loadMethod (load E.1 E.2) name u w
        out := out.push (resO z)
        u := z.2.1
        w := z.2.2
    | "find" =>
      let arg (k : String) (w : W) : Except String (Nat × W) := do
        match ← o.getObjVal? k with
        | .str s => return str s w
        | .arr #[.str s] => let x := str s w; return (x.1, { x.2 with interned := x.1 :: x.2.interned })
        | .arr _ => return new (.list []) w
        | _ => return (5, w)
      let a ← arg "m" w
      let b ← arg "n" a.2
      let z := find a.1 b.1 u b.2
      out := out.push (resO z)
      w := z.2.2
    | "call" =>
      let z := persistentLoad 0 u w
      out := out.push (resO z)
    | "pers" =>
      let v := match D.optS o "v" with | some "fn" => some 101 | some "int" => some 5 | _ => none
      u := { u with pub := { u.pub with persAttr := v } }
    | "del" => w := log ["gone"] (dealloc (clearU (IOF f name)) u w)
    | _ =>
      let (g, data) ← fileOf (← o.getObjVal? "file")
      let (a, b) ← argsOf o
      let E := env (if op = "loads" then noFile else g) "plain" name data.length
      let del := dealloc (clearU (IOF g name))
      let (r, w1) := if op = "loads" then
          let x := new (if g.wrap then .view false data else if g.raising.isSome then .int 5 else .bytes data) w
          loadsImpl (setStringInput (IOF g name)) (sets b) (load E.1 E.2) del x.1 a x.2
        else loadImpl (stream g name data) (sets b) (load E.1 E.2) del 0 a w
      out := out.push (resJ (r.map (showO w1)))
      w := w1
  return Json.arr #[Json.arr out, Json.arr w.log]
end PyLean.Pickle.CU.L
