import PyLean.DiffCore
import PyLean.CoreLibs.Rsc.Model

/-! Difftest of Rsc, difftest/corelibs_rsc.py: the answers of the stand-ins come in the order of the calls; an object is named by its label, "s" with numbers is a text and "b" with numbers are bytes. -/

namespace PyLean.CoreLibs.Rsc.Diff
open Lean PyLean PyLean.Diff
structure Ans where
  obj : String
  num : Int
  exc : Option String
  flags : Nat
  count : Int
structure Out where
  log : List String
  rest : List Ans
abbrev D := St String Out
def opt (t : String) : Option String := if t = "NULL" then none else some t
def s' (x : Option String) : String := x.getD "NULL"
def nums (c : Char) (t : String) : Option (List Nat) := match t.toList with
  | [x] => if x = c then some [] else none
  | x :: y :: l => if x = c ∧ y.isDigit then some (((String.ofList (y :: l)).splitOn ",").map fun x => x.toNat!) else none
  | _ => none
def hexed (t : Str) : String := "s" ++ ",".intercalate (t.map toString)
def bytes (t : List Nat) : String := "b" ++ ",".intercalate (t.map toString)
def showE : Option (Exc String) → String
  | none => "NULL"
  | some (.obj o) => o
  | some (.new c t) => "new:" ++ (match c with | .valueError => "ValueError" | .systemError => "SystemError" | .runtimeError => "RuntimeError" | .typeError => "TypeError" | .syntaxError => "SyntaxError") ++ ":" ++ hexed t
def tell (name : String) (args : List String) (s : Out) : Out := { s with log := s.log ++ [s!"{name}({" ".intercalate args})"] }
def ask (name : String) (args : List String) (s : D) : Ans × D :=
  let (a, rest) : Ans × List Ans := match s.out.rest with | a :: l => (a, l) | [] => (⟨"NULL", -1, some "no more answers", 0, 0⟩, [])
  (a, { exc := a.exc.map .obj, flags := a.flags, count := a.count, out := { tell name (args ++ [showE s.exc, toString s.flags, toString s.count]) s.out with rest := rest } })
def b2 (b : Bool) : String := if b then "1" else "0"
abbrev Infos := List (String × String × String × Int)
/-- The world of a case, from what the test tells of each object -/
def world (infos : Infos) (magic : Int) (builtin anon : String) : World String Out :=
  let kind (o : String) : String := ((infos.lookup o).map (·.1)).getD "other"
  let data (o : String) : String := ((infos.lookup o).map (·.2.1)).getD ""
  let n3 (o : String) : Int := ((infos.lookup o).map (·.2.2)).getD 0
  let ptr (name : String) (args : List String) (s : D) : Option String × D := let r := ask name args s; (opt r.1.obj, r.2)
  let num (name : String) (args : List String) (s : D) : Int × D := let r := ask name args s; (r.1.num, r.2)
  let look (name : String) (args : List String) (s : D) : Got String × D := let r := ask name args s; (if r.1.num < 0 then .bad else match opt r.1.obj with | none => .missing | some o => .found o, r.2)
  {
    ptr := fun c s => match c with
      | .newArena => ptr "newarena" [] s
      | .fromC o => ptr "fromc" [o] s
      | .lit t => ptr "lit" [hexed t] s
      | .decode o => ptr "decode" [o] s
      | .parse t n st fl a m => ptr "parse" [t, n, toString st, b2 fl, a, s' m] s
      | .parseFile p n st fl a => ptr "parsefile" [p, n, toString st, b2 fl, a] s
      | .compile m n fl o a x => ptr "compile" [m, n, b2 fl, toString o, a, s' x] s
      | .treeOf m => ptr "treeof" [m] s
      | .import_ m n => ptr "import" [hexed m, hexed n] s
      | .register f co src n => ptr "register" [f, co, src, n] s
      | .eval co g l => ptr "eval" [co, g, s' l] s
      | .sub o i j => ptr "sub" [o, toString i, toString j] s
      | .format a o b => ptr "format" [hexed a, o, hexed b] s
      | .main => ptr "main" [] s
      | .reopen n => ptr "reopen" [n] s
      | .loaderType n => ptr "loadertype" [hexed n] s
      | .loader t n => ptr "loader" [t, n] s
      | .readLast p => ptr "readlast" [p] s
      | .newBytes l => ptr "newbytes" [bytes l] s
    num := fun c s => match c with
      | .contains d k => num "contains" [d, hexed k] s
      | .setItem d k v => num "setitem" [d, hexed k, v] s
      | .pop d k => num "pop" [d, hexed k] s
      | .preprocess m n o a only x => num "preprocess" [m, n, toString o, a, b2 only, s' x] s
      | .audit co => num "audit" [co] s
      | .flush f => num "flush" [f] s
      | .tail n e => num "tail" [n, e] s
      | .readLong p => num "readlong" [p] s
      | .tell p => num "tell" [p] s
    look := fun c s => match c with | .sys k => look "sys" [hexed k] s | .item d k => look "item" [d, hexed k] s
    utf8 := fun o s => let r := ask "utf8" [o] s; (nums 'b' r.1.obj, r.2)
    buffer := fun o s => let r := ask "buffer" [o] s; (nums 'b' r.1.obj, r.2)
    read2 := fun p s => let r := ask "fread" [p] s; ((nums 'b' r.1.obj).getD [], r.2)
    eff := fun e s => match e with | .free a => tell "free" [a] s | .fclose p => tell "fclose" [p] s | .cstderr t => tell "cstderr" [hexed t] s | .rewind p => tell "rewind" [p] s | .release o => tell "release" [o] s
    print := fun s => let r := ask "pyerrprint" [] s; (r.1.num ≠ 0, r.2)
    kind := fun o => match kind o with | "str" => .str | "bytes" => .bytes | "bytearray" => .bytearray | "buffer" => .buffer | _ => .other
    bytesOf := fun o _ => (nums 'b' (data o)).getD []
    textOf := fun o => (nums 's' (data o)).getD []
    isDict := fun o => kind o = "dict"
    isCode := fun o => kind o = "code"
    callable := fun o _ => kind o = "function"
    coFlags := fun o => (n3 o).toNat
    dictOf := fun _ => "dict0"
    builtins := fun _ => builtin
    anon := anon
    magic := magic }
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let str (k : String) := do (← get k).getStr?
  let int (k : String) := do (← get k).getInt?
  let infos ← (← arr (← get "infos")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, ← p[1]!.getStr?, ← p[2]!.getStr?, ← p[3]!.getInt?)
  let magic ← int "magic"
  let builtin ← str "builtins"
  let anon ← str "anon"
  let W := world infos magic builtin anon
  let args ← (← get "args").getArr?
  let arg (i : Nat) : String := (args[i]!.getStr?).toOption.getD "NULL"
  let n ← int "n"; let m ← int "m"; let fl := (← int "fl") ≠ 0
  let answers ← (← arr (← get "answers")).mapM fun a => do let a ← a.getArr?; pure (⟨← a[0]!.getStr?, ← a[1]!.getInt?, opt (← a[2]!.getStr?), (← a[3]!.getInt?).toNat, ← a[4]!.getInt?⟩ : Ans)
  let s : D := ⟨(opt (← str "exc")).map .obj, (← int "flags").toNat, ← int "count", { log := [], rest := answers }⟩
  let a := arg 0; let b := arg 1; let g := opt (arg 2); let l := opt (arg 3); let x := opt (arg 4)
  let p (r : Option String × D) : String × String × String × D := (s' r.1, "None", "returns", r.2)
  let i (r : Int × D) : String × String × String × D := (toString r.1, "None", "returns", r.2)
  let ep (r : End (Option String) × D) : String × String × String × D := match r.1 with | .gives o => (s' o, "None", "returns", r.2) | .ends => ("NULL", "None", "ends", r.2)
  let ei (r : End Int × D) : String × String × String × D := match r.1 with | .gives o => (toString o, "None", "returns", r.2) | .ends => ("NULL", "None", "ends", r.2)
  let r : String × String × String × D ← match fn with
    | "checkstart" => pure (i (checkStart_ n s))
    | "evalcode" => pure (p (evalCode_ W a g l s))
    | "interactivename" => pure (p (interactiveName_ W a s.count s))
    | "runmod" => pure (p (runMod_ W a b g l fl "NULL" x n s))
    | "runstring" => pure (p (runString_ W a (opt b) n g l fl m s))
    | "runfile" => pure (p (runFile_ W a b n g l m fl s))
    | "fileex" => pure (ep (fileEx_ W a b n g l m fl s))
    | "flushstream" => pure ("NULL", "None", "returns", flushStream_ W ((nums 's' b).getD []) s)
    | "flushio" => pure ("NULL", "None", "returns", flushIo_ W s)
    | "runpyc" => pure (p (runPyc_ W a g l fl s))
    | "compile" => pure (p (compile_ W a b n fl m x s))
    | "compileobject" => pure (p (compileObject_ W a b n fl m s))
    | "compileex" => pure (p (compileEx_ W a b n fl m s))
    | "supported" => pure (i (supported_ W a s))
    | "source" => pure (let r := source_ W a (u "func") (u "what") s; (((r.1.1.map bytes).getD "NULL"), s' r.1.2, "returns", r.2))
    | "maybepyc" => pure (i (maybePyc_ W a b m s))
    | "mainloader" => pure (i (mainLoader_ W (arg 2) b ((nums 's' (arg 4)).getD []) s))
    | "simplefile" => pure (p (simpleFile_ W a b m fl s))
    | "simplefileex" => pure (ei (simpleFileEx_ W a b m fl s))
    | "simplestring" => pure (p (simpleString_ W a (opt b) fl s))
    | "simplestringflags" => pure (ei (simpleStringFlags_ W a fl s))
    | "stringflags" => pure (p (stringFlags_ W a n g l fl s))
    | "file" => pure (ep (file_ W a b n g l s))
    | "fileclose" => pure (ep (fileClose_ W a b n g l m s))
    | "fileflags" => pure (ep (fileFlags_ W a b n g l fl s))
    | "simplefile0" => pure (ei (simpleFile0_ W a b s))
    | "simplefileclose" => pure (ei (simpleFileClose_ W a b m s))
    | "string" => pure (p (string_ W a n g l s))
    | "simplestring0" => pure (ei (simpleString0_ W a s))
    | "compilestring" => pure (p (compileString_ W a b n s))
    | "compileflags" => pure (p (compileFlags_ W a b n fl s))
    | _ => throw s!"no function {fn}"
  let t := r.2.2.2
  pure (Json.mkObj [("ok", .arr (([r.1, r.2.1, r.2.2.1, showE t.exc, toString t.flags, toString t.count] ++ t.out.log).toArray.map .str))])
end PyLean.CoreLibs.Rsc.Diff
