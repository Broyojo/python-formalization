import PyLean.ImportSys.Resources

/-!
The dispatcher of the `importlib.resources` model: `knot` routes attribute reads and method
calls on instances of the classes of `_adapters.py` to their modelled bodies (with the inherited
`Traversable` defaults of `abc.py`), and everything on opaque objects to `OExt`. Fuel bounds the
nesting of calls. Used by the difftest (`ImportSys/ResDiff.lean`); the properties hold for every
dispatcher, this one included.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- What opaque objects do, and the `with` protocol. -/
structure OExt (S O : Type) where
  getattr : O → String → R S O (V O)
  call : O → List (V O) → List (String × V O) → R S O (V O)
  truth : O → R S O Bool
  iter : O → R S O (V O)
  next : O → R S O (Option (V O))
  fmt : O → R S O UStr
  eq : O → V O → R S O (V O)
  split : PE O → List String → R S O (Option (PE O))
  cm : CM S O

/-- `type(v).__name__` for the values that are not opaque. -/
def V.tname : V O → String
  | .none => "NoneType" | .bool _ => "bool" | .str _ => "str" | .obj _ => "object"
  | .tup _ => "tuple" | .orphan _ => "OrphanPath" | .child _ _ => "ChildPath"
  | .specPath _ _ => "SpecPath" | .compat _ => "CompatibilityFiles"
  | .trl _ => "TraversableResourcesLoader" | .trlClass => "type" | .dfltAdapter => "function"
  | .sla _ _ => "SpecLoaderAdapter" | .bound _ _ => "method" | .emptyIt => "tuple_iterator"
  | .childGen _ _ | .nameGen _ => "generator" | .cls _ => "type" | .int _ => "int"
  | .fileReader _ => "FileReader" | .zipReader _ _ => "ZipReader" | .mplex _ => "MultiplexedPath"
  | .nsReader _ => "NamespaceReader" | .resCont _ => "ResourceContainer"
  | .resHandle _ _ => "ResourceHandle" | .rcChain _ _ _ => "itertools.chain"

def noAttr (v : V O) (a : String) : R S O (V O) :=
  RE.raise (mkE "AttributeError" s!"'{v.tname}' object has no attribute '{a}'")

def travMethods : List String :=
  ["iterdir", "is_file", "is_dir", "joinpath", "open", "read_bytes", "read_text", "__truediv__"]

def knotGetattr (k : D S O) (X : OExt S O) (v : V O) (a : String) : R S O (V O) :=
  match v with
  | .obj o => X.getattr o a
  | .none => if a = "__class__" then pure (.cls "NoneType") else noAttr v a
  | .str _ => if a = "__class__" then pure (.cls "str") else noAttr v a
  | .bool _ => if a = "__class__" then pure (.cls "bool") else noAttr v a
  | .sla sp l => if a = "spec" then pure sp else if a = "loader" then pure l
      else slaGetattr k sp a
  | .trl sp => if a = "spec" then pure sp
      else if a = "get_resource_reader" then pure (.bound v a) else noAttr v a
  | .compat sp => if a = "spec" then pure sp
      else if a = "files" ∨ a = "_native" then pure (.bound v a)
      else if a = "_reader" then compatReader k sp else compatGetattr k sp a
  | .specPath sp r => if a = "_spec" then pure sp else if a = "_reader" then pure r
      else if a = "name" then specName k sp
      else if travMethods.contains a then pure (.bound v a) else noAttr v a
  | .child r n => if a = "_reader" then pure r else if a = "_name" ∨ a = "name" then pure n
      else if travMethods.contains a then pure (.bound v a) else noAttr v a
  | .orphan ps => if a = "_path" then pure (.tup ps) else if a = "name" then orphanName ps
      else if travMethods.contains a then pure (.bound v a) else noAttr v a
  | _ => noAttr v a

def arityErr : PE O := mkE "TypeError" "~arity"

/-- The inherited `Traversable` defaults shared by the three path classes. -/
def knotTravDefault (k : D S O) (X : OExt S O) (self : V O) (m : String) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) :=
  match m, args with
  | "read_bytes", [] => travReadBytes k X.cm self
  | "read_text", _ =>
    let (enc, rest, kw1) := bindParam "encoding" .none args kw
    let (err, _, _) := bindParam "errors" .none rest kw1
    travReadText k X.cm self enc err
  | "__truediv__", [c] => travTruediv k self c
  | _, _ => RE.raise arityErr

/-- A call of a bound method with the arities the bodies take. -/
def knotCall1 (k : D S O) (X : OExt S O) (T : Ext S O) (self : V O) (m : String)
    (args : List (V O)) (kw : List (String × V O)) : R S O (V O) :=
    match self, m, args with
    | .trl sp, "get_resource_reader", [n] => trlGetResourceReader k sp n
    | .compat sp, "files", [] => compatFiles k sp
    | .compat sp, "_native", [] => compatNative k sp
    | .specPath _ r, "iterdir", [] => specIterdir k r
    | .specPath _ _, "is_file", [] => pure (.bool false)
    | .specPath _ _, "is_dir", [] => pure (.bool false)
    | .specPath _ r, "joinpath", [o] => specJoinpath k r o
    | .specPath _ r, "open", _ =>
      let (mode, rest, kw1) := bindParam "mode" (.str (u "r")) args kw
      specOpen k T r mode rest kw1
    | .child _ _, "iterdir", [] => pure .emptyIt
    | .child r n, "is_file", [] => childIsFile k r n
    | .child r n, "is_dir", [] => childIsDir k r n
    | .child _ n, "joinpath", [o] => pure (childJoinpath n o)
    | .child r n, "open", _ =>
      let (mode, rest, kw1) := bindParam "mode" (.str (u "r")) args kw
      childOpen k T r n mode rest kw1
    | .orphan _, "iterdir", [] => pure .emptyIt
    | .orphan _, "is_file", [] => pure (.bool false)
    | .orphan _, "is_dir", [] => pure (.bool false)
    | .orphan ps, "joinpath", [o] => orphanJoinpath ps o
    | .orphan _, "open", _ => RE.raise (mkE "FileNotFoundError" "Can't open orphan path")
    | _, _, _ => knotTravDefault k X self m args kw

/-- `C.joinpath()` with `n` arguments instead of one (`def joinpath(self, other)`). -/
def joinArity (cls : String) (n : Nat) : PE O :=
  if n = 0 then mkE "TypeError"
    s!"CompatibilityFiles.{cls}.joinpath() missing 1 required positional argument: 'other'"
  else mkE "TypeError"
    s!"CompatibilityFiles.{cls}.joinpath() takes 2 positional arguments but {n + 1} were given"

def knotCall (k : D S O) (X : OExt S O) (T : Ext S O) (f : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O (V O) :=
  match f with
  | .obj o => X.call o args kw
  | .trlClass => match args with
    | [sp] => pure (.trl sp)
    | _ => RE.raise arityErr
  | .dfltAdapter => match args with
    | [sp] => k.getattr sp "loader"
    | _ => RE.raise arityErr
  | .bound self m =>
    match self, m, args with
    | .specPath _ _, "joinpath", as => if as.length = 1 then knotCall1 k X T self m args kw
        else RE.raise (joinArity "SpecPath" as.length)
    | .child _ _, "joinpath", as => if as.length = 1 then knotCall1 k X T self m args kw
        else RE.raise (joinArity "ChildPath" as.length)
    | .orphan _, "joinpath", as => if as.length = 1 then knotCall1 k X T self m args kw
        else RE.raise (joinArity "OrphanPath" as.length)
    | _, _, _ => knotCall1 k X T self m args kw
  | v => RE.raise (mkE "TypeError" s!"'{v.tname}' object is not callable")

def knotTruth (X : OExt S O) : V O → R S O Bool
  | .obj o => X.truth o
  | .none => pure false
  | .bool b => pure b
  | .str s => pure (!s.isEmpty)
  | .tup xs => pure (!xs.isEmpty)
  | _ => pure true

def knotIter (X : OExt S O) (v : V O) : R S O (V O) :=
  match v with
  | .obj o => X.iter o
  | .emptyIt | .childGen _ _ | .nameGen _ => pure v
  | .str [] => pure .emptyIt
  | _ => RE.raise (mkE "TypeError" s!"'{v.tname}' object is not iterable")

def knotFmt (X : OExt S O) : V O → R S O UStr
  | .obj o => X.fmt o
  | .str s => pure s
  | .none => pure (u "None")
  | .bool b => pure (u (if b then "True" else "False"))
  | _ => pure (u "~")

def knotEq (X : OExt S O) : V O → V O → R S O (V O)
  | .str a, .str b => pure (.bool (a == b))
  | .obj o, b => X.eq o b
  | a, .obj o => X.eq o a
  | _, _ => pure (.bool false)

def fuelD : D S O :=
  ⟨fun _ _ => RE.raise fuelE, fun _ _ _ => RE.raise fuelE, fun _ => RE.raise fuelE,
   fun _ => RE.raise fuelE, fun _ => RE.raise fuelE, fun _ => RE.raise fuelE,
   fun _ _ => RE.raise fuelE, fun _ => RE.raise fuelE, fun _ _ => RE.raise fuelE⟩

/-- The dispatcher with `n` levels of nested calls. -/
def knot (X : OExt S O) (T : Ext S O) : Nat → D S O
  | 0 => fuelD
  | n + 1 =>
    let k := knot X T n
    ⟨knotGetattr k X, knotCall k X T, knotTruth X, knotIter X,
     fun v => match v with
       | .obj o => X.next o
       | _ => genNext k v,
     knotFmt X, knotEq X, fun _ => pure (u "~"), X.split⟩

end PyLean.ImportSys.Rsrc
