/-!
Python/pathconfig.c as it is built on Linux: the strings that the C API sets before Python starts, and sys.path[0].

A text is its characters as numbers, without the NUL at the end. A stored string is a pointer with its text.
-/

namespace PyLean.CoreLibs.Pcf

abbrev T := List Nat
/-- `SEP`, `DELIM`, `MAXPATHLEN` -/
def sep : Nat := 47
def delim : Nat := 58
def maxPath : Nat := 4096

/-- `_Py_path_config`, Python/pathconfig.c:23-44 -/
structure Paths (P : Type) where
  program_full_path : Option (P × T)
  prefix_ : Option (P × T)
  exec_prefix : Option (P × T)
  stdlib_dir : Option (P × T)
  module_search_path : Option (P × T)
  calculated_module_search_path : Option (P × T)
  program_name : Option (P × T)
  home : Option (P × T)
  is_python_build : Int
  deriving DecidableEq
/-- The fields of a `PyConfig` that the file uses -/
structure Config where
  prefix_ : Option T
  exec_prefix : Option T
  stdlib_dir : Option T
  program_name : Option T
  home : Option T
  executable : Option T
  is_python_build : Int
  module_search_paths : List T
  deriving DecidableEq
inductive Status (E : Type) where
  | ok
  /-- The one of another function -/
  | exc (e : E)
  /-- `_PyStatus_NO_MEMORY()`, with the name of the function -/
  | noMemory (func : String)
  deriving DecidableEq
inductive End where
  | returns
  /-- `_Py_FatalErrorFunc(func, msg)`, which does not return -/
  | fatal (func msg : String)
  deriving DecidableEq

structure World (P E O S : Type) where
  /-- `_PyMem_DefaultRawFree(p)` -/
  free : Option P → S → S
  /-- `_PyMem_DefaultRawWcsdup(t)`; none is NULL -/
  dup : T → S → Option P × S
  /-- `_PyMem_DefaultRawMalloc(n)` -/
  malloc : Nat → S → Option P × S
  /-- `PyConfig_SetString(config, &config->x, t)`; none: it worked, and the field is a copy of t -/
  setString : T → S → Option E × S
  /-- `_Py_wgetcwd(buf, n)` -/
  getcwd : Nat → S → Option T × S
  /-- `_Py_wreadlink(path, buf, n)`: the answer and the text in buf -/
  readlink : T → Nat → S → (Int × T) × S
  /-- `_Py_wrealpath(path, buf, n)` -/
  realpath : T → Nat → S → Option T × S
  /-- `PyUnicode_FromWideChar(path, n)` of these n characters; none is NULL with an exception in `S` -/
  fromWide : T → S → Option O × S

variable {P E O S : Type} (W : World P E O S)

def ptr (x : Option (P × T)) : Option P := x.map (·.1)

/-- `_PyPathConfig_GetGlobalModuleSearchPath()`, :47-51 -/
def getSearchPath (g : Paths P) : Option P := ptr g.module_search_path
/-- `_PyPathConfig_ClearGlobal()`, :54-74 -/
def clear (g : Paths P) (s : S) : Paths P × S :=
  let s := W.free (ptr g.program_full_path) s
  let g := { g with program_full_path := none }
  let s := W.free (ptr g.prefix_) s
  let g := { g with prefix_ := none }
  let s := W.free (ptr g.exec_prefix) s
  let g := { g with exec_prefix := none }
  let s := W.free (ptr g.stdlib_dir) s
  let g := { g with stdlib_dir := none }
  let s := W.free (ptr g.module_search_path) s
  let g := { g with module_search_path := none }
  let s := W.free (ptr g.calculated_module_search_path) s
  let g := { g with calculated_module_search_path := none }
  let s := W.free (ptr g.program_name) s
  let g := { g with program_name := none }
  let s := W.free (ptr g.home) s
  let g := { g with home := none }
  ({ g with is_python_build := 0 }, s)

/-- `COPY` and `COPY2` of `_PyPathConfig_ReadGlobal()`, :81-95, and what follows; `goto done` ends -/
def read1 (src : Option (P × T)) (dst : Option T) (set : Option T → Config) (c : Config) (s : S) (next : Config → S → Status E × Config × S) : Status E × Config × S :=
  match src, dst with
  | some (_, t), none => match W.setString t s with
    | (some e, s) => (.exc e, c, s)
    | (none, s) => next (set (some t)) s
  | _, _ => next c s
/-- `_PyPathConfig_ReadGlobal(config)`, :76-119 -/
def readGlobal (g : Paths P) (c : Config) (s : S) : Status E × Config × S :=
  read1 W g.prefix_ c.prefix_ (fun x => { c with prefix_ := x }) c s fun c s =>
  read1 W g.exec_prefix c.exec_prefix (fun x => { c with exec_prefix := x }) c s fun c s =>
  read1 W g.stdlib_dir c.stdlib_dir (fun x => { c with stdlib_dir := x }) c s fun c s =>
  read1 W g.program_name c.program_name (fun x => { c with program_name := x }) c s fun c s =>
  read1 W g.home c.home (fun x => { c with home := x }) c s fun c s =>
  read1 W g.program_full_path c.executable (fun x => { c with executable := x }) c s fun c s =>
  (.ok, if 0 ≤ g.is_python_build ∧ c.is_python_build ≤ 0 then { c with is_python_build := g.is_python_build } else c, s)

def pair (p : Option P) (t : T) : Option (P × T) := p.map fun p => (p, t)
/-- `COPY` and `COPY2` of `_PyPathConfig_UpdateGlobal()`, :124-140; `goto error` ends -/
def update1 (src : Option T) (old : Option (P × T)) (set : Option (P × T) → Paths P) (g : Paths P) (s : S) (next : Paths P → S → Status E × Paths P × S) : Status E × Paths P × S :=
  match src with
  | none => next g s
  | some t => match W.dup t (W.free (ptr old) s) with
    | (none, s) => (.noMemory "_PyPathConfig_UpdateGlobal", set none, s)
    | (some p, s) => next (set (some (p, t))) s
/-- `for (Py_ssize_t i = 0; ...)`, :176-181: the text in `path` up to `p` -/
def joined : List T → T → T
  | [], path => path
  | item :: items, path => joined items (path ++ item ++ [delim])
/-- `do { *p = L'\0'; } while (p != path && *--p == DELIM);`, :183-185; the text before `p`, turned round -/
def strip : T → T
  | c :: path => if c = delim then strip path else c :: path
  | [] => []
/-- `_PyPathConfig_UpdateGlobal(config)`, :121-193 -/
def updateGlobal (c : Config) (g : Paths P) (s : S) : Status E × Paths P × S :=
  update1 W c.prefix_ g.prefix_ (fun x => { g with prefix_ := x }) g s fun g s =>
  update1 W c.exec_prefix g.exec_prefix (fun x => { g with exec_prefix := x }) g s fun g s =>
  update1 W c.stdlib_dir g.stdlib_dir (fun x => { g with stdlib_dir := x }) g s fun g s =>
  update1 W c.program_name g.program_name (fun x => { g with program_name := x }) g s fun g s =>
  update1 W c.home g.home (fun x => { g with home := x }) g s fun g s =>
  update1 W c.executable g.program_full_path (fun x => { g with program_full_path := x }) g s fun g s =>
  let g := if c.is_python_build > 0 then { g with is_python_build := c.is_python_build } else g
  let s := W.free (ptr g.module_search_path) s
  let g := { g with module_search_path := none }
  let s := W.free (ptr g.calculated_module_search_path) s
  let g := { g with calculated_module_search_path := none }
  let cch := c.module_search_paths.foldl (fun cch item => cch + (1 + item.length)) 1
  match W.malloc (4 * cch) s with
  | (none, s) => (.noMemory "_PyPathConfig_UpdateGlobal", g, s)
  | (some path, s) => (.ok, { g with calculated_module_search_path := some (path, (strip (joined c.module_search_paths []).reverse).reverse) }, s)

/-- `path_out_of_memory(func)`, :196-200 -/
def pathOutOfMemory (func : String) : End := .fatal func "out of memory"
/-- `Py_SetPath(path)`, :203-236 -/
def setPath (path : Option T) (g : Paths P) (s : S) : End × Paths P × S :=
  match path with
  | none => let r := clear W g s; (.returns, r.1, r.2)
  | some path =>
    let s := W.free (ptr g.prefix_) s
    let s := W.free (ptr g.exec_prefix) s
    let s := W.free (ptr g.stdlib_dir) s
    let s := W.free (ptr g.module_search_path) s
    let s := W.free (ptr g.calculated_module_search_path) s
    let (p, s) := W.dup [] s
    let g := { g with prefix_ := pair p [] }
    let (p, s) := W.dup [] s
    let g := { g with exec_prefix := pair p [] }
    let (g, s) := match g.home with
      | some (_, home) => let (p, s) := W.dup home s; ({ g with stdlib_dir := pair p home }, s)
      | none => let (p, s) := W.dup [] s; ({ g with stdlib_dir := pair p [] }, s)
    let (p, s) := W.dup path s
    let g := { g with module_search_path := pair p path }
    let g := { g with calculated_module_search_path := none }
    if g.prefix_.isNone || g.exec_prefix.isNone || g.stdlib_dir.isNone || g.module_search_path.isNone then (pathOutOfMemory "Py_SetPath", g, s) else (.returns, g, s)

/-- The body of the next two functions -/
def set1 (func : String) (value : Option T) (old : Option (P × T)) (set : Option (P × T) → Paths P) (s : S) : End × Paths P × S :=
  let s := W.free (ptr old) s
  match value with
  | some (c :: t) => match W.dup (c :: t) s with
    | (none, s) => (pathOutOfMemory func, set none, s)
    | (some p, s) => (.returns, set (some (p, c :: t)), s)
  | _ => (.returns, set none, s)
/-- `Py_SetPythonHome(home)`, :239-254 -/
def setPythonHome (home : Option T) (g : Paths P) (s : S) : End × Paths P × S := set1 W "Py_SetPythonHome" home g.home (fun x => { g with home := x }) s
/-- `Py_SetProgramName(program_name)`, :257-272 -/
def setProgramName (name : Option T) (g : Paths P) (s : S) : End × Paths P × S := set1 W "Py_SetProgramName" name g.program_name (fun x => { g with program_name := x }) s

/-- `Py_GetPath()`, :276-285 -/
def getPath (g : Paths P) : Option P := match g.module_search_path with | some (p, _) => some p | none => ptr g.calculated_module_search_path
/-- `_Py_GetStdlibDir()`, :288-296 -/
def getStdlibDir (g : Paths P) : Option P := match g.stdlib_dir with | some (p, _ :: _) => some p | _ => none
/-- `Py_GetPrefix()`, `Py_GetExecPrefix()`, `Py_GetProgramFullPath()`, `Py_GetPythonHome()`, `Py_GetProgramName()`, :299-336 -/
def getPrefix (g : Paths P) : Option P := ptr g.prefix_
def getExecPrefix (g : Paths P) : Option P := ptr g.exec_prefix
def getProgramFullPath (g : Paths P) : Option P := ptr g.program_full_path
def getPythonHome (g : Paths P) : Option P := ptr g.home
def getProgramName (g : Paths P) : Option P := ptr g.program_name

/-- `wcsrchr(t, SEP)`: how many characters are before it -/
def rchr : T → Option Nat
  | [] => none
  | c :: t => match rchr t with
    | some n => some (n + 1)
    | none => if c = sep then some 0 else none
/-- `if (nr > 0) { ... }`, :394-419: `path0` after the symbolic link; `link` is the text of the buffer -/
def followLink (path0 : T) (nr : Int) (link : T) : T :=
  if nr > 0 then
    let link := link.take nr.toNat
    if link.head? = some sep then link
    else if ¬sep ∈ link then path0
    else match rchr path0 with
      | none => link
      | some _ =>
        let path0copy := path0.take maxPath
        match rchr path0copy with
        | some q => path0copy.take (q + 1) ++ link.take maxPath
        | none => path0copy
  else path0
/-- `PyUnicode_FromWideChar(path0, n)` and the end, :470-476 -/
def finish (path0 : T) (n : Nat) (s : S) : Int × Option O × S :=
  match W.fromWide (path0.take n) s with
  | (none, s) => (-1, none, s)
  | (some o, s) => (1, some o, s)
/-- `_PyPathConfig_ComputeSysPath0(argv, &path0)`, :351-477; the object is that of `*path0_p`, which 0 and -1 leave alone -/
def computeSysPath0 (argv : List T) (s : S) : Int × Option O × S :=
  match argv with
  | [] => (0, none, s)
  | argv0 :: _ =>
    if argv0 = [45, 109] then
      match W.getcwd maxPath s with
      | (none, s) => (0, none, s)
      | (some fullpath, s) => finish W fullpath fullpath.length s
    else if argv0 ≠ [45, 99] then
      match W.readlink argv0 (maxPath + 1) s with
      | ((nr, link), s) =>
        let path0 := followLink argv0 nr link
        match W.realpath path0 maxPath s with
        | (r, s) =>
          let path0 := match r with | some fullpath => fullpath | none => path0
          match rchr path0 with
          | none => finish W path0 0 s
          | some p =>
            let n := p + 1
            finish W path0 (if n > 1 then n - 1 else n) s
    else finish W argv0 0 s

end PyLean.CoreLibs.Pcf
