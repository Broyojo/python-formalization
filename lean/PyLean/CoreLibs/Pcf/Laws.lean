import PyLean.CoreLibs.Pcf.Model

/-! What the functions of Python/pathconfig.c do. -/

namespace PyLean.CoreLibs.Pcf
variable {P E O S : Type}

/-- Strings are freed, one after another. -/
def frees (W : World P E O S) (l : List (Option (P × T))) (s : S) : S := l.foldl (fun s x => W.free (ptr x) s) s
def Paths.zero : Paths P := ⟨none, none, none, none, none, none, none, none, 0⟩

/-- The strings that are set, for the fields of the config that are NULL, in a row up to the first that fails: how many fields are done, and the failure -/
def copies (W : World P E O S) : List (Option (P × T) × Option T) → Nat → S → Nat × Option E × S
  | [], k, s => (k, none, s)
  | (some (_, t), none) :: l, k, s => match W.setString t s with
    | (some e, s) => (k, some e, s)
    | (none, s) => copies W l (k + 1) s
  | _ :: l, k, s => copies W l (k + 1) s
/-- The text of the config, and that of `_Py_path_config` when it has none -/
def pick (x : Option T) (y : Option (P × T)) : Option T := match x with | some t => some t | none => y.map (·.2)
/-- The first k fields that are NULL are those of `_Py_path_config`. -/
def fill (g : Paths P) (c : Config) (k : Nat) : Config :=
  let get (i : Nat) (x : Option T) (y : Option (P × T)) : Option T := if i < k then pick x y else x
  { c with prefix_ := get 0 c.prefix_ g.prefix_, exec_prefix := get 1 c.exec_prefix g.exec_prefix, stdlib_dir := get 2 c.stdlib_dir g.stdlib_dir, program_name := get 3 c.program_name g.program_name,
           home := get 4 c.home g.home, executable := get 5 c.executable g.program_full_path }
def ReadSays (W : World P E O S) (g : Paths P) (c : Config) (s : S) (r : Status E × Config × S) : Prop :=
  match copies W [(g.prefix_, c.prefix_), (g.exec_prefix, c.exec_prefix), (g.stdlib_dir, c.stdlib_dir), (g.program_name, c.program_name), (g.home, c.home), (g.program_full_path, c.executable)] 0 s with
  | (k, some e, s) => r = (.exc e, fill g c k, s)
  | (_, none, s) => r = (.ok, { fill g c 6 with is_python_build := if c.is_python_build ≤ 0 ∧ 0 ≤ g.is_python_build then g.is_python_build else c.is_python_build }, s)

/-- The strings of the config that are not NULL take the places of the old ones, which are freed first: the new values of the fields, up to the first for which there is no memory, and whether there was memory for all -/
def stores (W : World P E O S) : List (Option T × Option (P × T)) → S → List (Option (P × T)) × Bool × S
  | [], s => ([], true, s)
  | (none, old) :: l, s => let r := stores W l s; (old :: r.1, r.2)
  | (some t, old) :: l, s => match W.dup t (W.free (ptr old) s) with
    | (none, s) => ([none], false, s)
    | (some p, s) => let r := stores W l s; (some (p, t) :: r.1, r.2)
def setAll (g : Paths P) (l : List (Option (P × T))) : Paths P :=
  { g with prefix_ := l[0]?.getD g.prefix_, exec_prefix := l[1]?.getD g.exec_prefix, stdlib_dir := l[2]?.getD g.stdlib_dir, program_name := l[3]?.getD g.program_name, home := l[4]?.getD g.home, program_full_path := l[5]?.getD g.program_full_path }
/-- The paths with a `:` after each, without the `:` at the end -/
def Joined (paths : List T) (t : T) : Prop := ∃ k, paths.flatMap (fun p => p ++ [delim]) = t ++ List.replicate k delim ∧ t.getLast? ≠ some delim
def UpdateSays (W : World P E O S) (c : Config) (g : Paths P) (s : S) (r : Status E × Paths P × S) : Prop :=
  match stores W [(c.prefix_, g.prefix_), (c.exec_prefix, g.exec_prefix), (c.stdlib_dir, g.stdlib_dir), (c.program_name, g.program_name), (c.home, g.home), (c.executable, g.program_full_path)] s with
  | (l, false, s) => r = (.noMemory "_PyPathConfig_UpdateGlobal", setAll g l, s)
  | (l, true, s) =>
    let g1 : Paths P := { setAll g l with is_python_build := if 0 < c.is_python_build then c.is_python_build else g.is_python_build, module_search_path := none, calculated_module_search_path := none }
    match W.malloc (4 * ((c.module_search_paths.map fun p => p.length + 1).sum + 1)) (frees W [g.module_search_path, g.calculated_module_search_path] s) with
    | (none, s) => r = (.noMemory "_PyPathConfig_UpdateGlobal", g1, s)
    | (some p, s) => ∃ t, Joined c.module_search_paths t ∧ r = (.ok, { g1 with calculated_module_search_path := some (p, t) }, s)

/-- Py_SetPath(), for a path that is not NULL -/
def SetSays (W : World P E O S) (path : T) (g : Paths P) (s : S) (r : End × Paths P × S) : Prop :=
  let home := (g.home.map (·.2)).getD []
  let a := W.dup [] (frees W [g.prefix_, g.exec_prefix, g.stdlib_dir, g.module_search_path, g.calculated_module_search_path] s)
  let b := W.dup [] a.2
  let c := W.dup home b.2
  let d := W.dup path c.2
  r.1 = (if a.1 = none ∨ b.1 = none ∨ c.1 = none ∨ d.1 = none then .fatal "Py_SetPath" "out of memory" else .returns) ∧
    r.2 = ({ g with prefix_ := pair a.1 [], exec_prefix := pair b.1 [], stdlib_dir := pair c.1 home, module_search_path := pair d.1 path, calculated_module_search_path := none }, d.2)
/-- A function that sets one string: NULL and the empty text both leave NULL. -/
def OneSays (W : World P E O S) (func : String) (value : Option T) (old : Option (P × T)) (set : Option (P × T) → Paths P) (s : S) (r : End × Paths P × S) : Prop :=
  if value = none ∨ value = some [] then r = (.returns, set none, W.free (ptr old) s)
  else match W.dup (value.getD []) (W.free (ptr old) s) with
    | (none, s) => r = (.fatal func "out of memory", set none, s)
    | (some p, s) => r = (.returns, set (some (p, value.getD [])), s)

/-- The directory of a path: nothing without a `/`, `/` itself for a name in it, and else what is before the last `/` -/
def Dir (t d : T) : Prop := (sep ∉ t ∧ d = []) ∨ ∃ a b, t = a ++ sep :: b ∧ sep ∉ b ∧ d = if a = [] then [sep] else a
/-- Where a symbolic link leads to, as the function sees it -/
def Target (name link t : T) : Prop :=
  if link.head? = some sep then t = link
  else if sep ∉ link then t = name
  else (sep ∉ name ∧ t = link) ∨ ∃ a b, name = a ++ sep :: b ∧ sep ∉ b ∧ t = a ++ sep :: link
/-- *path0_p is a new text -/
def made (W : World P E O S) (d : T) (s : S) : Int × Option O × S := match W.fromWide d s with | (none, s) => (-1, none, s) | (some o, s) => (1, some o, s)
/-- A link has a name of less than MAXPATHLEN characters, and its text fits into the buffer. -/
def Real (W : World P E O S) : Prop := ∀ p s, 0 < (W.readlink p 4097 s).1.1 → p.length < 4096 ∧ (W.readlink p 4097 s).1.2.length ≤ 4096
def SysSays (W : World P E O S) (argv : List T) (s : S) (r : Int × Option O × S) : Prop :=
  match argv with
  | [] => r = (0, none, s)
  | arg :: _ =>
    if arg = [45, 109] then match W.getcwd 4096 s with | (none, s) => r = (0, none, s) | (some d, s) => r = made W d s
    else if arg = [45, 99] then r = made W [] s
    else
      let l := W.readlink arg 4097 s
      ∃ t, (if l.1.1 ≤ 0 then t = arg else Target arg (l.1.2.take l.1.1.toNat) t) ∧
        ∃ d, Dir ((W.realpath t 4096 l.2).1.getD t) d ∧ r = made W d (W.realpath t 4096 l.2).2

structure Fns (P E O S : Type) where
  searchPath : Paths P → Option P
  clear : World P E O S → Paths P → S → Paths P × S
  read : World P E O S → Paths P → Config → S → Status E × Config × S
  update : World P E O S → Config → Paths P → S → Status E × Paths P × S
  oom : String → End
  setPath : World P E O S → Option T → Paths P → S → End × Paths P × S
  setHome : World P E O S → Option T → Paths P → S → End × Paths P × S
  setName : World P E O S → Option T → Paths P → S → End × Paths P × S
  getPath : Paths P → Option P
  stdlib : Paths P → Option P
  getPrefix : Paths P → Option P
  getExec : Paths P → Option P
  getFull : Paths P → Option P
  getHome : Paths P → Option P
  getName : Paths P → Option P
  sys : World P E O S → List T → S → Int × Option O × S
def fns : Fns P E O S := ⟨getSearchPath, clear, readGlobal, updateGlobal, pathOutOfMemory, setPath, setPythonHome, setProgramName, getPath, getStdlibDir, getPrefix, getExecPrefix, getProgramFullPath, getPythonHome, getProgramName, computeSysPath0⟩

structure Law (F : Fns P E O S) : Prop where
  searchPath : ∀ g, F.searchPath g = ptr g.module_search_path
  clear : ∀ (W : World P E O S) g s, F.clear W g s = (Paths.zero, frees W [g.program_full_path, g.prefix_, g.exec_prefix, g.stdlib_dir, g.module_search_path, g.calculated_module_search_path, g.program_name, g.home] s)
  read : ∀ (W : World P E O S) g c s, ReadSays W g c s (F.read W g c s)
  update : ∀ (W : World P E O S) c g s, UpdateSays W c g s (F.update W c g s)
  oom : ∀ f, F.oom f = .fatal f "out of memory"
  setPath : ∀ (W : World P E O S) t g s, SetSays W t g s (F.setPath W (some t) g s)
  setNull : ∀ (W : World P E O S) g s, F.setPath W none g s = (.returns, Paths.zero, frees W [g.program_full_path, g.prefix_, g.exec_prefix, g.stdlib_dir, g.module_search_path, g.calculated_module_search_path, g.program_name, g.home] s)
  setHome : ∀ (W : World P E O S) v g s, OneSays W "Py_SetPythonHome" v g.home (fun x => { g with home := x }) s (F.setHome W v g s)
  setName : ∀ (W : World P E O S) v g s, OneSays W "Py_SetProgramName" v g.program_name (fun x => { g with program_name := x }) s (F.setName W v g s)
  getPath : ∀ g, F.getPath g = if g.module_search_path = none then ptr g.calculated_module_search_path else ptr g.module_search_path
  stdlib : ∀ g, F.stdlib g = if g.stdlib_dir.map (·.2) = some [] then none else ptr g.stdlib_dir
  getPrefix : ∀ g, F.getPrefix g = ptr g.prefix_
  getExec : ∀ g, F.getExec g = ptr g.exec_prefix
  getFull : ∀ g, F.getFull g = ptr g.program_full_path
  getHome : ∀ g, F.getHome g = ptr g.home
  getName : ∀ g, F.getName g = ptr g.program_name
  sys : ∀ (W : World P E O S) argv s, Real W → SysSays W argv s (F.sys W argv s)

end PyLean.CoreLibs.Pcf
