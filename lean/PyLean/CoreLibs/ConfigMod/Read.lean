import PyLean.CoreLibs.ConfigMod.Rx

/-! The reader of Lib/configparser.py, CPython 3.15.2, :744-821 and :1063-1202. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-! ### The parts of a parser -/

/-- `getattr(self, 'get' + conv)`. -/
def getAttr (name : PStr) : M ω U (Obj U) := do
  let s ← peek
  match s.attrs.lookup name with
  | some f => return f
  | none => match W.classAttr name with
    | some f => return f
    | none => fail "AttributeError" ("'" ++ W.className ++ "' object has no attribute '" ++ ofStr name ++ "'")
/-- The loop of `SectionProxy.__init__`, :1307-1310. -/
def getters : List PStr → M ω U (List (PStr × Obj U))
  | [] => return []
  | c :: cs' => do
    let key := cs "get" ++ c
    let f ← getAttr W key
    let l ← getters cs'
    return (key, f) :: l
/-- `SectionProxy.__init__`, :1303-1310. -/
def newProxy (name : Obj U) : M ω U (Proxy U) := do
  let s ← peek
  let g ← getters W (s.convs.map (·.1))
  change fun s => { s with count := s.count + 1 }
  return ⟨s.count, name, g⟩
def setSection (k : Obj U) (d : Dict U) : M ω U Unit := change fun s => { s with sections := put k d s.sections }
def setProxy (k : Obj U) (p : Proxy U) : M ω U Unit := change fun s => { s with proxies := put k p s.proxies }
/-- A dict of options that a variable refers to: `_defaults`, or the one of a section. -/
inductive Loc (U : Type) where | dflt | sect (k : Obj U)
  deriving DecidableEq, Repr
def dictAt (l : Loc U) (s : St ω U) : Dict U := match l with
  | .dflt => s.defaults
  | .sect k => (s.sections.lookup k).getD []
def setAt (l : Loc U) (o : PStr) (v : Obj U) : M ω U Unit := change fun s => match l with
  | .dflt => { s with defaults := put o v s.defaults }
  | .sect k => { s with sections := put k (put o v ((s.sections.lookup k).getD [])) s.sections }

/-! ### The interpolation methods that the reader and `set` call -/

/-- `self._interpolation.before_read(self, section, name, val)`: :407-408 for the classes of the module. -/
def beforeRead (sec opt v : Obj U) : M ω U (Obj U) := do
  match (← peek).interp with
  | .user => run (W.beforeRead sec opt v)
  | _ => return v

/-! ### `_read`, :1063-1196 -/

/-- An element of `elements_added`: a section, or a section and an option. -/
inductive Elem (U : Type) where | sect (s : Obj U) | opt (s : Obj U) (o : PStr)
  deriving DecidableEq, Repr
/-- `_ReadState`, :562-573, with `cur_indent_level`. -/
structure RS (U : Type) where
  added : List (Elem U) := []
  cursect : Option (Loc U) := none
  sectname : Obj U := .none
  optname : Option PStr := none
  lineno : Nat := 0
  indent : Nat := 0
  cur : Nat := 0
  errors : List (Err U) := []
  deriving DecidableEq, Repr
/-- `sys.maxsize`. -/
def maxsize : Nat := 2 ^ 63 - 1
def optObj : Option PStr → Obj U | none => .none | some o => .str o
/-- `st.cursect[st.optname].append(x)`. The value was set by `_handle_option` in this reading, so it is a list or None. -/
def appendTo (l : Loc U) (o : PStr) (x : PStr) : M ω U Unit := do
  let s ← peek
  match (dictAt l s).lookup o with
  | none => keyError (.str o)
  | some (.list v) => setAt l o (.list (v ++ [x]))
  | some v => noAttr W v "append"
/-- `_handle_continuation_line`, :1113-1121. The value of the `and` is returned as it is. -/
def handleContinuation (st : RS U) (line : Line) (fpname : Obj U) : M ω U (Obj U) :=
  match st.cursect, st.optname with
  | none, _ => return .bool false
  | some _, none => return .none
  | some _, some [] => return .str []
  | some l, some o =>
    if st.cur > st.indent then do
      let s ← peek
      match (dictAt l s).lookup o with
      | none => keyError (.str o)
      | some .none => cfg (multilineError W fpname (.int st.lineno) (.str line.val))
      | some _ => do
        appendTo W l o line.clean
        return .bool true
    else return .bool false
/-- `_handle_header`, :1137-1153. -/
def handleHeader (st : RS U) (sectname fpname : Obj U) : M ω U (RS U) := do
  let st := { st with sectname }
  let s ← peek
  if (s.sections.lookup sectname).isSome then
    if C.strict ∧ .sect sectname ∈ st.added then
      cfg (dupSectionError W sectname fpname (.int st.lineno))
    else return { st with cursect := some (.sect sectname), added := st.added ++ [.sect sectname], optname := none }
  else if sectname = C.dflt then return { st with cursect := some .dflt, optname := none }
  else do
    setSection sectname []
    let p ← newProxy W sectname
    setProxy sectname p
    return { st with cursect := some (.sect sectname), added := st.added ++ [.sect sectname], optname := none }
/-- `_handle_option`, :1155-1184, for a section `l`. -/
def handleOption (st : RS U) (l : Loc U) (line : Line) (fpname : Obj U) : M ω U (RS U) := do
  let st := { st with indent := st.cur }
  match C.opt line.clean with
  | none => do
    let e ← parsingError W fpname (some (.int st.lineno, .str line.val))
    return { st with errors := st.errors ++ [e] }
  | some (optname, _, optval) => do
    let st ← (if optname = [] then do
        let e ← parsingError W fpname (some (.int st.lineno, .str line.val))
        return { st with errors := st.errors ++ [e] }
      else return st)
    let o ← run (W.xform (.str (rstrip optname)))
    let st := { st with optname := some o }
    if C.strict ∧ .opt st.sectname o ∈ st.added then
      cfg (dupOptionError W st.sectname (.str o) fpname (.int st.lineno))
    else do
      let st := { st with added := st.added ++ [.opt st.sectname o] }
      match optval with
      | some v => setAt l o (.list [trim v])
      | none => setAt l o .none
      return st
/-- `_handle_rest`, :1123-1135. -/
def handleRest (st : RS U) (line : Line) (fpname : Obj U) : M ω U (RS U) := do
  let st ← (if C.allowUnnamed ∧ st.cursect = none then handleHeader W C st .unnamed fpname else return st)
  let st := { st with indent := st.cur }
  match C.sect line.clean, st.cursect with
  | some h, _ => handleHeader W C st (.str h) fpname
  | none, none => cfg (missingHeaderError W fpname (.int st.lineno) (.str line.val))
  | none, some l => handleOption W C st l line fpname
/-- The number of white characters at the beginning; 0 if there is nothing else, :1103-1104. -/
def indentOf (s : PStr) : Nat := if s.all isS then 0 else (s.takeWhile isS).length
/-- One pass of the loop of `_read_inner`, :1089-1109, for the line number `st.lineno`. -/
def readLine (fpname : Obj U) (st : RS U) (val : PStr) : M ω U (RS U) := do
  let line := wrapLine C.strip val
  if line.clean = [] then
    if C.emptyLines then
      if line.hasComments then return st
      else match st.cursect, st.optname with
        | some l, some (c :: o) => do
          let s ← peek
          match (dictAt l s).lookup (c :: o) with
          | none => keyError (.str (c :: o))
          | some .none => return st
          | some _ => do appendTo W l (c :: o) []; return st
        | _, _ => return st
    else return { st with indent := maxsize }
  else do
    let st := { st with cur := indentOf val }
    let r ← handleContinuation W st line fpname
    if ← truth W r then return st
    else handleRest W C st line fpname
/-- `_read_inner`, :1085-1111, over the iterator `it`, which has less than `n` lines; `next` gives the line and the iterator after it. -/
def readInner {J : Type} (next : J → M ω U (Option (PStr × J))) (fpname : Obj U) : Nat → J → RS U → M ω U (List (Err U))
  | 0, _, _ => fuel
  | n + 1, it, st => do
    match ← next it with
    | none => return st.errors
    | some (val, it) => do
      let st ← readLine W C fpname { st with lineno := st.lineno + 1 } val
      readInner next fpname n it st
/-- The next line of a file, and of a list of lines. -/
def nextLine (fp : F) : M ω U (Option (PStr × F)) := do
  match ← run (W.line fp) with
  | none => return none
  | some l => return some (l, fp)
def nextStr (l : List PStr) : M ω U (Option (PStr × List PStr)) := match l with
  | [] => pure none
  | x :: l => pure (some (x, l))
/-- `'\n'.join(val).rstrip()` for a list; any other value stays, :1192-1193. -/
def joinValue : Obj U → M ω U (Obj U)
  | .list l => return .str (rstrip (List.intercalate [10] l))
  | .other u => match W.join u with
    | some f => do let t ← run f; return .str (rstrip t)
    | none => return .other u
  | v => return v
/-- The inner loop of `_join_multiline_values`, :1191-1196. -/
def joinOptions (l : Loc U) (sec : Obj U) : Dict U → M ω U Unit
  | [] => return ()
  | (name, val) :: rest => do
    let v ← joinValue W val
    let v ← beforeRead W sec (.str name) v
    setAt l name v
    joinOptions l sec rest
def joinSections : List (Obj U × Dict U) → M ω U Unit
  | [] => return ()
  | (k, d) :: rest => do joinOptions W (.sect k) k d; joinSections rest
/-- `_join_multiline_values`, :1186-1196. -/
def joinMultiline : M ω U Unit := do
  let s ← peek
  joinOptions W .dflt C.dflt s.defaults
  joinSections W s.sections
/-- `_read`, :1063-1083. -/
def read {J : Type} (next : J → M ω U (Option (PStr × J))) (fp : J) (fpname : Obj U) (n : Nat) : M ω U Unit :=
  finallyX (do let es ← readInner W C next fpname n fp {}; raiseAll W nextErr (es.length + 1) es) (joinMultiline W C)

/-! ### `read`, `read_file`, `read_string`, `read_dict` -/

/-- `isinstance(o, (str, bytes, os.PathLike))`. -/
def isName : Obj U → Bool
  | .str _ => true
  | .other u => W.isBytes u || W.isPath u
  | _ => false
/-- The body of the loop of `read`, :761-768: `read_ok` with the file, or without it. -/
def readOne (rd : F → Obj U → M ω U Unit) (enc : Obj U) (ok : List (Obj U)) (name : Obj U) : M ω U (List (Obj U)) := do
  let done ← tryX (do
      let fp ← run (W.open_ name enc)
      finallyX (rd fp name) (run (W.exit fp))
      return true)
    fun e => if isA W "OSError" e then some (pure false) else none
  if done then
    match name with
    | .other u => if W.isPath u then do let p ← run (W.fspath u); return ok ++ [p] else return ok ++ [name]
    | _ => return ok ++ [name]
  else return ok
/-- The loop of `read` over an iterator with at most `n` items, :760-769. -/
def readNames (rd : F → Obj U → M ω U Unit) (enc : Obj U) (it : I) : Nat → List (Obj U) → M ω U (List (Obj U))
  | 0, _ => fuel
  | n + 1, ok => do
    match ← run (W.next it) with
    | none => return ok
    | some name => do let ok ← readOne W rd enc ok name; readNames rd enc it n ok
/-- `RawConfigParser.read`, :744-769, for a method `_read`. -/
def readFiles (rd : F → Obj U → M ω U Unit) (n : Nat) (filenames encoding : Obj U) : M ω U (List (Obj U)) := do
  let enc ← run (W.textEncoding encoding)
  if isName W filenames then readOne W rd enc [] filenames
  else do let it ← run (W.iter filenames); readNames W rd enc it n []
/-- `RawConfigParser.read_file`, :771-784, for a method `_read`; `name` is `f.name`. -/
def readFile {J : Type} (rd : J → Obj U → M ω U Unit) (name : M ω U (Obj U)) (f : J) (source : Obj U) : M ω U Unit := do
  let source ← (if source = .none then
      tryX name fun e => if isA W "AttributeError" e then some (pure (.str (cs "<???>"))) else none
    else return source)
  rd f source
/-- The lines that `io.StringIO(s)` gives: each ends after a newline. -/
def linesOf : PStr → List PStr
  | [] => []
  | c :: s => if c = 10 then [10] :: linesOf s else match linesOf s with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls
/-- `RawConfigParser.read_string`, :786-789: a StringIO has no `name`. -/
def readString (string : PStr) (source : Obj U) : M ω U Unit :=
  readFile W (fun l name => read W C nextStr l name (l.length + 1)) (fail "AttributeError" "'_io.StringIO' object has no attribute 'name'") (linesOf string) source
/-- The options of a section of `read_dict`, :814-821. `set` and `addSection` are the methods of the parser. -/
def dictOptions (set : Obj U → Obj U → Obj U → M ω U Unit) (source sec : Obj U) (it : I) : Nat → List (Elem U) → M ω U (List (Elem U))
  | 0, _ => fuel
  | n + 1, added => do
    match ← run (W.nextPair it) with
    | none => return added
    | some (key, value) => do
      let k ← strM W key
      let k ← run (W.xform (.str k))
      let v ← (if value ≠ .none then do let v ← strM W value; return .str v else return value)
      if C.strict ∧ .opt sec k ∈ added then cfg (dupOptionError W sec (.str k) source .none)
      else do
        set sec (.str k) v
        dictOptions set source sec it n (added ++ [.opt sec k])
/-- The loop of `read_dict`, :805-821, over the iterator `it`; `next` gives the item and the iterator after it. -/
def dictSections {J : Type} (next : J → M ω U (Option ((Obj U × Obj U) × J))) (addSection : Obj U → M ω U Unit)
    (set : Obj U → Obj U → Obj U → M ω U Unit) (source : Obj U) : Nat → J → List (Elem U) → M ω U Unit
  | 0, _, _ => fuel
  | n + 1, it, added => do
    match ← next it with
    | none => return ()
    | some ((sec, keys), it) => do
      let sec ← (if sec ≠ .unnamed then do let t ← strM W sec; return .str t else return sec)
      tryX (addSection sec) fun e =>
        if isA W "DuplicateSectionError" e ∨ isA W "ValueError" e then
          if C.strict ∧ .sect sec ∈ added then none else some (pure ())
        else none
      let it' ← run (W.items keys)
      let added ← dictOptions W C set source sec it' n (added ++ [.sect sec])
      dictSections next addSection set source n it added
/-- The next item of an iterator that is outside, and of a dict that the module makes itself. -/
def nextOf (it : I) : M ω U (Option ((Obj U × Obj U) × I)) := do
  match ← run (W.nextPair it) with
  | none => return none
  | some p => return some (p, it)
def nextIn (l : List (Obj U × Obj U)) : M ω U (Option ((Obj U × Obj U) × List (Obj U × Obj U))) := match l with
  | [] => pure none
  | p :: l => pure (some (p, l))
/-- `RawConfigParser.read_dict`, :791-821. -/
def readDict (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (n : Nat) (dictionary source : Obj U) : M ω U Unit := do
  let it ← run (W.items dictionary)
  dictSections W C (nextOf W) addSection set source n it []
/-- `self.read_dict({key: value})`. -/
def readDict1 (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (n : Nat) (key value : Obj U) : M ω U Unit :=
  dictSections W C nextIn addSection set (.str (cs "<dict>")) n [(key, value)] []
end
end PyLean.CoreLibs.ConfigMod
