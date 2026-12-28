import PyLean.UnicodeObj.Repr
import PyLean.CoreLibs.TraceMod.Main

/-!
Lib/symtable.py, CPython 3.15.2.

The table that the compiler makes (an object of `_symtable`) is the input: `Raw`. The objects of this module live in a `Heap`: the tables, the symbols, and the memo of `_newSymbolTable`. An object is its place in the heap.
-/

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (M)

/-- An entry of the compiler's symbol table, Python/symtable.c (ste_memberlist). `key` stands for the identity of the object, by which it is hashed and compared. -/
inductive Raw where
  | mk (key : Nat) (name : Txt) (type id lineno nested : Int) (symbols : Dict Txt Nat) (children : List Raw)
namespace Raw
def key : Raw → Nat | mk k _ _ _ _ _ _ _ => k
def name : Raw → Txt | mk _ n _ _ _ _ _ _ => n
def type : Raw → Int | mk _ _ t _ _ _ _ _ => t
def id : Raw → Int | mk _ _ _ i _ _ _ _ => i
def lineno : Raw → Int | mk _ _ _ _ l _ _ _ => l
def nested : Raw → Int | mk _ _ _ _ _ n _ _ => n
def symbols : Raw → Dict Txt Nat | mk _ _ _ _ _ _ s _ => s
def children : Raw → List Raw | mk _ _ _ _ _ _ _ c => c
end Raw

/-! ### Symbol -/

def USE := 16
def DEF_GLOBAL := 1
def DEF_LOCAL := 2
def DEF_PARAM := 4
def DEF_NONLOCAL := 8
def DEF_FREE_CLASS := 64
def DEF_IMPORT := 128
def DEF_BOUND := 134
def DEF_ANNOT := 256
def DEF_COMP_ITER := 512
def DEF_TYPE_PARAM := 1024
def DEF_COMP_CELL := 2048
def SCOPE_OFF := 12
def SCOPE_MASK := 15
def LOCAL := 1
def GLOBAL_EXPLICIT := 2
def GLOBAL_IMPLICIT := 3
def FREE := 4
def CELL := 5

/-- `_get_scope`, :175-176 -/
def getScope (flags : Nat) : Nat := (flags >>> SCOPE_OFF) &&& SCOPE_MASK
/-- What a symbol has as its namespaces: the empty tuple, or the list that it was given -/
inductive Spaces where
  | unit | list (l : List Nat)
  deriving DecidableEq, Repr
def Spaces.items : Spaces → List Nat | unit => [] | list l => l
structure Sym where
  name : Txt
  flags : Nat
  scope : Nat
  spaces : Spaces
  moduleScope : Bool
  deriving DecidableEq, Repr
/-- `Symbol.__init__`, :282-287 -/
def symInit (name : Txt) (flags : Nat) (namespaces : Option (List Nat) := none) (moduleScope : Bool := false) : Sym :=
  { name, flags, scope := getScope flags, moduleScope, spaces := match namespaces with | none => .unit | some l => if l.isEmpty then .unit else .list l }

def scopeNames : Dict Nat Txt := [(FREE, tx "FREE"), (LOCAL, tx "LOCAL"), (GLOBAL_IMPLICIT, tx "GLOBAL_IMPLICIT"), (GLOBAL_EXPLICIT, tx "GLOBAL_EXPLICIT"), (CELL, tx "CELL")]
/-- `_flags`, :414-415: in the order in which :5-12 import them -/
def flagTable : Dict Txt Nat := [(tx "USE", USE), (tx "DEF_GLOBAL", DEF_GLOBAL), (tx "DEF_NONLOCAL", DEF_NONLOCAL), (tx "DEF_LOCAL", DEF_LOCAL), (tx "DEF_PARAM", DEF_PARAM), (tx "DEF_TYPE_PARAM", DEF_TYPE_PARAM),
  (tx "DEF_FREE_CLASS", DEF_FREE_CLASS), (tx "DEF_IMPORT", DEF_IMPORT), (tx "DEF_BOUND", DEF_BOUND), (tx "DEF_ANNOT", DEF_ANNOT), (tx "DEF_COMP_ITER", DEF_COMP_ITER), (tx "DEF_COMP_CELL", DEF_COMP_CELL)]
def joinT (sep : Txt) : List Txt → Txt
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ sep ++ joinT sep (b :: l)
def reprT (t : Txt) : Txt := UnicodeObj.unicodeRepr t

namespace Sym
/-- :293-294 -/
def scopeStr (s : Sym) : Txt := match scopeNames.get s.scope with | some n => if n.isEmpty then digits s.scope else n | none => digits s.scope
/-- :296-299 -/
def flagsStr (s : Sym) : List Txt := (flagTable.filter fun p => s.flags &&& p.2 == p.2).map (·.1)
/-- `__repr__`, :289-291 -/
def repr (s : Sym) : Txt := tx "<symbol " ++ reprT s.name ++ tx ": " ++ s.scopeStr ++ tx ", " ++ joinT (tx "|") s.flagsStr ++ tx ">"
/-- :301-304 -/
def getName (s : Sym) : Txt := s.name
def bool (n : Nat) : Bool := n != 0
/-- :306-310 -/
def isReferenced (s : Sym) : Bool := bool (s.flags &&& USE)
/-- :312-315 -/
def isParameter (s : Sym) : Bool := bool (s.flags &&& DEF_PARAM)
/-- :317-320 -/
def isTypeParameter (s : Sym) : Bool := bool (s.flags &&& DEF_TYPE_PARAM)
/-- :322-326 -/
def isGlobal (s : Sym) : Bool := [GLOBAL_IMPLICIT, GLOBAL_EXPLICIT].contains s.scope || (s.moduleScope && bool (s.flags &&& DEF_BOUND))
/-- :328-330 -/
def isNonlocal (s : Sym) : Bool := bool (s.flags &&& DEF_NONLOCAL)
/-- :332-335 -/
def isDeclaredGlobal (s : Sym) : Bool := s.scope == GLOBAL_EXPLICIT
/-- :337-341 -/
def isLocal (s : Sym) : Bool := [LOCAL, CELL].contains s.scope || (s.moduleScope && bool (s.flags &&& DEF_BOUND))
/-- :343-346 -/
def isAnnotated (s : Sym) : Bool := bool (s.flags &&& DEF_ANNOT)
/-- :348-352 -/
def isFree (s : Sym) : Bool := s.scope == FREE
/-- :354-356 -/
def isCell (s : Sym) : Bool := s.scope == CELL
/-- :358-361 -/
def isFreeClass (s : Sym) : Bool := bool (s.flags &&& DEF_FREE_CLASS)
/-- :363-367 -/
def isImported (s : Sym) : Bool := bool (s.flags &&& DEF_IMPORT)
/-- :369-371 -/
def isAssigned (s : Sym) : Bool := bool (s.flags &&& DEF_LOCAL)
/-- :373-376 -/
def isCompIter (s : Sym) : Bool := bool (s.flags &&& DEF_COMP_ITER)
/-- :378-381 -/
def isCompCell (s : Sym) : Bool := bool (s.flags &&& DEF_COMP_CELL)
/-- :383-394 -/
def isNamespace (s : Sym) : Bool := !s.spaces.items.isEmpty
/-- :396-398 -/
def getNamespaces (s : Sym) : Spaces := s.spaces
def value (t : String) : Exc := .raised (tx "ValueError") (tx t)
/-- :400-411 -/
def getNamespace (s : Sym) : R Nat :=
  if s.spaces.items.length = 0 then .error (value "name is not bound to any namespaces")
  else if 1 < s.spaces.items.length then .error (value "name is bound to multiple namespaces")
  else match s.spaces.items with | a :: _ => .ok a | [] => .error (.indexError (tx "tuple index out of range"))
end Sym

/-! ### SymbolTable -/

/-- The class of an object: its module, its name, and whether it is SymbolTable itself -/
structure Cls where
  mod : Txt
  name : Txt
  plain : Bool
  deriving DecidableEq, Repr
def cTable : Cls := ⟨tx "symtable", tx "SymbolTable", true⟩
def cFunction : Cls := ⟨tx "symtable", tx "Function", false⟩
def cClass : Cls := ⟨tx "symtable", tx "Class", false⟩
/-- A SymbolTable, Function or Class; the last seven are the answers that a Function (six) and a Class (one) keep, `none` for None. -/
structure Tab (F : Type) where
  cls : Cls
  raw : Raw
  file : F
  symbols : Dict Txt Nat := []
  params : Option (List Txt) := none
  locals : Option (List Txt) := none
  globals : Option (List Txt) := none
  nonlocals : Option (List Txt) := none
  frees : Option (List Txt) := none
  cells : Option (List Txt) := none
  methods : Option (List Txt) := none
structure Heap (F : Type) where
  tabs : List (Tab F) := []
  syms : List Sym := []
  memo : Dict (Nat × F) Nat := []
  /-- Whether the memo holds its objects weakly (`weakref.WeakValueDictionary`) and not as a dict does -/
  weak : Bool := true
/-- An exception of the `hash()` of a key of the type `ty`: a dict puts a TypeError into its own words, Objects/dictobject.c:2441-2460. -/
def asKey (ty : Txt) : Exc → Exc
  | .typeError t => .typeError (tx "cannot use '" ++ ty ++ tx "' as a dict key (" ++ t ++ tx ")")
  | e => e
/-- What a file name does: the exception of its `hash()`, and `format(name, '')` -/
structure Names (F : Type) where
  hash : F → Option Exc
  fmt : F → R Txt

/-- `SymbolTable.__init__`, :62-65 -/
def tabInit {F : Type} (cls : Cls) (raw : Raw) (file : F) : Tab F := { cls, raw, file }
/-- `SymbolTable.__repr__`, :67-78 -/
def tabRepr {F : Type} (N : Names F) (t : Tab F) : R Txt :=
  let kind := if t.cls.plain then [] else t.cls.name ++ [32]
  if t.raw.name = tx "top" then match N.fmt t.file with
    | .error e => .error e
    | .ok f => .ok (tx "<" ++ kind ++ tx "SymbolTable for module " ++ f ++ tx ">")
  else match N.fmt t.file with
    | .error e => .error e
    | .ok f => .ok (tx "<" ++ kind ++ tx "SymbolTable for " ++ t.raw.name ++ tx " in " ++ f ++ tx ">")
/-- `SymbolTableType`, :50-57 -/
inductive TableType where
  | module | function | class | annotation | typeAlias | typeParameters | typeVariable
  deriving DecidableEq, Repr
def TableType.value : TableType → Txt
  | module => tx "module" | function => tx "function" | «class» => tx "class" | annotation => tx "annotation" | typeAlias => tx "type alias"
  | typeParameters => tx "type parameters" | typeVariable => tx "type variable"
/-- `get_type`, :80-100 -/
def getType (r : Raw) : R TableType :=
  if r.type = 2 then .ok .module else if r.type = 0 then .ok .function else if r.type = 1 then .ok .class else if r.type = 3 then .ok .annotation
  else if r.type = 4 then .ok .typeAlias else if r.type = 5 then .ok .typeParameters else if r.type = 6 then .ok .typeVariable
  else match decR r.type with
    | .error e => .error e
    | .ok d => .error (.raised (tx "AssertionError") (tx "unexpected type: " ++ d))
section
variable {F : Type}
/-- :102-105 -/
def getId (t : Tab F) : Int := t.raw.id
/-- :107-114 -/
def getName (t : Tab F) : Txt := t.raw.name
/-- :116-120 -/
def getLineno (t : Tab F) : Int := t.raw.lineno
/-- :122-126 -/
def isOptimized (t : Tab F) : Bool := t.raw.type == 0
/-- :128-131 -/
def isNested (t : Tab F) : Bool := t.raw.nested != 0
/-- :133-136 -/
def hasChildren (t : Tab F) : Bool := !t.raw.children.isEmpty
/-- :138-141: the names that the view shows, in order -/
def getIdentifiers (t : Tab F) : List Txt := t.raw.symbols.keys

/-! ### Function -/

/-- `__idents_matching`, :189-191; `symbols[ident]` finds every name of the dict. -/
def identsMatching (t : Tab F) (test : Nat → Nat) : R (List Txt) := go (getIdentifiers t)
where go : List Txt → R (List Txt)
  | [] => .ok []
  | n :: l => match t.raw.symbols.get n with
    | none => .error (.keyError (.inl n))
    | some x => match go l with | .error e => .error e | .ok r => .ok (if test x ≠ 0 then n :: r else r)
def b2n (b : Bool) : Nat := if b then 1 else 0
/-- `if self.__x is None: self.__x = ...; return self.__x` -/
def kept (get : Tab F → Option (List Txt)) (set : Tab F → List Txt → Tab F) (test : Nat → Nat) (t : Tab F) : R (List Txt) × Tab F := match get t with
  | some v => (.ok v, t)
  | none => match identsMatching t test with | .error e => (.error e, t) | .ok v => (.ok v, set t v)
/-- :193-198 -/
def getParameters : Tab F → R (List Txt) × Tab F := kept (·.params) (fun t v => { t with params := some v }) (· &&& DEF_PARAM)
/-- :200-207 -/
def getLocals : Tab F → R (List Txt) × Tab F := kept (·.locals) (fun t v => { t with locals := some v }) fun x => b2n ([LOCAL, CELL].contains (getScope x))
/-- :209-216 -/
def getGlobals : Tab F → R (List Txt) × Tab F := kept (·.globals) (fun t v => { t with globals := some v }) fun x => b2n ([GLOBAL_IMPLICIT, GLOBAL_EXPLICIT].contains (getScope x))
/-- :218-223 -/
def getNonlocals : Tab F → R (List Txt) × Tab F := kept (·.nonlocals) (fun t v => { t with nonlocals := some v }) (· &&& DEF_NONLOCAL)
/-- :225-231 -/
def getFrees : Tab F → R (List Txt) × Tab F := kept (·.frees) (fun t v => { t with frees := some v }) fun x => b2n (getScope x == FREE)
/-- :233-239 -/
def getCells : Tab F → R (List Txt) × Tab F := kept (·.cells) (fun t v => { t with cells := some v }) fun x => b2n (getScope x == CELL)

/-! ### Class -/

def methodsText (c : Cls) : Txt := c.mod ++ [46] ++ c.name ++ tx ".get_methods() is deprecated and will be removed in Python 3.16."
/-- `is_local_symbol`, :258-260 -/
def isLocalSymbol (t : Tab F) (n : Txt) : Bool := ((((t.raw.symbols.get n).getD 0) >>> SCOPE_OFF) &&& SCOPE_MASK) == LOCAL
/-- The loop :268-275 with its `break` -/
def anyFunction (n : Txt) : List Raw → Bool
  | [] => false
  | c :: l => if c.name = n ∧ c.type = 0 then true else anyFunction n l
/-- One turn of the loop :262-275 on the keys of `d` -/
def methodStep (t : Tab F) (d : List Txt) (st : Raw) : List Txt :=
  if isLocalSymbol t st.name then
    if st.type = 0 then addTo d st.name
    else if st.type = 5 then (if anyFunction st.name st.children then addTo d st.name else d)
    else d
  else d
/-- `get_methods`, :246-277; `warn` is `warnings.warn` with its text, category and stacklevel -/
def getMethods {ω : Type} (warn : Txt → Txt → Nat → ω → R Unit × ω) (t : Tab F) (w : ω) : R (List Txt) × Tab F × ω :=
  match warn (methodsText t.cls) (tx "DeprecationWarning") 2 w with
  | (.error e, w) => (.error e, t, w)
  | (.ok _, w) => match t.methods with
    | some m => (.ok m, t, w)
    | none => let m := t.raw.children.foldl (methodStep t) []; (.ok m, { t with methods := some m }, w)

/-! ### The memo, children and symbols -/

/-- `SymbolTableFactory.__init__`, :30-31 -/
def factoryInit (h : Heap F) : Heap F := { h with memo := [], weak := true }
/-- `new`, :33-38 -/
def new (raw : Raw) (file : F) : Tab F := if raw.type = 0 then tabInit cFunction raw file else if raw.type = 1 then tabInit cClass raw file else tabInit cTable raw file
variable [DecidableEq F] (N : Names F)
/-- `__call__`, :40-45 -/
def make (raw : Raw) (file : F) (h : Heap F) : R Nat × Heap F := match N.hash file with
  | some e => (.error (asKey (tx "tuple") e), h)
  | none => match h.memo.get (raw.key, file) with
    | some i => (.ok i, h)
    | none => (.ok h.tabs.length, { h with tabs := h.tabs ++ [new raw file], memo := h.memo.set (raw.key, file) h.tabs.length })
/-- `[_newSymbolTable(st, self._filename) for st in ...]` -/
def makeAll (file : F) : List Raw → Heap F → R (List Nat) × Heap F
  | [], h => (.ok [], h)
  | r :: l, h => match make N r file h with
    | (.error e, h) => (.error e, h)
    | (.ok i, h) => match makeAll file l h with
      | (.error e, h) => (.error e, h)
      | (.ok is, h) => (.ok (i :: is), h)
/-- `get_children`, :168-172 -/
def getChildren (t : Tab F) (h : Heap F) : R (List Nat) × Heap F := makeAll N t.file t.raw.children h
/-- `__check_children`, :163-166 -/
def checkChildren (t : Tab F) (name : Txt) (h : Heap F) : R (List Nat) × Heap F := makeAll N t.file (t.raw.children.filter fun st => st.name = name) h
/-- A name to look up: a str, another object that equals none (its number), or one of the type `ty` whose `hash()` raises -/
inductive Arg where
  | txt (t : Txt) | obj (id : Nat) | bad (ty : Txt) (e : Exc)
/-- `lookup`, :143-155 -/
def lookup (t : Tab F) (name : Arg) (h : Heap F) : R Nat × Tab F × Heap F := match name with
  | .bad ty e => (.error (asKey ty e), t, h)
  | .obj n => (.error (.keyObj n), t, h)
  | .txt n => match t.symbols.get n with
    | some s => (.ok s, t, h)
    | none => match t.raw.symbols.get n with
      | none => (.error (.keyError (.inl n)), t, h)
      | some flags => match checkChildren N t n h with
        | (.error e, h) => (.error e, t, h)
        | (.ok spaces, h) => (.ok h.syms.length, { t with symbols := t.symbols.set n h.syms.length }, { h with syms := h.syms ++ [symInit n flags (some spaces) (decide (t.raw.name = tx "top"))] })
/-- `get_symbols`, :157-161 -/
def getSymbols (t : Tab F) (h : Heap F) : R (List Nat) × Tab F × Heap F := go (getIdentifiers t) t h
where go : List Txt → Tab F → Heap F → R (List Nat) × Tab F × Heap F
  | [], t, h => (.ok [], t, h)
  | n :: l, t, h => match lookup N t (.txt n) h with
    | (.error e, t, h) => (.error e, t, h)
    | (.ok s, t, h) => match go l t h with
      | (.error e, t, h) => (.error e, t, h)
      | (.ok r, t, h) => (.ok (s :: r), t, h)
/-- The last reference to the object `i` that is not the memo's goes. A memo that holds it weakly loses the entry; one that does not keeps it, and so the object lives on. -/
def release (h : Heap F) (i : Nat) : Heap F := if h.weak then { h with memo := h.memo.filter fun p => p.2 ≠ i } else h
/-- `symtable()`, :20-27; `csym` is `_symtable.symtable`, with any objects for the code, the mode and the module. -/
def symtable {A B D ω : Type} (csym : A → F → B → Option D → ω → R Raw × ω) (code : A) (file : F) (mode : B) (module : Option D := none) (s : Heap F × ω) : R Nat × Heap F × ω :=
  match csym code file mode module s.2 with
  | (.error e, w) => (.error e, s.1, w)
  | (.ok top, w) => let r := make N top file s.1; (r.1, r.2, w)
end

/-! ### main -/

def txtNames : Names Txt := ⟨fun _ => none, .ok⟩
/-- What `main` uses: `sys.stdin.read()`, `open(name, 'rb')`, the methods of the file, `_symtable.symtable`, and `print` of one line -/
structure Prog (ω : Type) where
  stdin : ω → R Nat × ω
  openF : Txt → Txt → ω → R Nat × ω
  read : Nat → ω → R Nat × ω
  close : Nat → ω → R Unit × ω
  csym : Nat → Txt → Txt → Option Unit → ω → R Raw × ω
  out : Txt → ω → R Unit × ω
def lowerT (t : Txt) : Txt := t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def indent (level : Nat) : Txt := (List.replicate level (tx "    ")).flatten
section
variable {ω : Type} (P : Prog ω)
def onHeap {α : Type} (f : Heap Txt → R α × Heap Txt) : M (Heap Txt × ω) α := fun s => let r := f s.1; (r.1, r.2, s.2)
def onWorld {α : Type} (f : ω → R α × ω) : M (Heap Txt × ω) α := fun s => let r := f s.2; (r.1, s.1, r.2)
/-- There is no object at this place: does not happen -/
def lost : Exc := .raised (tx "model") []
def tabAt (i : Nat) (h : Heap Txt) : R (Tab Txt) × Heap Txt := match h.tabs[i]? with | some t => (.ok t, h) | none => (.error lost, h)
def symAt (i : Nat) (h : Heap Txt) : R Sym × Heap Txt := match h.syms[i]? with | some t => (.ok t, h) | none => (.error lost, h)
def lookupAt (i : Nat) (n : Txt) (h : Heap Txt) : R Nat × Heap Txt := match h.tabs[i]? with
  | none => (.error lost, h)
  | some t => let r := lookup txtNames t (.txt n) h; (r.1, { r.2.2 with tabs := r.2.2.tabs.set i r.2.1 })
def headLine (t : Tab Txt) (ty : TableType) (level : Nat) : Txt :=
  let what := if ty.value = tx "module" then tx "from file " ++ reprT t.file else reprT (getName t)
  indent level ++ tx "symbol table for " ++ (if isNested t then tx "nested " else []) ++ ty.value ++ [32] ++ what ++ [58]
def symLine (s : Sym) (level : Nat) : Txt :=
  tx "    " ++ indent level ++ lowerT s.scopeStr ++ tx " symbol " ++ reprT s.getName ++ tx ": " ++ lowerT (joinT (tx ", ") s.flagsStr)
/-- The loop :430-433 -/
def printSyms (i level : Nat) : List Txt → M (Heap Txt × ω) Unit
  | [] => pure ()
  | n :: l => onHeap (lookupAt i n) >>= fun s => onHeap (symAt s) >>= fun y => onWorld (P.out (symLine y level)) >>= fun _ => printSyms i level l
mutual
/-- `print_symbols`, :422-437, of the table at `i`; the first argument is its raw table, and only the recursion uses it. -/
def printTable : Raw → Nat → Nat → M (Heap Txt × ω) Unit
  | .mk _ _ _ _ _ _ _ children, i, level =>
    onHeap (tabAt i) >>= fun t => onHeap (fun h => (getType t.raw, h)) >>= fun ty => onWorld (P.out (headLine t ty level)) >>= fun _ =>
    printSyms P i level (getIdentifiers t) >>= fun _ => onWorld (P.out []) >>= fun _ => onHeap (getChildren txtNames t) >>= fun js => printTables children js (level + 1)
def printTables : List Raw → List Nat → Nat → M (Heap Txt × ω) Unit
  | c :: cs, j :: js, level => printTable c j level >>= fun _ => printTables cs js level
  | _, _, _ => pure ()
end
/-- `with open(filename, 'rb') as f: src = f.read()` -/
def readFile (name : Txt) (w : ω) : R Nat × ω := match P.openF name (tx "rb") w with
  | (.error e, w) => (.error e, w)
  | (.ok f, w) => match P.read f w with
    | (.ok s, w) => (match P.close f w with | (.ok _, w) => (.ok s, w) | (.error e, w) => (.error e, w))
    | (.error e, w) => (match P.close f w with | (.ok _, w) => (.error e, w) | (.error e, w) => (.error e, w))
/-- One turn of the loop :439-447 -/
def mainOne (arg : Txt) : M (Heap Txt × ω) Unit :=
  onWorld (if arg = tx "-" then P.stdin else readFile P arg) >>= fun src =>
  let name := if arg = tx "-" then tx "<stdin>" else arg
  onWorld (P.csym src name (tx "exec") none) >>= fun raw => onHeap (make txtNames raw name) >>= fun i => printTable P raw i 0
def mainAll : List Txt → M (Heap Txt × ω) Unit
  | [] => pure ()
  | a :: l => mainOne P a >>= fun _ => mainAll l
/-- `main(args)`, :420-447 -/
def main (args : List Txt) : M (Heap Txt × ω) Unit := mainAll P (if args.isEmpty then [tx "-"] else args)
end
end PyLean.CoreLibs.SymMod
