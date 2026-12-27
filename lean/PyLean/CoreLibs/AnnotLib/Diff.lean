import PyLean.CoreLibs.AnnotLib.TapeRef
import PyLean.CoreLibs.TypingMod.Diff

/-! Difftest of AnnotLib, difftest/corelibs_annotationlib_diff.py. A value is a list with a letter first; the state is `[objects, dictionaries]`. -/

namespace PyLean.CoreLibs.AnnotLib.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.TypingMod.Diff (D list opt nat bool strJ arr sJ oJ res okJ outJ)

partial def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .k .none
    | "b", [b] => return .k (.bool (← bool b))
    | "i", [s] => match (← s.getStr?).toInt? with | some i => return .k (.int i) | none => .error "int"
    | "f", [s] => return .k (.num (← strJ s))
    | "s", [s] => return .k (.str (← strJ s))
    | "B", [l] => return .k (.bytes (← list nat l))
    | "E", [] => return .k .ell
    | "st", [n] => return .st (← nat n)
    | "d", [l] => return .dict (← list (fun p => do match (← p.getArr?).toList with | [a, b] => return (← valJ a, ← valJ b) | _ => .error "pair") l)
    | "l", [l] => return .list (← list valJ l)
    | "t", [l] => return .tup (← list valJ l)
    | "S", [l] => return .set (← list valJ l)
    | "sl", [a, b, c] => return .slice (← valJ a) (← valJ b) (← valJ c)
    | "I", [v, e, c, s] => return .itp (← valJ v) (← strJ e) (← opt nat c) (← strJ s)
    | "T", [l] => return .tmpl (← list valJ l)
    | "o", [n] => return .obj (← nat n)
    | s, _ => .error ("val " ++ s)
partial def valE : V → Json
  | .k .none => arr ["n"]
  | .k (.bool b) => arr ["b", b]
  | .k (.int i) => arr ["i", toString i]
  | .k (.num s) => arr ["f", sJ s]
  | .k (.str s) => arr ["s", sJ s]
  | .k (.bytes l) => arr ["B", arr (l.map fun (n : Nat) => (n : Json))]
  | .k .ell => arr ["E"]
  | .st n => arr ["st", n]
  | .dict l => arr ["d", arr (l.map fun p => arr [valE p.1, valE p.2])]
  | .list l => arr ["l", arr (l.map valE)]
  | .tup l => arr ["t", arr (l.map valE)]
  | .set l => arr ["S", arr (l.map valE)]
  | .slice a b c => arr ["sl", valE a, valE b, valE c]
  | .itp v e c s => arr ["I", valE v, sJ e, oJ (fun (n : Nat) => (n : Json)) c, sJ s]
  | .tmpl l => arr ["T", arr (l.map valE)]
  | .obj n => arr ["o", n]
partial def treeJ (j : Json) : D A := do
  match (← j.getArr?).toList with
  | [] => .error "tree"
  | t :: l => match (← t.getStr?), l with
    | "N", [c, l] => return .node (← c.getStr?) (← list treeJ l)
    | "q", [l] => return .seq (← list treeJ l)
    | "id", [s] => return .id (← strJ s)
    | "v", [v] => return .lit (← valJ v)
    | "i", [i] => return .int (← i.getInt?)
    | "0", [] => return .nul
    | s, _ => .error ("tree " ++ s)
partial def treeE : A → Json
  | .node c l => arr ["N", c, arr (l.map treeE)]
  | .seq l => arr ["q", arr (l.map treeE)]
  | .id s => arr ["id", sJ s]
  | .lit v => arr ["v", valE v]
  | .int i => arr ["i", i]
  | .nul => arr ["0"]
def pairJ {α β : Type} (f : Json → D α) (g : Json → D β) (j : Json) : D (α × β) := do match (← j.getArr?).toList with | [a, b] => return (← f a, ← g b) | _ => .error "pair"
def namesJ := list (pairJ strJ valJ)
def namesE (l : Names) : Json := arr (l.map fun p => arr [sJ p.1, valE p.2])
def nE (n : Nat) : Json := n
def ndJ (j : Json) : D Nd := do
  if j.isNull then return .none
  match (← j.getArr?).toList with | [t, x] => (if t == "n" then return .name (← strJ x) else return .ast (← treeJ x)) | _ => .error "nd"
def ndE : Nd → Json | .none => .null | .name s => arr ["n", sJ s] | .ast a => arr ["a", treeE a]
def cellJ (j : Json) : D Cell := do
  if j.isNull then return .none
  match (← j.getArr?).toList with | [t, x] => (if t == "c" then return .cell (← nat x) else return .dict (← list (pairJ strJ nat) x)) | _ => .error "cell"
def cellE : Cell → Json | .none => .null | .cell n => arr ["c", n] | .dict l => arr ["d", arr (l.map fun p => arr [sJ p.1, p.2])]
def frJ (j : Json) : D Fr := do
  match (← j.getArr?).toList with
  | [a, b, c, d, e, f, g, h, i, k, l, m, n] => return ⟨← bool a, ← opt strJ b, ← valJ c, ← valJ d, ← valJ e, ← opt nat f, ← ndJ g, ← opt nat h, ← opt namesJ i, ← cellJ k, ← opt nat l, ← opt nat m, ← opt strJ n⟩
  | _ => .error "fr"
def frE (f : Fr) : Json := arr [f.isRef, oJ sJ f.arg, valE f.isArg, valE f.isClass, valE f.module, oJ nE f.code, ndE f.node, oJ nE f.globals, oJ namesE f.extra, cellE f.cell, oJ nE f.owner, oJ nE f.sd, oJ sJ f.cache]
def sdJ (j : Json) : D SD := do
  match (← j.getArr?).toList with
  | [a, b, c, d, e, f, g, h] => return ⟨← namesJ a, ← namesJ b, ← opt nat c, ← opt nat d, ← valJ e, ← list nat f, ← nat g, ← nat h⟩
  | _ => .error "sd"
def sdE (d : SD) : Json := arr [namesE d.items, namesE d.ns, oJ nE d.globals, oJ nE d.owner, valE d.isClass, arr (d.made.map nE), d.nextId, d.format]
def stJ (j : Json) : D St := do let p ← pairJ (list frJ) (list sdJ) j; return ⟨p.1, p.2⟩
def stE (s : St) : Json := arr [arr (s.frs.map frE), arr (s.sds.map sdE)]
def envJ (j : Json) : D Env := do
  let ps ← list (pairJ strJ (outJ treeJ)) (← field j "parse")
  let u ← outJ strJ (← field j "unparse")
  return { parse := fun s => (ps.lookup s).getD (.error ("absent", s)), unparse := fun _ _ => u, repr := fun _ _ => .error ("absent", []) }
/-- An outcome with the state after it. -/
def resS {α : Type} (f : α → Json) (r : R α × St) : Json := okJ (arr [res f r.1, stE r.2])
def treesE (r : R (A × Option Names) × St) : Json := resS (fun p => arr [treeE p.1, oJ namesE p.2]) r
def run (fn : String) (j : Json) : D Json := do
  let s ← stJ (← field j "st"); let E ← envJ (← field j "env"); let i ← nat (← field j "i"); let v ← valJ (← field j "v")
  let nm ← strJ (← field j "name"); let l ← list valJ (← field j "l"); let ts ← list treeJ (← field j "ts"); let names ← opt namesJ (← field j "names")
  match fn with
  | "ctor" => return okJ (treeE (tmplCtor l))
  | "lit" => return res treeE (tmplLit l ts)
  | "tast" => return res treeE (tmplAst E l)
  | "conv" => return treesE (within i (fun s fmt => conv E s fmt v) s)
  | "convg" => return treesE (within i (fun s fmt => convG E s fmt v) s)
  | "getast" => return resS treeE (treeM i s)
  | "make" => return resS valE (makeNew i (ts.headD .nul) names s)
  | "item" => return resS valE (getItem E i v s)
  | "attr" => return resS valE (getAttr i nm s)
  | "call" => return resS valE (call E i l (names.getD []) s)
  | "iter" => return resS (fun l => arr (l.map valE)) (iter i s)
  | "repr" => return resS sJ (reprS E i s, s)
  | "fmt" => return resS sJ (format i nm s)
  | "hash" => return resS nE (hashS i s)
  | "inits" => return res frE (initS ⟨← ndJ (← field j "node"), ← opt nat (← field j "g"), ← opt nat (← field j "o"), v, ← cellJ (← field j "cell"), some 0, names⟩)
  | "initd" => return okJ (sdE (initD (names.getD []) (← opt nat (← field j "g")) (← opt nat (← field j "o")) v i))
  | "missing" => return resS valE (lookup 0 nm s)
  | "trans" => return okJ (stE (transmogrify 0 (← cellJ (← field j "cell")) s))
  | "uname" => return resS sJ (createName 0 s)
  | _ => match fn.splitOn " " with
    | ["bin", op] => return resS valE (binop E op i v s)
    | ["rbin", op] => return resS valE (rbinop E op i v s)
    | ["cmp", op] => return resS valE (compare E op i v s)
    | ["un", op] => return resS valE (unop op i s)
    | _ => .error fn
/-! ### The functions, with a script and tables -/

def rV := outJ valJ
def stepJ (j : Json) : D Step := do return { kind := ← (← field j "k").getStr?, args := ← list valJ (← field j "a"), looks := ← list strJ (← field j "l"), ret := ← rV (← field j "r") }
def optV := opt valJ
def selfJ (j : Json) : D Self := do match (← j.getArr?).toList with | [a, b, c] => return ⟨← bool a, ← rV b, ← rV c⟩ | _ => .error "self"
def namedJ (j : Json) : D Named := do match (← j.getArr?).toList with | [a, b, c] => return ⟨← rV a, ← outJ (opt selfJ) b, ← outJ strJ c⟩ | _ => .error "named"
def fnJ (j : Json) : D Fn := do match (← j.getArr?).toList with | [a, b, c, d, e, f] => return ⟨← valJ a, ← list strJ b, ← list nat c, ← nat d, ← valJ e, ← valJ f⟩ | _ => .error "fn"
def tabOf (j : Json) {α β : Type} (n : String) (f : Json → D α) (g : Json → D β) : D (List (α × β)) := do list (pairJ f g) (← field j n)
def tablesJ (j : Json) : D Tables := do
  let nats (n : String) := do list nat (← field j n)
  return { bases := ← tabOf j "bases" (·.getStr?) (list (·.getStr?)), types := ← nats "types", modules := ← nats "modules", callables := ← nats "callables", strs := ← nats "strs", falses := ← nats "falses", partials := ← nats "partials",
           named := ← tabOf j "named" nat namedJ, fns := ← tabOf j "fns" nat fnJ, typeNames := ← tabOf j "typeNames" valJ strJ, texts := ← tabOf j "texts" valJ (outJ strJ), reprs := ← tabOf j "reprs" valJ (outJ strJ), unparse := ← tabOf j "unparse" treeJ (outJ strJ),
           parse := ← tabOf j "parse" strJ (outJ treeJ), attrs := ← tabOf j "attrs" (pairJ valJ strJ) (outJ optV), cells := ← list optV (← field j "cells"), builtins := ← tabOf j "builtins" valJ namesJ,
           globals := ← list namesJ (← field j "globals"), sysModules := ← tabOf j "sysModules" valJ valJ, vars := ← tabOf j "vars" valJ rV, names := ← tabOf j "names" valJ strJ }
def clE : Cl → Json | .old n => arr ["old", n] | .new v => arr ["new", valE v]
/-- The outcome, the heap, and the number of steps that are left. -/
def resT {α : Type} (f : α → Json) (r : R α × TS) : Json := okJ (arr [res f r.1, stE r.2.1, r.2.2.length])
def runF (fn : String) (j : Json) : D Json := do
  let T ← tablesJ (← field j "T"); let W := T.world; let s : TS := (← stJ (← field j "st"), ← list stepJ (← field j "script"))
  let v ← valJ (← field j "v"); let fmt ← valJ (← field j "format"); let owner ← opt nat (← field j "owner"); let b ← bool (← field j "b")
  match fn with
  | "rewrite" => match v with | .k (.str t) => return okJ (sJ (rewriteStar t)) | _ => .error "text"
  | "trepr" => return resT sJ (typeRepr W v s)
  | "single" => return resT valE (stringifySingle W v s)
  | "a2s" => return resT valE (toStrings W v s)
  | "cann" => return resT valE (callAnnotate W v fmt owner b s)
  | "ceval" => return resT valE (callEvaluate W v fmt owner s)
  | "nspace" => return resT valE (fromNamespace W.isa (fun k => next "item" [.k (.str k)] none) (fun k d => next "get" [.k (.str k), d] none) s)
  | "dunder" => return resT (oJ valE) (dunder W v s)
  | "getcall" => return resT (oJ valE) (getCall W v fmt s)
  | "getann" => return resT valE (getAnnotations W 50 v (← optV (← field j "g")) (← optV (← field j "lo")) b fmt s)
  | "closure" => match W.fn v with
    | some f => let r := closeM W f owner 0 b s; return resT (fun p => arr [oJ (fun l => arr (l.map clE)) p.1, cellE p.2]) r
    | none => .error "fn"
  | _ => .error fn
def refTablesJ (j : Json) : D RefTables := do
  return { dattrs := ← tabOf j "dattrs" (pairJ valJ strJ) (outJ (opt nat)), tparams := ← tabOf j "tparams" valJ (outJ (opt (list valJ))), pnames := ← tabOf j "pnames" valJ (outJ strJ), varsOf := ← tabOf j "varsOf" valJ (outJ namesJ), idents := ← list strJ (← field j "idents"),
           builtin := ← namesJ (← field j "builtin"), lazies := ← list nat (← field j "lazies"), eqs := ← list nat (← field j "eqs"), bools := ← list nat (← field j "bools"), formats := ← tabOf j "formats" valJ strJ, parseEval := ← tabOf j "parseEval" strJ (outJ treeJ) }
def runR (fn : String) (j : Json) : D Json := do
  let T ← tablesJ (← field j "T"); let W := T.refWorld (← refTablesJ (← field j "Q")); let s : TS := (← stJ (← field j "st"), ← list stepJ (← field j "script"))
  let v ← valJ (← field j "v"); let l ← list valJ (← field j "l"); let owner ← opt nat (← field j "owner"); let at_ := fun i => l.getD i (.k .none)
  match fn with
  | "init" => return resT frE (initRef W (s.1.fr 0) (v, at_ 0, owner, at_ 1, at_ 2) s)
  | "sub" => return resT valE (initSubclass l [] s)
  | "arg" => return resT sJ (argOf W 0 s)
  | "str" => return resT sJ (resolvedStr W 0 s)
  | "code" => return resT nE (codeOf W 0 s)
  | "eval" => return resT valE (evaluateRef W 0 (← opt nat (← field j "g"), ← opt namesJ (← field j "lo"), ← opt (list valJ) (← field j "tps"), owner, v) s)
  | "old" => return resT valE (evaluateOld W 0 (at_ 0) (at_ 1) (← optV (← field j "tp")) (at_ 2) s)
  | "eq" => return resT (oJ valE) (eqRef W 0 v s)
  | "hash" => return resT (fun i : Int => toJson i) (hashRef W 0 s)
  | "or" => return resT valE (orRef W 0 v s)
  | "ror" => return resT valE (rorRef W 0 v s)
  | "repr" => return resT sJ (reprRef W 0 s)
  | "fix" => return okJ (arr ((initFixer (← namesJ (← field j "names"))).map fun p => arr [p.1, namesE p.2]))
  | "vname" => return resT treeE (visitName W (← namesJ (← field j "names")) (← strJ (← field j "id")) (← treeJ (← field j "node")) s)
  | "visit" => return resT treeE (visit W (← namesJ (← field j "names")) (← treeJ (← field j "node")) s)
  | _ => .error fn
def handler (fn : String) (j : Json) : Option (Except String Json) := some (match j.getObjVal? "Q" with | .ok _ => runR fn j | .error _ => match j.getObjVal? "T" with | .ok _ => runF fn j | .error _ => run fn j)
end PyLean.CoreLibs.AnnotLib.Diff
