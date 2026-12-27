import PyLean.PyGrammar.Unparse.Vis.World

/-! The visitors of statements, Lib/_ast_unparse.py: `vX` is the body of `visit_X`, `SX` its outcome, step by step. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

section
variable {σ O : Type} (W : World σ O)

/-! ### Docstrings and type comments -/

/-- `get_raw_docstring(node)`, :158-172. -/
def rawDoc (node : O) : M σ O (Option O) := do
  if !(← W.isinst node ["AsyncFunctionDef", "FunctionDef", "ClassDef", "Module"]) then return none
  if (← W.len (← W.getattr node "body")) < 1 then return none
  let node ← W.item (← W.getattr node "body") 0
  if !(← W.isinst node ["Expr"]) then return none
  let node ← W.getattr node "value"
  if ← W.isinst node ["Constant"] then
    if ← W.isinst (← W.getattr node "value") ["str"] then return some node
  return none

/-- After `get_raw_docstring(node)`: the `Constant` with a `str` that is the value of an `Expr` that is the first of `node.body`, if
`node` is a module, a class or a function; and else `None`. -/
def RawDoc {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Option O → US σ O → Prop) : Prop :=
  Then (W.isinst node ["AsyncFunctionDef", "FunctionDef", "ClassDef", "Module"] s) R fun b s =>
  if !b then k none s else
  Then (W.getattr node "body" s) R fun body s => Then (W.len body s) R fun n s =>
  if n < 1 then k none s else
  Then (W.getattr node "body" s) R fun body s => Then (W.item body 0 s) R fun e s =>
  Then (W.isinst e ["Expr"] s) R fun b s =>
  if !b then k none s else
  Then (W.getattr e "value" s) R fun c s => Then (W.isinst c ["Constant"] s) R fun b s =>
  if b then
    Then (W.getattr c "value" s) R fun v s => Then (W.isinst v ["str"] s) R fun b s => if b then k (some c) s else k none s
  else k none s

@[vis] theorem then_rawDoc {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Option O → US σ O → Prop) :
    Then (rawDoc W node s) R k ↔ RawDoc W node s R k := by simp only [rawDoc, RawDoc, vis]

def SRawDoc (node : O) (s : US σ O) (R : Out (US σ O) O (Option O)) : Prop := RawDoc W node s R fun d s => R = (.ok d, s)

/-- `get_type_comment(node)`, :174-177. -/
def typeComment (node : O) : M σ O (Option PStr) := do
  let line ← W.getattr node "lineno"
  let s ← getS
  let t := (← W.dget s.ign line).getD []
  if t != [] then return some (cs " # type: " ++ (← W.format (W.str t)))
  let c ← W.getattr node "type_comment"
  if W.isNone c then return none
  return some (cs " # type: " ++ (← W.format c))

/-- After `get_type_comment(node)`: ` # type: ` and the text of the `type: ignore` of the line `node.lineno`, or, if there is none,
of `node.type_comment`; `None` if that is `None`. -/
def TypeComment {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Option PStr → US σ O → Prop) : Prop :=
  Then (W.getattr node "lineno" s) R fun line s => Then (W.dget s.ign line s) R fun t s =>
  if t.getD [] = [] then
    Then (W.getattr node "type_comment" s) R fun c s =>
    if W.isNone c then k none s else Then (W.format c s) R fun t s => k (some (cs " # type: " ++ t)) s
  else Then (W.format (W.str (t.getD [])) s) R fun t s => k (some (cs " # type: " ++ t)) s

@[vis] theorem then_typeComment {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Option PStr → US σ O → Prop) :
    Then (typeComment W node s) R k ↔ TypeComment W node s R k := by
  simp only [typeComment, TypeComment, vis, bne_iff_ne, ne_eq, ite_not]

def STypeComment (node : O) (s : US σ O) (R : Out (US σ O) O (Option PStr)) : Prop :=
  TypeComment W node s R fun t s => R = (.ok t, s)

/-! ### Blocks -/

/-- `with self.block(): self.traverse(node.name)`. -/
def blockField (extra : Option PStr) (node : O) (name : String) : M σ O Unit := block W extra (child W node name)

/-- `:`, `extra` if there is one, and the statements `node.name` one level deeper. -/
def Block {β : Type} (extra : Option PStr) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) :
    Prop := Child W node name (s.opened W extra) R fun s => k s.back

@[vis] theorem then_blockField {β : Type} (extra : Option PStr) (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β)
    (k : Unit → US σ O → Prop) : Then (blockField W extra node n s) R k ↔ Block W extra node n s R (k ()) := by
  simp only [blockField, Block, vis]

/-- An `else:`, or `finally:`, with the statements `node.name`, if there are any. -/
def Clause {β : Type} (t : String) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Has W node name s R fun b s => if b then Block W none node name (s.line W false t) R k else k s

/-! ### Simple statements -/

/-- `visit_Expr`, :229-232. -/
def vExpr (node : O) : M σ O Unit := do
  fill W ""
  setField W pYield node "value"
  child W node "value"
def SExpr (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ChildAt W pYield node "value" (s.line W true "") R (Done R)

/-- `visit_Import`, :241-243. -/
def vImport (node : O) : M σ O Unit := do
  fill W (if ← has W node "is_lazy" then "lazy import " else "import ")
  sepField W ", " node "names"
def SImport (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "is_lazy" s R fun lazy s =>
  Children W ", " node "names" (s.line W true (if lazy then "lazy import " else "import ")) R (Done R)

/-- `visit_ImportFrom`, :245-251. -/
def vImportFrom (node : O) : M σ O Unit := do
  fill W (if ← has W node "is_lazy" then "lazy from " else "from ")
  let level ← W.getattr node "level"
  let level := if ← W.truth level then level else W.int 0
  wrP W (← W.times (cs ".") level)
  if ← has W node "module" then writeField W node "module"
  wr W " import "
  sepField W ", " node "names"
def SImportFrom (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let names (s : US σ O) : Prop := Children W ", " node "names" (s.txt W " import ") R (Done R)
  Has W node "is_lazy" s R fun lazy s =>
  Then (W.getattr node "level" (s.line W true (if lazy then "lazy from " else "from "))) R fun level s =>
  Then (W.truth level s) R fun b s =>
  Then (W.times (cs ".") (if b then level else W.int 0) s) R fun dots s =>
  Has W node "module" (s.put [W.str dots]) R fun b s =>
  if b then Then (W.getattr node "module" s) R fun m s => names (s.put [m]) else names s

/-- `visit_Assign`, :253-261. -/
def vAssign (node : O) : M σ O Unit := do
  fill W ""
  forIn_ W (← W.getattr node "targets") (fun _ target => do
    setPrecedence W pTuple [target]
    W.traverse target
    wr W " = ") ()
  child W node "value"
  let t ← typeComment W node
  if t.getD [] != [] then wrP W (t.getD [])
/-- The state after a type comment, if there is one. -/
def US.comment (s : US σ O) (W : World σ O) (t : Option PStr) : US σ O := if t.getD [] = [] then s else s.put [W.str (t.getD [])]
def SAssign (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "targets" (s.line W true "")) R fun ts s =>
  ForIn W ts s R (fun _ target s again => SetPrec W pTuple R (fun s =>
      Then (W.traverse target s) R fun _ s => again () (s.txt W " = ")) [target] s) () fun _ s =>
  Child W node "value" s R fun s => TypeComment W node s R fun t s => Done R (s.comment W t)

/-- `binop`, :834-848. -/
def binopTable : List (String × String) := [("Add", "+"), ("Sub", "-"), ("Mult", "*"), ("MatMult", "@"), ("Div", "/"), ("Mod", "%"),
  ("LShift", "<<"), ("RShift", ">>"), ("BitOr", "|"), ("BitXor", "^"), ("BitAnd", "&"), ("FloorDiv", "//"), ("Pow", "**")]
/-- `d[k]` for a `str`. -/
def lookup {α : Type} (d : List (String × α)) (k : String) : M σ O α :=
  match d.lookup k with
  | some v => pure v
  | none => raise (.py (.keyError ("'" ++ k ++ "'")))
/-- `d[k]`: the `KeyError` goes out. -/
def Look {α β : Type} (d : List (String × α)) (k : String) (s : US σ O) (R : Out (US σ O) O β) (f : α → US σ O → Prop) : Prop :=
  match d.lookup k with
  | some v => f v s
  | none => R = (.error (.py (.keyError ("'" ++ k ++ "'"))), s)
omit W in
@[vis] theorem then_lookup {α β : Type} (d : List (String × α)) (k : String) (s : US σ O) (R : Out (US σ O) O β)
    (f : α → US σ O → Prop) : Then (lookup d k s) R f ↔ Look d k s R f := by
  unfold lookup Look; cases d.lookup k <;> simp only [vis]

/-- `node.op.__class__.__name__`. -/
def opName (node : O) : M σ O String := do W.clsName (← W.getattr node "op")
def OpName {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : String → US σ O → Prop) : Prop :=
  Then (W.getattr node "op" s) R fun o s => Then (W.clsName o s) R k
@[vis] theorem then_opName {β : Type} (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : String → US σ O → Prop) :
    Then (opName W node s) R k ↔ OpName W node s R k := by simp only [opName, OpName, vis]

/-- `visit_AugAssign`, :263-267. -/
def vAugAssign (node : O) : M σ O Unit := do
  fill W ""
  child W node "target"
  wr W (" " ++ (← lookup binopTable (← opName W node)) ++ "= ")
  child W node "value"
def SAugAssign (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "target" (s.line W true "") R fun s => OpName W node s R fun c s => Look binopTable c s R fun op s =>
  Child W node "value" (s.txt W (" " ++ op ++ "= ")) R (Done R)

/-- `visit_AnnAssign`, :269-277. -/
def vAnnAssign (node : O) : M σ O Unit := do
  fill W ""
  let c ← if !(← has W node "simple") then do W.isinst (← W.getattr node "target") ["Name"] else pure false
  delimitIf W "(" ")" c (child W node "target")
  wr W ": "
  child W node "annotation"
  if ← has W node "value" then
    wr W " = "
    child W node "value"
def SAnnAssign (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let rest (parens : Bool) (s : US σ O) : Prop :=
    Child W node "target" (s.txtIf W (parens = true) "(") R fun s =>
    Child W node "annotation" ((s.txtIf W (parens = true) ")").txt W ": ") R fun s =>
    Has W node "value" s R fun b s => if b then Child W node "value" (s.txt W " = ") R (Done R) else Done R s
  Has W node "simple" (s.line W true "") R fun simple s =>
  if !simple then Then (W.getattr node "target" s) R fun t s => Then (W.isinst t ["Name"] s) R rest else rest false s

/-- `visit_Return`, :279-283. -/
def vReturn (node : O) : M σ O Unit := do
  fill W "return"
  if ← has W node "value" then
    wr W " "
    child W node "value"
def SReturn (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "value" (s.line W true "return") R fun b s =>
  if b then Child W node "value" (s.txt W " ") R (Done R) else Done R s

/-- `visit_Pass`, :285-286, `visit_Break`, :288-289, and `visit_Continue`, :291-292. -/
def vPass (_node : O) : M σ O Unit := fill W "pass"
def vBreak (_node : O) : M σ O Unit := fill W "break"
def vContinue (_node : O) : M σ O Unit := fill W "continue"
def SPass (_node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Done R (s.line W true "pass")
def SBreak (_node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Done R (s.line W true "break")
def SContinue (_node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Done R (s.line W true "continue")

/-- `visit_Delete`, :294-296. -/
def vDelete (node : O) : M σ O Unit := do
  fill W "del "
  sepField W ", " node "targets"
def SDelete (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "targets" (s.line W true "del ") R (Done R)

/-- `visit_Assert`, :298-303. -/
def vAssert (node : O) : M σ O Unit := do
  fill W "assert "
  child W node "test"
  if ← has W node "msg" then
    wr W ", "
    child W node "msg"
def SAssert (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "test" (s.line W true "assert ") R fun s => Has W node "msg" s R fun b s =>
  if b then Child W node "msg" (s.txt W ", ") R (Done R) else Done R s

/-- `visit_Global`, :305-307, and `visit_Nonlocal`, :309-311. -/
def vGlobal (node : O) : M σ O Unit := do
  fill W "global "
  interleave W (wr W ", ") (fun _ x => write [x]) (← W.getattr node "names") ()
def vNonlocal (node : O) : M σ O Unit := do
  fill W "nonlocal "
  interleave W (wr W ", ") (fun _ x => write [x]) (← W.getattr node "names") ()
/-- The names themselves, with `", "` between them. -/
def Names (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "names" s) R fun v s => SepTxt W ", " v s R (fun _ x s r => r = (.ok (), s.put [x])) () (Done R)
def SGlobal (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Names W node (s.line W true "global ") R
def SNonlocal (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Names W node (s.line W true "nonlocal ") R

/-- `visit_Raise`, :337-347. -/
def vRaise (node : O) : M σ O Unit := do
  fill W "raise"
  if !(← has W node "exc") then
    if ← has W node "cause" then raise (.py (.valueError "Node can't use cause without an exception."))
    return ()
  wr W " "
  child W node "exc"
  if ← has W node "cause" then
    wr W " from "
    child W node "cause"
def SRaise (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "exc" (s.line W true "raise") R fun exc s =>
  if !exc then Has W node "cause" s R fun b s =>
    if b then R = (.error (.py (.valueError "Node can't use cause without an exception.")), s) else Done R s
  else Child W node "exc" (s.txt W " ") R fun s => Has W node "cause" s R fun b s =>
    if b then Child W node "cause" (s.txt W " from ") R (Done R) else Done R s

/-! ### `try` -/

/-- `do_visit_try`, :349-362. -/
def doTry (node : O) : M σ O Unit := do
  fill W "try" false
  blockField W none node "body"
  forIn_ W (← W.getattr node "handlers") (fun _ ex => W.traverse ex) ()
  if ← has W node "orelse" then
    fill W "else" false
    blockField W none node "orelse"
  if ← has W node "finalbody" then
    fill W "finally" false
    blockField W none node "finalbody"
def SDoTry (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Block W none node "body" (s.line W false "try") R fun s =>
  Then (W.getattr node "handlers" s) R fun hs s =>
  ForIn W hs s R (fun _ ex s again => Then (W.traverse ex s) R again) () fun _ s =>
  Clause W "else" node "orelse" s R fun s => Clause W "finally" node "finalbody" s R (Done R)

/-- `visit_Try`, :364-370, and `visit_TryStar`, :372-378. -/
def vTry (node : O) : M σ O Unit := do
  let s ← getS
  finallyX (do
    modS fun s => { s with star := false }
    doTry W node) (modS fun s' => { s' with star := s.star })
def vTryStar (node : O) : M σ O Unit := do
  let s ← getS
  finallyX (do
    modS fun s => { s with star := true }
    doTry W node) (modS fun s' => { s' with star := s.star })
/-- The outcome of `do_visit_try` with `_in_try_star` as it is said here; after a value and after an exception it is what it was. -/
def STry (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ∃ r, SDoTry W node { s with star := false } r ∧ R = (r.1, { r.2 with star := s.star })
def STryStar (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ∃ r, SDoTry W node { s with star := true } r ∧ R = (r.1, { r.2 with star := s.star })

/-- `visit_ExceptHandler`, :380-389. -/
def vExceptHandler (node : O) : M σ O Unit := do
  let s ← getS
  fill W (if s.star then "except*" else "except") false
  if ← has W node "type" then
    wr W " "
    child W node "type"
  if ← has W node "name" then
    wr W " as "
    writeField W node "name"
  blockField W none node "body"
def SExceptHandler (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let body (s : US σ O) : Prop := Block W none node "body" s R (Done R)
  let name (s : US σ O) : Prop := Has W node "name" s R fun b s =>
    if b then Then (W.getattr node "name" (s.txt W " as ")) R fun v s => body (s.put [v]) else body s
  Has W node "type" (s.line W false (if s.star then "except*" else "except")) R fun b s =>
  if b then Child W node "type" (s.txt W " ") R name else name s

/-! ### Loops, `if`, `with` and `match` -/

/-- `_for_helper(fill, node)`, :479-490. -/
def forHelper (text : String) (node : O) : M σ O Unit := do
  fill W text false
  setField W pTuple node "target"
  child W node "target"
  wr W " in "
  child W node "iter"
  let t ← typeComment W node
  blockField W t node "body"
  if ← has W node "orelse" then
    fill W "else" false
    blockField W none node "orelse"
def SForHelper (text : String) (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ChildAt W pTuple node "target" (s.line W false text) R fun s => Child W node "iter" (s.txt W " in ") R fun s =>
  TypeComment W node s R fun t s => Block W t node "body" s R fun s => Clause W "else" node "orelse" s R (Done R)
/-- `visit_For`, :473-474, and `visit_AsyncFor`, :476-477. -/
def vFor (node : O) : M σ O Unit := forHelper W "for " node
def vAsyncFor (node : O) : M σ O Unit := forHelper W "async for " node

/-- `visit_If`, :492-508. -/
def vIf (node : O) : M σ O Unit := do
  fill W "if " false
  child W node "test"
  blockField W none node "body"
  let node ← whileX (fun node => do
    let c ← if ← has W node "orelse" then do
        if (← W.len (← W.getattr node "orelse")) = 1 then W.isinst (← W.item (← W.getattr node "orelse") 0) ["If"] else pure false
      else pure false
    if c then
      let node ← W.item (← W.getattr node "orelse") 0
      fill W "elif " false
      child W node "test"
      blockField W none node "body"
      return .inl node
    else return .inr node) W.fuel node
  if ← has W node "orelse" then
    fill W "else" false
    blockField W none node "orelse"
/-- As long as `orelse` is a single `If`, that is the next node, written as an `elif`; an `else` for the `orelse` of the last. -/
def SIf (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "test" (s.line W false "if ") R fun s => Block W none node "body" s R fun s =>
  LoopThen (fun node s again (stop : O → US σ O → Prop) =>
    let next (c : Bool) (s : US σ O) : Prop :=
      if c then
        Then (W.getattr node "orelse" s) R fun l s => Then (W.item l 0 s) R fun node s =>
        Child W node "test" (s.line W false "elif ") R fun s => Block W none node "body" s R (again node)
      else stop node s
    Has W node "orelse" s R fun b s =>
    if b then Then (W.getattr node "orelse" s) R fun l s => Then (W.len l s) R fun n s =>
      if n = 1 then Then (W.getattr node "orelse" s) R fun l s => Then (W.item l 0 s) R fun x s =>
        Then (W.isinst x ["If"] s) R next
      else next false s
    else next false s) R (fun node s => Clause W "else" node "orelse" s R (Done R)) W.fuel node s

/-- `visit_While`, :510-518. -/
def vWhile (node : O) : M σ O Unit := do
  fill W "while " false
  child W node "test"
  blockField W none node "body"
  if ← has W node "orelse" then
    fill W "else" false
    blockField W none node "orelse"
def SWhile (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "test" (s.line W false "while ") R fun s => Block W none node "body" s R fun s =>
  Clause W "else" node "orelse" s R (Done R)

/-- `visit_With`, :520-524, and `visit_AsyncWith`, :526-530. -/
def vWith (node : O) : M σ O Unit := do
  fill W "with " false
  sepField W ", " node "items"
  let t ← typeComment W node
  blockField W t node "body"
def vAsyncWith (node : O) : M σ O Unit := do
  fill W "async with " false
  sepField W ", " node "items"
  let t ← typeComment W node
  blockField W t node "body"
def SWith (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "items" (s.line W false "with ") R fun s => TypeComment W node s R fun t s =>
  Block W t node "body" s R (Done R)
def SAsyncWith (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "items" (s.line W false "async with ") R fun s => TypeComment W node s R fun t s =>
  Block W t node "body" s R (Done R)

/-- `visit_Match`, :985-990. -/
def vMatch (node : O) : M σ O Unit := do
  fill W "match " false
  child W node "subject"
  block W none do
    forIn_ W (← W.getattr node "cases") (fun _ case => W.traverse case) ()
def SMatch (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "subject" (s.line W false "match ") R fun s => Then (W.getattr node "cases" (s.opened W none)) R fun cs s =>
  ForIn W cs s R (fun _ c s again => Then (W.traverse c s) R again) () fun _ s => Done R s.back

/-- `visit_match_case`, :1079-1086. -/
def vMatchCase (node : O) : M σ O Unit := do
  fill W "case " false
  child W node "pattern"
  if ← has W node "guard" then
    wr W " if "
    child W node "guard"
  blockField W none node "body"
def SMatchCase (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let body (s : US σ O) : Prop := Block W none node "body" s R (Done R)
  Child W node "pattern" (s.line W false "case ") R fun s => Has W node "guard" s R fun b s =>
  if b then Child W node "guard" (s.txt W " if ") R body else body s

/-- `visit_withitem`, :1073-1077. -/
def vWithitem (node : O) : M σ O Unit := do
  child W node "context_expr"
  if ← has W node "optional_vars" then
    wr W " as "
    child W node "optional_vars"
def SWithitem (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "context_expr" s R fun s => Has W node "optional_vars" s R fun b s =>
  if b then Child W node "optional_vars" (s.txt W " as ") R (Done R) else Done R s

/-- `visit_alias`, :1068-1071. -/
def vAlias (node : O) : M σ O Unit := do
  writeField W node "name"
  if ← has W node "asname" then wrP W (← W.cat (cs " as ") (← W.getattr node "asname"))
def SAlias (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun v s => Has W node "asname" (s.put [v]) R fun b s =>
  if b then Then (W.getattr node "asname" s) R fun a s => Then (W.cat (cs " as ") a s) R fun t s => Done R (s.put [W.str t])
  else Done R s

/-! ### Proofs -/

theorem rawDoc_is : ExactlyV Option rawDoc SRawDoc := by
  intro σ O W node s R; rw [← then_last]; simp only [SRawDoc, vis]
theorem typeComment_is : ExactlyV (fun _ => Option PStr) typeComment STypeComment := by
  intro σ O W node s R; rw [← then_last]; simp only [STypeComment, vis]

theorem comment_ite (t : Option PStr) (s : US σ O) (P : US σ O → Prop) :
    (if (t.getD [] != []) = true then P (s.put [W.str (t.getD [])]) else P s) ↔ P (s.comment W t) := by
  unfold US.comment; by_cases h : t.getD [] = [] <;> simp [h]

local macro "steps" "[" f:ident "," S:ident "]" : tactic =>
  `(tactic| (intro σ O W node s R; rw [done_iff]; simp only [$f:ident, $S:ident, vis, Clause, Names, SetPrec, ChildAt, exists_eq_left]))

theorem expr_is : Exactly vExpr SExpr := by steps [vExpr, SExpr]
theorem import_is : Exactly vImport SImport := by steps [vImport, SImport]
theorem importFrom_is : Exactly vImportFrom SImportFrom := by steps [vImportFrom, SImportFrom]
theorem assign_is : Exactly vAssign SAssign := by steps [vAssign, SAssign]; simp only [comment_ite]
theorem augAssign_is : Exactly vAugAssign SAugAssign := by steps [vAugAssign, SAugAssign]
theorem annAssign_is : Exactly vAnnAssign SAnnAssign := by steps [vAnnAssign, SAnnAssign]
theorem return_is : Exactly vReturn SReturn := by steps [vReturn, SReturn]
theorem pass_is : Exactly vPass SPass := by steps [vPass, SPass]
theorem break_is : Exactly vBreak SBreak := by steps [vBreak, SBreak]
theorem continue_is : Exactly vContinue SContinue := by steps [vContinue, SContinue]
theorem delete_is : Exactly vDelete SDelete := by steps [vDelete, SDelete]
theorem assert_is : Exactly vAssert SAssert := by steps [vAssert, SAssert]
theorem global_is : Exactly vGlobal SGlobal := by steps [vGlobal, SGlobal]; rfl
theorem nonlocal_is : Exactly vNonlocal SNonlocal := by steps [vNonlocal, SNonlocal]; rfl
theorem raise_is : Exactly vRaise SRaise := by steps [vRaise, SRaise]
theorem doTry_is : Exactly doTry SDoTry := by steps [doTry, SDoTry]
theorem try_is : Exactly vTry STry := by
  intro σ O W node s R
  simp only [STry, doTry_is σ O W node, exists_eq_left]
  have : vTry W node s = ((doTry W node { s with star := false }).1, { (doTry W node { s with star := false }).2 with star := s.star }) := rfl
  rw [this]
theorem tryStar_is : Exactly vTryStar STryStar := by
  intro σ O W node s R
  simp only [STryStar, doTry_is σ O W node, exists_eq_left]
  have : vTryStar W node s = ((doTry W node { s with star := true }).1, { (doTry W node { s with star := true }).2 with star := s.star }) := rfl
  rw [this]
theorem exceptHandler_is : Exactly vExceptHandler SExceptHandler := by steps [vExceptHandler, SExceptHandler]
theorem forHelper_is (t : String) : Exactly (fun W => forHelper W t) (fun W => SForHelper W t) := by steps [forHelper, SForHelper]
theorem if_is : Exactly vIf SIf := by steps [vIf, SIf]
theorem while_is : Exactly vWhile SWhile := by steps [vWhile, SWhile]
theorem with_is : Exactly vWith SWith := by steps [vWith, SWith]
theorem asyncWith_is : Exactly vAsyncWith SAsyncWith := by steps [vAsyncWith, SAsyncWith]
theorem match_is : Exactly vMatch SMatch := by steps [vMatch, SMatch]
theorem matchCase_is : Exactly vMatchCase SMatchCase := by steps [vMatchCase, SMatchCase]
theorem withitem_is : Exactly vWithitem SWithitem := by steps [vWithitem, SWithitem]
theorem alias_is : Exactly vAlias SAlias := by steps [vAlias, SAlias]

end
end PyLean.PyGrammar.Unparse.Vis
