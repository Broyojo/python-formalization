import PyLean.TextLibs.Xs.Doc
import PyLean.TextLibs.Xs.DocWrong
import PyLean.TextLibs.Pyd.HtmlWrong

/-! The laws of markup, docroutine, docserver and generate_html_documentation of Lib/xmlrpc/server.py for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- A left out escape is None, and each of the three others an empty dict. -/
def MarkupDocLaw (p : V → O → O → O → O → M V) : Prop := ∀ t e f c m e' f' c' m', Arg e .none e' → Arg f (.dict .nil) f' → Arg c (.dict .nil) c' → Arg m (.dict .nil) m' → ∀ w s, MarkupDocAt t e' f' c' m' w s (p t e f c m w s)
/-- mod is not looked at. -/
def RoutineLaw (p : V → V → O → O → O → O → O → M V) : Prop := ∀ o n mod f c m cl f' c' m' cl', Arg f (.dict .nil) f' → Arg c (.dict .nil) c' → Arg m (.dict .nil) m' → Arg cl .none cl' → ∀ w s, RoutineAt o n f' c' m' cl' w s (p o n mod f c m cl w s)
def routineA (o n : V) (_mod f c m cl : O) : M V := routine o n (dflt f noDict) (dflt c noDict) (dflt m noDict) (dflt cl .none)
def DocServerLaw (p : V → V → V → M V) : Prop := ∀ n d m w s, DocServerAt n d m w s (p n d m w s)
def GenerateLaw (p : Nat → M V) : Prop := (∀ n w s, GenerateAt n w s (p n w s)) ∧ Settled p
def HtmlHere : Prop := MarkupDocLaw markupDocA ∧ RoutineLaw routineA ∧ DocServerLaw docServer ∧ GenerateLaw generate
theorem htmlHere : HtmlHere := ⟨fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact markupDoc_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact routine_iff.2 rfl, fun _ _ _ _ _ => docServer_iff.2 rfl, ⟨fun _ _ _ => generate_iff.2 rfl, generate_settled⟩⟩

/-! ### markup -/
theorem mark_wrong {p : V → O → O → O → O → M V} (t : V) (e : O) (l) (d : look [] (p t e none none none (tell l) e0) ≠ look [] (markupDocA t e none none none (tell l) e0)) : ¬MarkupDocLaw p :=
  fun L => law_wrong (fun _ _ _ => markupDoc_iff) [] _ _ d (L t e none none none _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- That of pydoc: its names have no dots, and its addresses need no end of a word. -/
theorem markup_doc_wrong1 : ¬MarkupDocLaw markupA := mark_wrong (st "a.b(") none [okS "", okS "l", okS "("] (by decide +kernel)
/-- In front of a ( the self. stays, and only the methods are looked up. -/
theorem markup_doc_wrong2 : ¬MarkupDocLaw (fun t e f c m => do if t = st "self.f(" then (do let r ← markupA t e f c m; return r) else markupDocA t e f c m) := mark_wrong (st "self.f(") none [okS "", okS "l", okS "("] (by decide +kernel)
/-- A given escape is not used. -/
theorem markup_doc_wrong3 : ¬MarkupDocLaw (fun t _ f c m => markupDocA t none f c m) := mark_wrong (st "") (some (.obj 1)) [ok (.bool true), okS "e"] (by decide +kernel)
/-- None is an empty text. -/
theorem markup_doc_wrong4 : ¬MarkupDocLaw (fun t e f c m => markupDocA (if t = .none then st "" else t) e f c m) := mark_wrong .none none [okS ""] (by decide +kernel)
/-- A name is looked up among the functions too, when there is no ( behind it. -/
theorem markup_doc_wrong5 : ¬MarkupDocLaw (fun t e f c m => relog "self.namelink" (fun c => { c with args := c.args ++ [.dict .nil] }) (markupDocA t e f c m)) := mark_wrong (st "f") none [okS "", okS "l", okS ""] (by decide +kernel)
/-- An exception of escape leaves the text as it is. -/
theorem markup_doc_wrong6 : ¬MarkupDocLaw (fun t e f c m => tryX (markupDocA t e f c m) ["Exception"] fun _ => return t) := mark_wrong (st "") none [boom] (by decide +kernel)
/-- An object that has no buffer is told as bytes are. -/
theorem markup_doc_wrong7 : ¬MarkupDocLaw (fun t e f c m => tryX (markupDocA t e f c m) ["TypeError"] fun _ => raise (typeX (cs "cannot use a string pattern on a bytes-like object"))) := mark_wrong (.obj 1) none [boom] (by decide +kernel)

/-! ### docroutine -/
theorem rout_wrong {p : V → V → O → O → O → O → O → M V} (o : V) (cl : O) (l) (d : look [] (p o (st "n") none none none none cl (tell l) e0) ≠ look [] (routineA o (st "n") none none none none cl (tell l) e0)) : ¬RoutineLaw p :=
  fun L => law_wrong (fun _ _ _ => routine_iff) [] _ _ d (L o (st "n") none none none none cl _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
def told3 (l : List A) : List A := [okS "-n", okS "n"] ++ l
/-- The class is left out of the anchor. -/
theorem routine_wrong1 : ¬RoutineLaw (fun o n mod f c m _ => routineA o n mod f c m none) := rout_wrong (Dt.tupleV [st "(a)", st "d"]) (some (.obj 5)) ([ok (.bool true), okS "C"] ++ told3 [okS "D"]) (by decide +kernel)
/-- The members of a tuple change places. -/
theorem routine_wrong2 : ¬RoutineLaw (fun o n mod f c m cl => routineA (match Dt.tupleOf o with | some [a, b] => Dt.tupleV [b, a] | _ => o) n mod f c m cl) := rout_wrong (Dt.tupleV [st "(a)", st "d"]) none (told3 [okS "D"]) (by decide +kernel)
/-- A tuple without arguments has () for them. -/
theorem routine_wrong3 : ¬RoutineLaw (fun o n mod f c m cl => routineA (match Dt.tupleOf o with | some [.none, b] => Dt.tupleV [st "()", b] | _ => o) n mod f c m cl) := rout_wrong (Dt.tupleV [.none, st "d"]) none (told3 [okS "D"]) (by decide +kernel)
/-- A signature that raises counts as (...). -/
theorem routine_wrong4 : ¬RoutineLaw (fun o n mod f c m cl => tryX (routineA o n mod f c m cl) ["ValueError"] fun _ => return st "(...)") := rout_wrong (.obj 1) none (told3 [ok (.bool true), .error (valueX "no")]) (by decide +kernel)
/-- The documentation is not marked up with preformat. -/
theorem routine_wrong5 : ¬RoutineLaw (fun o n mod f c m cl => relog "self.markup" (fun c => { c with args := c.args.set 1 .none }) (routineA o n mod f c m cl)) := rout_wrong (Dt.tupleV [st "(a)", st "d"]) none (told3 [okS "D"]) (by decide +kernel)
/-- An empty documentation gets its tags as well. -/
theorem routine_wrong6 : ¬RoutineLaw (fun o n mod f c m cl => do match textOf (← routineA o n mod f c m cl) with | some t => return .str (joinS (cs "</dt><dd><tt></tt></dd></dl>") (splitS (cs "</dt></dl>") t.length t)) | none => raise badShape) := rout_wrong (Dt.tupleV [st "(a)", .none]) none (told3 [okS ""]) (by decide +kernel)

/-! ### docserver -/
def twoM : V := dictV [(st "b", .obj 1), (st "a", .obj 2)]
def served (l : List A) : List A := [ok (.int 1), ok (.int 2), okS "S", okS "H", okS "D"] ++ l
theorem serv_wrong {p : V → V → V → M V} (m : V) (l) (d : look [] (p (st "s") (st "d") m (tell l) e0) ≠ look [] (docServer (st "s") (st "d") m (tell l) e0)) : ¬DocServerLaw p := fun L => law_wrong (fun _ _ _ => docServer_iff) [] _ _ d (L _ _ m _ _)
/-- The methods stand in the order of the dict. -/
theorem docServer_wrong1 : ¬DocServerLaw (fun n d m => do
    let l ← pairsM m
    let f ← anchors l []
    let head ← fill1 "<big><big><strong>" (← call "self.escape" [n]) "</strong></big></big>"
    let result ← call "self.heading" [head]
    let d ← wrapped "<tt>" (← call "self.markup" [d, pre, dictV f]) "</tt>"
    let result ← addM result (← fill1 "<p>" d "</p>\n")
    addM result (← call "self.bigsection" [st "Methods", st "functions", ← joinM (← sections (dictV f) l [])])) := serv_wrong twoM (served [okS "1", okS "2", okS "B"]) (by decide +kernel)
/-- Only the names have anchors, and not the functions. -/
theorem docServer_wrong2 : ¬DocServerLaw (fun n d m => relog "self.docroutine" (fun c => { c with kw := [(cs "funcs", dictV [(st "b", st "#-b"), (st "a", st "#-a")])] }) (docServer n d m)) := serv_wrong twoM (served [okS "1", okS "2", okS "B"]) (by decide +kernel)
/-- The name is not escaped. -/
theorem docServer_wrong3 : ¬DocServerLaw (fun n d m => relog "self.heading" (fun c => { c with args := [st "<big><big><strong>s</strong></big></big>"] }) (docServer n d m)) := serv_wrong twoM (served [okS "1", okS "2", okS "B"]) (by decide +kernel)
/-- A method that cannot be shown is passed over. -/
theorem docServer_wrong4 : ¬DocServerLaw (fun n d m => tryX (docServer n d m) ["Exception"] fun _ => return st "H") := serv_wrong twoM (served [boom]) (by decide +kernel)
/-- An unhashable value in the dict is no error. -/
theorem docServer_wrong5 : ¬DocServerLaw (fun n d m => docServer n d (match pairsOf m with | some l => dictV (l.filter fun p => (listOf p.2).isNone) | none => m)) := serv_wrong (dictV [(st "a", V.list [st "x"])]) (served [okS "B"]) (by decide +kernel)

/-! ### generate_html_documentation -/
def gS (i : V) (f : List (V × V)) : S := have_ [("self.funcs", dictV f), ("self.instance", i), ("self.server_name", st "N"), ("self.server_documentation", st "D"), ("self.server_title", st "T")]
theorem gene_wrong {p : Nat → M V} (l : List A) (s) (d : look [] (p 5 (tell (ok (V.list [st "a"]) :: l)) s) ≠ look [] (generate 5 (tell (ok (V.list [st "a"]) :: l)) s)) : ¬GenerateLaw p := fun L => law_wrong (fun _ _ _ => generate_iff) [] _ _ d (L.1 _ _ _)
def no : A := ok (.bool false)
def yes : A := ok (.bool true)
/-- The title is not escaped. -/
theorem generate_wrong1 : ¬GenerateLaw (fun n => relog "ServerHTMLDoc().page" (fun c => { c with args := st "T" :: c.args.drop 1 }) (generate n)) := gene_wrong [okS "P", okS "t", okS "page"] (gS .none [(st "a", .obj 1)]) (by decide +kernel)
def strictly (n : Nat) (k : V) : M V := do
  let a ← askInstance "_get_method_argstring" k
  let h ← askInstance "_methodHelp" k
  if (← someTold a h) = .bool true then return Dt.tupleV [a, h]
  else if (← call "hasattr" [← ownA "self.instance" gen, st "_dispatch"]).truth = true then return Dt.tupleV [a, h]
  else resolve n (← ownA "self.instance" gen) k (.bool true)
def strictAll (n : Nat) : M V := do
  let l ← forA (← call "self.system_listMethods") (fun k l => strictly n k >>= fun m => putD k m l) n []
  let d ← call "ServerHTMLDoc().docserver" [← ownA "self.server_name" gen, ← ownA "self.server_documentation" gen, dictV l]
  call "ServerHTMLDoc().page" [← call "html.escape" [← ownA "self.server_title" gen], d]
/-- A method that the instance does not have is an error. -/
theorem generate_wrong2 : ¬GenerateLaw strictAll := gene_wrong [no, no, no, .error attrE, okS "P", okS "t", okS "page"] (gS (.obj 9) []) (by decide +kernel)
/-- With a _dispatch the attribute is looked up all the same. -/
theorem generate_wrong3 : ¬GenerateLaw (fun n => fun w s => generate n { w with run := fun c s => if c.args.getLast? = some (st "_dispatch") then (.ok (.bool false), (w.run c s).2) else w.run c s } s) := gene_wrong [no, no, yes, okS "P", okS "t", okS "page"] (gS (.obj 9) []) (by decide +kernel)
/-- A name without a function and without an instance is passed over. -/
theorem generate_wrong4 : ¬GenerateLaw (fun n => tryX (generate n) ["AssertionError"] fun _ => call "ServerHTMLDoc().page" [st "T", st ""]) := gene_wrong [] (gS .none []) (by decide +kernel)
/-- The documentation is left out. -/
theorem generate_wrong5 : ¬GenerateLaw (fun n => relog "ServerHTMLDoc().docserver" (fun c => { c with args := c.args.set 1 (st "") }) (generate n)) := gene_wrong [okS "P", okS "t", okS "page"] (gS .none [(st "a", .obj 1)]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
