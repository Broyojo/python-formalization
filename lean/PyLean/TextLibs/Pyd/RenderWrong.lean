import PyLean.TextLibs.Pyd.Render

/-! Wrong functions for the laws of Render.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def PagerLaw (p : V → Option V → M V) : Prop := ∀ t x v, Arg x (st "") v → ∀ w s, PagerAt t v w s (p t x w s)
theorem pager_here : PagerLaw pagerA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact pager_iff.2 rfl
theorem pager_wrong {p} (x w) (d : look ["pydoc.pager"] (p (.obj 1) x w ab) ≠ look ["pydoc.pager"] (pagerA (.obj 1) x w ab)) : ¬PagerLaw p := fun L => law_wrong (fun _ _ _ => pager_iff) ["pydoc.pager"] w ab d (L _ x _ (arg_iff.2 rfl) w ab)
/-- The title is not handed on. -/
theorem pager_wrong1 : ¬PagerLaw (fun t x => altered (renamed "call" fun c => { c with args := c.args.take 2 }) (pagerA t x)) := pager_wrong (some (st "a")) (tell [o 2]) (by decide +kernel)
/-- The function is not kept for the next time. -/
theorem pager_wrong2 : ¬PagerLaw (fun t x => do let p ← call "get_pager"; let _ ← call "call" [p, t, dflt x (st "")]; return .none) := pager_wrong none (tell [o 2]) (by decide +kernel)
/-- A title that is left out is None. -/
theorem pager_wrong3 : ¬PagerLaw (fun t x => pagerA t (some (dflt x .none))) := pager_wrong none (tell [o 2]) (by decide +kernel)
/-- It is kept only when it has not raised. -/
theorem pager_wrong4 : ¬PagerLaw (fun t x => do let p ← call "get_pager"; let _ ← call "call" [p, t, dflt x (st "")]; set "pydoc.pager" p; return .none) := pager_wrong none (tell [o 2, KE]) (by decide +kernel)
/-- What the pager gives comes back. -/
theorem pager_wrong5 : ¬PagerLaw (fun t x => do let p ← call "get_pager"; set "pydoc.pager" p; call "call" [p, t, dflt x (st "")]) := pager_wrong none (tell [o 2, o 3]) (by decide +kernel)

def RenderLaw (p : V → Option V → Option V → Option V → M V) : Prop := ∀ t a b c l f r, Arg a (st "Python Library Documentation: %s") l → Arg b (.int 0) f → Arg c .none r → ∀ w s, RenderAt t l f r w s (p t a b c w s)
theorem render_here : RenderLaw renderDocA := fun _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact render_iff.2 rfl
theorem render_wrong {p} (a b c w) (d : look [] (p (.obj 1) a b c w ab) ≠ look [] (renderDocA (.obj 1) a b c w ab)) : ¬RenderLaw p := fun L =>
  law_wrong (fun _ _ _ => render_iff) [] w ab d (L _ a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)
def duo (a b : V) : A := .ok (V.list [a, b])
/-- An instance of no name in a module 5 of name m, for which nothing is true -/
def inst (name : V) : World := tell [duo (.obj 1) name, tx "C", o 5, tx "m", no, no, no, no, no, no, o 6, o 7, tx "doc"]
/-- The type is shown, but not said to be of an object. -/
theorem render_wrong1 : ¬RenderLaw (fun t a b c => do match ← renderDocA t a b c with | .str x => return .str (if x = cs "Python Library Documentation: C in module m object\n\ndoc" then cs "Python Library Documentation: C in module m\n\ndoc" else x) | v => return v) :=
  render_wrong none none none (inst .none) (by decide +kernel)
/-- The part behind the last dot is said to be the place. -/
theorem render_wrong2 : ¬RenderLaw (fun t a b c => do match ← renderDocA t a b c with | .str x => return .str (if x = cs "C in a.b object\n\n" then cs "C in c object\n\n" else x) | v => return v) :=
  render_wrong (some (st "%s")) none none (tell [duo (.obj 1) (st "a.b.c"), tx "C", o 5, no, no, no, no, no, no, o 6, o 7, tx ""]) (by decide +kernel)
/-- The renderer that is given is not used. -/
theorem render_wrong3 : ¬RenderLaw (fun t a b _ => renderDocA t a b none) := render_wrong none none (some (.obj 9)) (tell [duo (.obj 1) .none, tx "C", ok, yes, o 7, tx ""]) (by decide +kernel)
/-- The name is not handed to the renderer. -/
theorem render_wrong4 : ¬RenderLaw (fun t a b c => altered (renamed "call" fun x => { x with args := x.args.take 2 }) (renderDocA t a b c)) := render_wrong none none none (tell [duo (.obj 1) (st "a"), tx "C", ok, yes, o 7, tx ""]) (by decide +kernel)
/-- A docstring of the object is not asked for. -/
theorem render_wrong5 : ¬RenderLaw (fun t a b c w s => renderDocA t a b c { w with run := fun x s => if x.fn = cs "_getdoc" then (.ok .none, s.attrs) else w.run x s } s) := render_wrong none none none (tell [duo (.obj 1) .none, tx "C", ok, no, no, no, no, yes, o 7, tx ""]) (by decide +kernel)
/-- A module is said to be in itself. -/
theorem render_wrong6 : ¬RenderLaw (fun t a b c => do match ← renderDocA t a b c with | .str x => return .str (if x = cs "module m\n\n" then cs "module m in module m\n\n" else x) | v => return v) := render_wrong (some (st "%s")) none none (tell [duo (.obj 1) (st "m"), tx "module m", o 1, yes, o 7, tx ""]) (by decide +kernel)
/-- forceload is not handed on. -/
theorem render_wrong7 : ¬RenderLaw (fun t a _ c => renderDocA t a none c) := render_wrong none (some (.int 1)) none (tell [KE]) (by decide +kernel)
/-- A title without a place for the description is taken as it is. -/
theorem render_wrong8 : ¬RenderLaw (fun t a b c => tryX (renderDocA t a b c) ["TypeError"] fun _ => return st "a\n\n") := render_wrong (some (st "a")) none none (tell [duo (.obj 1) .none, tx "C", ok, yes, o 7, tx ""]) (by decide +kernel)

def DocLaw (p : V → Option V → Option V → Option V → Option V → M V) : Prop := ∀ t a b c d l f o i, Arg a (st "Python Library Documentation: %s") l → Arg b (.int 0) f → Arg c .none o → Arg d (.bool false) i → ∀ w s, DocAt t l f o i w s (p t a b c d w s)
theorem doc_here : DocLaw docA := fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact doc_iff.2 rfl
theorem doc_wrong {p} (t c d w) (h : look [] (p t none none c d w ab) ≠ look [] (docA t none none c d w ab)) : ¬DocLaw p := fun L =>
  law_wrong (fun _ _ _ => doc_iff) [] w ab h (L t none none c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)
def gone : A := .error (builtinX "ModuleNotFoundError" ["ImportError"] (cs "gone"))
/-- An ImportError goes on also without is_cli. -/
theorem doc_wrong1 : ¬DocLaw (fun t a b c _ => docA t a b c (some (.bool true))) := doc_wrong (st "a") none none (tell [gone]) (by decide +kernel)
/-- An ImportError is printed also for is_cli. -/
theorem doc_wrong2 : ¬DocLaw (fun t a b c _ => docA t a b c none) := doc_wrong (st "a") none (some (.bool true)) (tell [gone]) (by decide +kernel)
/-- An output gets no text for an ImportError. -/
theorem doc_wrong3 : ¬DocLaw (fun t a b c d => altered (renamed "call" fun x => { x with args := x.args.take 1 }) (docA t a b c d)) := doc_wrong (st "a") (some (.obj 2)) none (tell [gone, o 3]) (by decide +kernel)
/-- An output gets the text with bold print. -/
theorem doc_wrong4 : ¬DocLaw (fun t a b c d => altered (renamed "render_doc" fun x => { x with args := x.args.take 3 }) (docA t a b c d)) := doc_wrong (st "a") (some (.obj 2)) none (tell [tx "x", o 3]) (by decide +kernel)
/-- The name comes before the qualified name. -/
theorem doc_wrong5 : ¬DocLaw (fun t a b c d => altered (renamed "getattr" fun x => { x with args := [t, st "__name__", .none] }) (docA t a b c d)) := doc_wrong (.obj 1) none none (tell [tx "A.f"]) (by decide +kernel)
/-- Any exception is printed. -/
theorem doc_wrong6 : ¬DocLaw (fun t a b c d => tryX (docA t a b c d) ["Exception"] fun e => do let _ ← call "print" [excObj e]; return .none) := doc_wrong (st "a") none none (tell [KE]) (by decide +kernel)

def WriteDocLaw (p : V → Option V → M V) : Prop := ∀ t x f, Arg x (.int 0) f → ∀ w s, WriteDocAt t f w s (p t x w s)
theorem writeDoc_here : WriteDocLaw writeDocA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact writeDoc_iff.2 rfl
theorem writeDoc_wrong {p} (x w) (d : look [] (p (.obj 1) x w ab) ≠ look [] (writeDocA (.obj 1) x w ab)) : ¬WriteDocLaw p := fun L => law_wrong (fun _ _ _ => writeDoc_iff) [] w ab d (L _ x _ (arg_iff.2 rfl) w ab)
def pageW (n : V) : World := tell [duo (.obj 1) n, o 2, tx "d", o 3, tx "b", tx "page", o 4, o 5, o 6]
/-- The file has the encoding of the system. -/
theorem writeDoc_wrong1 : ¬WriteDocLaw (fun t x => altered (renamed "open" fun c => { c with kw := c.kw.drop 1 }) (writeDocA t x)) := writeDoc_wrong none (pageW (st "m")) (by decide +kernel)
/-- A thing without a name is written to None.html. -/
theorem writeDoc_wrong2 : ¬WriteDocLaw (fun t x => altered (renamed "resolve" fun c => c) (do let r ← tryX (writeDocA t x) ["TypeError"] fun _ => call "open" [st "None.html", st "w"]; return r)) := writeDoc_wrong none (pageW .none) (by decide +kernel)
/-- Nothing is printed. -/
theorem writeDoc_wrong3 : ¬WriteDocLaw (fun t x w s => match writeDocA t x w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.fn != cs "print" })) := writeDoc_wrong none (pageW (st "m")) (by decide +kernel)
/-- The name is not handed to html.document. -/
theorem writeDoc_wrong4 : ¬WriteDocLaw (fun t x => altered (renamed "call" fun c => if c.args.take 2 = [.obj 3, .obj 1] then { c with args := c.args.take 2 } else c) (writeDocA t x)) := writeDoc_wrong none (pageW (st "m")) (by decide +kernel)
/-- The file stays open. -/
theorem writeDoc_wrong5 : ¬WriteDocLaw (fun t x w s => match writeDocA t x w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.fn != cs "__exit__" })) := writeDoc_wrong none (pageW (st "m")) (by decide +kernel)

def WriteDocsLaw (p : V → Option V → Option V → M V) : Prop := ∀ d a b k, Arg a (st "") k → ∀ w s, WriteDocsAt d k w s (p d a b w s)
theorem writeDocs_here : WriteDocsLaw writeDocsA := fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact writeDocs_iff.2 rfl
theorem writeDocs_wrong {p} (a b w) (d : look [] (p (.obj 1) a b w ab) ≠ look [] (writeDocsA (.obj 1) a b w ab)) : ¬WriteDocsLaw p := fun L => law_wrong (fun _ _ _ => writeDocs_iff) [] w ab d (L _ a b _ (arg_iff.2 rfl) w ab)
def found (l : List String) (last : V := .none) : A := duo (V.list (l.map fun n => V.list [.obj 8, st n, .bool false])) last
/-- The prefix is dropped. -/
theorem writeDocs_wrong1 : ¬WriteDocsLaw (fun d _ b => writeDocsA d none b) := writeDocs_wrong (some (st "p.")) none (tell [found []]) (by decide +kernel)
/-- An exception of a module is passed over. -/
theorem writeDocs_wrong2 : ¬WriteDocsLaw (fun d a _ => do
    let (l, _) ← pair (← call "pkgutil.walk_packages" [V.list [d], dflt a (st "")]); eachP (fun x => tryX (do let (_, n, _) ← triple x; call "writedoc" [n]) ["Exception"] fun _ => return .none) (← listM l)) := writeDocs_wrong none none (tell [found ["a", "b"], KE]) (by decide +kernel)
/-- What is in done is left out. -/
theorem writeDocs_wrong3 : ¬WriteDocsLaw (fun d a b => if b = none then writeDocsA d a b else return .none) := writeDocs_wrong none (some (.obj 3)) (tell [found ["a"]]) (by decide +kernel)
/-- The directory is not put into a list. -/
theorem writeDocs_wrong4 : ¬WriteDocsLaw (fun d a b => altered (renamed "pkgutil.walk_packages" fun c => { c with args := d :: c.args.tail }) (writeDocsA d a b)) := writeDocs_wrong none none (tell [found []]) (by decide +kernel)
def RenderHere : Prop := PagerLaw pagerA ∧ RenderLaw renderDocA ∧ DocLaw docA ∧ WriteDocLaw writeDocA ∧ WriteDocsLaw writeDocsA
theorem renderHere : RenderHere := ⟨pager_here, render_here, doc_here, writeDoc_here, writeDocs_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
