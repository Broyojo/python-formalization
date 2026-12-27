import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Tf.Body

/-! `tf.*` difftest cases, see difftest/textlibs_tempfile.py -/

namespace PyLean.TextLibs.Tf

open Lean PyLean PyLean.TextLibs.Sh

/-- All lines of the generator -/
def drive (W : World U O) (self : O) : Nat → Option O → List O → M U O O
  | 0, _, _ => PyLean.CoreLibs.Cli.raise W.out
  | n + 1, it, l => do match ← wrapIter W self it with | some (x, it) => drive W self n (some it) (l ++ [x]) | none => return W.lst l
def table (fn : String) (a : List V) : Option (M St V V) :=
  let W := tW
  let v (i : Nat) : V := a.getD i (.at 0 [])
  let u (m : M St V Unit) : M St V V := do m; return W.none
  let r := a.drop 1
  match fn with
  | "_exists" => exists_ W (v 0)
  | "_infer_return_type" => infer W a
  | "_sanitize_params" => sanitize W (v 0) (v 1) (v 2)
  | "rng" => rng W (v 0)
  | "seq.__iter__" => some (seqIter (v 0))
  | "seq.__next__" => seqNext W keyV (v 0)
  | "_candidate_tempdir_list" => candidates W
  | "_get_default_tempdir" => defaultDir W 3 (v 0)
  | "_get_candidate_names" => candidateNames W
  | "_gettempdir" => gettempdir_ W
  | "_mkstemp_inner" => mkstempInner W 3 (v 0) (v 1) (v 2) (v 3) (v 4)
  | "_dont_follow_symlinks" => u (dontFollow W (v 0) (v 1) (a.drop 2))
  | "_resetflags" => u (resetflags W (v 0))
  | "_resetperms" => u (resetperms W (v 0))
  | "_resetperms_fd" => u (resetpermsFd W (v 0) (v 1))
  | "_resetperms_at" => u (resetpermsAt W (v 0) (v 1) (v 2))
  | "gettempprefix" => coded W "_os.fsdecode(_)" "template"
  | "gettempprefixb" => coded W "_os.fsencode(_)" "template"
  | "gettempdir" => coded W "_os.fsdecode(_)" "_gettempdir()"
  | "gettempdirb" => coded W "_os.fsencode(_)" "_gettempdir()"
  | "mkstemp" => mkstemp W (v 0) (v 1) (v 2) (v 3)
  | "mkdtemp" => mkdtemp W 3 (v 0) (v 1) (v 2)
  | "mktemp" => mktemp W 3 (v 0) (v 1) (v 2)
  | "closer.__init__" => u (closerInit W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  | "closer.cleanup" => u (closerCleanup W (v 0) (v 1) (v 2))
  | "closer.close" => u (closerClose W (v 0))
  | "closer.__del__" => u (closerDel W (v 0))
  | "wrapper.__init__" => u (wrapInit W (v 0) (v 1) (v 2) (v 3) (v 4))
  | "wrapper.__repr__" => wrapRepr W (v 0)
  | "wrapper.__getattr__" => wrapGetattr W (v 0) (v 1)
  | "func_wrapper" => funcWrapper W (v 0) r []
  | "wrapper.__enter__" => wrapEnter W (v 0)
  | "wrapper.__exit__" => wrapExit W (v 0) (v 1) (v 2) (v 3)
  | "wrapper.close" => u (wrapClose W (v 0))
  | "wrapper.__iter__" => drive W (v 0) 200 none []
  | "NamedTemporaryFile" => named W ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 8⟩ (v 7) (v 9)
  | "TemporaryFile" => temporaryFile W ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
  | "spool.__init__" => u (spoolInit W ⟨v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9⟩ (v 0) (v 1))
  | "spool._check" => u (spoolCheck W (v 0) (v 1))
  | "spool.rollover" => u (rollover W (v 0))
  | "spool.__enter__" => spoolEnter W (v 0)
  | "spool.__exit__" => u (passNone W "_.close()" (v 0) r)
  | "spool.close" => u (passNone W "_.close()" (v 0) r)
  | "spool.flush" => u (passNone W "_.flush()" (v 0) r)
  | "spool.__del__" => u (spoolDel W (v 0))
  | "spool.__iter__" => passOn W "iter(_)" (v 0) r
  | "spool.fileno" => spoolFileno W (v 0)
  | "spool.isatty" | "spool.readable" | "spool.seekable" | "spool.tell" | "spool.writable" | "spool.detach" => passOn W ("_." ++ (fn.drop 6).toString ++ "()") (v 0) r
  | "spool.readinto" | "spool.readinto1" => passOn W ("_." ++ (fn.drop 6).toString ++ "(_)") (v 0) r
  | "spool.read" | "spool.read1" | "spool.readline" | "spool.readlines" | "spool.seek" => passOn W ("_." ++ (fn.drop 6).toString ++ "(*_)") (v 0) r
  | "spool.closed" | "spool.encoding" | "spool.errors" | "spool.newlines" => fileAttr W (fn.drop 6).toString (v 0)
  | "spool.mode" => spoolMode W (v 0)
  | "spool.name" => spoolName W (v 0)
  | "spool.truncate" => spoolTruncate W (v 0) (v 1)
  | "spool.write" => spoolWrite W (v 0) (v 1)
  | "spool.writelines" => spoolWritelines W 200 (v 0) (v 1)
  | "dir.__init__" => u (dirInit W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  | "dir._rmtree" => u (dirRmtree W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  | "dir.onexc" => u (onexc W ⟨v 0, v 1, v 2, v 3, v 4⟩ (v 6) (v 7) (v 8) (v 9))
  | "dir._cleanup" => u (dirCleanup_ W (v 0) (v 1) (v 2) (v 3) (v 4))
  | "dir.__repr__" => dirRepr W (v 0)
  | "dir.__enter__" => dirEnter W (v 0)
  | "dir.__exit__" => u (dirExit W (v 0) (v 1) (v 2) (v 3))
  | "dir.cleanup" => u (dirCleanup W (v 0))
  | _ => none
def run : String → Json → Except String Json := runWith table
end PyLean.TextLibs.Tf
