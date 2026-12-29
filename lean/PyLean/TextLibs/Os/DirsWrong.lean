import PyLean.TextLibs.Os.Dirs

/-! The laws of makedirs, removedirs and renames for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- For any number of nested calls the law, which reads the defaults itself; and when a number is enough, more change nothing. -/
def MakedirsLaw (p : Nat → V → Option V → Option V → Option V → M V) : Prop := (∀ n name mode existOk parentMode m e q, Arg mode (.int 0o777) m → Arg existOk (.bool false) e → Arg parentMode .none q → ∀ w s, MakedirsAt n name m e q w s (p n name mode existOk parentMode w s)) ∧
  ∀ name mode existOk parentMode, Settled fun n => p n name mode existOk parentMode
theorem makedirs_here : MakedirsLaw makedirsA := ⟨fun _ _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact makedirs_iff.2 rfl, fun _ _ _ _ => makedirs_settled⟩
def RemovedirsLaw (p : Nat → V → M V) : Prop := (∀ n name w s, RemovedirsAt n name w s (p n name w s)) ∧ ∀ name, Settled fun n => p n name
theorem removedirs_here : RemovedirsLaw removedirs := ⟨fun _ _ _ _ => removedirs_iff.2 rfl, fun _ => settled fun n => removedirs_le n _⟩
def RenamesLaw (p : Nat → V → V → M V) : Prop := (∀ n old new w s, RenamesAt n old new w s (p n old new w s)) ∧ ∀ old new, Settled fun n => p n old new
theorem renames_here : RenamesLaw renames := ⟨fun _ _ _ _ _ => renames_iff.2 rfl, fun _ _ => settled fun n => renames_le n _ _⟩
def DirsHere : Prop := MakedirsLaw makedirsA ∧ RemovedirsLaw removedirs ∧ RenamesLaw renames
theorem dirsHere : DirsHere := ⟨makedirs_here, removedirs_here, renames_here⟩

def dot : S := have_ [("os.curdir", st ".")]
def sp (a b : String) : A := duo (st a) (st b)
def osE (n : String := "PermissionError") : A := .error (builtinX n ["OSError"])
theorem makedirs_wrong {p} (a m e q w) (d : look [] (p 5 a m e q w dot) ≠ look [] (makedirsA 5 a m e q w dot)) : ¬MakedirsLaw p :=
  fun L => law_wrong (fun _ _ _ => makedirs_iff) [] w dot d (L.1 5 a m e q _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w dot)
/-- a/b, where a is not there -/
def newW (l : List A) : World := tell (sp "a" "b" :: no :: sp "" "a" :: l)
/-- The default mode is 0o755. -/
theorem makedirs_wrong1 : ¬MakedirsLaw (fun n a m => makedirsA n a (some (dflt m (.int 0o755)))) := makedirs_wrong (st "a/b") none none none (newW [ok, ok]) (by decide +kernel)
/-- The directories on the way get the mode of the last one, as before Python 3.7. -/
theorem makedirs_wrong2 : ¬MakedirsLaw (fun n a m e q => makedirsA n a m e (some (dflt q (dflt m (.int 0o777))))) := makedirs_wrong (st "a/b") (some (.int 0o700)) none none (newW [ok, ok]) (by decide +kernel)
/-- parent_mode is the mode of the last one too. -/
theorem makedirs_wrong3 : ¬MakedirsLaw (fun n a m e q => makedirsA n a (q.or m) e q) := makedirs_wrong (st "a/b") none none (some (.int 0o700)) (newW [ok, ok]) (by decide +kernel)
/-- What is there already is no error by default. -/
theorem makedirs_wrong4 : ¬MakedirsLaw (fun n a m e => makedirsA n a m (some (dflt e (.bool true)))) := makedirs_wrong (st "a") none none none (tell [sp "" "a", osE "FileExistsError", yes]) (by decide +kernel)
/-- With exist_ok no OSError counts, also when there is no directory. -/
theorem makedirs_wrong5 : ¬MakedirsLaw (fun n a m e q w => makedirsA n a m e q { w with run := fun c s => if c.fn = cs "path.isdir" then (.ok (.bool true), s.attrs) else w.run c s }) := makedirs_wrong (st "a") none (some (.bool true)) none (tell [sp "" "a", osE, no]) (by decide +kernel)
/-- a/. is made too, after a. -/
theorem makedirs_wrong6 : ¬MakedirsLaw (fun n a m e q w s => makedirsA n a m e q w { s with attrs := (have_ [("os.curdir", st "")]).attrs }) := makedirs_wrong (st "a/.") none none none (tell [sp "a" ".", no, sp "" "a", ok, ok]) (by decide +kernel)
/-- That another one makes the head meanwhile is an error. -/
theorem makedirs_wrong7 : ¬MakedirsLaw (fun n a _ e _ => splitTwice a fun h t => ifM h (ifM t (do ifM (← call "path.exists" [h]) (make a (.int 0o777) (dflt e (.bool false))) (do let _ ← makedirsA (n - 1) h none e none; make a (.int 0o777) (dflt e (.bool false)))) (make a (.int 0o777) (dflt e (.bool false)))) (make a (.int 0o777) (dflt e (.bool false)))) :=
  makedirs_wrong (st "a/b") none none none (newW [osE "FileExistsError", ok]) (by decide +kernel)

theorem removedirs_wrong {p} (a w) (d : look [] (p 5 a w dot) ≠ look [] (removedirs 5 a w dot)) : ¬RemovedirsLaw p := fun L => law_wrong (fun _ _ _ => removedirs_iff) [] w dot d (L.1 5 a w dot)
/-- An OSError of the first one counts for nothing too. -/
theorem removedirs_wrong1 : ¬RemovedirsLaw (fun n a => tryX (removedirs n a) ["OSError"] fun _ => return .none) := removedirs_wrong (st "a") (tell [osE]) (by decide +kernel)
/-- Only the directory above is removed. -/
theorem removedirs_wrong2 : ¬RemovedirsLaw (fun n a => do let _ ← call "rmdir" [a]; splitTwice a fun h t => ifM h (ifM t (tryX (do let _ ← call "rmdir" [h]; let _ ← call "path.split" [h]; prune n .none .none) ["OSError"] fun _ => return .none) (return .none)) (return .none)) :=
  removedirs_wrong (st "a/b/c") (tell [ok, sp "a/b" "c", ok, sp "a" "b", osE]) (by decide +kernel)
/-- After a last slash nothing more is done. -/
theorem removedirs_wrong3 : ¬RemovedirsLaw (fun n a => do let _ ← call "rmdir" [a]; let (h, t) ← pair (← call "path.split" [a]); prune n h t) := removedirs_wrong (st "a/b/") (tell [ok, sp "a/b" "", sp "a" "b", osE]) (by decide +kernel)
/-- A directory above that cannot be removed is an error. -/
theorem removedirs_wrong4 : ¬RemovedirsLaw (fun n a => do let _ ← call "rmdir" [a]; splitTwice a fun h t => ifM h (ifM t (do let _ ← call "rmdir" [h]; let (h, t) ← pair (← call "path.split" [h]); prune n h t) (return .none)) (return .none)) := removedirs_wrong (st "a/b") (tell [ok, sp "a" "b", osE]) (by decide +kernel)
theorem renames_wrong {p} (w) (d : look [] (p 5 (st "a/b") (st "c/d") w dot) ≠ look [] (renames 5 (st "a/b") (st "c/d") w dot)) : ¬RenamesLaw p := fun L => law_wrong (fun _ _ _ => renames_iff) [] w dot d (L.1 5 _ _ w dot)
/-- It is only a rename. -/
theorem renames_wrong1 : ¬RenamesLaw (fun _ a b => do let _ ← call "rename" [a, b]; return .none) := renames_wrong (tell [sp "" "d", ok, sp "" "b"]) (by decide +kernel)
/-- The names are the wrong way round. -/
theorem renames_wrong2 : ¬RenamesLaw (fun n a b => altered (renamed "rename" fun c => { c with args := c.args.reverse }) (renames n a b)) := renames_wrong (tell [sp "" "d", ok, sp "" "b"]) (by decide +kernel)
/-- An old directory that is not empty is an error. -/
theorem renames_wrong3 : ¬RenamesLaw (fun n a b => do let (h, t) ← pair (← call "path.split" [b]); let k : M V := (do let _ ← call "rename" [a, b]; let (h, t) ← pair (← call "path.split" [a]); ifM h (ifM t (removedirs n h) (return .none)) (return .none)); ifM h (ifM t (do ifM (← call "path.exists" [h]) k (do let _ ← makedirsA n h none none none; k)) k) k) :=
  renames_wrong (tell [sp "" "d", ok, sp "a" "b", osE]) (by decide +kernel)
/-- The head of the new name is not made. -/
theorem renames_wrong4 : ¬RenamesLaw (fun n a b w => renames n a b { w with run := fun c s => if c.fn = cs "path.exists" then (.ok (.bool true), s.attrs) else w.run c s }) := renames_wrong (tell [sp "c" "d", no, sp "" "c", ok, ok, sp "" "b"]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
