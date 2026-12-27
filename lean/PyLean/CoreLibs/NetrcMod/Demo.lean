import PyLean.CoreLibs.NetrcMod.RoundTrip

/-! A world of files that give texts, `Reads`; two statements about it that do not hold. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

inductive Obj where | none | str (s : PStr) | int (n : Nat)
  deriving DecidableEq, Repr
/-- The file gives the text of the state; the system is not a POSIX one. -/
def textWorld : World PStr Obj Unit where
  none := .none
  str := .str
  int := .int
  text v := pure (match v with | .none => cs "None" | .str s => s | .int n => cs (toString n))
  home := pure (.str (cs "~"))
  join v := pure v
  open_ _ _ := pure ()
  exit _ := pure ()
  read1 _ := fun s => (.ok s.ext.head?, { s with ext := s.ext.tail })
  readline _ := fun s => (.ok (line s.ext).1, { s with ext := (line s.ext).2 })
  osName := pure (cs "nt")
  hasGetuid := pure false
  fileno _ := pure (.int 3)
  fstat _ := pure (0, 0)
  getuid := pure 0
  importPwd := pure ()
  pwName _ := pure (cs "root")
  isDecode _ := false
  isLookup _ := false
theorem textWorld_reads : Reads textWorld () := ⟨fun _ => rfl, fun _ => rfl⟩
/-- `_parse` of a text. -/
def parseText (n : Nat) (x : PStr) : Out (Exc Obj) (St PStr) Unit := parse textWorld n (.str (cs ".netrc")) () false ⟨[], [], x⟩

/-- What `__repr__` writes for the entries of a file is a text with the same entries. -/
def ReprReadBack : Prop := ∀ (x : PStr) (s : St PStr), parseText (x.length + 5) x = (.ok (), s) → ∀ t, reprOf s.hosts s.macros = .ok t →
  parseText (t.length + 5) t = (.ok (), ⟨s.hosts, s.macros, []⟩)
theorem reprReadBack_refuted : ¬ ReprReadBack := by
  intro h
  have := h (cs "machine a password p\n") ⟨[(cs "a", .auth [] [] (cs "p"))], [], []⟩ (by decide +kernel)
    (cs "machine a\n\tlogin \n\tpassword p\n") (by decide +kernel)
  revert this; decide +kernel
/-- A comment line before the rest of a file changes no entry. -/
def CommentSkipped : Prop := ∀ (c x : PStr) (s : St PStr), 10 ∉ c → parseText (x.length + 5) x = (.ok (), s) →
  parseText (c.length + x.length + 7) (35 :: c ++ 10 :: x) = (.ok (), s)
theorem commentSkipped_refuted : ¬ CommentSkipped := by
  intro h
  have := h (cs "my hosts") [] ⟨[], [], []⟩ (by decide) (by decide +kernel)
  revert this; decide +kernel
end PyLean.CoreLibs.NetrcMod
