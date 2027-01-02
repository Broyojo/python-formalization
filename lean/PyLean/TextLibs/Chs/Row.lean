import PyLean.TextLibs.Chs.Laws
import PyLean.TextLibs.Chs.Pair

/-! What is stated of one file with a table. -/

namespace PyLean.TextLibs.Chs

/-- The four functions of the file, and its getregentry() -/
def Row (f : File) (bare : List Nat) (hidden : List (Nat × Nat)) : Prop :=
  FileLaw f bare hidden ∧ Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.ChsPairOf f.readerFirst f.name
theorem row (f : File) (bare : List Nat) (hidden : List (Nat × Nat)) (h : f.check bare hidden = true) : Row f bare hidden :=
  ⟨fileLaw f bare hidden h, Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.chsPairOf f.readerFirst f.name⟩

end PyLean.TextLibs.Chs
