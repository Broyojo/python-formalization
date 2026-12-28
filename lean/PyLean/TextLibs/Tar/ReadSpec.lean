import PyLean.TextLibs.Tar.OpenSpec

/-!
The statements of Tar/Base, Tar/WalkSpec and Tar/OpenSpec as properties of a function: it is the only one with these outcomes.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err run_iff)

section
variable {U F : Type}
abbrev St (U F : Type) := TF F × U
def CheckSpec (f : Option T → AM U F Unit) : Prop := Only (fun m s R => CheckIs m (Err R) s (Ret R)) f
def DbgSpec (W : FileW U F) (f : Int × T → AM U F Unit) : Prop := Only (fun a s R => DbgIs W a.1 a.2 (Err R) s (Ret R)) f
def CloseSpec (W : FileW U F) (f : Unit → AM U F Unit) : Prop := Only (fun _ s R => CloseIs W (Err R) s (Ret R)) f
def ExitSpec (W : FileW U F) (f : Bool → AM U F Unit) : Prop := Only (fun a s R => ExitIs W a (Err R) s (Ret R)) f
/-- After the check the answer is the object `me` whose method it is. -/
def EnterSpec (f : Nat → AM U F Nat) : Prop := Only (fun me s R => CheckIs none (Err R) s fun _ s => Ret R me s) f
def NextSpec (W : WalkW U F) (f : Nat → AM U F (Option Mem)) : Prop := Only (fun n s R => NextIs W n (Err R) s (Ret R)) f
def LoadSpec (W : WalkW U F) (f : Nat → AM U F Unit) : Prop := Only (fun n s R => LoadIs W n (Err R) s (Ret R)) f
def MembersSpec (W : WalkW U F) (f : Nat → AM U F (List Mem)) : Prop := Only (fun n s R => MembersIs W n (Err R) s (Ret R)) f
def NamesSpec (W : WalkW U F) (f : Nat → AM U F (List T)) : Prop := Only (fun n s R => NamesIs W n (Err R) s (Ret R)) f
def GetOneSpec (W : WalkW U F) (f : Nat × T × Option Mem × Bool → AM U F (Option Mem)) : Prop := Only (fun a s R => GetOneIs W a.1 a.2.1 a.2.2.1 a.2.2.2 (Err R) s (Ret R)) f
def GetmemberSpec (W : WalkW U F) (f : Nat × T → AM U F Mem) : Prop := Only (fun a s R => GetmemberIs W a.1 a.2 (Err R) s (Ret R)) f
def TargetSpec (W : WalkW U F) (f : Nat × Mem → AM U F Mem) : Prop := Only (fun a s R => TargetIs W a.1 a.2 (Err R) s (Ret R)) f
def IterSpec (W : WalkW U F) (f : Nat × It → AM U F (Option (Option Mem) × It)) : Prop := Only (fun a s R => IterIs W a.1 a.2 (Err R) s (Ret R)) f
theorem check_spec : CheckSpec (U := U) (F := F) check := fun _ _ _ => by rw [run_iff]; exact check_iff.symm
theorem dbg_spec {W : FileW U F} : DbgSpec W fun a => dbg W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact dbg_iff.symm
theorem close_spec {W : FileW U F} : CloseSpec W fun _ => close W := fun _ _ _ => by rw [run_iff]; exact close_iff.symm
theorem exit_spec {W : FileW U F} : ExitSpec W (exit W) := fun _ _ _ => by rw [run_iff]; exact exit_iff.symm
theorem enter_spec : EnterSpec (U := U) (F := F) enter := fun _ _ _ => by rw [run_iff]; unfold enter; rw [Sh.tries_bind, check_iff]; exact check_congr fun _ _ => Sh.tries_pure.symm
theorem next_spec {W : WalkW U F} : NextSpec W (next W) := fun _ _ _ => by rw [run_iff]; exact next_iff.symm
theorem load_spec {W : WalkW U F} : LoadSpec W (load W) := fun _ _ _ => by rw [run_iff]; exact load_iff.symm
theorem members_spec {W : WalkW U F} : MembersSpec W (getmembers W) := fun _ _ _ => by rw [run_iff]; exact members_iff.symm
theorem names_spec {W : WalkW U F} : NamesSpec W (getnames W) := fun _ _ _ => by rw [run_iff]; exact names_iff.symm
theorem getOne_spec {W : WalkW U F} : GetOneSpec W fun a => getOne W a.1 a.2.1 a.2.2.1 a.2.2.2 := fun _ _ _ => by rw [run_iff]; exact getOne_iff.symm
theorem getmember_spec {W : WalkW U F} : GetmemberSpec W fun a => getmember W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact getmember_iff.symm
theorem target_spec {W : WalkW U F} : TargetSpec W fun a => linkTarget W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact target_iff.symm
theorem iter_spec {W : WalkW U F} : IterSpec W fun a => iterStep W a.1 a.2 := fun _ _ _ => by rw [run_iff]; exact iter_iff.symm
/-- name, mode, file, keywords -/
abbrev OA (F : Type) := Option T × T × Option F × Kw
abbrev Maker (U F : Type) := Cls × Nat × OA F → M U (TF F)
def InitSpec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => ConstructIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def TaropenSpec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => TaropenIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def GzSpec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => GzIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def Bz2Spec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => Bz2Is W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def XzSpec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => XzIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def ZstSpec (W : CompW U F) (f : Maker U F) : Prop := Only (fun a u R => ZstIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 (Err R) u (Ret R)) f
def OpenSpec (W : CompW U F) (f : Int → Maker U F) : Prop := ∀ b, Only (fun a u R => OpenIs W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b a.2.2.2.2.2 (Err R) u (Ret R)) (f b)
def IsTarSpec (W : CompW U F) (f : Cls × Nat × (F ⊕ T) → M U Bool) : Prop := Only (fun a u R => IsTarIs W a.1 a.2.1 a.2.2 (Err R) u (Ret R)) f
def ModuleAttrSpec (W : CompW U F) (f : T → M U T) : Prop := Only (fun a u R => ModuleAttrIs W a (Err R) u (Ret R)) f
theorem init_spec {W : CompW U F} : InitSpec W fun a => construct W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact construct_iff.symm
theorem taropen_spec {W : CompW U F} : TaropenSpec W fun a => taropen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact taropen_iff.symm
theorem gz_spec {W : CompW U F} : GzSpec W fun a => gzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact gz_iff.symm
theorem bz2_spec {W : CompW U F} : Bz2Spec W fun a => bz2open W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact bz2_iff.symm
theorem xz_spec {W : CompW U F} : XzSpec W fun a => xzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact xz_iff.symm
theorem zst_spec {W : CompW U F} : ZstSpec W fun a => zstopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := fun _ _ _ => by rw [run_iff]; exact zst_iff.symm
theorem open_spec {W : CompW U F} : OpenSpec W fun b a => openTar W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b a.2.2.2.2.2 := fun _ _ _ _ => by rw [run_iff]; exact open_iff.symm
theorem isTar_spec {W : CompW U F} : IsTarSpec W fun a => isTarfile W a.1 a.2.1 a.2.2 := fun _ _ _ => by rw [run_iff]; exact isTar_iff.symm
theorem moduleAttr_spec {W : CompW U F} : ModuleAttrSpec W (moduleAttr W) := fun _ _ _ => by rw [run_iff]; exact moduleAttr_iff.symm
end
end PyLean.TextLibs.Taf
