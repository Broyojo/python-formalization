import PyLean.CoreLibs.UuidMod.Node
import PyLean.CoreLibs.UuidMod.Main

/-! The outcomes of the generators and of the search for a node, for every world, as statements of the registry. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

def RandomRow : Prop := ∀ {ω : Type} (W : World ω) (s : St ω),
  (∀ R, R = uuid4 W s ↔ Uuid4Is W s R) ∧ ∀ a b c R, R = uuid8 W a b c s ↔ Uuid8Is W a b c s R
theorem randomRow_proven : RandomRow := fun W s => ⟨fun R => (uuid4_iff W s R).symm, fun a b c R => (uuid8_iff W a b c s R).symm⟩
def HashRow : Prop := ∀ {ω : Type} (W : World ω) (ns : UUID) (name : Name) (s : St ω) (R : Out PyExc (St ω) UUID),
  (R = uuid3 W ns name s ↔ HashIs W W.md5 3 ns name s R) ∧ (R = uuid5 W ns name s ↔ HashIs W W.sha1 5 ns name s R)
theorem hashRow_proven : HashRow := fun W ns name s R => ⟨(uuid3_iff W ns name s R).symm, (uuid5_iff W ns name s R).symm⟩
def ClockRow : Prop := ∀ {ω : Type} (W : World ω) (nd c : Option Int) (s : St ω) (R : Out PyExc (St ω) UUID),
  (R = uuid1 W nd c s ↔ Uuid1Is W nd c s R) ∧ (R = uuid6 W nd c s ↔ Uuid6Is W nd c s R)
theorem clockRow_proven : ClockRow := fun W nd c s R => ⟨(uuid1_iff W nd c s R).symm, (uuid6_iff W nd c s R).symm⟩
def Uuid7Row : Prop := ∀ {ω : Type} (W : World ω) (s : St ω), (∀ R, R = uuid7 W s ↔ Uuid7Is W s R) ∧
  ∀ R, R = counterAndTail W s ↔ CounterIs W s R fun c t s => R = (.ok (c, t), s)
theorem uuid7Row_proven : Uuid7Row := fun W s => ⟨fun R => (uuid7_iff W s R).symm, fun R => ((counter_iff W s R _).trans (then_last (counterAndTail W s) R)).symm⟩
def NodeRow : Prop := ∀ {ω : Type} (W : World ω) (s : St ω),
  (∀ R, R = getnode W s ↔ NodeIs W s R) ∧ (∀ R, R = randomGetnode W s ↔ RandomNodeIs W s R) ∧
  (∀ R, R = unixGetnode W s ↔ LastSixIs W (W.timeSafe.map fun f => do let r ← f; return r.1) "bytes is not a 16-char string" s R) ∧
  ∀ R, R = windllGetnode W s ↔ LastSixIs W W.uuidCreate "bytes_le is not a 16-char string" s R
theorem nodeRow_proven : NodeRow := fun W s => ⟨fun R => (getnode_iff W s R).symm, fun R => (random_iff W s R).symm, fun R => (unix_iff W s R).symm, fun R => (windll_iff W s R).symm⟩
def StdoutRow : Prop := ∀ {ω H : Type} (Y : Sys ω H) (command : PStr) (args : List PStr) (s : St ω) (R : Out PyExc (St ω) (Option PStr)),
  R = getStdout Y command args s ↔ StdoutIs Y command args s R
theorem stdoutRow_proven : StdoutRow := fun Y command args s R => (stdout_iff Y command args s R).symm
def FindRow : Prop := ∀ {ω H : Type} (Y : Sys ω H) (command arg : PStr) (s : St ω) (R : Out PyExc (St ω) (Option Int)),
  (∀ keywords idx, R = findNear Y command arg keywords idx s ↔ NearIs Y command arg keywords idx s R) ∧
  ∀ heading, R = findUnder Y command arg heading s ↔ UnderIs Y command arg heading s R
theorem findRow_proven : FindRow := fun Y command arg s R => ⟨fun k i => (near_iff Y command arg k i s R).symm, fun h => (under_iff Y command arg h s R).symm⟩
end PyLean.CoreLibs.UuidMod
