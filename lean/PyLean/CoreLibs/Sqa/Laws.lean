import PyLean.CoreLibs.Sqa.Model

/-! What the functions of Sqa do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Sqa
open PyLean.CoreLibs.Flp (T cs)

section
variable {O File S : Type} (W : World O File S)
/-- A call gave this number: a negative one gives NULL, else None is returned. -/
def Done (c : Int × St O S) (r : Option O × St O S) : Prop := (c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some W.nothing, c.2))
/-- The same, but each number that is not 0 gives NULL. -/
def Zero (c : Int × St O S) (r : Option O × St O S) : Prop := (c.1 ≠ 0 → r = (none, c.2)) ∧ (c.1 = 0 → r = (some W.nothing, c.2))
/-- The items come into the fields of o from number i on, each made in the state that the one before it left; the first that cannot be made ends it with NULL. At the end the answer is o. -/
inductive Fills (o : O) : Nat → List Item → St O S → Option O × St O S → Prop
  | over {i s} : Fills o i [] s (some o, s)
  | fails {i x l s t} : W.make x s = (none, t) → Fills o i (x :: l) s (none, t)
  | next {i x l s v t r} : W.make x s = (some v, t) → Fills o (i + 1) l (W.setItem o i v t) r → Fills o i (x :: l) s r
/-- width, modulus, inf, nan, imag, algorithm, hash_bits, seed_bits, cutoff -/
def hashItems : List Item := [.long 64, .ssize 2305843009213693951, .long 314159, .long 0, .long 1000003, .str W.hashName, .long W.hashBits, .long W.seedBits, .long 0]
end

structure Fns where
  allocatedBlocks : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  internedSize : ∀ {O File S : Type}, World O File S → Int → St O S → Int × St O S
  debugStats : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  clearTypeCache : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  clearCaches : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  isFinalizing : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  cpuCount : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  baserepl : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  gilEnabled : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  dumpTracelets : ∀ {O File S : Type}, World O File S → O → St O S → Option O × St O S
  jitAvailable : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  jitEnabled : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  jitActive : ∀ {O File S : Type}, World O File S → St O S → Int × St O S
  setFilter : ∀ {O File S : Type}, World O File S → O → St O S → Option O × St O S
  getFilter : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  setLazy : ∀ {O File S : Type}, World O File S → O → St O S → Option O × St O S
  getLazy : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
  hashInfo : ∀ {O File S : Type}, World O File S → St O S → Option O × St O S
def fns : Fns := ⟨fun W => allocatedBlocks_ W, fun W => internedSize_ W, fun W => debugStats_ W, fun W => clearTypeCache_ W, fun W => clearCaches_ W, fun W => isFinalizing_ W, fun _ => cpuCount_, fun W => baserepl_ W, fun W => gilEnabled_ W, fun W => dumpTracelets_ W, fun W => jitAvailable_ W, fun _ => jitEnabled_, fun _ => jitActive_, fun W => setFilter_ W, fun W => getFilter_ W, fun W => setLazy_ W, fun W => getLazy_ W, fun W => hashInfo_ W⟩

structure Law (F : Fns) : Prop where
  allocatedBlocks : ∀ {O File S : Type} (W : World O File S) s, F.allocatedBlocks W s = W.allocatedBlocks s
  internedSize : ∀ {O File S : Type} (W : World O File S) n s, (n = 0 → F.internedSize W n s = W.interned s) ∧ (n ≠ 0 → F.internedSize W n s = W.internedImmortal s)
  debugStats : ∀ {O File S : Type} (W : World O File S) s, let c := W.mallocStats .stderr s
    (W.pymalloc = false → F.debugStats W s = (some W.nothing, W.typeStats .stderr s)) ∧
    (W.pymalloc = true → (c.1 = 0 → F.debugStats W s = (some W.nothing, W.typeStats .stderr c.2)) ∧ (c.1 ≠ 0 → F.debugStats W s = (some W.nothing, W.typeStats .stderr (W.fputc '\n' .stderr c.2))))
  clearTypeCache : ∀ {O File S : Type} (W : World O File S) s,
    let c := W.warn W.deprecation (cs "sys._clear_type_cache() is deprecated and scheduled for removal in a future version. Use sys._clear_internal_caches() instead.") 1 s
    (c.1 < 0 → F.clearTypeCache W s = (none, c.2)) ∧ (0 ≤ c.1 → F.clearTypeCache W s = (some W.nothing, W.clearTypes c.2))
  clearCaches : ∀ {O File S : Type} (W : World O File S) s t, (W.tier2 = false → t = s) → (W.tier2 = true → t = W.invalidateAll 0 s) →
    (W.gilDisabled = false → F.clearCaches W s = (some W.nothing, W.clearTypes t)) ∧
    (W.gilDisabled = true → let c := W.clearUnused t
      (c.1 < 0 → F.clearCaches W s = (none, c.2)) ∧ (0 ≤ c.1 → F.clearCaches W s = (some W.nothing, W.clearTypes c.2)))
  isFinalizing : ∀ {O File S : Type} (W : World O File S) s, (s.finalizing = true → F.isFinalizing W s = (some W.true_, s)) ∧ (s.finalizing = false → F.isFinalizing W s = (some W.false_, s))
  cpuCount : ∀ {O File S : Type} (W : World O File S) s, F.cpuCount W s = (s.cpuCount, s)
  baserepl : ∀ {O File S : Type} (W : World O File S) s, F.baserepl W s = (some W.nothing, (W.runFile .stdin (cs "<stdin>") 0 (0, 15) s).2)
  gilEnabled : ∀ {O File S : Type} (W : World O File S) s, (W.gilDisabled = false → F.gilEnabled W s = (1, s)) ∧ (W.gilDisabled = true → F.gilEnabled W s = W.gilEnabled s)
  dumpTracelets : ∀ {O File S : Type} (W : World O File S) path s, let o := W.fopen path (cs "wb") s
    (o.1 = none → F.dumpTracelets W path s = (none, o.2)) ∧
    ∀ f, o.1 = some f → let c := W.dumpExecutors f o.2
      Zero W (c.1, W.fclose f c.2) (F.dumpTracelets W path s)
  jitAvailable : ∀ {O File S : Type} (W : World O File S) s, (W.tier2 = true → F.jitAvailable W s = (1, s)) ∧ (W.tier2 = false → F.jitAvailable W s = (0, s))
  jitEnabled : ∀ {O File S : Type} (W : World O File S) s, (s.jit = true → F.jitEnabled W s = (1, s)) ∧ (s.jit = false → F.jitEnabled W s = (0, s))
  jitActive : ∀ {O File S : Type} (W : World O File S) s, (s.executor = true → F.jitActive W s = (1, s)) ∧ (s.executor = false → F.jitActive W s = (0, s))
  setFilter : ∀ {O File S : Type} (W : World O File S) f s, Done W (W.setFilter f s) (F.setFilter W f s)
  getFilter : ∀ {O File S : Type} (W : World O File S) s, let c := W.getFilter s
    (c.1 = none → F.getFilter W s = (some W.nothing, c.2)) ∧ ∀ f, c.1 = some f → F.getFilter W s = (some f, c.2)
  setLazy : ∀ {O File S : Type} (W : World O File S) mode s, let r := F.setLazy W mode s
    (W.text mode = none → r = (none, { s with exc := some (W.error .typeError (cs "mode must be a string: 'normal' or 'all'")) })) ∧
    (W.text mode = some (cs "normal") → Zero W (W.setMode 0 s) r) ∧
    (W.text mode = some (cs "all") → Zero W (W.setMode 1 s) r) ∧
    ∀ t, W.text mode = some t → t ≠ cs "normal" → t ≠ cs "all" → r = (none, { s with exc := some (W.error .valueError (cs "mode must be 'normal' or 'all'")) })
  getLazy : ∀ {O File S : Type} (W : World O File S) s, let c := W.getMode s
    (c.1 = 0 → F.getLazy W s = W.make (.str (cs "normal")) c.2) ∧ (c.1 = 1 → F.getLazy W s = W.make (.str (cs "all")) c.2) ∧
    (c.1 ≠ 0 → c.1 ≠ 1 → F.getLazy W s = (none, { c.2 with exc := some (W.error .runtimeError (cs "unknown lazy imports mode")) }))
  hashInfo : ∀ {O File S : Type} (W : World O File S) s, let n := W.newHashInfo s
    (n.1 = none → F.hashInfo W s = (none, n.2)) ∧ ∀ h, n.1 = some h → Fills W h 0 (hashItems W) n.2 (F.hashInfo W s)
end PyLean.CoreLibs.Sqa
