import PyLean.TextLibs.Rt.Config
import PyLean.TextLibs.Rt.TimeWrong

/-! Wrong functions for the laws of Config.lean, each with actual values for which it gives something else -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def isN (v : V) (n : String) : Bool := match v with | .name m => m == n | _ => false
def hasT (l : List V) (t : T) : Bool := l.any fun | .str u => u == t | _ => false
/-- `a` is a module; `a.b` is there only after its import; `b.c` is a class; `x` is not there. -/
def impW1 : ImpW := ⟨fun u => if u = cs "x" then some (.exc "ModuleNotFoundError" [.str (cs "no x")]) else none, fun u => if u = cs "a" then .name "a" else .none, fun l o n => if n = cs "b" ∧ hasT l (cs "a.b") = true ∧ isN o "a" = true then .ok (.name "a.b") else if n = cs "c" ∧ isN o "a.b" = true then .ok (.name "a.b.c")
  else .error (.exc "AttributeError" [.str n])⟩
def logged (r : Except V V × St) : List Nat := (match r.1 with | .ok v => 0 :: enc v | .error e => 1 :: enc e) ++ (match r.2.heap 7 "log" with | some v => enc v | none => [])
def impS : St := stOf [(7, "log", .lst [])]
theorem found1 : Found impW1 (cs "a") [cs "b", cs "c"] [] [.str (cs "a"), .str (cs "a.b")] (.ok (.name "a.b.c")) := by
  show Walk impW1 [cs "a"] [.str (cs "a")] (.name "a") _ _ _
  exact .imported (e := .exc "AttributeError" [.str (cs "b")]) rfl rfl rfl rfl (.has rfl .done)
theorem found2 : Found impW1 (cs "x") [cs "b"] [] [.str (cs "x")] (.error (.exc "ModuleNotFoundError" [.str (cs "no x")])) := ⟨rfl, rfl⟩
theorem found3 : Found impW1 (cs "a") [cs "z"] [] [.str (cs "a"), .str (cs "a.z")] (.error (.exc "AttributeError" [.str (cs "z")])) := by
  show Walk impW1 [cs "a"] [.str (cs "a")] (.name "a") _ _ _
  exact .lacks (e := .exc "AttributeError" [.str (cs "z")]) rfl rfl rfl rfl
theorem name_at {f : ImpW → Nat → V → Mv V} (h : ResolveNameLaw f) :
    logged (f impW1 9 (.str (cs "a.b.c")) impS) = 0 :: (enc (.name "a.b.c") ++ enc (.lst [.str (cs "a"), .str (cs "a.b")])) ∧ logged (f impW1 9 (.str (cs "x.b")) impS) = 1 :: (enc (.exc "ModuleNotFoundError" [.str (cs "no x")]) ++ enc (.lst [.str (cs "x")])) := by
  constructor
  · obtain ⟨a, b, _⟩ := h impW1 impS 9 (cs "a") [cs "b", cs "c"] [] _ _ (by decide) (by decide) rfl found1
    unfold logged; erw [a, b]; rfl
  · obtain ⟨a, b, _⟩ := h impW1 impS 9 (cs "x") [cs "b"] [] _ _ (by decide) (by decide) rfl found2
    unfold logged; erw [a, b]; rfl
theorem resolve_at {f : ImpW → Nat → V × V → Mv V} (h : ResolveLaw f) :
    logged (f impW1 9 (.obj 0, .str (cs "a.b.c")) impS) = 0 :: (enc (.name "a.b.c") ++ enc (.lst [.str (cs "a"), .str (cs "a.b")])) ∧ logged (f impW1 9 (.obj 0, .str (cs "x.b")) impS) = 1 :: (enc (bad "ValueError" (cs "Cannot resolve 'x.b': no x")) ++ enc (.lst [.str (cs "x")])) ∧
    logged (f impW1 9 (.obj 0, .str (cs "a.z")) impS) = 1 :: (enc (.exc "AttributeError" [.str (cs "z")]) ++ enc (.lst [.str (cs "a"), .str (cs "a.z")])) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, _, _, b, _⟩ := h impW1 impS 9 (.obj 0) (cs "a") [cs "b", cs "c"] [] _ _ (by decide) (by decide) rfl found1
    unfold logged; erw [a _ rfl, b]; rfl
  · obtain ⟨_, _, a, b, _⟩ := h impW1 impS 9 (.obj 0) (cs "x") [cs "b"] [] _ _ (by decide) (by decide) rfl found2
    unfold logged; erw [a _ (cs "no x") rfl rfl rfl, b]; decide +kernel
  · obtain ⟨_, a, _, b, _⟩ := h impW1 impS 9 (.obj 0) (cs "a") [cs "z"] [] _ _ (by decide) (by decide) rfl found3
    unfold logged; erw [a _ rfl rfl, b]; rfl
/-- The whole dotted name imported at the start -/
def eager (g : ImpW → V → Mv V) (w : ImpW) (t : V) : Mv V := do match t with | .str u => do let _ ← impM w u; g w t | _ => g w t
/-- The import of the last name only, without the names before it -/
def lastOnly (w : ImpW) : ImpW := { w with imp := fun u => w.imp ((splitAt 46 u).getLast?.getD []) , attr := fun l o n => w.attr (l.map fun | .str u => .str ((splitAt 46 u).getLast?.getD []) | v => v) o n }
/-- No import after the first; the whole name imported at the start; only the last name imported; the object before the last one -/
theorem name_wrong : ¬ResolveNameLaw (fun w => Lf.resolveName (Wimp { w with attr := fun l => w.attr (l.take 1) })) ∧ ¬ResolveNameLaw (fun w n => eager (fun w => Lf.resolveName (Wimp w) n) w) ∧ ¬ResolveNameLaw (fun w => Lf.resolveName (Wimp (lastOnly w))) ∧
    ¬ResolveNameLaw (fun w n t => Lf.resolveName (Wimp w) n (match t with | .str u => .str (joinWith 46 ((splitAt 46 u).take 2)) | t => t)) :=
  ⟨fun h => no (name_at h).1, fun h => no (name_at h).1, fun h => no (name_at h).1, fun h => no (name_at h).1⟩
/-- The ImportError goes on; an AttributeError becomes a ValueError too; the first name only in the text; no import after the first -/
theorem resolve_wrong : ¬ResolveLaw (fun w n a => Lf.resolveName (Wimp w) n a.2) ∧ ¬ResolveLaw (fun w n a => tryX (Lf.resolve (Wimp w) n a) fun e => match e with | .exc "AttributeError" [.str m] => some (raise (bad "ValueError" m)) | _ => none) ∧
    ¬ResolveLaw (fun w n a => tryX (Lf.resolve (Wimp w) n a) fun e => match e with | .exc "ValueError" _ => some (raise (bad "ValueError" (cs "Cannot resolve"))) | _ => none) ∧ ¬ResolveLaw (fun w => Lf.resolve (Wimp { w with attr := fun l => w.attr (l.take 1) })) :=
  ⟨fun h => no (resolve_at h).2.1, fun h => no (resolve_at h).2.2, fun h => no (resolve_at h).2.1, fun h => no (resolve_at h).1⟩

def convS : St := stOf [(0, "CONVERT_PATTERN", .name "CONVERT_PATTERN"), (0, "value_converters", .dct [(.str (cs "ext"), .str (cs "ext_convert"))])]
def convR (c x : T) : Except V V := .ok (.tup [.str c, .str x])
theorem conv_at {f : (T → T → Except V V) → V × V → Mv V} (h : ConvertLaw f) :
    showsV (f convR (.obj 0, .str (cs "ext://a://b")) convS) = enc (.tup [.str (cs "ext_convert"), .str (cs "a://b")]) ∧ showsV (f convR (.obj 0, .str (cs "http://a")) convS) = enc (.str (cs "http://a")) ∧ showsV (f convR (.obj 0, .str (cs " ext://a")) convS) = enc (.str (cs " ext://a")) ∧
    showsV (f convR (.obj 0, .tup [.int 1]) convS) = enc (.obj 8) := by
  have H := h convR convS 0 [(cs "ext", cs "ext_convert")] (by decide) rfl rfl
  dsimp only at H
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := H.2.2.2.1 (cs "ext://a://b") (cs "ext") (cs "a://b") (cs "ext_convert") ⟨by decide, by decide, by decide, .inl rfl⟩ rfl (by decide)
    unfold showsV; rw [this]; rfl
  · have := H.2.2.2.2.1 (cs "http://a") (by
      intro p x c hp hc
      rw [← prefix_iff, show prefixOf (cs "http://a") = some (cs "http", cs "a") by decide +kernel] at hp
      cases hp; exact nomatch (show (none : Option T) = some c from hc))
    unfold showsV; rw [this]
  · have := H.2.2.2.2.1 (cs " ext://a") (by
      intro p x c hp hc
      rw [← prefix_iff, show prefixOf (cs " ext://a") = none by decide +kernel] at hp
      cases hp)
    unfold showsV; rw [this]
  · obtain ⟨s', a, _⟩ := H.2.2.1 [.int 1]
    unfold showsV; rw [a]
/-- Every text with `://` handed to the first converter; space before the prefix allowed; the rest up to the next `:`; a tuple that stays a tuple -/
theorem conv_wrong : ¬ConvertLaw (fun r a => match a.2 with | .str t => (match prefixOf t with | some (_, x) => (match r (cs "ext_convert") x with | .ok v => pure v | .error e => raise e) | none => pure a.2) | _ => Lf.convert (Wconv r) a) ∧
    ¬ConvertLaw (fun r a => Lf.convert (Wconv r) (a.1, match a.2 with | .str t => .str (t.dropWhile (· == 32)) | v => v)) ∧ ¬ConvertLaw (fun r => Lf.convert (Wconv fun c x => r c (x.takeWhile (· != 58)))) ∧
    ¬ConvertLaw (fun r a => match a.2 with | .tup _ => pure a.2 | _ => Lf.convert (Wconv r) a) :=
  ⟨fun h => no (conv_at h).2.1, fun h => no (conv_at h).2.2.1, fun h => no (conv_at h).1, fun h => no (conv_at h).2.2.2⟩
end PyLean.TextLibs.Rt
