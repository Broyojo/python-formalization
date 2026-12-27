import PyLean.CoreLibs.UuidMod.ObjLaws
import PyLean.CoreLibs.UuidMod.GenLaws
import PyLean.CoreLibs.Cli.ArgparseLaws

/-! `main` of Lib/uuid.py, :935-997, CPython 3.15.2: `python -m uuid`. The parser is a `Parser` of Cli/Argparse.lean. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

/-- `NAMESPACE_DNS`, `_URL`, `_OID`, `_X500`, :1002-1005, by their names, :947-952. -/
def namespaces : List (PStr × UUID) := [
  (cs "@dns", ⟨0x6ba7b8109dad11d180b400c04fd430c8, .unknown⟩), (cs "@url", ⟨0x6ba7b8119dad11d180b400c04fd430c8, .unknown⟩),
  (cs "@oid", ⟨0x6ba7b8129dad11d180b400c04fd430c8, .unknown⟩), (cs "@x500", ⟨0x6ba7b8149dad11d180b400c04fd430c8, .unknown⟩)]
/-- :937-945. -/
def funcNames : List PStr := [cs "uuid1", cs "uuid3", cs "uuid4", cs "uuid5", cs "uuid6", cs "uuid7", cs "uuid8"]

section
variable {E σ O F α : Type}
/-- :955-972, after the `-h` of `ArgumentParser`. -/
def uuidParser : Parser F where
  formatter := "ArgumentDefaultsHelpFormatter"
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help, help := some (cs "show this help message and exit") },
    { opts := [cs "-u", cs "--uuid"], dest := "uuid", choices := some funcNames, dflt := .str (cs "uuid4"), help := some (cs "function to generate the UUID") },
    { opts := [cs "-n", cs "--namespace"], dest := "namespace", metavar := some (cs "{any UUID,@dns,@url,@oid,@x500}")
      help := some (cs "`uuid3`/`uuid5` only: a UUID, or a well-known predefined UUID addressed by namespace name") },
    { opts := [cs "-N", cs "--name"], dest := "name", help := some (cs "`uuid3`/`uuid5` only: name used as part of generating the UUID") },
    { opts := [cs "-C", cs "--count"], dest := "count", metavar := some (cs "NUM"), ty := .int, dflt := .int 1, help := some (cs "generate `NUM` fresh UUIDs") }]
def msgArgs (f : PStr) : PStr := cs "Incorrect number of arguments. " ++ f ++ cs " requires a namespace and a name. Run 'python -m uuid -h' for more information."
/-- `for _ in range(n): print(f())`. -/
def printTimes (W : CliSys E σ O F) (f : XM E σ O) : Nat → XM E σ Unit
  | 0 => return ()
  | n + 1 => do let o ← f; W.print o; printTimes W f n
/-- `main`, :935-997. `gen` calls the function of this name, with the namespace and the name or without arguments. Every exception of `UUID(namespace)` is a ValueError. -/
def mainX (W : CliSys E σ O F) (gen : PStr → Option (UUID × PStr) → XM E σ O) : XM E σ Unit := do
  let ns ← parseArgs W uuidParser none
  let f := ns.str "uuid"
  let namespace' := ns.str "namespace"
  let name := ns.str "name"
  let count := (ns.int "count").toNat
  if f = cs "uuid3" ∨ f = cs "uuid5" then
    if namespace' = [] ∨ name = [] then W.error uuidParser (msgArgs f)
    else match namespaces.lookup namespace' with
      | some u => printTimes W (gen f (some (u, name))) count
      | none => match init { hex := some namespace' } with
        | .ok u => printTimes W (gen f (some (u, name))) count
        | .error e => W.error uuidParser (cs e.message ++ cs ": " ++ Argparse.repr namespace')
  else printTimes W (gen f none) count

/-- `n` times: the UUID is made, then it is printed; the first exception ends it. -/
def TimesIs (W : CliSys E σ O F) (f : XM E σ O) (R : Out E σ Unit) : Nat → σ → Prop
  | 0, s => R = (.ok (), s)
  | n + 1, s => Then (f s) R fun o s => Then (W.print o s) R fun _ s => TimesIs W f R n s
theorem times_iff (W : CliSys E σ O F) (f : XM E σ O) (R : Out E σ Unit) : ∀ n s, TimesIs W f R n s ↔ R = printTimes W f n s
  | 0, s => Iff.rfl
  | n + 1, s => by
    rw [← then_last]
    unfold TimesIs printTimes
    simp only [then_bind]
    refine then_congr fun o s => then_congr fun _ s => ?_
    rw [times_iff W f R n s, then_last]
/-- The usage and the message are printed, and the exit code is 2. -/
def ErrorIs (W : CliSys E σ O F) (msg : PStr) (s : σ) (R : Out E σ Unit) : Prop := Then (W.printError uuidParser msg s) R fun _ s => R = (.error (W.sysExit 2), s)
theorem error_iff (W : CliSys E σ O F) (msg : PStr) (s : σ) (R : Out E σ Unit) : ErrorIs W msg s R ↔ R = W.error uuidParser msg s := by
  rw [← then_last]
  unfold ErrorIs CliSys.error
  simp only [then_bind, then_raise]
/-- `main`: the options of `sys.argv[1:]`. For uuid3 and uuid5 a missing or empty namespace or name is an error; the namespace is one of the four names, or else what `UUID` takes, and
its ValueError is an error with the text and the repr of the argument. The others are called without arguments, and namespace and name are not looked at. The result of `count` calls
is printed; none for a count below 1. -/
def MainIs (W : CliSys E σ O F) (gen : PStr → Option (UUID × PStr) → XM E σ O) (s : σ) (R : Out E σ Unit) : Prop :=
  ParseThen W uuidParser none s R fun ns s =>
    let f := ns.str "uuid"
    let n := (ns.int "count").toNat
    (f ≠ cs "uuid3" → f ≠ cs "uuid5" → TimesIs W (gen f none) R n s) ∧
    (f = cs "uuid3" ∨ f = cs "uuid5" →
      (ns.str "namespace" = [] ∨ ns.str "name" = [] → ErrorIs W (msgArgs f) s R) ∧
      (ns.str "namespace" ≠ [] → ns.str "name" ≠ [] →
        (∀ u, (ns.str "namespace", u) ∈ namespaces → TimesIs W (gen f (some (u, ns.str "name"))) R n s) ∧
        ((∀ u, (ns.str "namespace", u) ∉ namespaces) →
          (∀ u, init { hex := some (ns.str "namespace") } = .ok u → TimesIs W (gen f (some (u, ns.str "name"))) R n s) ∧
          (∀ e, init { hex := some (ns.str "namespace") } = .error e → ErrorIs W (cs e.message ++ cs ": " ++ Argparse.repr (ns.str "namespace")) s R))))
theorem lookup_ns (k : PStr) : (∃ u, namespaces.lookup k = some u ∧ ∀ v, (k, v) ∈ namespaces ↔ v = u) ∨ (namespaces.lookup k = none ∧ ∀ v, (k, v) ∉ namespaces) := by
  by_cases h1 : k = cs "@dns"
  · subst h1; exact .inl ⟨_, rfl, fun v => by simp [namespaces, show cs "@dns" ≠ cs "@url" by decide, show cs "@dns" ≠ cs "@oid" by decide, show cs "@dns" ≠ cs "@x500" by decide]⟩
  by_cases h2 : k = cs "@url"
  · subst h2; exact .inl ⟨_, rfl, fun v => by simp [namespaces, show cs "@url" ≠ cs "@dns" by decide, show cs "@url" ≠ cs "@oid" by decide, show cs "@url" ≠ cs "@x500" by decide]⟩
  by_cases h3 : k = cs "@oid"
  · subst h3; exact .inl ⟨_, rfl, fun v => by simp [namespaces, show cs "@oid" ≠ cs "@dns" by decide, show cs "@oid" ≠ cs "@url" by decide, show cs "@oid" ≠ cs "@x500" by decide]⟩
  by_cases h4 : k = cs "@x500"
  · subst h4; exact .inl ⟨_, rfl, fun v => by simp [namespaces, show cs "@x500" ≠ cs "@dns" by decide, show cs "@x500" ≠ cs "@url" by decide, show cs "@x500" ≠ cs "@oid" by decide]⟩
  · right
    have b : ∀ x, k ≠ x → (k == x) = false := fun x h => by simp [h]
    exact ⟨by simp only [namespaces, List.lookup, b _ h1, b _ h2, b _ h3, b _ h4], fun v => by simp [namespaces, h1, h2, h3, h4]⟩
theorem main_iff (W : CliSys E σ O F) (gen : PStr → Option (UUID × PStr) → XM E σ O) (s : σ) (R : Out E σ Unit) : MainIs W gen s R ↔ R = mainX W gen s := by
  rw [← then_last]
  unfold MainIs mainX
  rw [then_bind, parse_iff]
  refine then_congr fun ns s => ?_
  rw [then_last]
  dsimp only
  by_cases hf : ns.str "uuid" = cs "uuid3" ∨ ns.str "uuid" = cs "uuid5"
  · rw [if_pos hf]
    have h0 : ¬ (ns.str "uuid" ≠ cs "uuid3" ∧ ns.str "uuid" ≠ cs "uuid5") := fun h => hf.elim h.1 h.2
    have h1 : (ns.str "uuid" ≠ cs "uuid3" → ns.str "uuid" ≠ cs "uuid5" → TimesIs W (gen (ns.str "uuid") none) R (ns.int "count").toNat s) := fun a b => absurd ⟨a, b⟩ h0
    simp only [hf, true_implies]
    refine (and_iff_right h1).trans ?_
    by_cases hn : ns.str "namespace" = [] ∨ ns.str "name" = []
    · rw [if_pos hn, ← error_iff]
      have : ¬ (ns.str "namespace" ≠ [] ∧ ns.str "name" ≠ []) := fun h => hn.elim h.1 h.2
      exact ⟨fun h => h.1 hn, fun h => ⟨fun _ => h, fun a b => absurd ⟨a, b⟩ this⟩⟩
    · rw [if_neg hn]
      simp only [not_or] at hn
      simp only [hn.1, hn.2, or_self, false_implies, true_and, ne_eq, not_false_eq_true, true_implies]
      rcases lookup_ns (ns.str "namespace") with ⟨u, h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2]
        simp only [h3, forall_eq]
        rw [times_iff]
        exact and_iff_left fun h => h.elim
      · rw [h2]
        simp only [h3, false_implies, implies_true, true_and, not_false_eq_true, true_implies]
        cases init { hex := some (ns.str "namespace") } with
        | ok u => simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]; exact times_iff W _ R _ s
        | error e => simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]; exact error_iff W _ s R
  · rw [if_neg hf]
    simp only [not_or] at hf
    simp only [hf.1, hf.2, or_self, false_implies, and_true, ne_eq, not_false_eq_true, true_implies]
    exact times_iff W _ R _ s
def MainRow : Prop := ∀ {E σ O F : Type} (W : CliSys E σ O F) (gen : PStr → Option (UUID × PStr) → XM E σ O) (s : σ) (R : Out E σ Unit), R = mainX W gen s ↔ MainIs W gen s R
theorem mainRow_proven : MainRow := fun W gen s R => (main_iff W gen s R).symm
/-- The four names stand for the namespace UUIDs of RFC 9562, 6.6, Table 3: `UUID` makes the same of their published texts. -/
def NamespaceTable : Prop := namespaces.map (fun p => (p.1, init { hex := some (match str p.2 with | .ok t => t | .error _ => []) })) = namespaces.map (fun p => (p.1, .ok p.2)) ∧
  namespaces.map (fun p => str p.2) = [.ok (cs "6ba7b810-9dad-11d1-80b4-00c04fd430c8"), .ok (cs "6ba7b811-9dad-11d1-80b4-00c04fd430c8"),
    .ok (cs "6ba7b812-9dad-11d1-80b4-00c04fd430c8"), .ok (cs "6ba7b814-9dad-11d1-80b4-00c04fd430c8")] ∧
  ∀ p ∈ namespaces, variant p.2 = .rfc ∧ version p.2 = some 1
theorem namespaceTable_proven : NamespaceTable := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  refine List.map_congr_left fun p hp => ?_
  have hr : 0 ≤ p.2.int ∧ p.2.int < 2 ^ 128 ∧ p.2.safe = .unknown := by revert p; decide +kernel
  obtain ⟨n, ⟨x, s⟩⟩ := p
  obtain ⟨h0, h1, rfl⟩ := hr
  obtain ⟨t, h, r, b, l, e1, _, _, _, _, e2, _⟩ := roundTrip_proven x .unknown h0 h1
  dsimp only
  rw [e1]
  dsimp only
  rw [e2]
end
end PyLean.CoreLibs.UuidMod
