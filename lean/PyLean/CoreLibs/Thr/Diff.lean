import PyLean.DiffCore
import PyLean.CoreLibs.Thr.Model

/-! The cases of difftest/corelibs_thr.py: one call of a function of Python/thread.c, with what the calls out of the file answer. -/

namespace PyLean.CoreLibs.Thr.Diff
open Lean PyLean.Diff PyLean.Binary64

structure R where
  log : List String
  tapes : List (String × List Int)
  now : Int
  exc : String
def pop (k : String) (dflt : Int) (r : R) : Int × R :=
  match r.tapes.lookup k with
  | some (a :: l) => (a, { r with tapes := r.tapes.map fun p => if p.1 = k then (k, l) else p })
  | _ => (dflt, r)
def tell (t : String) (r : R) : R := { r with log := t :: r.log }
def yes {α : Type} (what told : String) (v : α) (r : R) : Option α × R :=
  let (n, r) := pop "yes" 1 (tell told r)
  if n = 0 then (none, if what = "" then r else { r with exc := s!"MemoryError: {what}" }) else (some v, r)
def zero (what : String) (r : R) : Int × R := pop "zero" 0 (tell what r)
/-- An int, the bits of a float, a time that the outside call gives, or another object, which is a str -/
inductive Obj where | int (n : Int) | float (b : Nat) | ns (n : Int) | other
def pw : Ptm.World Obj Unit Unit where
  isIndex o := match o with | .int _ => true | _ => false
  asLongLong o s := match o with | .int n => if Ptm.I64 n then (n, s) else (-1, s.set (.overflow "int too big to convert")) | _ => (-1, s)
  asDouble o s := match o with | .float b => (F64.ofBits b, s) | _ => (F64.ofInt (-1), s.set (.other false 0))
  fromLongLong _ s := (none, s)
  gettime _ s := (none, s)
  getres _ s := (none, s)
  fromErrno _ s := s
  localtime _ s := (none, s)
  gmtime _ s := (none, s)
def world (min : Int) (conf : Int × List Nat) : World Unit Int (Obj ⊕ List Nat) R where
  condattrInit := zero "condattrinit"
  condattrSetclock c := zero s!"condattrsetclock {c}"
  malloc n := yes "" s!"malloc {n}" ()
  free p := tell s!"free {if p.isSome then 1 else 0}"
  lockTimed _ t f r :=
    let (n, r) := (if t = 0 ∧ f = 0 then pop "try" 0 else pop "wait" 1) (tell s!"lock {t} {f}" r)
    (if n = 0 then .failure else if n = 1 then .acquired else .intr, r)
  unlock _ := tell "unlock"
  zero _ := tell "zero"
  clock r := let (n, r) := pop "clock" 1000 (tell "clock" r); let n := Min.min (r.now + n) Ptm.MAX; (n, { r with now := n })
  detach := tell "detach"
  attach := tell "attach"
  pending r := let (n, r) := pop "pending" 0 (tell "pending" r); (n, if n < 0 then { r with exc := "KeyboardInterrupt: told" } else r)
  fromSeconds o round r :=
    match o with
    | .inr _ => (none, r)
    | .inl (.ns n) => (some n, r)
    | .inl o => match Ptm.fromSecondsObject_ pw o round ⟨none, 0, ()⟩ with
      | some ((0, some t), _) => (some t, r)
      | some (_, s) => (none, { r with exc := match s.exc with | some (.overflow t) => s!"OverflowError: {t}" | some (.value t) => s!"ValueError: {t}" | some _ => "TypeError: must be real number, not str" | none => "?" })
      | none => (none, { r with exc := "undefined" })
  raise c t r := { r with exc := s!"{c}: {t}" }
  stackMin := min
  attrInit := zero "attrinit"
  attrSetstacksize n := zero s!"attrsetstacksize {n}"
  attrDestroy r := (zero "attrdestroy" r).2
  keyDelete k := zero s!"keydelete {k.getD (-1)}"
  initType n r := let (k, r) := pop "new" 0 (tell s!"inittype {n}" r); (k, if k < 0 then { r with exc := "MemoryError: inittype" } else r)
  newInfo _ := yes "new" "new" (.inr [])
  str t := yes "str" s!"str {t}" (.inr (t.toList.map Char.toNat))
  confstr n r := (conf, tell s!"confstr {n}" r)
  decode t := yes "decode" s!"decode {t}" (.inr t)
  clearExc r := { tell "clear" r with exc := "NULL" }
  decref _ := tell "decref"
  finiType n := tell s!"finitype {n}"

def status : LockStatus → Int | .failure => 0 | .acquired => 1 | .intr => 2
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let ints (j : Json) := do (← j.getArr?).toList.mapM fun x => x.getInt?
  let tapes ← (← (← j.getObjVal? "tapes").getArr?).toList.mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, ← ints p[1]!)
  let conf ← (← j.getObjVal? "conf").getArr?
  let W := world (← int "min") (← conf[0]!.getInt?, (← ints conf[1]!).map Int.toNat)
  let rt ← ints (← j.getObjVal? "rt")
  let rt : Rt := ⟨rt[0]!, 1, rt[1]! = 1, rt[2]!.toNat⟩
  let o ← (← j.getObjVal? "o").getArr?
  let o : Obj ← match ← o[0]!.getStr? with
    | "int" => pure (.int ((← o[1]!.getStr?).toInt!))
    | "float" => pure (.float ((← o[1]!.getInt?) % 2 ^ 64).toNat)
    | "ns" => pure (.ns (← o[1]!.getInt?))
    | _ => pure .other
  let a ← int "a"; let b ← int "b"
  let s : R := ⟨[], tapes, ← int "start", "NULL"⟩
  let on : Option Int → String | some x => toString x | none => "None"
  let plain (x : Int) (s : R) := pure (f := Except String) (x, (none : Option Int), "None", rt, s)
  let (x, y, r, rt, s) ← (show Except String (Int × Option Int × String × Rt × R) from do match ← (← j.getObjVal? "f").getStr? with
    | "init" => let (rt, s) := initThread W rt s; pure (0, none, "None", rt, s)
    | "alloc" => let (p, rt, s) := allocateLock W rt s; pure (if p.isSome then 1 else 0, p.map fun p => (p.2 : Int), "None", rt, s)
    | "free" => plain 0 (freeLock W (if a = 0 then none else some ()) s)
    | "timed" => let (r, s) := acquireTimed W () a b s; plain (status r) s
    | "release" => plain 0 (releaseLock W () s)
    | "reinit" => let (x, s) := atForkReinit W () s; pure (x, some 0, "None", rt, s)
    | "acquire" => let (r, s) := acquireLock W () a s; plain (status r) s
    | "getstack" => plain (getStacksize rt) s
    | "setstack" => let (x, rt, s) := setStacksize W a.toNat rt s; pure (x, none, "None", rt, s)
    | "parse" => let ((x, y), s) := parseTimeout W (if a = 0 then .null else if a = 1 then .none else .obj (.inl o)) b s; pure (x, y, "None", rt, s)
    | "retries" => match retries W 100 () a s with
      | some (r, s) => plain (status r) s
      | none => throw "no end"
    | "tssalloc" => let (p, s) := tssAlloc W s; pure (if p.isSome then 1 else 0, p.map (·.2.created), "None", rt, s)
    | "tssfree" => plain 0 (tssFree W (if b < 0 then none else some ((), ⟨a, some b⟩)) s)
    | "tsscreated" => plain (tssIsCreated (⟨a, none⟩ : Key Int)) s
    | "info" =>
      let (r, s) := getInfo W s
      let item : Option (Obj ⊕ List Nat) → String | some (.inr t) => toString t | _ => "None"
      pure (0, none, match r with | some (_, l) => " ".intercalate (l.map item) | none => "None", rt, s)
    | "fini" => plain 0 (finiType W s)
    | f => throw s!"no function {f}")
  pure (Json.mkObj [("ok", toJson ([s!"{x} {on y}", r, s.exc, s!"{rt.initialized} {if rt.monotonic then 1 else 0} {rt.stacksize}"] ++ s.log.reverse))])

end PyLean.CoreLibs.Thr.Diff
