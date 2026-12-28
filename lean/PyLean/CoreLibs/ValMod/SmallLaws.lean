import PyLean.CoreLibs.ValMod.Small
import PyLean.CoreLibs.ValMod.Mail

/-! Statements about the small functions of subprocess, threading, concurrent.futures and email, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Sm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.FutMod
open PyLean.CoreLibs.EmailRest
open PyLean.TextLibs.Email (quoteString)
open PyLean.CoreLibs.Cli (raise cs pure_run raise_run)

/-- For all arguments the function gives this value or raises this exception, and sets no attribute. -/
def Law {I : Type} (spec : I → Except V V) (f : I → M1) : Prop := ∀ i s, ∃ c, f i s = (spec i, { s with cells := s.cells ++ c })
def ofE : Except V V → M1 | .ok v => pure v | .error e => raise e
theorem law_of {I : Type} {spec : I → Except V V} {f : I → M1} (h : ∀ i s, f i s = (spec i, s)) : Law spec f := fun i s => ⟨[], by rw [h]; simp⟩
theorem law_gives {I : Type} {spec : I → V} {f : I → M1} (h : ∀ i, Gives (f i) (spec i)) : Law (fun i => .ok (spec i)) f := h
/-- Numbers that tell simple values from each other -/
def code1 : V → List Nat
  | .str t => 1 :: t.length :: t
  | .int n => [2, n.toNat, (-n).toNat]
  | .bool b => [3, b.toNat]
  | .name _ => [4]
  | .none => [5]
  | _ => [6]
def code : Except V V → List Nat
  | .ok (.lst l) => 7 :: l.flatMap code1
  | .ok (.tup l) => 8 :: l.flatMap code1
  | .ok v => code1 v
  | .error _ => [9]
theorem law_no {I : Type} {spec : I → Except V V} (g : I → Except V V) (i : I) (h : code (g i) ≠ code (spec i)) : ¬Law spec fun i => ofE (g i) := by
  intro hl
  obtain ⟨c, h1⟩ := hl i ⟨[], []⟩
  have : g i = spec i := by
    have h2 : ∀ r : Except V V, (ofE r (⟨[], []⟩ : St)).1 = r := fun r => by cases r <;> rfl
    exact (h2 (g i)).symm.trans (congrArg Prod.fst h1)
  exact h (by rw [this])

/-! ### subprocess -/

def onText (g : T → T) : Except V T → Except V V | .ok t => .ok (.str (g t)) | .error x => .error x
abbrev TranslateLaw := Law fun a : Env × T × V × V => onText oneNl (a.1.dec a.2.1 a.2.2.1 a.2.2.2)
abbrev OptimLaw := Law fun n : Int => .ok (.lst (if n ≤ 0 then [] else [.str (45 :: List.replicate n.toNat 79)]))
abbrev StatusLaw := Law fun r : Except (T × Int) T => .ok (.tup [.int (outCode r).2, .str (noLf (outCode r).1)])
abbrev OutputLaw := Law fun r : Except (T × Int) T => .ok (.str (noLf (outCode r).1))
abbrev ErrLaw := Law fun a : Env × V × Int => .ok (.str (errText a.1 a.2.1 a.2.2))
abbrev DoneLaw := Law fun a : Env × V × V × V × V => .ok (.str (cs "CompletedProcess(args=" ++ a.1.rp a.2.1 ++ cs ", returncode=" ++ a.1.rp a.2.2.1 ++ optText a.1 "stdout" a.2.2.2.1 ++ optText a.1 "stderr" a.2.2.2.2 ++ cs ")"))
/-- At most 80 characters: a longer text is cut to 76 and ends with `...>` -/
def cut (w : T) : T := if w.length ≤ 80 then w else w.take 76 ++ cs "...>"
def popenText (a : Env × V × V) : T := cs "<Popen: returncode: " ++ textOf a.1 a.2.1 ++ cs " args: " ++ reprOf a.1 a.2.2 ++ cs ">"
abbrev PopenLaw := Law fun a : Env × V × V => .ok (.str (cut (popenText a)))
def SubprocValues : Prop :=
  TranslateLaw (fun a => translate (Wsm a.1) (.byt a.2.1, a.2.2)) ∧ TranslateLaw (fun a => popenTranslate (Wsm2 a.1) (.name "self", .byt a.2.1, a.2.2)) ∧ OptimLaw (fun n => optimArgs (Wsm { opt := n }) ()) ∧
  (∀ c e r, StatusLaw fun o => getStatusOutput (Wsm { out := o }) (c, e, r)) ∧ (∀ c e r, OutputLaw fun o => getOutput (Wsm2 { out := o }) (c, e, r)) ∧
  ErrLaw (fun a => errStr (Wsm a.1) (.obj "CalledProcessError" [("cmd", a.2.1), ("returncode", .int a.2.2)])) ∧
  DoneLaw (fun a => doneRepr (Wsm a.1) (.obj "CompletedProcess" [("args", a.2.1), ("returncode", a.2.2.1), ("stdout", a.2.2.2.1), ("stderr", a.2.2.2.2)])) ∧
  PopenLaw (fun a => do return .str (← popenRepr (Wsm a.1) (.obj "Popen" [("__class__", .obj "type" [("__name__", .str (cs "Popen"))]), ("returncode", a.2.1), ("args", a.2.2)])))
theorem subprocValues_proven : SubprocValues :=
  ⟨law_of fun ⟨E, b, e, r⟩ s => by dsimp only; rw [translate_v]; cases E.dec b e r <;> rfl,
   law_of fun ⟨E, b, e, r⟩ s => by dsimp only; rw [popenTranslate_v]; cases E.dec b e r <;> rfl,
   law_of fun n s => optim_v _ s, fun c e r => law_of fun o s => getStatus_v _ s c e r, fun c e r => law_of fun o s => getOutput_v _ s c e r,
   law_of fun a s => errStr_v _ s _ _, law_of fun a s => doneRepr_v _ s _ _ _ _,
   law_of fun a s => by rw [Cli.bind_run, popenRepr_v]; rfl⟩

def tE (t : String) : Env := { dec := fun _ _ _ => .ok (cs t) }
def onDec (g : T → T) (a : Env × T × V × V) : Except V V := onText g (a.1.dec a.2.1 a.2.2.1 a.2.2.2)
/-- CR stays when it is alone; CR LF becomes two; both are taken away. They serve the function of the module and the method. -/
theorem translate_w1 : ¬TranslateLaw fun a => ofE (onDec (repl [13, 10] [10]) a) := law_no _ (tE "a\rb", [], .none, .none) (by decide)
theorem translate_w2 : ¬TranslateLaw fun a => ofE (onDec (List.map fun c => if c = 13 then 10 else c) a) := law_no _ (tE "a\r\nb", [], .none, .none) (by decide)
theorem translate_w3 : ¬TranslateLaw fun a => ofE (onDec (List.filter (· ≠ 13)) a) := law_no _ (tE "a\rb", [], .none, .none) (by decide)
/-- One O; one argument for each level; -O0 for 0 -/
theorem optim_w1 : ¬OptimLaw fun n => ofE (.ok (.lst (if n ≤ 0 then [] else [.str (cs "-O")]))) := law_no _ 2 (by decide)
theorem optim_w2 : ¬OptimLaw fun n => ofE (.ok (.lst (List.replicate n.toNat (.str (cs "-O"))))) := law_no _ 2 (by decide)
theorem optim_w3 : ¬OptimLaw fun n => ofE (.ok (.lst [.str (45 :: List.replicate n.toNat 79)])) := law_no _ 0 (by decide)
def noLfs (t : T) : T := (t.reverse.dropWhile (· = 10)).reverse
/-- All line feeds at the end; the last character whatever it is; nothing is taken -/
theorem status_w1 : ¬StatusLaw fun r => ofE (.ok (.tup [.int (outCode r).2, .str (noLfs (outCode r).1)])) := law_no _ (.ok (cs "a\n\n")) (by decide)
theorem status_w2 : ¬StatusLaw fun r => ofE (.ok (.tup [.int (outCode r).2, .str (outCode r).1.dropLast])) := law_no _ (.ok (cs "ab")) (by decide)
theorem status_w3 : ¬StatusLaw fun r => ofE (.ok (.tup [.int 0, .str (noLf (outCode r).1)])) := law_no _ (.error (cs "ab", 3)) (by decide)
theorem output_w1 : ¬OutputLaw fun r => ofE (.ok (.str (noLfs (outCode r).1))) := law_no _ (.ok (cs "a\n\n")) (by decide)
theorem output_w2 : ¬OutputLaw fun r => ofE (.ok (.str (outCode r).1.dropLast)) := law_no _ (.ok (cs "ab")) (by decide)
theorem output_w3 : ¬OutputLaw fun r => ofE (.ok (.str (outCode r).1)) := law_no _ (.ok (cs "a\n")) (by decide)
def sE : Env := { sig := fun n => if n = 9 then some "SIGKILL" else none, rp := fun v => match v with | .str t => 39 :: t ++ [39] | .int n => showI n | _ => [] }
/-- The number of the signal without its name; an unknown signal as a status; the command without its repr -/
theorem err_w1 : ¬ErrLaw fun a => ofE (.ok (.str (errText { a.1 with sig := fun _ => none } a.2.1 a.2.2))) := law_no _ (sE, .str (cs "a"), -9) (by decide)
theorem err_w2 : ¬ErrLaw fun a => ofE (.ok (.str (if a.2.2 < 0 ∧ (a.1.sig (-a.2.2)).isSome then errText a.1 a.2.1 a.2.2 else cs "Command " ++ reprOf a.1 a.2.1 ++ cs " returned non-zero exit status " ++ showI a.2.2 ++ cs "."))) := law_no _ (sE, .str (cs "a"), -99) (by decide)
theorem err_w3 : ¬ErrLaw fun a => ofE (.ok (.str (if a.2.2 < 0 then errText a.1 a.2.1 a.2.2 else cs "Command " ++ textOf a.1 a.2.1 ++ cs " returned non-zero exit status " ++ showI a.2.2 ++ cs "."))) := law_no _ (sE, .str (cs "a"), 1) (by decide)
def doneText (E : Env) (a r : V) (l : T) : T := cs "CompletedProcess(args=" ++ E.rp a ++ cs ", returncode=" ++ E.rp r ++ l ++ cs ")"
/-- Without the two; an empty output is left out like None; the two exchanged -/
theorem done_w1 : ¬DoneLaw fun a => ofE (.ok (.str (doneText a.1 a.2.1 a.2.2.1 []))) := law_no _ (sE, .str [], .int 0, .str [], .none) (by decide)
theorem done_w2 : ¬DoneLaw fun a => ofE (.ok (.str (doneText a.1 a.2.1 a.2.2.1 ((if truthV a.2.2.2.1 then optText a.1 "stdout" a.2.2.2.1 else []) ++ optText a.1 "stderr" a.2.2.2.2)))) := law_no _ (sE, .str [], .int 0, .str [], .none) (by decide)
theorem done_w3 : ¬DoneLaw fun a => ofE (.ok (.str (doneText a.1 a.2.1 a.2.2.1 (optText a.1 "stderr" a.2.2.2.2 ++ optText a.1 "stdout" a.2.2.2.1)))) := law_no _ (sE, .str [], .int 0, .str [], .str []) (by decide)
def longE : Env := { rp := fun _ => List.replicate 100 97 }
set_option maxRecDepth 4000 in
/-- The whole text; cut to 80 without the dots; cut also at 80 -/
theorem popen_w1 : ¬PopenLaw fun a => ofE (.ok (.str (popenText a))) := law_no _ (longE, .none, .lst []) (by decide)
set_option maxRecDepth 4000 in
theorem popen_w2 : ¬PopenLaw fun a => ofE (.ok (.str ((popenText a).take 80))) := law_no _ (longE, .none, .lst []) (by decide)
set_option maxRecDepth 4000 in
theorem popen_w3 : ¬PopenLaw fun a => ofE (.ok (.str (if (popenText a).length < 80 then popenText a else (popenText a).take 76 ++ cs "...>"))) := law_no _ ({ rp := fun _ => List.replicate 48 97 }, .none, .lst []) (by decide)

/-! ### threading and concurrent.futures -/

/-- With the dicts `_active` and `_limbo`, which stay as they are -/
def ThreadsLaw (spec : List (V × V) → List (V × V) → V) (f : M1) : Prop := ∀ a l c, f (threads a l c) = (.ok (spec a l), threads a l c)
abbrev CountLaw := ThreadsLaw fun a l => .int (a.length + l.length : Nat)
abbrev EnumLaw := ThreadsLaw fun a l => .lst ((a ++ l).map Prod.snd)
abbrev PoolArgs := Env × Option Int × Option T
def nameFor (E : Env) (p : Option T) : T := if p.getD [] = [] then cs "ThreadPoolExecutor-" ++ showI E.counter else p.getD []
/-- The number of workers and the prefix that are set, or a ValueError and nothing is set -/
def PoolLaw (f : PoolArgs → M1) : Prop := ∀ (a : PoolArgs) (s : St), ∃ s', f a s = (if workers a.2.1 a.1.cpus ≤ 0 then (.error (.exc "ValueError" [.str (cs "max_workers must be greater than 0")]), s) else (.ok .none, s')) ∧
  (0 < workers a.2.1 a.1.cpus → look "_max_workers" s'.attrs = some (.int (workers a.2.1 a.1.cpus)) ∧ look "_thread_name_prefix" s'.attrs = some (.str (nameFor a.1 a.2.2)))
def ThreadValues : Prop := (∀ E, CountLaw (activeCount (Wsm E) ()) ∧ EnumLaw (enumerateInner (Wsm E) ()) ∧ EnumLaw (enumerateAll (Wsm E) ())) ∧
  ∀ i j k, PoolLaw fun a => poolInit (Wsm a.1) (.name "self", some (intO a.2.1), a.2.2.map .str, i, j, k)
theorem threadValues_proven : ThreadValues := ⟨fun E => ⟨activeCount_v E, enumInner_v E, enumAll_v E⟩, fun i j k a s => poolInit_v a.1 s a.2.1 a.2.2 i j k⟩
def withDicts (g : List (V × V) → List (V × V) → V) : M1 := fun s => match look "_active" s.attrs, look "_limbo" s.attrs with
  | some (.dct a), some (.dct l) => (.ok (g a l), s)
  | _, _ => unmodelled s
theorem threads_no {spec : List (V × V) → List (V × V) → V} (g : List (V × V) → List (V × V) → V) (a l : List (V × V)) (h : code (.ok (g a l)) ≠ code (.ok (spec a l))) : ¬ThreadsLaw spec (withDicts g) := by
  intro hl
  have h1 : (Except.ok (g a l) : Except V V) = .ok (spec a l) := congrArg Prod.fst (hl a l [])
  exact h (by rw [h1])
def th (n : Int) : V × V := (.int n, .int n)
/-- Those of one dict only, two ways; the greater number -/
theorem count_w1 : ¬CountLaw (withDicts fun a _ => .int a.length) := threads_no _ [] [th 1] (by decide)
theorem count_w2 : ¬CountLaw (withDicts fun _ l => .int l.length) := threads_no _ [th 1] [] (by decide)
theorem count_w3 : ¬CountLaw (withDicts fun a l => .int (max a.length l.length : Nat)) := threads_no _ [th 1] [th 2] (by decide)
/-- Those that start first; the keys; one dict only. They serve `_enumerate` and `enumerate`. -/
theorem enum_w1 : ¬EnumLaw (withDicts fun a l => .lst ((l ++ a).map Prod.snd)) := threads_no _ [th 1] [th 2] (by decide)
theorem enum_w2 : ¬EnumLaw (withDicts fun a l => .lst ((a ++ l).map Prod.fst)) := threads_no _ [(.int 1, .int 2)] [] (by decide)
theorem enum_w3 : ¬EnumLaw (withDicts fun a _ => .lst (a.map Prod.snd)) := threads_no _ [] [th 2] (by decide)
/-- A pool of `g` workers -/
def poolWith (g : PoolArgs → Int) : PoolArgs → M1 := fun a s =>
  if g a ≤ 0 then (.error (.exc "ValueError" [.str (cs "max_workers must be greater than 0")]), s) else (.ok .none, { s with attrs := ("_thread_name_prefix", .str (nameFor a.1 a.2.2)) :: ("_max_workers", .int (g a)) :: s.attrs })
theorem pool_no (g : PoolArgs → Int) (a : PoolArgs) (h0 : 0 < g a) (h1 : 0 < workers a.2.1 a.1.cpus) (h : g a ≠ workers a.2.1 a.1.cpus) : ¬PoolLaw (poolWith g) := by
  intro hl
  obtain ⟨s', e, h2⟩ := hl a ⟨[], []⟩
  have h2 := (h2 h1).1
  unfold poolWith at e
  rw [ite_eq_right (show ¬g a ≤ 0 by omega), ite_eq_right (show ¬workers a.2.1 a.1.cpus ≤ 0 by omega)] at e
  have e := (congrArg Prod.snd e)
  dsimp only at e
  rw [← e] at h2
  simp [look] at h2
  exact h h2
/-- No limit of 32; the CPUs without the 4; a limit also for the argument -/
theorem pool_w1 : ¬PoolLaw (poolWith fun a => a.2.1.getD (a.1.cpus.getD 1 + 4)) := pool_no _ ({ cpus := some 64 }, none, none) (by decide) (by decide) (by decide)
theorem pool_w2 : ¬PoolLaw (poolWith fun a => a.2.1.getD (min 32 (a.1.cpus.getD 1))) := pool_no _ ({ cpus := some 2 }, none, none) (by decide) (by decide) (by decide)
theorem pool_w3 : ¬PoolLaw (poolWith fun a => min 32 (a.2.1.getD (a.1.cpus.getD 1 + 4))) := pool_no _ ({}, some 100, none) (by decide) (by decide) (by decide)

/-! ### email -/

/-- What `==` is given -/
def eqOf {α : Type} [DecidableEq α] (c : String) (view : α → V) (a : α) : α ⊕ { v : V // Other c v } → V × V
  | .inl b => (view a, view b)
  | .inr v => (view a, v.1)
/-- Equal if all parts are; NotImplemented for another class -/
abbrev EqLaw {α : Type} [DecidableEq α] (c : String) := Law fun p : α × (α ⊕ { v : V // Other c v }) => .ok (match p.2 with | .inl b => .bool (decide (p.1 = b)) | .inr _ => .name "NotImplemented")
abbrev SpecLaw := Law fun a : Addr => .ok (.str (specOf a))
abbrev AddrTextLaw := Law fun a : Addr => .ok (.str (addrText a))
abbrev GroupTextLaw := Law fun g : Grp => .ok (.str (groupTextOf g))
abbrev NonctextLaw := Law fun c : Nat => .ok (.bool (decide (isSpace c = true ∨ c = 40 ∨ c = 41 ∨ c = 92)))
abbrev AccText := Law fun p : Int × List (T × T) => .ok (.str (written p.2))
abbrev AccLen := Law fun p : Int × List (T × T) => .ok (.int (p.1 + (written p.2).length))
abbrev AccBlank := Law fun p : Int × List (T × T) => .ok (.bool (decide (p.1 = 0 ∧ ∀ c ∈ written p.2, isSpace c = true)))
/-- With a name, or with another Charset, whose text is its name in lower case -/
abbrev CharsetLaw := Law fun p : T × (T ⊕ T) => .ok (.bool (match p.2 with | .inl b => decide (lower p.1 = lower b) | .inr b => decide (lower p.1 = lower (lower b))))
/-- What the quoting of a username and of a display name is, and the ten functions -/
def MailValues : Prop :=
  (∀ t q, Shows dotEnds t q ↔ q = userQ t) ∧ (∀ t q, Shows specials t q ↔ q = nameQ t) ∧
  SpecLaw (fun a => addrSpec Wma a.v) ∧ AddrTextLaw (fun a => addressStr Wmb a.v) ∧ EqLaw "Address" (fun p => addressEq Wma (eqOf "Address" Addr.v p.1 p.2)) ∧
  GroupTextLaw (fun g => groupStr Wmc (g.addrs.length + 1) g.v) ∧ EqLaw "Group" (fun p => groupEq Wmc (eqOf "Group" Grp.v p.1 p.2)) ∧
  NonctextLaw (fun c => nonctext Wma (.none, .str [c])) ∧ AccText (fun p => accStr (Wac p.1) (p.2.length + 1) (PartList p.2)) ∧ AccLen (fun p => accLen (Wac p.1) (p.2.length + 1) (PartList p.2)) ∧
  AccBlank (fun p => accOnlyws (vX (also mailT txt) cmps [] (accE p.1 (p.2.length + 1))) (PartList p.2)) ∧ CharsetLaw (fun p => charsetEq Wch (Cset p.1, match p.2 with | .inl b => .str b | .inr b => Cset b))
theorem mailValues_proven : MailValues :=
  ⟨quote_shows dot_ends, quote_shows special_ends, law_of fun a s => addrSpec_v s a, law_of fun a s => addressStr_v s a,
   law_of fun p s => match p with | (a, .inl b) => addressEq_v s a b | (a, .inr v) => addressEq_other s a v.1 v.2,
   fun g => groupStr_v _ g (Nat.lt_succ_self _), law_of fun p s => match p with | (a, .inl b) => groupEq_v s a b | (a, .inr v) => groupEq_other s a v.1 v.2,
   law_of fun c s => nonctext_v s _ c, fun p => accStr_v _ _ _ (Nat.lt_succ_self _), fun p => accLen_v _ _ _ (Nat.lt_succ_self _), fun p => accOnlyws_v _ _ _ (Nat.lt_succ_self _),
   law_of fun p s => match p with | (a, .inl b) => (charsetEq_v s a b).1 | (a, .inr b) => (charsetEq_v s a b).2⟩

def ad (n u d : String) : Addr := ⟨cs n, cs u, cs d⟩
def bare (a : Addr) (u : T) : T := if a.domain = [] then (if u = [] then cs "<>" else u) else u ++ 64 :: a.domain
/-- Never quoted; quoted also for a dot; an at sign without a domain -/
theorem spec_w1 : ¬SpecLaw fun a => ofE (.ok (.str (bare a a.user))) := law_no _ (ad "" "a b" "c") (by decide)
theorem spec_w2 : ¬SpecLaw fun a => ofE (.ok (.str (bare a (nameQ a.user)))) := law_no _ (ad "" "a.b" "c") (by decide)
theorem spec_w3 : ¬SpecLaw fun a => ofE (.ok (.str (userQ a.user ++ 64 :: a.domain))) := law_no _ (ad "" "a" "") (by decide)
/-- The name without quotation marks; < > also without a name; `<<>>` for an empty address -/
theorem addrText_w1 : ¬AddrTextLaw fun a => ofE (.ok (.str (if a.name = [] then specOf a else a.name ++ cs " <" ++ (if specOf a = cs "<>" then [] else specOf a) ++ cs ">"))) := law_no _ (ad "A. B" "a" "b") (by decide)
theorem addrText_w2 : ¬AddrTextLaw fun a => ofE (.ok (.str (nameQ a.name ++ cs " <" ++ (if specOf a = cs "<>" then [] else specOf a) ++ cs ">"))) := law_no _ (ad "" "a" "b") (by decide)
theorem addrText_w3 : ¬AddrTextLaw fun a => ofE (.ok (.str (if a.name = [] then specOf a else nameQ a.name ++ cs " <" ++ specOf a ++ cs ">"))) := law_no _ (ad "A" "" "") (by decide)
def eqWith {α : Type} [DecidableEq α] {c : String} (g : α → α → Bool) (o : V) (p : α × (α ⊕ { v : V // Other c v })) : Except V V := .ok (match p.2 with | .inl b => .bool (g p.1 b) | .inr _ => o)
/-- The names are not compared; the domains in lower case; False for another class -/
theorem addrEq_w1 : ¬EqLaw (α := Addr) "Address" fun p => ofE (eqWith (fun a b => decide (a.user = b.user ∧ a.domain = b.domain)) (.name "NotImplemented") p) := law_no _ (ad "x" "a" "b", .inl (ad "y" "a" "b")) (by decide)
theorem addrEq_w2 : ¬EqLaw (α := Addr) "Address" fun p => ofE (eqWith (fun a b => decide (a.name = b.name ∧ a.user = b.user ∧ lower a.domain = lower b.domain)) (.name "NotImplemented") p) := law_no _ (ad "" "a" "b", .inl (ad "" "a" "B")) (by decide)
theorem addrEq_w3 : ¬EqLaw (α := Addr) "Address" fun p => ofE (eqWith (fun a b => decide (a = b)) (.bool false) p) := law_no _ (ad "" "a" "b", .inr ⟨.none, fun l h => by cases h⟩) (by decide)
def grp (n : Option String) (l : List Addr) : Grp := ⟨n.map cs, l⟩
/-- One address alone also under a name; None is left out; the name without quotation marks -/
theorem groupText_w1 : ¬GroupTextLaw fun g => ofE (.ok (.str (match g.addrs with | [a] => addrText a | _ => groupTextOf g))) := law_no _ (grp (some "g") [ad "" "a" "b"]) (by decide)
theorem groupText_w2 : ¬GroupTextLaw fun g => ofE (.ok (.str (match g.name with | none => commas (g.addrs.map addrText) | _ => groupTextOf g))) := law_no _ (grp none []) (by decide)
theorem groupText_w3 : ¬GroupTextLaw fun g => ofE (.ok (.str (match g.name with | some n => n ++ (groupTextOf { g with name := some (cs "") }) | _ => groupTextOf g))) := law_no _ (grp (some "a.b") []) (by decide)
/-- The names only; the addresses only; the addresses in any order -/
theorem groupEq_w1 : ¬EqLaw (α := Grp) "Group" fun p => ofE (eqWith (fun a b => decide (a.name = b.name)) (.name "NotImplemented") p) := law_no _ (grp none [], .inl (grp none [ad "" "a" "b"])) (by decide)
theorem groupEq_w2 : ¬EqLaw (α := Grp) "Group" fun p => ofE (eqWith (fun a b => decide (a.addrs = b.addrs)) (.name "NotImplemented") p) := law_no _ (grp none [], .inl (grp (some "") [])) (by decide)
theorem groupEq_w3 : ¬EqLaw (α := Grp) "Group" fun p => ofE (eqWith (fun a b => decide (a.name = b.name) && a.addrs.all (b.addrs.contains ·) && b.addrs.all (a.addrs.contains ·)) (.name "NotImplemented") p) :=
  law_no _ (grp none [ad "" "a" "b", ad "" "c" "d"], .inl (grp none [ad "" "c" "d", ad "" "a" "b"])) (by decide)
/-- White space only; without the backslash; blank and tab only -/
theorem nonctext_w1 : ¬NonctextLaw fun c => ofE (.ok (.bool (isSpace c))) := law_no _ 40 (by decide)
theorem nonctext_w2 : ¬NonctextLaw fun c => ofE (.ok (.bool (decide (isSpace c = true ∨ c = 40 ∨ c = 41)))) := law_no _ 92 (by decide)
theorem nonctext_w3 : ¬NonctextLaw fun c => ofE (.ok (.bool (decide (c = 32 ∨ c = 9 ∨ c = 40 ∨ c = 41 ∨ c = 92)))) := law_no _ 10 (by decide)
/-- The texts without the white space before them; a blank between the parts; the other order -/
theorem accText_w1 : ¬AccText fun p => ofE (.ok (.str (p.2.flatMap Prod.snd))) := law_no _ (0, [(cs " ", cs "a")]) (by decide)
theorem accText_w2 : ¬AccText fun p => ofE (.ok (.str (TextLibs.Url.joinWith (cs " ") (p.2.map fun p => p.1 ++ p.2)))) := law_no _ (0, [(cs "", cs "a"), (cs "", cs "b")]) (by decide)
theorem accText_w3 : ¬AccText fun p => ofE (.ok (.str (p.2.flatMap fun p => p.2 ++ p.1))) := law_no _ (0, [(cs " ", cs "a")]) (by decide)
/-- The number of parts; without the initial size; without the white space -/
theorem accLen_w1 : ¬AccLen fun p => ofE (.ok (.int p.2.length)) := law_no _ (0, [(cs " ", cs "a")]) (by decide)
theorem accLen_w2 : ¬AccLen fun p => ofE (.ok (.int (written p.2).length)) := law_no _ (5, []) (by decide)
theorem accLen_w3 : ¬AccLen fun p => ofE (.ok (.int (p.1 + (p.2.flatMap Prod.snd).length))) := law_no _ (0, [(cs " ", cs "a")]) (by decide)
/-- Whatever the initial size is; False without any text; only for no text -/
theorem accBlank_w1 : ¬AccBlank fun p => ofE (.ok (.bool ((written p.2).all isSpace))) := law_no _ (5, []) (by decide)
theorem accBlank_w2 : ¬AccBlank fun p => ofE (.ok (.bool (p.1 == 0 && allBlank (written p.2)))) := law_no _ (0, [(cs "", cs "")]) (by decide)
theorem accBlank_w3 : ¬AccBlank fun p => ofE (.ok (.bool (p.1 == 0 && (written p.2).isEmpty))) := law_no _ (0, [(cs " ", cs "")]) (by decide)
def otherName : T ⊕ T → T | .inl b => b | .inr b => b
/-- The names as they are; the other one as it is; the start of the name is enough -/
theorem charset_w1 : ¬CharsetLaw fun p => ofE (.ok (.bool (p.1 == otherName p.2))) := law_no _ (cs "UTF-8", .inl (cs "utf-8")) (by decide)
theorem charset_w2 : ¬CharsetLaw fun p => ofE (.ok (.bool (lower p.1 == otherName p.2))) := law_no _ (cs "utf-8", .inl (cs "UTF-8")) (by decide)
theorem charset_w3 : ¬CharsetLaw fun p => ofE (.ok (.bool ((lower p.1).isPrefixOf (lower (otherName p.2))))) := law_no _ (cs "utf-8", .inl (cs "utf-8-sig")) (by decide)
end PyLean.CoreLibs.ValMod.Sm
