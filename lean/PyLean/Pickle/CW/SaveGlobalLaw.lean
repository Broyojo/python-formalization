import PyLean.Pickle.CW.SaveGlobal

/-! The laws of `save_global` and of the functions that find a module and a name. -/

namespace PyLean.Pickle.CW
open PyLean
variable {ω : Type}

/-! ### Dotted names -/
/-- The parts of a name between the dots, also the empty ones -/
def Split (t : Txt) (l : List Txt) : Prop := l ≠ [] ∧ (∀ p ∈ l, 0x2e ∉ p) ∧ List.intercalate [0x2e] l = t
def SplitLaw (f : Txt → List Txt) : Prop := ∀ t, Split t (f t)
/-- The body is one call of `'.'.join`. -/
def JoinLaw (f : List Txt → Txt) : Prop := ∀ l, f l = List.intercalate [0x2e] l
/-- `__x`, with three characters at least and without two underscores at the end -/
def Private (n : Txt) : Prop := 3 ≤ n.length ∧ (n[0]? = some 0x5f ∧ n[1]? = some 0x5f) ∧ ¬(n.reverse[0]? = some 0x5f ∧ n.reverse[1]? = some 0x5f)
/-- `c` is what the compiler makes of the name `b` in the class `a`: `_`, the class without the underscores before it, and `b`. A class of underscores only changes nothing. -/
def Mangles (a b c : Txt) : Prop := (¬Private b → c = b) ∧
  (Private b → ∀ u p, a = u ++ p → (∀ x ∈ u, x = 0x5f) → p.head? ≠ some 0x5f → (p = [] → c = b) ∧ (p ≠ [] → c = [0x5f] ++ p ++ b))
/-- Each part but the first is mangled with the one before it, as that was at the start. -/
def Mangled (l m : List Txt) : Prop := m.length = l.length ∧ (∀ a, l[0]? = some a → m[0]? = some a) ∧ ∀ i a b, l[i]? = some a → l[i + 1]? = some b → ∃ c, m[i + 1]? = some c ∧ Mangles a b c
def MangleLaw (f : List Txt → Bool × List Txt) : Prop := ∀ l, Mangled l (f l).2 ∧ ((f l).1 = true ↔ (f l).2 ≠ l)
abbrev Out (ω α : Type) := Except Exc α × Pub × ω
/-- `q` is asked; an exception is the outcome, an answer goes on. -/
def AskQ {α β : Type} (q : Q ω α) (k : α → Pub → ω → Out ω β → Prop) (p : Pub) (s : ω) (z : Out ω β) : Prop :=
  (∀ e p1 s1, q p s = (.error e, p1, s1) → z = (.error e, p1, s1)) ∧ ∀ a p1 s1, q p s = (.ok a, p1, s1) → k a p1 s1 z
abbrev CheckPath := ∀ {ω : Type}, GParts ω → Nat → List Txt → Q ω Unit
/-- With a part `<locals>` the repr of the object is made: its exception is the outcome, or else a PicklingError with it. Without one nothing runs. -/
def CheckPathLaw (f : CheckPath) : Prop := ∀ (ω : Type) (P : GParts ω) o path p s,
  (txt "<locals>" ∈ path → AskQ (P.repr o) (fun r p1 s1 z => z = (.error (.py (.named "PicklingError" ("Can't pickle local object " ++ r))), p1, s1)) p s (f P o path p s)) ∧ (txt "<locals>" ∉ path → f P o path p s = (.ok (), p, s))
abbrev DottedPath := ∀ {ω : Type}, GParts ω → Nat → Except Exc (List Txt)
/-- `name.split('.')`. A name that is no str raises, with the whole name of its type. -/
def DottedPathLaw (f : DottedPath) : Prop := ∀ (ω : Type) (P : GParts ω) n,
  (P.text n = none → f P n = .error (.py (.typeError ("must be str, not " ++ P.fullName n)))) ∧ ∀ t, P.text n = some t → ∃ l, f P n = .ok l ∧ Split t l

/-! ### Modules -/
/-- Each name is looked up in what the one before it gave; an exception is the end. -/
def Strict (P : GParts ω) (g : Nat → List Txt → Q ω Nat) : Prop := ∀ o, g o [] = (fun p s => (.ok o, p, s)) ∧ ∀ l n, g o (l ++ [n]) = (g o l).bind fun x => P.attr x n
/-- So here, but after an AttributeError there is nothing, and no more is looked up. -/
def Soft (P : GParts ω) (g : Nat → List Txt → Q ω (Option Nat)) : Prop := ∀ o, g o [] = (fun p s => (.ok (some o), p, s)) ∧
  ∀ l n, g o (l ++ [n]) = (g o l).bind fun x => match x with | none => fun p s => (.ok none, p, s) | some x => P.opt x n
abbrev GetPath := ∀ {ω : Type}, GParts ω → Nat → List Txt → Q ω Nat
abbrev GetPathOpt := ∀ {ω : Type}, GParts ω → Nat → List Txt → Q ω (Option Nat)
/-- `getattribute` with and without `raises` -/
def GetPathLaw (f : GetPath) (g : GetPathOpt) : Prop := ∀ (ω : Type) (P : GParts ω), Strict P (f P) ∧ Soft P (g P)
/-- None, `__main__` and `__mp_main__` are passed over without a look. In every other module the name has to be the object itself. -/
def IsCheck (P : GParts ω) (name module o : Nat) (path : List Txt) (q : Q ω Bool) : Prop :=
  (module = P.noneObj ∨ P.text name = some (txt "__main__") ∨ P.text name = some (txt "__mp_main__") → q = fun p s => (.ok false, p, s)) ∧
  (module ≠ P.noneObj → P.text name ≠ some (txt "__main__") → P.text name ≠ some (txt "__mp_main__") → ∀ g, Soft P g → ∀ p s,
    (∀ e p1 s1, g module path p s = (.error e, p1, s1) → q p s = (.error e, p1, s1)) ∧ (∀ x p1 s1, g module path p s = (.ok x, p1, s1) → q p s = (.ok (decide (x = some o)), p1, s1)))
abbrev CheckMod := ∀ {ω : Type}, GParts ω → Nat → Nat → Nat → List Txt → Q ω Bool
def CheckModuleLaw (f : CheckMod) : Prop := ∀ (ω : Type) (P : GParts ω) name module o path, IsCheck P name module o path (f P name module o path)
/-- After `n` modules, none of which has the object -/
inductive Passed {σ : Type} (nxt : σ → Q ω (Option ((Nat × Nat) × σ))) (chk : Nat × Nat → Q ω Bool) (i : σ) (p : Pub) (s : ω) : Nat → σ → Pub → ω → Prop
  | start : Passed nxt chk i p s 0 i p s
  | step {n j p1 s1 x k p2 s2 p3 s3} : Passed nxt chk i p s n j p1 s1 → nxt j p1 s1 = (.ok (some (x, k)), p2, s2) → chk x p2 s2 = (.ok false, p3, s3) → Passed nxt chk i p s (n + 1) k p3 s3
/-- The module `m` is imported, and the name has to be the object there. The messages have `repr()` of the object and `str()` of the import error, or of the module's name and the name, made in this order; if one raises, its exception is the outcome. -/
def Import (P : GParts ω) (o name : Nat) (path : List Txt) (m : Nat) (p : Pub) (s : ω) (z : Out ω Nat) : Prop :=
  (∀ e p1 s1, P.imp m p s = (.error e, p1, s1) → (P.isImportErr e = false → z = (.error e, p1, s1)) ∧ (P.isImportErr e = true → AskQ (P.repr o) (fun r => AskQ (P.showExc e) fun t p s z => z = (.error (.py (.named "PicklingError" ("Can't pickle " ++ r ++ ": " ++ t))), p, s)) p1 s1 z)) ∧
  ∀ module p1 s1, P.imp m p s = (.ok module, p1, s1) → ∀ g, Strict P g →
    (∀ e p2 s2, g module path p1 s1 = (.error e, p2, s2) → (P.isAttrErr e = false → z = (.error e, p2, s2)) ∧
      (P.isAttrErr e = true → AskQ (P.repr o) (fun r => AskQ (P.show' m) fun a => AskQ (P.show' name) fun b p s z => z = (.error (.py (.named "PicklingError" ("Can't pickle " ++ r ++ ": it's not found as " ++ a ++ "." ++ b))), p, s)) p2 s2 z)) ∧
    ∀ x p2 s2, g module path p1 s1 = (.ok x, p2, s2) → (x = o → z = (.ok m, p2, s2)) ∧ (x ≠ o → AskQ (P.repr o) (fun r => AskQ (P.show' m) fun a => AskQ (P.show' name) fun b p s z => z = (.error (.py (.named "PicklingError" ("Can't pickle " ++ r ++ ": it's not the same object as " ++ a ++ "." ++ b))), p, s)) p2 s2 z)
/-- The name of the first module that has the object; it is not imported. If there is none, `__main__` is, and has to have it. -/
def First {σ : Type} (P : GParts ω) (most o name : Nat) (path : List Txt) (nxt : σ → Q ω (Option ((Nat × Nat) × σ))) (i : σ) (p : Pub) (s : ω) (z : Out ω Nat) : Prop :=
  ∀ chk : Nat × Nat → Q ω Bool, (∀ x, IsCheck P x.1 x.2 o path (chk x)) → ∀ n j p1 s1, Passed nxt chk i p s n j p1 s1 → n < most →
    AskQ (nxt j) (fun r p2 s2 z => (r = none → ∀ x s3, P.str (txt "__main__") s2 = (x, s3) → Import P o name path x p2 s3 z) ∧
      ∀ x k, r = some (x, k) → AskQ (chk x) (fun b p3 s3 z => b = true → z = (.ok x.1, p3, s3)) p2 s2 z) p1 s1 z
abbrev WhichF := ∀ {ω : Type}, GParts ω → Nat → Nat → Nat → List Txt → Q ω Nat
/-- `__module__` of the object, or if there is none, or it is None, the first module of `sys.modules` in which the object is found by its name: over the dict as it is at each step, or, if it is no exact dict, over its iterator with one `modules[name]` each. The module that `__module__` names is imported, and the name has to be the object there. The search counts the modules it looks at; `most` is a bound of the model. -/
def WhichLaw (f : WhichF) : Prop := ∀ (ω : Type) (P : GParts ω) most o name path p s,
  (txt "<locals>" ∈ path → AskQ (P.repr o) (fun r p1 s1 z => z = (.error (.py (.named "PicklingError" ("Can't pickle local object " ++ r))), p1, s1)) p s (f P most o name path p s)) ∧
  (txt "<locals>" ∉ path → AskQ (P.opt o (txt "__module__")) (fun m p1 s1 z =>
    (∀ x, m = some x → x ≠ P.noneObj → Import P o name path x p1 s1 z) ∧
    (m = none ∨ m = some P.noneObj → AskQ P.sysModules (fun d p2 s2 z =>
      (P.isDict d = true → First P most o name path (fun i p s => (.ok (nextEntry (P.entries d s) i), p, s)) 0 p2 s2 z) ∧
      (P.isDict d = false → AskQ (P.iter d) (fun it p3 s3 z => First P most o name path
        (fun (_ : Unit) => (P.next it).bind fun n => match n with | none => fun p s => (.ok none, p, s) | some n => (P.getItem d n).bind fun m p s => (.ok (some ((n, m), ())), p, s)) () p3 s3 z) p2 s2 z)) p1 s1 z)) p s (f P most o name path p s))
abbrev FixF := ∀ {ω : Type}, GParts ω → Nat → Nat → Q ω (Nat × Nat)
/-- The pair of module and name is looked for first; if it is there, that is all. Else the module alone is. Values of other types raise; the names of types are cut after 200 bytes. -/
def FixImportsLaw (f : FixF) : Prop := ∀ (ω : Type) (P : GParts ω) m n p s, AskQ (P.names m n) (fun r p1 s1 z =>
  (∀ x, r = some x → (P.pair x = none → z = (.error (.py (.named "RuntimeError" ("_compat_pickle.REVERSE_NAME_MAPPING values should be 2-tuples, not " ++ cut 200 (P.typeName x)))), p1, s1)) ∧
    ∀ a b, P.pair x = some (a, b) → (P.text a = none ∨ P.text b = none → z = (.error (.py (.named "RuntimeError" ("_compat_pickle.REVERSE_NAME_MAPPING values should be pairs of str, not (" ++ cut 200 (P.typeName a) ++ ", " ++ cut 200 (P.typeName b) ++ ")"))), p1, s1)) ∧
      (P.text a ≠ none → P.text b ≠ none → z = (.ok (a, b), p1, s1))) ∧
  (r = none → AskQ (P.imports m) (fun r p2 s2 z =>
    (r = none → z = (.ok (m, n), p2, s2)) ∧ ∀ x, r = some x → (P.text x = none → z = (.error (.py (.named "RuntimeError" ("_compat_pickle.REVERSE_IMPORT_MAPPING values should be strings, not " ++ cut 200 (P.typeName x)))), p2, s2)) ∧
      (P.text x ≠ none → z = (.ok (x, n), p2, s2))) p1 s1 z)) p s (f P m n p s)

/-! ### `save_global` -/
/-- A name as a line: UTF-8 in protocol 3, ASCII below. One that has no such code raises, with the repr of the name, or, if that raises, with its exception. -/
def IsLine (P : GParts ω) (what : String) (f : Nat → Step ω) : Prop := ∀ x w s,
  (P.text x = none → f x w s = (.error (.py (.typeError "bad argument type for built-in operation")), w, s)) ∧
  ∀ t, P.text x = some t → ∀ ok, (ok ↔ ∀ c ∈ t, if w.proto = 3 then ¬(0xd800 ≤ c ∧ c ≤ 0xdfff) else c < 128) →
    (¬ok → Asks (P.repr x) (fun r w1 s1 z => z = (.error (.py (.named "PicklingError" ("can't pickle " ++ what ++ " identifier " ++ r ++ " using pickle protocol " ++ toString w.proto))), w1, s1)) w s (f x w s)) ∧
    (ok → (w.proto = 3 → f x w s = seq [put (String.ofList (t.map Char.ofNat)).toUTF8.toList, put [0x0a]] w s) ∧ (w.proto ≠ 3 → f x w s = seq [put (t.map Nat.toUInt8), put [0x0a]] w s))
/-- Module and name, each a line. Below protocol 3 with `fix_imports` they are the names of Python 2. -/
def Lines (P : GParts ω) (m n : Nat) (w : W) (s : ω) (z : R ω) : Prop := ∀ f g, IsLine P "module" f → IsLine P "global" g →
  (w.proto < 3 → w.fix = true → Asks (P.fixImports m n) (fun e w s z => z = seq [f e.1, g e.2] w s) w s z) ∧ (3 ≤ w.proto ∨ w.fix = false → z = seq [f m, g n] w s)
/-- Protocol 4: STACK_GLOBAL behind the two strings. Below: GLOBAL with the first part of the name; for each other part `getattr` goes before it, and the part with TUPLE2 (in protocol 0 and 1 MARK and TUPLE) and REDUCE behind it. The object goes to the memo. -/
def Gen (P : GParts ω) (o m n : Nat) (path : List Txt) (w : W) (s : ω) (z : R ω) : Prop :=
  (4 ≤ w.proto → z = seq [P.save m, P.save n, put [0x93], P.memoPut o] w s) ∧
  (w.proto < 4 → ∀ lines : Step ω, (∀ w s, (path.length = 1 → Lines P m n w s (lines w s)) ∧ (∀ a b l, path = a :: b :: l → ∀ x s1, P.str a s = (x, s1) → Lines P m x w s1 (lines w s))) →
    ∀ attr : Txt → Step ω, (∀ t v s x s1, P.str t s = (x, s1) → attr t v s = seq [P.save x, put [if w.proto < 2 then 0x74 else 0x86], put [0x52]] v s1) →
      z = seq (((List.replicate (path.length - 1) [P.save P.getattrObj, fun v s => if v.proto < 2 then put [0x28] v s else (.ok (), v, s)]).flatten) ++ [put [0x63], lines] ++ path.tail.map attr ++ [P.memoPut o]) w s)
abbrev SaveGlobal := ∀ {ω : Type}, GParts ω → Nat → Option Nat → Step ω
/-- An extension code: EXT1, EXT2 or EXT4 by its size, without a memo -/
def ExtCode (r : Except Exc Int) (w : W) (s : ω) (z : R ω) : Prop := (∀ e, r = .error e → z = (.error e, w, s)) ∧
  ∀ c, r = .ok c → (c ≤ 0 ∨ 2 ^ 31 ≤ c → z = (.error (.py (.named "RuntimeError" ("extension code " ++ toString c ++ " is out of range"))), w, s)) ∧
    ∀ n : Nat, c = n → 1 ≤ n → n < 2 ^ 31 → (n < 256 → z = put [0x82, n.toUInt8] w s) ∧ (256 ≤ n → n < 65536 → z = put ([0x83] ++ leBytes n 2) w s) ∧ (65536 ≤ n → z = put ([0x84] ++ leBytes n 4) w s)
def Named (P : GParts ω) (o n : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  (P.text n = none → z = (.error (.py (.typeError ("must be str, not " ++ P.fullName n))), w, s)) ∧
  ∀ t, P.text n = some t → ∀ l path, Split t l → Mangled l path → ∀ g s1, (path = l → (g, s1) = (n, s)) → (path ≠ l → P.str (List.intercalate [0x2e] path) s = (g, s1)) →
    Asks (P.which o g path) (fun m w1 s2 z => (w1.proto < 2 → Gen P o m g path w1 s2 z) ∧
      (2 ≤ w1.proto → Asks (P.ext m g) (fun c w2 s3 z => (c = none → Gen P o m g path w2 s3 z) ∧ ∀ r, c = some r → ExtCode r w2 s3 z) w1 s2 z)) w s1 z
/-- The name that is given, or `__qualname__`, or `__name__`; it is mangled, the module is found, and from protocol 2 on a registered code goes in place of the names. -/
def SaveGlobalLaw (f : SaveGlobal) : Prop := ∀ (ω : Type) (P : GParts ω) o name w s,
  (∀ n, name = some n → Named P o n w s (f P o name w s)) ∧
  (name = none → Asks (P.opt o (txt "__qualname__")) (fun r w1 s1 z => (∀ n, r = some n → Named P o n w1 s1 z) ∧ (r = none → Asks (P.attr o (txt "__name__")) (Named P o) w1 s1 z)) w s (f P o name w s))

/-! ### The proofs -/
theorem inter_cons (a b : Txt) (l) : List.intercalate [0x2e] (a :: b :: l) = a ++ 0x2e :: List.intercalate [0x2e] (b :: l) := by simp [List.intercalate, List.intersperse]
theorem splitPath_ne (t) : splitPath t ≠ [] := by
  cases t with
  | nil => simp [splitPath]
  | cons c t => simp only [splitPath]; split; · simp
                split <;> simp
theorem split_law : SplitLaw splitPath := by
  intro t
  refine ⟨splitPath_ne t, ?_, ?_⟩
  · induction t with
    | nil => simp [splitPath]
    | cons c t ih =>
      simp only [splitPath]
      split
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact ih p hp
      · next hc =>
        split
        · intro p hp; simp at hp; subst hp; simp; omega
        · next a l e =>
          rw [e] at ih
          intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · intro h; rcases List.mem_cons.1 h with h | h
            · exact hc h.symm
            · exact ih a (by simp) h
          · exact ih p (by simp [hp])
  · induction t with
    | nil => rfl
    | cons c t ih =>
      simp only [splitPath]
      split
      · next hc =>
        cases e : splitPath t with
        | nil => exact absurd e (splitPath_ne t)
        | cons a l => rw [e] at ih; rw [inter_cons, ih, hc]; rfl
      · cases e : splitPath t with
        | nil => exact absurd e (splitPath_ne t)
        | cons a l =>
          rw [e] at ih
          cases l with
          | nil => simp only [List.intercalate, List.intersperse, List.flatten] at ih ⊢; simp at ih ⊢; exact ih
          | cons b l => rw [inter_cons] at ih; dsimp only; rw [inter_cons, ← ih]; rfl
theorem join_law : JoinLaw joinPath := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => simp [joinPath, List.intercalate, List.intersperse]
    | cons b l => rw [inter_cons, ← ih]; rfl
theorem split_unique {t : Txt} {l m : List Txt} (h : Split t l) (h' : Split t m) : l = m := by
  have key : ∀ (l m : List Txt), l ≠ [] → m ≠ [] → (∀ p ∈ l, 0x2e ∉ p) → (∀ p ∈ m, 0x2e ∉ p) → List.intercalate [0x2e] l = List.intercalate [0x2e] m → l = m := by
    have pre : ∀ (a b x y : Txt), 0x2e ∉ a → 0x2e ∉ b → a ++ 0x2e :: x = b ++ 0x2e :: y → a = b ∧ x = y := by
      intro a; induction a with
      | nil => intro b x y _ hb h; cases b with
        | nil => simpa using h
        | cons c b => simp at h; exact absurd h.1 (by intro e; exact hb (by simp [← e]))
      | cons d a ih => intro b x y ha hb h; cases b with
        | nil => simp at h; exact absurd h.1 (by intro e; exact ha (by simp [e]))
        | cons c b => simp at h ha hb; have := ih b x y ha.2 hb.2 h.2; simp [h.1, this]
    have one : ∀ (a : Txt), List.intercalate [0x2e] [a] = a := by intro a; simp [List.intercalate, List.intersperse]
    intro l; induction l with
    | nil => intro m h; exact absurd rfl h
    | cons a l ih => intro m _ hm pa pb h; cases m with
      | nil => exact absurd rfl hm
      | cons b m =>
        have na := pa a (by simp); have nb := pb b (by simp)
        cases l with
        | nil => cases m with
          | nil => rw [one, one] at h; rw [h]
          | cons c m => rw [one, inter_cons] at h; exact absurd (by rw [h]; simp) na
        | cons d l => cases m with
          | nil => rw [one, inter_cons] at h; exact absurd (by rw [← h]; simp) nb
          | cons c m =>
            rw [inter_cons, inter_cons] at h
            have q := pre _ _ _ _ na nb h
            rw [q.1, ih (c :: m) (by simp) (by simp) (fun p hp => pa p (by simp [hp])) (fun p hp => pb p (by simp [hp])) q.2]
  exact key l m h.1 h'.1 h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)
theorem private_iff (b : Txt) : (b.length < 3 ∨ b.take 2 ≠ [0x5f, 0x5f] ∨ b.reverse.take 2 = [0x5f, 0x5f]) ↔ ¬Private b := by
  have t2 : ∀ l : Txt, l.take 2 = [0x5f, 0x5f] ↔ l[0]? = some 0x5f ∧ l[1]? = some 0x5f := by
    intro l; match l with
    | [] => simp
    | [a] => simp
    | a :: b :: l => simp
  unfold Private
  rw [← t2, ← t2]
  by_cases x : b.length < 3
  · simp [x]; omega
  · have : 3 ≤ b.length := by omega
    simp only [x, this, false_or, true_and, not_and, Classical.not_not, ne_eq]
    exact ⟨fun h a => h.elim (fun h => absurd a h) id, fun h => if a : List.take 2 b = [95, 95] then .inr (h a) else .inl a⟩
theorem mangleOne_ok (a b) : Mangles a b (mangleOne a b) := by
  constructor
  · intro h; unfold mangleOne; rw [if_pos ((private_iff b).2 h)]
  · intro h u p e hu hp
    unfold mangleOne; rw [if_neg (fun x => (private_iff b).1 x h)]
    have : a.dropWhile (· = 0x5f) = p := by
      subst e
      induction u with
      | nil => cases p with
        | nil => rfl
        | cons c p => simp at hp; simp [hp]
      | cons c u ih => have := hu c (by simp); subst this; simp; simpa using ih (fun x hx => hu x (by simp [hx]))
    rw [this]
    exact ⟨fun e => by subst e; rfl, fun e => by cases p with | nil => exact absurd rfl e | cons c p => rfl⟩
theorem tw_all (a : Txt) : ∀ y ∈ a.takeWhile (· = 0x5f), y = 0x5f := by
  induction a with
  | nil => simp
  | cons c a ih =>
    intro y hy; rw [List.takeWhile_cons] at hy
    split at hy
    · next h => rcases List.mem_cons.1 hy with rfl | hy
                · simpa using h
                · exact ih y hy
    · simp at hy
theorem mangles_unique {a b c d} (h : Mangles a b c) (h' : Mangles a b d) : c = d := by
  by_cases x : Private b
  · have q := h.2 x (a.takeWhile (· = 0x5f)) (a.dropWhile (· = 0x5f)) (List.takeWhile_append_dropWhile).symm (tw_all a) (by
      cases e : a.dropWhile (· = 0x5f) with
      | nil => simp
      | cons c l => have := List.head?_dropWhile_not (fun x => decide (x = 0x5f)) a; rw [e] at this; simpa using this)
    have q' := h'.2 x (a.takeWhile (· = 0x5f)) (a.dropWhile (· = 0x5f)) (List.takeWhile_append_dropWhile).symm (tw_all a) (by
      cases e : a.dropWhile (· = 0x5f) with
      | nil => simp
      | cons c l => have := List.head?_dropWhile_not (fun x => decide (x = 0x5f)) a; rw [e] at this; simpa using this)
    by_cases y : a.dropWhile (· = 0x5f) = []
    · rw [q.1 y, q'.1 y]
    · rw [q.2 y, q'.2 y]
  · rw [h.1 x, h'.1 x]
theorem manglePath_head (a l) : ∃ m, (manglePath (a :: l)).2 = a :: m := by cases l <;> simp [manglePath]
theorem mangle_law : MangleLaw manglePath := by
  intro l
  induction l with
  | nil => exact ⟨⟨rfl, by simp, by simp⟩, by simp [manglePath]⟩
  | cons a l ih => cases l with
    | nil => exact ⟨⟨rfl, by simp [manglePath], by simp⟩, by simp [manglePath]⟩
    | cons b l =>
      obtain ⟨m, hm⟩ := manglePath_head b l
      have e : manglePath (a :: b :: l) = ((manglePath (b :: l)).1 || mangleOne a b != b, a :: mangleOne a b :: m) := by simp [manglePath, hm]
      rw [e]
      obtain ⟨⟨i1, i2, i3⟩, i4⟩ := ih
      rw [hm] at i1 i3 i4
      refine ⟨⟨by simpa using i1, by simp, ?_⟩, ?_⟩
      · intro i x y hx hy
        cases i with
        | zero => simp at hx hy; subst hx; subst hy; exact ⟨_, rfl, mangleOne_ok ..⟩
        | succ i => obtain ⟨c, c1, c2⟩ := i3 i x y (by simpa using hx) (by simpa using hy); exact ⟨c, by simpa using c1, c2⟩
      · simp at i4 ⊢; rw [i4]
        constructor
        · rintro (h | h) q r
          · exact h r
          · exact h q
        · intro h; by_cases q : mangleOne a b = b
          · exact .inl (h q)
          · exact .inr q
theorem mangled_unique {l m n : List Txt} (h : Mangled l m) (h' : Mangled l n) : m = n := by
  apply List.ext_getElem?
  intro i
  cases i with
  | zero => cases l with
    | nil => have a := h.1; have b := h'.1; simp at a b; simp [a, b]
    | cons a l => rw [h.2.1 a rfl, h'.2.1 a rfl]
  | succ i =>
    by_cases hi : i + 1 < l.length
    · obtain ⟨c, c1, c2⟩ := h.2.2 i l[i] l[i + 1] (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)
      obtain ⟨d, d1, d2⟩ := h'.2.2 i l[i] l[i + 1] (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)
      rw [c1, d1, mangles_unique c2 d2]
    · rw [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by rw [h'.1]; omega)]
theorem bind_pure {α : Type} (q : Q ω α) : (q.bind fun x => Q.pure x) = q := by
  funext p s; unfold Q.bind Q.pure; rcases q p s with ⟨_ | _, p, s⟩ <;> rfl
theorem bind_assoc {α β γ : Type} (q : Q ω α) (f : α → Q ω β) (g : β → Q ω γ) : (q.bind f).bind g = q.bind fun x => (f x).bind g := by
  funext p s; unfold Q.bind; rcases q p s with ⟨_ | _, p, s⟩ <;> rfl
theorem dottedPath_law : DottedPathLaw @dottedPath := fun _ _ _ => ⟨fun h => by unfold dottedPath; rw [h], fun t h => ⟨_, by unfold dottedPath; rw [h], split_law t⟩⟩
theorem bind_ask {α β : Type} {q : Q ω α} {f : α → Q ω β} {k : α → Pub → ω → Out ω β → Prop} (h : ∀ a p s, k a p s (f a p s)) (p s) : AskQ q k p s ((q.bind f) p s) :=
  ⟨fun e p1 s1 a => by simp only [Q.bind, a], fun v p1 s1 a => by simp only [Q.bind, a]; exact h _ _ _⟩
theorem checkPath_law : CheckPathLaw @checkPath := by
  intro ω P o path p s
  refine ⟨fun h => ?_, fun h => by unfold checkPath; rw [if_neg h]; rfl⟩
  unfold checkPath; rw [if_pos h, Q.pickling, bind_assoc]
  refine bind_ask (fun _ _ _ => ?_) p s; rfl

theorem getPath_law : GetPathLaw @getPath @getPathOpt := by
  refine fun ω P => ⟨fun o => ⟨rfl, fun l n => ?_⟩, fun o => ⟨rfl, fun l n => ?_⟩⟩
  · induction l generalizing o with
    | nil => show (P.attr o n).bind (fun x => Q.pure x) = _; rw [bind_pure]; rfl
    | cons a l ih => show (P.attr o a).bind _ = ((P.attr o a).bind _).bind _; rw [bind_assoc]; congr 1; funext x; exact ih x
  · induction l generalizing o with
    | nil =>
      show (P.opt o n).bind (fun x => match x with | none => Q.pure none | some x => Q.pure (some x)) = _
      have : (fun x : Option Nat => match x with | none => (Q.pure none : Q ω (Option Nat)) | some x => Q.pure (some x)) = fun x => Q.pure x := by funext x; cases x <;> rfl
      rw [this, bind_pure]; rfl
    | cons a l ih =>
      show (P.opt o a).bind _ = ((P.opt o a).bind _).bind _
      rw [bind_assoc]; congr 1; funext x
      cases x with
      | none => rfl
      | some x => exact ih x
theorem strict_unique {P : GParts ω} {g} (h : Strict P g) : g = getPath P := by
  funext o l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact (h o).1
  | cons n l ih => rw [List.reverse_cons, (h o).2, ih, ((getPath_law ω P).1 o).2]
theorem soft_unique {P : GParts ω} {g} (h : Soft P g) : g = getPathOpt P := by
  funext o l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact (h o).1
  | cons n l ih => rw [List.reverse_cons, (h o).2, ih, ((getPath_law ω P).2 o).2]
theorem checkModule_law : CheckModuleLaw @checkModule := by
  intro ω P name module o path
  constructor
  · intro h; unfold checkModule
    by_cases a : module = P.noneObj
    · rw [if_pos a]; rfl
    by_cases b : P.text name = some (txt "__main__")
    · rw [if_neg a, if_pos b]; rfl
    by_cases c : P.text name = some (txt "__mp_main__")
    · rw [if_neg a, if_neg b, if_pos c]; rfl
    · exact absurd h (by simp [a, b, c])
  · intro a b c g hg p s
    rw [soft_unique hg]; unfold checkModule; rw [if_neg a, if_neg b, if_neg c]
    refine ⟨fun e p1 s1 h => by simp only [Q.bind, h], fun x p1 s1 h => by simp only [Q.bind, h]; rfl⟩
theorem isCheck_unique {P : GParts ω} {name module o path q} (h : IsCheck P name module o path q) : q = checkModule P name module o path := by
  have h' := checkModule_law ω P name module o path
  by_cases a : module = P.noneObj ∨ P.text name = some (txt "__main__") ∨ P.text name = some (txt "__mp_main__")
  · rw [h.1 a, h'.1 a]
  · simp only [not_or] at a
    funext p s
    have x := h.2 a.1 a.2.1 a.2.2 _ (getPath_law ω P).2 p s
    have y := h'.2 a.1 a.2.1 a.2.2 _ (getPath_law ω P).2 p s
    rcases e : getPathOpt P module path p s with ⟨_ | _, p1, s1⟩
    · rw [x.1 _ _ _ e, y.1 _ _ _ e]
    · rw [x.2 _ _ _ e, y.2 _ _ _ e]
def imports' (P : GParts ω) (o name : Nat) (path : List Txt) (m : Nat) : Q ω Nat := fun p s => match P.imp m p s with
  | (.error e, p, s) => if P.isImportErr e then Q.pickling ((P.repr o).bind fun r => (P.showExc e).bind fun t => .pure ("Can't pickle " ++ r ++ ": " ++ t)) p s else (.error e, p, s)
  | (.ok module, p, s) => match getPath P module path p s with
    | (.error e, p, s) => if P.isAttrErr e then Q.pickling ((P.repr o).bind fun r => (P.show' m).bind fun a => (P.show' name).bind fun b => .pure ("Can't pickle " ++ r ++ ": it's not found as " ++ a ++ "." ++ b)) p s else (.error e, p, s)
    | (.ok x, p, s) => if x ≠ o then Q.pickling ((P.repr o).bind fun r => (P.show' m).bind fun a => (P.show' name).bind fun b => .pure ("Can't pickle " ++ r ++ ": it's not the same object as " ++ a ++ "." ++ b)) p s else (.ok m, p, s)
theorem import_text (P : GParts ω) (o m name : Nat) (what : String) (p s) : AskQ (P.repr o) (fun r => AskQ (P.show' m) fun a => AskQ (P.show' name) fun b p s z => z = (.error (.py (.named "PicklingError" ("Can't pickle " ++ r ++ what ++ a ++ "." ++ b))), p, s)) p s
    ((Q.pickling ((P.repr o).bind fun r => (P.show' m).bind fun a => (P.show' name).bind fun b => .pure ("Can't pickle " ++ r ++ what ++ a ++ "." ++ b)) : Q ω Nat) p s) := by
  rw [Q.pickling, bind_assoc]
  refine bind_ask (fun r p s => ?_) p s
  rw [bind_assoc]
  refine bind_ask (fun a p s => ?_) p s
  rw [bind_assoc]
  refine bind_ask (fun b p s => ?_) p s; rfl
theorem import_ok (P : GParts ω) (o name path m p s) : Import P o name path m p s (imports' P o name path m p s) := by
  refine ⟨fun e p1 s1 h => ⟨fun a => by simp [imports', h, a], fun a => ?_⟩, fun module p1 s1 h g hg => ?_⟩
  · simp only [imports', h, a, if_true]
    rw [Q.pickling, bind_assoc]
    refine bind_ask (fun r p s => ?_) p1 s1
    rw [bind_assoc]
    refine bind_ask (fun b p s => ?_) p s; rfl
  rw [strict_unique hg]
  refine ⟨fun e p2 s2 k => ⟨fun a => by simp [imports', h, k, a], fun a => ?_⟩, fun x p2 s2 k => ⟨fun a => by simp [imports', h, k, a], fun a => ?_⟩⟩
  · simp only [imports', h, k, a, if_true]; exact import_text P o m name ": it's not found as " p2 s2
  · simp only [imports', h, k, ne_eq, a, not_false_iff, if_true]; exact import_text P o m name ": it's not the same object as " p2 s2
theorem search_passed {σ : Type} {nxt : σ → Q ω (Option ((Nat × Nat) × σ))} {chk : Nat × Nat → Q ω Bool} {i : σ} {p s n j p1 s1} (h : Passed nxt chk i p s n j p1 s1) (f : Nat) :
    search nxt chk (f + n) i p s = search nxt chk f j p1 s1 := by
  induction h generalizing f with
  | start => rfl
  | step _ a b ih =>
    rw [show ∀ n, f + (n + 1) = (f + 1) + n by omega, ih]
    simp only [search, Q.bind, a, b]; rfl
theorem first_ok {σ : Type} (P : GParts ω) (most o name path) (nxt : σ → Q ω (Option ((Nat × Nat) × σ))) (i : σ) (p s) :
    First P most o name path nxt i p s (((search nxt (fun x => checkModule P x.1 x.2 o path) most i).bind fun r => (match r with
      | some n => (Q.pure n : Q ω Nat)
      | none => fun p s => let x := P.str (txt "__main__") s; imports' P o name path x.1 p x.2)) p s) := by
  intro chk hc n j p1 s1 h hn
  have e : chk = fun x => checkModule P x.1 x.2 o path := by funext x; exact isCheck_unique (hc x)
  subst e
  obtain ⟨f, rfl⟩ : ∃ f, most = (f + 1) + n := ⟨most - n - 1, by omega⟩
  have : ∀ k : Option Nat → Q ω Nat, ((search nxt (fun x => checkModule P x.1 x.2 o path) ((f + 1) + n) i).bind k) p s = ((search nxt (fun x => checkModule P x.1 x.2 o path) (f + 1) j).bind k) p1 s1 := by
    intro k; simp only [Q.bind, search_passed h]
  rw [this, search, bind_assoc]
  refine bind_ask (fun r p2 s2 => ⟨fun hr x s3 hx => ?_, fun x k hr => ?_⟩) p1 s1
  · subst hr
    show Import P o name path x p2 s3 (imports' P o name path (P.str (txt "__main__") s2).1 p2 (P.str (txt "__main__") s2).2)
    rw [hx]; exact import_ok ..
  · subst hr
    dsimp only
    rw [bind_assoc]
    refine bind_ask (fun b p3 s3 hb => ?_) p2 s2
    subst hb; rfl
theorem which_law : WhichLaw @whichModule := by
  intro ω P most o name path p s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold whichModule checkPath
    rw [if_pos h, Q.pickling, bind_assoc, bind_assoc]
    refine bind_ask (fun _ _ _ => ?_) p s; rfl
  unfold whichModule checkPath
  rw [if_neg h]
  refine bind_ask (fun m p1 s1 => ⟨fun x hx hn => ?_, fun hm => ?_⟩) p s
  · subst hx
    dsimp only
    rw [if_neg (by simpa using hn)]
    exact import_ok ..
  · dsimp only
    rw [if_pos hm]
    refine bind_ask (fun d p2 s2 => ⟨fun hd => ?_, fun hd => ?_⟩) p1 s1
    · rw [if_pos hd]; exact first_ok P most o name path (dictNext P d) 0 p2 s2
    · rw [if_neg (by simp [hd]), bind_assoc]
      refine bind_ask (fun it p3 s3 => ?_) p2 s2
      exact first_ok P most o name path (iterNext P d it) () p3 s3
theorem fixImports_law : FixImportsLaw @fixImports := by
  intro ω P m n p s
  refine bind_ask (fun r p1 s1 => ⟨fun x hx => ?_, fun hr => ?_⟩) p s
  · subst hx
    refine ⟨fun h => by simp only [h]; rfl, fun a b h => ⟨fun k => by simp only [h]; rw [if_pos k]; rfl, fun k k' => by simp only [h]; rw [if_neg (by simp [k, k'])]; rfl⟩⟩
  · subst hr
    refine bind_ask (fun r p2 s2 => ⟨fun hr => by subst hr; rfl, fun x hx => ?_⟩) p1 s1
    subst hx
    exact ⟨fun h => by dsimp only; rw [if_pos h]; rfl, fun h => by dsimp only; rw [if_neg h]; rfl⟩

theorem line_ok (P : GParts ω) (what) : IsLine P what (putName P what) := by
  intro x w s
  refine ⟨fun h => by simp only [putName, h], fun t h ok hok => ?_⟩
  by_cases a : w.proto = 3
  · have : (t.any fun c => decide (0xd800 ≤ c ∧ c ≤ 0xdfff)) = true ↔ ¬ok := by rw [hok]; simp [a]
    refine ⟨fun k => ?_, fun k => ⟨fun _ => ?_, fun b => absurd a b⟩⟩
    · simp only [putName, h, encodeName, if_pos a]; rw [if_pos (this.2 k)]; dsimp only; refine ask_asks (fun _ _ _ => ?_) w s; rfl
    · simp only [putName, h, encodeName, if_pos a]; rw [if_neg (fun q => this.1 q k)]
  · have : (t.any fun c => decide (128 ≤ c)) = true ↔ ¬ok := by rw [hok]; simp [a]
    refine ⟨fun k => ?_, fun k => ⟨fun b => absurd b a, fun _ => ?_⟩⟩
    · simp only [putName, h, encodeName, if_neg a]; rw [if_pos (this.2 k)]; dsimp only; refine ask_asks (fun _ _ _ => ?_) w s; rfl
    · simp only [putName, h, encodeName, if_neg a]; rw [if_neg (fun q => this.1 q k)]
theorem line_unique {P : GParts ω} {what f} (h : IsLine P what f) : f = putName P what := by
  funext x w s
  have h' := line_ok P what x w s
  cases e : P.text x with
  | none => rw [(h x w s).1 e, h'.1 e]
  | some t =>
    have a := (h x w s).2 t e _ Iff.rfl; have b := h'.2 t e _ Iff.rfl
    by_cases k : ∀ c ∈ t, if w.proto = 3 then ¬(0xd800 ≤ c ∧ c ≤ 0xdfff) else c < 128
    · by_cases q : w.proto = 3
      · rw [(a.2 k).1 q, (b.2 k).1 q]
      · rw [(a.2 k).2 q, (b.2 k).2 q]
    · have a := a.1 k; have b := b.1 k
      rcases q : P.repr x w.pub s with ⟨_ | _, p, s1⟩
      · rw [a.1 _ _ _ q, b.1 _ _ _ q]
      · rw [a.2 _ _ _ q, b.2 _ _ _ q]
theorem seq_in (l r : List (Step ω)) : seq (seq l :: r) = seq (l ++ r) := by
  funext w s; rw [seq_append]; simp only [seq]; rcases seq l w s with ⟨_ | _, w, s⟩ <;> rfl
def linesOf (P : GParts ω) (m n : Nat) : Step ω := fun w s => if w.proto < 3 ∧ w.fix then ask (P.fixImports m n) (fun e => seq [putName P "module" e.1, putName P "global" e.2]) w s else seq [putName P "module" m, putName P "global" n] w s
theorem lines_ok (P : GParts ω) (m n w s) : Lines P m n w s (linesOf P m n w s) := by
  intro f g hf hg
  rw [line_unique hf, line_unique hg]
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · unfold linesOf; rw [if_pos ⟨a, b⟩]; refine ask_asks (fun e w s => ?_) w s; rfl
  · unfold linesOf; rw [if_neg (by rintro ⟨x, y⟩; rcases a with a | a; omega; simp [a] at y)]
theorem lines_unique {P : GParts ω} {m n w s z} (h : Lines P m n w s z) : z = linesOf P m n w s := by
  have h1 := h _ _ (line_ok P "module") (line_ok P "global")
  unfold linesOf
  by_cases a : w.proto < 3 ∧ w.fix = true
  · rw [if_pos a]
    have h2 := h1.1 a.1 a.2
    unfold ask
    rcases e : P.fixImports m n w.pub s with ⟨_ | _, p, s1⟩
    · exact h2.1 _ _ _ e
    · exact h2.2 _ _ _ e
  · rw [if_neg a]; exact h1.2 (by by_cases b : 3 ≤ w.proto; exact .inl b; exact .inr (by cases c : w.fix; rfl; exact absurd ⟨by omega, c⟩ a))
theorem seq_map_in (f : Txt → List (Step ω)) (l : List Txt) : seq (l.map fun t => seq (f t)) = seq (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext w s
    rw [List.flatMap_cons, seq_append, List.map_cons]
    simp only [seq]
    rcases seq (f a) w s with ⟨_ | _, w, s⟩
    · rfl
    · exact congrArg (fun g : Step ω => g w s) ih
theorem seq_many (n : Nat) (l : List (Step ω)) : seq (many n (seq l)) = seq (List.replicate n l).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext w s
    rw [List.replicate_succ, List.flatten_cons, seq_append, many, List.replicate_succ]
    simp only [seq]
    rcases seq l w s with ⟨_ | _, w, s⟩
    · rfl
    · exact congrArg (fun g : Step ω => g w s) ih
def genOf (P : GParts ω) (o m n : Nat) (path : List Txt) : Step ω := fun w s => if 4 ≤ w.proto then seq [P.save m, P.save n, put [0x93], P.memoPut o] w s else seq [putGlobal P m n path, P.memoPut o] w s
theorem gen_ok (P : GParts ω) (o m n path) (hp : path ≠ []) (w s) : Gen P o m n path w s (genOf P o m n path w s) := by
  refine ⟨fun h => by unfold genOf; rw [if_pos h], fun h lines hl attr ha => ?_⟩
  unfold genOf; rw [if_neg (by omega)]
  have e1 : lines = fun w s => (fun x : Nat × ω => linesOf P m x.1 w x.2) (if 1 < path.length then P.str (path.headD []) s else (n, s)) := by
    funext w s
    match path, hp with
    | [a], _ => exact lines_unique ((hl w s).1 rfl)
    | a :: b :: l, _ => exact lines_unique ((hl w s).2 a b l rfl _ _ rfl)
  have e2 : attr = fun t v s => (fun x : Nat × ω => seq [P.save x.1, put [if w.proto < 2 then 0x74 else 0x86], put [0x52]] v x.2) (P.str t s) := by
    funext t v s; exact ha t v s _ _ rfl
  subst e1; subst e2
  have e3 : ∀ A B C D : List (Step ω), ∀ x y : Step ω, seq [(fun w s => seq [seq A, x, y, seq C] w s), seq D] w s = seq (A ++ [x, y] ++ C ++ D) w s := by
    intro A B C D x y
    rw [show (fun w s => seq [seq A, x, y, seq C] w s) = seq [seq A, x, y, seq C] from rfl, seq_in]
    simp only [List.cons_append, List.nil_append]
    rw [seq_in]
    rw [seq_append, show A ++ [x, y] ++ C ++ D = A ++ (x :: y :: (C ++ D)) by simp, seq_append]
    rcases seq A w s with ⟨_ | _, w, s⟩
    · rfl
    dsimp only [seq]
    rcases x w s with ⟨_ | _, w, s⟩
    · rfl
    dsimp only
    rcases y w s with ⟨_ | _, w, s⟩
    · rfl
    dsimp only
    rw [seq_append]
    rcases seq C w s with ⟨_ | _, w, s⟩
    · rfl
    dsimp only
    rcases seq D w s with ⟨_ | _, w, s⟩ <;> rfl
  have e4 := e3 (List.replicate (path.length - 1) [P.save P.getattrObj, fun v s => if v.proto < 2 then put [0x28] v s else (.ok (), v, s)]).flatten []
    (path.tail.map fun t v s => (fun x : Nat × ω => seq [P.save x.1, put [if w.proto < 2 then 0x74 else 0x86], put [0x52]] v x.2) (P.str t s)) [P.memoPut o] (put [0x63])
    (fun w s => (fun x : Nat × ω => linesOf P m x.1 w x.2) (if 1 < path.length then P.str (path.headD []) s else (n, s)))
  rw [seq_one] at e4
  refine Eq.trans (seq_first ?_) e4
  unfold putGlobal
  dsimp only
  rw [seq_many]
  rfl
theorem putExt_ok (r : Except Exc Int) (w : W) (s : ω) : ExtCode r w s (putExt r w s) := by
  refine ⟨fun e h => by subst h; rfl, fun c h => ?_⟩
  subst h
  refine ⟨fun h => by simp only [putExt]; rw [if_pos (by omega)]; rfl, fun n hn h1 h2 => ?_⟩
  subst hn
  have a : ¬((n : Int) ≤ 0 ∨ 0x7fffffff < (n : Int)) := by omega
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩ <;> simp only [putExt, if_neg a, Int.toNat_natCast]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]; rfl
  · rw [if_neg (by omega), if_neg (by omega)]; rfl
def namedOf (P : GParts ω) (o n : Nat) : Step ω := match dottedPath P n with
  | .error e => fail e
  | .ok l => fun w s =>
    let r := manglePath l
    let (n, s) := if r.1 then P.str (joinPath r.2) s else (n, s)
    ask (P.which o n r.2) (fun m =>
      let gen : Step ω := genOf P o m n r.2
      fun w s => if 2 ≤ w.proto then ask (P.ext m n) (fun c => match c with
        | none => gen
        | some c => putExt c) w s else gen w s) w s
theorem named_ok (P : GParts ω) (o n w s) : Named P o n w s (namedOf P o n w s) := by
  refine ⟨fun h => by unfold namedOf dottedPath; rw [h]; rfl, fun t h l path hl hp g s1 h1 h2 => ?_⟩
  have el := split_unique hl (split_law t); subst el
  have ep := mangled_unique hp (mangle_law _).1; subst ep
  have hc := (mangle_law (splitPath t)).2
  have hne : (manglePath (splitPath t)).2 ≠ [] := by intro e; have := hp.1; rw [e] at this; exact splitPath_ne t (List.eq_nil_of_length_eq_zero this.symm)
  have eg : (if (manglePath (splitPath t)).1 then P.str (joinPath (manglePath (splitPath t)).2) s else (n, s)) = (g, s1) := by
    by_cases a : (manglePath (splitPath t)).1 = true
    · rw [if_pos a, join_law]; exact h2 (hc.1 a)
    · rw [if_neg a]; exact (h1 (Classical.not_not.1 fun x => a (hc.2 x))).symm
  unfold namedOf dottedPath; rw [h]; dsimp only; rw [eg]
  refine ask_asks (fun m w1 s2 => ⟨fun a => ?_, fun a => ?_⟩) w s1
  · dsimp only; rw [if_neg (by omega)]; exact gen_ok _ _ _ _ _ hne _ _
  · dsimp only; rw [if_pos a]
    refine ask_asks (fun c w2 s3 => ⟨fun b => ?_, fun r b => ?_⟩) w1 s2
    · subst b; exact gen_ok _ _ _ _ _ hne _ _
    · subst b; exact putExt_ok ..
theorem saveGlobal_eq (P : GParts ω) (o name) : saveGlobal P o name = ask (nameOfObj P o name) (namedOf P o) := rfl
theorem ask_bind {α β : Type} (q : Q ω α) (f : α → Q ω β) (k : β → Step ω) : ask (q.bind f) k = ask q fun a => ask (f a) k := by
  funext w s; simp only [ask, Q.bind]; rcases q w.pub s with ⟨_ | _, p, s⟩ <;> rfl
theorem saveGlobal_law : SaveGlobalLaw @saveGlobal := by
  intro ω P o name w s
  rw [saveGlobal_eq]
  refine ⟨fun n h => by subst h; exact named_ok .., fun h => ?_⟩
  subst h
  rw [nameOfObj, ask_bind]
  refine ask_asks (fun r w1 s1 => ⟨fun n h => ?_, fun h => ?_⟩) w s
  · subst h; exact named_ok ..
  · subst h; exact ask_asks (named_ok P o) w1 s1
end PyLean.Pickle.CW
