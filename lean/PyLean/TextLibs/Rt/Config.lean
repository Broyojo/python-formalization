import PyLean.TextLibs.Rt.Send2
import PyLean.TextLibs.Rt.Norm
import PyLean.TextLibs.Lf.File

/-! Functions of Lib/logging/config.py on actual values: a dotted name to an object, and the values with a prefix -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The import system: which imports raise, the object that the import of a first name gives, and the attribute of an object by its name, or the exception, after some imports -/
structure ImpW where
  imp : T → Option V
  top : T → V
  attr : List V → V → T → Except V V
def attrM (w : ImpW) (o : V) (n : T) : Mv V := fun s => match s.heap 7 "log" with
  | some (.lst l) => (w.attr l o n, s)
  | _ => (.error (.exc "unmodelled" []), s)
theorem attrM_run (w : ImpW) (o : V) (n : T) {s : St} {l : List V} (h : s.heap 7 "log" = some (.lst l)) : attrM w o n s = (w.attr l o n, s) := by unfold attrM; rw [h]
/-- An import is written down, whether it raises or not. -/
def impM (w : ImpW) (u : T) : Mv V := fun s => (match w.imp u with | some e => .error e | none => .ok (w.top u), noted s (.str u))
@[rrun] theorem impM_run (w : ImpW) (u : T) (s : St) : impM w u s = match w.imp u with | some e => (.error e, noted s (.str u)) | none => (.ok (w.top u), noted s (.str u)) := by unfold impM; cases w.imp u <;> rfl
def popM (k : Nat) : Mv V := fun s => match s.heap k "[]" with | some (.lst (x :: l)) => (.ok x, { s with heap := s.heap.set k "[]" (.lst l) }) | _ => (.error (.exc "unmodelled" []), s)
/-- The list that `split` makes is the object 8. -/
def impT (w : ImpW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.split(_)", [.str s, .str [c]] => some do setV "[]" (.obj 8) (.lst ((splitAt c s).map .str)); return .obj 8
  | "_.pop(_)", [.obj k, .int 0] => some (popM k)
  | "__import__(_)", [.str u] => some (impM w u)
  | "_.importer(_)", [_, .str u] => some (impM w u)
  | "getattr(_, _)", [o, .str n] => some (attrM w o n)
  | _, _ => none
rtable impT
abbrev Wimp (w : ImpW) : World St V := vW (also (impT w) base) cmps
/-- `Walk w used l o names l' r`: the names `used` gave the object `o`, after the imports `l`; the other names give `r`, after the imports `l'`. Each is an attribute of the object before it; if this is not there, the dotted name up to here is imported, and then it must be there. -/
inductive Walk (w : ImpW) : List T → List V → V → List T → List V → Except V V → Prop
  | done {used l o} : Walk w used l o [] l (.ok o)
  | has {used l o n o' names l' r} : w.attr l o n = .ok o' → Walk w (used ++ [n]) l o' names l' r → Walk w used l o (n :: names) l' r
  | stops {used l o n e names} : w.attr l o n = .error e → isExcV "AttributeError" e = false → Walk w used l o (n :: names) l (.error e)
  | fails {used l o n e e' names} : w.attr l o n = .error e → isExcV "AttributeError" e = true → w.imp (joinWith 46 (used ++ [n])) = some e' → Walk w used l o (n :: names) (l ++ [.str (joinWith 46 (used ++ [n]))]) (.error e')
  | imported {used l o n e o' names l' r} : w.attr l o n = .error e → isExcV "AttributeError" e = true → w.imp (joinWith 46 (used ++ [n])) = none → w.attr (l ++ [.str (joinWith 46 (used ++ [n]))]) o n = .ok o' →
      Walk w (used ++ [n]) (l ++ [.str (joinWith 46 (used ++ [n]))]) o' names l' r → Walk w used l o (n :: names) l' r
  | lacks {used l o n e e' names} : w.attr l o n = .error e → isExcV "AttributeError" e = true → w.imp (joinWith 46 (used ++ [n])) = none → w.attr (l ++ [.str (joinWith 46 (used ++ [n]))]) o n = .error e' → Walk w used l o (n :: names) (l ++ [.str (joinWith 46 (used ++ [n]))]) (.error e')
/-- There is always such a result. -/
theorem walk_ends (w : ImpW) : ∀ (names used : List T) (l : List V) (o : V), ∃ l' r, Walk w used l o names l' r
  | [], used, l, o => ⟨_, _, .done⟩
  | n :: names, used, l, o => by
    cases h : w.attr l o n with
    | ok o' => obtain ⟨l', r, x⟩ := walk_ends w names (used ++ [n]) l o'; exact ⟨_, _, .has h x⟩
    | error e =>
      cases c : isExcV "AttributeError" e with
      | false => exact ⟨_, _, .stops h c⟩
      | true =>
        cases i : w.imp (joinWith 46 (used ++ [n])) with
        | some e' => exact ⟨_, _, .fails h c i⟩
        | none =>
          cases h' : w.attr (l ++ [.str (joinWith 46 (used ++ [n]))]) o n with
          | error e' => exact ⟨_, _, .lacks h c i h'⟩
          | ok o' => obtain ⟨l', r, x⟩ := walk_ends w names (used ++ [n]) _ o'; exact ⟨_, _, .imported h c i h' x⟩
/-- What a dotted name `first.names…` gives, and the imports -/
def Found (w : ImpW) (first : T) (names : List T) (l l' : List V) (r : Except V V) : Prop := match w.imp first with
  | some e => l' = l ++ [.str first] ∧ r = .error e
  | none => Walk w [first] (l ++ [.str first]) (w.top first) names l' r
theorem tryX_run {α : Type} (m : Mv α) (h : V → Option (Mv α)) (s : St) : tryX m h s = match m s with | (.error e, s) => (match h e with | some k => k s | none => (.error e, s)) | (.ok a, s) => (.ok a, s) := by
  unfold tryX; rcases m s with ⟨e | _, _⟩
  · dsimp only; cases h e <;> rfl
  · rfl
/-- One pass of either loop -/
def passOf (w : ImpW) (u o : V) (n : T) : Mv (V × V) := match u with
  | .str u => do
    let u := u ++ (46 :: n)
    let o ← tryX (attrM w o n) (on (Wimp w) "AttributeError" fun _ => do (do let _ ← impM w u; pure () : Mv Unit); attrM w o n)
    return (.str u, o)
  | _ => unmodelled
theorem join_snoc (c : Nat) : ∀ (a : List T) (x : T), a ≠ [] → joinWith c (a ++ [x]) = joinWith c a ++ (c :: x)
  | [y], x, _ => by simp [joinWith]
  | y :: z :: a, x, _ => by
    have := join_snoc c (z :: a) x (by simp)
    simp only [List.cons_append] at this ⊢
    simp only [joinWith, this]; simp
theorem walk_run {w : ImpW} {body : V × V → V → Mv (V × V)} (hb : ∀ u o n s, body (.str u, o) (.str n) s = passOf w (.str u) o n s) {used : List T} {l l' : List V} {o : V} {names : List T} {r : Except V V} (h : Walk w used l o names l' r) :
    ∀ (n k : Nat) (s : St), used ≠ [] → names.length < n → s.its k = names.map .str → s.heap 7 "log" = some (.lst l) →
      ∃ u s', forX (Wimp w) body (.it k) n (.str (joinWith 46 used), o) s = (match r with | .ok o => .ok (u, o) | .error e => .error e, s') ∧ s'.heap 7 "log" = some (.lst l') ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → s'.heap j a = s.heap j a := by
  induction h with
  | done => intro n k s _ hn hk hl; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact ⟨_, s, for_nil rfl hk, hl, fun _ _ _ => rfl⟩
  | @has used l o m o' names l' r h _ ih =>
    intro n k s hu hn hk hl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl' : (pop s k (names.map .str)).heap 7 "log" = some (.lst l) := hl
    obtain ⟨u, s', a, b, c⟩ := ih n k (pop s k (names.map .str)) (by simp) (by simpa using hn) (by simp [pop]) hl'
    refine ⟨u, s', ?_, b, c⟩
    rw [for_cons (W := Wimp w) rfl hk, hb, ← a, join_snoc 46 _ _ hu]
    unfold passOf; vrun [tryX_run, attrM_run w o m hl', h]
  | @stops used l o m e names h c =>
    intro n k s hu hn hk hl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl' : (pop s k (names.map .str)).heap 7 "log" = some (.lst l) := hl
    refine ⟨.none, _, ?_, hl', fun _ _ _ => rfl⟩
    rw [for_cons (W := Wimp w) rfl hk, hb]
    unfold passOf on; vrun [tryX_run, attrM_run w o m hl', h, c]
  | @fails used l o m e e' names h c i =>
    intro n k s hu hn hk hl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl' : (pop s k (names.map .str)).heap 7 "log" = some (.lst l) := hl
    rw [join_snoc 46 _ _ hu] at i ⊢
    refine ⟨.none, _, ?_, noted_log hl' _, fun j a c => noted_other _ _ j a c⟩
    rw [for_cons (W := Wimp w) rfl hk, hb]
    unfold passOf on; vrun [tryX_run, attrM_run w o m hl', h, c, i]
  | @imported used l o m e o' names l' r h c i h' _ ih =>
    intro n k s hu hn hk hl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl' : (pop s k (names.map .str)).heap 7 "log" = some (.lst l) := hl
    rw [join_snoc 46 _ _ hu] at i h' ih
    have l2 := noted_log hl' (.str (joinWith 46 used ++ (46 :: m)))
    obtain ⟨u, s', a, b, d⟩ := ih n k (noted (pop s k (names.map .str)) (.str (joinWith 46 used ++ (46 :: m)))) (by simp) (by simpa using hn) (by unfold noted; split <;> simp [pop]) l2
    refine ⟨u, s', ?_, b, fun j x y => by rw [d j x y, noted_other _ _ j x y]; rfl⟩
    rw [for_cons (W := Wimp w) rfl hk, hb, ← a]
    unfold passOf on; vrun [tryX_run, attrM_run w o m hl', h, c, i, attrM_run w o m l2, h']
  | @lacks used l o m e e' names h c i h' =>
    intro n k s hu hn hk hl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl' : (pop s k (names.map .str)).heap 7 "log" = some (.lst l) := hl
    rw [join_snoc 46 _ _ hu] at i h' ⊢
    have l2 := noted_log hl' (.str (joinWith 46 used ++ (46 :: m)))
    refine ⟨.none, _, ?_, l2, fun j a c => noted_other _ _ j a c⟩
    rw [for_cons (W := Wimp w) rfl hk, hb]
    unfold passOf on; vrun [tryX_run, attrM_run w o m hl', h, c, i, attrM_run w o m l2, h']
/-- `_resolve(name)`: with `name` as names joined by dots, the first is imported, and each other one is an attribute of the object before it; only if that is not there, the dotted name up to it is imported and it is looked for again. The result is the last object, or the exception of the first import or attribute that fails. -/
def ResolveNameLaw (f : ImpW → Nat → V → Mv V) : Prop := ∀ (w : ImpW) (s : St) (n : Nat) (first : T) (names : List T) (l l' : List V) (r : Except V V), (∀ x ∈ first :: names, 46 ∉ x) → names.length < n → s.heap 7 "log" = some (.lst l) → Found w first names l l' r →
  let x := f w n (.str (joinWith 46 (first :: names))) s
  x.1 = r ∧ x.2.heap 7 "log" = some (.lst l') ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → x.2.heap j a = s.heap j a
def ResolveNameReal : Prop := ResolveNameLaw fun w => Lf.resolveName (Wimp w)
/-- `resolve(s)`: the same, but an ImportError becomes ValueError("Cannot resolve %r: %s") of the text and of the error; an AttributeError goes on. -/
def ResolveLaw (f : ImpW → Nat → V × V → Mv V) : Prop := ∀ (w : ImpW) (s : St) (n : Nat) (self : V) (first : T) (names : List T) (l l' : List V) (r : Except V V), (∀ x ∈ first :: names, 46 ∉ x) → names.length < n → s.heap 7 "log" = some (.lst l) → Found w first names l l' r →
  let t := joinWith 46 (first :: names)
  let x := f w n (self, .str t) s
  (∀ o, r = .ok o → x.1 = .ok o) ∧ (∀ e, r = .error e → isExcV "ImportError" e = false → x.1 = .error e) ∧
  (∀ e m, r = .error e → isExcV "ImportError" e = true → strV e = some m → x.1 = .error (bad "ValueError" (cs "Cannot resolve " ++ UnicodeObj.unicodeRepr t ++ cs ": " ++ m))) ∧
  x.2.heap 7 "log" = some (.lst l') ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → x.2.heap j a = s.heap j a
def ResolveReal : Prop := ResolveLaw fun w => Lf.resolve (Wimp w)
@[rrun] theorem cs_dot1 : cs "." = [46] := rfl
/-- The heap when the first name has been taken away -/
def begin8 (s : St) (first : T) (names : List T) : St := { s with heap := (s.heap.set 8 "[]" (.lst (.str first :: names.map .str))).set 8 "[]" (.lst (names.map .str)) }
theorem begin8_log {s : St} {l : List V} (h : s.heap 7 "log" = some (.lst l)) (first : T) (names : List T) : (begin8 s first names).heap 7 "log" = some (.lst l) := by simp [begin8, Heap.set, h]
theorem begin8_list (s : St) (first : T) (names : List T) (x : V) : (noted (begin8 s first names) x).heap 8 "[]" = some (.lst (names.map .str)) := by rw [noted_other _ _ _ _ (by simp)]; simp [begin8, Heap.set]
theorem begin8_other (s : St) (first : T) (names : List T) (x : V) (j : Nat) (a : String) (h : ¬(j = 7 ∧ a = "log")) (h' : j ≠ 8) : (noted (begin8 s first names) x).heap j a = s.heap j a := by rw [noted_other _ _ j a h]; simp [begin8, Heap.set, h']
theorem resolveNameReal_proven : ResolveNameReal := by
  intro w s n first names l l' r hd hn hl hf
  dsimp only
  have sp : splitAt 46 (joinWith 46 (first :: names)) = first :: names := split_join 46 (by simp) hd
  have l1 := noted_log (begin8_log hl first names) (.str first)
  have b8 := begin8_list s first names (.str first)
  unfold Found at hf
  unfold Lf.resolveName
  cases hi : w.imp first with
  | some e =>
    rw [hi] at hf; obtain ⟨rfl, rfl⟩ := hf
    have : ∀ x : Mv V, x = x := fun _ => rfl
    vrun [popM, sp, hi, List.map_cons, over]
    exact ⟨l1, fun j a c d => begin8_other s first names _ j a c d⟩
  | none =>
    rw [hi] at hf; dsimp only at hf
    obtain ⟨u, s', a, b, c⟩ := walk_run (body := fun (x : V × V) n => do
        let used ← (Wimp w).call "_ + _" [← (Wimp w).call "_ + _" [x.1, (Wimp w).s "."], n]
        return (used, ← Lf.attrOrImport (Wimp w) (fun u => do_ (Wimp w) "__import__(_)" [u]) x.2 used n)) (by
          intro u o m s; unfold passOf Lf.attrOrImport on; vrun [tryX_run, List.append_assoc, List.singleton_append]; rfl) hf n (noted (begin8 s first names) (.str first)).top (begun (noted (begin8 s first names) (.str first)) (names.map .str)) (by simp) hn (by simp [begun]) l1
    have fin : ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → s'.heap j a = s.heap j a := fun j a x y => (c j a x).trans (begin8_other s first names _ j a x y)
    unfold begin8 at a b8
    vrun [popM, sp, hi, List.map_cons, over, joinWith] at a
    vrun [popM, sp, hi, List.map_cons, over, b8, openIt_run]
    rw [a]
    cases r <;> exact ⟨rfl, b, fin⟩
theorem resolveReal_proven : ResolveReal := by
  intro w s n self first names l l' r hd hn hl hf
  dsimp only
  have sp : splitAt 46 (joinWith 46 (first :: names)) = first :: names := split_join 46 (by simp) hd
  have l1 := noted_log (begin8_log hl first names) (.str first)
  have b8 := begin8_list s first names (.str first)
  unfold Found at hf
  -- what the inner part gives decides everything
  have key : ∀ (s' : St), s'.heap 7 "log" = some (.lst l') → (∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → s'.heap j a = s.heap j a) →
      Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s = (match (generalizing := false) r with
        | .ok o => (.ok o, s')
        | .error e => (match on (Wimp w) "ImportError" (fun e => do
            let a ← (Wimp w).repr (.str (joinWith 46 (first :: names)))
            let b ← (Wimp w).text e
            Lf.raiseFrom (Wimp w) "ValueError" ((Wimp w).str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e) e with | some k => k s' | none => (.error e, s') : Except V V × St)) →
      (∀ o, r = .ok o → (Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s).1 = .ok o) ∧ (∀ e, r = .error e → isExcV "ImportError" e = false → (Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s).1 = .error e) ∧
      (∀ e m, r = .error e → isExcV "ImportError" e = true → strV e = some m → (Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s).1 = .error (bad "ValueError" (cs "Cannot resolve " ++ UnicodeObj.unicodeRepr (joinWith 46 (first :: names)) ++ cs ": " ++ m))) ∧
      (Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s).2.heap 7 "log" = some (.lst l') ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → j ≠ 8 → (Lf.resolve (Wimp w) n (self, .str (joinWith 46 (first :: names))) s).2.heap j a = s.heap j a := by
    intro s' a b e
    rw [e]
    cases r with
    | ok o => exact ⟨fun _ h => h, fun _ h => by simp at h, fun _ _ h => by simp at h, a, b⟩
    | error x =>
      dsimp only
      cases c : isExcV "ImportError" x with
      | false =>
        have q : on (Wimp w) "ImportError" (fun e => do
            let a ← (Wimp w).repr (.str (joinWith 46 (first :: names)))
            let b ← (Wimp w).text e
            Lf.raiseFrom (Wimp w) "ValueError" ((Wimp w).str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e : V → Mv V) x = none := by unfold on; vrun [c]
        rw [q]
        exact ⟨fun _ h => (nomatch h), fun _ h _ => h, fun y m h h' => (by cases h; rw [c] at h'; cases h'), a, b⟩
      | true =>
        cases d : strV x with
        | none =>
          have q : ∃ k, on (Wimp w) "ImportError" (fun e => do
              let a ← (Wimp w).repr (.str (joinWith 46 (first :: names)))
              let b ← (Wimp w).text e
              Lf.raiseFrom (Wimp w) "ValueError" ((Wimp w).str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e : V → Mv V) x = some k ∧ (k s').2 = s' ∧ ∃ e, (k s').1 = .error e := by
            unfold on; vrun [c]; exact ⟨_, rfl, by vrun [textV, reprM, reprV, d]; rfl, by vrun [textV, reprM, reprV, d]; exact ⟨_, rfl⟩⟩
          obtain ⟨k, q, q1, y, q2⟩ := q
          rw [q]; dsimp only; rw [q1, q2]
          exact ⟨fun _ h => (nomatch h), fun y h h' => (by cases h; rw [c] at h'; cases h'), fun y m h _ h' => (by cases h; rw [d] at h'; cases h'), a, b⟩
        | some m =>
          have q : ∃ k, on (Wimp w) "ImportError" (fun e => do
              let a ← (Wimp w).repr (.str (joinWith 46 (first :: names)))
              let b ← (Wimp w).text e
              Lf.raiseFrom (Wimp w) "ValueError" ((Wimp w).str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e : V → Mv V) x = some k ∧ k s' = (.error (bad "ValueError" (cs "Cannot resolve " ++ UnicodeObj.unicodeRepr (joinWith 46 (first :: names)) ++ cs ": " ++ m)), s') := by
            unfold on; vrun [c]; exact ⟨_, rfl, by unfold Lf.raiseFrom; vrun [textV, reprM, reprV, d]; rfl⟩
          obtain ⟨k, q, q1⟩ := q
          rw [q]; dsimp only; rw [q1]
          exact ⟨fun _ h => (nomatch h), fun y h h' => (by cases h; rw [c] at h'; cases h'), fun y m' h _ h' => (by cases h; rw [d] at h'; cases h'; rfl), a, b⟩
  cases hi : w.imp first with
  | some e =>
    rw [hi] at hf; obtain ⟨rfl, rfl⟩ := hf
    refine key _ l1 (fun j a c d => begin8_other s first names _ j a c d) ?_
    unfold Lf.resolve
    vrun [popM, sp, hi, List.map_cons, over, tryX_run]
    generalize on (Wimp w) "ImportError" _ e = q
    cases q <;> rfl
  | none =>
    rw [hi] at hf; dsimp only at hf
    obtain ⟨u, s', a, b, c⟩ := walk_run (body := fun (x : V × V) frag => do
        let used ← (Wimp w).call "_ += _" [x.1, ← (Wimp w).call "_ + _" [(Wimp w).s ".", frag]]
        return (used, ← Lf.attrOrImport (Wimp w) (fun u => do_ (Wimp w) "_.importer(_)" [self, u]) x.2 used frag)) (by
          intro u o m s; unfold passOf Lf.attrOrImport on; vrun [tryX_run, List.append_assoc, List.singleton_append]; rfl) hf n (noted (begin8 s first names) (.str first)).top (begun (noted (begin8 s first names) (.str first)) (names.map .str)) (by simp) hn (by simp [begun]) l1
    refine key s' b (fun j a x y => (c j a x).trans (begin8_other s first names _ j a x y)) ?_
    unfold Lf.resolve
    unfold begin8 at a b8
    vrun [popM, sp, hi, List.map_cons, over, joinWith] at a
    vrun [popM, sp, hi, List.map_cons, over, b8, openIt_run, tryX_run]
    rw [a]
    cases r with
    | ok o => rfl
    | error e =>
      dsimp only
      generalize on (Wimp w) "ImportError" _ e = q
      cases q <;> rfl

/-! ### `BaseConfigurator.convert` -/

def isAz (c : Nat) : Bool := 97 ≤ c && c ≤ 122
/-- The text `t` is a prefix of small letters `a` to `z`, `://`, and `x`, in which there is no line feed; one may stand behind it. -/
def WithPrefix (t p x : T) : Prop := p ≠ [] ∧ (∀ c ∈ p, isAz c = true) ∧ 10 ∉ x ∧ (t = p ++ cs "://" ++ x ∨ t = p ++ cs "://" ++ x ++ [10])
/-- Without one line feed at the end -/
def noEnd (x : T) : T := if x.getLast? = some 10 then x.dropLast else x
/-- `CONVERT_PATTERN.match(t)`, the two groups -/
def prefixOf (t : T) : Option (T × T) :=
  let p := t.takeWhile isAz
  let r := t.dropWhile isAz
  let x := noEnd (r.drop 3)
  if p ≠ [] ∧ (cs "://").isPrefixOf r = true ∧ 10 ∉ x then some (p, x) else none
theorem prefix_iff (t p x : T) : prefixOf t = some (p, x) ↔ WithPrefix t p x := by
  constructor
  · intro h
    unfold prefixOf at h; dsimp only at h
    split at h
    · rename_i c
      obtain ⟨c1, c2, c3⟩ := c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨c1, fun c hc => by simpa using List.all_eq_true.1 (List.all_takeWhile (p := isAz) (l := t)) c hc, c3, ?_⟩
      have e : t = t.takeWhile isAz ++ t.dropWhile isAz := List.takeWhile_append_dropWhile.symm
      obtain ⟨z, hz⟩ := List.isPrefixOf_iff_prefix.1 c2
      rw [← hz] at e ⊢
      have dz : (cs "://" ++ z).drop 3 = z := rfl
      rw [dz]; unfold noEnd
      split
      · rename_i g
        right; conv => lhs; rw [e]
        obtain ⟨y, rfl⟩ : ∃ y, z = y ++ [10] := List.getLast?_eq_some_iff.1 g
        simp
      · left; conv => lhs; rw [e]
        simp
    · simp at h
  · rintro ⟨h1, h2, h3, h4⟩
    have tk : ∀ y : T, (p ++ (cs "://" ++ y)).takeWhile isAz = p ∧ (p ++ (cs "://" ++ y)).dropWhile isAz = cs "://" ++ y := by
      intro y
      have : (cs "://" ++ y).takeWhile isAz = [] ∧ (cs "://" ++ y).dropWhile isAz = cs "://" ++ y := ⟨rfl, rfl⟩
      exact ⟨by rw [List.takeWhile_append_of_pos h2, this.1, List.append_nil], by rw [List.dropWhile_append_of_pos h2, this.2]⟩
    have pre : ∀ y : T, (cs "://").isPrefixOf (cs "://" ++ y) = true := fun y => List.isPrefixOf_iff_prefix.2 ⟨y, rfl⟩
    rcases h4 with rfl | rfl
    · unfold prefixOf; rw [List.append_assoc]; dsimp only; rw [(tk x).1, (tk x).2, show (cs "://" ++ x).drop 3 = x from rfl]
      have : x.getLast? ≠ some 10 := fun h => h3 (List.mem_of_getLast? h)
      unfold noEnd; rw [if_neg this, if_pos ⟨h1, pre x, h3⟩]
    · have g : (x ++ [10] : T).getLast? = some 10 := by simp
      have ne : noEnd (x ++ [10]) = x := by unfold noEnd; rw [if_pos g]; exact List.dropLast_concat
      have dz : (cs "://" ++ (x ++ [10] : T)).drop 3 = x ++ [10] := rfl
      unfold prefixOf; rw [List.append_assoc, List.append_assoc]; dsimp only; rw [(tk (x ++ [10])).1, (tk (x ++ [10])).2, dz, ne, if_pos ⟨h1, pre _, h3⟩]
/-- A container that converts is made new: the object 8 -/
def wrapM (kind : String) (v : V) : Mv V := do setV "[]" (.obj 8) v; setV "kind" (.obj 8) (.name kind); return .obj 8
@[rrun] theorem wrapM_run (kind : String) (v : V) (s : St) : wrapM kind v s = (.ok (.obj 8), { s with heap := (s.heap.set 8 "[]" v).set 8 "kind" (.name kind) }) := rfl
/-- What the converter methods give for a text -/
def convT (run_ : T → T → Except V V) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "ConvertingDict(_)", [v] => some (wrapM "ConvertingDict" v)
  | "ConvertingList(_)", [v] => some (wrapM "ConvertingList" v)
  | "ConvertingTuple(_)", [v] => some (wrapM "ConvertingTuple" v)
  | "_.match(_)", [.name "CONVERT_PATTERN", .str t] => some (pure (match prefixOf t with | some (p, x) => .dct [(.str (cs "prefix"), .str p), (.str (cs "suffix"), .str x)] | none => .none))
  | "_.groupdict()", [d] => some (pure d)
  | "_[_]", [.dct [(_, p), (_, x)], .str k] => some (pure (if k = cs "prefix" then p else x))
  | "_.get(_, _)", [.dct l, .str p, d] => some (pure ((l.find? fun x => match x.1 with | .str q => q == p | _ => false).elim d (·.2)))
  | "getattr(_, _)", [.obj k, .str c] => some (pure (.clo "method" [.obj k, .str c]))
  | "_(_)", [.clo "method" [_, .str c], .str x] => some (match run_ c x with | .ok v => pure v | .error e => raise e)
  | _, _ => none
rtable convT
/-- The kinds of a value; those that convert are made objects here, and a named tuple too. -/
def kindT (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, ConvertingDict)", [v] => some (match v with | .clo c _ => c == "ConvertingDict" | _ => false)
  | "isinstance(_, ConvertingList)", [v] => some (match v with | .clo c _ => c == "ConvertingList" | _ => false)
  | "isinstance(_, ConvertingTuple)", [v] => some (match v with | .clo c _ => c == "ConvertingTuple" | _ => false)
  | "isinstance(_, dict)", [v] => some (match v with | .dct _ => true | .clo c _ => c == "ConvertingDict" | _ => false)
  | "isinstance(_, list)", [v] => some (match v with | .lst _ => true | .clo c _ => c == "ConvertingList" | _ => false)
  | "isinstance(_, tuple)", [v] => some (match v with | .tup _ => true | .clo c _ => c == "ConvertingTuple" || c == "namedtuple" | _ => false)
  | "isinstance(_, str)", [v] => some (match v with | .str _ => true | _ => false)
  | "hasattr(_, '_fields')", [v] => some (match v with | .clo c _ => c == "namedtuple" | _ => false)
  | _, _ => none
rtable kindT
abbrev Wconv (run_ : T → T → Except V V) : World St V := vW (also (convT run_) base) (alsoT kindT cmps)
/-- `convert(value)`: a dict, a list or a tuple becomes a new ConvertingDict, ConvertingList or ConvertingTuple of the same content, whose `configurator` is this one; one that is such a container already, and a named tuple, is given back itself. For a text that is a prefix of small letters, `://` and a rest without a line feed (one may stand behind it) the result is what the method that `value_converters` names for the prefix makes of the rest, or its exception; a text of another form, or with a prefix that has no method there, and every other value, is given back itself. Nothing else changes. -/
def ConvertLaw (f : (T → T → Except V V) → V × V → Mv V) : Prop := ∀ (run_ : T → T → Except V V) (s : St) (k : Nat) (table : List (T × T)), k ≠ 8 → s.heap k "CONVERT_PATTERN" = some (.name "CONVERT_PATTERN") → s.heap k "value_converters" = some (.dct (table.map fun x => (.str x.1, .str x.2))) →
  let new (v : V) (kind : String) : Prop := ∃ s', f run_ (.obj k, v) s = (.ok (.obj 8), s') ∧ s'.heap 8 "[]" = some v ∧ s'.heap 8 "kind" = some (.name kind) ∧ s'.heap 8 "configurator" = some (.obj k) ∧ ∀ j a, j ≠ 8 → s'.heap j a = s.heap j a
  (∀ l, new (.dct l) "ConvertingDict") ∧ (∀ l, new (.lst l) "ConvertingList") ∧ (∀ l, new (.tup l) "ConvertingTuple") ∧
  (∀ t p x c, WithPrefix t p x → (table.find? (·.1 = p)).map (·.2) = some c → c ≠ [] → f run_ (.obj k, .str t) s = (run_ c x, s)) ∧
  (∀ t, (∀ p x c, WithPrefix t p x → (table.find? (·.1 = p)).map (·.2) = some c → c = []) → f run_ (.obj k, .str t) s = (.ok (.str t), s)) ∧
  ∀ v, (match v with | .dct _ | .lst _ | .tup _ | .str _ => False | _ => True) → f run_ (.obj k, v) s = (.ok v, s)
def ConvertReal : Prop := ConvertLaw fun r => Lf.convert (Wconv r)
theorem find_method (p : T) (table : List (T × T)) : ((table.map fun x : T × T => (V.str x.1, V.str x.2)).find? fun x => match x.1 with | .str q => q == p | _ => false).elim V.none (·.2) = (((table.find? (·.1 = p)).map (·.2)).map V.str).getD .none := by
  induction table with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h : a.1 = p
    · simp [h]
    · have : (a.1 == p) = false := by simpa using h
      simp only [this, h, decide_false]; exact ih
@[rrun] theorem truth_dct (l : List (V × V)) (s : St) : truthM (.dct l) s = (.ok (!l.isEmpty), s) := rfl
theorem convertReal_proven : ConvertReal := by
  intro run_ s k table hk h1 h2
  dsimp only
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun t p x c hp hc ne => ?_, fun t hn => ?_, fun v hv => ?_⟩
  · refine ⟨{ s with heap := ((s.heap.set 8 "[]" (.dct l)).set 8 "kind" (.name "ConvertingDict")).set 8 "configurator" (.obj k) }, by unfold Lf.convert Lf.isPlain Lf.wrap; vrun [], by simp [Heap.set], by simp [Heap.set], by simp [Heap.set], fun j a h => by simp [Heap.set, h]⟩
  · refine ⟨{ s with heap := ((s.heap.set 8 "[]" (.lst l)).set 8 "kind" (.name "ConvertingList")).set 8 "configurator" (.obj k) }, by unfold Lf.convert Lf.isPlain Lf.wrap; vrun [], by simp [Heap.set], by simp [Heap.set], by simp [Heap.set], fun j a h => by simp [Heap.set, h]⟩
  · refine ⟨{ s with heap := ((s.heap.set 8 "[]" (.tup l)).set 8 "kind" (.name "ConvertingTuple")).set 8 "configurator" (.obj k) }, by unfold Lf.convert Lf.isPlainTuple Lf.isPlain Lf.wrap; vrun [Bool.not_false], by simp [Heap.set], by simp [Heap.set], by simp [Heap.set], fun j a h => by simp [Heap.set, h]⟩
  · have e := (prefix_iff t p x).2 hp
    have ce : c.isEmpty = false := by cases c with | nil => exact absurd rfl ne | cons => rfl
    have m := find_method p table
    rw [hc] at m
    have sf : (cs "suffix" = cs "prefix") = False := eq_false (by decide)
    unfold Lf.convert Lf.isPlainTuple Lf.isPlain Lf.idx; vrun [h1, h2, e, m, ce, sf, List.isEmpty_cons, Option.map_some]
    cases run_ c x <;> rfl
  · have sf : (cs "suffix" = cs "prefix") = False := eq_false (by decide)
    cases e : prefixOf t with
    | none => unfold Lf.convert Lf.isPlainTuple Lf.isPlain Lf.idx; vrun [h1, h2, e]
    | some q =>
      obtain ⟨p, x⟩ := q
      have m := find_method p table
      cases hc : (table.find? (·.1 = p)).map (·.2) with
      | none => rw [hc] at m; unfold Lf.convert Lf.isPlainTuple Lf.isPlain Lf.idx; vrun [h1, h2, e, m, sf, List.isEmpty_cons, Option.map_none]
      | some c =>
        have := hn p x c ((prefix_iff t p x).1 e) hc
        subst this
        rw [hc] at m; unfold Lf.convert Lf.isPlainTuple Lf.isPlain Lf.idx; vrun [h1, h2, e, m, sf, List.isEmpty_cons, List.isEmpty_nil, Option.map_some]
  · cases v <;> simp only at hv <;> (unfold Lf.convert Lf.isPlainTuple Lf.isPlain; vrun [])
    rename_i c l
    generalize (c == "ConvertingDict") = b1
    generalize (c == "ConvertingList") = b2
    generalize (c == "ConvertingTuple") = b3
    generalize (c == "namedtuple") = b4
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
end PyLean.TextLibs.Rt
