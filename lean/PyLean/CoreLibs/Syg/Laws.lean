import PyLean.CoreLibs.Syg.Model

/-! What the functions of Syg give (Python/sysmodule.c, CPython 3.15.2), the proof, and functions that the laws refuse -/

namespace PyLean.CoreLibs.Syg
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Gta (cutUtf8)
open PyLean.Binary64 (F64)

structure Fns where
  utf8 : ∀ {O S : Type}, World O S → St O S → R O O S
  defaultEncoding : ∀ {O S : Type}, World O S → St O S → R O O S
  fsEncoding : ∀ {O S : Type}, World O S → St O S → R O O S
  fsErrors : ∀ {O S : Type}, World O S → St O S → R O O S
  intern : ∀ {O S : Type}, World O S → O → St O S → R O O S
  isInterned : ∀ {O S : Type}, World O S → O → St O S → Nat
  isImmortal : ∀ {O S : Type}, World O S → O → St O S → Int
  refcount : ∀ {O S : Type}, World O S → O → St O S → Nat
  setSwitch : ∀ {O S : Type}, World O S → F64 → St O S → Option (R O O S)
  getSwitch : ∀ {O S : Type}, St O S → F64
  setLimit : ∀ {O S : Type}, World O S → Int → St O S → R O O S
  getLimit : ∀ {O S : Type}, St O S → Int
  setOrigin : ∀ {O S : Type}, World O S → Int → St O S → R O O S
  getOrigin : ∀ {O S : Type}, St O S → Int
  setDlopen : ∀ {O S : Type}, World O S → Int → St O S → R O O S
  getDlopen : ∀ {O S : Type}, St O S → Int
  getDigits : ∀ {O S : Type}, St O S → Int
  setFlag : ∀ {O S : Type} [DecidableEq O], O → Nat → Option O → St O S → St O S
  setFlagObj : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → St O S → Option (R Unit O S)
  setFlagInt : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Int → St O S → Option (R Unit O S)
  setDigits : ∀ {O S : Type} [DecidableEq O], World O S → Int → St O S → Option (R Unit O S)
  setDigitsPy : ∀ {O S : Type} [DecidableEq O], World O S → Int → St O S → Option (R O O S)
  sizeOf : ∀ {O S : Type}, World O S → O → S → Except Err Nat × S
  getSizeOf : ∀ {O S : Type}, World O S → O → Option O → S → Except Err (Nat ⊕ O) × S
def fns : Fns := ⟨fun W => utf8_ W, fun W => defaultEncoding_ W, fun W => fsEncoding_ W, fun W => fsErrors_ W, fun W => intern_ W, fun W => isInterned_ W, fun W => isImmortal_ W, fun W => refcount_ W, fun W => setSwitch_ W, getSwitch_, fun W => setLimit_ W, getLimit_
  , fun W => setOrigin_ W, getOrigin_, fun W => setDlopen_ W, getDlopen_, getDigits_, setFlag_, fun W => setFlagObj_ W, fun W => setFlagInt_ W, fun W => setDigits_ W, fun W => setDigitsPy_ W, fun W => sizeOf_ W, fun W => getSizeOf_ W⟩

section
variable {O S : Type} (W : World O S)
/-- A str is made of the wide string t and interned for good; an error of this comes out. -/
def Wide (t : T) (s : St O S) (r : R O O S) : Prop :=
  (∀ e x, W.str t s.out = (.error e, x) → r = (.error e, s.with x)) ∧ ∀ u x, W.str t s.out = (.ok u, x) → r = (.ok (W.internImmortal u x).1, s.with (W.internImmortal u x).2)
/-- l has the items of the old flags, and value in place pos. -/
def Changed (n : Nat) (old : List (Option O)) (pos : Nat) (value : O) (l : List (Option O)) : Prop :=
  l.length = n ∧ ∀ i, i < n → (i = pos → l[i]? = some (some value)) ∧ (i ≠ pos → l[i]? = old[i]?)
/-- How _PySys_GetSizeOf() goes on with the answer of `__sizeof__` -/
def Size (o : O) (res : O) (s : S) (r : Except Err Nat × S) : Prop :=
  (∀ e t, W.ssize res s = (.error e, t) → r = (.error e, t)) ∧
  ∀ n t, W.ssize res s = (.ok n, t) → (n < 0 → r = (.error ("ValueError", cs "__sizeof__() should return >= 0"), t)) ∧
    (0 ≤ n → (W.staticType o = false → r = (.ok ((n.toNat + W.preHeader o) % 2 ^ 64), t)) ∧ (W.staticType o = true → r = (.ok (n.toNat % 2 ^ 64), t)))
end

structure Law (F : Fns) : Prop where
  utf8 : ∀ {O S : Type} (W : World O S) s, F.utf8 W s = (.ok W.utf8, s)
  defaultEncoding : ∀ {O S : Type} (W : World O S) s, F.defaultEncoding W s = (.ok W.utf8, s)
  fsEncoding : ∀ {O S : Type} (W : World O S) s, (W.fsEncoding = cs "utf-8" → F.fsEncoding W s = (.ok W.utf8, s)) ∧ (W.fsEncoding ≠ cs "utf-8" → Wide W W.fsEncoding s (F.fsEncoding W s))
  fsErrors : ∀ {O S : Type} (W : World O S) s, Wide W W.fsErrors s (F.fsErrors W s)
  intern : ∀ {O S : Type} (W : World O S) o s, (W.exactStr o = true → F.intern W o s = (.ok (W.intern o s.out).1, s.with (W.intern o s.out).2)) ∧
    (W.exactStr o = false → F.intern W o s = (.error ("TypeError", cs "can't intern " ++ cutUtf8 400 (W.typeName o)), s))
  isInterned : ∀ {O S : Type} (W : World O S) o s, F.isInterned W o s = W.interned o s.out
  isImmortal : ∀ {O S : Type} (W : World O S) o s, F.isImmortal W o s = W.immortal o s.out
  refcount : ∀ {O S : Type} (W : World O S) o s, F.refcount W o s = W.refcnt o s.out
  setSwitch : ∀ {O S : Type} (W : World O S) x s, let v := F64.mul (F64.ofBits 0x412e848000000000) x
    (F64.le x (F64.zero false) = true → F.setSwitch W x s = some (.error ("ValueError", cs "switch interval must be strictly positive"), s)) ∧
    (F64.le x (F64.zero false) = false → (v.isFinite = true → v.truncInt < 18446744073709551616 → F.setSwitch W x s = some (.ok W.nothing, { s with interval := v.truncInt.toNat })) ∧
      (v.isFinite = false ∨ 18446744073709551616 ≤ v.truncInt → F.setSwitch W x s = none))
  getSwitch : ∀ {O S : Type} (s : St O S), F.getSwitch s = F64.mul (F64.ofBits 0x3eb0c6f7a0b5ed8d) (F64.ofInt s.interval)
  setLimit : ∀ {O S : Type} (W : World O S) n s, let r := F.setLimit W n s
    let depth := s.thread.1 - s.thread.2
    (n < 1 → r = (.error ("ValueError", cs "recursion limit must be greater or equal than 1"), s)) ∧
    (1 ≤ n → n ≤ depth → r = (.error ("RecursionError", cs "cannot set the recursion limit to " ++ Cwx.int n ++ cs " at the recursion depth " ++ Cwx.int depth ++ cs ": the limit is too low"), s)) ∧
    (1 ≤ n → depth < n → r = (.ok W.nothing, { s with limit := n, thread := (n, n - depth), others := s.others.map fun p => (n, n - (p.1 - p.2)) }))
  getLimit : ∀ {O S : Type} (s : St O S), F.getLimit s = s.limit
  setOrigin : ∀ {O S : Type} (W : World O S) n s, (n < 0 → F.setOrigin W n s = (.error ("ValueError", cs "depth must be >= 0"), s)) ∧ (0 ≤ n → F.setOrigin W n s = (.ok W.nothing, { s with origin := n }))
  getOrigin : ∀ {O S : Type} (s : St O S), F.getOrigin s = s.origin
  setDlopen : ∀ {O S : Type} (W : World O S) n s, F.setDlopen W n s = (.ok W.nothing, { s with dlopen := n })
  getDlopen : ∀ {O S : Type} (s : St O S), F.getDlopen s = s.dlopen
  getDigits : ∀ {O S : Type} (s : St O S), F.getDigits s = s.maxDigits
  setFlag : ∀ {O S : Type} [DecidableEq O] flags pos value (s : St O S), pos < (s.items flags).length → F.setFlag flags pos (some value) s = { s with items := fun o => if o = flags then (s.items flags).set pos (some value) else s.items o }
  setFlagObj : ∀ {O S : Type} [DecidableEq O] (W : World O S) pos value s, pos < W.nflags → let r := F.setFlagObj W pos value s
    (∀ e x, W.flags s.out = (.error e, x) → r = some (.error e, s.with x)) ∧
    ∀ old x, W.flags s.out = (.ok old, x) → ((s.items old).length < W.nflags → r = none) ∧
      (W.nflags ≤ (s.items old).length → (∀ e y, W.newFlags x = (.error e, y) → r = some (.error e, s.with y)) ∧
        ∀ new y, W.newFlags x = (.ok new, y) → new ≠ old → ∃ l, Changed W.nflags (s.items old) pos value l ∧
          r = some ((W.setFlags new y).1, { s with items := fun o => if o = new then l else s.items o, out := (W.setFlags new y).2 }))
  setFlagInt : ∀ {O S : Type} [DecidableEq O] (W : World O S) pos n s, (∀ e x, W.int n s.out = (.error e, x) → F.setFlagInt W pos n s = some (.error e, s.with x)) ∧
    ∀ o x, W.int n s.out = (.ok o, x) → F.setFlagInt W pos n s = F.setFlagObj W pos o (s.with x)
  setDigits : ∀ {O S : Type} [DecidableEq O] (W : World O S) n s, let r := F.setDigits W n s
    (n ≠ 0 → n < 640 → r = some (.error ("ValueError", cs "maxdigits must be >= 640 or 0 for unlimited"), s)) ∧
    (n = 0 ∨ 640 ≤ n → (F.setFlagInt W 17 n s = none → r = none) ∧ (∀ e t, F.setFlagInt W 17 n s = some (.error e, t) → r = some (.error e, t)) ∧
      ∀ t, F.setFlagInt W 17 n s = some (.ok (), t) → r = some (.ok (), { t with maxDigits := n, configDigits := n }))
  setDigitsPy : ∀ {O S : Type} [DecidableEq O] (W : World O S) n s, let r := F.setDigitsPy W n s
    (F.setDigits W n s = none → r = none) ∧ (∀ e t, F.setDigits W n s = some (.error e, t) → r = some (.error e, t)) ∧ ∀ t, F.setDigits W n s = some (.ok (), t) → r = some (.ok W.nothing, t)
  sizeOf : ∀ {O S : Type} (W : World O S) o s, let r := F.sizeOf W o s
    (∀ e t, W.ready o s = (.error e, t) → r = (.error e, t)) ∧
    ∀ t, W.ready o s = (.ok (), t) → (∀ e u, W.sizeof o t = (.error e, u) → r = (.error e, u)) ∧
      (∀ u, W.sizeof o t = (.ok none, u) → r = (.error ("TypeError", cs "Type " ++ cutUtf8 100 (W.typeName o) ++ cs " doesn't define __sizeof__"), u)) ∧
      ∀ m u, W.sizeof o t = (.ok (some m), u) → (∀ e v, W.call m u = (.error e, v) → r = (.error e, v)) ∧ ∀ res v, W.call m u = (.ok res, v) → Size W o res v r
  getSizeOf : ∀ {O S : Type} (W : World O S) args kwds s0, let r := F.getSizeOf W args kwds s0
    let parsed := W.parse args kwds (cs "O|O:getsizeof") [cs "object", cs "default"] s0
    (∀ e s, parsed = (.error e, s) → r = (.error e, s)) ∧
    ∀ o dflt s, parsed = (.ok (o, dflt), s) → (∀ n t, F.sizeOf W o s = (.ok n, t) → r = (.ok (.inl n), t)) ∧
      ∀ e t, F.sizeOf W o s = (.error e, t) → (dflt = none → r = (.error e, t)) ∧
        ∀ d, dflt = some d → (W.isTypeError e = true → r = (.ok (.inr d), t)) ∧ (W.isTypeError e = false → r = (.error e, t))

section
variable {O S : Type}
theorem wide_ok (W : World O S) (t : T) (s : St O S) : Wide W t s (wide_ W t s) := by
  unfold Wide wide_
  rcases W.str t s.out with ⟨e | u, x⟩
  · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
  · exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
/-- The items that the loop leaves in the new flags: f is what comes into each place. -/
def fill {A : Type} (f : Nat → A) : Nat → Nat → List A → List A
  | 0, _, l => l
  | k + 1, i, l => fill f k (i + 1) (l.set i (f i))
theorem fill_ok {A : Type} (f : Nat → A) : ∀ k i l, (fill f k i l).length = l.length ∧ ∀ j, i ≤ j → j < i + k → j < l.length → (fill f k i l)[j]? = some (f j) := by
  have before : ∀ k i l j, j < i → (fill f k i l)[j]? = l[j]? := by
    intro k; induction k with
    | zero => intro i l j _; rfl
    | succ k ih => intro i l j h; rw [fill, ih _ _ _ (by omega), List.getElem?_set_ne (by omega)]
  intro k; induction k with
  | zero => intro i l; exact ⟨rfl, fun j a b => by omega⟩
  | succ k ih =>
    intro i l
    refine ⟨by rw [fill, (ih _ _).1, List.length_set], fun j a b c => ?_⟩
    rw [fill]
    by_cases e : j = i
    · subst e; rw [before _ _ _ _ (by omega), List.getElem?_set_self c]
    · exact (ih _ _).2 j (by omega) (by omega) (by rw [List.length_set]; exact c)
theorem copy_ok [DecidableEq O] (old new : O) (ne : new ≠ old) (pos : Nat) (value : O) : ∀ k i (s : St O S),
    copyFlags_ old new pos value k i s = { s with items := fun o => if o = new then fill (fun i => if i ≠ pos then ((s.items old)[i]?).getD none else some value) k i (s.items new) else s.items o }
  | 0, _, s => by
    unfold copyFlags_ fill
    cases s; congr; funext o; split
    · next h => rw [h]
    · rfl
  | k + 1, i, s => by
    unfold copyFlags_
    rw [copy_ok old new ne pos value k (i + 1)]
    unfold setFlag_
    simp only [if_neg (Ne.symm ne), if_true]
    congr 1
    funext o
    split
    · next h => rfl
    · rfl
theorem law : Law fns where
  utf8 _ _ := rfl
  defaultEncoding _ _ := rfl
  fsEncoding W s := ⟨fun h => if_pos h, fun h => by dsimp only [fns]; unfold fsEncoding_; rw [if_neg h]; exact wide_ok ..⟩
  fsErrors W s := wide_ok ..
  intern W o s := ⟨fun h => if_pos h, fun h => if_neg (by rw [h]; decide)⟩
  isInterned _ _ _ := rfl
  isImmortal _ _ _ := rfl
  refcount _ _ _ := rfl
  setSwitch W x s := by
    dsimp only [fns]; unfold setSwitch_
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (by rw [h]; decide)]
    exact ⟨fun a b => if_pos ⟨a, b⟩, fun c => if_neg fun d => by
      rcases c with c | c
      · exact absurd (c.symm.trans d.1) (by decide)
      · exact absurd d.2 (Int.not_lt.2 c)⟩
  getSwitch _ := rfl
  setLimit W n s := by
    dsimp only [fns]; unfold setLimit_
    refine ⟨fun h => if_pos h, fun h d => ?_, fun h d => ?_⟩
    · rw [if_neg (by omega)]; exact if_pos d
    · rw [if_neg (by omega)]; exact if_neg (by omega)
  getLimit _ := rfl
  setOrigin W n s := ⟨fun h => if_pos h, fun h => if_neg (by omega)⟩
  getOrigin _ := rfl
  setDlopen _ _ _ := rfl
  getDlopen _ := rfl
  getDigits _ := rfl
  setFlag _ _ _ _ _ := rfl
  setFlagObj W pos value s hp := by
    dsimp only [fns]; unfold setFlagObj_
    rcases W.flags s.out with ⟨e | old, x⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (by omega)]
    rcases W.newFlags x with ⟨e | new, y⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h ne => ?_⟩
    cases h; dsimp only
    rw [copy_ok old new ne]
    simp only [if_neg (Ne.symm ne), if_true]
    refine ⟨fill (fun i => if i ≠ pos then ((s.items old)[i]?).getD none else some value) W.nflags 0 (List.replicate W.nflags none), ⟨?_, fun i hi => ?_⟩, ?_⟩
    · rw [(fill_ok _ _ _ _).1, List.length_replicate]
    · rw [(fill_ok _ _ _ _).2 i (by omega) (by omega) (by rw [List.length_replicate]; exact hi)]
      refine ⟨fun h => by rw [if_neg (fun n => n h)], fun h => ?_⟩
      rw [if_pos h, List.getElem?_eq_getElem (by omega)]; rfl
    · refine congrArg (fun it => some ((W.setFlags new y).1, ({ s with items := it, out := (W.setFlags new y).2 } : St _ _))) (funext fun o => ?_)
      by_cases h : o = new
      · simp only [if_pos h]
      · simp only [if_neg h]
  setFlagInt W pos n s := by
    dsimp only [fns]; unfold setFlagInt_
    rcases W.int n s.out with ⟨e | o, x⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    · exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  setDigits W n s := by
    dsimp only [fns]; unfold setDigits_
    refine ⟨fun a b => by rw [if_pos ⟨a, b⟩]; rfl, fun h => ?_⟩
    rw [if_neg (by omega)]
    exact ⟨fun h => by rw [h], fun _ _ h => by rw [h], fun _ h => by rw [h]⟩
  setDigitsPy W n s := by
    dsimp only [fns]; unfold setDigitsPy_
    exact ⟨fun h => by rw [h], fun _ _ h => by rw [h], fun _ h => by rw [h]⟩
  sizeOf W o s := by
    dsimp only [fns]; unfold sizeOf_
    rcases W.ready o s with ⟨e | u, t⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ h => ?_⟩
    cases h; dsimp only
    rcases W.sizeof o t with ⟨e | _ | m, u⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by (cases h), fun _ _ h => by cases h⟩
    · exact ⟨fun _ _ h => by (cases h), fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rcases W.call m u with ⟨e | res, v⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    unfold Size
    rcases W.ssize res v with ⟨e | n, w⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (by omega)]
    exact ⟨fun h => by rw [if_pos h], fun h => by rw [if_neg (by rw [h]; decide)]; rfl⟩
  getSizeOf W args kwds s0 := by
    dsimp only [fns]; unfold getSizeOf_ sizeNames
    rcases W.parse args kwds (cs "O|O:getsizeof") [cs "object", cs "default"] s0 with ⟨e | ⟨o, dflt⟩, s⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ _ h => ?_⟩
    cases h; dsimp only
    refine ⟨fun _ _ h => by rw [h], fun _ _ h => ?_⟩
    rw [h]
    exact ⟨fun h => by rw [h], fun d h => by rw [h]; exact ⟨fun h => if_pos h, fun h => if_neg (by rw [h]; decide)⟩⟩
end

/-! ### Wrong functions, in a world where objects are numbers: 0 is None, 1 a str, 2 an object of another type, 3 sys.flags, 4 new ones. The rest of the state is a number that counts calls. -/
namespace Wrong
deriving instance DecidableEq for Except
def W0 : World Nat Nat where
  utf8 := 9
  nothing := 0
  fsEncoding := cs "cp1252"
  fsErrors := cs "strict"
  str t x := (if x = 90 then .error ("MemoryError", []) else .ok (20 + t.length), x)
  internImmortal o x := (o + 100, x + 1)
  intern o x := (o + 200, x + 1)
  exactStr o := o = 1
  interned o _ := o
  immortal o _ := o
  refcnt o _ := o + 1
  typeName _ := List.replicate 401 'a'
  int n x := (.ok (300 + n.toNat), x)
  flags x := (if x = 91 then .error ("RuntimeError", []) else .ok 3, x)
  newFlags x := (.ok 4, x)
  setFlags o x := (.ok (), x + o)
  nflags := 18
  ready _ x := (.ok (), x)
  sizeof o x := (if o = 5 then .ok none else if o = 6 then .error ("ValueError", []) else .ok (some o), x)
  call m x := (.ok m, x + 1)
  ssize o x := (if o = 7 then .ok (-5) else if o = 8 then .error ("TypeError", []) else .ok 40, x)
  staticType o := o = 2
  preHeader _ := 16
  isTypeError e := e.1 = "TypeError"
  parse a k f l x := (if f ≠ cs "O|O:getsizeof" ∨ l.map List.length ≠ [6, 7] then .error ("TypeError", cs "another call") else if a = 0 then .error ("TypeError", cs "missing") else .ok (a, k), x)
def s0 (n : Nat) : St Nat Nat := ⟨1000, (1000, 990), [(1000, 999)], 0, 2, 4300, 4300, 5000, fun o => if o = 3 then (List.range 18).map some else [], n⟩
/-- The state as it can be compared: the numbers, and the items of 3 and 4 -/
def Seen : Type := List Int × List (Int × Int) × List (List (Option Nat))
instance : DecidableEq Seen := inferInstanceAs (DecidableEq (List Int × List (Int × Int) × List (List (Option Nat))))
def seen (s : St Nat Nat) : Seen := ([s.limit, s.origin, s.dlopen, s.maxDigits, s.configDigits, s.interval, s.out], s.thread :: s.others, [s.items 3, s.items 4])
def seenR {A : Type} (r : R A Nat Nat) : Except Err A × Seen := (r.1, seen r.2)
/-- 0.005 seconds are 5000 microseconds, and back again. -/
theorem switch_use : (setSwitch_ W0 (F64.ofBits 0x3f747ae147ae147b) (s0 0)).map (fun r => r.2.interval) = some 5000 ∧ getSwitch_ (s0 0) = F64.ofBits 0x3f747ae147ae147b := by decide +kernel

/-! The functions of one line: another object or another encoding, no interning, another field; a str of a subclass passes; the name of the type is not cut -/
theorem utf8_wrong : ¬Law { fns with utf8 := fun W s => (.ok W.nothing, s) } := fun q => absurd (congrArg seenR (q.utf8 W0 (s0 0))) (by decide +kernel)
theorem defaultEncoding_wrong1 : ¬Law { fns with defaultEncoding := fun W => fsEncoding_ W } := fun q => absurd (congrArg seenR (q.defaultEncoding W0 (s0 0))) (by decide +kernel)
theorem defaultEncoding_wrong2 : ¬Law { fns with defaultEncoding := fun W => wide_ W (cs "utf-8") } := fun q => absurd (congrArg seenR (q.defaultEncoding W0 (s0 0))) (by decide +kernel)
theorem fsEncoding_wrong1 : ¬Law { fns with fsEncoding := fun W => utf8_ W } := fun q => absurd (congrArg seenR (((q.fsEncoding W0 (s0 0)).2 (by decide +kernel)).2 26 0 rfl)) (by decide +kernel)
theorem fsEncoding_wrong2 : ¬Law { fns with fsEncoding := fun W => fsErrors_ { W with fsErrors := W.fsErrors ++ cs "x" } } := fun q => absurd (congrArg seenR (((q.fsEncoding W0 (s0 0)).2 (by decide +kernel)).2 26 0 rfl)) (by decide +kernel)
theorem fsEncoding_wrong3 : ¬Law { fns with fsEncoding := fun W => fsEncoding_ { W with internImmortal := fun o x => (o, x) } } := fun q => absurd (congrArg seenR (((q.fsEncoding W0 (s0 0)).2 (by decide +kernel)).2 26 0 rfl)) (by decide +kernel)
theorem fsErrors_wrong1 : ¬Law { fns with fsErrors := fun W => wide_ W (cs "surrogateescape") } := fun q => absurd (congrArg seenR ((q.fsErrors W0 (s0 0)).2 26 0 rfl)) (by decide +kernel)
theorem fsErrors_wrong2 : ¬Law { fns with fsErrors := fun W => fsErrors_ { W with internImmortal := fun o x => (o, x) } } := fun q => absurd (congrArg seenR ((q.fsErrors W0 (s0 0)).2 26 0 rfl)) (by decide +kernel)
theorem fsErrors_wrong3 : ¬Law { fns with fsErrors := fun W s => (.ok W.utf8, s) } := fun q => absurd (congrArg seenR ((q.fsErrors W0 (s0 90)).1 _ 90 rfl)) (by decide +kernel)
theorem intern_wrong1 : ¬Law { fns with intern := fun W o s => (.ok o, s) } := fun q => absurd (congrArg seenR ((q.intern W0 1 (s0 0)).1 rfl)) (by decide +kernel)
theorem intern_wrong2 : ¬Law { fns with intern := fun W => intern_ { W with exactStr := fun _ => true } } := fun q => absurd (congrArg seenR ((q.intern W0 2 (s0 0)).2 rfl)) (by decide +kernel)
theorem intern_wrong3 : ¬Law { fns with intern := fun W => intern_ { W with typeName := fun o => cutUtf8 100 (W.typeName o) } } := fun q => absurd (congrArg seenR ((q.intern W0 2 (s0 0)).2 rfl)) (by decide +kernel)
theorem isInterned_wrong : ¬Law { fns with isInterned := fun W => refcount_ W } := fun q => absurd (q.isInterned W0 1 (s0 0)) (by decide +kernel)
theorem isImmortal_wrong : ¬Law { fns with isImmortal := fun _ _ _ => 0 } := fun q => absurd (q.isImmortal W0 1 (s0 0)) (by decide +kernel)
theorem refcount_wrong : ¬Law { fns with refcount := fun W o s => refcount_ W o s - 1 } := fun q => absurd (q.refcount W0 1 (s0 0)) (by decide +kernel)
theorem getLimit_wrong : ¬Law { fns with getLimit := fun s => s.thread.2 } := fun q => absurd (q.getLimit (s0 0)) (by decide +kernel)
theorem getOrigin_wrong : ¬Law { fns with getOrigin := fun s => s.dlopen } := fun q => absurd (q.getOrigin (s0 0)) (by decide +kernel)
theorem getDlopen_wrong : ¬Law { fns with getDlopen := fun s => s.origin } := fun q => absurd (q.getDlopen (s0 0)) (by decide +kernel)
theorem getDigits_wrong : ¬Law { fns with getDigits := fun s => s.configDigits } := fun q => absurd (q.getDigits { s0 0 with configDigits := 0 }) (by decide +kernel)
theorem setDlopen_wrong2 : ¬Law { fns with setDlopen := fun W n s => if n < 0 then (.error ("ValueError", []), s) else setDlopen_ W n s } := fun q => absurd (congrArg seenR (q.setDlopen W0 (-1) (s0 0))) (by decide +kernel)
theorem setDlopen_wrong1 : ¬Law { fns with setDlopen := fun W _ s => (.ok W.nothing, s) } := fun q => absurd (congrArg seenR (q.setDlopen W0 1 (s0 0))) (by decide +kernel)
/-! The switch interval: milliseconds; 0 passes; the value is not stored; another unit for reading -/
theorem setSwitch_wrong1 : ¬Law { fns with setSwitch := fun W x s => (setSwitch_ W x s).map fun r => (r.1, { r.2 with interval := r.2.interval / 1000 }) } := fun q => absurd (congrArg (Option.map seenR) (((q.setSwitch W0 (F64.ofBits 0x3f747ae147ae147b) (s0 0)).2 (by decide +kernel)).1 (by decide +kernel) (by decide +kernel))) (by decide +kernel)
theorem setSwitch_wrong2 : ¬Law { fns with setSwitch := fun W x s => if x = F64.zero false then some (.ok W.nothing, { s with interval := 0 }) else setSwitch_ W x s } := fun q => absurd (congrArg (Option.map seenR) ((q.setSwitch W0 (F64.zero false) (s0 0)).1 (by decide +kernel))) (by decide +kernel)
theorem setSwitch_wrong3 : ¬Law { fns with setSwitch := fun W x s => (setSwitch_ W x s).map fun r => (r.1, s) } := fun q => absurd (congrArg (Option.map seenR) (((q.setSwitch W0 F64.one (s0 0)).2 (by decide +kernel)).1 (by decide +kernel) (by decide +kernel))) (by decide +kernel)
theorem getSwitch_wrong : ¬Law { fns with getSwitch := fun s => F64.ofInt s.interval } := fun q => absurd (q.getSwitch (s0 0)) (by decide +kernel)
/-! The recursion limit: 0 passes; a limit that is the depth passes; the depth of this thread is lost; the other threads keep theirs; the text has the old limit -/
theorem setLimit_wrong1 : ¬Law { fns with setLimit := fun W n s => if n = 0 then (.ok W.nothing, s) else setLimit_ W n s } := fun q => absurd (congrArg seenR ((q.setLimit W0 0 (s0 0)).1 (by decide))) (by decide +kernel)
theorem setLimit_wrong2 : ¬Law { fns with setLimit := fun W n s => if n = s.thread.1 - s.thread.2 then (.ok W.nothing, s) else setLimit_ W n s } := fun q => absurd (congrArg seenR ((q.setLimit W0 10 (s0 0)).2.1 (by decide) (by decide))) (by decide +kernel)
theorem setLimit_wrong3 : ¬Law { fns with setLimit := fun W n s => let r := setLimit_ W n s; (r.1, { r.2 with others := s.others }) } := fun q => absurd (congrArg seenR ((q.setLimit W0 50 (s0 0)).2.2 (by decide) (by decide))) (by decide +kernel)
theorem setLimit_wrong4 : ¬Law { fns with setLimit := fun W n s => let r := setLimit_ W n s; (r.1, { r.2 with thread := (n, n) }) } := fun q => absurd (congrArg seenR ((q.setLimit W0 50 (s0 0)).2.2 (by decide) (by decide))) (by decide +kernel)
theorem setOrigin_wrong1 : ¬Law { fns with setOrigin := fun W n s => setOrigin_ W (max n 0) s } := fun q => absurd (congrArg seenR ((q.setOrigin W0 (-1) (s0 0)).1 (by decide))) (by decide +kernel)
theorem setOrigin_wrong2 : ¬Law { fns with setOrigin := fun W n s => if n = 0 then (.error ("ValueError", cs "depth must be >= 0"), s) else setOrigin_ W n s } := fun q => absurd (congrArg seenR ((q.setOrigin W0 0 (s0 0)).2 (by decide))) (by decide +kernel)
theorem setOrigin_wrong3 : ¬Law { fns with setOrigin := fun W n s => ((setOrigin_ W n s).1, s) } := fun q => absurd (congrArg seenR ((q.setOrigin W0 3 (s0 0)).2 (by decide))) (by decide +kernel)
/-! sys.flags: the value comes in the next place; the old object is changed; the new one is not stored in sys -/
theorem setFlag_wrong1 : ¬Law { fns with setFlag := fun f p v s => setFlag_ f (p + 1) v s } := fun q => absurd (congrArg seen (q.setFlag 3 1 7 (s0 0) (by decide))) (by decide +kernel)
theorem setFlag_wrong2 : ¬Law { fns with setFlag := fun f p _ s => setFlag_ f p none s } := fun q => absurd (congrArg seen (q.setFlag 3 1 7 (s0 0) (by decide))) (by decide +kernel)
theorem setFlag_wrong3 : ¬Law { fns with setFlag := fun _ _ _ s => s } := fun q => absurd (congrArg seen (q.setFlag 3 1 7 (s0 0) (by decide))) (by decide +kernel)
def target : List (Option Nat) := ((List.range 18).map some).set 2 (some 7)
theorem changed_one {n : Nat} {old l l' : List (Option Nat)} {pos value : Nat} (a : Changed n old pos value l) (b : Changed n old pos value l') : l = l' := by
  apply List.ext_getElem?; intro i
  by_cases h : i < n
  · by_cases e : i = pos
    · exact ((a.2 i h).1 e).trans ((b.2 i h).1 e).symm
    · exact ((a.2 i h).2 e).trans ((b.2 i h).2 e).symm
  · rw [List.getElem?_eq_none (by rw [a.1]; omega), List.getElem?_eq_none (by rw [b.1]; omega)]
theorem setFlagObj_det {F : Fns} (q : Law F) : (F.setFlagObj W0 2 7 (s0 0)).map seenR = (setFlagObj_ W0 2 7 (s0 0)).map seenR := by
  obtain ⟨l, a, b⟩ := (((q.setFlagObj W0 2 7 (s0 0) (by decide)).2 3 0 rfl).2 (by decide +kernel)).2 4 0 rfl (by decide)
  obtain ⟨l', a', b'⟩ := (((law.setFlagObj W0 2 7 (s0 0) (by decide)).2 3 0 rfl).2 (by decide +kernel)).2 4 0 rfl (by decide)
  have b' : setFlagObj_ W0 2 7 (s0 0) = _ := b'
  rw [b, b', changed_one a a']
theorem setFlagObj_wrong1 : ¬Law { fns with setFlagObj := fun W p v => setFlagObj_ W (p + 1) v } := fun q => absurd (setFlagObj_det q) (by decide +kernel)
theorem setFlagObj_wrong2 : ¬Law { fns with setFlagObj := fun W p v => setFlagObj_ { W with setFlags := fun _ x => (.ok (), x) } p v } := fun q => absurd (setFlagObj_det q) (by decide +kernel)
theorem setFlagObj_wrong3 : ¬Law { fns with setFlagObj := fun W p v s => some (.ok (), match W.flags s.out with | (.ok f, _) => setFlag_ f p (some v) s | _ => s) } := fun q => absurd (setFlagObj_det q) (by decide +kernel)
theorem setFlagInt_wrong1 : ¬Law { fns with setFlagInt := fun W p _ => setFlagInt_ W p 0 } := fun q => absurd (congrArg (Option.map seenR) ((q.setFlagInt W0 2 7 (s0 0)).2 307 0 rfl)) (by decide +kernel)
theorem setFlagInt_wrong2 : ¬Law { fns with setFlagInt := fun W p => setFlagInt_ W (p + 1) } := fun q => absurd (congrArg (Option.map seenR) ((q.setFlagInt W0 2 7 (s0 0)).2 307 0 rfl)) (by decide +kernel)
theorem setFlagInt_wrong3 : ¬Law { fns with setFlagInt := fun W p n s => (setFlagInt_ W p n s).map fun r => (.ok (), r.2) } := fun q => absurd (congrArg (Option.map seenR) ((q.setFlagInt W0 2 7 (s0 91)).2 307 91 rfl)) (by decide +kernel)
/-! The limit for digits: 639 passes; 0 is refused; another number in the text; sys.flags stays; the limit is stored although sys.flags could not be changed -/
theorem setDigits_wrong1 : ¬Law { fns with setDigits := fun W n => setDigits_ W (if n = 639 then 640 else n) } := fun q => absurd (congrArg (Option.map seenR) ((q.setDigits W0 639 (s0 0)).1 (by decide) (by decide))) (by decide +kernel)
theorem setDigits_wrong2 : ¬Law { fns with setDigits := fun W n => setDigits_ W (if n = 0 then 1 else n) } := fun q => absurd (congrArg (Option.map seenR) (((q.setDigits W0 0 (s0 0)).2 (.inl rfl)).2.2 _ rfl)) (by decide +kernel)
theorem setDigits_wrong3 : ¬Law { fns with setDigits := fun W n s => (setDigits_ W n s).map fun r => (match r.1 with | .error ("ValueError", _) => .error ("ValueError", cs "maxdigits must be >= 4300 or 0 for unlimited") | r => r, r.2) } := fun q => absurd (congrArg (Option.map seenR) ((q.setDigits W0 639 (s0 0)).1 (by decide) (by decide))) (by decide +kernel)
theorem setDigits_wrong4 : ¬Law { fns with setDigits := fun _ n s => some (.ok (), { s with maxDigits := n, configDigits := n }) } := fun q => absurd (congrArg (Option.map seenR) (((q.setDigits W0 1000 (s0 0)).2 (.inr (by decide))).2.2 _ rfl)) (by decide +kernel)
theorem setDigitsPy_wrong1 : ¬Law { fns with setDigitsPy := fun W _ => setDigitsPy_ W 0 } := fun q => absurd (congrArg (Option.map seenR) ((q.setDigitsPy W0 1000 (s0 0)).2.2 _ rfl)) (by decide +kernel)
theorem setDigitsPy_wrong2 : ¬Law { fns with setDigitsPy := fun W n s => (setDigitsPy_ W n s).map fun r => (.ok W.nothing, r.2) } := fun q => absurd (congrArg (Option.map seenR) ((q.setDigitsPy W0 1 (s0 0)).2.1 _ _ rfl)) (by decide +kernel)
theorem setDigitsPy_wrong3 : ¬Law { fns with setDigitsPy := fun W n s => (setDigitsPy_ W n s).map fun r => (r.1, s) } := fun q => absurd (congrArg (Option.map seenR) ((q.setDigitsPy W0 1000 (s0 0)).2.2 _ rfl)) (by decide +kernel)
/-! The size: the pre-header is left out, or counted for a static type; a negative size passes; the name of the type is not cut; an exception of the call gives 0. The default: for each exception; None when it is left out; always when it is given; its keyword is `dflt`; it has to be given; an error of the arguments gives None -/
theorem sizeOf_wrong1 : ¬Law { fns with sizeOf := fun W => sizeOf_ { W with preHeader := fun _ => 0 } } := fun q => absurd ((((((q.sizeOf W0 1 0).2 0 rfl).2.2 1 0 rfl).2 1 1 rfl).2 40 1 rfl).2 (by decide) |>.1 rfl) (by decide +kernel)
theorem sizeOf_wrong2 : ¬Law { fns with sizeOf := fun W => sizeOf_ { W with staticType := fun _ => false } } := fun q => absurd ((((((q.sizeOf W0 2 0).2 0 rfl).2.2 2 0 rfl).2 2 1 rfl).2 40 1 rfl).2 (by decide) |>.2 rfl) (by decide +kernel)
theorem sizeOf_wrong3 : ¬Law { fns with sizeOf := fun W => sizeOf_ { W with ssize := fun o s => match W.ssize o s with | (.ok n, s) => (.ok (max n 0), s) | r => r } } := fun q => absurd ((((((q.sizeOf W0 7 0).2 0 rfl).2.2 7 0 rfl).2 7 1 rfl).2 (-5) 1 rfl).1 (by decide)) (by decide +kernel)
theorem sizeOf_wrong4 : ¬Law { fns with sizeOf := fun W => sizeOf_ { W with typeName := fun _ => cs "a" } } := fun q => absurd (((q.sizeOf W0 5 0).2 0 rfl).2.1 0 rfl) (by decide +kernel)
theorem getSizeOf_wrong1 : ¬Law { fns with getSizeOf := fun W => getSizeOf_ { W with isTypeError := fun _ => true } } := fun q => absurd (((((q.getSizeOf W0 6 (some 3) 0).2 6 (some 3) 0 (by decide +kernel)).2 ("ValueError", []) 0 rfl).2 3 rfl).2 rfl) (by decide +kernel)
theorem getSizeOf_wrong2 : ¬Law { fns with getSizeOf := fun W o d => getSizeOf_ W o (some (d.getD W.nothing)) } := fun q => absurd ((((q.getSizeOf W0 8 none 0).2 8 none 0 (by decide +kernel)).2 ("TypeError", []) 1 rfl).1 rfl) (by decide +kernel)
theorem getSizeOf_wrong3 : ¬Law { fns with getSizeOf := fun W o d s => match d with | some d => (.ok (.inr d), (getSizeOf_ W o none s).2) | none => getSizeOf_ W o none s } := fun q => absurd (((q.getSizeOf W0 1 (some 3) 0).2 1 (some 3) 0 (by decide +kernel)).1 56 1 rfl) (by decide +kernel)
theorem getSizeOf_wrong4 : ¬Law { fns with getSizeOf := fun W => getSizeOf_ { W with parse := fun a k f _ => W.parse a k f [cs "object", cs "dflt"] } } := fun q => absurd (((q.getSizeOf W0 1 (some 3) 0).2 1 (some 3) 0 (by decide +kernel)).1 56 1 rfl) (by decide +kernel)
theorem getSizeOf_wrong5 : ¬Law { fns with getSizeOf := fun W => getSizeOf_ { W with parse := fun a k _ => W.parse a k (cs "OO:getsizeof") } } := fun q => absurd (((q.getSizeOf W0 1 none 0).2 1 none 0 (by decide +kernel)).1 56 1 rfl) (by decide +kernel)
theorem getSizeOf_wrong6 : ¬Law { fns with getSizeOf := fun W a k s => match getSizeOf_ W a k s with | (.error ("TypeError", _), s) => (.ok (.inr W.nothing), s) | r => r } := fun q => absurd ((q.getSizeOf W0 0 none 0).1 ("TypeError", cs "missing") 0 (by decide +kernel)) (by decide +kernel)
end Wrong
end PyLean.CoreLibs.Syg
