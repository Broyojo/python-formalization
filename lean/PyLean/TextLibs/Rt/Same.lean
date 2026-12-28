import PyLean.TextLibs.Rt.Frame2
import PyLean.TextLibs.Fc.Body

/-!
`cmp` and `_do_cmp` of Lib/filecmp.py on actual files.

The disk is a function from paths to files: a file has its `st_mode`, `st_mtime` and bytes, and `st_size` is the number of the bytes. It does not change during a call, and `st_mtime` is an int here (a number for each time; only equality is asked). `open` makes an object with what is left to read; `read(8192)` gives the next 8192 bytes, or all that are left. `_cache` is the attribute `[]` of the object `kc`. `_sig(st)` and `_do_cmp(f1, f2)` in `cmp` are the mirrored bodies.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Fr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt hiding unmodelled see

structure File where
  mode : Nat
  mtime : Int
  data : T
abbrev Disk := T → Option File
def noFile : PyExc := .named "FileNotFoundError" ""
/-- `S_IFMT(mode)`; a regular file has 0o100000 there. -/
def kind (m : Nat) : Nat := m &&& 0o170000
def File.regular (f : File) : Prop := kind f.mode = 0o100000
instance (f : File) : Decidable f.regular := inferInstanceAs (Decidable (_ = _))
/-- What `_sig` gives for the file -/
def sigV (f : File) : V := .tup [.int (kind f.mode), .int f.data.length, .int f.mtime]
def dictGet (k : V) : List (V × V) → V
  | [] => .none
  | (a, b) :: l => if eqV a k = true then b else dictGet k l
def dictPut (k v : V) : List (V × V) → List (V × V)
  | [] => [(k, v)]
  | (a, b) :: l => if eqV a k = true then (a, v) :: l else (a, b) :: dictPut k v l
section
variable (disk : Disk) (kc : Nat)
def openF (t : T) : Mt V := match disk t with
  | none => raise noFile
  | some f => fun s => (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.byt f.data), top := s.top + 1 })
def readF (k : Nat) (n : Int) : Mt V := fun s => match s.heap k "[]" with
  | some (.byt t) => (.ok (.byt (t.take n.toNat)), { s with heap := s.heap.set k "[]" (.byt (t.drop n.toNat)) })
  | _ => (.error (.named "unmodelled" ""), s)
def cached (f : List (V × V) → V × List (V × V)) : Mt V := fun s => match s.heap kc "[]" with
  | some (.dct l) => (.ok (f l).1, { s with heap := s.heap.set kc "[]" (.dct (f l).2) })
  | _ => (.error (.named "unmodelled" ""), s)
def cacheGet (k : V) : Mt V := fun s => match s.heap kc "[]" with | some (.dct l) => (.ok (dictGet k l), s) | _ => (.error (.named "unmodelled" ""), s)
def statF (t : T) : Mt V := match disk t with | none => raise noFile | some f => pure (.clo "stat" [.int f.mode, .int f.data.length, .int f.mtime])
def callF (n : String) (a : List V) : Mt V := match n, a with
  | "os.stat(_)", [.str t] => statF disk t
  | "stat.S_IFMT(_)", [.int m] => pure (.int (kind m.toNat))
  | "_[_]", [.tup l, .int i] => itemT l i
  | "open(_, _)", [.str t, .str _] => openF disk t
  | "_.__enter__()", [x] => pure x
  | "_.__exit__()", [_] => pure .none
  | "_.__exit__(error)", [_] => pure .none
  | "_.read(_)", [.obj k, .int n] => readF k n
  | "_cache.get(_)", [k] => cacheGet kc k
  | "clear_cache()", [] => cached kc fun _ => (.none, [])
  | "_cache[_] = _", [k, v] => cached kc fun l => (.none, dictPut k v l)
  | _, _ => lost
def attrF : String → V → Mt V
  | "st_mode", .clo _ [a, _, _] => pure a
  | "st_size", .clo _ [_, a, _] => pure a
  | "st_mtime", .clo _ [_, _, a] => pure a
  | _, _ => lost
def testF (n : String) (a : List V) : Mt Bool := match n, a with
  | "_ != _", [a, b] => pure (!eqV a b)
  | "_ == _", [a, b] => pure (eqV a b)
  | _, _ => lost
def cacheLen (n : String) (_ : List V) : Mt Int := if n = "len(_cache)" then fun s => match s.heap kc "[]" with | some (.dct l) => (.ok (l.length : Int), s) | _ => (.error (.named "unmodelled" ""), s) else lost
def fileW (call : String → List V → Mt V) : World St V := { world call with attr := attrF, test := testF, num := cacheLen kc }
def d1 : World St V := fileW kc (callF disk kc)
def call3 (n : Nat) (m : String) (a : List V) : Mt V := match m, a with
  | "_sig(_)", [x] => Fc.sig (d1 disk kc) x
  | "_do_cmp(_, _)", [a, b] => Fc.doCmp (d1 disk kc) n a b
  | m, a => callF disk kc m a
def d2 (n : Nat) : World St V := fileW kc (call3 disk kc n)
end

rtable callF
rtable testF
rtable attrF
section
variable (disk : Disk) (kc : Nat) (c : String → List V → Mt V)
@[rrun] theorem g_none : (fileW kc c).none = .none := rfl
@[rrun] theorem g_bool : (fileW kc c).bool = .bool := rfl
@[rrun] theorem g_int : (fileW kc c).int = .int := rfl
@[rrun] theorem g_str : (fileW kc c).str = .str := rfl
@[rrun] theorem g_tup : (fileW kc c).tup = .tup := rfl
@[rrun] theorem g_isNone : (fileW kc c).isNone = isNoneV := rfl
@[rrun] theorem g_attr : (fileW kc c).attr = attrF := rfl
@[rrun] theorem g_call : (fileW kc c).call = c := rfl
@[rrun] theorem g_test : (fileW kc c).test = testF := rfl
@[rrun] theorem g_num : (fileW kc c).num = cacheLen kc := rfl
@[rrun] theorem g_truth (v : V) : (fileW kc c).truth v = pure (truthV v) := rfl
end
@[rrun] theorem readF_run (k : Nat) (n : Int) (s : St) : readF k n s = match s.heap k "[]" with
  | some (.byt t) => (.ok (.byt (t.take n.toNat)), { s with heap := s.heap.set k "[]" (.byt (t.drop n.toNat)) })
  | _ => (.error (.named "unmodelled" ""), s) := rfl

/-! ### `_do_cmp` -/

/-- `_do_cmp(p, q)`: True if the files have the same bytes, else False, and FileNotFoundError if one is not there. The objects that were there are as before. -/
def BytesLaw (g : Disk → Nat → Nat → V → V → Mt V) : Prop := ∀ (disk : Disk) (kc n : Nat) (s : St) (p q : T), kc < s.top →
  (∀ a b, disk p = some a → disk q = some b → a.data.length < n → ∃ h, see (g disk kc n (.str p) (.str q) s) = (.ok (.bool (decide (a.data = b.data))), h) ∧ ∀ k x, k < s.top → h k x = s.heap k x) ∧
  ((disk p = none ∨ disk q = none) → (see (g disk kc n (.str p) (.str q) s)).1 = .error noFile)
def BytesReal : Prop := BytesLaw fun disk kc n => Fc.doCmp (d1 disk kc) n
theorem byt_eq (a b : T) : eqV (.byt a) (.byt b) = decide (a = b) := by rw [Bool.eq_iff_iff, eqV_iff]; simp
theorem read_loop (disk : Disk) (kc i j : Nat) (hij : i ≠ j) : ∀ (n : Nat) (a b : T) (s : St), a.length < n → s.heap i "[]" = some (.byt a) → s.heap j "[]" = some (.byt b) →
    ∃ s', Fc.readBoth (d1 disk kc) n (.obj i) (.obj j) s = (.ok (.bool (decide (a = b))), s') ∧ ∀ k x, k ≠ i → k ≠ j → s'.heap k x = s.heap k x
  | 0, _, _, _, hn, _, _ => absurd hn (by omega)
  | n + 1, a, b, s, hn, h1, h2 => by
    let s1 : St := { s with heap := (s.heap.set i "[]" (.byt (a.drop 8192))).set j "[]" (.byt (b.drop 8192)) }
    have hs : ∀ k x, k ≠ i → k ≠ j → s1.heap k x = s.heap k x := fun k x h h' => by simp [s1, Heap.set, h, h']
    have h3 : (s.heap.set i "[]" (.byt (a.drop 8192))) j "[]" = some (.byt b) := by simp [Heap.set, Ne.symm hij, h2]
    unfold Fc.readBoth Tb.whileX d1
    have ht : (8192 : Int).toNat = 8192 := rfl
    simp only [bind_run]
    go [h1, h3, ht, byt_eq]
    by_cases h : a.take 8192 = b.take 8192
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
      by_cases he : b.take 8192 = []
      · have hb : b = [] := by cases b with | nil => rfl | cons c b => simp at he
        have ha : a = [] := by rw [he] at h; cases a with | nil => rfl | cons c b => simp at h
        subst ha hb
        exact ⟨s1, by go [List.take_nil, List.isEmpty_nil]; simp [s1], hs⟩
      · have he' : (b.take 8192).isEmpty = false := by simpa using he
        have hl : (a.drop 8192).length < n := by
          have : a ≠ [] := by rintro rfl; exact he (by rw [← h]; rfl)
          have := List.length_pos_iff.2 this
          rw [List.length_drop]; omega
        obtain ⟨s', e, e2⟩ := read_loop disk kc i j hij n (a.drop 8192) (b.drop 8192) s1 hl (by simp [s1, Heap.set, hij]) (by simp [s1, Heap.set])
        have hab : (a.drop 8192 = b.drop 8192) ↔ a = b := ⟨fun h' => by rw [← List.take_append_drop 8192 a, h, h', List.take_append_drop], fun h => by rw [h]⟩
        refine ⟨s', ?_, fun k x h h' => by rw [e2 k x h h', hs k x h h']⟩
        rw [decide_eq_decide.2 hab] at e
        go [he']; exact e
    · have : a ≠ b := fun e => h (by rw [e])
      simp only [h, decide_false, Bool.not_false, if_true]
      exact ⟨s1, by go []; simp [this, s1], hs⟩
theorem bytes_run (disk : Disk) (kc n : Nat) (s : St) (p q : T) (a b : File) (ha : disk p = some a) (hb : disk q = some b) (hn : a.data.length < n) :
    ∃ s', Fc.doCmp (d1 disk kc) n (.str p) (.str q) s = (.ok (.bool (decide (a.data = b.data))), s') ∧ ∀ k x, k < s.top → s'.heap k x = s.heap k x := by
  let s1 : St := { s with heap := (s.heap.set s.top "[]" (.byt a.data)).set (s.top + 1) "[]" (.byt b.data), top := s.top + 1 + 1 }
  obtain ⟨s', e, e2⟩ := read_loop disk kc s.top (s.top + 1) (by omega) n a.data b.data s1 hn (by simp [s1, Heap.set]) (by simp [s1, Heap.set])
  refine ⟨s', ?_, fun k x hk => by rw [e2 k x (by omega) (by omega)]; simp [s1, Heap.set, show k ≠ s.top by omega, show k ≠ s.top + 1 by omega]⟩
  have o1 : ∀ s : St, (d1 disk kc).call "open(_, _)" [.str p, .str (cs "rb")] s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.byt a.data), top := s.top + 1 }) := fun s => by show openF disk p s = _; unfold openF; rw [ha]
  have o2 : ∀ s : St, (d1 disk kc).call "open(_, _)" [.str q, .str (cs "rb")] s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.byt b.data), top := s.top + 1 }) := fun s => by show openF disk q s = _; unfold openF; rw [hb]
  have en : ∀ (x : V) (s : St), (d1 disk kc).call "_.__enter__()" [x] s = (.ok x, s) := fun _ _ => rfl
  have ex : ∀ (x : V) (s : St), (d1 disk kc).call "_.__exit__()" [x] s = (.ok .none, s) := fun _ _ => rfl
  have wi : ∀ (m r : V) (body : V → Mt V) (s t : St), body m s = (.ok r, t) → Fc.withX (d1 disk kc) m body s = (.ok r, t) := by
    intro m r body s t h
    unfold Fc.withX; rw [bind_run, en]; dsimp only
    rw [bind_run]
    have : tryX (do return some (← body m)) (fun e => some (do
      let t ← (d1 disk kc).truth (← (d1 disk kc).call "_.__exit__(error)" [m])
      if t = true then return none else raise e)) s = (.ok (some r), t) := by unfold tryX; rw [bind_run, h]; rfl
    rw [this]; dsimp only; rw [bind_run, ex]; rfl
  unfold Fc.doCmp
  rw [bind_run]; erw [o1]; dsimp only
  refine wi _ _ _ _ _ ?_
  rw [bind_run]; erw [o2]; dsimp only
  exact wi _ _ _ _ _ e
theorem bytesReal_proven : BytesReal := by
  intro disk kc n s p q hk
  refine ⟨fun a b ha hb hn => ?_, fun h => ?_⟩
  · obtain ⟨s', e, e2⟩ := bytes_run disk kc n s p q a b ha hb hn
    exact ⟨s'.heap, by dsimp only; rw [e]; rfl, e2⟩
  · dsimp only
    cases ha : disk p with
    | none =>
      have : Fc.doCmp (d1 disk kc) n (.str p) (.str q) s = (.error noFile, s) := by
        have o1 : (d1 disk kc).call "open(_, _)" [.str p, .str (cs "rb")] s = (.error noFile, s) := by show openF disk p s = _; unfold openF; rw [ha]; rfl
        unfold Fc.doCmp; rw [bind_run]; erw [o1]
      rw [this]; rfl
    | some a =>
      have hb : disk q = none := by rcases h with h | h; rw [ha] at h; cases h; exact h
      have : ∃ t, Fc.doCmp (d1 disk kc) n (.str p) (.str q) s = (.error noFile, t) := by
        refine ⟨{ s with heap := s.heap.set s.top "[]" (.byt a.data), top := s.top + 1 }, ?_⟩
        have o1 : (d1 disk kc).call "open(_, _)" [.str p, .str (cs "rb")] s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.byt a.data), top := s.top + 1 }) := by show openF disk p s = _; unfold openF; rw [ha]
        have o2 : ∀ s : St, (d1 disk kc).call "open(_, _)" [.str q, .str (cs "rb")] s = (.error noFile, s) := fun s => by show openF disk q s = _; unfold openF; rw [hb]; rfl
        have en : ∀ (x : V) (s : St), (d1 disk kc).call "_.__enter__()" [x] s = (.ok x, s) := fun _ _ => rfl
        unfold Fc.doCmp; rw [bind_run]; erw [o1]; dsimp only
        unfold Fc.withX; rw [bind_run, en]; dsimp only
        rw [bind_run]; unfold tryX; dsimp only
        rw [bind_run, bind_run]; erw [o2]; rfl
      obtain ⟨t, this⟩ := this; rw [this]; rfl

/-! ### `cmp` -/

def keyV (p q : T) (a b : File) : V := .tup [.str p, .str q, sigV a, sigV b]
/-- The two files have the same type, size and time. -/
def Twin (a b : File) : Prop := a.data.length = b.data.length ∧ a.mtime = b.mtime
instance (a b : File) : Decidable (Twin a b) := inferInstanceAs (Decidable (_ ∧ _))
def shallowB (sh : Option V) : Bool := truthV (sh.getD (.bool true))
/-- `cmp(p, q, shallow)`: True just if both files are regular, and they have the same bytes or, with `shallow` true (or not given), the same size and time. For this the cache must hold for the pair with its two signatures nothing or whether the bytes are the same, as an earlier call leaves it. The cache changes only if the bytes were compared: then it has the answer too, and has lost all others if they were more than 100. No other object that was there changes. A file that is not there is a FileNotFoundError. -/
def SameLaw (g : Disk → Nat → Nat → V → V → Option V → Mt V) : Prop := ∀ (disk : Disk) (kc n : Nat) (s : St) (p q : T) (sh : Option V) (l : List (V × V)), kc < s.top → s.heap kc "[]" = some (.dct l) →
  (∀ a b, disk p = some a → disk q = some b → a.data.length < n → (dictGet (keyV p q a b) l = .none ∨ dictGet (keyV p q a b) l = .bool (decide (a.data = b.data))) →
    ∃ h, see (g disk kc n (.str p) (.str q) sh s) = (.ok (.bool (decide (a.regular ∧ b.regular ∧ (a.data = b.data ∨ shallowB sh = true ∧ Twin a b)))), h) ∧
      (∀ k x, k < s.top → (k, x) ≠ (kc, "[]") → h k x = s.heap k x) ∧
      h kc "[]" = some (.dct (if a.regular ∧ b.regular ∧ ¬(shallowB sh = true ∧ Twin a b) ∧ a.data.length = b.data.length ∧ isNoneV (dictGet (keyV p q a b) l) = true then dictPut (keyV p q a b) (.bool (decide (a.data = b.data))) (if l.length > 100 then [] else l) else l))) ∧
  ((disk p = none ∨ disk q = none) → see (g disk kc n (.str p) (.str q) sh s) = (.error noFile, s.heap))
def SameReal : Prop := SameLaw fun disk kc n => Fc.cmp (d2 disk kc n)
theorem sig_run (disk : Disk) (kc n : Nat) (p : T) (a : File) (h : disk p = some a) (s : St) : ((d2 disk kc n).call "os.stat(_)" [.str p] >>= fun x => (d2 disk kc n).call "_sig(_)" [x]) s = (.ok (sigV a), s) := by
  have h1 : (d2 disk kc n).call "os.stat(_)" [.str p] = pure (.clo "stat" [.int a.mode, .int a.data.length, .int a.mtime]) := by show statF disk p = _; unfold statF; rw [h]
  rw [bind_run, h1]; dsimp only [pure_run]
  show Fc.sig (d1 disk kc) (.clo "stat" [.int a.mode, .int a.data.length, .int a.mtime]) s = _
  unfold Fc.sig d1; go []; rfl
theorem irregular_run (disk : Disk) (kc n : Nat) (a : File) (s : St) : Fc.irregular (d2 disk kc n) (sigV a) s = (.ok (decide ¬a.regular), s) := by
  have : Fc.irregular (d2 disk kc n) (sigV a) s = (.ok (!eqV (.int (kind a.mode)) (.int 0o100000)), s) := rfl
  rw [this]; congr 2; rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, Ne, eqV_iff, decide_eq_true_iff]
  unfold File.regular; simp; omega
theorem sig_eq (a b : File) (h : kind a.mode = kind b.mode) : eqV (sigV a) (sigV b) = decide (Twin a b) := by
  rw [Bool.eq_iff_iff, eqV_iff, decide_eq_true_iff]; unfold sigV Twin; simp [h]; intro _; omega
theorem pick {α β : Type} (c : Prop) [Decidable c] (m m' : Mt α) (f : α → Mt β) : (if c then m >>= f else m' >>= f) = (if c then m else m') >>= f := by split <;> rfl
theorem sameReal_proven : SameReal := by
  intro disk kc n s p q sh l hk hl
  dsimp only
  refine ⟨fun a b ha hb hn hc => ?_, fun h => ?_⟩
  · unfold Fc.cmp
    have e1 : ∀ {α : Type} (f : V → Mt α) (p : T) (a : File), disk p = some a → ((d2 disk kc n).call "os.stat(_)" [.str p] >>= fun x => ((d2 disk kc n).call "_sig(_)" [x] >>= f)) s = f (sigV a) s := by
      intro α f p a h
      have := sig_run disk kc n p a h s
      rw [bind_run] at this ⊢
      have h1 : (d2 disk kc n).call "os.stat(_)" [.str p] s = (.ok (.clo "stat" [.int a.mode, .int a.data.length, .int a.mtime]), s) := by show statF disk p s = _; unfold statF; rw [h]; rfl
      rw [h1] at this ⊢; dsimp only at this ⊢; rw [bind_run, this]
    rw [e1 _ p a ha, e1 _ q b hb, bind_run, irregular_run]; dsimp only
    by_cases ra : a.regular
    · simp only [ra, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [bind_run, irregular_run]; dsimp only
      by_cases rb : b.regular
      · simp only [rb, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, true_and]
        have hki : kind a.mode = kind b.mode := by rw [show kind a.mode = _ from ra, show kind b.mode = _ from rb]
        rw [bind_run, show (d2 disk kc n).truth (sh.getD ((d2 disk kc n).bool true)) s = (.ok (shallowB sh), s) from rfl]; dsimp only
        have e2 : (if shallowB sh = true then (d2 disk kc n).test "_ == _" [sigV a, sigV b] else pure false) s = (.ok (decide (shallowB sh = true ∧ Twin a b)), s) := by
          split
          · rename_i h; show ((.ok (eqV (sigV a) (sigV b)), s) : Out PyExc St Bool) = _; rw [sig_eq a b hki]; simp [h]
          · rename_i h; simp [h]; rfl
        rw [pick, bind_run, e2]; dsimp only
        by_cases ht : shallowB sh = true ∧ Twin a b
        · simp only [ht, decide_true, if_true, and_true, not_true_eq_false, false_and, if_false, or_true]
          exact ⟨s.heap, rfl, fun _ _ _ _ => rfl, hl⟩
        · simp only [ht, decide_false, Bool.false_eq_true, if_false, or_false, not_false_eq_true, true_and]
          have e3 : ∀ {α : Type} (f : Bool → Mt α), ((d2 disk kc n).call "_[_]" [sigV a, (d2 disk kc n).int 1] >>= fun x => ((d2 disk kc n).call "_[_]" [sigV b, (d2 disk kc n).int 1] >>= fun y => ((d2 disk kc n).test "_ != _" [x, y] >>= f))) s = f (decide (a.data.length ≠ b.data.length)) s := by
            intro α f
            have : (!eqV (.int a.data.length) (.int b.data.length)) = decide (a.data.length ≠ b.data.length) := by
              rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, Ne, eqV_iff, decide_eq_true_iff]; simp; omega
            rw [← this]; rfl
          rw [e3]
          by_cases hlen : a.data.length = b.data.length
          · simp only [hlen, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, true_and]
            have e4 : (d2 disk kc n).call "_cache.get(_)" [(d2 disk kc n).tup [.str p, .str q, sigV a, sigV b]] s = (.ok (dictGet (keyV p q a b) l), s) := by
              show cacheGet kc _ s = _; unfold cacheGet; rw [hl]; rfl
            rw [bind_run, e4]; dsimp only
            rcases hc with hc | hc
            · rw [hc]
              obtain ⟨s1, e, e5⟩ := bytes_run disk kc n s p q a b ha hb (by omega)
              have hl1 : s1.heap kc "[]" = some (.dct l) := by rw [e5 _ _ hk, hl]
              simp only [show (d2 disk kc n).isNone .none = true from rfl, show isNoneV .none = true from rfl, Bool.true_eq_false, if_false, if_true]
              rw [bind_run, show (d2 disk kc n).call "_do_cmp(_, _)" [.str p, .str q] s = _ from e]; dsimp only
              have e6 : (d2 disk kc n).num "len(_cache)" [] s1 = (.ok (l.length : Int), s1) := by
                show cacheLen kc "len(_cache)" [] s1 = _; rw [show cacheLen kc "len(_cache)" [] = _ from if_pos rfl]; dsimp only; rw [hl1]
              rw [bind_run, e6]; dsimp only
              let l' := if l.length > 100 then [] else l
              have e7 : ∃ s2, (if (l.length : Int) > 100 then (d2 disk kc n).call "clear_cache()" [] else pure (d2 disk kc n).none) s1 = (.ok .none, s2) ∧ s2.heap kc "[]" = some (.dct l') ∧ ∀ k x, (k, x) ≠ (kc, "[]") → s2.heap k x = s1.heap k x := by
                by_cases h : l.length > 100
                · refine ⟨{ s1 with heap := s1.heap.set kc "[]" (.dct []) }, ?_, by simp [Heap.set, l', h], fun k x hx => ?_⟩
                  · rw [if_pos (by omega)]; show cached kc _ s1 = _; unfold cached; rw [hl1]
                  · have : ¬(k = kc ∧ x = "[]") := fun ⟨h, h'⟩ => hx (by rw [h, h'])
                    simp [Heap.set, this]
                · exact ⟨s1, by rw [if_neg (by omega)]; rfl, by simp [l', h, hl1], fun _ _ _ => rfl⟩
              obtain ⟨s2, e7, e8, e9⟩ := e7
              rw [pick, bind_run, e7]; dsimp only
              have e10 : (d2 disk kc n).call "_cache[_] = _" [(d2 disk kc n).tup [.str p, .str q, sigV a, sigV b], .bool (decide (a.data = b.data))] s2 = (.ok .none, { s2 with heap := s2.heap.set kc "[]" (.dct (dictPut (keyV p q a b) (.bool (decide (a.data = b.data))) l')) }) := by
                show cached kc _ s2 = _; unfold cached; rw [e8]; rfl
              rw [bind_run, e10]
              have e11 : ∀ k x, k < s.top → (k, x) ≠ (kc, "[]") → (s2.heap.set kc "[]" (.dct (dictPut (keyV p q a b) (.bool (decide (a.data = b.data))) l'))) k x = s.heap k x := by
                intro k x hx hx'
                have : ¬(k = kc ∧ x = "[]") := fun ⟨h, h'⟩ => hx' (by rw [h, h'])
                rw [← e5 k x hx, ← e9 k x hx']; simp only [Heap.set, if_neg this]
              have e12 : (s2.heap.set kc "[]" (.dct (dictPut (keyV p q a b) (.bool (decide (a.data = b.data))) l'))) kc "[]" = some (.dct (dictPut (keyV p q a b) (.bool (decide (a.data = b.data))) l')) := by simp [Heap.set]
              exact ⟨_, rfl, e11, e12⟩
            · rw [hc]
              exact ⟨s.heap, rfl, fun _ _ _ _ => rfl, hl⟩
          · have : a.data ≠ b.data := fun h => hlen (by rw [h])
            simp only [hlen, this, ne_eq, not_false_eq_true, decide_true, if_true, false_and, if_false, decide_false]
            exact ⟨s.heap, rfl, fun _ _ _ _ => rfl, hl⟩
      · simp only [rb, not_false_eq_true, decide_true, if_true, false_and, and_false, if_false, decide_false]
        exact ⟨s.heap, rfl, fun _ _ _ _ => rfl, hl⟩
    · simp only [ra, not_false_eq_true, decide_true, if_true, false_and, if_false, decide_false]
      exact ⟨s.heap, rfl, fun _ _ _ _ => rfl, hl⟩
  · have o1 : ∀ p, disk p = none → (d2 disk kc n).call "os.stat(_)" [.str p] s = (.error noFile, s) := fun p h => by show statF disk p s = _; unfold statF; rw [h]; rfl
    unfold Fc.cmp
    cases ha : disk p with
    | none => rw [bind_run, o1 p ha]; rfl
    | some a =>
      have hb : disk q = none := by rcases h with h | h; rw [ha] at h; cases h; exact h
      have e := sig_run disk kc n p a ha s
      rw [bind_run] at e ⊢
      have h1 : (d2 disk kc n).call "os.stat(_)" [.str p] s = (.ok (.clo "stat" [.int a.mode, .int a.data.length, .int a.mtime]), s) := by show statF disk p s = _; unfold statF; rw [ha]; rfl
      rw [h1] at e ⊢; dsimp only at e ⊢; rw [bind_run, e]; dsimp only; rw [bind_run, o1 q hb]; rfl
end PyLean.TextLibs.Rt.Fr
