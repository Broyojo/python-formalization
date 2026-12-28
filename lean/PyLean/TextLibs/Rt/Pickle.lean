import PyLean.TextLibs.Rt.Record2
import PyLean.TextLibs.Rt.LogWrong

/-! `SocketHandler.makePickle`, Lib/logging/handlers.py, on actual values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### `makePickle` -/

def dget (k : T) (l : List (V × V)) : Option V := dictGetT k l
def dset (k : T) (v : V) : List (V × V) → List (V × V)
  | [] => [(.str k, v)]
  | (.str a, b) :: l => if a = k then (.str a, v) :: l else (.str a, b) :: dset k v l
  | p :: l => p :: dset k v l
def ddel (k : T) (l : List (V × V)) : List (V × V) := l.filter fun p => match p.1 with | .str a => decide (a ≠ k) | _ => true
def onDict (k : Nat) (f : List (V × V) → List (V × V)) : Mv V := fun s => match s.heap k "[]" with
  | some (.dct l) => (.ok .none, { s with heap := s.heap.set k "[]" (.dct (f l)) })
  | _ => (.error (.exc "unmodelled" []), s)
@[rrun] theorem onDict_run (k : Nat) (f : List (V × V) → List (V × V)) (s : St) : onDict k f s = match s.heap k "[]" with
  | some (.dct l) => (.ok .none, { s with heap := s.heap.set k "[]" (.dct (f l)) })
  | _ => (.error (.exc "unmodelled" []), s) := rfl
def copyDict (l : List (V × V)) : Mv V := fun s => (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.dct l), top := s.top + 1 })
@[rrun] theorem copyDict_run (l : List (V × V)) (s : St) : copyDict l s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.dct l), top := s.top + 1 }) := rfl
def dumpM (dump : List (V × V) → T) (k : Nat) : Mv V := fun s => match s.heap k "[]" with
  | some (.dct l) => (.ok (.byt (dump l)), s)
  | _ => (.error (.exc "unmodelled" []), s)
@[rrun] theorem dumpM_run (dump : List (V × V) → T) (k : Nat) (s : St) : dumpM dump k s = match s.heap k "[]" with
  | some (.dct l) => (.ok (.byt (dump l)), s)
  | _ => (.error (.exc "unmodelled" []), s) := rfl
/-- `struct.pack('>L', n)` -/
def pack4 (n : Int) : Mv V := if 0 ≤ n ∧ n < 2 ^ 32 then pure (.byt [n.toNat / 2 ^ 24, n.toNat / 2 ^ 16 % 256, n.toNat / 2 ^ 8 % 256, n.toNat % 256]) else raise (.exc "error" [.str (cs "'L' format requires 0 <= number <= 4294967295")])
def formatted (g : List (V × V) → List (V × V)) (k : Nat) : Mv V := fun s => match s.heap k "__dict__" with
  | some (.dct l) => (.ok (.str []), { s with heap := s.heap.set k "__dict__" (.dct (g l)) })
  | _ => (.error (.exc "unmodelled" []), s)
@[rrun] theorem formatted_run (g : List (V × V) → List (V × V)) (k : Nat) (s : St) : formatted g k s = match s.heap k "__dict__" with
  | some (.dct l) => (.ok (.str []), { s with heap := s.heap.set k "__dict__" (.dct (g l)) })
  | _ => (.error (.exc "unmodelled" []), s) := rfl
/-- `dump d` is what `pickle.dumps(d, 1)` gives for the dict `d`; `msg` the text of `record.getMessage()`; `g` what `self.format(record)` does to the attributes of the record. -/
def pickT (pack : Int → Mv V) (dump : List (V × V) → T) (msg : T) (g : List (V × V) → List (V × V)) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.format(_)", [_, .obj k] => some (formatted g k)
  | "dict(_)", [.dct l] => some (copyDict l)
  | "_.getMessage()", [_] => some (pure (.str msg))
  | "_[_] = _", [.obj d, .str k, v] => some (onDict d (dset k v))
  | "_.pop(_, _)", [.obj d, .str k, _] => some (onDict d (ddel k))
  | "pickle.dumps(_, _)", [.obj d, .int 1] => some (dumpM dump d)
  | "struct.pack(_, _)", [.str f, .int n] => some (pack n)
  | "_ + _", [.byt a, .byt b] => some (pure (.byt (a ++ b)))
  | _, _ => none
rtable pickT
abbrev Wk0 (pack : Int → Mv V) (dump : List (V × V) → T) (msg : T) (g : List (V × V) → List (V × V)) : World St V := vW (also (pickT pack dump msg g) base) cmps
abbrev Wk1 := Wk0 pack4
/-- The number that bytes stand for, the first one the highest -/
def big : T → Nat := List.foldl (fun n b => 256 * n + b) 0
/-- `makePickle(record)`: four bytes and then `t`, where the four bytes are, the highest first, the length of `t`, and `t` is the pickle of a new dict: `msg` is the whole message in it, `args` and `exc_info` are None, there is no `message`, and every other attribute of the record is as in the record. If `exc_info` is true, the record was formatted first, and its attributes are those after that; else the record is as before. A pickle of 2**32 bytes or more is a struct.error. -/
def PickleUpTo (N : Nat) (f : (List (V × V) → T) → T → (List (V × V) → List (V × V)) → V × V → Mv V) : Prop := ∀ dump msg g (s : St) (j k : Nat) (i : V) (l : List (V × V)), k < s.top → s.heap k "exc_info" = some i → s.heap k "__dict__" = some (.dct l) → (∀ q, i ≠ .obj q) →
  let l' := if truthV i = true then g l else l
  ∃ d : List (V × V), dget (cs "msg") d = some (.str msg) ∧ dget (cs "args") d = some .none ∧ dget (cs "exc_info") d = some .none ∧ dget (cs "message") d = none ∧
    (∀ n, n ≠ cs "msg" → n ≠ cs "args" → n ≠ cs "exc_info" → n ≠ cs "message" → dget n d = dget n l') ∧
    ((dump d).length < N → ∃ p h, see (f dump msg g (.obj j, .obj k) s) = (.ok (.byt (p ++ dump d)), h) ∧ p.length = 4 ∧ (∀ b ∈ p, b < 256) ∧ big p = (dump d).length ∧ h k "__dict__" = some (.dct l') ∧ ∀ q n, q < s.top → (q, n) ≠ (k, "__dict__") → h q n = s.heap q n) ∧
    (N ≤ (dump d).length → (f dump msg g (.obj j, .obj k) s).1 = .error (.exc "error" [.str (cs "'L' format requires 0 <= number <= 4294967295")]))
def PickleLaw := PickleUpTo (2 ^ 32)
def PickleReal : Prop := PickleLaw fun dump msg g => Lh.makePickle (Wk1 dump msg g)
theorem dget_set (k n : T) (v : V) : ∀ l : List (V × V), dget n (dset k v l) = if n = k then some v else dget n l
  | [] => by by_cases h : n = k; subst h; simp [dset, dget, dictGetT]; simp [dset, dget, dictGetT, h, Ne.symm h]
  | (a, b) :: l => by
    have ih := dget_set k n v l
    unfold dget at ih ⊢
    cases a <;> simp only [dset, dictGetT] <;> try exact ih
    rename_i a
    by_cases h : a = k
    · subst h; rw [if_pos rfl]; simp only [dictGetT]
      by_cases h' : a = n
      · subst h'; simp
      · simp [h', Ne.symm h']
    · rw [if_neg h]; simp only [dictGetT]
      by_cases h' : a = n
      · subst h'; simp [h]
      · simp only [h', if_false]; exact ih
theorem dget_del (k n : T) : ∀ l : List (V × V), dget n (ddel k l) = if n = k then none else dget n l
  | [] => by simp [ddel, dget, dictGetT]
  | (a, b) :: l => by
    have ih := dget_del k n l
    unfold dget ddel at ih ⊢
    rw [List.filter_cons]
    cases a <;> simp only [dictGetT, if_true] <;> try exact ih
    rename_i a
    by_cases h : a = k
    · subst h; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]; rw [ih]
      by_cases h' : n = a
      · simp [h']
      · simp [h', Ne.symm h']
    · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true, dictGetT]
      by_cases h' : a = n
      · subst h'; simp [h]
      · simp only [h', if_false]; exact ih
theorem big_pack (n : Nat) (h : n < 2 ^ 32) : big [n / 2 ^ 24, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256] = n := by
  unfold big; simp only [List.foldl_cons, List.foldl_nil]; omega
theorem pack_ok (n : Nat) (h : n < 2 ^ 32) (s : St) : pack4 n s = (.ok (.byt [n / 2 ^ 24, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]), s) := by
  unfold pack4; rw [if_pos ⟨Int.natCast_nonneg n, by exact_mod_cast h⟩, Int.toNat_natCast]; exact pure_run _ _
theorem pack_bad (n : Nat) (h : 2 ^ 32 ≤ n) (s : St) : pack4 n s = (.error (.exc "error" [.str (cs "'L' format requires 0 <= number <= 4294967295")]), s) := by
  unfold pack4; rw [if_neg (fun h' => absurd h'.2 (Int.not_lt.2 (by exact_mod_cast h)))]; exact raise_run _ _
theorem pack_small (n : Nat) (h : n < 2 ^ 32) : ∀ b ∈ [n / 2 ^ 24, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256], b < 256 := by
  intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
theorem keys_ne : cs "msg" ≠ cs "message" ∧ cs "args" ≠ cs "message" ∧ cs "exc_info" ≠ cs "message" ∧ cs "msg" ≠ cs "args" ∧ cs "msg" ≠ cs "exc_info" ∧ cs "args" ≠ cs "exc_info" := by decide
/-- The dict that is pickled -/
def sent (msg : T) (l : List (V × V)) : List (V × V) := ddel (cs "message") (dset (cs "exc_info") .none (dset (cs "args") .none (dset (cs "msg") (.str msg) l)))
theorem pickle_run (pack : Int → Mv V) (dump : List (V × V) → T) (msg : T) (g : List (V × V) → List (V × V)) (s : St) (j k : Nat) (i : V) (l l' : List (V × V)) (h1 : s.heap k "exc_info" = some i) (h2 : s.heap k "__dict__" = some (.dct l)) (ht : ∀ s, truthM i s = (.ok (truthV i), s))
  (hl : (if truthV i = true then g l else l) = l') (h0 : Heap) (hh : h0 = if truthV i = true then s.heap.set k "__dict__" (.dct (g l)) else s.heap) :
  ∃ h, (Lh.makePickle (Wk0 pack dump msg g) (.obj j, .obj k) s) = ((pack (dump (sent msg l')).length >>= fun n => (Wk0 pack dump msg g).call "_ + _" [n, .byt (dump (sent msg l'))]) { s with heap := h, top := s.top + 1 }) ∧ (∀ q n, q ≠ s.top → h q n = h0 q n) := by
  refine ⟨((((h0.set s.top "[]" (.dct l')).set s.top "[]" (.dct (dset (cs "msg") (.str msg) l'))).set s.top "[]" (.dct (dset (cs "args") .none (dset (cs "msg") (.str msg) l')))).set s.top "[]" (.dct (dset (cs "exc_info") .none (dset (cs "args") .none (dset (cs "msg") (.str msg) l'))))).set s.top "[]" (.dct (sent msg l')), ?_, fun q n hq => by simp [Heap.set, hq]⟩
  unfold Lh.makePickle
  cases hti : truthV i
  · simp only [hti, Bool.false_eq_true, if_false] at hl; subst hl
    simp only [hh, hti, Bool.false_eq_true, if_false]
    run [h1, h2, ht, hti, sent]
  · simp only [hti, if_true] at hl; subst hl
    simp only [hh, hti, if_true]
    run [h1, h2, ht, hti, sent]
def four (n : Nat) : T := [n / 2 ^ 24, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]
theorem pickle_core (N : Nat) (pack : Int → Mv V) (hok : ∀ (n : Nat) s, n < N → pack n s = (.ok (.byt (four n)), s)) (hbad : ∀ (n : Nat) s, N ≤ n → pack n s = (.error (.exc "error" [.str (cs "'L' format requires 0 <= number <= 4294967295")]), s))
    (hbig : ∀ n, n < N → big (four n) = n) (hsm : ∀ n, n < N → ∀ b ∈ four n, b < 256) : PickleUpTo N fun dump msg g => Lh.makePickle (Wk0 pack dump msg g) := by
  intro dump msg g s j k i l hk h1 h2 hi
  have ht := truth_val i hi
  have hkt : ¬(s.top = k) := by omega
  dsimp only
  generalize hl : (if truthV i = true then g l else l) = l'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := keys_ne
  let d := sent msg l'
  let h0 : Heap := if truthV i = true then s.heap.set k "__dict__" (.dct (g l)) else s.heap
  have h0k : h0 k "__dict__" = some (.dct l') := by simp only [h0]; split at hl <;> rename_i h <;> subst hl <;> simp [h, Heap.set, h2]
  have h0o : ∀ q n, (q, n) ≠ (k, "__dict__") → h0 q n = s.heap q n := by
    intro q n hq; have : ¬(q = k ∧ n = "__dict__") := fun ⟨a, b⟩ => hq (by rw [a, b])
    simp only [h0]; split <;> simp [Heap.set, this]
  have e := pickle_run pack dump msg g s j k i l l' h1 h2 ht hl h0 rfl
  obtain ⟨h, e, e2⟩ := e
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, fun hlen => ?_, fun hlen => ?_⟩
  · simp only [d, sent, dget_del, dget_set, n1, n4, n5, if_true, if_false]
  · simp only [d, sent, dget_del, dget_set, n2, n6, if_true, if_false]
  · simp only [d, sent, dget_del, dget_set, n3, if_true, if_false]
  · simp only [d, sent, dget_del, if_true]
  · intro n a1 a2 a3 a4; simp only [d, sent, dget_del, dget_set, a1, a2, a3, a4, if_false]
  · refine ⟨four (dump d).length, h, ?_, rfl, hsm _ hlen, hbig _ hlen, ?_, fun q n hq hqn => ?_⟩
    · rw [e, bind_run, hok _ _ hlen]; rfl
    · rw [e2 k _ (by omega)]; exact h0k
    · rw [e2 q _ (by omega)]; exact h0o q n hqn
  · rw [e, bind_run, hbad _ _ hlen]
theorem pickleReal_proven : PickleReal := pickle_core (2 ^ 32) pack4 (fun n s h => pack_ok n h s) (fun n s h => pack_bad n h s) (fun n h => big_pack n h) fun n h => pack_small n h

/-! ### Wrong functions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- A pickle that shows the message, `args` and the name, and counts the attributes -/
def shown1 (d : List (V × V)) : T := enc ((dget (cs "msg") d).getD (.int 0)) ++ enc ((dget (cs "args") d).getD (.int 0)) ++ enc ((dget (cs "name") d).getD (.int 0)) ++ enc ((dget (cs "message") d).getD (.int 0)) ++ enc ((dget (cs "exc_info") d).getD (.int 0))
def recP (i : V) : St := stOf [(1, "exc_info", i), (1, "__dict__", .dct [(.str (cs "msg"), .str (cs "%s")), (.str (cs "args"), .int 7), (.str (cs "name"), .str (cs "n")), (.str (cs "exc_info"), i), (.str (cs "message"), .str (cs "x"))])]
def want : T := enc (.str (cs "hi")) ++ enc .none ++ enc (.str (cs "n")) ++ enc (.int 0) ++ enc .none
theorem pickle_at {f : (List (V × V) → T) → T → (List (V × V) → List (V × V)) → V × V → Mv V} (h : PickleLaw f) : gave (see (f shown1 (cs "hi") id (.obj 0, .obj 1) (recP .none))) = 0 :: enc (.byt (0 :: 0 :: 0 :: want.length :: want)) := by
  obtain ⟨d, h1, h2, h3, h4, h5, h6, _⟩ := h shown1 (cs "hi") id (recP .none) 0 1 .none _ (by decide) rfl rfl (by simp)
  have hd : shown1 d = want := by
    unfold shown1; rw [h1, h2, h3, h4, h5 (cs "name") (by decide) (by decide) (by decide) (by decide)]; rfl
  obtain ⟨p, x, e, hp, hb, hn, _⟩ := h6 (by rw [hd]; decide)
  rw [hd] at hn e
  have : p = [0, 0, 0, want.length] := by
    have hw : want.length < 256 := by decide
    revert hn hw; generalize want.length = m; intro hn hw
    match p, hp with
    | [a, b, c, d], _ =>
      unfold big at hn; simp only [List.foldl_cons, List.foldl_nil] at hn
      have h1 : a = 0 := by omega
      have h2 : b = 0 := by omega
      have h3 : c = 0 := by omega
      have h4 : d = m := by omega
      rw [h1, h2, h3, h4]
  rw [e, this]; rfl
def pickOf (F : (List (V × V) → T) → T → List (V × V) → T) : (List (V × V) → T) → T → (List (V × V) → List (V × V)) → V × V → Mv V := fun dump msg _ a => do match ← attrV "__dict__" a.2 with | .dct l => return .byt (F dump msg l) | _ => unmodelled
def pref (t : T) : T := four t.length ++ t
/-- No length; the length in the other byte order; the arguments stay; the message is not put in; `message` stays -/
theorem pickle_wrong : ¬PickleLaw (pickOf fun dump msg l => dump (sent msg l)) ∧ ¬PickleLaw (pickOf fun dump msg l => (four (dump (sent msg l)).length).reverse ++ dump (sent msg l)) ∧ ¬PickleLaw (pickOf fun dump msg l => pref (dump (ddel (cs "message") (dset (cs "exc_info") .none (dset (cs "msg") (.str msg) l))))) ∧
    ¬PickleLaw (pickOf fun dump msg l => pref (dump (ddel (cs "message") (dset (cs "exc_info") .none (dset (cs "args") .none l))))) ∧ ¬PickleLaw (pickOf fun dump msg l => pref (dump (dset (cs "exc_info") .none (dset (cs "args") .none (dset (cs "msg") (.str msg) l))))) :=
  ⟨fun h => no pickle_at h, fun h => no pickle_at h, fun h => no pickle_at h, fun h => no pickle_at h, fun h => no pickle_at h⟩
end PyLean.TextLibs.Rt
