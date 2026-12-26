import PyLean.TextLibs.QuopriLaws
import PyLean.TextLibs.Base64Files

/-!
What `encode`, `decode`, `encodestring` and `decodestring` of `Lib/quopri.py` write and return for files that hold `bytes`.

A file here is any object of any world whose `readline` hands out lines and whose `write` takes them; both can fail at any
call. `fuel` bounds the passes of the loops; the statements hold for every `fuel` above the sizes of the input, so they also
say that the loops end.
-/

namespace PyLean.TextLibs.Quopri.Any

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run)
open PyLean.TextLibs.Base64 (Val BWorld Hdl whileE now now_run runItems atEnd asciiBuf nonAscii)

variable {σ α β : Type}

/-- `P src out s`: in the state `s` the file still has the lines `src` to give, and `out` are the arguments of the calls of
`write` so far. `readline` gives the next line; after the last one it gives `b''`, or raises `e` when `stop = some e`. The
attribute `write` can be read, and call number `k` of it raises `e` when `wr k = some e`. -/
structure LineFile (F : QFiles σ) (P : List (List Nat) → List (List Nat) → σ → Prop) (stop : Option PyExc)
    (wr : Nat → Option PyExc) : Prop where
  readline : ∀ src out s, P src out s → ∃ s', P src.tail out s' ∧ F.readline s = (match src with
    | [] => atEnd stop
    | l :: _ => .ok (.bytes l), s')
  write : ∀ src out s, P src out s → ∃ w s1, F.writer s = (.ok w, s1) ∧ ∀ b, ∃ s2, P src (out ++ [b]) s2 ∧
    F.write w (.bytes b) s1 = (match wr out.length with
      | none => .ok ()
      | some e => .error e, s2)

/-! ### `encode` -/

/-- What one byte of a line becomes: `=` and two digits for `=`, for a byte outside 32 to 126, for a tab or a space when `q`,
and for `_` when `h`; and otherwise the byte itself, but `_` for a space when `h`. -/
def codeByte (q h : Bool) (c : Nat) : List Nat :=
  if (if c = 32 ∨ c = 9 then q = true else c = 61 ∨ c < 32 ∨ 126 < c ∨ (c = 95 ∧ h = true)) then
    [61, upperDigit (c / 16), upperDigit (c % 16)]
  else if c = 32 ∧ h = true then [95] else [c]

/-- The newline at the end of a line, and the line without it. -/
def nlOf (l : List Nat) : List Nat := if l.getLast? = some 10 then [10] else []
def bodyOf (l : List Nat) : List Nat := if l.getLast? = some 10 then l.dropLast else l

/-- The encoded line, before it is cut. -/
def coded (q h : Bool) (l : List Nat) : List Nat := (bodyOf l).flatMap (codeByte q h)

/-- An encoded line `t` is cut into pieces of 75 characters and a last one of 2 to 76, or of 0 to 76 when it is the only one:
the pieces before the last, and the last. -/
def softPieces (t : List Nat) : List (List Nat) := (List.range ((t.length - 2) / 75)).map fun i => (t.drop (75 * i)).take 75
def lastPiece (t : List Nat) : List Nat := t.drop (75 * ((t.length - 2) / 75))

/-- The arguments of the calls of `write` for these lines, in order: for each line its soft pieces, each with `=` and a newline
at the end, and its last piece. The last piece of every line but the last gets a newline, whether the line had one or not;
that of the last line gets the newline that the line had, and is not written at all when `readline` fails (`failed`). At the
end of every piece a space or a tab is quoted, and so is a `.` that is the whole piece (`guardEnd`). -/
def encItems (q h failed : Bool) : List (List Nat) → List (List Nat)
  | [] => []
  | l :: ls => (softPieces (coded q h l)).map (fun p => guardEnd p ++ [61, 10]) ++
    (match ls with
      | [] => if failed then [] else [guardEnd (lastPiece (coded q h l)) ++ nlOf l]
      | _ => (guardEnd (lastPiece (coded q h l)) ++ [10]) :: encItems q h failed ls)

/-- The lines before the first empty one, and whether `readline` fails before one comes. -/
def linesOf (src : List (List Nat)) : List (List Nat) := src.takeWhile (· ≠ [])
def failOf (stop : Option PyExc) (src : List (List Nat)) : Option PyExc := if [] ∈ src then none else stop

/-- The pure-Python `encode` on a file: the calls of `write` are those of `encItems`, up to and including the first that
raises. Its outcome is the exception of that call, or that of `readline`, or `None`. The flags are values of built-in types. -/
def EncodeFileLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (P : List (List Nat) → List (List Nat) → σ → Prop) (stop : Option PyExc)
    (wr : Nat → Option PyExc) (q : Val) (h : Option Val) (fuel : Nat) (src out : List (List Nat)) (s : σ),
    LineFile F P stop wr → q.exact = true → (h.getD (.bool false)).exact = true → P src out s →
    (∀ l ∈ src, (∀ x ∈ l, x < 256) ∧ l.length < fuel) → src.length < fuel →
    let r := runItems wr (failOf stop src) out.length
      ((encItems q.truthV (h.getD (.bool false)).truthV (failOf stop src).isSome (linesOf src)).map .ok)
    ∃ s' rest, encodeE W F false fuel q h s = (r.1, s') ∧ P rest (out ++ r.2) s'

/-! ### `decode` -/

/-- A line up to its newline, without the spaces, tabs and carriage returns before it. -/
def rstrip (l : List Nat) : List Nat := (l.reverse.dropWhile fun c => c == 32 || c == 9 || c == 13).reverse

/-- The text of the rest of a line; `nl` says whether the line had a newline. In order: `_` is a space when `h`; a character
that is no `=` stands for itself; a `=` at the end of a line with a newline is a soft break, and the second value says so; `==`
is `=`; `=` and two hexadecimal digits are that byte; any other `=` stands for itself. A line without a newline goes on too. -/
def decText (h nl : Bool) : List Nat → List Nat × Bool
  | [] => ([], !nl)
  | c :: t =>
    if c = 95 ∧ h = true then (32 :: (decText h nl t).1, (decText h nl t).2)
    else if c ≠ 61 then (c :: (decText h nl t).1, (decText h nl t).2)
    else match t with
      | [] => if nl then ([], true) else ([61], true)
      | 61 :: t => (61 :: (decText h nl t).1, (decText h nl t).2)
      | [a] => (61 :: (decText h nl [a]).1, (decText h nl [a]).2)
      | a :: b :: t => match hexValue a, hexValue b with
        | some x, some y => ((x * 16 + y) :: (decText h nl t).1, (decText h nl t).2)
        | _, _ => (61 :: (decText h nl (a :: b :: t)).1, (decText h nl (a :: b :: t)).2)

/-- The text of a line, and whether the next line continues it. -/
def decLine (h : Bool) (l : List Nat) : List Nat × Bool :=
  if l.getLast? = some 10 then decText h true (rstrip l.dropLast) else decText h false l

/-- The arguments of the calls of `write`: the texts of the lines, joined over soft breaks, each with a newline; at the end
what is left, if it is not empty, without one, unless `readline` failed. `new` is the text so far. -/
def decItems (h failed : Bool) : List Nat → List (List Nat) → List (List Nat)
  | new, [] => if failed = true ∨ new = [] then [] else [new]
  | new, l :: ls =>
    if (decLine h l).2 then decItems h failed (new ++ (decLine h l).1) ls
    else (new ++ (decLine h l).1 ++ [10]) :: decItems h failed [] ls

/-- The pure-Python `decode` on a file: the calls of `write` are those of `decItems`, up to and including the first that
raises, and the outcome is as for `encode`. -/
def DecodeFileLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (P : List (List Nat) → List (List Nat) → σ → Prop) (stop : Option PyExc)
    (wr : Nat → Option PyExc) (h : Option Val) (fuel : Nat) (src out : List (List Nat)) (s : σ),
    LineFile F P stop wr → (h.getD (.bool false)).exact = true → P src out s →
    (∀ l ∈ src, (∀ x ∈ l, x < 256) ∧ l.length < fuel) → src.length < fuel →
    let r := runItems wr (failOf stop src) out.length
      ((decItems (h.getD (.bool false)).truthV (failOf stop src).isSome [] (linesOf src)).map .ok)
    ∃ s' rest, decodeE W F false fuel h s = (r.1, s') ∧ P rest (out ++ r.2) s'

/-! ### Runs of the parts of `encode` -/

theorem bind_assoc' {γ : Type} (m : EM σ α) (f : α → EM σ β) (g : β → EM σ γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem pure_bind' (a : α) (f : α → EM σ β) : (pure a >>= f) = f a := rfl

/-- What follows a pass. -/
def go (pass : β → EM σ (β ⊕ α)) (n : Nat) : β ⊕ α → EM σ α
  | .inl b => whileE pass n b
  | .inr a => pure a

theorem while_succ (pass : β → EM σ (β ⊕ α)) (n : Nat) (b : β) : whileE pass (n + 1) b = pass b >>= go pass n := by
  rw [whileE]
  exact congrArg _ (funext fun r => by cases r <;> rfl)

theorem charPass_run (W : QWorld σ) (q h : Val) (hq : q.exact = true) (hh : h.exact = true) (c : Nat) (hc : c < 256)
    (l out : List Nat) (s : σ) :
    charPass W q h (.ints (c :: l), out) s = (.ok (.inl (.ints l, out ++ codeByte q.truthV h.truthV c)), s) := by
  have h1 : (0 : Int) ≤ c ∧ (c : Int) < 256 := by omega
  have e := (needsquotingLaw_proven σ W q h s).1 c
  simp only [charPass, nextE, bind_run, pure_run, toByteE, W.index_int (.int c) c s rfl, h1, and_self, if_true, Int.toNat_natCast, e]
  by_cases h1 : c = 32 ∨ c = 9
  · simp only [h1, if_true, W.truth_v q s hq, codeByte]
    cases q.truthV
    · simp only [Bool.false_eq_true, if_false, bind_run, pure_run, W.truth_v h s hh, List.cons.injEq, and_true, true_and]
      simp only [and_comm]
    · simp only [if_true, bind_run, quote_byte W c hc, W.truth_v h s hh, pure_run, List.cons.injEq, reduceCtorEq, and_false, if_false]
  · have h32 : c ≠ 32 := fun h => h1 (Or.inl h)
    by_cases h2 : c = 95
    · subst h2
      simp only [show ¬ (95 = 32 ∨ 95 = 9) by decide, if_false, if_true, W.truth_v h s hh, codeByte]
      cases h.truthV
      · simp [bind_run, pure_run, W.truth_v h s hh]
      · simp [bind_run, pure_run, W.truth_v h s hh, quote_byte W 95 (by omega)]
    · simp only [h1, h2, if_false, truth_bool, codeByte, false_and, or_false]
      by_cases h3 : c = 61 ∨ c < 32 ∨ 126 < c
      · simp only [h3, decide_true, if_true, bind_run, quote_byte W c hc, W.truth_v h s hh, pure_run, List.cons.injEq, reduceCtorEq,
          and_false, if_false]
      · simp only [h3, decide_false, Bool.false_eq_true, if_false, bind_run, W.truth_v h s hh, pure_run, List.cons.injEq, h32,
          false_and, and_false]

theorem chars_run (W : QWorld σ) (q h : Val) (hq : q.exact = true) (hh : h.exact = true) : ∀ (l out : List Nat) (f : Nat) (s : σ),
    (∀ x ∈ l, x < 256) → l.length < f →
    whileE (charPass W q h) f (.ints l, out) s = (.ok (out ++ l.flatMap (codeByte q.truthV h.truthV)), s)
  | l, out, 0, s, _, hf => by omega
  | [], out, f + 1, s, _, _ => by simp [whileE, charPass, nextE, bind_run, pure_run]
  | c :: l, out, f + 1, s, hb, hf => by
    simp only [whileE, bind_run, charPass_run W q h hq hh c (hb c (by simp))]
    rw [chars_run W q h hq hh l _ f s (fun x hx => hb x (by simp [hx])) (by simp only [List.length_cons] at hf; omega)]
    simp

theorem bound_neg1 (n : Nat) : bound n (-1) = n - 1 := by simp only [bound]; split <;> omega
theorem bound_nat (n i : Nat) : bound n (i : Int) = min i n := by simp only [bound]; split <;> omega

theorem slice_last {l : List Nat} (h : l ≠ []) : bslice l (some (-1)) none = [l.getLast h] := by
  simp only [bslice, Option.map_none, Option.getD_none, List.take_length, Option.map_some, Option.getD_some, bound_neg1]
  rcases List.eq_nil_or_concat l with rfl | ⟨a, x, rfl⟩
  · exact absurd rfl h
  · simp

theorem slice_init (l : List Nat) : bslice l none (some (-1)) = l.dropLast := by
  simp only [bslice, Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, bound_neg1, List.drop_zero,
    List.dropLast_eq_take]

theorem strip_run (W : QWorld σ) (l : List Nat) (h : l ≠ []) (s : σ) :
    stripNl W (.bytes l) s = (.ok (.bytes (bodyOf l), nlOf l), s) := by
  simp only [stripNl, bind_run, W.slice_bytes, slice_last h, slice_init, W.cmp_bytes, truth_bool, Cmp.run, ite_run, pure_run, bodyOf,
    nlOf, List.getLast?_eq_some_getLast h, Option.some.injEq, beq_iff_eq, List.cons.injEq, and_true]
  split <;> rfl

/-- One call of `write`. -/
def oneWrite (wr : Nat → Option PyExc) (k : Nat) : Py Unit :=
  match wr k with
  | none => .ok ()
  | some e => .error e

theorem writeE_run (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (t e : List Nat) (src out : List (List Nat)) (s : σ) (hs : P src out s) :
    ∃ s', P src (out ++ [guardEnd t ++ e]) s' ∧ writeE W F t e s = (oneWrite wr out.length, s') := by
  obtain ⟨w, s1, h1, h2⟩ := hF.write src out s hs
  obtain ⟨s2, h3, h4⟩ := h2 (guardEnd t ++ e)
  refine ⟨s2, h3, ?_⟩
  symm
  rw [← Base64.ends_iff, writeE_iff]
  simp only [WriteThen, h1, h4, Base64.then_ok]
  unfold oneWrite
  cases wr out.length <;> simp only [Base64.then_ok, Base64.then_error, Base64.Ends]

/-! ### Lists of calls -/

theorem runItems_append (wr : Nat → Option PyExc) (stop : Option PyExc) : ∀ (k : Nat) (a b : List (List Nat)),
    runItems wr stop k ((a ++ b).map .ok) = match runItems wr none k (a.map .ok) with
      | (.error e, w) => (.error e, w)
      | (.ok _, w) => ((runItems wr stop (k + a.length) (b.map .ok)).1, w ++ (runItems wr stop (k + a.length) (b.map .ok)).2)
  | k, [], b => by simp [runItems]
  | k, x :: a, b => by
    simp only [List.cons_append, List.map_cons, runItems]
    cases wr k with
    | some e => rfl
    | none =>
      have := runItems_append wr stop (k + 1) a b
      simp only [this, List.length_cons, show k + (a.length + 1) = k + 1 + a.length by omega]
      rcases runItems wr none (k + 1) (a.map .ok) with ⟨_ | _, _⟩ <;> rfl

theorem runItems_all (wr : Nat → Option PyExc) : ∀ (k : Nat) (a : List (List Nat)) (u : Unit) (w : List (List Nat)),
    runItems wr none k (a.map .ok) = (.ok u, w) → w = a
  | k, [], u, w, h => by simp only [List.map_nil, runItems, Prod.mk.injEq] at h; exact h.2.symm
  | k, x :: a, u, w, h => by
    simp only [List.map_cons, runItems] at h
    cases hw : wr k with
    | some e => rw [hw] at h; simp at h
    | none =>
      rw [hw] at h
      simp only [Prod.mk.injEq] at h
      have := runItems_all wr (k + 1) a u _ (Prod.ext h.1 rfl)
      rw [← h.2]
      exact congrArg _ this

/-- `m` makes the calls `items`, up to the first that raises, and then gives `a`. -/
def Makes (P : List (List Nat) → List (List Nat) → σ → Prop) (wr : Nat → Option PyExc) (m : EM σ α) (items : List (List Nat)) (a : α) :
    Prop :=
  ∀ (src out : List (List Nat)) (s : σ), P src out s →
    let r := runItems wr none out.length (items.map .ok)
    ∃ s', P src (out ++ r.2) s' ∧ m s = (r.1.map fun _ => a, s')

theorem makes_pure {P : List (List Nat) → List (List Nat) → σ → Prop} {wr : Nat → Option PyExc} (a : α) :
    Makes P wr (pure a) [] a := fun src out s hs => ⟨s, by simpa [runItems] using hs, rfl⟩

theorem makes_bind {P : List (List Nat) → List (List Nat) → σ → Prop} {wr : Nat → Option PyExc} {m : EM σ α} {f : α → EM σ β}
    {x y : List (List Nat)} {a : α} {b : β} (h1 : Makes P wr m x a) (h2 : Makes P wr (f a) y b) : Makes P wr (m >>= f) (x ++ y) b := by
  intro src out s hs
  obtain ⟨s1, h3, h4⟩ := h1 src out s hs
  simp only [runItems_append, bind_run, h4]
  rcases hr : runItems wr none out.length (x.map .ok) with ⟨e | u, w⟩
  · rw [hr] at h3
    exact ⟨s1, h3, rfl⟩
  · have hw := runItems_all wr _ x u w hr
    subst hw
    rw [hr] at h3
    obtain ⟨s2, h5, h6⟩ := h2 src (out ++ w) s1 h3
    simp only [List.length_append] at h5 h6
    exact ⟨s2, by simpa [List.append_assoc] using h5, h6⟩

theorem makes_write (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (t e : List Nat) : Makes P wr (writeE W F t e) [guardEnd t ++ e] () := by
  intro src out s hs
  obtain ⟨s', h1, h2⟩ := writeE_run W hF t e src out s hs
  refine ⟨s', ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, runItems]
    cases wr out.length <;> exact h1
  · rw [h2]
    simp only [List.map_cons, List.map_nil, runItems, oneWrite]
    cases wr out.length <;> rfl

theorem softPieces_short {t : List Nat} (h : ¬ 76 < t.length) : softPieces t = [] ∧ lastPiece t = t := by
  have : (t.length - 2) / 75 = 0 := by omega
  simp [softPieces, lastPiece, this]

theorem softPieces_long {t : List Nat} (h : 76 < t.length) :
    softPieces t = t.take 75 :: softPieces (t.drop 75) ∧ lastPiece t = lastPiece (t.drop 75) := by
  have e : (t.length - 2) / 75 = ((t.drop 75).length - 2) / 75 + 1 := by rw [List.length_drop]; omega
  refine ⟨?_, ?_⟩
  · unfold softPieces
    rw [e, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.drop_drop]
    congr 2; omega
  · unfold lastPiece
    rw [e, List.drop_drop]
    congr 1; omega

theorem makes_soft (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) : ∀ (f : Nat) (t : List Nat), t.length < f →
    Makes P wr (whileE (softPass W F) f t) ((softPieces t).map fun p => guardEnd p ++ [61, 10]) (lastPiece t)
  | 0, t, hf => by omega
  | f + 1, t, hf => by
    rw [while_succ, softPass]
    by_cases h : 76 < t.length
    · have hl := softPieces_long h
      rw [hl.1, hl.2, List.map_cons]
      simp only [gt_iff_lt, h, if_true, bind_assoc', pure_bind', go]
      exact makes_bind (makes_write W hF (t.take 75) [61, 10])
        (f := fun _ => whileE (softPass W F) f (t.drop 75)) (makes_soft W hF f (t.drop 75) (by rw [List.length_drop]; omega))
    · have hl := softPieces_short h
      rw [hl.1, hl.2]
      simp only [gt_iff_lt, h, if_false, pure_bind', go]
      exact makes_pure t

/-! ### The law of `encode` -/

/-- The calls that are still to come when the last piece `p` of a line with the end `e` waits. -/
def waiting (q h failed : Bool) : Option (List Nat) → List Nat → List (List Nat) → List (List Nat)
  | none, _, ls => encItems q h failed ls
  | some p, e, [] => if failed then [] else [guardEnd p ++ e]
  | some p, _, l :: ls => (guardEnd p ++ [10]) :: encItems q h failed (l :: ls)

theorem encItems_cons (q h failed : Bool) (l : List Nat) (ls : List (List Nat)) :
    encItems q h failed (l :: ls) = (softPieces (coded q h l)).map (fun p => guardEnd p ++ [61, 10]) ++
      waiting q h failed (some (lastPiece (coded q h l))) (nlOf l) ls := by
  cases ls <;> simp only [encItems, waiting]

theorem makes_prev (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (p : Option (List Nat)) (e : List Nat) :
    Makes P wr (writePrev W F p e) (p.toList.map fun p => guardEnd p ++ e) () := by
  cases p with
  | none => exact makes_pure ()
  | some p => exact makes_write W hF p e

theorem encode_run (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (q h : Val) (hq : q.exact = true) (hh : h.exact = true) (fuel : Nat) :
    ∀ (f : Nat) (src out : List (List Nat)) (p : Option (List Nat)) (e : List Nat) (s : σ), P src out s →
    (∀ l ∈ src, (∀ x ∈ l, x < 256) ∧ l.length < fuel) → src.length < f →
    let r := runItems wr (failOf stop src) out.length
      ((waiting q.truthV h.truthV (failOf stop src).isSome p e (linesOf src)).map .ok)
    ∃ s' rest, (do let x ← whileE (encodePass W F fuel q h) f (p, e); writePrev W F x.1 x.2 : EM σ Unit) s = (r.1, s') ∧
      P rest (out ++ r.2) s' := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ f ih =>
    intro src out p e s hs hb hf
    obtain ⟨s1, h1, h2⟩ := hF.readline src out s hs
    cases src with
    | nil =>
      simp only [linesOf, List.takeWhile_nil, failOf, List.not_mem_nil, if_false]
      cases stop with
      | some x =>
        refine ⟨s1, [], ?_, ?_⟩
        · simp only [bind_run, whileE, encodePass, h2, atEnd]
          cases p <;> simp [waiting, encItems, runItems]
        · cases p <;> simpa [waiting, encItems, runItems] using h1
      | none =>
        obtain ⟨s2, h3, h4⟩ := makes_prev W hF p e [] out s1 h1
        refine ⟨s2, [], ?_, ?_⟩
        · simp only [bind_run, whileE, encodePass, h2, atEnd, truth_bytes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
            ite_run, if_false, pure_run, h4]
          cases p <;> simp [waiting, encItems, runItems, Except.map]
          cases wr out.length <;> rfl
        · cases p <;> simpa [waiting, encItems] using h3
    | cons l ls =>
      by_cases hl : l = []
      · subst hl
        obtain ⟨s2, h3, h4⟩ := makes_prev W hF p e ls out s1 h1
        refine ⟨s2, ls, ?_, ?_⟩
        · simp only [bind_run, whileE, encodePass, h2, atEnd, truth_bytes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
            ite_run, if_false, pure_run, h4]
          cases p <;> simp [waiting, encItems, runItems, Except.map, linesOf, failOf]
          cases wr out.length <;> rfl
        · cases p <;> simpa [waiting, encItems, linesOf, failOf] using h3
      · have ne : l.isEmpty = false := by simpa using hl
        have ef : failOf stop (l :: ls) = failOf stop ls := by
          simp only [failOf, List.mem_cons, show ¬ [] = l from fun h => hl h.symm, false_or]
        have el : linesOf (l :: ls) = l :: linesOf ls := by
          simp only [linesOf, List.takeWhile_cons, ne_eq, hl, not_false_eq_true, decide_true, if_true]
        have hbl := hb l (by simp)
        have hbody : (∀ x ∈ bodyOf l, x < 256) ∧ (bodyOf l).length < fuel := by
          unfold bodyOf
          split
          · exact ⟨fun x hx => hbl.1 x (List.dropLast_subset l hx), by rw [List.length_dropLast]; omega⟩
          · exact hbl
        have mk := makes_bind (makes_prev W hF p [10]) (f := fun _ => whileE (softPass W F) ((coded q.truthV h.truthV l).length + 1) (coded q.truthV h.truthV l))
          (makes_soft W hF _ _ (Nat.lt_succ_self _))
        obtain ⟨s2, h3, h4⟩ := mk ls out s1 h1
        have ew : waiting q.truthV h.truthV (failOf stop ls).isSome p e (l :: linesOf ls) =
            (p.toList.map (fun p => guardEnd p ++ [10]) ++ (softPieces (coded q.truthV h.truthV l)).map fun p => guardEnd p ++ [61, 10]) ++
              waiting q.truthV h.truthV (failOf stop ls).isSome (some (lastPiece (coded q.truthV h.truthV l))) (nlOf l) (linesOf ls) := by
          cases p with
          | none =>
            show encItems _ _ _ (l :: linesOf ls) = _
            rw [encItems_cons]; rfl
          | some p =>
            show (guardEnd p ++ [10]) :: encItems _ _ _ (l :: linesOf ls) = _
            rw [encItems_cons]; rfl
        rw [ef, el, ew]
        generalize (p.toList.map (fun p => guardEnd p ++ [10]) ++ (softPieces (coded q.truthV h.truthV l)).map fun p => guardEnd p ++ [61, 10]) = xs at h3 h4
        have run : (do let x ← whileE (encodePass W F fuel q h) (f + 1) (p, e); writePrev W F x.1 x.2 : EM σ Unit) s =
            (do let t ← (do writePrev W F p [10]; whileE (softPass W F) ((coded q.truthV h.truthV l).length + 1) (coded q.truthV h.truthV l) : EM σ (List Nat))
                let x ← whileE (encodePass W F fuel q h) f (some t, nlOf l)
                writePrev W F x.1 x.2 : EM σ Unit) s1 := by
          have hc : whileE (charPass W q h) fuel (.ints (bodyOf l), []) s1 = (.ok (coded q.truthV h.truthV l), s1) := by
            rw [chars_run W q h hq hh (bodyOf l) [] fuel s1 hbody.1 hbody.2]; rfl
          rw [while_succ, bind_assoc', encodePass]
          simp only [bind_run, h2, truth_bytes, ne, Bool.not_false, ite_run, if_true, strip_run W l hl, W.iter_bytes, hc]
          rcases writePrev W F p [10] s1 with ⟨_ | _, s3⟩
          · rfl
          · dsimp only
            rcases whileE (softPass W F) ((coded q.truthV h.truthV l).length + 1) (coded q.truthV h.truthV l) s3 with ⟨_ | _, _⟩ <;> rfl
        rw [run, bind_run, h4, runItems_append]
        rcases hr : runItems wr none out.length (xs.map .ok) with ⟨x | u, w⟩
        · rw [hr] at h3
          exact ⟨s2, ls, rfl, h3⟩
        · have hw := runItems_all wr _ xs u w hr
          subst hw
          rw [hr] at h3
          obtain ⟨s3, rest, h5, h6⟩ := ih ls (out ++ w) (some (lastPiece (coded q.truthV h.truthV l))) (nlOf l) s2 h3
            (fun x hx => hb x (by simp [hx])) (by simp only [List.length_cons] at hf; omega)
          simp only [List.length_append] at h5 h6
          exact ⟨s3, rest, h5, by simpa [List.append_assoc] using h6⟩

theorem encodeFileLaw_proven : EncodeFileLaw := by
  intro σ W F P stop wr q h fuel src out s hF hq hh hs hb hf
  have := encode_run W hF q (h.getD (.bool false)) hq hh fuel fuel src out none [] s hs hb hf
  simpa only [encodeE, Bool.false_eq_true, if_false, waiting] using this

/-! ### Runs of the parts of `decode` -/

theorem slice_nat (l : List Nat) {i j : Nat} (hj : j ≤ l.length) (hi : i ≤ j) :
    bslice l (some (i : Int)) (some (j : Int)) = (l.take j).drop i := by
  simp only [bslice, Option.map_some, Option.getD_some, bound_nat, Nat.min_eq_left hj, Nat.min_eq_left (Nat.le_trans hi hj)]

theorem slice_one {l : List Nat} {i : Nat} (h : i < l.length) :
    bslice l (some (i : Int)) (some ((i + 1 : Nat) : Int)) = [l[i]] := by
  rw [slice_nat l (by omega) (by omega)]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    have : n = 0 := by simp at h2; omega
    subst this
    simp

/-- The bytes that are stripped before a newline. -/
def isWs (c : Nat) : Bool := c == 32 || c == 9 || c == 13

theorem elem_ws (c : Nat) : within [c] [32, 9, 13] = isWs c := by
  rw [Bool.eq_iff_iff]
  simp [within, List.isPrefixOf, isWs, or_assoc]

theorem trim_run (W : QWorld σ) (l : List Nat) (s : σ) : ∀ (n f : Nat), n ≤ l.length → n < f →
    whileE (trimPass W (.bytes l)) f (n : Int) s = (.ok ((rstrip (l.take n)).length : Int), s)
  | n, 0, _, h => by omega
  | 0, f + 1, _, _ => by
    simp [while_succ, bind_run, trimPass, pure_run, go, rstrip]
  | n + 1, f + 1, hn, hf => by
    have hl : n < l.length := by omega
    have e1 : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have e2 : l.take (n + 1) = l.take n ++ [l[n]] := (List.take_append_getElem hl).symm
    have hp : ((n + 1 : Nat) : Int) > 0 := by omega
    rw [while_succ, bind_run, trimPass]
    simp only [hp, if_true, bind_run, e1, W.slice_bytes, slice_one hl, W.elem_bytes, elem_ws, ite_run, pure_run]
    have e3 : rstrip (l.take (n + 1)) = if isWs l[n] then rstrip (l.take n) else l.take (n + 1) := by
      rw [e2]
      simp only [rstrip, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.dropWhile_cons]
      show (if isWs l[n] = true then _ else _ : List Nat).reverse = _
      split <;> simp
    rw [e3]
    cases isWs l[n]
    · simp [go, pure_run]; omega
    · simp only [if_true, go]
      exact trim_run W l s n f (by omega) (by omega)

theorem rstrip_prefix (l : List Nat) : ∃ r, l = rstrip l ++ r := by
  refine ⟨(l.reverse.takeWhile fun c => c == 32 || c == 9 || c == 13).reverse, ?_⟩
  rw [rstrip, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem rstrip_take (l : List Nat) : l.take (rstrip l).length = rstrip l := by
  obtain ⟨r, h⟩ := rstrip_prefix l
  have := List.take_left (l₁ := rstrip l) (l₂ := r)
  rw [← h] at this
  exact this

theorem rstrip_le (l : List Nat) : (rstrip l).length ≤ l.length := by
  obtain ⟨r, h⟩ := rstrip_prefix l
  have := congrArg List.length h
  simp only [List.length_append] at this
  omega

/-- The part of a line that is decoded. -/
def textOf (l : List Nat) : List Nat := if l.getLast? = some 10 then rstrip l.dropLast else l

theorem textOf_take (l : List Nat) : l.take (textOf l).length = textOf l ∧ (textOf l).length ≤ l.length := by
  unfold textOf
  split
  · have h1 := rstrip_le l.dropLast
    have h2 := rstrip_take l.dropLast
    rw [List.length_dropLast] at h1
    refine ⟨?_, by omega⟩
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by rw [List.dropLast_eq_take] at h1; exact h1)] at h2
    rw [List.dropLast_eq_take]
    exact h2
  · simp

theorem lineEnd_run (W : QWorld σ) (l : List Nat) (h : l ≠ []) (s : σ) :
    lineEndE W (.bytes l) s = (.ok (((textOf l).length : Int), !(nlOf l == [10])), s) := by
  have hp := List.length_pos_iff.2 h
  have h1 : (l.length : Int) > 0 := by omega
  have e1 : (l.length : Int) - 1 = ((l.length - 1 : Nat) : Int) := by omega
  have e2 : (l.length : Int) = ((l.length - 1 + 1 : Nat) : Int) := by omega
  have e3 : bslice l (some ((l.length - 1 : Nat) : Int)) (some (l.length : Int)) = [l.getLast h] := by
    rw [e2, slice_one (by omega), List.getLast_eq_getElem]
  simp only [lineEndE, bind_run, W.len_bytes, h1, if_true, pieceIs, e1, W.slice_bytes, e3, W.cmp_bytes, truth_bool, Cmp.run, textOf,
    nlOf, List.getLast?_eq_some_getLast h, Option.some.injEq, Int.toNat_natCast]
  by_cases hl : l.getLast h = 10
  · have := trim_run W l s (l.length - 1) (l.length + 1) (by omega) (by omega)
    simp only [hl, if_true, bind_run, beq_self_eq_true, this, pure_run, List.dropLast_eq_take, Bool.not_true]
  · have hb : ([l.getLast h] == [10]) = false := by simpa using hl
    simp only [hl, if_false, hb, Bool.false_eq_true, pure_run]
    rfl

theorem ishex_byte (W : QWorld σ) (c : Nat) (hc : c < 256) (s : σ) :
    ishexE W (.bytes [c]) s = (.ok (.bool (hexValue c).isSome), s) := by
  rw [ishex_run, hexValue_eq c hc]
  congr 3
  rw [Bool.eq_iff_iff]
  simp only [leB]
  repeat' split
  all_goals simp
  all_goals omega

theorem pieceHex_run (W : QWorld σ) (l : List Nat) (i : Nat) (h : i < l.length) (hb : l[i] < 256) (s : σ) :
    pieceHex W (.bytes l) (i : Int) ((i + 1 : Nat) : Int) s = (.ok (hexValue l[i]).isSome, s) := by
  simp only [pieceHex, bind_run, W.slice_bytes, slice_one h, ishex_byte W _ hb, truth_bool]

theorem unhex_two (W : QWorld σ) (a b x y f : Nat) (ha : a < 256) (hb : b < 256) (hx : hexValue a = some x) (hy : hexValue b = some y)
    (hf : 2 < f) (s : σ) : unhexE W f (.bytes [a, b]) s = (.ok (x * 16 + y), s) := by
  rw [unhex_run W [a, b] f s (by simp [ha, hb]) (by simpa using hf)]
  simp [readHex, hx, hy]

theorem decText_cons (h nl : Bool) (c : Nat) (t : List Nat) : decText h nl (c :: t) =
    if c = 95 ∧ h = true then (32 :: (decText h nl t).1, (decText h nl t).2)
    else if c ≠ 61 then (c :: (decText h nl t).1, (decText h nl t).2)
    else match t with
      | [] => if nl then ([], true) else ([61], true)
      | 61 :: t => (61 :: (decText h nl t).1, (decText h nl t).2)
      | [a] => (61 :: (decText h nl [a]).1, (decText h nl [a]).2)
      | a :: b :: t => match hexValue a, hexValue b with
        | some x, some y => ((x * 16 + y) :: (decText h nl t).1, (decText h nl t).2)
        | _, _ => (61 :: (decText h nl (a :: b :: t)).1, (decText h nl (a :: b :: t)).2) := by
  conv => lhs; rw [decText.eq_def]

/-- The loop over a line, from the place `i` on. -/
theorem body_run (W : QWorld σ) (h : Val) (hh : h.exact = true) (fuel : Nat) (l : List Nat) (n : Nat) (hn : n ≤ l.length)
    (hb : ∀ x ∈ l, x < 256) (hF : l.length < fuel) (nl : Bool) (s : σ) : ∀ (f i : Nat) (new : List Nat), n < i + f → i ≤ n →
    whileE (bodyPass W fuel h (.bytes l) n (!nl)) f ((i : Int), .bytes new) s =
      (.ok (.bytes (new ++ (decText h.truthV nl ((l.take n).drop i)).1), (decText h.truthV nl ((l.take n).drop i)).2), s) := by
  intro f
  induction f with
  | zero => intro i new h1 h2; omega
  | succ f ih =>
    intro i new h1 h2
    rw [while_succ, bind_run]
    by_cases hi : i < n
    · have hil : i < l.length := by omega
      have hlen : (l.take n).length = n := by simp [hn]
      have hd : (l.take n).drop i = l[i] :: (l.take n).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]; simp
      have c1 : (i : Int) < n := by omega
      have e1 : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
      have e2 : (i : Int) + 2 = ((i + 1 + 1 : Nat) : Int) := by omega
      have e3 : (i : Int) + 3 = ((i + 1 + 1 + 1 : Nat) : Int) := by omega
      have hw : ∀ c : Nat, ([c] == [95]) = decide (c = 95) := by intro c; rw [Bool.eq_iff_iff]; simp
      have hw2 : ∀ c : Nat, ([c] != [61]) = decide (c ≠ 61) := by intro c; rw [Bool.eq_iff_iff]; simp
      have hw3 : ∀ c : Nat, ([c] == [61]) = decide (c = 61) := by intro c; rw [Bool.eq_iff_iff]; simp
      simp only [bodyPass, c1, if_true, bind_run, W.slice_bytes, e1, slice_one hil, W.cmp_bytes, Cmp.run, truth_bool, hw]
      have step1 := ih (i + 1)
      by_cases hc : l[i] = 95 ∧ h.truthV = true
      · rw [hd, decText_cons, if_pos hc]
        simp only [hc.1, decide_true, if_true, W.truth_v h s hh, hc.2, W.add_bytes, bind_run, pure_run, go]
        have st := step1 (new ++ [32]) (by omega) (by omega)
        rw [hc.2] at st
        rw [st]
        simp
      · have hu : (if decide (l[i] = 95) = true then W.truth h else pure false : EM σ Bool) s = (.ok false, s) := by
          by_cases h95 : l[i] = 95
          · have : h.truthV = false := by
              cases ht : h.truthV
              · rfl
              · exact absurd ⟨h95, ht⟩ hc
            simp only [h95, decide_true, if_true, W.truth_v h s hh, this]
          · simp only [h95, decide_false, Bool.false_eq_true, if_false, pure_run]
        simp only [hu, Bool.false_eq_true, if_false, bind_run, W.cmp_bytes, Cmp.run, truth_bool, hw2]
        rw [hd, decText_cons, if_neg hc]
        by_cases h61 : l[i] = 61
        · simp only [h61, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
          by_cases hlast : i + 1 = n
          · have hnil : (l.take n).drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            have c2 : ((i + 1 : Nat) : Int) = n := by omega
            have c3 : ¬ ((i + 1 : Nat) : Int) < n := by omega
            have c4 : ¬ (((i + 1 + 1 : Nat) : Int) < n) := by omega
            rw [hnil]
            cases nl
            · have := step1 (new ++ [61]) (by omega) (by omega)
              rw [hnil, c2] at this
              simp only [c2, Int.lt_irrefl, Bool.not_false, Bool.true_eq_false, and_false, if_false, pure_run, bind_run, e2, c4, W.add_bytes, go, Bool.false_eq_true]
              simpa [decText] using this
            · simp [c2, pure_run, go]
          · have c2 : ¬ ((i + 1 : Nat) : Int) = n := by omega
            have c3 : ((i + 1 : Nat) : Int) < n := by omega
            have h1l : i + 1 < l.length := by omega
            have hd1 : (l.take n).drop (i + 1) = l[i + 1] :: (l.take n).drop (i + 1 + 1) := by
              rw [List.drop_eq_getElem_cons (by omega)]; simp
            simp only [c2, false_and, if_false, c3, if_true, pieceIs, bind_run, W.slice_bytes, e2, slice_one h1l, W.cmp_bytes, Cmp.run,
              truth_bool, hw3]
            by_cases h61' : l[i + 1] = 61
            · have := ih (i + 1 + 1) (new ++ [61]) (by omega) (by omega)
              rw [hd1, h61']
              simp only [decide_true, if_true, bind_run, W.add_bytes, pure_run, go, this]
              simp
            · simp only [h61', decide_false, Bool.false_eq_true, if_false]
              have keep := step1 (new ++ [61]) (by omega) (by omega)
              by_cases h2n : i + 1 + 1 < n
              · have c4 : ((i + 1 + 1 : Nat) : Int) < n := by omega
                have h2l : i + 1 + 1 < l.length := by omega
                have hd2 : (l.take n).drop (i + 1 + 1) = l[i + 1 + 1] :: (l.take n).drop (i + 1 + 1 + 1) := by
                  rw [List.drop_eq_getElem_cons (by omega)]; simp
                have b1 := hb _ (List.getElem_mem h1l)
                have b2 := hb _ (List.getElem_mem h2l)
                have p1 := pieceHex_run W l (i + 1) h1l b1 s
                have p2 := pieceHex_run W l (i + 1 + 1) h2l b2 s
                rw [hd1, hd2] at keep ⊢
                simp only [c4, if_true, bind_run, p1, e3, ite_run, p2, pure_run]
                cases hx : hexValue l[i + 1] with
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, if_false, bind_run, W.add_bytes, pure_run, go, keep, hx]
                  simp
                | some x =>
                  cases hy : hexValue l[i + 1 + 1] with
                  | none =>
                    simp only [Option.isSome_none, Option.isSome_some, if_true, Bool.false_eq_true, if_false, bind_run, W.add_bytes, pure_run, go, keep, hx, hy]
                    simp
                  | some y =>
                    have sl : bslice l (some ((i + 1 : Nat) : Int)) (some ((i + 1 + 1 + 1 : Nat) : Int)) = [l[i + 1], l[i + 1 + 1]] := by
                      rw [slice_nat l (by omega) (by omega)]
                      apply List.ext_getElem
                      · simp; omega
                      · intro k hk1 hk2
                        simp at hk2
                        match k, hk2 with
                        | 0, _ => simp
                        | 1, _ => simp
                    have hu2 := unhex_two W l[i + 1] l[i + 1 + 1] x y fuel b1 b2 hx hy (by omega) s
                    have hxl := hexValue_lt hx
                    have hyl := hexValue_lt hy
                    have hr : (0 : Int) ≤ ((x * 16 + y : Nat) : Int) ∧ ((x * 16 + y : Nat) : Int) < 256 := by omega
                    have next := ih (i + 1 + 1 + 1) (new ++ [x * 16 + y]) (by omega) (by omega)
                    simp only [Option.isSome_some, if_true, bind_run, W.slice_bytes, sl, hu2, toByteE,
                      W.index_int (.int ((x * 16 + y : Nat) : Int)) _ s rfl, hr, and_self, pure_run, Int.toNat_natCast, W.add_bytes, go, next, hx, hy]
                    simp
              · have c4 : ¬ ((i + 1 + 1 : Nat) : Int) < n := by omega
                have hd2 : (l.take n).drop (i + 1 + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
                rw [hd1, hd2] at keep ⊢
                simp only [c4, if_false, pure_run, Bool.false_eq_true, bind_run, W.add_bytes, go, keep]
                simp
        · simp only [h61, ne_eq, not_false_eq_true, decide_true, if_true, bind_run, W.add_bytes, pure_run, go]
          rw [step1 (new ++ [l[i]]) (by omega) (by omega)]
          simp
    · have hin : i = n := by omega
      subst hin
      have hnil : (l.take i).drop i = [] := by rw [List.drop_eq_nil_iff]; simp; omega
      rw [hnil]
      simp [bodyPass, pure_run, go, decText]

theorem line_run (W : QWorld σ) (h : Val) (hh : h.exact = true) (fuel : Nat) (l : List Nat) (hl : l ≠ []) (hb : ∀ x ∈ l, x < 256)
    (hF : l.length < fuel) (new : List Nat) (s : σ) :
    (do let x ← lineEndE W (.bytes l)
        whileE (bodyPass W fuel h (.bytes l) x.1 x.2) (x.1.toNat + 1) (0, .bytes new) : EM σ (Val × Bool)) s =
      (.ok (.bytes (new ++ (decLine h.truthV l).1), (decLine h.truthV l).2), s) := by
  have h1 := textOf_take l
  have h2 := body_run W h hh fuel l (textOf l).length h1.2 hb hF (nlOf l == [10]) s ((textOf l).length + 1) 0 new (by omega) (by omega)
  simp only [bind_run, lineEnd_run W l hl, Int.toNat_natCast]
  rw [h1.1] at h2
  have e : decText h.truthV (nlOf l == [10]) (textOf l) = decLine h.truthV l := by
    unfold nlOf textOf decLine
    split <;> rfl
  rw [List.drop_zero, e] at h2
  exact h2

/-! ### The law of `decode` -/

theorem write_run {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (b : List Nat) (src out : List (List Nat)) (s : σ) (hs : P src out s) :
    ∃ w s1 s2, F.writer s = (.ok w, s1) ∧ P src (out ++ [b]) s2 ∧ F.write w (.bytes b) s1 = (oneWrite wr out.length, s2) := by
  obtain ⟨w, s1, h1, h2⟩ := hF.write src out s hs
  obtain ⟨s2, h3, h4⟩ := h2 b
  exact ⟨w, s1, s2, h1, h3, h4⟩

/-- `Lib/quopri.py:150-151`. -/
def decodeEnd (W : QWorld σ) (F : QFiles σ) (new : Val) : EM σ Unit := do
  if ← W.truth new then
    let w ← F.writer
    F.write w new
  else return ()

theorem decodeEnd_run (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (h : Bool) (new : List Nat) (src out : List (List Nat)) (s : σ)
    (hs : P src out s) :
    let r := runItems wr none out.length ((decItems h false new []).map .ok)
    ∃ s', decodeEnd W F (.bytes new) s = (r.1, s') ∧ P src (out ++ r.2) s' := by
  by_cases hn : new = []
  · subst hn
    exact ⟨s, by simp [decodeEnd, bind_run, truth_bytes, pure_run, decItems, runItems], by simpa [decItems, runItems] using hs⟩
  · have ne : new.isEmpty = false := by simpa using hn
    obtain ⟨w, s1, s2, h1, h2, h3⟩ := write_run hF new src out s hs
    refine ⟨s2, ?_, ?_⟩
    · simp only [decodeEnd, bind_run, truth_bytes, ne, Bool.not_false, if_true, h1, h3, decItems, Bool.false_eq_true, false_or, hn,
        if_false, List.map_cons, List.map_nil, runItems, oneWrite]
      cases wr out.length <;> rfl
    · simp only [decItems, Bool.false_eq_true, false_or, hn, if_false, List.map_cons, List.map_nil, runItems]
      cases wr out.length <;> exact h2

theorem decode_run (W : QWorld σ) {F : QFiles σ} {P : List (List Nat) → List (List Nat) → σ → Prop} {stop : Option PyExc}
    {wr : Nat → Option PyExc} (hF : LineFile F P stop wr) (h : Val) (hh : h.exact = true) (fuel : Nat) :
    ∀ (f : Nat) (src out : List (List Nat)) (new : List Nat) (s : σ), P src out s →
    (∀ l ∈ src, (∀ x ∈ l, x < 256) ∧ l.length < fuel) → src.length < f →
    let r := runItems wr (failOf stop src) out.length ((decItems h.truthV (failOf stop src).isSome new (linesOf src)).map .ok)
    ∃ s' rest, (whileE (decodePass W F fuel h) f (.bytes new) >>= decodeEnd W F) s = (r.1, s') ∧ P rest (out ++ r.2) s' := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ hf; omega
  | succ f ih =>
    intro src out new s hs hb hf
    obtain ⟨s1, h1, h2⟩ := hF.readline src out s hs
    rw [while_succ, bind_assoc', decodePass]
    cases src with
    | nil =>
      simp only [linesOf, List.takeWhile_nil, failOf, List.not_mem_nil, if_false]
      cases stop with
      | some x =>
        exact ⟨s1, [], by simp [bind_run, h2, atEnd, decItems, runItems], by simpa [decItems, runItems] using h1⟩
      | none =>
        obtain ⟨s2, h3, h4⟩ := decodeEnd_run W hF h.truthV new [] out s1 h1
        refine ⟨s2, [], ?_, h4⟩
        simp only [bind_run, h2, atEnd, truth_bytes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_run, if_false, pure_run, go]
        exact h3
    | cons l ls =>
      by_cases hl : l = []
      · subst hl
        obtain ⟨s2, h3, h4⟩ := decodeEnd_run W hF h.truthV new ls out s1 h1
        have ef : failOf stop ([] :: ls) = none := by simp [failOf]
        have el : linesOf ([] :: ls) = [] := by simp [linesOf]
        rw [ef, el]
        refine ⟨s2, ls, ?_, h4⟩
        simp only [bind_run, h2, atEnd, truth_bytes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_run, if_false, pure_run, go]
        exact h3
      · have ne : l.isEmpty = false := by simpa using hl
        have ef : failOf stop (l :: ls) = failOf stop ls := by
          simp only [failOf, List.mem_cons, show ¬ [] = l from fun h => hl h.symm, false_or]
        have el : linesOf (l :: ls) = l :: linesOf ls := by
          simp only [linesOf, List.takeWhile_cons, ne_eq, hl, not_false_eq_true, decide_true, if_true]
        rw [ef, el]
        have hbl := hb l (by simp)
        have hr := line_run W h hh fuel l hl hbl.1 hbl.2 new s1
        simp only [bind_run, lineEnd_run W l hl] at hr
        have hrec := ih ls
        by_cases hj : (decLine h.truthV l).2 = true
        · obtain ⟨s3, rest, h5, h6⟩ := hrec out (new ++ (decLine h.truthV l).1) s1 h1 (fun x hx => hb x (by simp [hx]))
            (by simp only [List.length_cons] at hf; omega)
          rw [decItems, if_pos hj]
          refine ⟨s3, rest, ?_, h6⟩
          simp only [bind_run, h2, truth_bytes, ne, Bool.not_false, if_true, lineEnd_run W l hl, hr, hj, pure_run, go]
          exact h5
        · have hj' : (decLine h.truthV l).2 = false := by simpa using hj
          rw [decItems, if_neg hj, List.map_cons, runItems]
          obtain ⟨w, s2, s3, h3, h4, h5⟩ := write_run hF (new ++ (decLine h.truthV l).1 ++ [10]) ls out s1 h1
          simp only [bind_run, h2, truth_bytes, ne, Bool.not_false, if_true, lineEnd_run W l hl, hr, hj', Bool.false_eq_true, if_false,
            h3, W.add_bytes, h5, oneWrite]
          cases hw : wr out.length with
          | some x => exact ⟨s3, ls, rfl, h4⟩
          | none =>
            obtain ⟨s4, rest, h6, h7⟩ := hrec _ [] s3 h4 (fun x hx => hb x (by simp [hx]))
              (by simp only [List.length_cons] at hf; omega)
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h6 h7
            refine ⟨s4, rest, ?_, by simpa [List.append_assoc] using h7⟩
            simp only [pure_run, go]
            exact h6

theorem decodeFileLaw_proven : DecodeFileLaw := by
  intro σ W F P stop wr h fuel src out s hF hh hs hb hf
  have := decode_run W hF (h.getD (.bool false)) hh fuel fuel src out [] s hs hb hf
  simp only [decodeE, Bool.false_eq_true, if_false]
  exact this

end PyLean.TextLibs.Quopri.Any
