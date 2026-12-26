import PyLean.TextLibs.QuopriEff

/-!
What the bodies of `Lib/quopri.py` do, on every path and in every world.

A statement follows the outcome `R` of a function from step to step. `Then (step) R fun a s => ...` says that an exception of
the step is `R`, with the state the step left, and that after a value `a` the rest holds in the new state. No step is assumed
to succeed, to be free of effects, or to give the same answer twice. `x_unique`: the mirror of QuopriEff.lean is the only
function that satisfies the statement `XIs`.

What comes out for real `bytes` and files is in QuopriLaws.lean and QuopriFiles.lean.
-/

namespace PyLean.TextLibs.Quopri.Any

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift Then Stops)
open PyLean.TextLibs.Base64 (Val BWorld Hdl whileE now optE asciiBuf then_ok then_error then_bind then_pure then_raise then_now
  then_ite then_last then_congr Ends ends_iff AsciiThen ascii_iff)

section
variable {σ α β γ : Type}

/-! ### Loops -/

/-- The next step is a loop of at most `n` passes from the variables `b`. `step b s again k` describes a pass: it ends in
`again b' s'` to go on and in `k a s'` to leave the loop. A loop that still runs after `n` passes is left open:
`PyExc.modelFuel` is no outcome of Python. -/
def LoopThen (step : β → σ → (β → σ → Prop) → (α → σ → Prop) → Prop) (R : Py γ × σ) (k : α → σ → Prop) :
    Nat → β → σ → Prop
  | 0, _, s => R = (.error .modelFuel, s)
  | n + 1, b, s => step b s (LoopThen step R k n) k

/-- After a pass: go on, or leave. -/
def onward (again : β → σ → Prop) (k : α → σ → Prop) : β ⊕ α → σ → Prop
  | .inl b, s => again b s
  | .inr a, s => k a s

theorem loop_iff {pass : β → EM σ (β ⊕ α)} {step : β → σ → (β → σ → Prop) → (α → σ → Prop) → Prop} {R : Py γ × σ}
    {k : α → σ → Prop} (h : ∀ b s again, step b s again k ↔ Then (pass b s) R (onward again k)) :
    ∀ (n : Nat) (b : β) (s : σ), LoopThen step R k n b s ↔ Then (whileE pass n b s) R k
  | 0, b, s => by simp only [LoopThen, whileE, then_raise]
  | n + 1, b, s => by
    simp only [LoopThen, whileE, then_bind, h]
    refine then_congr fun r s => ?_
    cases r with
    | inl b => exact loop_iff h n b s
    | inr a => simp only [onward, then_pure]

theorem then_onward_inl (b : β) (s : σ) (R : Py γ × σ) (again : β → σ → Prop) (k : α → σ → Prop) :
    onward again k (.inl b) s ↔ again b s := Iff.rfl
theorem then_onward_inr (a : α) (s : σ) (R : Py γ × σ) (again : β → σ → Prop) (k : α → σ → Prop) :
    onward again k (.inr a) s ↔ k a s := Iff.rfl

/-! ### The helpers -/

/-- `assert isinstance(c, bytes)`: anything else is an `AssertionError` without a message. -/
def IsBytesThen (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : σ → Prop) : Prop :=
  Then (W.isBytes c s) R fun b s => if b then k s else R = (.error (.assertionError ""), s)

/-- `lo <= c <= hi`: the object of the first comparison if it is false, and otherwise that of the second. -/
def BetweenThen (W : QWorld σ) (c : Val) (lo hi : Nat) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) : Prop :=
  Then (W.cmp .ge c [lo] s) R fun r s => Then (W.truth r s) R fun b s =>
    if b then Then (W.cmp .le c [hi] s) R k else k r s

/-- `needsquoting(c, quotetabs, header)`: `quotetabs` itself for a `c` in `b' \t'`; `header` itself for `b'_'`; the object of
`c == b'='` when that is true; and otherwise whether `b' ' <= c <= b'~'` is false. -/
def NeedsThen (W : QWorld σ) (c quotetabs header : Val) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) : Prop :=
  IsBytesThen W c s R fun s =>
  Then (W.elem c [32, 9] s) R fun b s => if b then k quotetabs s else
  Then (W.cmp .eq c [95] s) R fun r s => Then (W.truth r s) R fun b s => if b then k header s else
  Then (W.cmp .eq c [61] s) R fun r s => Then (W.truth r s) R fun b s => if b then k r s else
  BetweenThen W c 32 126 s R fun r s => Then (W.truth r s) R fun b s => k (.bool (!b)) s

/-- The upper-case hexadecimal digit of `d < 16`. -/
def upperDigit (d : Nat) : Nat := if d < 10 then 48 + d else 65 + (d - 10)

/-- `quote(c)`: an `AssertionError` unless `c` is a `bytes` with `len(c) == 1`; then `=` and the two upper-case digits. An
`ord(c)` of 256 or more, which no `bytes` has, is an `IndexError`. -/
def QuoteThen (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) : Prop :=
  IsBytesThen W c s R fun s => Then (W.len c s) R fun n s =>
    (n ≠ 1 → R = (.error (.assertionError ""), s)) ∧
    (n = 1 → Then (W.ord c s) R fun x s =>
      (x < 256 → k [61, upperDigit (x / 16), upperDigit (x % 16)] s) ∧
      (256 ≤ x → R = (.error (.indexError "index out of range"), s)))

/-- `ishex(c)`: the object of the first of the ranges `0-9`, `a-f`, `A-F` that is true, or that of the last. -/
def IshexThen (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) : Prop :=
  IsBytesThen W c s R fun s =>
  BetweenThen W c 48 57 s R fun r s => Then (W.truth r s) R fun b s => if b then k r s else
  BetweenThen W c 97 102 s R fun r s => Then (W.truth r s) R fun b s => if b then k r s else
  BetweenThen W c 65 70 s R k

/-- The next item of a loop `for c in ...`: `item c it s` with the iterator after it, or `done s` at the end. -/
def NextThen (W : QWorld σ) (it : It) (s : σ) (R : Py γ × σ) (done : σ → Prop) (item : Val → It → σ → Prop) : Prop :=
  match it with
  | .ints [] => done s
  | .ints (c :: l) => item (.int c) (.ints l) s
  | .obj r => Then (W.next r s) R fun v s => match v with
    | none => done s
    | some c => item c (.obj r) s

/-- `bytes((c,))`: `c` is asked for `__index__`, and the number has to be a byte. -/
def ByteThen (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : Nat → σ → Prop) : Prop :=
  Then (W.index c s) R fun n s =>
    (0 ≤ n ∧ n < 256 → k n.toNat s) ∧ (¬(0 ≤ n ∧ n < 256) → R = (.error (.valueError "bytes must be in range(0, 256)"), s))

/-- The value of a hexadecimal digit, upper or lower case: its place among the digits. -/
def hexValue (c : Nat) : Option Nat :=
  match (List.range 16).find? fun d => upperDigit d == c with
  | some d => some d
  | none => (List.range 16).find? fun d => 10 ≤ d && 97 + (d - 10) == c

/-- `unhex(s)`: the items in order, each one made a byte; the first that is no digit is an `AssertionError` that names it;
otherwise the number with these digits. -/
def UnhexThen (W : QWorld σ) (fuel : Nat) (v : Val) (s : σ) (R : Py γ × σ) (k : Nat → σ → Prop) : Prop :=
  Then (W.iter v s) R fun it s =>
    LoopThen (fun (x : It × Nat) s again k =>
      NextThen W x.1 s R (k x.2) fun c it s => ByteThen W c s R fun c s =>
        match hexValue c with
        | some d => again (it, x.2 * 16 + d) s
        | none => R = (.error (.assertionError ("non-hex digit " ++ Base64.txt (Path.bytesReprNt [c]))), s)) R k fuel (it, 0) s

/-! ### `encode` -/

/-- `b2a_qp(data, quotetabs=, header=)`: the buffer, the truth of the two flags in this order, and then the C function in text
mode on the bytes that the buffer shows now. -/
def B2aThen (W : QWorld σ) (data quotetabs header : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) : Prop :=
  Then (W.buffer data s) R fun d s => Then (W.truth quotetabs s) R fun q s => Then (W.truth header s) R fun h s =>
    k (b2aQp (W.rd d s) ⟨q, true, h⟩) s

/-- `a2b_qp(data, header=)`: an ASCII `str` or a buffer, the truth of `header`, and then the C function. -/
def A2bThen (W : QWorld σ) (data header : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W.toBWorld data s R fun d s => Then (W.truth header s) R fun h s =>
    k (a2bQpLoop h ((W.rd d s).length + 1) (W.rd d s)) s

/-- `output.write(b)`: the attribute, and then the call. -/
def WriteThen (F : QFiles σ) (b : Val) (s : σ) (R : Py γ × σ) (k : σ → Prop) : Prop :=
  Then (F.writer s) R fun w s => Then (F.write w b s) R fun _ s => k s

/-- What is written for the piece `t` of a line: a space or tab at its end is quoted, and so is a lone `.`. -/
def guardEnd (t : List Nat) : List Nat :=
  match t.getLast? with
  | some 32 => t.dropLast ++ [61, 50, 48]
  | some 9 => t.dropLast ++ [61, 48, 57]
  | _ => if t = [46] then [61, 50, 69] else t

/-- The soft line breaks: while more than 76 characters are left, 75 of them, `=` and a newline are written. -/
def SoftThen (F : QFiles σ) (this : List Nat) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) : Prop :=
  LoopThen (fun (t : List Nat) s again k =>
    if 76 < t.length then WriteThen F (.bytes (guardEnd (t.take 75) ++ [61, 10])) s R (again (t.drop 75)) else k t s)
    R k (this.length + 1) this s

/-- The characters of a line, joined in `out`: each item is made a byte, `needsquoting` decides, its value is tested, and then
the truth of `header`, even when the byte is no space; a space that stays is `_` when `header` is true. -/
def CharsThen (W : QWorld σ) (fuel : Nat) (quotetabs header : Val) (it : It) (s : σ) (R : Py γ × σ)
    (k : List Nat → σ → Prop) : Prop :=
  LoopThen (fun (x : It × List Nat) s again k =>
    NextThen W x.1 s R (k x.2) fun c it s => ByteThen W c s R fun c s =>
      NeedsThen W (.bytes [c]) quotetabs header s R fun r s => Then (W.truth r s) R fun b s => Then (W.truth header s) R fun h s =>
        again (it, x.2 ++ if b then [61, upperDigit (c / 16), upperDigit (c % 16)] else if h ∧ c = 32 then [95] else [c]) s)
    R k fuel (it, []) s

/-- The line without its newline, and the newline that was taken off: `line[-1:] == b'\n'`, then `line[:-1]`. -/
def StripThen (W : QWorld σ) (line : Val) (s : σ) (R : Py γ × σ) (k : Val → List Nat → σ → Prop) : Prop :=
  Then (W.slice line (some (-1)) none s) R fun e s => Then (W.cmp .eq e [10] s) R fun r s => Then (W.truth r s) R fun b s =>
    if b then Then (W.slice line none (some (-1)) s) R fun l s => k l [10] s else k line [] s

/-- The last piece of the line before, if there is one, is written with this end. -/
def PrevThen (F : QFiles σ) (prev : Option (List Nat)) (lineEnd : List Nat) (s : σ) (R : Py γ × σ) (k : σ → Prop) : Prop :=
  match prev with
  | none => k s
  | some p => WriteThen F (.bytes (guardEnd p ++ lineEnd)) s R k

/-- `encode(input, output, quotetabs, header)` as steps to the outcome `R`. With `binascii`: one read, `b2a_qp`, one write.
Without: a line is read, stripped and encoded; only then the last piece of the line before is written, with a newline; then the
soft-broken pieces of this line; its last piece waits. A false line ends the loop, and the piece that waits is written with the
newline that was taken off its line, or with nothing. An exception of any step ends it all, and nothing that waits is
written. -/
def EncodeSteps (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat) (quotetabs : Val) (header : Option Val) (s : σ)
    (R : Py Unit × σ) : Prop :=
  let header := header.getD (.bool false)
  if accel then
    Then (F.read s) R fun data s => B2aThen W data quotetabs header s R fun o s => WriteThen F (.bytes o) s R fun s => R = (.ok (), s)
  else
    LoopThen (fun (x : Option (List Nat) × List Nat) s again k =>
      Then (F.readline s) R fun line s => Then (W.truth line s) R fun b s =>
        if b then StripThen W line s R fun line stripped s => Then (W.iter line s) R fun it s =>
          CharsThen W fuel quotetabs header it s R fun this s => PrevThen F x.1 [10] s R fun s =>
          SoftThen F this s R fun rest s => again (some rest, stripped) s
        else k x s)
      R (fun x s => PrevThen F x.1 x.2 s R fun s => R = (.ok (), s)) fuel (none, []) s

/-! ### `decode` -/

/-- `x[i:j] == b` as a condition. -/
def PieceThen (W : QWorld σ) (x : Val) (i j : Int) (b : List Nat) (s : σ) (R : Py γ × σ) (k : Bool → σ → Prop) : Prop :=
  Then (W.slice x (some i) (some j) s) R fun y s => Then (W.cmp .eq y b s) R fun r s => Then (W.truth r s) R k

/-- `ishex(x[i:j])` as a condition. -/
def PieceHexThen (W : QWorld σ) (x : Val) (i j : Int) (s : σ) (R : Py γ × σ) (k : Bool → σ → Prop) : Prop :=
  Then (W.slice x (some i) (some j) s) R fun y s => IshexThen W y s R fun r s => Then (W.truth r s) R k

/-- Where the line ends: its length, and `partial`, when its last item is no newline; else the place after the last item that
is no space, tab or carriage return, and not `partial`. -/
def LineEndThen (W : QWorld σ) (line : Val) (s : σ) (R : Py γ × σ) (k : Int → Bool → σ → Prop) : Prop :=
  Then (W.len line s) R fun n s =>
    if n > 0 then PieceThen W line (n - 1) n [10] s R fun b s =>
      if b then LoopThen (fun (n : Int) s again k =>
          if n > 0 then Then (W.slice line (some (n - 1)) (some n) s) R fun x s => Then (W.elem x [32, 9, 13] s) R fun b s =>
            if b then again (n - 1) s else k n s
          else k n s) R (fun n s => k n false s) (n.toNat + 1) (n - 1) s
      else k n true s
    else k n true s

/-- The items of the line from `i` to `n`, added to `new`: `_` with a true `header` is a space; any item but `=` stays; a `=`
that ends the line, when the line had a newline, is a soft break; `==` is `=`; `=` and two hexadecimal digits are their byte;
any other `=` stays. -/
def ItemsThen (W : QWorld σ) (fuel : Nat) (header line : Val) (n : Int) (part : Bool) (new : Val) (s : σ) (R : Py γ × σ)
    (k : Val → Bool → σ → Prop) : Prop :=
  LoopThen (fun (x : Int × Val) s again k =>
    let i := x.1
    let keep (c : Val) (m : Int) (s : σ) : Prop := Then (W.add x.2 c s) R fun new s => again (i + m, new) s
    if i < n then
      Then (W.slice line (some i) (some (i + 1)) s) R fun c s =>
      let other (s : σ) : Prop :=
        Then (W.cmp .ne c [61] s) R fun r s => Then (W.truth r s) R fun b s => if b then keep c 1 s else
          let plain (s : σ) : Prop := keep c 1 s
          let hex (s : σ) : Prop :=
            if i + 2 < n then
              PieceHexThen W line (i + 1) (i + 2) s R fun b s => if b then
                PieceHexThen W line (i + 2) (i + 3) s R fun b s => if b then
                  Then (W.slice line (some (i + 1)) (some (i + 3)) s) R fun y s => UnhexThen W fuel y s R fun v s =>
                    ByteThen W (.int v) s R fun b s => keep (.bytes [b]) 3 s
                else plain s
              else plain s
            else plain s
          if i + 1 = n ∧ part = false then k (x.2, true) s
          else if i + 1 < n then PieceThen W line (i + 1) (i + 2) [61] s R fun b s => if b then keep (.bytes [61]) 2 s else hex s
          else hex s
      Then (W.cmp .eq c [95] s) R fun r s => Then (W.truth r s) R fun b s =>
        if b then Then (W.truth header s) R fun b s => if b then keep (.bytes [32]) 1 s else other s else other s
    else k (x.2, part) s) R (fun x s => k x.1 x.2 s) (n.toNat + 1) (0, new) s

/-- `decode(input, output, header)` as steps to the outcome `R`. With `binascii`: one read, `a2b_qp`, one write. Without: each
line is added to `new`; when it does not end in a soft break, or in no newline, `new` and a newline are written, and `new`
starts again. A false line ends the loop, and what is left in `new`, if it is true, is written. -/
def DecodeSteps (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat) (header : Option Val) (s : σ) (R : Py Unit × σ) : Prop :=
  let header := header.getD (.bool false)
  if accel then
    Then (F.read s) R fun data s => A2bThen W data header s R fun o s => WriteThen F (.bytes o) s R fun s => R = (.ok (), s)
  else
    LoopThen (fun (new : Val) s again k =>
      Then (F.readline s) R fun line s => Then (W.truth line s) R fun b s =>
        if b then LineEndThen W line s R fun n part s => ItemsThen W fuel header line n part new s R fun new part s =>
          if part then again new s
          else Then (F.writer s) R fun w s => Then (W.add new (.bytes [10]) s) R fun x s => Then (F.write w x s) R fun _ s =>
            again (.bytes []) s
        else k new s)
      R (fun new s => Then (W.truth new s) R fun b s => if b then WriteThen F new s R fun s => R = (.ok (), s) else R = (.ok (), s))
      fuel (.bytes []) s

/-! ### The steps and the programs -/

theorem isBytes_iff (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : Unit → σ → Prop) :
    Then (assertBytes W c s) R k ↔ IsBytesThen W c s R fun s => k () s := by
  simp only [assertBytes, IsBytesThen, then_bind, then_ite, then_pure, then_raise]

theorem between_iff (W : QWorld σ) (c : Val) (lo hi : Nat) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) :
    Then (betweenE W c lo hi s) R k ↔ BetweenThen W c lo hi s R k := by
  simp only [betweenE, BetweenThen, then_bind, then_ite, then_pure]

theorem needs_iff (W : QWorld σ) (c q h : Val) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) :
    Then (needsquotingE W c q h s) R k ↔ NeedsThen W c q h s R k := by
  simp only [needsquotingE, NeedsThen, then_bind, then_ite, then_pure, isBytes_iff, between_iff]

theorem hexAt_eq (x : Nat) : (hexAt x : EM σ Nat) = if x < 16 then pure (upperDigit x) else raise (.indexError "index out of range") := by
  by_cases h : x < 16
  · have : ∀ x, x < 16 → HEX[x]? = some (upperDigit x) := by decide
    simp only [hexAt, this x h, h, if_true]
  · have : HEX[x]? = none := by
      rw [List.getElem?_eq_none_iff]
      show 16 ≤ x
      omega
    simp only [hexAt, this, h, if_false]

theorem quote_iff (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (quoteE W c s) R k ↔ QuoteThen W c s R k := by
  simp only [quoteE, QuoteThen, then_bind, isBytes_iff, then_ite, then_raise]
  unfold IsBytesThen
  refine then_congr fun b s => ?_
  split
  · refine then_congr fun n s => ?_
    by_cases hn : n = 1
    · simp only [hn, if_true, ne_eq, not_true, false_implies, true_and, true_implies]
      refine then_congr fun x s => ?_
      have hm : x % 16 < 16 := Nat.mod_lt _ (by omega)
      by_cases hx : x < 256
      · have hd : x / 16 < 16 := by omega
        have : ¬ 256 ≤ x := by omega
        simp only [hexAt_eq, hd, hm, if_true, then_pure, hx, this, true_implies, false_implies, and_true]
      · have hd : ¬ x / 16 < 16 := by omega
        have : 256 ≤ x := by omega
        simp only [hexAt_eq, hd, if_false, then_raise, hx, this, true_implies, false_implies, true_and]
    · simp only [hn, if_false, ne_eq, not_false_iff, true_implies, false_implies, and_true]
  · rfl

theorem ishex_iff (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : Val → σ → Prop) :
    Then (ishexE W c s) R k ↔ IshexThen W c s R k := by
  simp only [ishexE, IshexThen, then_bind, then_ite, then_pure, isBytes_iff, between_iff]

theorem next_iff (W : QWorld σ) (it : It) (s : σ) (R : Py γ × σ) (k : Option (Val × It) → σ → Prop) :
    Then (nextE W it s) R k ↔ NextThen W it s R (k none) fun c it s => k (some (c, it)) s := by
  cases it with
  | ints l => cases l <;> simp only [nextE, NextThen, then_pure]
  | obj r =>
    simp only [nextE, NextThen, then_bind, then_pure]
    refine then_congr fun v s => ?_
    cases v <;> rfl

theorem byte_iff (W : QWorld σ) (c : Val) (s : σ) (R : Py γ × σ) (k : Nat → σ → Prop) :
    Then (toByteE W c s) R k ↔ ByteThen W c s R k := by
  simp only [toByteE, ByteThen, then_bind, then_ite, then_pure, then_raise]
  refine then_congr fun n s => ?_
  split
  · rename_i h; simp only [h, true_implies, not_true, false_implies, and_true, and_self]
  · rename_i h; simp only [h, false_implies, not_false_iff, true_implies, true_and]

theorem digit_eq {c : Nat} (h : c < 256) : (digitE c : EM σ Nat) = match hexValue c with
    | some d => pure d
    | none => raise (.assertionError ("non-hex digit " ++ Base64.txt (Path.bytesReprNt [c]))) := by
  have key : ∀ c, c < 256 → hexValue c = if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - (97 - 10))
      else if 65 ≤ c ∧ c ≤ 70 then some (c - (65 - 10)) else none := by decide +kernel
  rw [key c h, digitE]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem byteThen_congr {W : QWorld σ} {c : Val} {s : σ} {R : Py γ × σ} {k k' : Nat → σ → Prop}
    (h : ∀ n s, n < 256 → (k n s ↔ k' n s)) : ByteThen W c s R k ↔ ByteThen W c s R k' := by
  unfold ByteThen
  refine then_congr fun n s => and_congr_left fun _ => ?_
  refine forall_congr' fun hn => h _ _ (by omega)

theorem nextThen_congr {W : QWorld σ} {it : It} {s : σ} {R : Py γ × σ} {d d' : σ → Prop} {k k' : Val → It → σ → Prop}
    (hd : ∀ s, d s ↔ d' s) (h : ∀ c it s, k c it s ↔ k' c it s) : NextThen W it s R d k ↔ NextThen W it s R d' k' := by
  have e1 : d = d' := by funext s; exact propext (hd s)
  have e2 : k = k' := by funext c it s; exact propext (h c it s)
  rw [e1, e2]

theorem unhex_iff (W : QWorld σ) (fuel : Nat) (v : Val) (s : σ) (R : Py γ × σ) (k : Nat → σ → Prop) :
    Then (unhexE W fuel v s) R k ↔ UnhexThen W fuel v s R k := by
  simp only [unhexE, UnhexThen, then_bind]
  refine then_congr fun it s => (loop_iff (fun x s again => ?_) fuel (it, 0) s).symm
  obtain ⟨it, n⟩ := x
  simp only [unhexPass, then_bind, next_iff]
  refine nextThen_congr (fun s => ?_) fun c it s => ?_
  · simp only [then_pure, onward]
  · simp only [then_bind, byte_iff]
    refine byteThen_congr fun c s hc => ?_
    rw [digit_eq hc]
    cases hexValue c <;> simp only [then_pure, then_raise, onward]

theorem b2a_iff (W : QWorld σ) (d q h : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (b2aQpE W d q h s) R k ↔ B2aThen W d q h s R k := by
  simp only [b2aQpE, B2aThen, then_bind, then_now, then_ok]

theorem asciiBuffer_ok (l : List Nat) : asciiBuffer (.bytes l) = .ok l := rfl

theorem a2b_iff (W : QWorld σ) (d h : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (a2bQpE W d h s) R k ↔ A2bThen W d h s R k := by
  simp only [a2bQpE, A2bThen, then_bind, then_now, ascii_iff]
  have : ∀ l h, a2bQp (.bytes l) h = .ok (a2bQpLoop h (l.length + 1) l) := fun _ _ => rfl
  simp only [this, then_ok]

theorem write_iff (F : QFiles σ) (b : Val) (s : σ) (R : Py γ × σ) (k : Unit → σ → Prop) :
    Then ((do let w ← F.writer; F.write w b : EM σ Unit) s) R k ↔ WriteThen F b s R fun s => k () s := by
  simp only [then_bind, WriteThen]

/-- On one byte `needsquoting`, `quote` and their tests run no code but the truth of a flag. -/
theorem quote_byte (W : QWorld σ) (c : Nat) (hc : c < 256) (s : σ) :
    quoteE W (.bytes [c]) s = (.ok [61, upperDigit (c / 16), upperDigit (c % 16)], s) := by
  have : Then (quoteE W (.bytes [c]) s) (quoteE W (.bytes [c]) s) (Ends (quoteE W (.bytes [c]) s)) := (ends_iff _ _).2 rfl
  rw [quote_iff] at this
  simp only [QuoteThen, IsBytesThen, W.isBytes_v (.bytes [c]) s rfl, W.len_bytes, then_ok, W.ord_byte, Val.isBytesV, if_true,
    List.length_singleton] at this
  exact (this.2 rfl).1 hc

theorem writeE_iff (W : QWorld σ) (F : QFiles σ) (t e : List Nat) (s : σ) (R : Py γ × σ) (k : Unit → σ → Prop) :
    Then (writeE W F t e s) R k ↔ WriteThen F (.bytes (guardEnd t ++ e)) s R fun s => k () s := by
  simp only [writeE, then_bind, WriteThen]
  refine then_congr fun w s => ?_
  unfold guardEnd
  have q (c : Nat) (hc : c < 256) := quote_byte W c hc s
  cases hl : t.getLast? with
  | none =>
    have : t = [] := by simpa using hl
    subst this
    simp
  | some l =>
    dsimp only
    by_cases h1 : l = 32
    · subst h1
      simp only [true_or, if_true, then_bind, q 32 (by omega), then_ok]
      rfl
    · by_cases h2 : l = 9
      · subst h2
        simp only [or_true, if_true, then_bind, q 9 (by omega), then_ok]
        rfl
      · simp only [h1, h2, or_self, if_false]
        by_cases h3 : t = [46]
        · subst h3
          have h4 : l = 46 := by simpa using hl.symm
          subst h4
          simp only [if_true, then_bind, q 46 (by omega), then_ok]
          rfl
        · simp only [h3, if_false]
          split
          · rename_i h; exact absurd (Option.some.inj h) h1
          · rename_i h; exact absurd (Option.some.inj h) h2
          · rfl

theorem prev_iff (W : QWorld σ) (F : QFiles σ) (p : Option (List Nat)) (e : List Nat) (s : σ) (R : Py γ × σ) (k : Unit → σ → Prop) :
    Then (writePrev W F p e s) R k ↔ PrevThen F p e s R fun s => k () s := by
  cases p with
  | none => simp only [writePrev, PrevThen, then_pure]
  | some p => simp only [writePrev, PrevThen, writeE_iff]

theorem soft_iff (W : QWorld σ) (F : QFiles σ) (t : List Nat) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (whileE (softPass W F) (t.length + 1) t s) R k ↔ SoftThen F t s R k := by
  refine (loop_iff (fun t s again => ?_) _ t s).symm
  simp only [softPass, then_ite, then_bind, writeE_iff, then_pure, onward, gt_iff_lt]

theorem strip_iff (W : QWorld σ) (l : Val) (s : σ) (R : Py γ × σ) (k : Val × List Nat → σ → Prop) :
    Then (stripNl W l s) R k ↔ StripThen W l s R fun l e s => k (l, e) s := by
  simp only [stripNl, StripThen, then_bind, then_ite, then_pure]

theorem chars_iff (W : QWorld σ) (fuel : Nat) (q h : Val) (it : It) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (whileE (charPass W q h) fuel (it, []) s) R k ↔ CharsThen W fuel q h it s R k := by
  refine (loop_iff (fun x s again => ?_) fuel (it, []) s).symm
  obtain ⟨it, n⟩ := x
  simp only [charPass, then_bind, next_iff]
  refine nextThen_congr (fun s => ?_) fun c it s => ?_
  · simp only [then_pure, onward]
  · simp only [then_bind, byte_iff]
    refine byteThen_congr fun c s hc => ?_
    simp only [needs_iff]
    have : ∀ (k k' : Val → σ → Prop), (∀ r s, k r s ↔ k' r s) → (NeedsThen W (.bytes [c]) q h s R k ↔ NeedsThen W (.bytes [c]) q h s R k') := by
      intro k k' hk
      have : k = k' := by funext r s; exact propext (hk r s)
      rw [this]
    refine this _ _ fun r s => ?_
    refine then_congr fun b s => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, then_pure, then_bind, onward, List.cons.injEq, and_true]
    · have h32 : ¬ ([61, upperDigit (c / 16), upperDigit (c % 16)] = [32]) := by simp
      simp only [if_true, then_bind, quote_byte W c hc, then_ok, then_pure, onward, h32, and_false, if_false]

theorem encode_iff (W : QWorld σ) (F : QFiles σ) (a : Bool) (fuel : Nat) (q : Val) (h : Option Val) (s : σ) (R : Py Unit × σ) :
    EncodeSteps W F a fuel q h s R ↔ R = encodeE W F a fuel q h s := by
  rw [← ends_iff]
  unfold EncodeSteps encodeE
  cases a
  · simp only [Bool.false_eq_true, if_false, then_bind]
    refine (loop_iff (pass := encodePass W F fuel q (h.getD (.bool false))) (fun x s again => ?_) fuel (none, []) s).trans ?_
    rotate_left
    · refine then_congr fun x s => ?_
      simp only [prev_iff, Ends]
    · obtain ⟨p, e⟩ := x
      simp only [encodePass, then_bind, then_ite, then_pure, strip_iff, chars_iff, prev_iff, soft_iff, onward]
  · simp only [if_true, then_bind, b2a_iff, WriteThen]
    exact Iff.rfl

theorem piece_iff (W : QWorld σ) (x : Val) (i j : Int) (b : List Nat) (s : σ) (R : Py γ × σ) (k : Bool → σ → Prop) :
    Then (pieceIs W x i j b s) R k ↔ PieceThen W x i j b s R k := by
  simp only [pieceIs, PieceThen, then_bind]

theorem pieceHex_iff (W : QWorld σ) (x : Val) (i j : Int) (s : σ) (R : Py γ × σ) (k : Bool → σ → Prop) :
    Then (pieceHex W x i j s) R k ↔ PieceHexThen W x i j s R k := by
  simp only [pieceHex, PieceHexThen, then_bind, ishex_iff]

theorem lineEnd_iff (W : QWorld σ) (l : Val) (s : σ) (R : Py γ × σ) (k : Int × Bool → σ → Prop) :
    Then (lineEndE W l s) R k ↔ LineEndThen W l s R fun n p s => k (n, p) s := by
  simp only [lineEndE, LineEndThen, then_bind, then_ite, then_pure, piece_iff]
  refine then_congr fun n s => ?_
  have : ∀ s, Then (whileE (trimPass W l) (n.toNat + 1) (n - 1) s) R (fun n s => k (n, false) s) ↔ _ := fun s =>
    (loop_iff (pass := trimPass W l) (R := R) (k := fun n s => k (n, false) s) (step := fun (n : Int) s again k =>
          if n > 0 then Then (W.slice l (some (n - 1)) (some n) s) R fun x s => Then (W.elem x [32, 9, 13] s) R fun b s =>
            if b then again (n - 1) s else k n s
          else k n s) (fun n s again => by simp only [trimPass, then_ite, then_bind, then_pure, onward]) (n.toNat + 1) (n - 1) s).symm
  simp only [this]

theorem items_iff (W : QWorld σ) (fuel : Nat) (h l : Val) (n : Int) (p : Bool) (new : Val) (s : σ) (R : Py γ × σ)
    (k : Val × Bool → σ → Prop) :
    Then (whileE (bodyPass W fuel h l n p) (n.toNat + 1) (0, new) s) R k ↔
      ItemsThen W fuel h l n p new s R fun v p s => k (v, p) s := by
  refine (loop_iff (fun x s again => ?_) _ (0, new) s).symm
  obtain ⟨i, new⟩ := x
  simp only [bodyPass, then_ite, then_bind, then_pure, piece_iff, pieceHex_iff, unhex_iff, byte_iff, onward, Bool.false_eq_true,
    if_false]

theorem decode_iff (W : QWorld σ) (F : QFiles σ) (a : Bool) (fuel : Nat) (h : Option Val) (s : σ) (R : Py Unit × σ) :
    DecodeSteps W F a fuel h s R ↔ R = decodeE W F a fuel h s := by
  rw [← ends_iff]
  unfold DecodeSteps decodeE
  cases a
  · simp only [Bool.false_eq_true, if_false, then_bind]
    refine (loop_iff (pass := decodePass W F fuel (h.getD (.bool false))) (fun x s again => ?_) fuel (Val.bytes []) s).trans ?_
    rotate_left
    · refine then_congr fun x s => ?_
      simp only [then_bind, then_ite, then_pure, WriteThen]
      exact Iff.rfl
    · simp only [decodePass, then_bind, then_ite, then_pure, lineEnd_iff, items_iff, onward]
  · simp only [if_true, then_bind, a2b_iff, WriteThen]
    exact Iff.rfl

/-! ### `encodestring` and `decodestring` -/

/-- `BytesIO(v)`: empty for `None`, else the bytes behind the buffer of `v` at this moment. -/
def InitThen (W : QWorld σ) (v : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) : Prop :=
  (v = .none → k [] s) ∧ (v ≠ .none → Then (W.buffer v s) R fun d s => k (W.rd d s) s)

theorem init_iff (W : QWorld σ) (v : Val) (s : σ) (R : Py γ × σ) (k : List Nat → σ → Prop) :
    Then (initE W v s) R k ↔ InitThen W v s R k := by
  unfold initE InitThen
  by_cases h : v = .none
  · simp only [h, if_true, then_pure, true_implies, ne_eq, not_true, false_implies, and_true]
  · simp only [h, if_false, then_bind, then_now, then_ok, ne_eq, not_false_iff, true_implies, false_implies, true_and]

/-- `R` is the outcome of the function whose call of `encode` or `decode` on the two `BytesIO` had the outcome `Q`: its
exception, or what was written. -/
def ValueOf (Q : Py Unit × (σ × (List Nat × List Nat))) (R : Py (List Nat) × σ) : Prop :=
  (∀ e t, Q = (.error e, t) → R = (.error e, t.1)) ∧ (∀ t, Q = (.ok (), t) → R = (.ok t.2.2, t.1))

theorem valueOf_iff (d : List Nat) (body : EM (σ × (List Nat × List Nat)) Unit) (s : σ) (R : Py (List Nat) × σ) :
    ValueOf (body (s, (d, []))) R ↔ R = onBytes d body s := by
  unfold ValueOf onBytes
  rcases body (s, (d, [])) with ⟨e | ⟨⟩, t⟩
  · simp only [Prod.mk.injEq, Except.error.injEq, reduceCtorEq, false_and, false_implies, implies_true, and_true]
    exact ⟨fun h => h e t ⟨rfl, rfl⟩, fun h e' t' ht => by rw [h, ht.1, ht.2]⟩
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, true_and]
    exact ⟨fun h => h t rfl, fun h t' ht => by rw [h, ht]⟩

/-- `encodestring(v, quotetabs, header)`: with `binascii` it is `b2a_qp`; without, what `encode` writes to a `BytesIO` for the
data of `v`, with the two flags as they were given, or `False`. -/
def EncodestringSteps (W : QWorld σ) (accel : Bool) (v : Val) (quotetabs header : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    Prop :=
  let quotetabs := quotetabs.getD (.bool false)
  let header := header.getD (.bool false)
  if accel then B2aThen W v quotetabs header s R fun o s => R = (.ok o, s)
  else InitThen W v s R fun d s =>
    ∃ Q, EncodeSteps (W.up _) (bytesIO W) false (d.length + 1) quotetabs (some header) (s, (d, [])) Q ∧ ValueOf Q R

/-- `decodestring(v, header)`: with `binascii` it is `a2b_qp`; without, what `decode` writes to a `BytesIO`. -/
def DecodestringSteps (W : QWorld σ) (accel : Bool) (v : Val) (header : Option Val) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  let header := header.getD (.bool false)
  if accel then A2bThen W v header s R fun o s => R = (.ok o, s)
  else InitThen W v s R fun d s =>
    ∃ Q, DecodeSteps (W.up _) (bytesIO W) false (d.length + 1) (some header) (s, (d, [])) Q ∧ ValueOf Q R

theorem then_onBytes (d : List Nat) (body : EM (σ × (List Nat × List Nat)) Unit) (s : σ) (R : Py (List Nat) × σ) :
    Then (onBytes d body s) R (Ends R) ↔ ∃ Q, Q = body (s, (d, [])) ∧ ValueOf Q R := by
  rw [ends_iff, ← valueOf_iff]
  exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩

theorem encodestring_iff (W : QWorld σ) (a : Bool) (v : Val) (q h : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    EncodestringSteps W a v q h s R ↔ R = encodestringE W a v q h s := by
  rw [← ends_iff]
  unfold EncodestringSteps encodestringE
  cases a
  · simp only [Bool.false_eq_true, if_false, then_bind, init_iff, then_onBytes, encode_iff]
  · simp only [if_true, b2a_iff]
    exact Iff.rfl

theorem decodestring_iff (W : QWorld σ) (a : Bool) (v : Val) (h : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    DecodestringSteps W a v h s R ↔ R = decodestringE W a v h s := by
  rw [← ends_iff]
  unfold DecodestringSteps decodestringE
  cases a
  · simp only [Bool.false_eq_true, if_false, then_bind, init_iff, then_onBytes, decode_iff]
  · simp only [if_true, a2b_iff]
    exact Iff.rfl

end

/-! ### The statements -/

abbrev FnNeeds := {σ : Type} → QWorld σ → Val → Val → Val → EM σ Val
abbrev FnQuote := {σ : Type} → QWorld σ → Val → EM σ (List Nat)
abbrev FnIshex := {σ : Type} → QWorld σ → Val → EM σ Val
abbrev FnUnhex := {σ : Type} → QWorld σ → Nat → Val → EM σ Nat
abbrev FnEncode := {σ : Type} → QWorld σ → QFiles σ → Bool → Nat → Val → Option Val → EM σ Unit
abbrev FnDecode := {σ : Type} → QWorld σ → QFiles σ → Bool → Nat → Option Val → EM σ Unit
abbrev FnEncodestring := {σ : Type} → QWorld σ → Bool → Val → Option Val → Option Val → EM σ (List Nat)
abbrev FnDecodestring := {σ : Type} → QWorld σ → Bool → Val → Option Val → EM σ (List Nat)

/-- `f` is `needsquoting`: `NeedsThen` for every object, every flag and every world. -/
def NeedsquotingIs (f : FnNeeds) : Prop := ∀ (σ : Type) (W : QWorld σ) (c q h : Val) (s : σ),
  NeedsThen W c q h s (f W c q h s) (Ends (f W c q h s))
/-- `f` is `quote`. -/
def QuoteIs (f : FnQuote) : Prop := ∀ (σ : Type) (W : QWorld σ) (c : Val) (s : σ), QuoteThen W c s (f W c s) (Ends (f W c s))
/-- `f` is `ishex`. -/
def IshexIs (f : FnIshex) : Prop := ∀ (σ : Type) (W : QWorld σ) (c : Val) (s : σ), IshexThen W c s (f W c s) (Ends (f W c s))
/-- `f` is `unhex`; `fuel` bounds the items. -/
def UnhexIs (f : FnUnhex) : Prop := ∀ (σ : Type) (W : QWorld σ) (fuel : Nat) (v : Val) (s : σ),
  UnhexThen W fuel v s (f W fuel v s) (Ends (f W fuel v s))
/-- `f` is `encode`; `fuel` bounds the lines and the items of a line. -/
def EncodeIs (f : FnEncode) : Prop := ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat) (q : Val)
  (h : Option Val) (s : σ), EncodeSteps W F accel fuel q h s (f W F accel fuel q h s)
/-- `f` is `decode`. -/
def DecodeIs (f : FnDecode) : Prop := ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat)
  (h : Option Val) (s : σ), DecodeSteps W F accel fuel h s (f W F accel fuel h s)
/-- `f` is `encodestring`. -/
def EncodestringIs (f : FnEncodestring) : Prop := ∀ (σ : Type) (W : QWorld σ) (accel : Bool) (v : Val) (q h : Option Val) (s : σ),
  EncodestringSteps W accel v q h s (f W accel v q h s)
/-- `f` is `decodestring`. -/
def DecodestringIs (f : FnDecodestring) : Prop := ∀ (σ : Type) (W : QWorld σ) (accel : Bool) (v : Val) (h : Option Val) (s : σ),
  DecodestringSteps W accel v h s (f W accel v h s)

theorem needsquoting_unique {f : FnNeeds} (H : NeedsquotingIs f) {σ : Type} (W : QWorld σ) (c q h : Val) (s : σ) :
    f W c q h s = needsquotingE W c q h s := (ends_iff _ _).1 ((needs_iff ..).2 (H σ W c q h s))
theorem quote_unique {f : FnQuote} (H : QuoteIs f) {σ : Type} (W : QWorld σ) (c : Val) (s : σ) : f W c s = quoteE W c s :=
  (ends_iff _ _).1 ((quote_iff ..).2 (H σ W c s))
theorem ishex_unique {f : FnIshex} (H : IshexIs f) {σ : Type} (W : QWorld σ) (c : Val) (s : σ) : f W c s = ishexE W c s :=
  (ends_iff _ _).1 ((ishex_iff ..).2 (H σ W c s))
theorem unhex_unique {f : FnUnhex} (H : UnhexIs f) {σ : Type} (W : QWorld σ) (n : Nat) (v : Val) (s : σ) :
    f W n v s = unhexE W n v s := (ends_iff _ _).1 ((unhex_iff ..).2 (H σ W n v s))
theorem encode_unique {f : FnEncode} (H : EncodeIs f) {σ : Type} (W : QWorld σ) (F : QFiles σ) (a : Bool) (n : Nat) (q : Val)
    (h : Option Val) (s : σ) : f W F a n q h s = encodeE W F a n q h s := (encode_iff ..).1 (H σ W F a n q h s)
theorem decode_unique {f : FnDecode} (H : DecodeIs f) {σ : Type} (W : QWorld σ) (F : QFiles σ) (a : Bool) (n : Nat)
    (h : Option Val) (s : σ) : f W F a n h s = decodeE W F a n h s := (decode_iff ..).1 (H σ W F a n h s)
theorem encodestring_unique {f : FnEncodestring} (H : EncodestringIs f) {σ : Type} (W : QWorld σ) (a : Bool) (v : Val)
    (q h : Option Val) (s : σ) : f W a v q h s = encodestringE W a v q h s := (encodestring_iff ..).1 (H σ W a v q h s)
theorem decodestring_unique {f : FnDecodestring} (H : DecodestringIs f) {σ : Type} (W : QWorld σ) (a : Bool) (v : Val)
    (h : Option Val) (s : σ) : f W a v h s = decodestringE W a v h s := (decodestring_iff ..).1 (H σ W a v h s)

def NeedsquotingBody : Prop := NeedsquotingIs needsquotingE
theorem needsquotingBody_proven : NeedsquotingBody := fun _ _ _ _ _ _ => (needs_iff ..).1 ((ends_iff _ _).2 rfl)
def QuoteBody : Prop := QuoteIs quoteE
theorem quoteBody_proven : QuoteBody := fun _ _ _ _ => (quote_iff ..).1 ((ends_iff _ _).2 rfl)
def IshexBody : Prop := IshexIs ishexE
theorem ishexBody_proven : IshexBody := fun _ _ _ _ => (ishex_iff ..).1 ((ends_iff _ _).2 rfl)
def UnhexBody : Prop := UnhexIs unhexE
theorem unhexBody_proven : UnhexBody := fun _ _ _ _ _ => (unhex_iff ..).1 ((ends_iff _ _).2 rfl)
def EncodeBody : Prop := EncodeIs encodeE
theorem encodeBody_proven : EncodeBody := fun _ _ _ _ _ _ _ _ => (encode_iff ..).2 rfl
def DecodeBody : Prop := DecodeIs decodeE
theorem decodeBody_proven : DecodeBody := fun _ _ _ _ _ _ _ => (decode_iff ..).2 rfl
def EncodestringBody : Prop := EncodestringIs encodestringE
theorem encodestringBody_proven : EncodestringBody := fun _ _ _ _ _ _ _ => (encodestring_iff ..).2 rfl
def DecodestringBody : Prop := DecodestringIs decodestringE
theorem decodestringBody_proven : DecodestringBody := fun _ _ _ _ _ _ => (decodestring_iff ..).2 rfl

end PyLean.TextLibs.Quopri.Any
