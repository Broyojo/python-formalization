import PyLean.TextLibs.BinasciiSpecUu
import PyLean.TextLibs.Chs.Laws

/-!
Lib/encodings/uu_codec.py, CPython 3.15.2: the mirror of its functions, the laws, and the proofs.
The line numbers are those of this file. io.BytesIO is the list of its bytes, `binascii.b2a_uu` and
`a2b_uu` are the models of BinasciiRest.lean, and `.encode('ascii')` is that of UnicodeObj.
-/

namespace PyLean.TextLibs.Uuc

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

/-- The argument input, by what BytesIO() and len() make of it: its bytes and its length (that of an array counts items), an object of a class without a buffer, or one whose buffer raises. -/
inductive In where
  | buffer (b : Bytes) (len : Py Nat)
  | other (cls : String)
  | raises (e : PyExc)
deriving Repr, DecidableEq
/-- None is no data for BytesIO(), and has no length. -/
def In.none : In := .buffer [] (.error (.typeError "object of type 'NoneType' has no len()"))
/-- errors: a text, or an object with what `errors == 'strict'` is as a condition -/
inductive Err where
  | text (t : Str)
  | other (eq : Py Bool)
deriving Repr, DecidableEq
/-- filename: a text, an object of a class without a method replace, or one whose replace('\n', '\\n') raises -/
inductive Fname where
  | text (t : Str)
  | other (cls : String)
  | raises (e : PyExc)
deriving Repr, DecidableEq
inductive Mode where
  | int (i : Int)
  | other (cls : String)
deriving Repr, DecidableEq

/-! ### The mirror -/

/-- assert errors == 'strict' (:17, :38) -/
def assertStrict (e : Err) : Py Unit :=
  (match e with | .text t => Except.ok (decide (t = lit "strict")) | .other r => r).bind fun b => if b then .ok () else .error (.assertionError "")
/-- BytesIO(input) (:18, :39) -/
def openIn : In → Py Bytes
  | .buffer b _ => .ok b
  | .other c => .error (.typeError ("a bytes-like object is required, not '" ++ tpCutS 100 c ++ "'"))
  | .raises e => .error e
/-- len(input) (:35, :68); the other two kinds do not get here. -/
def lenIn : In → Py Nat
  | .buffer _ n => n
  | .other c => .error (.typeError ("object of type '" ++ tpCutS 200 c ++ "' has no len()"))
  | .raises e => .error e
/-- t.replace(chr(a), b) -/
def putFor (a : Nat) (b t : Str) : Str := t.flatMap fun c => if c = a then b else [c]
/-- The two replacements (:24-25) -/
def shownName : Fname → Py Str
  | .text t => .ok (putFor 13 (lit "\\r") (putFor 10 (lit "\\n") t))
  | .other c => .error (.named "AttributeError" ("'" ++ tpCutS 100 c ++ "' object has no attribute 'replace'"))
  | .raises e => .error e
/-- mode & 0o777 (:28) -/
def modeBits : Mode → Py Nat
  | .int i => .ok (i % 512).toNat
  | .other c => .error (.typeError ("unsupported operand type(s) for &: '" ++ tpCutS 100 c ++ "' and 'int'"))
/-- '%o' % n -/
def oct (n : Nat) : Str := (Nat.toDigits 8 n).map Char.toNat
/-- text.encode('ascii') -/
def asAscii (t : Str) : Py Bytes := (asciiEnc {} (t.length + 1) [Chs.textO t]).map (·.1)
/-- The chunks of 45 bytes (:29-32), with a bound for their number -/
def encLoop : Nat → Bytes → Py Bytes
  | 0, _ => .error .modelFuel
  | n + 1, d =>
    let chunk := d.take 45
    if chunk = [] then .ok [] else
    (Binascii.b2aUuA (.bytes chunk) (.ok false)).bind fun l => (encLoop n (d.drop 45)).bind fun r => .ok (l ++ r)
/-- uu_encode(input, errors='strict', filename='<data>', mode=0o666) (:16-35) -/
def uuEncode (input : In) (errors : Option Err) (filename : Option Fname) (mode : Option Mode) : Py (Bytes × Nat) :=
  (assertStrict (errors.getD (.text (lit "strict")))).bind fun _ =>
  (openIn input).bind fun d =>
  (shownName (filename.getD (.text (lit "<data>")))).bind fun f =>
  (modeBits (mode.getD (.int 0o666))).bind fun m =>
  (asAscii (lit "begin " ++ oct m ++ lit " " ++ f ++ [10])).bind fun head =>
  (encLoop (d.length + 1) d).bind fun body =>
  (lenIn input).bind fun n => .ok (head ++ body ++ lit " \nend\n", n)

/-- readline() of a BytesIO with these bytes left: the line, and what is left then -/
def readLine : Bytes → Bytes × Bytes
  | [] => ([], [])
  | c :: r => if c = 10 then ([c], r) else ((c :: (readLine r).1), (readLine r).2)
/-- The first loop (:45-50): what is left behind the line -/
def findBegin : Nat → Bytes → Py Bytes
  | 0, _ => .error .modelFuel
  | n + 1, d =>
    let (s, r) := readLine d
    if s = [] then .error (.valueError "Missing \"begin\" line in input data")
    else if s.take 5 = lit "begin" then .ok r else findBegin n r
/-- The try statement (:57-62) -/
def decLine (s : Bytes) : Py Bytes := match Binascii.a2bUuA (.bytes s) with
  | .ok d => .ok d
  | .error (.named "Error" _) =>
    let nbytes := ((((s.headD 0 : Int) - 32) % 64) * 4 + 5) / 3
    Binascii.a2bUuA (.bytes (s.take nbytes.toNat))
  | .error e => .error e
/-- The second loop and the check behind it (:53-66) -/
def decLoop : Nat → Bytes → Py Bytes
  | 0, _ => .error .modelFuel
  | n + 1, d =>
    let (s, r) := readLine d
    if s = [] then .error (.valueError "Truncated input data")
    else if s = lit "end\n" then .ok []
    else (decLine s).bind fun a => (decLoop n r).bind fun b => .ok (a ++ b)
/-- uu_decode(input, errors='strict') (:37-68) -/
def uuDecode (input : In) (errors : Option Err) : Py (Bytes × Nat) :=
  (assertStrict (errors.getD (.text (lit "strict")))).bind fun _ =>
  (openIn input).bind fun d =>
  (findBegin (d.length + 1) d).bind fun r =>
  (decLoop (r.length + 1) r).bind fun out =>
  (lenIn input).bind fun n => .ok (out, n)

/-- self of the incremental classes: the name of its class and its attribute errors; none when it was deleted -/
structure Inc where
  cls : String
  errors : Option Err
def Inc.read (self : Inc) : Py Err := match self.errors with | some e => .ok e | none => .error (Chs.noErrors self.cls)
/-- Codec.encode(self, input, errors='strict') (:71-72) -/
def codecEncode (input : In) (errors : Option Err) : Py (Bytes × Nat) := uuEncode input (some (errors.getD (.text (lit "strict")))) none none
/-- Codec.decode(self, input, errors='strict') (:74-75) -/
def codecDecode (input : In) (errors : Option Err) : Py (Bytes × Nat) := uuDecode input (some (errors.getD (.text (lit "strict"))))
/-- IncrementalEncoder.encode(self, input, final=False) (:78-79) -/
def incEncode {φ : Type} (self : Inc) (input : In) (_final : Option φ) : Py Bytes := self.read.bind fun e => (uuEncode input (some e) none none).bind fun r => .ok r.1
/-- IncrementalDecoder.decode(self, input, final=False) (:82-83) -/
def incDecode {φ : Type} (self : Inc) (input : In) (_final : Option φ) : Py Bytes := self.read.bind fun e => (uuDecode input (some e)).bind fun r => .ok r.1

/-! ### The laws -/

/-- errors has to be 'strict', or an object that says it is equal to it. -/
def Strict {β} (e : Option Err) (y : Py β) (K : Prop) : Prop := (e = none ∨ e = some (.text (lit "strict")) ∨ e = some (.other (.ok true)) → K) ∧
  ((∃ t, e = some (.text t) ∧ t ≠ lit "strict") ∨ e = some (.other (.ok false)) → y = .error (.assertionError "")) ∧ ∀ x, e = some (.other (.error x)) → y = .error x
def Opened {β} (i : In) (y : Py β) (K : Bytes → Prop) : Prop := (∀ b n, i = .buffer b n → K b) ∧ (∀ e, i = .raises e → y = .error e) ∧
  ∀ c, i = .other c → y = .error (.typeError ("a bytes-like object is required, not '" ++ tpCutS 100 c ++ "'"))
/-- The length is asked last. -/
def Counted (i : In) (out : Bytes) (y : Py (Bytes × Nat)) : Prop := ∀ b n, i = .buffer b n → Then n y fun n => y = .ok (out, n)
/-- A line break in the name is a backslash and a letter. -/
def shown (t : Str) : Str := t.flatMap fun c => if c = 10 then [92, 110] else if c = 13 then [92, 114] else [c]
def Named {β} (f : Option Fname) (y : Py β) (K : Str → Prop) : Prop := (f = none → K (lit "<data>")) ∧ (∀ t, f = some (.text t) → K (shown t)) ∧ (∀ e, f = some (.raises e) → y = .error e) ∧
  ∀ c, f = some (.other c) → y = .error (.named "AttributeError" ("'" ++ tpCutS 100 c ++ "' object has no attribute 'replace'"))
def Moded {β} (m : Option Mode) (y : Py β) (K : Nat → Prop) : Prop := (m = none → K 0o666) ∧ (∀ i k : Int, ∀ n : Nat, m = some (.int i) → i = 512 * k + n → n < 512 → K n) ∧
  ∀ c, m = some (.other c) → y = .error (.typeError ("unsupported operand type(s) for &: '" ++ tpCutS 100 c ++ "' and 'int'"))
/-- The i-th 45 bytes, the last of them perhaps fewer -/
def chunks (d : Bytes) : List Bytes := (List.range ((d.length + 44) / 45)).map fun i => (d.drop (45 * i)).take 45
/-- The line of one chunk: its length as a character, four characters for three bytes, a line break -/
def encText (b : Bytes) : Bytes := (32 + b.length) :: Binascii.uuGroups 32 b ++ [10]
def EncodeAt (input : In) (errors : Option Err) (filename : Option Fname) (mode : Option Mode) (y : Py (Bytes × Nat)) : Prop :=
  Strict errors y <| Opened input y fun d => Named filename y fun f => Moded mode y fun m =>
  Then (asAscii (lit "begin " ++ oct m ++ [32] ++ f ++ [10])) y fun head => Counted input (head ++ (chunks d).flatMap encText ++ lit " \nend\n") y

/-- L is d in lines: each ends with its only line break, but the last one, which may have none. -/
inductive Lines : Bytes → List Bytes → Prop
  | nil : Lines [] []
  | last {l} (h : l ≠ []) (q : 10 ∉ l) : Lines l [l]
  | cons {a r L} (q : 10 ∉ a) (h : Lines r L) : Lines (a ++ 10 :: r) ((a ++ [10]) :: L)
def Begins (l : Bytes) : Prop := ∃ r, l = [98, 101, 103, 105, 110] ++ r
/-- A line as it is, or else as many characters of it as some other encoders mean: four for three bytes, rounded up in their way -/
def decText (l : Bytes) : Py Bytes := match Binascii.uuDecoded l with
  | .ok d => .ok d
  | .error _ => Binascii.uuDecoded (l.take ((4 * ((l.headD 0 + 224) % 64) + 5) / 3))
/-- The texts of these lines one behind the other, or the exception of the first that has none -/
inductive Texts : List Bytes → Py Bytes → Prop
  | nil : Texts [] (.ok [])
  | fail {l L e} (h : decText l = .error e) : Texts (l :: L) (.error e)
  | cons {l L a r} (h : decText l = .ok a) (q : Texts L r) : Texts (l :: L) (r.map (a ++ ·))
def DecodeAt (input : In) (errors : Option Err) (y : Py (Bytes × Nat)) : Prop :=
  Strict errors y <| Opened input y fun d => ∀ L, Lines d L →
    ((∀ l ∈ L, ¬Begins l) → y = .error (.valueError "Missing \"begin\" line in input data")) ∧
    ∀ pre b rest, L = pre ++ b :: rest → (∀ l ∈ pre, ¬Begins l) → Begins b →
      -- without a line `end`, all lines are decoded first
      (lit "end\n" ∉ rest → ∀ r, Texts rest r → Then r y fun _ => y = .error (.valueError "Truncated input data")) ∧
      ∀ body tail, rest = body ++ lit "end\n" :: tail → lit "end\n" ∉ body → ∀ r, Texts body r → Then r y fun out => Counted input out y
/-- The attribute errors of self is read first; K says what r is, and y is its first member. -/
def FirstOf (self : Inc) (A : Option Err → Py (Bytes × Nat) → Prop) (y : Py Bytes) : Prop :=
  (self.errors = none → y = .error (.named "AttributeError" ("'" ++ tpCutS 100 self.cls ++ "' object has no attribute 'errors'"))) ∧
  ∀ e, self.errors = some e → ∀ r, A (some e) r → Then r y fun p => y = .ok p.1

/-! ### The proofs -/

theorem strict_iff {β} {e} {y : Py β} {K : Prop} {k : Py β} (h : K ↔ y = k) : Strict e y K ↔ y = (assertStrict (e.getD (.text (lit "strict")))).bind fun _ => k := by
  unfold Strict assertStrict
  match e with
  | none => simp [Except.bind, h]
  | some (.text t) => by_cases q : t = lit "strict" <;> simp [q, Except.bind, h]
  | some (.other (.ok true)) => simp [Except.bind, h]
  | some (.other (.ok false)) => simp [Except.bind]
  | some (.other (.error x)) => simp [Except.bind]
theorem opened_iff {β} {i} {y : Py β} {K : Bytes → Prop} {k : Bytes → Py β} (h : ∀ b n, i = .buffer b n → (K b ↔ y = k b)) : Opened i y K ↔ y = (openIn i).bind k := by
  unfold Opened openIn
  match i with
  | .buffer b n => simp [Except.bind, h b n rfl]
  | .other c => simp [Except.bind]
  | .raises e => simp [Except.bind]
theorem counted_iff {i b n out y} (h : i = .buffer b n) : Counted i out y ↔ y = (lenIn i).bind fun n => .ok (out, n) := by
  subst h; unfold Counted lenIn
  exact ⟨fun l => (then_iff fun _ => Iff.rfl).1 (l b n rfl), fun l _ _ q => by cases q; exact (then_iff fun _ => Iff.rfl).2 l⟩
theorem shown_eq (t : Str) : putFor 13 (lit "\\r") (putFor 10 (lit "\\n") t) = shown t := by
  have a : lit "\\n" = [92, 110] := by decide
  have b : lit "\\r" = [92, 114] := by decide
  unfold putFor shown; rw [List.flatMap_assoc, a, b]; congr 1; funext c
  by_cases h : c = 10
  · subst h; rfl
  · rw [if_neg h, if_neg h]; simp
theorem named_iff {β} {f} {y : Py β} {K : Str → Prop} {k : Str → Py β} (h : ∀ v, K v ↔ y = k v) : Named f y K ↔ y = (shownName (f.getD (.text (lit "<data>")))).bind k := by
  unfold Named shownName
  have a : shown (lit "<data>") = lit "<data>" := by decide
  match f with
  | none => simp [Except.bind, h, shown_eq, a]
  | some (.text t) => simp [Except.bind, h, shown_eq]
  | some (.other c) => simp [Except.bind]
  | some (.raises e) => simp [Except.bind]
theorem moded_iff {β} {m} {y : Py β} {K : Nat → Prop} {k : Nat → Py β} (h : ∀ v, K v ↔ y = k v) : Moded m y K ↔ y = (modeBits (m.getD (.int 0o666))).bind k := by
  unfold Moded modeBits
  match m with
  | none => simp [Except.bind, h]
  | some (.other c) => simp [Except.bind]
  | some (.int i) =>
    simp only [Option.getD, Except.bind]
    constructor
    · intro l; exact (h _).1 (l.2.1 i (i / 512) (i % 512).toNat rfl (by omega) (by omega))
    · intro l
      refine ⟨(fun q => nomatch q), fun j c n q e g => ?_, (fun _ q => nomatch q)⟩
      cases q; have : (i % 512).toNat = n := by omega
      rw [this] at l; exact (h n).2 l
theorem take45 (d : Bytes) : Binascii.b2aUuA (.bytes (d.take 45)) (.ok false) = Binascii.b2aUuA (.bytes (d.take 45)) (.ok false) := rfl
theorem chunks_nil : chunks [] = [] := rfl
theorem chunks_step {d : Bytes} (h : d ≠ []) : chunks d = d.take 45 :: chunks (d.drop 45) := by
  have l : 0 < d.length := List.length_pos_iff.2 h
  have e : (d.length + 44) / 45 = (d.length - 45 + 44) / 45 + 1 := by omega
  unfold chunks; rw [e, List.range_succ_eq_map, List.map_cons, List.map_map, List.length_drop]
  refine congr (congrArg _ (by simp)) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, List.drop_drop]; congr 2; omega
theorem encLoop_eq : ∀ (n : Nat) (d : Bytes), d.length < n → (∀ x ∈ d, x < 256) → encLoop n d = .ok ((chunks d).flatMap encText) := by
  intro n; induction n with
  | zero => intro d h; omega
  | succ n ih =>
    intro d h b
    unfold encLoop
    by_cases q : d = []
    · subst q; rfl
    · have t : d.take 45 ≠ [] := by
        intro e; have a := congrArg List.length e; have b := List.length_pos_iff.2 q; rw [List.length_take, List.length_nil] at a; omega
      have l : 0 < d.length := List.length_pos_iff.2 q
      simp only [if_neg t]
      rw [Binascii.uuEncode_proven.1 _ false (fun x m => b x (List.mem_of_mem_take m)) (List.length_take_le _ _),
        ih (d.drop 45) (by rw [List.length_drop]; omega) (fun x m => b x (List.mem_of_mem_drop m)), chunks_step q]
      simp [Except.bind, encText]
/-- The bytes of an input are below 256. -/
def In.Fine (i : In) : Prop := ∀ b n, i = .buffer b n → ∀ x ∈ b, x < 256
theorem encode_iff {i e f m y} (q : i.Fine) : EncodeAt i e f m y ↔ y = uuEncode i e f m := by
  unfold EncodeAt uuEncode
  refine strict_iff (opened_iff fun b n h => named_iff fun _ => moded_iff fun _ => then_iff fun _ => ?_)
  rw [encLoop_eq _ b (Nat.lt_succ_self _) (q b n h)]; exact counted_iff h

theorem read_last : ∀ {l : Bytes}, 10 ∉ l → readLine l = (l, [])
  | [], _ => rfl
  | c :: r, h => by
    have h1 : ¬c = 10 := fun e => h (by simp [e])
    have h2 : 10 ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    unfold readLine; rw [if_neg h1, read_last h2]
theorem read_line : ∀ {a r : Bytes}, 10 ∉ a → readLine (a ++ 10 :: r) = (a ++ [10], r)
  | [], _, _ => rfl
  | c :: a, r, h => by
    have h1 : ¬c = 10 := fun e => h (by simp [e])
    have h2 : 10 ∉ a := fun e => h (List.mem_cons_of_mem _ e)
    rw [List.cons_append]; unfold readLine; rw [if_neg h1, read_line h2]; rfl
theorem cut_line : ∀ {d : Bytes}, 10 ∈ d → ∃ a r, d = a ++ 10 :: r ∧ 10 ∉ a
  | c :: d, q => by
    by_cases g : c = 10
    · exact ⟨[], d, by rw [g]; rfl, by simp⟩
    · have q' : 10 ∈ d := by
        rcases List.mem_cons.1 q with x | x
        · exact absurd x.symm g
        · exact x
      obtain ⟨a, r, e, k⟩ := cut_line q'
      refine ⟨c :: a, r, by rw [e]; rfl, fun m => ?_⟩
      rcases List.mem_cons.1 m with x | x
      · exact g x.symm
      · exact k x
/-- Every data has its lines. -/
theorem lines_all : ∀ (n : Nat) (d : Bytes), d.length < n → ∃ L, Lines d L := by
  intro n; induction n with
  | zero => intro d h; omega
  | succ n ih =>
    intro d h
    by_cases q : 10 ∈ d
    · obtain ⟨a, r, e, k⟩ := cut_line q
      obtain ⟨L, hL⟩ := ih r (by rw [e] at h; simp at h; omega)
      subst e; exact ⟨_, .cons k hL⟩
    · by_cases g : d = []
      · subst g; exact ⟨[], .nil⟩
      · exact ⟨[d], .last g q⟩
theorem begins_iff (l : Bytes) : Begins l ↔ l.take 5 = lit "begin" := by
  have a : lit "begin" = [98, 101, 103, 105, 110] := by decide
  rw [a]; constructor
  · rintro ⟨r, rfl⟩; rfl
  · intro h; exact ⟨l.drop 5, by rw [← h, List.take_append_drop]⟩
theorem decLine_eq (s : Bytes) : decLine s = decText s := by
  have a : ∀ b, Binascii.a2bUuA (.bytes b) = Binascii.uuDecoded b := Binascii.uuDecode_proven.1
  have n : ((((((s.headD 0 : Nat) : Int) - 32) % 64) * 4 + 5) / 3).toNat = (4 * ((s.headD 0 + 224) % 64) + 5) / 3 := by
    generalize s.headD 0 = c
    have k : ((c : Int) - 32) % 64 = (((c + 224) % 64 : Nat) : Int) := by omega
    rw [k]; omega
  have k : ∀ e, Binascii.uuDecoded s = .error e → ∃ m, e = .named "Error" m := by
    intro e; unfold Binascii.uuDecoded Binascii.err
    split
    · intro h; cases h; exact ⟨_, rfl⟩
    · dsimp only; split
      · intro h; cases h; exact ⟨_, rfl⟩
      · split
        · intro h; cases h; exact ⟨_, rfl⟩
        · intro h; cases h
  unfold decLine decText; simp only [a, n]
  cases h : Binascii.uuDecoded s with
  | ok d => rfl
  | error e => obtain ⟨m, rfl⟩ := k e h; rfl
theorem findBegin_eq {d L} (h : Lines d L) : ∀ n, d.length < n →
    ((∀ l ∈ L, ¬Begins l) ∧ findBegin n d = .error (.valueError "Missing \"begin\" line in input data")) ∨
    ∃ pre b rest r, L = pre ++ b :: rest ∧ (∀ l ∈ pre, ¬Begins l) ∧ Begins b ∧ Lines r rest ∧ findBegin n d = .ok r := by
  induction h with
  | nil => intro n h; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact .inl ⟨by simp, rfl⟩
  | @last l h q =>
    intro n g; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have l0 := List.length_pos_iff.2 h
    unfold findBegin; rw [read_last q]; dsimp only; rw [if_neg h]
    by_cases b : Begins l
    · rw [if_pos ((begins_iff l).1 b)]; exact .inr ⟨[], l, [], [], rfl, by simp, b, .nil, rfl⟩
    · rw [if_neg (mt (begins_iff l).2 b)]
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact .inl ⟨by simpa using b, rfl⟩
  | @cons a r L q h ih =>
    intro n g; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold findBegin; rw [read_line q]; dsimp only; rw [if_neg (by simp)]
    by_cases b : Begins (a ++ [10])
    · rw [if_pos ((begins_iff _).1 b)]; exact .inr ⟨[], _, L, r, rfl, by simp, b, h, rfl⟩
    · rw [if_neg (mt (begins_iff _).2 b)]
      rcases ih n (by simp at g; omega) with ⟨x, y⟩ | ⟨pre, c, rest, t, e, x, y, z, u⟩
      · exact .inl ⟨by intro l m; rcases List.mem_cons.1 m with rfl | m <;> first | exact b | exact x l m, y⟩
      · refine .inr ⟨(a ++ [10]) :: pre, c, rest, t, by rw [e]; rfl, ?_, y, z, u⟩
        intro l m; rcases List.mem_cons.1 m with rfl | m <;> first | exact b | exact x l m
theorem texts_one {L r s} (h : Texts L r) (k : Texts L s) : r = s := by
  induction h generalizing s with
  | nil => cases k; rfl
  | fail h => cases k with | fail g => rw [h] at g; cases g; rfl | cons g _ => rw [h] at g; cases g
  | cons h _ ih => cases k with | fail g => rw [h] at g; cases g | cons g k => rw [h] at g; cases g; rw [ih k]
theorem decLoop_eq {d L} (h : Lines d L) : ∀ n, d.length < n →
    (lit "end\n" ∉ L ∧ ∃ r, Texts L r ∧ decLoop n d = r.bind fun _ => .error (.valueError "Truncated input data")) ∨
    ∃ body tail r, L = body ++ lit "end\n" :: tail ∧ lit "end\n" ∉ body ∧ Texts body r ∧ decLoop n d = r := by
  induction h with
  | nil => intro n h; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact .inl ⟨by simp, _, .nil, rfl⟩
  | @last l h q =>
    intro n g; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have l0 := List.length_pos_iff.2 h
    have ne : l ≠ lit "end\n" := by rintro rfl; exact q (by decide)
    unfold decLoop; rw [read_last q]; dsimp only; rw [if_neg h, if_neg ne, decLine_eq]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine .inl ⟨by simpa using fun e => ne e.symm, ?_⟩
    cases c : decText l with
    | error e => exact ⟨_, .fail c, rfl⟩
    | ok a => exact ⟨_, .cons c .nil, rfl⟩
  | @cons a r L q h ih =>
    intro n g; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold decLoop; rw [read_line q]; dsimp only; rw [if_neg (by simp), decLine_eq]
    by_cases b : a ++ [10] = lit "end\n"
    · rw [if_pos b]; exact .inr ⟨[], L, _, by rw [b]; rfl, by simp, .nil, rfl⟩
    · rw [if_neg b]
      rcases ih n (by simp at g; omega) with ⟨x, s, y, z⟩ | ⟨body, tail, s, e, x, y, z⟩
      · refine .inl ⟨by intro m; rcases List.mem_cons.1 m with e | m <;> first | exact b e.symm | exact x m, ?_⟩
        cases c : decText (a ++ [10]) with
        | error e => exact ⟨_, .fail c, rfl⟩
        | ok t => refine ⟨_, .cons c y, ?_⟩; rw [z]; cases s <;> rfl
      · have nb : lit "end\n" ∉ (a ++ [10]) :: body := by intro m; rcases List.mem_cons.1 m with e | m <;> first | exact b e.symm | exact x m
        cases c : decText (a ++ [10]) with
        | error u => exact .inr ⟨_ :: body, tail, _, by rw [e]; rfl, nb, .fail c, rfl⟩
        | ok t => refine .inr ⟨_ :: body, tail, _, by rw [e]; rfl, nb, .cons c y, ?_⟩; rw [z]; cases s <;> rfl
/-- The first member with a property is at one place only. -/
theorem first_one {α} {P : α → Prop} : ∀ {a c : List α} {x y : α} {b d : List α}, a ++ x :: b = c ++ y :: d → (∀ l ∈ a, ¬P l) → P x → (∀ l ∈ c, ¬P l) → P y → a = c ∧ x = y ∧ b = d
  | [], [], _, _, _, _, e, _, _, _, _ => by cases e; exact ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, _, e, _, hx, hc, _ => by cases e; exact absurd hx (hc _ List.mem_cons_self)
  | _ :: _, [], _, _, _, _, e, ha, _, _, hy => by cases e; exact absurd hy (ha _ List.mem_cons_self)
  | _ :: a, _ :: c, _, _, _, _, e, ha, hx, hc, hy => by
    rw [List.cons_append, List.cons_append] at e; injection e with e1 e2
    obtain ⟨h1, h2, h3⟩ := first_one e2 (fun l m => ha l (List.mem_cons_of_mem _ m)) hx (fun l m => hc l (List.mem_cons_of_mem _ m)) hy
    exact ⟨by rw [e1, h1], h2, h3⟩
theorem decode_iff {i e y} : DecodeAt i e y ↔ y = uuDecode i e := by
  unfold DecodeAt uuDecode
  refine strict_iff (opened_iff fun d n h => ?_)
  constructor
  · intro l
    obtain ⟨L, hL⟩ := lines_all _ d (Nat.lt_succ_self _)
    obtain ⟨l1, l2⟩ := l L hL
    rcases findBegin_eq hL _ (Nat.lt_succ_self _) with ⟨x, z⟩ | ⟨pre, b, rest, r, q, x, k, hr, z⟩
    · rw [z]; exact l1 x
    · rw [z]; obtain ⟨m1, m2⟩ := l2 pre b rest q x k
      show y = (decLoop (r.length + 1) r).bind _
      rcases decLoop_eq hr _ (Nat.lt_succ_self _) with ⟨x, s, t, z⟩ | ⟨body, tail, s, q, x, t, z⟩
      · rw [z]; have := (then_iff fun _ => Iff.rfl).1 (m1 x s t); rw [this]; cases s <;> rfl
      · rw [z]; exact (then_iff fun _ => counted_iff h).1 (m2 body tail q x s t)
  · intro l L hL
    rcases findBegin_eq hL _ (Nat.lt_succ_self _) with ⟨x, z⟩ | ⟨pre, b, rest, r, q, x, k, hr, z⟩
    · rw [z] at l
      exact ⟨fun _ => l, fun pre b rest q _ k => absurd k (x b (by rw [q]; simp))⟩
    · rw [z] at l
      refine ⟨fun g => absurd k (g b (by rw [q]; simp)), fun pre' b' rest' q' x' k' => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := first_one (q.symm.trans q') x k x' k'
      replace l : y = (decLoop (r.length + 1) r).bind _ := l
      rcases decLoop_eq hr _ (Nat.lt_succ_self _) with ⟨x, s, t, z⟩ | ⟨body, tail, s, q, x, t, z⟩
      · rw [z] at l
        refine ⟨fun _ s' t' => ?_, fun body tail q => absurd (show lit "end\n" ∈ rest by rw [q]; simp) x⟩
        rw [texts_one t' t]; refine (then_iff fun _ => Iff.rfl).2 (l.trans ?_); cases s <;> rfl
      · rw [z] at l
        refine ⟨fun g => absurd (show lit "end\n" ∈ rest by rw [q]; simp) g, fun body' tail' q' x' s' t' => ?_⟩
        obtain ⟨rfl, _, rfl⟩ := first_one (P := (· = lit "end\n")) (q.symm.trans q') (fun l m e => x (e ▸ m)) rfl (fun l m e => x' (e ▸ m)) rfl
        rw [texts_one t' t]; exact (then_iff fun _ => counted_iff h).2 l
theorem first_iff {self : Inc} {A} {f : Option Err → Py (Bytes × Nat)} {y} (h : ∀ e r, A e r ↔ r = f e) : FirstOf self A y ↔ y = self.read.bind fun e => (f (some e)).bind fun r => .ok r.1 := by
  unfold FirstOf Inc.read
  cases q : self.errors with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, (fun _ g => nomatch g)⟩⟩
  | some e =>
    have k : (Then (f (some e)) y fun p => y = .ok p.1) ↔ y = (f (some e)).bind fun r => .ok r.1 := then_iff fun _ => Iff.rfl
    constructor
    · intro l; exact k.1 (l.2 e rfl _ ((h _ _).2 rfl))
    · intro l
      refine ⟨(fun g => nomatch g), fun e' g r t => ?_⟩
      cases g; rw [(h _ _).1 t]; exact k.2 l
theorem incEncode_iff {φ : Type} {n : Option φ} {self i y} (q : In.Fine i) : FirstOf self (fun e r => EncodeAt i e none none r) y ↔ y = incEncode self i n := first_iff (f := fun e => uuEncode i e none none) fun _ _ => encode_iff q
theorem incDecode_iff {φ : Type} {n : Option φ} {self i y} : FirstOf self (fun e r => DecodeAt i e r) y ↔ y = incDecode self i n := first_iff (f := fun e => uuDecode i e) fun _ _ => decode_iff

/-! ### What the entry says -/

def EncodeLaw (f : In → Option Err → Option Fname → Option Mode → Py (Bytes × Nat)) : Prop := ∀ i e n m, i.Fine → EncodeAt i e n m (f i e n m)
def DecodeLaw (f : In → Option Err → Py (Bytes × Nat)) : Prop := ∀ i e, DecodeAt i e (f i e)
/-- The method has the name <data> and the mode 0o666. -/
def CodecEncodeLaw (f : In → Option Err → Py (Bytes × Nat)) : Prop := ∀ i e, i.Fine → EncodeAt i e none none (f i e)
def IncEncodeLaw (f : {φ : Type} → Inc → In → Option φ → Py Bytes) : Prop := ∀ (φ : Type) s i (n : Option φ), i.Fine → FirstOf s (fun e r => EncodeAt i e none none r) (f s i n)
def IncDecodeLaw (f : {φ : Type} → Inc → In → Option φ → Py Bytes) : Prop := ∀ (φ : Type) s i (n : Option φ), FirstOf s (fun e r => DecodeAt i e r) (f s i n)
def UuFile : Prop := EncodeLaw uuEncode ∧ DecodeLaw uuDecode ∧ CodecEncodeLaw codecEncode ∧ DecodeLaw codecDecode ∧ IncEncodeLaw incEncode ∧ IncDecodeLaw incDecode
theorem uuFile : UuFile := ⟨fun _ _ _ _ q => (encode_iff q).2 rfl, fun _ _ => decode_iff.2 rfl,
  fun _ e q => (encode_iff q).2 (by cases e <;> rfl), fun _ e => decode_iff.2 (by cases e <;> rfl),
  fun _ _ _ _ q => (incEncode_iff q).2 rfl, fun _ _ _ _ => incDecode_iff.2 rfl⟩

/-! ### Wrong functions -/

def ab : In := .buffer [97, 98] (.ok 2)
theorem ab_fine : ab.Fine := by intro b n h; cases h; decide
theorem none_fine : In.none.Fine := by intro b n h; cases h; simp
theorem noEncode {g} (i e n m) (q : i.Fine) (w : g i e n m ≠ uuEncode i e n m) : ¬EncodeLaw g := fun l => w ((encode_iff q).1 (l i e n m q))
theorem noDecode {g} (i e) (w : g i e ≠ uuDecode i e) : ¬DecodeLaw g := fun l => w (decode_iff.1 (l i e))
/-- A line break of the name is kept. -/
theorem uuEncode_wrong1 : ¬EncodeLaw (fun i e n m => match n with | some (.text t) => if 10 ∈ t then .ok ([], 0) else uuEncode i e n m | _ => uuEncode i e n m) := noEncode ab none (some (.text [10])) none ab_fine (by decide +kernel)
/-- All bits of the mode -/
theorem uuEncode_wrong2 : ¬EncodeLaw (fun i e n m => match m with | some (.int k) => if k = 512 then uuEncode i e n (some (.int 1)) else uuEncode i e n m | _ => uuEncode i e n m) := noEncode ab none none (some (.int 512)) ab_fine (by decide +kernel)
theorem uuEncode_wrong3 : ¬EncodeLaw (fun i _ n m => uuEncode i none n m) := noEncode ab (some (.text [])) none none ab_fine (by decide +kernel)
theorem uuEncode_wrong4 : ¬EncodeLaw (fun i e _ m => uuEncode i e none m) := noEncode ab none (some (.text [97])) none ab_fine (by decide +kernel)
/-- The line with no data at the end is left out. -/
theorem uuEncode_wrong5 : ¬EncodeLaw (fun i e n m => (uuEncode i e n m).map fun r => (r.1.take (r.1.length - 6) ++ lit "end\n", r.2)) := noEncode ab none none none ab_fine (by decide +kernel)
theorem uuEncode_wrong6 : ¬EncodeLaw (fun i e n m => (uuEncode i e n m).map fun r => (r.1, r.1.length)) := noEncode ab none none none ab_fine (by decide +kernel)
/-- begin 644 x, a line, and what comes then -/
def sent (l : String) (e : String := " \nend\n") : In := .buffer (lit "begin 644 x\n" ++ lit l ++ lit e) (.ok 9)
/-- The end is not needed. -/
theorem uuDecode_wrong1 : ¬DecodeLaw (fun i e => match uuDecode i e with | .error (.valueError "Truncated input data") => .ok ([], 9) | r => r) := noDecode (sent "#86)C\n" "") none (by decide +kernel)
/-- There is no second try. -/
theorem uuDecode_wrong2 : ¬DecodeLaw (fun i e => match i with | .buffer b _ => if b = lit "begin 644 x\n#86)CX\n \nend\n" then .error (.named "Error" "Trailing garbage") else uuDecode i e | _ => uuDecode i e) := noDecode (sent "#86)CX\n") none (by decide +kernel)
/-- begin has to be in the first line. -/
theorem uuDecode_wrong3 : ¬DecodeLaw (fun i e => match i with | .buffer b _ => if b.take 5 = lit "begin" then uuDecode i e else .error (.valueError "Missing \"begin\" line in input data") | _ => uuDecode i e) := noDecode (.buffer (lit "x\nbegin\nend\n") (.ok 3)) none (by decide +kernel)
theorem uuDecode_wrong4 : ¬DecodeLaw (fun i _ => uuDecode i none) := noDecode ab (some (.other (.ok false))) (by decide +kernel)
/-- None is refused. -/
theorem uuDecode_wrong5 : ¬DecodeLaw (fun i e => if i = .none then .error (.typeError "a bytes-like object is required, not 'NoneType'") else uuDecode i e) := noDecode .none none (by decide +kernel)
theorem codecEncode_wrong1 : ¬CodecEncodeLaw (fun i e => uuEncode i e (some (.text [])) none) := fun l => absurd ((encode_iff ab_fine).1 (l ab none ab_fine)) (by decide +kernel)
theorem codecEncode_wrong2 : ¬CodecEncodeLaw (fun i e => uuEncode i e none (some (.int 0o644))) := fun l => absurd ((encode_iff ab_fine).1 (l ab none ab_fine)) (by decide +kernel)
theorem codecEncode_wrong3 : ¬CodecEncodeLaw (fun i _ => codecEncode i none) := fun l => absurd ((encode_iff ab_fine).1 (l ab (some (.text [])) ab_fine)) (by decide +kernel)
theorem incEncode_wrong1 : ¬IncEncodeLaw (fun _ i n => incEncode ⟨"", some (.text (lit "strict"))⟩ i n) := fun l => absurd ((incEncode_iff (n := (none : Option Unit)) ab_fine).1 (l Unit ⟨"", some (.text [])⟩ ab none ab_fine)) (by decide +kernel)
theorem incEncode_wrong2 : ¬IncEncodeLaw (fun s i n => incEncode { s with errors := some (s.errors.getD (.text (lit "strict"))) } i n) := fun l => absurd ((incEncode_iff (n := (none : Option Unit)) ab_fine).1 (l Unit ⟨"", none⟩ ab none ab_fine)) (by decide +kernel)
/-- Without the length, which None has not -/
theorem incEncode_wrong3 : ¬IncEncodeLaw (fun s i n => match i with | .buffer b _ => incEncode s (.buffer b (.ok 0)) n | _ => incEncode s i n) := fun l => absurd ((incEncode_iff (n := (none : Option Unit)) none_fine).1 (l Unit ⟨"", some (.text (lit "strict"))⟩ .none none none_fine)) (by decide +kernel)
/-- Nothing is done until final is given. -/
theorem incEncode_wrong4 : ¬IncEncodeLaw (fun s i n => if n.isNone then .ok [] else incEncode s i n) := fun l => absurd ((incEncode_iff (n := (none : Option Unit)) ab_fine).1 (l Unit ⟨"", some (.text (lit "strict"))⟩ ab none ab_fine)) (by decide +kernel)
theorem incDecode_wrong1 : ¬IncDecodeLaw (fun _ i n => incDecode ⟨"", some (.text (lit "strict"))⟩ i n) := fun l => absurd ((incDecode_iff (n := (none : Option Unit))).1 (l Unit ⟨"", some (.text [])⟩ (sent "") none)) (by decide +kernel)
theorem incDecode_wrong2 : ¬IncDecodeLaw (fun s i n => incDecode { s with errors := some (s.errors.getD (.text (lit "strict"))) } i n) := fun l => absurd ((incDecode_iff (n := (none : Option Unit))).1 (l Unit ⟨"", none⟩ (sent "") none)) (by decide +kernel)
theorem incDecode_wrong3 : ¬IncDecodeLaw (fun s i n => match i with | .buffer b _ => incDecode s (.buffer b (.ok 0)) n | _ => incDecode s i n) := fun l => absurd ((incDecode_iff (n := (none : Option Unit))).1 (l Unit ⟨"", some (.text (lit "strict"))⟩ (.buffer (lit "begin\nend\n") (.error (.typeError "no"))) none)) (by decide +kernel)
/-- Nothing is done until final is given. -/
theorem incDecode_wrong4 : ¬IncDecodeLaw (fun s i n => if n.isNone then .ok [] else incDecode s i n) := fun l => absurd ((incDecode_iff (n := (none : Option Unit))).1 (l Unit ⟨"", none⟩ (sent "") none)) (by decide +kernel)

end PyLean.TextLibs.Uuc
