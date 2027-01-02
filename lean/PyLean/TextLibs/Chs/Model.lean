import PyLean.UnicodeObj.CodecsWrap
import PyLean.UnicodeObj.CodecCharmapEncThm
import PyLean.UnicodeObj.CodecCharmapDecThm

/-!
The codecs of Lib/encodings that are made of a table (CPython 3.15.2): about seventy files with the
same five functions, which differ in the table, in the name, and in how the table of the encoder is
made. The line numbers without a file are those of Lib/encodings/cp1252.py. The tables are in
Chs/Table*.lean; difftest/textlibs_charsets_gen.py has written them from the files.

`codecs.charmap_encode`, `charmap_decode` and `charmap_build` are the models of UnicodeObj
(CodecsWrap.lean and what it imports), with the fast paths, the writer and the trie of the C code.
The laws here do not name these: they are said of the table, one byte or character at a time.
-/

namespace PyLean.TextLibs.Chs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

/-- What one file has of its own. -/
structure File where
  name : String
  /-- getregentry() names the reader before the writer, as all files but hp_roman8.py do. -/
  readerFirst : Bool := true
  /-- decoding_table (:47-304), by code points; 0xFFFE is a byte without a character. -/
  dec : List Nat
  /-- encoding_map, the pairs of the dict display in the order of the file, where the file has one;
  the others have encoding_table = codecs.charmap_build(decoding_table) (:307). -/
  enc : Option (List (Nat × Nat)) := none

/-- A dict display: of two pairs with one key the last counts. -/
def lastPair : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: l, c => match lastPair l c with
    | some w => some w
    | none => if k = c then some v else none

/-- The byte of a character, by the table: its last position. 0xFFFE has none. -/
def byteOf (t : List Nat) (c : Nat) : Option Nat := if c = 0xFFFE then none else CmBuild.lastIn 0 t c

/-! ### The mirror -/

def strictO : O := { tp := "str", text := some (lit "strict") }
/-- decoding_table, an exact str -/
def File.decO (f : File) : O := { tp := "str", text := some f.dec, decMap := .str f.dec }
def dictMap (look : Nat → Option Nat) : EncMap := .map fun c => match look c with | some b => .int b | none => .missing
/-- encoding_table = codecs.charmap_build(decoding_table) (:307), or the dict encoding_map -/
def File.encMap (f : File) : EncMap := match f.enc with
  | some d => dictMap (lastPair d)
  | none => match buildEncodingMap f.dec with
    | .trie t => .trie t
    | .dict d => dictMap fun c => d.lookup c
def File.encO (f : File) : O := { tp := if f.enc.isSome then "dict" else "EncodingMap", encMap := f.encMap }

/-- self of the incremental classes: the name of its class (cut at 100 bytes in the error) and its attribute errors, which
`codecs.IncrementalEncoder.__init__` sets; none when it was deleted. -/
structure Inc where
  cls : String := "IncrementalEncoder"
  errors : Option O
def noErrors (cls : String) : PyExc := .named "AttributeError" ("'" ++ tpCutS 100 cls ++ "' object has no attribute 'errors'")
def Inc.read (self : Inc) : Py O := match self.errors with | some e => .ok e | none => .error (noErrors self.cls)

/-- Codec.encode(self, input, errors='strict') (:11-12) -/
def encode (f : File) (E : Env) (n : Nat) (_self : O) (input : O) (errors : Option O) : Py (Bytes × Nat) :=
  charmapEnc E n [input, errors.getD strictO, f.encO]
/-- Codec.decode(self, input, errors='strict') (:14-15) -/
def decode (f : File) (E : Env) (n : Nat) (_self : O) (input : O) (errors : Option O) : Py (Str × Nat) :=
  charmapDec E n [input, errors.getD strictO, f.decO]
/-- IncrementalEncoder.encode(self, input, final=False) (:18-19) -/
def incEncode (f : File) (E : Env) (n : Nat) (self : Inc) (input : O) (_final : Option O) : Py Bytes :=
  self.read.bind fun e => (charmapEnc E n [input, e, f.encO]).bind fun r => .ok r.1
/-- IncrementalDecoder.decode(self, input, final=False) (:22-23) -/
def incDecode (f : File) (E : Env) (n : Nat) (self : Inc) (input : O) (_final : Option O) : Py Str :=
  self.read.bind fun e => (charmapDec E n [input, e, f.decO]).bind fun r => .ok r.1

/-! ### The laws, in terms of the table -/

/-- Each byte of the data gives its character of the table; one without a character calls the
handler of `errors` over this one byte, and decoding goes on where the handler says, in the data
that it leaves in the exception. -/
def decText (t : List Nat) (H : DH) : Nat → Bytes → List DecView → Nat → Str → Py Str
  | 0, _, _, _, _ => .error .modelFuel
  | n + 1, data, hist, pos, out => match data.drop pos with
    | [] => .ok out
    | b :: _ =>
      if t.getD (b % 256) 0xFFFE = 0xFFFE then
        match handlerStep H "charmap" .unknown "character maps to <undefined>" data hist pos (pos + 1) with
        | .error e => .error e
        | .ok (hist', data', rep, next) => decText t H n data' hist' next (out ++ rep)
      else decText t H n data hist (pos + 1) (out ++ [t.getD (b % 256) 0xFFFE])

/-- What a handler gives as text is encoded with the table too; a character without a byte in it
raises the error for which the handler was called. -/
def allBytes (t : List Nat) (bad : PyExc) (l : List Nat) : Py Bytes :=
  if l.all (fun c => (byteOf t c).isSome) then .ok (l.filterMap (byteOf t)) else .error bad
/-- How many characters in a row have no byte -/
def gap (t : List Nat) (l : List Nat) : Nat := (l.takeWhile fun c => (byteOf t c).isNone).length

/-- Each character of the text gives its byte; a run of characters without a byte calls the handler
of `errors` once, over the whole run, and encoding goes on where the handler says. -/
def encText (t : List Nat) (H : EH) (nameOf : Nat → Option Str) (s : Str) : Nat → List EncView → Nat → Bytes → Py Bytes
  | 0, _, _, _ => .error .modelFuel
  | n + 1, hist, pos, out => match s.drop pos with
    | [] => .ok out
    | c :: _ => match byteOf t c with
      | some b => encText t H nameOf s n hist (pos + 1) (out ++ [b])
      | none =>
        let stop := pos + gap t (s.drop pos)
        match encHandlerStep H nameOf "charmap" .unknown "character maps to <undefined>" s hist pos stop with
        | .error e => .error e
        | .ok (hist', .bytes b, next) => encText t H nameOf s n hist' next (out ++ b)
        | .ok (hist', .str r, next) =>
          match allBytes t (encodeError "charmap" s pos stop "character maps to <undefined>") r with
          | .error e => .error e
          | .ok b => encText t H nameOf s n hist' next (out ++ b)

/-- errors left out is "strict". -/
def ErrorsD {β} (fn : String) (o : Option O) (y : Py β) (K : Option Str → Prop) : Prop :=
  (o = none → K (some (lit "strict"))) ∧ ∀ v, o = some v → Errors fn (some v) y K

def EncodeAt (t : List Nat) (E : Env) (n : Nat) (input : O) (errors : Option O) (y : Py (Bytes × Nat)) : Prop :=
  Text "charmap_encode" "argument 1" input y fun s => ErrorsD "charmap_encode" errors y fun e =>
  Then (encText t (encH E e) E.name s n [] 0 []) y fun b => y = .ok (b, s.length)
def DecodeAt (t : List Nat) (E : Env) (n : Nat) (input : O) (errors : Option O) (y : Py (Str × Nat)) : Prop :=
  Buffer input y fun data => ErrorsD "charmap_decode" errors y fun e =>
  Then (decText t (decH E e) n data [] 0 []) y fun s => y = .ok (s, data.length)
/-- The errors of self, read before the input is looked at -/
def SelfErrors {β} (self : Inc) (y : Py β) (K : O → Prop) : Prop :=
  (self.errors = none → y = .error (.named "AttributeError" ("'" ++ tpCutS 100 self.cls ++ "' object has no attribute 'errors'"))) ∧ ∀ e, self.errors = some e → K e
def IncEncodeAt (t : List Nat) (E : Env) (n : Nat) (self : Inc) (input : O) (y : Py Bytes) : Prop :=
  SelfErrors self y fun e => Text "charmap_encode" "argument 1" input y fun s => Errors "charmap_encode" (some e) y fun e =>
  y = encText t (encH E e) E.name s n [] 0 []
def IncDecodeAt (t : List Nat) (E : Env) (n : Nat) (self : Inc) (input : O) (y : Py Str) : Prop :=
  SelfErrors self y fun e => Buffer input y fun data => Errors "charmap_decode" (some e) y fun e =>
  y = decText t (decH E e) n data [] 0 []

/-! ### The checks of a table -/

/-- The table is one for which `charmap_build` makes the trie, and it has 256 characters; a dict
says the same as the table. -/
def File.fine (f : File) : Bool :=
  f.dec.length == 256 && f.dec.all (· ≤ 0x10FFFF) && match f.enc with
  | none => f.dec.headD 1 == 0 && f.dec.tail.all (fun c => c != 0 && c ≤ 0xFFFF) &&
      decide ((CmBuild.firstSeen CmBuild.skipF CmBuild.d11 [] f.dec.tail).length < 255) &&
      decide ((CmBuild.firstSeen CmBuild.skipF CmBuild.d7 [] f.dec.tail).length < 255)
  | some d => d.all (fun p => decide (lastPair d p.1 = byteOf f.dec p.1)) && f.dec.all fun c => c == 0xFFFE || (lastPair d c).isSome

theorem lastPair_none : ∀ (d : List (Nat × Nat)) (c : Nat), (∀ p ∈ d, p.1 ≠ c) → lastPair d c = none
  | [], _, _ => rfl
  | (k, v) :: l, c, h => by
    simp only [lastPair, lastPair_none l c fun p q => h p (List.mem_cons_of_mem _ q)]
    exact if_neg (h (k, v) List.mem_cons_self)
theorem lastIn_mem : ∀ (i : Nat) (t : List Nat) (c : Nat), (CmBuild.lastIn i t c).isSome = true → c ∈ t
  | _, [], _, h => by simp [CmBuild.lastIn] at h
  | i, x :: xs, c, h => by
    by_cases q : x = c
    · exact q ▸ List.mem_cons_self
    · simp only [CmBuild.lastIn, if_neg q] at h
      refine List.mem_cons_of_mem _ (lastIn_mem (i + 1) xs c ?_)
      cases z : CmBuild.lastIn (i + 1) xs c with
      | none => simp [z] at h
      | some _ => rfl
theorem lastIn_lt : ∀ (i : Nat) (t : List Nat) (c b : Nat), CmBuild.lastIn i t c = some b → i ≤ b ∧ b < i + t.length ∧ t.getD (b - i) 0xFFFE = c
  | _, [], _, _, h => by simp [CmBuild.lastIn] at h
  | i, x :: xs, c, b, h => by
    simp only [CmBuild.lastIn] at h
    cases z : CmBuild.lastIn (i + 1) xs c with
    | some j =>
      rw [z] at h; cases h
      have ⟨h1, h2, h3⟩ := lastIn_lt (i + 1) xs c b z
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
      rw [show b - i = (b - (i + 1)) + 1 by omega]; simpa using h3
    | none =>
      rw [z] at h
      by_cases q : x = c
      · simp only [q, if_true, Option.some.injEq] at h; subst h; simp [q]
      · simp [q] at h

/-- Whatever the table of the encoder is made of, it gives the last position of the character. -/
theorem encMap_spec (f : File) (h : f.fine = true) (c : Nat) :
    ceSpec f.encMap c = match byteOf f.dec c with | some b => .bytes [b] | none => .undefined := by
  unfold File.fine at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hl, _⟩, h⟩ := h
  have hl : f.dec.length = 256 := by simpa using hl
  unfold File.encMap
  cases q : f.enc with
  | some d =>
    rw [q] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    have e : lastPair d c = byteOf f.dec c := by
      by_cases w : ∃ p ∈ d, p.1 = c
      · obtain ⟨p, hp, rfl⟩ := w; exact h.1 p hp
      · have hn := lastPair_none d c fun p hp hc => w ⟨p, hp, hc⟩
        rw [hn]
        unfold byteOf
        by_cases g : c = 0xFFFE
        · simp [g]
        · rw [if_neg g]
          cases z : CmBuild.lastIn 0 f.dec c with
          | none => rfl
          | some b =>
            have := h.2 c (lastIn_mem 0 f.dec c (by rw [z]; rfl))
            rcases this with this | this
            · exact absurd this g
            · rw [hn] at this; cases this
    simp only [dictMap, ceSpec, e]
    cases z : byteOf f.dec c with
    | none => rfl
    | some b =>
      have : b < 256 := by
        unfold byteOf at z; split at z
        · cases z
        · have := lastIn_lt 0 f.dec c b z; omega
      simp only [ceItemSpec]
      rw [if_pos (by omega)]; rfl
  | none =>
    rw [q] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    have hne : f.dec ≠ [] := by intro w; rw [w] at hl; cases hl
    have ht : f.dec.take 256 = f.dec := List.take_of_length_le (by omega)
    have hz := (CmBuild.buildEncodingMapExact_proven.2.2 f.dec hne).2
    have hf : CmBuild.trieFits (f.dec.take 256) := by
      rw [ht]
      refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
      cases w : f.dec with
      | nil => exact absurd w hne
      | cons a l => have := h.1.1.1; rw [w] at this; simpa using this
    cases z : buildEncodingMap f.dec with
    | dict d => rw [z] at hz; exact absurd hf hz.1
    | trie t =>
      rw [z] at hz
      simp only [ceSpec, hz.2.1, ht]
      unfold byteOf
      generalize (if c = 0xFFFE then none else CmBuild.lastIn 0 f.dec c : Option Nat) = o
      cases o <;> rfl

/-! ### The mirror keeps the laws -/

theorem decTable (f : File) (h : f.fine = true) (b : Nat) : cmStrSpec f.dec (b % 256) =
    if f.dec.getD (b % 256) 0xFFFE = 0xFFFE then .undefined else .chars [f.dec.getD (b % 256) 0xFFFE] := by
  unfold File.fine at h
  simp only [Bool.and_eq_true] at h
  have hl : f.dec.length = 256 := by simpa using h.1.1
  have hb : b % 256 < f.dec.length := by rw [hl]; exact Nat.mod_lt _ (by decide)
  have e : f.dec.getD (b % 256) 0xFFFE = f.dec[b % 256] := by simp [List.getD_eq_getElem?_getD, hb]
  rw [cmStrSpec, dif_pos hb, e]

theorem decText_driver (f : File) (h : f.fine = true) (H : DH) : ∀ (n : Nat) (data : Bytes) (hist : List DecView) (pos : Nat) (out : Str),
    (decodeDriverX (CmMap.str f.dec).step H "charmap" .unknown none n data hist pos (data.drop pos) out).map (·.1) = decText f.dec H n data hist pos out
  | 0, _, _, _, _ => rfl
  | n + 1, data, hist, pos, out => by
    rw [decText]
    cases q : data.drop pos with
    | nil => exact driver_end _ rfl H n data hist pos out
    | cons b r =>
      have hr : r = data.drop (pos + 1) := by
        have := congrArg (List.drop 1) q; simpa [List.drop_drop] using this.symm
      rw [charmapDecodeStep_proven, show (CmMap.str f.dec).spec b = cmStrSpec f.dec (b % 256) from rfl, decTable f h]
      dsimp only
      by_cases z : f.dec.getD (b % 256) 0xFFFE = 0xFFFE
      · rw [if_pos z, if_pos z]
        dsimp only [cmReason]
        cases handlerStep H "charmap" .unknown "character maps to <undefined>" data hist pos (pos + 1) with
        | error e => rfl
        | ok v => obtain ⟨h', d', rep, np⟩ := v; exact decText_driver f h H n d' h' np _
      · rw [if_neg z, if_neg z, hr]; exact decText_driver f h H n data hist (pos + 1) _

/-- With n steps at most, for data that is longer too: the fast path of the C code for a table of
Latin-1 characters takes no steps, so n has to be enough for it. -/
theorem decText_eq (f : File) (h : f.fine = true) (H : DH) (n : Nat) (data : Bytes) (hn : data.length < n) :
    charmapDecodeC data (.str f.dec) H n = decText f.dec H n data [] 0 [] := by
  rw [show CmDecMap.str f.dec = (CmMap.str f.dec).dec from rfl, api_driver _ H data n hn]
  exact decText_driver f h H n data [] 0 []

theorem through (f : File) (h : f.fine = true) (bad : PyExc) : ∀ l, ceThrough f.encMap bad l = allBytes f.dec bad l := by
  intro l
  rw [← through_eq]
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [charmapWriteAll, ce_out, encMap_spec f h, ih]
    unfold allBytes
    cases z : byteOf f.dec c with
    | none => simp [z]
    | some b =>
      simp only [List.all_cons, z, Option.isSome_some, Bool.true_and, List.filterMap_cons]
      by_cases q : (l.all fun c => (byteOf f.dec c).isSome) = true
      · rw [if_pos q, if_pos q]; rfl
      · rw [if_neg q, if_neg q]

theorem undef (f : File) (h : f.fine = true) (c : Nat) : (ceSpec f.encMap c).isUndef = (byteOf f.dec c).isNone := by
  rw [encMap_spec f h]; cases byteOf f.dec c <;> rfl

theorem encErr (f : File) (h : f.fine = true) (s : Str) (H : EH) (nm : Nat → Option Str) (hist : List EncView) (pos c : Nat) (r : List Nat)
    (hd : s.drop pos = c :: r) (hc : byteOf f.dec c = none) :
    charmapEncodingErrorX s f.encMap H nm hist pos =
      match encHandlerStep H nm "charmap" .unknown "character maps to <undefined>" s hist pos (pos + gap f.dec (s.drop pos)) with
      | .error e => .error e
      | .ok (h', .bytes b, np) => .ok (h', b, np)
      | .ok (h', .str r, np) => match allBytes f.dec (encodeError "charmap" s pos (pos + gap f.dec (s.drop pos)) "character maps to <undefined>") r with
        | .error e => .error e
        | .ok b => .ok (h', b, np) := by
  have hr : s.drop (pos + 1) = r := by have := congrArg (List.drop 1) hd; simpa [List.drop_drop] using this
  have hg : pos + gap f.dec (s.drop pos) = pos + 1 + (r.takeWhile fun c => (ceSpec f.encMap c).isUndef).length := by
    rw [hd]; simp only [gap, List.takeWhile_cons, hc, Option.isNone_none, if_true, List.length_cons, undef f h]; omega
  have hs : (fun c => (ceSpec f.encMap c).isUndef) = fun c => (byteOf f.dec c).isNone := funext (undef f h)
  rw [charmapEncodeError_proven s f.encMap H nm hist pos, hg]
  simp only [hr]
  have hx : ∀ x, ((r.drop (r.takeWhile fun c => (ceSpec f.encMap c).isUndef).length).head?.map (ceSpec f.encMap)) ≠ some (.raise x) := by
    intro x
    cases (r.drop (r.takeWhile fun c => (ceSpec f.encMap c).isUndef).length).head? with
    | none => simp
    | some d => simp only [Option.map_some, encMap_spec f h]; cases byteOf f.dec d <;> simp
  generalize (r.drop (r.takeWhile fun c => (ceSpec f.encMap c).isUndef).length).head?.map (ceSpec f.encMap) = X at hx
  generalize pos + 1 + (r.takeWhile fun c => (ceSpec f.encMap c).isUndef).length = e
  have e0 : ∀ bad, allBytes f.dec bad [] = .ok [] := fun _ => rfl
  rcases X with _ | (_ | _ | x)
  case some.raise => exact absurd rfl (hx x)
  all_goals
    cases H with
    | std k =>
      cases k
      case strict => rfl
      case ignore => rfl
      case replace | xmlcharrefreplace =>
        simp only [encHandlerStep, encodeHandlerCall, cmReason, through f h, bind, Except.bind, pure, Except.pure]
        generalize allBytes f.dec _ _ = q; cases q <;> rfl
      all_goals
      simp only [cmReason, through f h, bind, Except.bind, pure, Except.pure]
      generalize encHandlerStep (.std _) nm "charmap" .unknown "character maps to <undefined>" s hist pos e = q
      rcases q with _ | ⟨_, _ | t, _⟩
      · rfl
      · rfl
      · simp only []; cases allBytes f.dec (encodeError "charmap" s pos e "character maps to <undefined>") t <;> rfl
    | custom cb =>
      simp only [cmReason, through f h, bind, Except.bind, pure, Except.pure]
      cases encHandlerStep (.custom cb) nm "charmap" .unknown "character maps to <undefined>" s hist pos e with
      | error _ => rfl
      | ok v => obtain ⟨_, k, _⟩ := v; cases k with
        | bytes _ => rfl
        | str t => simp only []; cases allBytes f.dec (encodeError "charmap" s pos e "character maps to <undefined>") t <;> rfl
    | missing m => rfl

theorem encText_loop (f : File) (h : f.fine = true) (s : Str) (H : EH) (nm : Nat → Option Str) : ∀ (n : Nat) (hist : List EncView) (pos : Nat) (out : Bytes),
    charmapEncodeLoopX s f.encMap H nm n hist pos (s.drop pos) out = encText f.dec H nm s n hist pos out
  | 0, _, _, _ => rfl
  | n + 1, hist, pos, out => by
    rw [encText]
    cases q : s.drop pos with
    | nil => rfl
    | cons c r =>
      have hr : r = s.drop (pos + 1) := by have := congrArg (List.drop 1) q; simpa [List.drop_drop] using this.symm
      rw [charmapEncodeStep_proven.1, encMap_spec f h]
      cases z : byteOf f.dec c with
      | some b => simp only [z]; rw [hr]; exact encText_loop f h s H nm n hist (pos + 1) _
      | none =>
        simp only [z]
        rw [encErr f h s H nm hist pos c r q z, ← q]
        cases encHandlerStep H nm "charmap" .unknown "character maps to <undefined>" s hist pos (pos + gap f.dec (s.drop pos)) with
        | error _ => rfl
        | ok v =>
          obtain ⟨h', k, np⟩ := v
          cases k with
          | bytes b => exact encText_loop f h s H nm n h' np _
          | str t =>
            simp only []
            cases allBytes f.dec (encodeError "charmap" s pos (pos + gap f.dec (s.drop pos)) "character maps to <undefined>") t with
            | error _ => rfl
            | ok b => exact encText_loop f h s H nm n h' np _

theorem encText_eq (f : File) (h : f.fine = true) (H : EH) (nm : Nat → Option Str) (n : Nat) (s : Str) (hn : 0 < n) :
    charmapEncodeC s (some f.encMap) H nm n = encText f.dec H nm s n [] 0 [] := by
  cases s with
  | nil => obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl
  | cons c r =>
    rw [(charmapEncodeFits_proven (c :: r) f.encMap H nm n (by simp)).2.2]
    exact encText_loop f h (c :: r) H nm n [] 0 []

end PyLean.TextLibs.Chs
