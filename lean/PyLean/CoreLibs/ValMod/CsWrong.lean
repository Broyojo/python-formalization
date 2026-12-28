import PyLean.CoreLibs.ValMod.CsVal

/-! Wrong functions for the statements of CsVal.lean -/

namespace PyLean.CoreLibs.ValMod.Csv

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailRest
open PyLean.TextLibs.Em (Oct one64 headCh encodeT)
open PyLean.CoreLibs.Cli (cs)

instance (e : TextLibs.Url.Enc) (c : Nat) : Decidable (e.fits c) := decidable_of_iff _ (Mg.fitB_iff e c)
def gotT' (r : Except V V) : Option T := match r with | .ok (.str t) => some t | .ok (.byt t) => some t | _ => none

/-! `_encode` -/

/-- uses surrogateescape for every codec -/
def encode_w1 (t c : T) : Except V V := if t.all back8 = true then .ok (.byt (t.map low8)) else encodeF t c
/-- treats unknown-8bit as ascii without surrogateescape -/
def encode_w2 (t c : T) : Except V V := encodeF t (if c = cs "unknown-8bit" then cs "ascii" else c)
/-- replaces what does not fit by `?` -/
def encode_w3 (t c : T) : Except V V := match encodeF t c with | .ok v => .ok v | .error _ => encodeF (t.map fun x => if x < 128 then x else 63) c
theorem encode_w1_no : ¬EncodeLaw encode_w1 := fun h => by
  obtain ⟨x, h1, _⟩ := (h (cs "ascii") (.inr rfl) [0xDCFF]).2 (by
    rintro b (⟨h, _⟩ | ⟨e, h1, h2, _⟩)
    · exact absurd h (by decide)
    · have : e = .ascii := by injection (show some e = some .ascii from h1.symm)
      subst this; have := h2 0xDCFF (by simp); exact absurd this (by decide))
  exact absurd h1 (by rw [show encode_w1 [0xDCFF] (cs "ascii") = .ok (.byt [255]) from rfl]; simp)
theorem encode_w2_no : ¬EncodeLaw encode_w2 := fun h => by
  have := (h (cs "unknown-8bit") (.inl rfl) [0xDCFF]).1 [255] (.inl ⟨rfl, by intro c hc; simp at hc; omega, rfl⟩)
  exact absurd (congrArg gotT' this) (by decide)
theorem encode_w3_no : ¬EncodeLaw encode_w3 := fun h => by
  obtain ⟨x, h1, _⟩ := (h (cs "ascii") (.inr rfl) [233]).2 (by
    rintro b (⟨h, _⟩ | ⟨e, h1, h2, _⟩)
    · exact absurd h (by decide)
    · have : e = .ascii := by injection (show some e = some .ascii from h1.symm)
      subst this; have := h2 233 (by simp); exact absurd this (by decide))
  exact absurd h1 (by rw [show encode_w3 [233] (cs "ascii") = .ok (.byt [63]) from rfl]; simp)

/-! `__init__` -/

def alter (g : Cs → Cs) (look : T → Option T) (v : Option V) : Except V Cs := (initF look v).map g
/-- leaves the output charset without the conversion of the Japanese ones -/
def init_w1 := alter fun c => { c with out := c.input, oc := codecOf c.input }
/-- does not look for an alias -/
def init_w2 (look : T → Option T) (v : Option V) : Except V Cs := match v with
  | some (.str t) => if (∀ c ∈ t, c < 128) then .ok (restOf (lower t)) else .error (.exc "errors.CharsetError" [.str t])
  | v => initF look v
/-- does not lower the name -/
def init_w3 (look : T → Option T) (v : Option V) : Except V Cs := match v with
  | some (.str t) => if (∀ c ∈ t, c < 128) then .ok (restOf (nameOf look t)) else .error (.exc "errors.CharsetError" [.str t])
  | v => initF look v
/-- takes base64 for the headers of a charset that is in no table -/
def init_w4 := alter fun c => if c.henc matches .int 3 then { c with henc := .int 2 } else c
/-- gives us-ascii a codec of its name -/
def init_w5 := alter fun c => { c with ic := .str c.input }
theorem init_no (f : (T → Option T) → Option V → Except V Cs) (t : T) (ht : ∀ c ∈ t, c < 128) (g : Cs → Bool)
    (h1 : ∀ r : Cs, Official noLook (lower t) r.input → Encodings r.input r.henc r.benc r.out → Codec r.input r.ic → Codec r.out r.oc → g r = true) (h2 : ∀ r, f noLook (some (.str t)) = .ok r → g r = false) : ¬InitLaw f := by
  intro h
  obtain ⟨r, a, b, c, d, e⟩ := (h noLook).1 t (.str t) (.inl rfl) ht
  have := h1 r b c d e; rw [h2 r a] at this; cases this
theorem official_one {t i : T} (h : Official noLook t i) : i = nameOf noLook t := by
  unfold nameOf
  have nd : ∀ p ∈ aliases, aliases.lookup p.1 = some p.2 := by decide +kernel
  rcases h with h | ⟨h, ⟨_, h2⟩ | ⟨d, h2, _⟩⟩
  · rw [nd _ h]
  · subst h2; cases h3 : aliases.lookup i with
    | none => rfl
    | some r => exact absurd rfl (h _ (lookup_mem h3))
  · cases h2
theorem init_w1_no : ¬InitLaw init_w1 := by
  refine init_no _ (cs "euc-jp") (by decide) (fun r => r.out == cs "iso-2022-jp") (fun r h1 h2 _ _ => ?_) (fun r h => ?_)
  · have : r.input = cs "euc-jp" := by rw [official_one h1]; decide +kernel
    rw [this] at h2
    rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [h]; decide
    · exact absurd h (by decide)
    · exact absurd (show cs "euc-jp" ∈ jpNames by decide) h
  · unfold init_w1 alter at h; rw [init_run _ _ _ (.inl rfl), ite_eq_left (show ∀ c ∈ cs "euc-jp", c < 128 by decide)] at h
    injection h with h; subst h; decide +kernel
theorem init_w2_no : ¬InitLaw init_w2 := by
  refine init_no _ (cs "ascii") (by decide) (fun r => r.input == cs "us-ascii") (fun r h1 _ _ _ => ?_) (fun r h => ?_)
  · rw [official_one h1]; decide +kernel
  · unfold init_w2 at h; dsimp only at h; rw [ite_eq_left (show ∀ c ∈ cs "ascii", c < 128 by decide)] at h
    injection h with h; subst h; decide +kernel
theorem init_w3_no : ¬InitLaw init_w3 := by
  refine init_no _ (cs "UTF-8") (by decide) (fun r => r.input == cs "utf-8") (fun r h1 _ _ _ => ?_) (fun r h => ?_)
  · rw [official_one h1]; decide +kernel
  · unfold init_w3 at h; dsimp only at h; rw [ite_eq_left (show ∀ c ∈ cs "UTF-8", c < 128 by decide)] at h
    injection h with h; subst h; decide +kernel
theorem init_w4_no : ¬InitLaw init_w4 := by
  refine init_no _ (cs "utf-8") (by decide) (fun r => r.henc matches .int 3) (fun r h1 h2 _ _ => ?_) (fun r h => ?_)
  · have : r.input = cs "utf-8" := by rw [official_one h1]; decide +kernel
    rw [this] at h2
    rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [h]; rfl
  · unfold init_w4 alter at h; rw [init_run _ _ _ (.inl rfl), ite_eq_left (show ∀ c ∈ cs "utf-8", c < 128 by decide)] at h
    injection h with h; subst h; decide +kernel
theorem init_w5_no : ¬InitLaw init_w5 := by
  refine init_no _ (cs "us-ascii") (by decide) (fun r => isNoneV r.ic) (fun r h1 _ h3 _ => ?_) (fun r h => ?_)
  · have : r.input = cs "us-ascii" := by rw [official_one h1]; decide +kernel
    rcases h3 with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h]; rfl
    · exact absurd this h
  · unfold init_w5 alter at h; rw [init_run _ _ _ (.inl rfl), ite_eq_left (show ∀ c ∈ cs "us-ascii", c < 128 by decide)] at h
    injection h with h; subst h; decide +kernel

/-! `_get_encoder`, `header_encode`, `body_encode` -/

def latin : Cs := ⟨cs "iso-8859-1", .int 1, .int 1, cs "iso-8859-1", .str (cs "iso-8859-1"), .str (cs "iso-8859-1")⟩
def utf : Cs := ⟨cs "utf-8", .int 3, .int 2, cs "utf-8", .str (cs "utf-8"), .str (cs "utf-8")⟩
def ascii : Cs := ⟨cs "us-ascii", .none, .none, cs "us-ascii", .none, .none⟩
def isB (r : Except V V) : Bool := match r with | .ok (.name n) => n == "email.base64mime" | _ => false
/-- compares with `<=` -/
def encoder_w1 (c : Cs) (b : T) : Except V V := if c.henc matches .int 3 then (if size64 b ≤ sizeQ b then .ok b64mod else .ok qpmod) else encoderF c b
/-- takes the longer one -/
def encoder_w2 (c : Cs) (b : T) : Except V V := if c.henc matches .int 3 then (if size64 b < sizeQ b then .ok qpmod else .ok b64mod) else encoderF c b
/-- compares with the number of bytes that are not plain, times 3 -/
def encoder_w3 (c : Cs) (b : T) : Except V V := if c.henc matches .int 3 then (if size64 b < 3 * b.countP fun x => !plainQ x then .ok b64mod else .ok qpmod) else encoderF c b
theorem encoder_w1_no : ¬EncoderLaw encoder_w1 := fun h => by
  have := ((h utf (cs "abcde=") (by unfold Oct; decide)).2.2.2 rfl).2 (by decide)
  exact absurd (congrArg isB this) (by decide)
theorem encoder_w2_no : ¬EncoderLaw encoder_w2 := fun h => by
  have := ((h utf (cs "abc") (by unfold Oct; decide)).2.2.2 rfl).2 (by decide)
  exact absurd (congrArg isB this) (by decide)
theorem encoder_w3_no : ¬EncoderLaw encoder_w3 := fun h => by
  have := ((h utf [255, 97, 97, 97, 255] (by unfold Oct; decide)).2.2.2 rfl).1 (by decide)
  exact absurd (congrArg isB this) (by decide)

/-- names the input charset -/
def header_w1 (c : Cs) (t : T) : Except V V := headerF { c with oc := .str c.input } t
/-- always takes q -/
def header_w2 (c : Cs) (t : T) : Except V V := headerF { c with henc := .int 1 } t
/-- takes base64 for the shorter one -/
def header_w3 (c : Cs) (t : T) : Except V V := headerF (if c.henc matches .int 3 then { c with henc := .int 2 } else c) t
theorem coded_plain (n t : T) (e : TextLibs.Url.Enc) (h : Mg.encOf n = some e) (ht : ∀ c ∈ t, e.fits c) : Coded n t (e.bytesOf t) := .inr ⟨e, h, ht, rfl, TextLibs.Url.decodeWith_fits e .strict t ht⟩
theorem header_w1_no : ¬HeaderLaw header_w1 := fun h => by
  obtain ⟨k, x, h1, _⟩ := ((h ⟨cs "latin-1", .int 1, .int 1, cs "iso-8859-1", .none, .str (cs "iso-8859-1")⟩ (cs "a") (.inr ⟨_, rfl⟩) (.inr rfl) (.inr (.inl rfl))).2 _ (coded_plain (cs "iso-8859-1") (cs "a") .latin1 rfl (by decide))).2.2 (by decide) (by simp)
  have := congrArg gotT' h1
  rw [show gotT' (header_w1 _ (cs "a")) = some (cs "=?latin-1?q?a?=") by decide] at this
  injection this with this
  exact absurd (congrArg (fun t : T => t[2]?) this) (by simp [cs, nameOr])
theorem header_w2_no : ¬HeaderLaw header_w2 := fun h => by
  have := ((h ascii (cs "a") (.inl rfl) (.inr rfl) (.inl rfl)).2 _ (coded_plain (cs "us-ascii") (cs "a") .ascii rfl (by decide))).1 rfl
  exact absurd (congrArg gotT' this) (by decide)
theorem header_w3_no : ¬HeaderLaw header_w3 := fun h => by
  obtain ⟨k, x, h1, hc, _, _, h2⟩ := ((h utf (cs "abcd") (.inr ⟨_, rfl⟩) (.inr rfl) (.inr (.inr (.inr rfl)))).2 _ (coded_plain (cs "utf-8") (cs "abcd") .utf8 rfl (by decide))).2.2 (by decide) (by simp [utf])
  have h2 := h2 rfl
  have h3 : k.length = 1 → False := fun hk => by
    have := congrArg (fun r => (gotT' r).map List.length) h1
    rw [show (gotT' (header_w3 utf (cs "abcd"))).map List.length = some 20 by decide] at this
    have e : (gotT' (.ok (.str (cs "=?" ++ nameOr utf.oc ++ cs "?" ++ k ++ cs "?" ++ x ++ cs "?=")))).map List.length = some (12 + x.length) := by simp [gotT', cs, nameOr, utf, hk]; omega
    rw [show (12 + x.length) = 16 by rw [h2]; decide] at e
    rw [e] at this; exact absurd this (by decide)
  rcases hc.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact h3 rfl

/-- encodes a body in quoted-printable without its lines -/
def body_w1 (c : Cs) (v : V) : Except V V := match v, c.benc with
  | .str t, .int 1 => .ok (.str (t.flatMap TextLibs.Em.bodyCh))
  | v, _ => bodyF c v
/-- leaves the line feed after the base64 away -/
def body_w2 (c : Cs) (v : V) : Except V V := match bodyF c v, c.benc with
  | .ok (.str t), .int 2 => .ok (.str (if t.getLast? = some 10 then t.dropLast else t))
  | r, _ => r
/-- gives a text back that is not ASCII -/
def body_w3 (c : Cs) (v : V) : Except V V := match c.benc with | .none => .ok v | _ => bodyF c v
theorem body_w1_no : ¬BodyLaw body_w1 := fun h => by
  obtain ⟨x, h1, _, h2⟩ := ((h latin ⟨_, rfl⟩).2.2.1 (.str (List.replicate 80 97)) (List.replicate 80 97) (by decide) (by unfold Oct; decide) (.inr ⟨_, .latin1, rfl, rfl, by decide, rfl⟩)).2.1 rfl
  have h1 := congrArg gotT' h1
  rw [show gotT' (body_w1 latin (.str (List.replicate 80 97))) = some (List.replicate 80 97) by decide +kernel] at h1
  injection h1 with h1; subst h1
  exact absurd h2 (by decide)
theorem body_w2_no : ¬BodyLaw body_w2 := fun h => by
  obtain ⟨x, h1, _, _, h2⟩ := ((h utf ⟨_, rfl⟩).2.2.1 (.str (cs "a")) (cs "a") (by decide) (by unfold Oct; decide) (.inr ⟨_, .utf8, rfl, rfl, by decide, by decide⟩)).1 rfl
  have h1 := congrArg gotT' h1
  rw [show gotT' (body_w2 utf (.str (cs "a"))) = some (cs "YQ==") by decide +kernel] at h1
  injection h1 with h1; subst h1
  exact absurd h2 (by decide)
theorem body_w3_no : ¬BodyLaw body_w3 := fun h => by
  obtain ⟨x, h1, _⟩ := (h ascii ⟨_, rfl⟩).2.2.2 [233] .ascii rfl ⟨233, by simp, by decide⟩ (.inl rfl)
  cases h1
end PyLean.CoreLibs.ValMod.Csv
