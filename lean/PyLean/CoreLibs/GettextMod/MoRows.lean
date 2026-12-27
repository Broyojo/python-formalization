import PyLean.CoreLibs.GettextMod.MoSpec
import PyLean.CoreLibs.GettextMod.PluralRows

/-! The rows of `GNUTranslations._parse` and `_get_versions`, and the law of the format. -/

namespace PyLean.CoreLibs.GettextMod.Mo

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run)

/-! ### `_get_versions` -/

def VersionsIs (version : Nat) (r : Nat × Nat) : Prop := version = r.1 * 65536 + r.2 ∧ r.2 < 65536
def GetVersionsRow : Prop :=
  let Is (f : Nat → Nat × Nat) : Prop := ∀ v r, VersionsIs v r ↔ r = f v
  Is getVersions ∧ ¬ Is (fun v => (v &&& 0xffff, v >>> 16)) ∧ ¬ Is (fun v => (v >>> 16, v)) ∧ ¬ Is (fun v => (v >>> 8, v &&& 0xff))
theorem getVersionsRow_proven : GetVersionsRow := by
  have h : ∀ v r, VersionsIs v r ↔ r = getVersions v := by
    rintro v ⟨a, b⟩
    unfold VersionsIs getVersions
    rw [Nat.shiftRight_eq_div_pow, show (0xffff : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Prod.mk.injEq]
    show v = a * 65536 + b ∧ b < 65536 ↔ _
    omega
  exact ⟨h, fun g => absurd ((h 1 _).1 ((g 1 _).2 rfl)) (by decide), fun g => absurd ((h 65536 _).1 ((g 65536 _).2 rfl)) (by decide),
    fun g => absurd ((h 256 _).1 ((g 256 _).2 rfl)) (by decide)⟩

/-! ### `_parse` -/

abbrev ParseFn := {τ V : Type} → Num τ V → (V → EM τ V) → Env (V → EM τ V) → Py Bytes → EM (Self (V → EM τ V)) Unit
def IsMo (f : ParseFn) : Prop := ∀ (τ V : Type) (N : Num τ V) toInt E read s r, GnuParseIs N toInt E read s r ↔ r = f N toInt E read s
namespace Wrong
variable {τ V : Type} (N : Num τ V) (toInt : V → EM τ V) (E : Env (V → EM τ V))
/-- The charset of the file is not used. -/
def ascii : Py Bytes → EM (Self (V → EM τ V)) Unit := gnuParse N toInt { E with decode := fun _ => E.decode (cs "ascii") }
/-- A text may end at the end of the file, without the NUL. -/
def atEnd (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := gnuParse N toInt E (read.map (· ++ [0]))
/-- A file in the other byte order is refused. -/
def oneOrder (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := fun s => match read with
  | .ok buf => if buf.take 4 = [0x95, 0x04, 0x12, 0xde] then (.error (osErr "Bad magic number"), { s with catalog := [], plural := some (rule N toInt) })
    else gnuParse N toInt E read s
  | _ => gnuParse N toInt E read s
/-- The catalog that was there is kept. -/
def keeps (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := fun s => let (r, s') := gnuParse N toInt E read s; (r, { s' with catalog := s.catalog ++ s'.catalog })
/-- The metadata is skipped. -/
def noMeta : Py Bytes → EM (Self (V → EM τ V)) Unit := gnuParse N toInt { E with utf8 := fun _ => .ok [], strip := id }
/-- An exception leaves everything as it was. -/
def atomic (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := fun s => match gnuParse N toInt E read s with | (.error e, _) => (.error e, s) | x => x
/-- The default rule is `int(n > 1)`. -/
def greater : Py Bytes → EM (Self (V → EM τ V)) Unit := parse E fun n => do toInt (← N.binop .gt n (N.int 1))
/-- It is always 0. -/
def zero : Py Bytes → EM (Self (V → EM τ V)) Unit := parse E fun _ => pure (N.int 0)
/-- It is `n != 1`, without `int`. -/
def noInt : Py Bytes → EM (Self (V → EM τ V)) Unit := parse E fun n => N.binop .ne n (N.int 1)
/-- There is no default rule: `plural` stays None unless the file has one. -/
def noRule (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := fun s =>
  let E' : Env (Option (V → EM τ V)) := { utf8 := E.utf8, decode := E.decode, strip := E.strip, lower := E.lower, c2py := fun t => (E.c2py t).map some }
  let (r, t) := parse E' none read { catalog := s.catalog, info := s.info, charset := s.charset, plural := none }
  (r, { catalog := t.catalog, info := t.info, charset := t.charset, plural := t.plural.join })
end Wrong

open Tape (Val)
/-- `!=` of None and of a str with an int is True. -/
def testNum : Num Tape.St Val := { tapeNum with binop := fun o a b => match o, a with
  | .ne, .none | .ne, .str _ => pure (.int 1)
  | _, _ => tapeNum.binop o a b }
/-- ASCII, with `latin-1` as the other charset; nothing is stripped; `c2py` makes a rule that gives the text. -/
def testEnv : Env (Val → EM Tape.St Val) where
  utf8 b := .ok b
  decode c b := if c ≠ cs "latin-1" ∧ b.any (· ≥ 128) then .error (.valueError "bad") else .ok b
  strip := id
  lower s := s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
  c2py s := .ok fun _ => pure (.str (ofStr s))
def bytes4 (le : Bool) (n : Nat) : Bytes :=
  let l := [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]
  if le then l else l.reverse
/-- A file, the way msgfmt writes one: the header, the two tables, then the texts, each with a NUL. -/
def build (le : Bool) (ents : List (Bytes × Bytes)) : Bytes :=
  let n := ents.length
  let table (texts : List Bytes) (start : Nat) : Bytes := (texts.foldl (fun (out, at_) t => (out ++ bytes4 le t.length ++ bytes4 le at_, at_ + t.length + 1)) (([] : Bytes), start)).1
  let ids := ents.map (·.1)
  let strs := ents.map (·.2)
  let texts (l : List Bytes) : Bytes := (l.map (· ++ [0])).flatten
  let o := 28 + 16 * n
  bytes4 le 0x950412de ++ bytes4 le 0 ++ bytes4 le n ++ bytes4 le 28 ++ bytes4 le (28 + 8 * n) ++ bytes4 le 0 ++ bytes4 le o ++
    table ids o ++ table strs (o + (texts ids).length) ++ texts ids ++ texts strs
def metaBytes : Bytes := cs "content-type: charset=latin-1"

def isOk {A : Type} : Py A → Bool | .ok _ => true | .error _ => false
structure View where
  ok : Bool
  catalog : List (Key × Str)
  info : List (Str × Str)
  charset : Option Str
  rule : Option (List ((Val ⊕ String) × List String × Val))
  deriving DecidableEq
/-- What is left, with what the rule gives for 0, 1, 2 and for an object whose `!=` gives another object. -/
def view (r : Py Unit × Self (Val → EM Tape.St Val)) : View where
  ok := isOk r.1
  catalog := r.2.catalog
  info := r.2.info
  charset := r.2.charset
  rule := r.2.plural.map fun p => [Val.int 0, .int 1, .int 2, .obj 5].map fun n => Tape.view (p n { tape := [.ok (.obj 6), .ok (.int 3)] })
theorem not_mo {f : ParseFn} (read : Py Bytes) (s : Self (Val → EM Tape.St Val)) (h : view (f testNum toInt testEnv read s) ≠ view (gnuParse testNum toInt testEnv read s)) :
    ¬ IsMo f := fun hf => h (congrArg view ((gnuParse_iff testNum toInt testEnv read s _).1 ((hf _ _ testNum toInt testEnv read s _).2 rfl)))

/-- For an int `n` the default rule is 0 for 1 and 1 for any other. -/
def IntRule : Prop := ∀ (n : Int) (s : Tape.St), rule testNum toInt (.int n) s = (.ok (.int (if n = 1 then 0 else 1)), s)
theorem intRule_proven : IntRule := by
  intro n s
  by_cases h : n = 1
  · subst h; rfl
  · have e : intOp .ne n 1 = .ok 1 := by simp [intOp, ofBool, h]
    show (do let b ← (match intOp .ne n 1 with | .ok k => pure (.int k) | .error e => raise e : EM Tape.St Val); toInt b : EM Tape.St Val) s = _
    rw [e, ite_eq_right h]; rfl

def GnuParseRow : Prop := IsMo gnuParse ∧ IntRule ∧ ¬ IsMo Wrong.ascii ∧ ¬ IsMo Wrong.atEnd ∧ ¬ IsMo Wrong.oneOrder ∧ ¬ IsMo Wrong.keeps ∧ ¬ IsMo Wrong.noMeta ∧
  ¬ IsMo Wrong.atomic ∧ ¬ IsMo Wrong.greater ∧ ¬ IsMo (fun N _ E => Wrong.zero N E) ∧
  ¬ IsMo (fun N _ E => Wrong.noInt N E) ∧ ¬ IsMo (fun _ _ E => Wrong.noRule E)
theorem gnuParseRow_proven : GnuParseRow :=
  ⟨fun _ _ N i E read s r => gnuParse_iff N i E read s r, intRule_proven,
    not_mo (.ok (build true [([], metaBytes), ([65], [200])])) {} (by decide +kernel),
    not_mo (.ok ((build true [([65], [66])]).dropLast)) {} (by decide +kernel),
    not_mo (.ok (build false [([65], [66])])) {} (by decide +kernel),
    not_mo (.ok (build true [])) { catalog := [(.one [65], [66])] } (by decide +kernel),
    not_mo (.ok (build true [([], metaBytes)])) {} (by decide +kernel),
    not_mo (.ok []) { catalog := [(.one [65], [66])] } (by decide +kernel),
    not_mo (.ok (build true [])) {} (by decide +kernel), not_mo (.ok (build true [])) {} (by decide +kernel),
    not_mo (.ok (build true [])) {} (by decide +kernel), not_mo (.ok (build true [])) {} (by decide +kernel)⟩

/-! ### The format -/

/-- The entries of the tables at `mi` and `ti` from the number `i` on: the length and the place of each text, which is there and ends before the
last byte. The texts may lie anywhere and overlap. -/
def Table (le : Bool) (buf : Bytes) (mi ti : Nat) : Nat → List (Bytes × Bytes) → Prop
  | _, [] => True
  | i, (m, t) :: l =>
    let At (p : Nat) (x : Bytes) : Prop := p + 8 ≤ buf.length ∧ u32 le buf p = x.length ∧ u32 le buf (p + 4) + x.length < buf.length ∧
      (buf.drop (u32 le buf (p + 4))).take x.length = x
    At (mi + 8 * i) m ∧ At (ti + 8 * i) t ∧ Table le buf mi ti (i + 1) l
/-- `buf` is a `.mo` file, of the byte order `le` and a version 0.x or 1.x, with these messages and translations, in this order. -/
def File (le : Bool) (buf : Bytes) (ents : List (Bytes × Bytes)) : Prop :=
  (∀ b ∈ buf, b < 256) ∧ 20 ≤ buf.length ∧ u32 le buf 0 = 0x950412de ∧ u32 le buf 4 < 2 * 65536 ∧ u32 le buf 8 = ents.length ∧
  Table le buf (u32 le buf 12) (u32 le buf 16) 0 ents

section
variable {P : Type} (E : Env P)
/-- Each entry after the one before. -/
def feed : List (Bytes × Bytes) → EM (Self P) Unit
  | [] => pure ()
  | (m, t) :: l => do entry E m t; feed l
theorem table_run {le : Bool} {buf : Bytes} {mi ti : Nat} : ∀ {ents : List (Bytes × Bytes)} {i : Nat} (s : Self P), Table le buf mi ti i ents →
    entries E le buf ents.length (mi + 8 * i) (ti + 8 * i) s = feed E ents s
  | [], _, _, _ => rfl
  | (m, t) :: l, i, s, h => by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩ := h
    refine ((entries_iff E le buf mi ti (l.length + 1) i s _).1 ?_).symm
    unfold EntriesIs
    dsimp only
    refine ⟨fun h => by omega, fun _ _ => ⟨fun h => by omega, fun _ _ => ⟨_, (entry_iff E _ _ s _).2 rfl, ?_⟩⟩⟩
    rw [a2, b2, a4, b4]
    refine (then_iff (m := entry E m t) (f := fun _ => feed E l) (r := feed E ((m, t) :: l) s) fun _ s' => ?_).2 rfl
    rw [entries_iff, table_run s' h]
theorem byte_lt {buf : Bytes} (h : ∀ b ∈ buf, b < 256) (i : Nat) : buf.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases q : buf[i]? with
  | none => exact (by decide : (0 : Nat) < 256)
  | some b => exact h b (List.mem_of_getElem? q)
end

/-- For every file of the format, in either byte order: `_parse` handles its messages with their translations in their order, and that is all it
does; the byte order, the version and where the texts lie make no difference. -/
def FormatLaw : Prop := ∀ (P : Type) (E : Env P) (le : Bool) (buf : Bytes) (ents : List (Bytes × Bytes)), File le buf ents →
  ∀ g s, parse E g (.ok buf) s = feed E ents { s with catalog := [], plural := some g }
theorem formatLaw_proven : FormatLaw := by
  intro P E le buf ents ⟨h0, h1, h2, h3, h4, h5⟩ g s
  refine ((parse_iff E g (.ok buf) s _).1 ?_).symm
  refine ⟨_, rfl, nofun, ?_⟩
  rintro _ ⟨⟩
  have run : (feed E ents { s with catalog := [], plural := some g }) = body E le buf { s with catalog := [], plural := some g } := by
    refine (body_iff E le buf _ _).1 ⟨fun h => by omega, fun _ => ⟨_, rfl, fun h => ?_, fun _ => ?_⟩⟩
    · have := Nat.div_lt_of_lt_mul (m := u32 le buf 4) (n := 65536) (k := 2) (by omega); omega
    · rw [h4, entries_iff]; exact (table_run E _ h5).symm
  have b := byte_lt h0
  have b0 := b (0 + 0); have b1 := b (0 + 1); have b2 := b (0 + 2); have b3 := b (0 + 3)
  refine ⟨fun h => by omega, fun _ => ?_⟩
  cases le with
  | true => exact ⟨fun _ => (body_iff E true buf _ _).2 run, fun h => by rw [h2] at h; exact absurd h (by decide), fun h => absurd h2 h⟩
  | false =>
    have h2' : u32 true buf 0 = 0xde120495 := by simp [u32] at h2 b0 b1 b2 b3 ⊢; omega
    exact ⟨fun h => by rw [h2'] at h; exact absurd h (by decide), fun _ => (body_iff E false buf _ _).2 run, fun _ h => absurd h2' h⟩

/-- Without metadata and plural forms, the catalog is the messages with their translations, decoded as ASCII; for a message that comes twice the last one. -/
def CatalogLaw : Prop := ∀ (P : Type) (E : Env P) (g : P) (le : Bool) (buf : Bytes) (ents : List (Bytes × Bytes)) (d : Bytes → Str), File le buf ents →
  (∀ p ∈ ents, p.1 ≠ [] ∧ 0 ∉ p.1 ∧ E.decode (cs "ascii") p.1 = .ok (d p.1) ∧ E.decode (cs "ascii") p.2 = .ok (d p.2)) →
  parse E g (.ok buf) {} = (.ok (), { catalog := ents.foldl (fun c p => put (.one (d p.1)) (d p.2) c) [], plural := some g })
theorem catalogLaw_proven : CatalogLaw := by
  intro P E g le buf ents d hf h
  rw [formatLaw_proven P E le buf ents hf]
  have : ∀ (ents : List (Bytes × Bytes)) (c : List (Key × Str)),
      (∀ p ∈ ents, p.1 ≠ [] ∧ 0 ∉ p.1 ∧ E.decode (cs "ascii") p.1 = .ok (d p.1) ∧ E.decode (cs "ascii") p.2 = .ok (d p.2)) →
      feed E ents { catalog := c, plural := some g } = (.ok (), { catalog := ents.foldl (fun c p => put (.one (d p.1)) (d p.2) c) c, plural := some g }) := by
    intro ents
    induction ents with
    | nil => intro c _; rfl
    | cons p l ih =>
      intro c h
      obtain ⟨h1, h2, h3, h4⟩ := h p (.head _)
      have e : entry E p.1 p.2 { catalog := c, plural := some g } = (.ok (), { catalog := put (.one (d p.1)) (d p.2) c, plural := some g }) := by
        refine ((entry_iff E _ _ _ _).1 ⟨_, fun h => absurd h h1, fun _ => rfl, nofun, ?_⟩).symm
        rintro _ _ ⟨⟩
        exact ⟨_, fun _ => rfl, nofun, fun _ => ⟨fun _ h => (nomatch h4.symm.trans h), fun t h => ⟨fun _ h => (nomatch h3.symm.trans h), fun k h' => (by
          rw [h4] at h; rw [h3] at h'; cases h; cases h'; rfl)⟩⟩, fun h => absurd h h2⟩
      show (entry E p.1 p.2 >>= fun _ => feed E l) _ = _
      rw [bind_run, e]
      exact ih _ fun q hq => h q (.tail _ hq)
  exact this ents [] h
/-- What `build` writes for three entries is a file, in both byte orders. -/
theorem build_file : ∀ le, File le (build le [([], metaBytes), ([65], [200]), ([97, 0, 98], [99, 0, 100, 0, 101])]) [([], metaBytes), ([65], [200]), ([97, 0, 98], [99, 0, 100, 0, 101])] := by
  intro le
  cases le <;> refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩ <;>
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial⟩

end PyLean.CoreLibs.GettextMod.Mo
