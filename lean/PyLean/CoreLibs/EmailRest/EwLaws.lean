import PyLean.TextLibs.Em.B64Law
import PyLean.TextLibs.Em.QuoLaw
import PyLean.CoreLibs.EmailRest.CharsetWrongDefs
import PyLean.CoreLibs.EmailRest.LawLoops

/-! Laws of _encoded_words.py: decoding gives back what was encoded, and the lengths are those of the encoded texts -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)
open PyLean.TextLibs.Em (headCh headSafe escT subQ under transT Oct phraseChar one64)
open PyLean.TextLibs.Binascii (a2bB64 b2aB64)

/-- What `_q_byte_map` has now -/
abbrev Cache := List (Nat × T)
def runC (m : LM Cache Val) (s : Cache) : Except Val Val × Cache := let r := m ⟨s, []⟩; (r.1, r.2.s)
/-- The characters of `t` between the marks `c` -/
def splitC (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: splitC c r else match splitC c r with
    | a :: l => (x :: a) :: l
    | [] => [[x]]
/-- `partition` at the first `c` -/
def partC (c : Nat) : T → T × T × T
  | [] => ([], [], [])
  | x :: r => if x = c then ([], [c], r) else (x :: (partC c r).1, (partC c r).2)
/-- What a str or bytes, a dict, base64 and the codecs of Python do. Bytes are texts of numbers below 256. `enc` and `dec` are what `encode` and `decode` do for a name of a charset. -/
def ewOut0 (enc dec : T → T → T) : Out' Cache where
  attr _ _ _ := .obj "safe"
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "chr(_)", [.int c] => (.ok (.str [c.toNat]), s)
    | "_.format(_)", [.str f, .int c] => (.ok (if f = cs "={:02X}" then .str (escT c.toNat) else .none), s)
    | "_[_] = _", [_, .int c, .str t] => (.ok .none, (c.toNat, t) :: s)
    | "_[_]", [_, .int c] => (match s.find? (·.1 == c.toNat) with | some p => .ok (.str p.2) | none => .error (.exc "KeyError" []), s)
    | "_.replace(_, _)", [.str t, .obj "b'_'", .obj "b' '"] => (.ok (.str (t.flatMap under)), s)
    | "_q_byte_subber(_)", [.str t] => (.ok (.str (subQ t)), s)
    | "_.join(_)", [_, .lst l] => (.ok (.str (l.flatMap fun x => match x with | .str t => t | _ => [])), s)
    | "base64.b64encode(_)", [.str t] => (match b2aB64 (.bytes t) true 0 false none with | .ok r => .ok (.str r) | .error _ => .error (.exc "ValueError" []), s)
    | "base64.b64decode(_, validate=_)", [.str t, .bool v] => (match a2bB64 (.bytes t) (some v) true .absent none false with | .ok r => .ok (.str r) | .error _ => .error (.exc "binascii.Error" []), s)
    | "_[:_]", [.obj "b'==='", .int n] => (.ok (.str (List.replicate n.toNat 61)), s)
    | "_ + _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | "_ + _", [.str a, .obj "b''"] => (.ok (.str a), s)
    | "_ + _", [.str a, .obj "b'=='"] => (.ok (.str (a ++ [61, 61])), s)
    | "_ - _", [.int a, .int b] => (.ok (.int (a - b)), s)
    | "_.lower()", [.str t] => (.ok (.str (t.map fun x => if 65 ≤ x ∧ x ≤ 90 then x + 32 else x)), s)
    | "_.split(_)", [.str t, _] => (.ok (.lst ((splitC 63 t).map .str)), s)
    | "_.partition(_)", [.str t, _] => (.ok (let (a, b, c) := partC 42 t; .tup [.str a, .str b, .str c]), s)
    | "_.encode(_, _)", [v, _, _] => (.ok v, s)
    | "_.decode(_)", [.str b, .str c] => (.ok (.str (if c = cs "ascii" then b else dec c b)), s)
    | "_.encode(_)", [.str t, .str c] => (.ok (.str (enc c t)), s)
    | "_.format(_, _, _, _)", [_, .str a, .str b, .str c, .str d] => (.ok (.str (cs "=?" ++ a ++ b ++ 63 :: c ++ 63 :: d ++ cs "?=")), s)
    | _, _ => (.ok (.clo n a), s)
  num n a _ := match a with | [.str t] => t.length | _ => 0
  test n a _ := match n, a with
    | "_ in _", [.int c, _] => headSafe c.toNat
    | "_ == _", [.str a, .str b] => a == b
    | "_ < _", [.int a, .int b] => a < b
    | _, _ => false
  same _ _ := false
  isExc c e := match e with | .exc d _ => d == c | _ => false
  view v _ := match v with | .str t => some (t.map fun c : Nat => .int c) | _ => none
/-- The same with `_q_byte_map` as the dict that fills itself: a key that is not there goes to the mirrored `__missing__`. -/
def ewOut1 (enc dec : T → T → T) : Out' Cache := { ewOut0 enc dec with
  call := fun n a s => match n, a with
    | "_[_]", [.obj "_q_byte_map", .int c] => (match s.find? (·.1 == c.toNat) with | some p => (.ok (.str p.2), s) | none => runC (byteMissing (ewOut0 enc dec).W (.obj "_q_byte_map", .int c)) s)
    | n, a => (ewOut0 enc dec).call n a s }
/-- The four functions of both encodings -/
structure Coders where
  encQ : ∀ {U O : Type}, World U O → Nat → O → M U O O
  lenQ : ∀ {U O : Type}, World U O → Nat → O → M U O O
  decQ : ∀ {U O : Type}, World U O → O → M U O O
  encB : ∀ {U O : Type}, World U O → O → M U O O
  lenB : ∀ {U O : Type}, World U O → O → M U O O
  decB : ∀ {U O : Type}, World U O → O → M U O O
def ours : Coders := ⟨encodeQ, lenQ, decodeQ, encodeB, lenB, decodeB⟩
/-- The same with the tables `_cte_encoders`, `_cte_encode_length` and `_cte_decoders` of the mirrored functions -/
def ewOut2 (n : Nat) (enc dec : T → T → T) : Out' Cache := { ewOut1 enc dec with
  call := fun m a s => match m, a with
    | "_[_]", [.obj "_cte_encoders", .str c] => (if c = cs "q" then .ok (.obj "encode_q") else if c = cs "b" then .ok (.obj "encode_b") else .error (.exc "KeyError" [.str c]), s)
    | "_[_]", [.obj "_cte_encode_length", .str c] => (if c = cs "q" then .ok (.obj "len_q") else if c = cs "b" then .ok (.obj "len_b") else .error (.exc "KeyError" [.str c]), s)
    | "_[_]", [.obj "_cte_decoders", .str c] => (if c = cs "q" then .ok (.obj "decode_q") else if c = cs "b" then .ok (.obj "decode_b") else .error (.exc "KeyError" [.str c]), s)
    | "_(_)", [.obj "encode_q", b] => runC (encodeQ (ewOut1 enc dec).W n b) s
    | "_(_)", [.obj "encode_b", b] => runC (encodeB (ewOut1 enc dec).W b) s
    | "_(_)", [.obj "len_q", b] => runC (lenQ (ewOut1 enc dec).W n b) s
    | "_(_)", [.obj "len_b", b] => runC (lenB (ewOut1 enc dec).W b) s
    | "_(_)", [.obj "decode_q", b] => runC (decodeQ (ewOut1 enc dec).W b) s
    | "_(_)", [.obj "decode_b", b] => runC (decodeB (ewOut1 enc dec).W b) s
    | m, a => (ewOut1 enc dec).call m a s }

/-- The map as it is after any use: `_` for a blank is there from the beginning, and every entry is the right one. -/
def GoodMap (m : Cache) : Prop := (∀ p ∈ m, p.2 = headCh p.1) ∧ m.any (·.1 == 32)
theorem goodMap_first : GoodMap [(32, [95])] := by constructor <;> simp <;> decide

/-- For all bytes, and any use of the map before: what `encode_q` gives is decoded by `decode_q` to the bytes, without a defect; it has only characters that RFC 2047 allows in a phrase, so no blank, `?` or `_` for itself; its length is `len_q` of the bytes. The same for b. -/
def CodersOf (C : Coders) : Prop := ∀ (enc dec : T → T → T) (d : T) (m : Cache) (n : Nat), Oct d → GoodMap m → d.length < n →
  (∃ (e : T) (m' m'' : Cache), GoodMap m' ∧ runC (C.encQ (ewOut1 enc dec).W n (.str d)) m = (.ok (.str e), m') ∧ GoodMap m'' ∧ runC (C.lenQ (ewOut1 enc dec).W n (.str d)) m = (.ok (.int e.length), m'') ∧
    (∀ x ∈ e, phraseChar x = true) ∧ runC (C.decQ (ewOut1 enc dec).W (.str e)) m = (.ok (.tup [.str d, .lst []]), m)) ∧
  ∃ e : T, runC (C.encB (ewOut1 enc dec).W (.str d)) m = (.ok (.str e), m) ∧ runC (C.lenB (ewOut1 enc dec).W (.str d)) m = (.ok (.int e.length), m) ∧
    (∀ x ∈ e, phraseChar x = true) ∧ runC (C.decB (ewOut1 enc dec).W (.str e)) m = (.ok (.tup [.str d, .lst []]), m)
def CodersLaw : Prop := CodersOf ours

section
variable (enc dec : T → T → T)
/-- The map after a look at `c` -/
def lookM (m : Cache) (c : Nat) : Cache := if (m.find? (·.1 == c)).isSome then m else (c, headCh c) :: m
theorem lookM_good {m : Cache} (h : GoodMap m) (c : Nat) : GoodMap (lookM m c) := by
  unfold lookM; split
  · exact h
  · exact ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; rfl; exact h.1 p hp, by simp [List.any_cons, h.2]⟩
theorem missing_run (c : Nat) (m : Cache) : runC (byteMissing (ewOut0 enc dec).W (.obj "_q_byte_map", .int c)) m = (.ok (.str (if headSafe c = true then [c] else escT c)), (c, if headSafe c = true then [c] else escT c) :: m) := by
  have h : (ewOut0 enc dec).W.test "_ in _" [.int c, .obj "safe"] = fun s => (.ok (headSafe c), s) := rfl
  have h1 : ∀ v : T, runC (do putItem (ewOut0 enc dec).W (.obj "_q_byte_map") (.int c) (.str v); idx (ewOut0 enc dec).W (.obj "_q_byte_map") (.int c)) m = (.ok (.str v), (c, v) :: m) := by
    intro v
    have : ((c, v) :: m).find? (·.1 == c) = some (c, v) := by simp
    show ((match ((c, v) :: m).find? (·.1 == c) with | some p => Except.ok (Val.str p.2) | none => .error (Val.exc "KeyError" [])), (c, v) :: m) = _
    rw [this]
  cases hs : headSafe c with
  | true =>
    refine Eq.trans ?_ (h1 [c])
    unfold runC byteMissing
    simp only [bind_run]; dsimp only [Out'.W]; rw [show (ewOut0 enc dec).test "_ in _" [.int c, (ewOut0 enc dec).attr "safe" (.obj "_q_byte_map") m] m = true from hs]; rfl
  | false =>
    refine Eq.trans ?_ (h1 (escT c))
    unfold runC byteMissing
    simp only [bind_run]; dsimp only [Out'.W]; rw [show (ewOut0 enc dec).test "_ in _" [.int c, (ewOut0 enc dec).attr "safe" (.obj "_q_byte_map") m] m = false from hs]; rfl
theorem look_run {m : Cache} (h : GoodMap m) (c : Nat) (i : List (List Val)) : (ewOut1 enc dec).W.call "_[_]" [.obj "_q_byte_map", .int c] ⟨m, i⟩ = (.ok (.str (headCh c)), ⟨lookM m c, i⟩) := by
  rw [call_eq _ (by decide)]
  have e : (ewOut1 enc dec).call "_[_]" [.obj "_q_byte_map", .int c] m = (match m.find? (·.1 == c) with | some p => (.ok (.str p.2), m) | none => runC (byteMissing (ewOut0 enc dec).W (.obj "_q_byte_map", .int c)) m) := rfl
  rw [e]
  cases hf : m.find? (·.1 == c) with
  | some p =>
    have h1 := h.1 p (List.mem_of_find?_eq_some hf)
    have h2 : p.1 = c := by have := List.find?_some hf; simpa using this
    simp [lookM, hf, h1, h2]
  | none =>
    have hc : c ≠ 32 := by
      rintro rfl
      have := h.2; rw [List.any_eq_true] at this; obtain ⟨p, hp, h3⟩ := this
      exact absurd h3 (by simpa using List.find?_eq_none.1 hf p hp)
    simp only [missing_run, lookM, hf, Option.isSome_none, Bool.false_eq_true, ite_false]
    simp only [headCh, hc, ite_false]
theorem iter_str (d : T) (m : Cache) (b : List (List Val)) : (ewOut1 enc dec).W.call "iter(_)" [.str d] ⟨m, b⟩ = (.ok (.iter b.length), ⟨m, b ++ [d.map fun c : Nat => .int c]⟩) := iter_view _ b rfl fun _ h => by cases h
theorem fold_enc : ∀ (d : T) (a : List Val) (m : Cache), (d.map fun c : Nat => Val.int c).foldl (fun (q : List Val × Cache) x => match x with | .int c => (q.1 ++ [.str (headCh c.toNat)], lookM q.2 c.toNat) | _ => q) (a, m) = (a ++ d.map fun c => .str (headCh c), d.foldl lookM m)
  | [], a, m => by simp
  | c :: d, a, m => by rw [List.map_cons, List.foldl_cons]; exact (fold_enc d _ _).trans (by simp)
theorem fold_len : ∀ (d : T) (a : Int) (m : Cache), (d.map fun c : Nat => Val.int c).foldl (fun (q : Int × Cache) x => match x with | .int c => (q.1 + (headCh c.toNat).length, lookM q.2 c.toNat) | _ => q) (a, m) = (a + (d.flatMap headCh).length, d.foldl lookM m)
  | [], a, m => by simp
  | c :: d, a, m => by rw [List.map_cons, List.foldl_cons]; exact (fold_len d _ _).trans (by simp [Int.add_assoc])
theorem fold_good : ∀ (d : T) (m : Cache), GoodMap m → GoodMap (d.foldl lookM m)
  | [], _, h => h
  | c :: d, m, h => fold_good d _ (lookM_good h c)
theorem encQ_run (d : T) (m : Cache) (h : GoodMap m) (n : Nat) (hn : d.length < n) : runC (encodeQ (ewOut1 enc dec).W n (.str d)) m = (.ok (.str (d.flatMap headCh)), d.foldl lookM m) := by
  have h1 := over_inv (ewOut1 enc dec) (fun q => GoodMap q.2) (n := n) (o := .str d) (body := fun (l : List Val) x => do return l ++ [← idx (ewOut1 enc dec).W ((ewOut1 enc dec).W.glob "_q_byte_map") x])
    (f := fun q x => match x with | .int c => (q.1 ++ [.str (headCh c.toNat)], lookM q.2 c.toNat) | _ => q) (l := d.map fun c : Nat => .int c) (by
      intro b x s i hx hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, lookM_good hs c⟩
      simp only [bind_run]; unfold idx
      rw [show (ewOut1 enc dec).W.glob "_q_byte_map" = .obj "_q_byte_map" from rfl, look_run enc dec hs]; rfl)
    (by simpa using hn) (iter_str enc dec d m []) [] h
  rw [fold_enc] at h1
  unfold runC encodeQ; dsimp only
  rw [bind_run, h1]
  show ((Except.ok (Val.str (([] ++ d.map fun c => Val.str (headCh c)).flatMap fun x => match x with | Val.str t => t | _ => []))), _) = _
  rw [List.nil_append, List.flatMap_map]; rfl
theorem lenQ_run (d : T) (m : Cache) (h : GoodMap m) (n : Nat) (hn : d.length < n) : runC (lenQ (ewOut1 enc dec).W n (.str d)) m = (.ok (.int (d.flatMap headCh).length), d.foldl lookM m) := by
  have h1 := over_inv (ewOut1 enc dec) (fun q => GoodMap q.2) (n := n) (o := .str d) (body := fun (k : Int) x => do return k + (← (ewOut1 enc dec).W.num "len(_)" [← idx (ewOut1 enc dec).W ((ewOut1 enc dec).W.glob "_q_byte_map") x]))
    (f := fun q x => match x with | .int c => (q.1 + (headCh c.toNat).length, lookM q.2 c.toNat) | _ => q) (l := d.map fun c : Nat => .int c) (by
      intro b x s i hx hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, lookM_good hs c⟩
      simp only [bind_run]; unfold idx
      rw [show (ewOut1 enc dec).W.glob "_q_byte_map" = .obj "_q_byte_map" from rfl, look_run enc dec hs]; rfl)
    (by simpa using hn) (iter_str enc dec d m []) 0 h
  rw [fold_len] at h1
  unfold runC lenQ; dsimp only
  rw [bind_run, h1, Int.zero_add]; rfl
theorem trans_eq {d : T} (h : Oct d) : transT headCh d = d.flatMap headCh := by
  induction d with
  | nil => rfl
  | cons c d ih => rw [transT, List.flatMap_cons, List.flatMap_cons, if_pos (h c (by simp))]; exact congrArg _ (ih fun x hx => h x (by simp [hx]))
theorem q_chars {d : T} (h : Oct d) : ∀ x ∈ d.flatMap headCh, phraseChar x = true := by
  intro x hx; obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  exact List.all_eq_true.1 (TextLibs.Em.head_facts c (h c hc)).1 x hx
theorem decQ_run {d : T} (h : Oct d) (m : Cache) : runC (decodeQ (ewOut1 enc dec).W (.str (d.flatMap headCh))) m = (.ok (.tup [.str d, .lst []]), m) := by
  show (Except.ok (Val.tup [.str (subQ ((d.flatMap headCh).flatMap under)), .lst []]), m) = _
  rw [← trans_eq h, TextLibs.Em.sub_back d h]

open PyLean.TextLibs.Binascii in
theorem enc_one {d : T} (h : Oct d) : b2aB64 (.bytes d) true 0 false none = .ok (one64 d) := by
  show Except.ok (b2a64Core b64Alpha d true 0 false) = _
  rw [TextLibs.Em.core_one d h]; simp
theorem encB_run {d : T} (h : Oct d) (m : Cache) : runC (encodeB (ewOut1 enc dec).W (.str d)) m = (.ok (.str (one64 d)), m) := by
  have e : (ewOut1 enc dec).call "base64.b64encode(_)" [.str d] m = (.ok (.str (one64 d)), m) := by
    show ((match b2aB64 (.bytes d) true 0 false none with | .ok r => Except.ok (Val.str r) | .error _ => .error (Val.exc "ValueError" [])), m) = _
    rw [enc_one h]
  unfold runC encodeB; dsimp only
  rw [bind_run, call_eq _ (by decide), e]; rfl
theorem one_len {d : T} (h : Oct d) : (one64 d).length = (d.length + 2) / 3 * 4 := TextLibs.Binascii.b2aLength_proven d h
theorem lenB_run {d : T} (h : Oct d) (m : Cache) : runC (lenB (ewOut1 enc dec).W (.str d)) m = (.ok (.int (one64 d).length), m) := by
  show (Except.ok (Val.int ((d.length : Int) / 3 * 4 + if (d.length : Int) % 3 ≠ 0 then 4 else 0)), m) = _
  rw [one_len h]; congr 3; split <;> omega
theorem b_chars {d : T} (h : Oct d) : ∀ x ∈ one64 d, phraseChar x = true := by
  intro x hx
  rw [← TextLibs.Em.unwrap_one d h] at hx
  rcases TextLibs.Binascii.unwrapped64_mem TextLibs.Binascii.b64Alpha (by decide +kernel) d true x hx with h | ⟨rfl, -⟩
  · exact (by decide +kernel : ∀ x ∈ TextLibs.Binascii.b64Alpha, phraseChar x = true) x h
  · decide +kernel
theorem decB_run {d : T} (h : Oct d) (m : Cache) : runC (decodeB (ewOut1 enc dec).W (.str (one64 d))) m = (.ok (.tup [.str d, .lst []]), m) := by
  have e : (ewOut1 enc dec).call "base64.b64decode(_, validate=_)" [.str (one64 d), .bool true] m = (.ok (.str d), m) := by
    show ((match a2bB64 (.bytes (one64 d)) (some true) true .absent none false with | .ok r => Except.ok (Val.str r) | .error _ => .error (Val.exc "binascii.Error" [])), m) = _
    have k : a2bB64 (.bytes (one64 d)) (some true) true .absent none false = .ok d := TextLibs.Binascii.b64RoundTripAll_proven d none true 0 false (some true) none false _ h (by simp) (by simp) (enc_one h)
    rw [k]
  have p : ((one64 d).length : Int) % 4 = 0 := by rw [one_len h]; omega
  have n : ∀ i, (ewOut1 enc dec).W.num "len(_)" [.str (one64 d)] ⟨m, i⟩ = (.ok ((one64 d).length : Int), ⟨m, i⟩) := fun _ => rfl
  have q : ∀ H, PyLean.CoreLibs.Cli.tryX (do b64Try (ewOut1 enc dec).W (← add (ewOut1 enc dec).W (.str (one64 d)) (.obj "b''")) true []) H ⟨m, []⟩ = (.ok (.tup [.str d, .lst []]), ⟨m, []⟩) := by
    intro H
    unfold PyLean.CoreLibs.Cli.tryX b64Try
    rw [bind_run, show add (ewOut1 enc dec).W (.str (one64 d)) (.obj "b''") ⟨m, []⟩ = (.ok (.str (one64 d)), ⟨m, []⟩) from rfl]
    dsimp only
    rw [bind_run, call_eq _ (by decide), show (ewOut1 enc dec).W.bool true = .bool true from rfl, e]; rfl
  unfold runC decodeB
  rw [bind_run, n]; dsimp only
  simp only [p, ne_eq, not_true_eq_false, ite_false]
  exact congrArg (fun r : Except Val Val × Store Cache => (r.1, r.2.s)) (q _)
/-- `decode_q` that leaves `_` breaks the law, for a blank; `len_b` without the last group for one byte. -/
theorem dqBlank_law_wrong : ¬CodersOf { ours with decQ := dqBlank } := by
  intro h
  obtain ⟨⟨e, m', m'', -, h1, -, -, -, h2⟩, -⟩ := h (fun _ t => t) (fun _ t => t) [32] [(32, [95])] 5 (by unfold Oct; decide) goodMap_first (by decide)
  have h3 : runC (encodeQ (ewOut1 (fun _ t => t) (fun _ t => t)).W 5 (.str [32])) [(32, [95])] = (.ok (.str [95]), [(32, [95])]) := rfl
  have h4 := h3.symm.trans h1
  injection h4 with h4; injection h4 with h4; injection h4 with h4; subst h4
  have h5 : (Except.ok (Val.tup [.str [95], .lst []]) : Except Val Val) = .ok (.tup [.str [32], .lst []]) := congrArg Prod.fst h2
  simp at h5
theorem lbDown_law_wrong : ¬CodersOf { ours with lenB := lbDown } := by
  intro h
  obtain ⟨-, e, h1, h2, -⟩ := h (fun _ t => t) (fun _ t => t) [1] [(32, [95])] 5 (by unfold Oct; decide) goodMap_first (by decide)
  have h3 := encB_run (fun _ t => t) (fun _ t => t) (d := [1]) (by unfold Oct; decide) [(32, [95])]
  have h4 := h3.symm.trans h1
  injection h4 with h4; injection h4 with h4; injection h4 with h4; subst h4
  rw [one_len (by unfold Oct; decide)] at h2
  have h5 : (Except.ok (Val.int 0) : Except Val Val) = .ok (.int 4) := congrArg Prod.fst h2
  simp at h5
theorem codersLaw_proven : CodersLaw := fun enc dec d m n h hm hn =>
  ⟨⟨_, _, _, fold_good d m hm, encQ_run enc dec d m hm n hn, fold_good d m hm, lenQ_run enc dec d m hm n hn, q_chars h, decQ_run enc dec h m⟩, _, encB_run enc dec h m, lenB_run enc dec h m, b_chars h, decB_run enc dec h m⟩
end
end PyLean.CoreLibs.EmailRest
