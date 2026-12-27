import PyLean.CoreLibs.EmailRest.ContentWrongDefs
import PyLean.CoreLibs.EmailRest.LawLoops

/-! `_encode_text`: the encoding that it picks, the lines within the limit; and two statements of contentmanager.py that are false. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The codecs, `splitlines` of bytes, quoted-printable and base64, each any function, and the policy. Bytes, and the text that ascii with surrogateescape or latin-1 makes of them, are one value here. -/
structure Enc where
  /-- charset, text -/
  enc : T → T → T
  split : T → List T
  /-- text and greatest length -/
  qp : T → Int → T
  /-- bytes and `wrapcol`, None if it is left out -/
  b64 : T → Option Int → T
  max : Option Int
  linesep : T
  eight : Bool
def lf : String := "b'\\n'"
def bytesOf : Val → T | .str t => t | .obj n => if n = lf then [10] else [] | _ => []
/-- `sys.maxsize` -/
def maxsize : Int := 9223372036854775807
def limOf : Val → Int | .int i => i | _ => maxsize
def joinB (sep : T) : List T → T
  | [] => []
  | [x] => x
  | x :: r => x ++ sep ++ joinB sep r
def strsOf (l : List Val) : List T := l.map bytesOf
/-- The state is the payload that was set last. -/
def encOut (K : Enc) : Out' T where
  attr n _ _ := match n with
    | "max_line_length" => (match K.max with | some i => .int i | none => .none)
    | "linesep" => .str K.linesep | "cte_type" => .str (cs (if K.eight = true then "8bit" else "7bit")) | n => .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.encode(_)", [.str t, .str c] => (.ok (.str (K.enc c t)), s)
    | "_.splitlines()", [.str b] => (.ok (.lst ((K.split b).map .str)), s)
    | "_.join(_)", [x, .lst l] => (.ok (.str (joinB (bytesOf x) (strsOf l))), s)
    | "_ + _", [a, b] => (.ok (.str (bytesOf a ++ bytesOf b)), s)
    | "_.decode(_)", [.str b, .str c] => if c = cs "ascii" ∧ b.any (· ≥ 128) = true then (.error (.exc "UnicodeDecodeError" []), s) else (.ok (.str b), s)
    | "_.decode(_, _)", [b, _, _] => (.ok (.str (bytesOf b)), s)
    | "_[:_]", [.lst l, .int i] => (.ok (.lst (l.take i.toNat)), s)
    | "quoprimime.body_encode(_, _)", [.str t, m] => (.ok (.str (K.qp t (limOf m))), s)
    | "binascii.b2a_base64(_)", [.str t] => (.ok (.str (K.b64 t none)), s)
    | "binascii.b2a_base64(_, wrapcol=_)", [.str t, m] => (match m with
      | .none => (.error (.exc "TypeError" [.str (cs "'NoneType' object cannot be interpreted as an integer")]), s)
      | m => (.ok (.str (K.b64 t (some (limOf m)))), s))
    | "_.set_payload(_)", [_, .str t] => (.ok .none, t)
    | "_prepare_set(_, _, _, _)", _ | "_[_] = _", _ | "_finalize_set(_, _, _, _, _)", _ => (.ok .none, s)
    | _, _ => (.error (.exc "TypeError" []), s)
  num _ a _ := match a with | [.str t] => t.length | [.lst l] => l.length | _ => 0
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => decide (a = b)
    | "_ <= _", [a, b] => decide (limOf a ≤ limOf b)
    | "_ < _", [a, b] => decide (limOf a < limOf b)
    | _, _ => false
  same _ _ := false
  isExc c e := match e with | .exc n _ => decide (n = c) | _ => false
  view _ _ := none
/-- The lines with a line feed after each, and with the policy's `linesep` -/
def Enc.normal (K : Enc) (l : List T) : T := joinB [10] l ++ [10]
def Enc.embedded (K : Enc) (l : List T) : T := joinB (K.enc (cs "ascii") K.linesep) l ++ K.enc (cs "ascii") K.linesep
/-- `max_line_length`, or `sys.maxsize` for 0 and None -/
def Enc.lim (K : Enc) : Int := match K.max with | some i => if i = 0 then maxsize else i | none => maxsize
/-- No line has more than `m` characters; `k` are read of the first one. -/
def Within (m : Int) : Int → T → Prop
  | _, [] => True
  | k, c :: r => if c = 10 then Within m 0 r else k + 1 ≤ m ∧ Within m (k + 1) r
/-- With `cte=None`, for a limit that is None or not negative: the result is an encoding and a payload. `7bit`: the lines with line feeds, all of ascii. `8bit`: the same, not of ascii, and only if the policy has that `cte_type`. `quoted-printable`: that of the lines with line feeds or with `linesep`, for the limit. `base64`: that of the lines with `linesep`, for the limit. No line of the payload is longer than the limit, if that is so for quoted-printable and base64, and base64 is ascii. -/
def PicksOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O × O → M U O O) : Prop := ∀ (K : Enc) (text charset : T) (n : Nat) (s : T),
  (∀ i, K.max = some i → 0 ≤ i) → (K.split (K.enc charset text)).length < n →
  (∀ t, Within K.lim 0 (K.qp t K.lim)) → (∀ t, Within K.lim 0 (K.b64 t (some K.lim))) → (∀ t w, (K.b64 t w).any (· ≥ 128) = false) →
  let l := K.split (K.enc charset text)
  ∃ c p, (f (encOut K).W n (.str text, .str charset, .none, .obj "policy") ⟨s, []⟩).1 = .ok (.tup [.str (cs c), .str p]) ∧ Within K.lim 0 p ∧
    ((c = "7bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = false) ∨ (c = "8bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = true ∧ K.eight = true) ∨
     (c = "quoted-printable" ∧ (p = K.qp (K.normal l) K.lim ∨ p = K.qp (K.embedded l) K.lim)) ∨ (c = "base64" ∧ p = K.b64 (K.embedded l) (some K.lim)))
def PicksLaw : Prop := PicksOf encodeText

theorem within_line {m : Int} : ∀ {x : T} {k : Int} {r : T}, 0 ≤ k → k + x.length ≤ m → Within m 0 r → Within m k (x ++ 10 :: r)
  | [], k, r, _, _, hr => by unfold Within; rw [List.nil_append]; exact hr
  | c :: x, k, r, h0, h, hr => by
    rw [List.cons_append]; unfold Within
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at h
    split
    · exact within_line (Int.le_refl 0) (by omega) hr
    · exact ⟨by omega, within_line (by omega) (by omega) hr⟩
theorem within_normal {m : Int} (h0 : 0 ≤ m) : ∀ {l : List T}, (∀ x ∈ l, (x.length : Int) ≤ m) → Within m 0 (joinB [10] l ++ [10])
  | [], _ => by simp [joinB, Within]
  | [x], h => within_line (x := x) (Int.le_refl 0) (by have := h x (by simp); omega) (by simp [Within])
  | x :: y :: r, h => by
    have := within_normal h0 (l := y :: r) fun z hz => h z (List.mem_cons_of_mem _ hz)
    show Within m 0 (x ++ [10] ++ joinB [10] (y :: r) ++ [10])
    rw [List.append_assoc, List.append_assoc]
    exact within_line (Int.le_refl 0) (by have := h x (by simp); omega) this

section
variable (K : Enc)
theorem strsOf_map (l : List T) : strsOf (l.map .str) = l := by induction l with | nil => rfl | cons x r ih => exact congrArg (x :: ·) ih
theorem normal_run (l : List T) (u : Store T) : normalBody (encOut K).W (.lst (l.map .str)) u = (.ok (.str (K.normal l)), u) := by
  show (Except.ok (Val.str (joinB [10] (strsOf (l.map .str)) ++ [10])), u) = _; rw [strsOf_map]; rfl
theorem embedded_run (l : List T) (u : Store T) : embeddedBody (encOut K).W (.str (K.enc (cs "ascii") K.linesep)) (.lst (l.map .str)) u = (.ok (.str (K.embedded l)), u) := by
  show (Except.ok (Val.str (joinB (K.enc (cs "ascii") K.linesep) (strsOf (l.map .str)) ++ K.enc (cs "ascii") K.linesep)), u) = _; rw [strsOf_map]; rfl
/-- a limit as the body has it -/
def IsLim (m : Val) : Prop := m ≠ .none ∧ limOf m = K.lim
theorem b64_run {m : Val} (h : IsLim K m) (t : T) (u : Store T) : (encOut K).W.call "binascii.b2a_base64(_, wrapcol=_)" [.str t, m] u = (.ok (.str (K.b64 t (some K.lim))), u) := by
  obtain ⟨h, h'⟩ := h; rw [← h']; cases m <;> first | exact absurd rfl h | rfl
theorem qp_run {m : Val} (h : IsLim K m) (t : T) (u : Store T) : (encOut K).W.call "quoprimime.body_encode(_, _)" [.str t, m] u = (.ok (.str (K.qp t K.lim)), u) := by rw [← h.2]; rfl
theorem normal_eq (l : List T) : K.normal l = joinB [10] (strsOf (l.map .str)) ++ [10] := by rw [strsOf_map]; rfl
theorem embedded_eq (l : List T) : K.embedded l = joinB (K.enc (cs "ascii") K.linesep) (strsOf (l.map .str)) ++ K.enc (cs "ascii") K.linesep := by rw [strsOf_map]; rfl
abbrev sepV : Val := .str (K.enc (cs "ascii") K.linesep)
abbrev pairV (c : String) (p : T) : Val := .tup [.str (cs c), .str p]
theorem byQp {m : Val} (h : IsLim K m) (l : List T) (u : Store T) :
    encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "quoted-printable")) u = (.ok (pairV "quoted-printable" (K.qp (K.normal l) K.lim)), u) := by
  rw [← h.2, normal_eq]; rfl
theorem dec_ok {b : T} (h : b.any (· ≥ 128) = false) (u : Store T) : (encOut K).W.call "_.decode(_)" [.str b, (encOut K).W.s "ascii"] u = (.ok (.str b), u) := by
  let r : Except Val Val × T := if cs "ascii" = cs "ascii" ∧ b.any (· ≥ 128) = true then (.error (.exc "UnicodeDecodeError" []), u.s) else (.ok (.str b), u.s)
  have e : r = (.ok (.str b), u.s) := ite_eq_right (by rw [h]; simp)
  show (r.1, { u with s := r.2 }) = _; rw [e]
theorem dec_err {b : T} (h : b.any (· ≥ 128) = true) (u : Store T) : (encOut K).W.call "_.decode(_)" [.str b, (encOut K).W.s "ascii"] u = (.error (.exc "UnicodeDecodeError" []), u) := by
  let r : Except Val Val × T := if cs "ascii" = cs "ascii" ∧ b.any (· ≥ 128) = true then (.error (.exc "UnicodeDecodeError" []), u.s) else (.ok (.str b), u.s)
  have e : r = (.error (.exc "UnicodeDecodeError" []), u.s) := ite_eq_left ⟨rfl, h⟩
  show (r.1, { u with s := r.2 }) = _; rw [e]
theorem by64 (ha : ∀ t w, (K.b64 t w).any (· ≥ 128) = false) {m : Val} (h : IsLim K m) (l : List T) (u : Store T) :
    encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "base64")) u = (.ok (pairV "base64" (K.b64 (K.embedded l) (some K.lim))), u) := by
  have e : encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "base64")) u = (do
      let y ← (encOut K).W.call "_.decode(_)" [.str (K.b64 (K.embedded l) (some K.lim)), (encOut K).W.s "ascii"]
      return Val.tup [.str (cs "base64"), y]) u := by
    rw [embedded_eq]; obtain ⟨h, h'⟩ := h; rw [← h']; cases m <;> first | exact absurd rfl h | rfl
  rw [e, bind_run, dec_ok K (ha _ _)]; rfl
theorem sniffed_run (ha : ∀ t w, (K.b64 t w).any (· ≥ 128) = false) {m : Val} (h : IsLim K m) (l : List T) (u : Store T) :
    ∃ c p, sniffed (encOut K).W (.lst (l.map .str)) (sepV K) m u = (.ok (pairV c p), u) ∧
      ((c = "quoted-printable" ∧ (p = K.qp (K.normal l) K.lim ∨ p = K.qp (K.embedded l) K.lim)) ∨ (c = "base64" ∧ p = K.b64 (K.embedded l) (some K.lim))) := by
  let e := joinB (K.enc (cs "ascii") K.linesep) (strsOf ((l.map Val.str).take 10)) ++ K.enc (cs "ascii") K.linesep
  have e1 : sniffed (encOut K).W (.lst (l.map .str)) (sepV K) m u =
      (if ((K.qp e (limOf m)).length : Int) > ((K.b64 e none).length : Int) then encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "base64"))
       else if ((l.map Val.str).length : Int) ≤ 10 then pure (pairV "quoted-printable" (K.qp e (limOf m))) else encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "quoted-printable")) : LM T Val) u := rfl
  rw [e1]
  split
  · exact ⟨_, _, by64 K ha h l u, .inr ⟨rfl, rfl⟩⟩
  · split
    · rename_i hl
      refine ⟨_, _, rfl, .inl ⟨rfl, .inr ?_⟩⟩
      rw [h.2, embedded_eq]; show K.qp (joinB _ (strsOf ((l.map Val.str).take 10)) ++ _) _ = _
      rw [List.take_of_length_le (by omega)]
    · exact ⟨_, _, byQp K h l u, .inl ⟨rfl, .inl rfl⟩⟩
theorem longest_run (l : List T) {n : Nat} (hn : l.length < n) (s : T) :
    over (encOut K).W n (.lst (l.map .str)) (0 : Int) (fun m x => do return max m (← (encOut K).W.num "len(_)" [x])) ⟨s, []⟩ = (.ok ((l.map Val.str).foldl (fun m x => max m ((encOut K).num "len(_)" [x] s)) 0), ⟨s, [[]]⟩) :=
  over_pure (encOut K) (s := s) (b := []) (l := l.map .str) (f := fun m x => max m ((encOut K).num "len(_)" [x] s)) (fun _ _ _ _ => rfl) (by simpa using hn) (iter_lst (encOut K) _ _ _) 0
theorem le_foldl (l : List T) (s : T) : ∀ (z : Int), z ≤ (l.map Val.str).foldl (fun m x => max m ((encOut K).num "len(_)" [x] s)) z ∧ ∀ x ∈ l, (x.length : Int) ≤ (l.map Val.str).foldl (fun m x => max m ((encOut K).num "len(_)" [x] s)) z := by
  induction l with
  | nil => intro z; simp
  | cons y r ih =>
    intro z
    obtain ⟨a, b⟩ := ih (max z (y.length : Int))
    have e : ((y :: r).map Val.str).foldl (fun m x => max m ((encOut K).num "len(_)" [x] s)) z = (r.map Val.str).foldl (fun m x => max m ((encOut K).num "len(_)" [x] s)) (max z (y.length : Int)) := rfl
    rw [e]; refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact b x hx
/-- What comes after the greatest length is known -/
theorem picks_rest {m : Val} (h : IsLim K m) (h0 : 0 ≤ K.lim) (text charset : T) (n : Nat) (s : T) (hn : (K.split (K.enc charset text)).length < n)
    (hq : ∀ t, Within K.lim 0 (K.qp t K.lim)) (hb : ∀ t, Within K.lim 0 (K.b64 t (some K.lim))) (ha : ∀ t w, (K.b64 t w).any (· ≥ 128) = false) (l : List T) (hl : l = K.split (K.enc charset text)) :
    ∃ c p, (encodeBest (encOut K).W n (.lst (l.map .str)) (sepV K) m (.obj "policy") ⟨s, []⟩).1 = .ok (.tup [.str (cs c), .str p]) ∧ Within K.lim 0 p ∧
    ((c = "7bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = false) ∨ (c = "8bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = true ∧ K.eight = true) ∨
     (c = "quoted-printable" ∧ (p = K.qp (K.normal l) K.lim ∨ p = K.qp (K.embedded l) K.lim)) ∨ (c = "base64" ∧ p = K.b64 (K.embedded l) (some K.lim))) := by
  have sn : ∀ u, ∃ c p, (sniffed (encOut K).W (.lst (l.map .str)) (sepV K) m u).1 = .ok (.tup [.str (cs c), .str p]) ∧ Within K.lim 0 p ∧
      ((c = "7bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = false) ∨ (c = "8bit" ∧ p = K.normal l ∧ p.any (· ≥ 128) = true ∧ K.eight = true) ∨
       (c = "quoted-printable" ∧ (p = K.qp (K.normal l) K.lim ∨ p = K.qp (K.embedded l) K.lim)) ∨ (c = "base64" ∧ p = K.b64 (K.embedded l) (some K.lim))) := by
    intro u; obtain ⟨c, p, e, hp⟩ := sniffed_run K ha h l u
    refine ⟨c, p, by rw [e], ?_, .inr (.inr hp)⟩
    rcases hp with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
    · exact hq _
    · exact hq _
    · exact hb _
  unfold encodeBest
  rw [bind_run, longest_run K l (hl ▸ hn) s]; dsimp only
  obtain ⟨-, hx⟩ := le_foldl K l s 0
  generalize (l.map Val.str).foldl _ (0 : Int) = x at hx ⊢
  rw [bind_run, show (encOut K).W.test "_ <= _" [(encOut K).W.int x, m] ⟨s, [[]]⟩ = (.ok (decide (x ≤ limOf m)), ⟨s, [[]]⟩) from rfl]; dsimp only
  rw [h.2]
  by_cases hm : x ≤ K.lim
  · rw [decide_eq_true hm, ite_eq_right (by decide)]
    have hw : Within K.lim 0 (K.normal l) := within_normal h0 fun y hy => Int.le_trans (hx y hy) hm
    by_cases hy : (K.normal l).any (· ≥ 128) = true
    · have e : (tryX (do return some (← (encOut K).W.call "_.decode(_)" [← normalBody (encOut K).W (.lst (l.map .str)), (encOut K).W.s "ascii"])) (on (encOut K).W "UnicodeDecodeError" fun _ => return none) : LM T (Option Val)) ⟨s, [[]]⟩ = (.ok none, ⟨s, [[]]⟩) := by
        unfold tryX
        rw [bind_run, normal_run]; dsimp only
        rw [bind_run, dec_err K hy]; rfl
      rw [bind_run, e]; dsimp only
      by_cases he : K.eight = true
      · rw [bind_run, show (encOut K).W.attr "cte_type" (.obj "policy") ⟨s, [[]]⟩ = (.ok (.str (cs (if K.eight = true then "8bit" else "7bit"))), ⟨s, [[]]⟩) from rfl, he]; dsimp only
        have e2 : (surrogates (encOut K).W (.lst (l.map .str)) : LM T Val) ⟨s, [[]]⟩ = (.ok (.str (K.normal l)), ⟨s, [[]]⟩) := by
          unfold surrogates; rw [bind_run, normal_run]; rfl
        refine ⟨"8bit", K.normal l, ?_, hw, .inr (.inl ⟨rfl, rfl, hy, rfl⟩)⟩
        rw [bind_run, show (encOut K).W.test "_ == _" [.str (cs (if true = true then "8bit" else "7bit")), (encOut K).W.s "8bit"] ⟨s, [[]]⟩ = (.ok true, ⟨s, [[]]⟩) from rfl]; dsimp only
        rw [ite_eq_left rfl, bind_run, e2]; rfl
      · rw [bind_run, show (encOut K).W.attr "cte_type" (.obj "policy") ⟨s, [[]]⟩ = (.ok (.str (cs (if K.eight = true then "8bit" else "7bit"))), ⟨s, [[]]⟩) from rfl, ite_eq_right he]; dsimp only
        rw [bind_run, show (encOut K).W.test "_ == _" [.str (cs "7bit"), (encOut K).W.s "8bit"] ⟨s, [[]]⟩ = (.ok false, ⟨s, [[]]⟩) from rfl]; dsimp only
        rw [ite_eq_right (by decide)]; exact sn _
    · have hy : (K.normal l).any (· ≥ 128) = false := by simpa using hy
      have e : (tryX (do return some (← (encOut K).W.call "_.decode(_)" [← normalBody (encOut K).W (.lst (l.map .str)), (encOut K).W.s "ascii"])) (on (encOut K).W "UnicodeDecodeError" fun _ => return none) : LM T (Option Val)) ⟨s, [[]]⟩ = (.ok (some (.str (K.normal l))), ⟨s, [[]]⟩) := by
        unfold tryX
        rw [bind_run, normal_run]; dsimp only
        rw [bind_run, dec_ok K hy]; rfl
      rw [bind_run, e]; exact ⟨"7bit", K.normal l, rfl, hw, .inl ⟨rfl, rfl, hy⟩⟩
  · rw [decide_eq_false hm, ite_eq_left rfl]; exact sn _
theorem encodeText_run (text charset : T) (cte : Val) (n : Nat) (s : T) : ∃ m, IsLim K m ∧ encodeText (encOut K).W n (.str text, .str charset, cte, .obj "policy") ⟨s, []⟩ =
    (if (encOut K).W.isNone cte = false then encodeBy (encOut K).W (.lst ((K.split (K.enc charset text)).map .str)) (sepV K) m cte else encodeBest (encOut K).W n (.lst ((K.split (K.enc charset text)).map .str)) (sepV K) m (.obj "policy")) ⟨s, []⟩ := by
  have hm : ∃ m, IsLim K m ∧ (do PyLean.TextLibs.Lg.orV (encOut K).W (← (encOut K).W.attr "max_line_length" (.obj "policy")) (return (encOut K).W.glob "sys.maxsize") : LM T Val) ⟨s, []⟩ = (.ok m, ⟨s, []⟩) := by
    obtain ⟨enc, split, qp, b64, max, sep, eight⟩ := K
    rcases max with _ | i
    · exact ⟨.obj "sys.maxsize", ⟨by simp, rfl⟩, rfl⟩
    · by_cases hz : i = 0
      · subst hz; exact ⟨.obj "sys.maxsize", ⟨by simp, rfl⟩, rfl⟩
      · refine ⟨.int i, ⟨by simp, by unfold Enc.lim; simp [limOf, hz]⟩, ?_⟩
        rw [bind_run]; show PyLean.TextLibs.Lg.orV _ (Val.int i) _ _ = _
        unfold PyLean.TextLibs.Lg.orV
        rw [bind_run, show (encOut _).W.truth (Val.int i) ⟨s, []⟩ = (.ok (i != 0), ⟨s, []⟩) from rfl]; dsimp only
        rw [show (i != 0) = true by simp [hz], ite_eq_left rfl]; rfl
  obtain ⟨m, hl, hm⟩ := hm
  rw [bind_run] at hm
  refine ⟨m, hl, ?_⟩
  unfold encodeText; dsimp only
  rw [bind_run]
  rw [show (encOut K).W.attr "max_line_length" (.obj "policy") ⟨s, []⟩ = (.ok ((encOut K).attr "max_line_length" (.obj "policy") s), ⟨s, []⟩) from rfl] at hm ⊢
  dsimp only at hm ⊢
  rw [bind_run, hm]
  dsimp only
  rw [bind_run, show (encOut K).W.call "_.encode(_)" [.str text, .str charset] ⟨s, []⟩ = (.ok (.str (K.enc charset text)), ⟨s, []⟩) from rfl]; dsimp only
  rw [bind_run, show (encOut K).W.call "_.splitlines()" [.str (K.enc charset text)] ⟨s, []⟩ = (.ok (.lst ((K.split (K.enc charset text)).map .str)), ⟨s, []⟩) from rfl]; dsimp only
  rw [bind_run, show (encOut K).W.attr "linesep" (.obj "policy") ⟨s, []⟩ = (.ok (.str K.linesep), ⟨s, []⟩) from rfl]; dsimp only
  rw [bind_run, show (encOut K).W.call "_.encode(_)" [.str K.linesep, (encOut K).W.s "ascii"] ⟨s, []⟩ = (.ok (sepV K), ⟨s, []⟩) from rfl]
theorem picksLaw_proven : PicksLaw := by
  intro K text charset n s hi hn hq hb ha l
  have h0 : 0 ≤ K.lim := by
    unfold Enc.lim; rcases hm : K.max with _ | i
    · decide
    · dsimp only; split
      · decide
      · exact hi i hm
  obtain ⟨m, hl, e⟩ := encodeText_run K text charset .none n s
  dsimp only
  rw [e, ite_eq_right (show ¬((encOut K).W.isNone Val.none = false) from fun h => by cases h)]
  exact picks_rest K hl h0 text charset n s hn hq hb ha l rfl
end

/-- A small world for the refutations: `enc` keeps the characters, one line for each `x` -/
def tinyEnc (max : Option Int) : Enc := { enc := fun _ t => t, split := fun t => [t], qp := fun _ _ => [], b64 := fun _ _ => [], max := max, linesep := [10], eight := true }
/-- The law is false for a function that does not look at the length of the lines. -/
theorem etLines_law_wrong : ¬PicksOf etLines := by
  intro h
  obtain ⟨c, p, e, hw, hc⟩ := h (tinyEnc (some 1)) [97, 97] [] 5 [] (by simp [tinyEnc]) (by decide) (by simp [tinyEnc, Within]) (by simp [tinyEnc, Within]) (by simp [tinyEnc])
  have e' : (etLines (encOut (tinyEnc (some 1))).W 5 (.str [97, 97], .str [], .none, .obj "policy") ⟨[], []⟩).1 = .ok (.tup [.str (cs "7bit"), .str [97, 97, 10]]) := by rfl
  rw [e'] at e
  have : p = [97, 97, 10] := by injection e with e; injection e with e; simp at e; exact e.2.symm
  subst this
  simp [tinyEnc, Enc.lim, Within] at hw

/-! ### Two statements that are false -/

/-- `max_line_length` may be None, for no limit at all: `set_bytes_content` with it gives the message its content, as it does with 0. -/
def NoLimitForBytesOf (f : ∀ {U O : Type}, World U O → O × O × O × O × Option O × SetRest O → M U O Unit) : Prop := ∀ (K : Enc) (data maintype subtype : T) (s : T),
  (∀ i, K.max = some i → 0 ≤ i) → (∀ t w, (K.b64 t w).any (· ≥ 128) = false) → (f (encOut K).W (.obj "msg", .str data, .str maintype, .str subtype, none, ⟨none, none, none, none, none⟩) ⟨s, []⟩).1 = .ok ()
def NoLimitForBytes : Prop := NoLimitForBytesOf @setBytes
theorem noLimitForBytes_refuted : ¬NoLimitForBytes := by
  intro h
  have := h (tinyEnc none) [] [] [] [] (by simp [tinyEnc]) (by simp [tinyEnc])
  have e : (setBytes (encOut (tinyEnc none)).W (.obj "msg", .str [], .str [], .str [], none, ⟨none, none, none, none, none⟩) ⟨[], []⟩).1 = .error (.exc "TypeError" [.str (cs "'NoneType' object cannot be interpreted as an integer")]) := by rfl
  rw [e] at this; cases this

/-- `bytes.splitlines()` -/
def bLines : T → T → List T
  | [], [] => []
  | cur, [] => [cur]
  | cur, 13 :: 10 :: r => cur :: bLines [] r
  | cur, c :: r => if c = 10 ∨ c = 13 then cur :: bLines [] r else bLines (cur ++ [c]) r
/-- For every codec that decodes what it encodes, a text without line ends that is set as `8bit` is read as the text and a line feed. -/
def TextComesBackOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O × O → M U O O) : Prop := ∀ (enc dec : T → T), (∀ t, dec (enc t) = t) → ∀ (t : T) (n : Nat) (p : T), (∀ c ∈ t, c ≠ 10 ∧ c ≠ 13) →
  (f (encOut { tinyEnc none with enc := fun _ => enc, split := bLines [] }).W n (.str t, .str [], .str (cs "8bit"), .obj "policy") ⟨[], []⟩).1 = .ok (.tup [.str (cs "8bit"), .str p]) → dec p = t ++ [10]
def TextComesBack : Prop := TextComesBackOf encodeText
/-- utf-16-le with a mark at the front; half a character is `�` -/
def enc16 (t : T) : T := 255 :: 254 :: t.flatMap fun c => [c % 256, c / 256]
def pairs16 : T → T | a :: b :: r => (a + 256 * b) :: pairs16 r | [_] => [65533] | [] => []
def dec16 (t : T) : T := pairs16 (t.drop 2)
theorem dec_enc16 (t : T) : dec16 (enc16 t) = t := by
  show pairs16 (t.flatMap fun c => [c % 256, c / 256]) = t
  induction t with
  | nil => rfl
  | cons c r ih => show (c % 256 + 256 * (c / 256)) :: pairs16 (r.flatMap fun c => [c % 256, c / 256]) = _; rw [ih, Nat.mod_add_div]
theorem textComesBack_refuted : ¬TextComesBack := by
  intro h
  exact absurd (h enc16 dec16 dec_enc16 [97] 3 [255, 254, 97, 0, 10] (by decide) (by rfl)) (by decide)
end PyLean.CoreLibs.EmailRest
