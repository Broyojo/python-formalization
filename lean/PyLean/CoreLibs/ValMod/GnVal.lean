import PyLean.CoreLibs.ValMod.HdVal
import PyLean.CoreLibs.ValMod.MgType
import PyLean.CoreLibs.ValMod.LinesLaws
import PyLean.CoreLibs.EmailMod.Gen
import PyLean.BytesObj.Bytes.Obj

/-!
The methods of the generators that write the headers and the text of a message, on actual texts: Lib/email/generator.py:206-220, 226-239, 245-264, 429-444, 446-456

The state is what the file has, the payload of the message and `_munge_cte`.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ValMod.Gn

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open Csv (escB isEnc)
open Hd (self' joinT)
open Hl (Ends)

/-! ### _dispatch -/

/-- `t.replace('-', '_')` -/
def under (t : T) : T := t.map fun c => if c = 45 then 95 else c
/-- The names `x` for which the generator has a method `_handle_x` -/
def handlers : List T := ["text", "message", "multipart", "multipart_signed", "message_delivery_status"].map cs
def dsCall (m : Mg.Msg) (n : String) (a : List V) : M (Option T) V V := match n, a with
  | "_.get_content_maintype()", [_] => fun s => (Mg.mainF m, s)
  | "_.get_content_subtype()", [_] => fun s => (Mg.subF m, s)
  | "_.join(_)", [.str d, .tup l] => pure (.str (joinT d (l.filterMap fun v => match v with | .str t => some t | _ => none)))
  | "_.replace(_, _)", [.str t, .str _, .str _] => pure (.str (under t))
  | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
  | "getattr(_, _, _)", [_, .str n, d] => pure (if handlers.any (fun x => cs "_handle_" ++ x == n) then .clo "method" [.str n] else d)
  | "_(_)", [.clo "method" [.str n], _] => fun _ => (.ok .none, some n)
  | _, _ => unmodelled
/-- The state is the method that was called. -/
def Bds (m : Mg.Msg) : World (Option T) V := { vW (fun _ _ => none) cmps with
  call := dsCall m
  attr := fun n _ => if n = "_writeBody" then pure (.clo "method" [.str (cs "_writeBody")]) else unmodelled }
def dispatchF (m : Mg.Msg) : Except V T := match genDispatch (Bds m) (self', .name "msg") none with | (.ok _, some n) => .ok n | (.ok _, none) => .error .none | (.error e, _) => .error e
/-- `n` is `t` with `_` for every `-`. -/
def Under (t n : T) : Prop := n.length = t.length ∧ ∀ i c : Nat, t[i]? = some c → n[i]? = some (if c = 45 then 95 else c)
/-- The method is the one of the main type and the subtype, else that of the main type, else `_writeBody`, which writes a text. -/
def DispatchLaw (f : Mg.Msg → Except V T) : Prop := ∀ m,
  (∀ a b, Mg.mainF m = .ok (.str a) → Mg.subF m = .ok (.str b) → ∃ s g, Under (a ++ cs "_" ++ b) s ∧ Under a g ∧
    (s ∈ handlers → f m = .ok (cs "_handle_" ++ s)) ∧ (s ∉ handlers → g ∈ handlers → f m = .ok (cs "_handle_" ++ g)) ∧ (s ∉ handlers → g ∉ handlers → f m = .ok (cs "_writeBody"))) ∧
  (∀ a e, Mg.mainF m = .ok (.str a) → Mg.subF m = .error e → f m = .error e)
theorem under_ok (t : T) : Under t (under t) := ⟨by simp [under], fun i c h => by simp [under, h]⟩
theorem has_iff (s : T) : (handlers.any fun x => cs "_handle_" ++ x == cs "_handle_" ++ s) = true ↔ s ∈ handlers := by simp
theorem dispatchLaw_proven : DispatchLaw dispatchF := by
  intro m
  constructor
  · intro a b ha hb
    refine ⟨_, _, under_ok _, under_ok _, ?_⟩
    have b1 : ∀ s, (Bds m).call "_.get_content_maintype()" [.name "msg"] s = (.ok (.str a), s) := fun s => by show (Mg.mainF m, s) = _; rw [ha]
    have b2 : ∀ s, (Bds m).call "_.get_content_subtype()" [.name "msg"] s = (.ok (.str b), s) := fun s => by show (Mg.subF m, s) = _; rw [hb]
    have b3 : ∀ s, TextLibs.Op.join (Bds m) "_" ((Bds m).tup [.str a, .str b]) s = (.ok (.str (a ++ cs "_" ++ b)), s) := fun s => rfl
    have b4 : ∀ t s, (Bds m).call "_.replace(_, _)" [.str t, (Bds m).s "-", (Bds m).s "_"] s = (.ok (.str (under t)), s) := fun _ _ => rfl
    have b5 : ∀ t s, handlerOf (Bds m) self' (.str t) s = (.ok (if t ∈ handlers then .clo "method" [.str (cs "_handle_" ++ t)] else .none), s) := by
      intro t s
      show (Except.ok (if (handlers.any fun x => cs "_handle_" ++ x == cs "_handle_" ++ t) = true then V.clo "method" [.str (cs "_handle_" ++ t)] else .none), s) = _
      by_cases h : t ∈ handlers
      · rw [if_pos ((has_iff t).2 h), if_pos h]
      · rw [if_neg (fun x => h ((has_iff t).1 x)), if_neg h]
    have b6 : ∀ n s, do_ (Bds m) "_(_)" [.clo "method" [.str n], .name "msg"] s = (.ok (), some n) := fun _ _ => rfl
    have b7 : ∀ s, (Bds m).attr "_writeBody" self' s = (.ok (.clo "method" [.str (cs "_writeBody")]), s) := fun _ => rfl
    have b8 : (Bds m).isNone .none = true := rfl
    have b9 : ∀ n, (Bds m).isNone (.clo "method" [.str n]) = false := fun _ => rfl
    refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩ <;> unfold dispatchF genDispatch <;> dsimp only
    · simp only [bind_run, b1, b2, b3, b4, b5, h, ite_true, b9, Bool.false_eq_true, ite_false, pure_run, b6]
    · simp only [bind_run, b1, b2, b3, b4, b5, h, h2, ite_true, b8, b9, Bool.false_eq_true, ite_false, pure_run, b6]
    · simp only [bind_run, b1, b2, b3, b4, b5, h, h2, ite_true, b8, b7, ite_false, b6]
  · intro a e ha hb
    have b1 : ∀ s, (Bds m).call "_.get_content_maintype()" [.name "msg"] s = (.ok (.str a), s) := fun s => by show (Mg.mainF m, s) = _; rw [ha]
    have b2 : ∀ s, (Bds m).call "_.get_content_subtype()" [.name "msg"] s = (.error e, s) := fun s => by show (Mg.subF m, s) = _; rw [hb]
    unfold dispatchF genDispatch; dsimp only
    simp only [bind_run, b1, b2]

/-! ### _write_headers -/

/-- Does `\r\n[^ \t]|\r[^ \n\t]|\n[^ \t]` match at the start -/
def hit : T → Bool
  | 13 :: 10 :: c :: _ => c != 32 && c != 9
  | 13 :: c :: _ => c != 32 && c != 9 && c != 10
  | 10 :: c :: _ => c != 32 && c != 9
  | _ => false
def search : T → Bool | [] => false | c :: r => hit (c :: r) || search r
/-- A line end is followed by a sign that is no blank and no tab. -/
def Broken (t : T) : Prop := ∃ a x c b, t = a ++ x :: c :: b ∧ c ≠ 32 ∧ c ≠ 9 ∧ (x = 10 ∨ x = 13 ∧ c ≠ 10)
structure Pol where
  /-- `policy.fold(name, value)`, or `fold_binary` -/
  fold : T → T → Except V T
  nl : T
  verify : Bool
  /-- `write` of the BytesGenerator: the file has bytes. -/
  bin : Bool
def Pol.txt (p : Pol) (t : T) : V := if p.bin = true then .byt t else .str t
def Pol.repr (p : Pol) (t : T) : T := if p.bin = true then (match BytesObj.Bytes.bytesRepr t true with | .ok r => r | .error _ => []) else UnicodeObj.unicodeRepr t
def ofE {σ : Type} (g : T → V) : Except V T → M σ V V | .ok t => pure (g t) | .error e => raise e
/-- `linesep` is in the texts of the headers and in `_NL`. -/
def hdC (p : Pol) (hs : List (T × T)) (n : String) (a : List V) : M T V V :=
  match n, a with
  | "_.raw_items()", [_] => pure (.lst (hs.map fun h => .tup [.str h.1, .str h.2]))
  | "_.fold(_, _)", [_, .str h, .str v] => ofE p.txt (p.fold h v)
  | "_.fold_binary(_, _)", [_, .str h, .str v] => ofE p.txt (p.fold h v)
  | "_.encode()", [.str t] => pure (.byt t)
  | "_.endswith(_)", [.str t, .str x] => pure (.bool (x.isSuffixOf t))
  | "_.endswith(_)", [.byt t, .byt x] => pure (.bool (x.isSuffixOf t))
  | "_.removesuffix(_)", [.str t, .str x] => pure (.str (if x.isSuffixOf t = true then t.take (t.length - x.length) else t))
  | "_.removesuffix(_)", [.byt t, .byt x] => pure (.byt (if x.isSuffixOf t = true then t.take (t.length - x.length) else t))
  | "NEWLINE_WITHOUT_FWSP.search(_)", [.str t] => pure (if search t = true then .mat t 0 0 [] else .none)
  | "NEWLINE_WITHOUT_FWSP_BYTES.search(_)", [.byt t] => pure (if search t = true then .mat t 0 0 [] else .none)
  | "_.write(_)", [.name "self", .str t] => if p.bin = true then (fun s => match escB t with | .ok b => (.ok .none, s ++ b) | .error e => (.error e, s)) else fun s => (.ok .none, s ++ t)
  | "_.write(_)", [.name "_fp", .byt t] => fun s => (.ok .none, s ++ t)
  | _, _ => unmodelled
def Bhd (p : Pol) (hs : List (T × T)) : World T V := { vW (fun _ _ => none) cmps with
  call := hdC p hs
  attr := fun n v => match n, v with
    | "policy", .name "self" => pure (.name "policy")
    | "verify_generated_headers", .name "policy" => pure (.bool p.verify)
    | "linesep", .name "policy" => pure (.str p.nl)
    | "_NL", .name "self" => pure (.str p.nl)
    | "_fp", .name "self" => pure (.name "_fp")
    | _, _ => unmodelled
  repr := fun v => match v with | .str t => pure (p.repr t) | .byt t => pure (p.repr t) | _ => unmodelled
  pair := fun v => match v with | .tup [a, b] => pure (a, b) | _ => unmodelled }
/-- What was written, and the exception or None -/
def headF (p : Pol) (hs : List (T × T)) : Except V Unit × T := runG ((if p.bin = true then bytesHeaders (gW (Bhd p hs)) (hs.length + 1) else genHeaders (gW (Bhd p hs)) (hs.length + 1)) (self', .name "msg")) []
def Good' (p : Pol) (t : T) : Prop := ∃ r, t = r ++ p.nl ∧ ¬Broken r
/-- A folded header is good if it is `linesep` after a text without a line end that another header or the body could begin after. -/
def Good (p : Pol) (t : T) : Prop := p.verify = true → Good' p t
/-- The exception for the folded text `t` -/
def Refused' (p : Pol) (t : T) (x : V) : Prop := (¬(∃ r, t = r ++ p.nl) ∧ x = .exc "HeaderWriteError" [.str (cs "folded header does not end with " ++ p.repr p.nl ++ cs ": " ++ p.repr t)]) ∨
  (∃ r, t = r ++ p.nl ∧ Broken r) ∧ x = .exc "HeaderWriteError" [.str (cs "folded header contains newline: " ++ p.repr t)]
def Refused (p : Pol) (t : T) (x : V) : Prop := p.verify = true ∧ Refused' p t x
/-- What is written: the folded headers in order and an empty line, or those before the first that is refused -/
inductive Wrote (p : Pol) : List (T × T) → T → Option V → Prop
  | end : Wrote p [] p.nl none
  | next (h : T × T) (r : List (T × T)) (t o : T) (x : Option V) (h1 : p.fold h.1 h.2 = .ok t) (h2 : Good p t) (h3 : Wrote p r o x) : Wrote p (h :: r) (t ++ o) x
  | fail (h : T × T) (r : List (T × T)) (e : V) (h1 : p.fold h.1 h.2 = .error e) : Wrote p (h :: r) [] (some e)
  | refuse (h : T × T) (r : List (T × T)) (t : T) (x : V) (h1 : p.fold h.1 h.2 = .ok t) (h2 : Refused p t x) : Wrote p (h :: r) [] (some x)
def HeadersLaw (f : Pol → List (T × T) → Except V Unit × T) : Prop := ∀ p hs, (∀ c ∈ p.nl, c < 128) → ∃ x, Wrote p hs (f p hs).2 x ∧ (f p hs).1 = (match x with | some x => .error x | none => .ok ())

theorem broken_cons {x : Nat} {t : T} (h : Broken t) : Broken (x :: t) := by
  obtain ⟨a, y, c, b, rfl, h⟩ := h; exact ⟨x :: a, y, c, b, rfl, h⟩
theorem hit_of {x c : Nat} {b : T} (h1 : c ≠ 32) (h2 : c ≠ 9) (h3 : x = 10 ∨ x = 13 ∧ c ≠ 10) : hit (x :: c :: b) = true := by
  rcases h3 with rfl | ⟨rfl, h3⟩
  · unfold hit; simp [h1, h2]
  · unfold hit; split
    · rename_i h; simp at h; exact absurd h.1 h3
    · rename_i h; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [h1, h2, h3]
    · rename_i h; simp at h
    · rename_i h1 h2 h3; exact absurd rfl (h2 _ _)
theorem broken_of_hit {t : T} (h : hit t = true) : Broken t := by
  unfold hit at h; split at h
  · simp at h; exact ⟨[13], 10, _, _, rfl, h.1, h.2, .inl rfl⟩
  · simp at h; exact ⟨[], 13, _, _, rfl, h.1.1, h.1.2, .inr ⟨rfl, h.2⟩⟩
  · simp at h; exact ⟨[], 10, _, _, rfl, h.1, h.2, .inl rfl⟩
  · cases h
theorem search_iff (t : T) : search t = true ↔ Broken t := by
  constructor
  · intro h
    induction t with
    | nil => cases h
    | cons x t ih => rw [search, Bool.or_eq_true] at h; rcases h with h | h; exact broken_of_hit h; exact broken_cons (ih h)
  · rintro ⟨a, x, c, b, rfl, h1, h2, h3⟩
    induction a with
    | nil => rw [List.nil_append, search, hit_of h1 h2 h3]; rfl
    | cons y a ih => rw [List.cons_append, search, ih, Bool.or_true]

/-- One header, in a world without loops -/
def headStep (p : Pol) (hs : List (T × T)) : Unit → V × V → M T V Unit := fun _ (h, v) => do
  let W := Bhd p hs
  if p.bin = true then
    let folded ← W.call "_.fold_binary(_, _)" [← W.attr "policy" self', h, v]
    if (← W.truth (← W.attr "verify_generated_headers" (← W.attr "policy" self'))) = true then
      let sep ← W.call "_.encode()" [← W.attr "linesep" (← W.attr "policy" self')]
      checkFolded W "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" sep folded
    do_ W "_.write(_)" [← W.attr "_fp" self', folded]
  else
    let folded ← W.call "_.fold(_, _)" [← W.attr "policy" self', h, v]
    if (← W.truth (← W.attr "verify_generated_headers" (← W.attr "policy" self'))) = true then
      let sep ← W.attr "linesep" (← W.attr "policy" self')
      checkFolded W "NEWLINE_WITHOUT_FWSP.search(_)" sep folded
    emit W self' folded
def headV (h : T × T) : V := .tup [.str h.1, .str h.2]
def head2 (p : Pol) (hs : List (T × T)) : M T V Unit := do
  listF (fun b x => do headStep p hs b (← (Bhd p hs).pair x)) (hs.map headV) ()
  emitNL (Bhd p hs) self'
theorem sim_check (p : Pol) (hs : List (T × T)) (re : String) (h1 : re ≠ "iter(_)") (a b : V) : Sim (checkFolded (gW (Bhd p hs)) re a b) (checkFolded (Bhd p hs) re a b) := by
  have hc : ∀ x, Sim ((gW (Bhd p hs)).call re x) ((Bhd p hs).call re x) := fun x => by
    show Sim (if re = "iter(_)" then _ else ValMod.up ((Bhd p hs).call re x)) _
    rw [if_neg h1]; exact Sim.up _
  unfold checkFolded fail asks
  repeat' (first | exact hc _ | exact Sim.up _ | exact Sim.pure _ | exact Sim.raise _ | (apply Sim.ite) | (refine Sim.bind ?_ ?_) | intro _)
theorem check_run (p : Pol) (hs : List (T × T)) (re : String) (hr : re = if p.bin = true then "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" else "NEWLINE_WITHOUT_FWSP.search(_)") (t s : T) :
    (Good' p t ∧ checkFolded (Bhd p hs) re (p.txt p.nl) (p.txt t) s = (.ok (), s)) ∨ ∃ x, Refused' p t x ∧ checkFolded (Bhd p hs) re (p.txt p.nl) (p.txt t) s = (.error x, s) := by
  have a1 : asks (Bhd p hs) "_.endswith(_)" [p.txt t, p.txt p.nl] s = (.ok (p.nl.isSuffixOf t), s) := by
    unfold Pol.txt; cases p.bin <;> rfl
  have a2 : ∀ t, (Bhd p hs).repr (p.txt t) s = (.ok (p.repr t), s) := fun t => by
    unfold Pol.txt; cases p.bin <;> rfl
  have a3 : (Bhd p hs).call "_.removesuffix(_)" [p.txt t, p.txt p.nl] s = (.ok (p.txt (if p.nl.isSuffixOf t = true then t.take (t.length - p.nl.length) else t)), s) := by
    unfold Pol.txt; cases p.bin <;> rfl
  have a4 : ∀ u, asks (Bhd p hs) re [p.txt u] s = (.ok (search u), s) := fun u => by
    have h0 : ∀ b : Bool, ((Bhd p hs).truth (if b = true then V.mat u 0 0 [] else V.none) s) = (.ok b, s) := by intro b; cases b <;> rfl
    subst hr; unfold asks; rw [bind_run]
    cases hb : p.bin with
    | true => rw [show (Bhd p hs).call (if true = true then "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" else "NEWLINE_WITHOUT_FWSP.search(_)") [p.txt u] s = (.ok (if search u = true then V.mat u 0 0 [] else V.none), s) by unfold Pol.txt; rw [hb]; rfl]; exact h0 _
    | false => rw [show (Bhd p hs).call (if false = true then "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" else "NEWLINE_WITHOUT_FWSP.search(_)") [p.txt u] s = (.ok (if search u = true then V.mat u 0 0 [] else V.none), s) by unfold Pol.txt; rw [hb]; rfl]; exact h0 _
  unfold checkFolded
  by_cases h : p.nl.isSuffixOf t = true
  · obtain ⟨r, rfl⟩ := List.isSuffixOf_iff_suffix.1 h
    rw [ite_eq_left h, show (r ++ p.nl).take ((r ++ p.nl).length - p.nl.length) = r by simp] at a3
    cases hq : search r with
    | false =>
      refine .inl ⟨⟨r, rfl, fun hb => by rw [(search_iff r).2 hb] at hq; cases hq⟩, ?_⟩
      simp only [bind_run, a1, h, Bool.true_eq_false, Bool.false_eq_true, ite_false, pure_run, a3, a4, hq]
    | true =>
      refine .inr ⟨_, .inr ⟨⟨r, rfl, (search_iff r).1 hq⟩, rfl⟩, ?_⟩
      simp only [bind_run, a1, h, Bool.true_eq_false, ite_false, ite_true, pure_run, a3, a4, hq, a2]
      rfl
  · refine .inr ⟨_, .inl ⟨fun ⟨r, hr⟩ => h (List.isSuffixOf_iff_suffix.2 ⟨r, hr.symm⟩), rfl⟩, ?_⟩
    have h' : p.nl.isSuffixOf t = false := Bool.eq_false_iff.2 h
    simp only [bind_run, a1, h', ite_true, a2]
    rfl
theorem escB_low : ∀ {t : T}, (∀ c ∈ t, c < 128) → escB t = .ok t
  | [], _ => rfl
  | c :: r, h => by
    have h1 : (c :: r).all Csv.back8 = true := List.all_eq_true.2 fun x hx => by unfold Csv.back8; simp [h x hx]
    unfold escB; rw [if_pos h1]
    congr 1
    refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
    unfold Csv.low8; rw [if_pos (h x hx)]; rfl
theorem step_run (p : Pol) (hs : List (T × T)) (h v s : T) :
    (∃ e, p.fold h v = .error e ∧ headStep p hs () (.str h, .str v) s = (.error e, s)) ∨ ∃ t, p.fold h v = .ok t ∧ ((Good p t ∧ headStep p hs () (.str h, .str v) s = (.ok (), s ++ t)) ∨ ∃ x, Refused p t x ∧ headStep p hs () (.str h, .str v) s = (.error x, s)) := by
  have a0 : ∀ s, (Bhd p hs).attr "policy" self' s = (.ok (.name "policy"), s) := fun _ => rfl
  have a1 : ∀ s, (Bhd p hs).attr "verify_generated_headers" (.name "policy") s = (.ok (.bool p.verify), s) := fun _ => rfl
  have a2 : ∀ s, (Bhd p hs).truth (.bool p.verify) s = (.ok p.verify, s) := fun _ => rfl
  have a3 : ∀ s, (Bhd p hs).attr "linesep" (.name "policy") s = (.ok (.str p.nl), s) := fun _ => rfl
  have a4 : ∀ s, (Bhd p hs).call "_.encode()" [.str p.nl] s = (.ok (.byt p.nl), s) := fun _ => rfl
  have a5 : ∀ s, (Bhd p hs).attr "_fp" self' s = (.ok (.name "_fp"), s) := fun _ => rfl
  have f1 : ∀ n, n = "_.fold(_, _)" ∨ n = "_.fold_binary(_, _)" → (Bhd p hs).call n [.name "policy", .str h, .str v] s = ofE p.txt (p.fold h v) s := by rintro n (rfl | rfl) <;> rfl
  unfold headStep; dsimp only
  cases hf : p.fold h v with
  | error e =>
    refine .inl ⟨e, rfl, ?_⟩
    rw [hf] at f1
    cases p.bin <;> simp only [Bool.false_eq_true, ite_true, ite_false, bind_run, a0, f1 _ (.inl rfl), f1 _ (.inr rfl)] <;> rfl
  | ok t =>
    refine .inr ⟨t, rfl, ?_⟩
    have f2 : ∀ n, n = "_.fold(_, _)" ∨ n = "_.fold_binary(_, _)" → (Bhd p hs).call n [.name "policy", .str h, .str v] s = (.ok (p.txt t), s) := fun n hn => by rw [f1 n hn, hf]; rfl
    have w1 : p.bin = false → emit (Bhd p hs) self' (p.txt t) s = (.ok (), s ++ t) := fun hb => by
      unfold emit do_; rw [bind_run, show (Bhd p hs).call "_.write(_)" [self', p.txt t] s = (.ok .none, s ++ t) by unfold Pol.txt; rw [hb]; show (if p.bin = true then _ else _ : M T V V) s = _; rw [hb]; rfl]; rfl
    have w2 : p.bin = true → do_ (Bhd p hs) "_.write(_)" [.name "_fp", p.txt t] s = (.ok (), s ++ t) := fun hb => by
      unfold do_; rw [bind_run, show (Bhd p hs).call "_.write(_)" [.name "_fp", p.txt t] s = (.ok .none, s ++ t) by unfold Pol.txt; rw [hb]; rfl]; rfl
    cases hv : p.verify with
    | false =>
      refine .inl ⟨fun h => by (rw [hv] at h; cases h), ?_⟩
      rw [hv] at a1 a2
      cases hb : p.bin with
      | false => simp only [Bool.false_eq_true, ite_false, bind_run, a0, f2 _ (.inl rfl), a1, a2, pure_run, w1 hb]
      | true => simp only [Bool.false_eq_true, ite_true, ite_false, bind_run, a0, f2 _ (.inr rfl), a1, a2, pure_run, a5, w2 hb]
    | true =>
      rw [hv] at a1 a2
      have ck := check_run p hs _ rfl t s
      cases hb : p.bin with
      | false =>
        have tx : p.txt p.nl = .str p.nl := by unfold Pol.txt; rw [hb]; rfl
        rw [hb, tx] at ck; simp only [Bool.false_eq_true, ite_false] at ck
        rcases ck with ⟨c1, c2⟩ | ⟨x, c1, c2⟩
        · refine .inl ⟨fun _ => c1, ?_⟩
          simp only [Bool.false_eq_true, ite_true, ite_false, bind_run, a0, f2 _ (.inl rfl), a1, a2, a3, c2, w1 hb]
        · refine .inr ⟨x, ⟨hv, c1⟩, ?_⟩
          simp only [Bool.false_eq_true, ite_true, ite_false, bind_run, a0, f2 _ (.inl rfl), a1, a2, a3, c2]
      | true =>
        have tx : p.txt p.nl = .byt p.nl := by unfold Pol.txt; rw [hb]; rfl
        rw [hb, tx] at ck; simp only [ite_true] at ck
        rcases ck with ⟨c1, c2⟩ | ⟨x, c1, c2⟩
        · refine .inl ⟨fun _ => c1, ?_⟩
          simp only [ite_true, bind_run, a0, f2 _ (.inr rfl), a1, a2, a3, a4, a5, c2, w2 hb]
        · refine .inr ⟨x, ⟨hv, c1⟩, ?_⟩
          simp only [ite_true, bind_run, a0, f2 _ (.inr rfl), a1, a2, a3, a4, c2]
theorem headersLaw_proven : HeadersLaw headF := by
  intro p hs hnl
  have sm : Sim ((if p.bin = true then bytesHeaders (gW (Bhd p hs)) (hs.length + 1) else genHeaders (gW (Bhd p hs)) (hs.length + 1)) (self', V.name "msg")) (head2 p hs) := by
    have hi : ∀ a c, (gW (Bhd p hs)).call "_.raw_items()" [.name "msg"] ⟨a, c⟩ = (.ok (.lst (hs.map headV)), ⟨a, c⟩) := fun _ _ => rfl
    have el : elems (.lst (hs.map headV)) = some (hs.map headV) := rfl
    have key : ∀ {body : Unit → V × V → M (G T) V Unit} {k : Unit → M (G T) V Unit}, (∀ b q, Sim (body b q) (headStep p hs b q)) → (∀ u, Sim (k u) (emitNL (Bhd p hs) self')) →
        Sim ((gW (Bhd p hs)).call "_.raw_items()" [.name "msg"] >>= fun l => overP (gW (Bhd p hs)) (hs.length + 1) l () body >>= k) (head2 p hs) := by
      intro body k h1 h2 a c
      rw [bind_run, hi]
      exact Sim.bind (sim_overP (Bhd p hs) _ _ _ el (by simp) () h1) h2 a c
    cases hb : p.bin with
    | true =>
      refine key (fun b q => ?_) fun u => by unfold emitNL emit do_; sim
      unfold headStep; rw [hb]; dsimp only
      simp only [ite_true]
      try unfold emit
      unfold do_
      repeat' (first | exact sim_check p hs _ (by decide) _ _ | exact Sim.up _ | exact Sim.pure _ | (apply Sim.ite) | (refine Sim.bind ?_ ?_) | intro _)
    | false =>
      refine key (fun b q => ?_) fun u => by unfold emitNL emit do_; sim
      unfold headStep; rw [hb]; dsimp only
      simp only [Bool.false_eq_true, ite_false]
      try unfold emit
      unfold do_
      repeat' (first | exact sim_check p hs _ (by decide) _ _ | exact Sim.up _ | exact Sim.pure _ | (apply Sim.ite) | (refine Sim.bind ?_ ?_) | intro _)
  have nlw : ∀ s, emitNL (Bhd p hs) self' s = (.ok (), s ++ p.nl) := by
    intro s; unfold emitNL emit do_
    rw [bind_run, show (Bhd p hs).attr "_NL" self' s = (.ok (.str p.nl), s) from rfl]; dsimp only
    rw [bind_run, show (Bhd p hs).call "_.write(_)" [self', .str p.nl] s = (.ok .none, s ++ p.nl) from ?_]
    · rfl
    · have : ∀ b : Bool, (if b = true then (fun s => match escB p.nl with | .ok b => (.ok .none, s ++ b) | .error e => (.error e, s)) else fun s => (.ok .none, s ++ p.nl) : T → Except V V × T) s = (.ok .none, s ++ p.nl) := by
        intro b; rw [escB_low hnl]; cases b <;> rfl
      exact this p.bin
  have run : ∀ (l : List (T × T)) (s : T), ∃ o x, Wrote p l o x ∧ (do listF (fun b x => do headStep p hs b (← (Bhd p hs).pair x)) (l.map headV) (); emitNL (Bhd p hs) self') s = ((match x with | some x => .error x | none => .ok ()), s ++ o) := by
    intro l
    induction l with
    | nil => intro s; exact ⟨_, _, .end, by rw [bind_run, List.map_nil, listF_nil]; exact nlw s⟩
    | cons h r ih =>
      intro s
      have e0 : ∀ s, ((Bhd p hs).pair (headV h) >>= headStep p hs ()) s = headStep p hs () (.str h.1, .str h.2) s := fun _ => rfl
      rcases step_run p hs h.1 h.2 s with ⟨e, h1, h2⟩ | ⟨t, h1, ⟨h2, h3⟩ | ⟨x, h2, h3⟩⟩
      · exact ⟨_, _, .fail h r e h1, by rw [bind_run, List.map_cons, listF_cons, e0, h2]; simp⟩
      · obtain ⟨o, x, h4, h5⟩ := ih (s ++ t)
        refine ⟨_, _, .next h r t o x h1 h2 h4, ?_⟩
        rw [bind_run, List.map_cons, listF_cons, e0, h3]; dsimp only
        rw [bind_run] at h5; rw [h5, List.append_assoc]
      · exact ⟨_, _, .refuse h r t x h1 h2, by rw [bind_run, List.map_cons, listF_cons, e0, h3]; simp⟩
  obtain ⟨o, x, h1, h2⟩ := run hs []
  unfold headF
  rw [runG_sim sm]
  unfold head2; rw [h2]
  exact ⟨x, by simpa using h1, rfl⟩
end PyLean.CoreLibs.ValMod.Gn
