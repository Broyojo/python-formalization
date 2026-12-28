import PyLean.CoreLibs.ValMod.JarCookie
import PyLean.CoreLibs.ValMod.CkLaws3
import PyLean.CoreLibs.ValMod.GnMulti

/-! # `MozillaCookieJar._really_load` on the actual lines of a file (`Lib/http/cookiejar.py:2028-2097`) -/

namespace PyLean.CoreLibs.ValMod.Jl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt (Val startsDot)
open Wo (joinT)

/-- An answer of `f.readline()`: a text (empty at the end), an OSError, another exception -/
inductive Rd | line (t : T) | os (k : Nat) | other (k : Nat)
deriving DecidableEq
/-- The attributes of a new `Cookie`; False is `.num 0`, True `.yes`, None `.missing` -/
structure Kk where
  version : Option Int
  name : T
  value : Option T
  port : Val
  portSpecified : Val
  domain : T
  domainSpecified : Bool
  domainInitialDot : Val
  path : Val
  pathSpecified : Val
  secure : Val
  expires : Option Int
  discard : Val
  comment : Val
  commentUrl : Val
  rest : List (T × Val)
deriving DecidableEq
/-- The calls: `time.time()`, `f.readline()`, `_warn_unhandled_exception()`, `self.set_cookie(c)` -/
inductive Ev | now | read | warn | set (c : Kk)
deriving DecidableEq
/-- The end: None; LoadError with its text; the exception of `f`; UnboundLocalError for `line` -/
inductive End | done | load (m : T) | os (k : Nat) | other (k : Nat) | unbound
deriving DecidableEq
abbrev Run := List Ev × End
/-- What a line is: nothing, a cookie, or a fault, on which the load ends -/
inductive Out | skip | cookie (c : Kk) | bad
deriving DecidableEq

def flag (b : Bool) : Val := if b then .yes else .num 0
def Kk.old (c : Kk) (now : Int) : Bool := match c.expires with | some e => decide (e ≤ now) | none => false
def true? : Val → Bool | .missing => false | .text t => !t.isEmpty | .num n => n != 0 | .yes => true
/-- `(ignore_discard or not c.discard) and (ignore_expires or not c.is_expired(now))` -/
def Kk.kept (d e : Bool) (now : Int) (c : Kk) : Bool := (d || !true? c.discard) && (e || !c.old now)
def sets (d e : Bool) (now : Int) (c : Kk) : List Ev := if c.kept d e now then [.set c] else []

/-! ## The body -/

/-- `NETSCAPE_MAGIC_RGX.match(t)`: letters of ASCII in any case -/
def low (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def magic (t : T) : Bool := (cs "# netscape http cookie file").isPrefixOf (t.map low) || (cs "# http cookie file").isPrefixOf (t.map low)
def httpOnly : T := cs "#HttpOnly_"

/-- `:2038-2087`, for a line that is not empty: what the variable `line` has then, and the cookie. `num` is `int(float(t))`, `none` for a ValueError or an OverflowError. -/
def mozStep (num : T → Option Int) (line : T) : T × Out :=
  let (rest, line) := if httpOnly.isPrefixOf line then ([(cs "HTTPOnly", Val.text [])], line.drop httpOnly.length) else ([], line)
  let line := if [10].isSuffixOf line then line.dropLast else line
  if (strip line).head? = some 35 ∨ (strip line).head? = some 36 ∨ strip line = [] then (line, .skip)
  else match fields 9 line with
    | [domain, dspec, path, secure, expires, name, value] =>
      let secure := decide (secure = cs "TRUE")
      let dspec := decide (dspec = cs "TRUE")
      let (name, value) := if name = [] then (value, none) else (name, some value)
      let dot := startsDot domain
      if dspec ≠ dot then (line, .bad)
      else
        let (expires, discard) := if expires = cs "0" ∨ expires = [] then (none, true) else (some expires, false)
        let mk (x : Option Int) : Kk := ⟨some 0, name, value, .missing, flag false, lower domain, dspec, flag dot, .text path, flag false, flag secure, x, flag discard, .missing, .missing, rest⟩
        match expires with
        | none => (line, .cookie (mk none))
        | some e => match num e with
          | none => (line, .bad)
          | some n => (line, .cookie (mk (some n)))
    | _ => (line, .bad)

def repr (t : T) : T := UnicodeObj.unicodeRepr t
def mozMsg (name line : T) : T := cs "invalid Netscape format cookies file " ++ repr name ++ cs ": " ++ repr line
/-- The loop `:2037-2097`, for a text format of the message and a reading of a line; `l` is `line`, if it is bound. -/
def loop (stp : T → T × Out) (msg : T → T) (keep : Kk → List Ev) : List Rd → Option T → Run
  | [], _ => ([.read], .done)
  | .os k :: _, _ => ([.read], .os k)
  | .other _ :: _, l => ([.read, .warn], match l with | none => .unbound | some l => .load (msg l))
  | .line t :: r, _ =>
    if t = [] then ([.read], .done)
    else match stp t with
      | (l, .bad) => ([.read, .warn], .load (msg l))
      | (l, .skip) => let x := loop stp msg keep r (some l); (.read :: x.1, x.2)
      | (l, .cookie c) => let x := loop stp msg keep r (some l); (.read :: keep c ++ x.1, x.2)
abbrev LoadF := (T → Option Int) → Int → T → Bool → Bool → List Rd → Run
/-- **`MozillaCookieJar._really_load(f, filename, ignore_discard, ignore_expires)`** (`:2028-2097`): `rs` are the answers of `f.readline()`, after them the file is at its end. -/
def mozLoad : LoadF := fun num now name d e rs =>
  let start : List Ev := [.now, .read]
  match rs.headD (.line []) with
  | .os k => (start, .os k)
  | .other k => (start, .other k)
  | .line t =>
    if magic t = false then (start, .load (repr name ++ cs " does not look like a Netscape format cookies file"))
    else let x := loop (mozStep num) (mozMsg name) (sets d e now) rs.tail none; (start ++ x.1, x.2)

/-! ## The specification -/

/-- The line without the mark of a cookie for HTTP only and without its line end -/
def Bare (t l : T) (only : Bool) : Prop :=
  ∃ e, t = (if only then httpOnly else []) ++ l ++ e ∧ (only = false → ¬httpOnly <+: t) ∧ (e = [10] ∨ e = [] ∧ l.getLast? ≠ some 10)
/-- Only white space, or a comment: the first other character is `#` or `$`. -/
def Quiet (l : T) : Prop := (∀ c ∈ l, isSpace c = true) ∨ ∃ a c b, l = a ++ c :: b ∧ (∀ x ∈ a, isSpace x = true) ∧ (c = 35 ∨ c = 36)
/-- When a cookie ends: with nothing or 0 at the end of the session (`discard`), else at the number -/
def Time (num : T → Option Int) (x : T) (n : Option Int) : Prop := ((x = [] ∨ x = cs "0") ∧ n = none) ∨ (x ≠ [] ∧ x ≠ cs "0" ∧ ∃ i, num x = some i ∧ n = some i)
/-- The seven fields of a line: the domain; TRUE exactly if it starts with a dot; the path; TRUE for a secure cookie; its time; the name and the value. An empty name: the value is the name, and there is no value. -/
def Fields7 (num : T → Option Int) (l : T) (only : Bool) (c : Kk) : Prop :=
  ∃ d y p s x n v, l = joinT [9] [d, y, p, s, x, n, v] ∧ (∀ t ∈ [d, y, p, s, x, n, v], 9 ∉ t) ∧ (y = cs "TRUE" ↔ d.head? = some 46) ∧ ∃ o, Time num x o ∧
    c = { version := some 0, name := if n = [] then v else n, value := if n = [] then none else some v, port := .missing, portSpecified := .num 0,
          domain := lower d, domainSpecified := decide (d.head? = some 46), domainInitialDot := flag (decide (d.head? = some 46)), path := .text p, pathSpecified := .num 0,
          secure := flag (decide (s = cs "TRUE")), expires := o, discard := flag o.isNone, comment := .missing, commentUrl := .missing,
          rest := if only then [(cs "HTTPOnly", .text [])] else [] }
/-- What a line says -/
def Says (num : T → Option Int) (t l : T) (o : Out) : Prop :=
  ∃ only, Bare t l only ∧ ((Quiet l ∧ o = .skip) ∨ (¬Quiet l ∧ ((∃ c, Fields7 num l only c ∧ o = .cookie c) ∨ ((¬∃ c, Fields7 num l only c) ∧ o = .bad))))

theorem drop_nil {p : Nat → Bool} {l : T} : l.dropWhile p = [] ↔ ∀ c ∈ l, p c = true := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.dropWhile_cons]; by_cases h : p a = true <;> simp [h, ih]
theorem take_mem {p : Nat → Bool} {l : T} {x : Nat} (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih => rw [List.takeWhile_cons] at h; by_cases h1 : p a = true
                   · rw [if_pos h1] at h; rcases List.mem_cons.1 h with rfl | h
                     · exact h1
                     · exact ih h
                   · rw [if_neg h1] at h; simp at h
theorem space_no : isSpace 35 = false ∧ isSpace 36 = false := by decide +kernel
theorem strip_head (l : T) : (strip l).head? = (l.dropWhile isSpace).head? := by
  unfold strip rstrip lstrip
  cases h : l.dropWhile isSpace with
  | nil => rfl
  | cons a r =>
    have ha : isSpace a = false := by
      have := List.head?_dropWhile_not isSpace l; rw [h] at this; simpa using this
    have : ∀ r' : T, ((r' ++ [a]).dropWhile isSpace).reverse.head? = some a := by
      intro r'
      induction r' with
      | nil => simp [ha]
      | cons b r' ih =>
        rw [List.cons_append, List.dropWhile_cons]
        split
        · exact ih
        · simp
    rw [List.reverse_cons, this]; rfl
theorem quiet_iff (l : T) : ((strip l).head? = some 35 ∨ (strip l).head? = some 36 ∨ strip l = []) ↔ Quiet l := by
  have h0 : strip l = [] ↔ (strip l).head? = none := by cases strip l <;> simp
  rw [h0, strip_head]
  constructor
  · intro h
    cases hd : l.dropWhile isSpace with
    | nil => left; intro c hc; exact (drop_nil.1 hd) c hc
    | cons c b =>
      rw [hd] at h
      refine .inr ⟨l.takeWhile isSpace, c, b, ?_, fun x hx => ?_, by simpa using h⟩
      · rw [← hd, List.takeWhile_append_dropWhile]
      · exact take_mem hx
  · rintro (h | ⟨a, c, b, rfl, h1, h2⟩)
    · rw [drop_nil.2 h]; simp
    · rw [List.dropWhile_append_of_pos h1, List.dropWhile_cons, if_neg (by rcases h2 with rfl | rfl <;> simp [space_no])]
      rcases h2 with rfl | rfl <;> simp
theorem bare_step (t : T) : ∃ only, Bare t (let l := if httpOnly.isPrefixOf t then t.drop httpOnly.length else t; if [10].isSuffixOf l then l.dropLast else l) only ∧ only = httpOnly.isPrefixOf t := by
  refine ⟨_, ?_, rfl⟩
  dsimp only
  have key : ∀ u : T, ∃ e, u = (if [10].isSuffixOf u then u.dropLast else u) ++ e ∧ (e = [10] ∨ e = [] ∧ (if [10].isSuffixOf u then u.dropLast else u).getLast? ≠ some 10) := by
    intro u
    by_cases h : [10].isSuffixOf u = true
    · rw [if_pos h]
      obtain ⟨v, rfl⟩ := List.isSuffixOf_iff_suffix.1 h
      exact ⟨[10], by simp, .inl rfl⟩
    · rw [if_neg h]
      refine ⟨[], by simp, .inr ⟨rfl, fun e => h ?_⟩⟩
      obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 e
      exact List.isSuffixOf_iff_suffix.2 ⟨v, rfl⟩
  by_cases h : httpOnly.isPrefixOf t = true
  · obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.1 h
    obtain ⟨e, h1, h2⟩ := key (t.drop httpOnly.length)
    simp only [h, if_true]
    refine ⟨e, ?_, fun h => (by cases h), h2⟩
    rw [List.append_assoc, ← h1, ← hv]; simp
  · obtain ⟨e, h1, h2⟩ := key t
    have h' : httpOnly.isPrefixOf t = false := by cases hh : httpOnly.isPrefixOf t with
      | true => exact absurd hh h
      | false => rfl
    simp only [h', Bool.false_eq_true, if_false]
    exact ⟨e, by simpa using h1, fun _ hp => h (List.isPrefixOf_iff_prefix.2 hp), h2⟩
theorem bare_one {t l l' : T} {o o' : Bool} (h : Bare t l o) (h' : Bare t l' o') : l = l' ∧ o = o' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  have ho : o = o' := by
    cases o <;> cases o' <;> first | rfl | skip
    · exact absurd ⟨l' ++ e', by rw [h1']; simp⟩ (h2 rfl)
    · exact absurd ⟨l ++ e, by rw [h1]; simp⟩ (h2' rfl)
  subst ho
  refine ⟨?_, rfl⟩
  have hh : l ++ e = l' ++ e' := by
    rw [h1, List.append_assoc, List.append_assoc] at h1'; exact List.append_cancel_left h1'
  rcases h3 with rfl | ⟨rfl, h3⟩ <;> rcases h3' with rfl | ⟨rfl, h3'⟩
  · exact List.append_cancel_right hh
  · rw [List.append_nil] at hh; rw [← hh] at h3'; simp at h3'
  · rw [List.append_nil] at hh; rw [hh] at h3; simp at h3
  · simpa using hh

theorem dot_iff (d : T) : startsDot d = decide (d.head? = some 46) := by unfold startsDot; rw [Bool.eq_iff_iff]; simp
theorem fields_seven {l d y p s x n v : T} (h1 : l = joinT [9] [d, y, p, s, x, n, v]) (h2 : ∀ t ∈ [d, y, p, s, x, n, v], 9 ∉ t) : fields 9 l = [d, y, p, s, x, n, v] := by
  rw [h1]; exact Ja.fields_join 9 _ (by simp) h2
theorem fields_free (d : Nat) (t : T) : ∀ u ∈ fields d t, d ∉ u := by
  induction t with
  | nil => simp [fields]
  | cons c t ih =>
    unfold fields; split
    · intro u hu; rcases List.mem_cons.1 hu with rfl | hu
      · simp
      · exact ih u hu
    · rename_i hc
      cases hf : fields d t with
      | nil => intro u hu; simp [TextLibs.Url.consHead] at hu; subst hu; simpa using Ne.symm hc
      | cons a r =>
        rw [hf] at ih
        intro u hu; simp only [TextLibs.Url.consHead, List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, ih a (by simp)⟩
        · exact ih u (by simp [hu])

/-- What the seven fields make -/
theorem step_says (num : T → Option Int) (t : T) : Says num t (mozStep num t).1 (mozStep num t).2 := by
  obtain ⟨only, hb, ho⟩ := bare_step t
  unfold mozStep
  have e1 : (if httpOnly.isPrefixOf t then ([(cs "HTTPOnly", Val.text [])], t.drop httpOnly.length) else ([], t)) =
      (if only then [(cs "HTTPOnly", Val.text [])] else [], if httpOnly.isPrefixOf t then t.drop httpOnly.length else t) := by
    rw [ho]; cases httpOnly.isPrefixOf t <;> rfl
  rw [e1]
  dsimp only at hb ⊢
  generalize (if [10].isSuffixOf (if httpOnly.isPrefixOf t then t.drop httpOnly.length else t) = true then
    (if httpOnly.isPrefixOf t then t.drop httpOnly.length else t).dropLast else if httpOnly.isPrefixOf t then t.drop httpOnly.length else t) = l at hb ⊢
  by_cases hq : Quiet l
  · rw [if_pos ((quiet_iff l).2 hq)]
    exact ⟨only, hb, .inl ⟨hq, rfl⟩⟩
  rw [if_neg (fun h => hq ((quiet_iff l).1 h))]
  have hfree := fields_free 9 l
  have hj : joinT [9] (fields 9 l) = l := Gn.fields_split 9 l
  split
  · rename_i d y p s x n v hf
    rw [hf] at hfree hj
    have uniq : ∀ {d' y' p' s' x' n' v'}, l = joinT [9] [d', y', p', s', x', n', v'] → (∀ t ∈ [d', y', p', s', x', n', v'], 9 ∉ t) → [d', y', p', s', x', n', v'] = [d, y, p, s, x, n, v] := fun h1 h2 => by
      rw [← fields_seven h1 h2, hf]
    rw [dot_iff]
    by_cases hd : (y = cs "TRUE" ↔ d.head? = some 46)
    · rw [if_neg (by simpa [decide_eq_decide] using hd)]
      have hy : decide (y = cs "TRUE") = decide (d.head? = some 46) := by simpa [decide_eq_decide] using hd
      by_cases hx : x = cs "0" ∨ x = []
      · simp only [if_pos hx]
        refine ⟨only, hb, .inr ⟨hq, .inl ⟨_, ⟨d, y, p, s, x, n, v, hj.symm, hfree, hd, none, .inl ⟨hx.symm, rfl⟩, rfl⟩, ?_⟩⟩⟩
        rw [hy]; by_cases hn : n = [] <;> simp [hn, flag]
      · simp only [if_neg hx]
        cases hi : num x with
        | none =>
          refine ⟨only, hb, .inr ⟨hq, .inr ⟨?_, rfl⟩⟩⟩
          rintro ⟨c, d', y', p', s', x', n', v', h1, h2, h3, o, ho, _⟩
          have := uniq h1 h2
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
          rcases ho with ⟨h, _⟩ | ⟨_, _, i, h, _⟩
          · exact hx h.symm
          · rw [hi] at h; cases h
        | some i =>
          refine ⟨only, hb, .inr ⟨hq, .inl ⟨_, ⟨d, y, p, s, x, n, v, hj.symm, hfree, hd, some i, .inr ⟨fun h => hx (.inr h), fun h => hx (.inl h), i, hi, rfl⟩, rfl⟩, ?_⟩⟩⟩
          rw [hy]; by_cases hn : n = [] <;> simp [hn, flag]
    · rw [if_pos (by simpa [decide_eq_decide] using hd)]
      refine ⟨only, hb, .inr ⟨hq, .inr ⟨?_, rfl⟩⟩⟩
      rintro ⟨c, d', y', p', s', x', n', v', h1, h2, h3, _⟩
      have := uniq h1 h2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
      exact hd h3
  · rename_i hf
    refine ⟨only, hb, .inr ⟨hq, .inr ⟨?_, rfl⟩⟩⟩
    rintro ⟨c, d', y', p', s', x', n', v', h1, h2, _⟩
    exact hf _ _ _ _ _ _ _ (fields_seven h1 h2)
theorem time_one {num : T → Option Int} {x : T} {a b : Option Int} (h : Time num x a) (h' : Time num x b) : a = b := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, i, h3, rfl⟩ <;> rcases h' with ⟨h1', rfl⟩ | ⟨h1', h2', i', h3', rfl⟩
  · rfl
  · rcases h1 with h | h <;> contradiction
  · rcases h1' with h | h <;> contradiction
  · rw [h3] at h3'; exact h3'
theorem seven_one {num : T → Option Int} {l : T} {o : Bool} {c c' : Kk} (h : Fields7 num l o c) (h' : Fields7 num l o c') : c = c' := by
  obtain ⟨d, y, p, s, x, n, v, h1, h2, h3, a, h4, rfl⟩ := h
  obtain ⟨d', y', p', s', x', n', v', h1', h2', h3', a', h4', rfl⟩ := h'
  have := (fields_seven h1 h2).symm.trans (fields_seven h1' h2')
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  cases time_one h4 h4'; rfl
theorem says_one {num : T → Option Int} {t l l' : T} {o o' : Out} (h : Says num t l o) (h' : Says num t l' o') : (l, o) = (l', o') := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨a', h1', h2'⟩ := h'
  obtain ⟨rfl, rfl⟩ := bare_one h1 h1'
  congr 1
  rcases h2 with ⟨q, rfl⟩ | ⟨q, ⟨c, h, rfl⟩ | ⟨h, rfl⟩⟩ <;> rcases h2' with ⟨q', rfl⟩ | ⟨q', ⟨c', h', rfl⟩ | ⟨h', rfl⟩⟩ <;> first
    | rfl | exact absurd q q' | exact absurd q' q | exact absurd ⟨_, h⟩ h' | exact absurd ⟨_, h'⟩ h | (cases seven_one h h'; rfl)

/-- The lines after the first: each is read, a cookie that the two flags let through is set before the next is read, and the load ends with the file or at the first fault. `l` is the line before, if there is one. -/
inductive Loads (S : T → T → Out → Prop) (msg : T → T) (keep : Kk → Bool) : Option T → List Rd → Run → Prop
  | eof {l} : Loads S msg keep l [] ([.read], .done)
  | empty {l r} : Loads S msg keep l (.line [] :: r) ([.read], .done)
  | os {l k r} : Loads S msg keep l (.os k :: r) ([.read], .os k)
  | unbound {k r} : Loads S msg keep none (.other k :: r) ([.read, .warn], .unbound)
  | other {l k r} : Loads S msg keep (some l) (.other k :: r) ([.read, .warn], .load (msg l))
  | bad {l t l' r} (h0 : t ≠ []) (h : S t l' .bad) : Loads S msg keep l (.line t :: r) ([.read, .warn], .load (msg l'))
  | skip {l t l' r w e} (h0 : t ≠ []) (h : S t l' .skip) (h1 : Loads S msg keep (some l') r (w, e)) : Loads S msg keep l (.line t :: r) (.read :: w, e)
  | set {l t l' c r w e} (h0 : t ≠ []) (h : S t l' (.cookie c)) (hk : keep c = true) (h1 : Loads S msg keep (some l') r (w, e)) : Loads S msg keep l (.line t :: r) (.read :: .set c :: w, e)
  | drop {l t l' c r w e} (h0 : t ≠ []) (h : S t l' (.cookie c)) (hk : keep c = false) (h1 : Loads S msg keep (some l') r (w, e)) : Loads S msg keep l (.line t :: r) (.read :: w, e)

theorem loop_loads {S : T → T → Out → Prop} {stp : T → T × Out} (hS : ∀ t, S t (stp t).1 (stp t).2) (msg : T → T) (keep : Kk → Bool) :
    ∀ (rs : List Rd) (l : Option T), Loads S msg keep l rs (loop stp msg (fun c => if keep c then [.set c] else []) rs l) := by
  intro rs
  induction rs with
  | nil => intro l; exact .eof
  | cons a r ih =>
    intro l
    cases a with
    | os k => exact .os
    | other k => cases l <;> constructor
    | line t =>
      unfold loop
      by_cases h : t = []
      · subst h; exact .empty
      rw [if_neg h]
      have hs := hS t
      rcases hq : stp t with ⟨l', _ | c | _⟩ <;> rw [hq] at hs
      · exact .skip h hs (ih _)
      · by_cases hk : keep c = true
        · simp only [hk, if_true]; exact .set h hs hk (ih _)
        · simp only [hk]; exact .drop h hs (by simpa using hk) (ih _)
      · exact .bad h hs
theorem loads_one {S : T → T → Out → Prop} (hS : ∀ {t l l' o o'}, S t l o → S t l' o' → (l, o) = (l', o')) {msg : T → T} {keep : Kk → Bool} :
    ∀ {rs : List Rd} {l : Option T} {x y : Run}, Loads S msg keep l rs x → Loads S msg keep l rs y → x = y := by
  intro rs l x y h
  induction h generalizing y with
  | eof => intro h'; cases h'; rfl
  | empty => intro h'; cases h' <;> first | rfl | contradiction
  | os => intro h'; cases h'; rfl
  | unbound => intro h'; cases h'; rfl
  | other => intro h'; cases h'; rfl
  | bad h0 h => intro h'; cases h' with
    | empty => contradiction
    | bad _ q => cases hS h q; rfl
    | skip _ q _ => cases hS h q
    | set _ q _ _ => cases hS h q
    | drop _ q _ _ => cases hS h q
  | skip h0 h h1 ih => intro h'; cases h' with
    | empty => contradiction
    | bad _ q => cases hS h q
    | skip _ q q1 => cases hS h q; cases ih q1; rfl
    | set _ q _ _ => cases hS h q
    | drop _ q _ _ => cases hS h q
  | set h0 h hk h1 ih => intro h'; cases h' with
    | empty => contradiction
    | bad _ q => cases hS h q
    | skip _ q q1 => cases hS h q
    | set _ q _ q1 => cases hS h q; cases ih q1; rfl
    | drop _ q hk' q1 => cases hS h q; rw [hk] at hk'; cases hk'
  | drop h0 h hk h1 ih => intro h'; cases h' with
    | empty => contradiction
    | bad _ q => cases hS h q
    | skip _ q q1 => cases hS h q
    | set _ q hk' q1 => cases hS h q; rw [hk] at hk'; cases hk'
    | drop _ q _ q1 => cases hS h q; cases ih q1; rfl

/-- **The load of a Mozilla file.** The time is read, then the first line; its exception goes out; if it does not begin with one of the two heads, in letters of any case, LoadError; else the other lines as `Loads` and `Says` tell. -/
def MozIs (f : LoadF) : Prop := ∀ num now name d e rs,
  (∀ k r, rs = .os k :: r → f num now name d e rs = ([.now, .read], .os k)) ∧ (∀ k r, rs = .other k :: r → f num now name d e rs = ([.now, .read], .other k)) ∧
  ∀ t r, (rs = .line t :: r ∨ rs = [] ∧ t = [] ∧ r = []) →
    let head := (∃ u, t.map low = cs "# netscape http cookie file" ++ u) ∨ ∃ u, t.map low = cs "# http cookie file" ++ u
    (¬head → f num now name d e rs = ([.now, .read], .load (repr name ++ cs " does not look like a Netscape format cookies file"))) ∧
    (head → ∃ w x, Loads (Says num) (mozMsg name) (Kk.kept d e now) none r (w, x) ∧ f num now name d e rs = (.now :: .read :: w, x))
theorem magic_iff (t : T) : magic t = true ↔ (∃ u, t.map low = cs "# netscape http cookie file" ++ u) ∨ ∃ u, t.map low = cs "# http cookie file" ++ u := by
  unfold magic; rw [Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
  exact ⟨fun h => h.imp (fun ⟨u, h⟩ => ⟨u, h.symm⟩) (fun ⟨u, h⟩ => ⟨u, h.symm⟩), fun h => h.imp (fun ⟨u, h⟩ => ⟨u, h.symm⟩) (fun ⟨u, h⟩ => ⟨u, h.symm⟩)⟩
theorem mozLoad_is : MozIs mozLoad := by
  intro num now name d e rs
  refine ⟨fun k r h => by subst h; rfl, fun k r h => by subst h; rfl, fun t r h => ?_⟩
  have e1 : rs.headD (.line []) = .line t ∧ rs.tail = r := by rcases h with rfl | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  dsimp only
  rw [← magic_iff]
  unfold mozLoad
  rw [e1.1, e1.2]
  dsimp only
  refine ⟨fun h => by rw [if_pos (by simpa using h)], fun h => ⟨_, _, loop_loads (step_says num) _ _ r none, by rw [if_neg (by rw [h]; simp)]; rfl⟩⟩
theorem moz_unique {f : LoadF} (h : MozIs f) : f = mozLoad := by
  funext num now name d e rs
  obtain ⟨a1, a2, a3⟩ := h num now name d e rs
  obtain ⟨b1, b2, b3⟩ := mozLoad_is num now name d e rs
  have key : ∀ t r, (rs = .line t :: r ∨ rs = [] ∧ t = [] ∧ r = []) → f num now name d e rs = mozLoad num now name d e rs := by
    intro t r hr
    obtain ⟨p1, p2⟩ := a3 t r hr
    obtain ⟨q1, q2⟩ := b3 t r hr
    by_cases hh : (∃ u, t.map low = cs "# netscape http cookie file" ++ u) ∨ ∃ u, t.map low = cs "# http cookie file" ++ u
    · obtain ⟨w, x, h1, h2⟩ := p2 hh
      obtain ⟨w', x', h1', h2'⟩ := q2 hh
      cases loads_one (S := Says num) (fun a b => says_one a b) h1 h1'
      rw [h2, h2']
    · rw [p1 hh, q1 hh]
  cases rs with
  | nil => exact key [] [] (.inr ⟨rfl, rfl, rfl⟩)
  | cons a r => cases a with
    | line t => exact key t r (.inl rfl)
    | os k => rw [a1 k r rfl, b1 k r rfl]
    | other k => rw [a2 k r rfl, b2 k r rfl]

/-! ## What `save` writes is read back -/

/-- What `f.readline()` answers for a file with this text -/
def linesOf (t : T) : List T := ((fields 10 t).dropLast.map (· ++ [10])) ++ if (fields 10 t).getLast? = some [] then [] else (fields 10 t).getLast?.toList
theorem linesOf_lines (l : List T) (h : ∀ t ∈ l, 10 ∉ t) : linesOf (l.flatMap (· ++ [10])) = l.map (· ++ [10]) := by
  unfold linesOf; rw [Ja.fields_lines 10 l h]; simp
/-- The cookie that comes back: version 0, no port, comment or note that the path was given; `domain_specified` and `domain_initial_dot` as the domain says; it ends with the session exactly without a time (or with the time 0); of the other attributes only HTTPOnly is left. Without a name the value becomes the name. -/
def back (c : Ja.Cy) : Kk :=
  { version := some 0, name := if c.name = [] then c.value.getD [] else c.name, value := if c.name = [] then none else c.value, port := .missing, portSpecified := .num 0,
    domain := c.domain, domainSpecified := decide (c.domain.head? = some 46), domainInitialDot := flag (decide (c.domain.head? = some 46)), path := .text c.path, pathSpecified := .num 0,
    secure := flag c.secure, expires := if c.expires = some 0 then none else c.expires, discard := flag (if c.expires = some 0 then none else c.expires).isNone, comment := .missing, commentUrl := .missing,
    rest := if cs "HTTPOnly" ∈ c.rest.map Prod.fst then [(cs "HTTPOnly", .text [])] else [] }
/-- No tab or line end in what is written; a domain in lower case that does not begin with white space, `#` or `$`; a time that a float holds -/
def Plain (c : Ja.Cy) : Prop := (∀ t ∈ Ja.mozFields c, 9 ∉ t ∧ 10 ∉ t) ∧ lower c.domain = c.domain ∧ (∃ a r, c.domain = a :: r ∧ isSpace a = false ∧ a ≠ 35 ∧ a ≠ 36) ∧ ∀ i, c.expires = some i → i.natAbs ≤ 2 ^ 53
/-- **Saved and loaded**: the lines of `save` for the cookies `l` set the cookies `back c`, in their order, as far as the flags let them through. -/
def MozBack : Prop := ∀ (num : T → Option Int), num [] = none → (∀ i : Int, i.natAbs ≤ 2 ^ 53 → num (cs (toString i)) = some i) →
  ∀ (l : List Ja.Cy) now name d e, (∀ c ∈ l, Plain c) →
    mozLoad num now name d e ((linesOf (Ja.mozFile l)).map .line) = ([.now, .read, .read, .read, .read] ++ (l.flatMap fun c => .read :: if (back c).kept d e now then [.set (back c)] else []) ++ [.read], .done)

theorem line_says {num : T → Option Int} (h0 : num [] = none) (h1 : ∀ i : Int, i.natAbs ≤ 2 ^ 53 → num (cs (toString i)) = some i) {c : Ja.Cy} (h : Plain c) :
    ∃ l, Says num (Ja.mozLine c) l (.cookie (back c)) := by
  obtain ⟨p1, p2, ⟨a, r, p3, p4, p5, p6⟩, p7⟩ := h
  have hj : ∀ x : T, ∀ b : T, ∀ m : List T, m ≠ [] → joinT [9] ((x ++ b) :: m) = x ++ joinT [9] (b :: m) := fun x b m hm => by
    rw [Wo.joinW_cons _ _ _ hm, Wo.joinW_cons _ _ _ hm]; simp
  let F : List T := [c.domain, Ja.yes (decide (c.domain.head? = some 46)), c.path, Ja.yes c.secure, (match c.expires with | some i => cs (toString i) | none => []), (match c.value with | some _ => c.name | none => []), c.value.getD c.name]
  have hl : Ja.mozLine c = (if decide (cs "HTTPOnly" ∈ c.rest.map Prod.fst) then httpOnly else []) ++ joinT [9] F ++ [10] := by
    unfold Ja.mozLine Ja.mozFields
    rw [hj _ _ _ (by simp)]
    by_cases hh : cs "HTTPOnly" ∈ c.rest.map Prod.fst <;> simp only [hh, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] <;> rfl
  obtain ⟨z, hF⟩ : ∃ z, joinT [9] F = a :: z := by
    refine ⟨r ++ [9] ++ joinT [9] F.tail, ?_⟩
    show joinT [9] (c.domain :: F.tail) = _; rw [Wo.joinW_cons _ _ _ (by simp [F])]
    generalize F.tail = q; rw [p3]; simp
  have hf : ∀ t ∈ F, 9 ∉ t := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · intro h9; exact (p1 _ (List.mem_cons_self ..)).1 (List.mem_append_right _ h9)
    · exact (p1 t (List.mem_cons_of_mem _ ht)).1
  refine ⟨joinT [9] F, decide (cs "HTTPOnly" ∈ c.rest.map Prod.fst), ⟨[10], hl, fun hh => ?_, .inl rfl⟩, .inr ⟨?_, .inl ⟨back c, ⟨_, _, _, _, _, _, _, rfl, hf, ?_, if c.expires = some 0 then none else c.expires, ?_, ?_⟩, rfl⟩⟩⟩
  · rw [hl, hh]; rintro ⟨u, hu⟩
    rw [hF] at hu; exact p5 (by have := congrArg List.head? hu; simpa [httpOnly, cs, eq_comm] using this)
  · rw [hF]; rintro (q | ⟨x, y, b, q, q1, q2⟩)
    · have := q a (by simp); rw [p4] at this; cases this
    · cases x with
      | nil => simp only [List.nil_append, List.cons.injEq] at q; exact q2.elim (fun h => p5 (q.1.trans h)) fun h => p6 (q.1.trans h)
      | cons w x => simp only [List.cons_append, List.cons.injEq] at q; have := q1 w (by simp); rw [← q.1, p4] at this; cases this
  · by_cases hd : c.domain.head? = some 46 <;> simp only [hd, Ja.yes, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, iff_true, iff_false]
    decide
  · cases he : c.expires with
    | none => exact .inl ⟨.inl rfl, rfl⟩
    | some i =>
      have hi := h1 i (p7 i he)
      by_cases h : i = 0
      · subst h; exact .inl ⟨.inr (by decide), by simp⟩
      · refine .inr ⟨fun e => ?_, fun e => ?_, i, hi, by simp [h]⟩
        · dsimp only at e; rw [e, h0] at hi; cases hi
        · dsimp only at e; rw [e] at hi
          have := h1 0 (by decide); rw [show cs (toString (0 : Int)) = cs "0" by decide, hi] at this; exact h (Option.some.inj this)
  · have hs : decide (Ja.yes c.secure = cs "TRUE") = c.secure := by cases c.secure <;> decide
    unfold back
    rw [hs, p2]
    congr 1
    · cases hv : c.value <;> by_cases hn : c.name = [] <;> simp [hn]
    · cases hv : c.value <;> by_cases hn : c.name = [] <;> simp [hn]
    · by_cases hh : cs "HTTPOnly" ∈ c.rest.map Prod.fst <;> simp [hh]
theorem line_step {num : T → Option Int} (h0 : num [] = none) (h1 : ∀ i : Int, i.natAbs ≤ 2 ^ 53 → num (cs (toString i)) = some i) {c : Ja.Cy} (h : Plain c) :
    ∃ l, mozStep num (Ja.mozLine c) = (l, .cookie (back c)) := by
  obtain ⟨l, h⟩ := line_says h0 h1 h
  exact ⟨l, (Prod.eta (mozStep num (Ja.mozLine c))).symm.trans (says_one (step_says num _) h)⟩
def heads : List T := [cs "# Netscape HTTP Cookie File", cs "# http://curl.haxx.se/rfc/cookie_spec.html", cs "# This is a generated file!  Do not edit.", []]
set_option maxRecDepth 4000 in
theorem heads_flat : heads.flatMap (· ++ [10]) = Ja.mozHead := by decide
theorem heads_free : ∀ t ∈ heads, 10 ∉ t := by decide
theorem file_lines (l : List Ja.Cy) (h : ∀ c ∈ l, Plain c) : linesOf (Ja.mozFile l) = heads.map (· ++ [10]) ++ l.map Ja.mozLine := by
  have e : Ja.mozFile l = (heads ++ l.map fun c => joinT [9] (Ja.mozFields c)).flatMap (· ++ [10]) := by
    rw [List.flatMap_append, List.flatMap_map]
    unfold Ja.mozFile; rw [heads_flat]; rfl
  rw [e, linesOf_lines]
  · rw [List.map_append, List.map_map]; rfl
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact heads_free t ht
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      exact Ja.not_mem_join 10 9 (by decide) _ fun t ht => ((h c hc).1 t ht).2
theorem loop_back {num : T → Option Int} (h0 : num [] = none) (h1 : ∀ i : Int, i.natAbs ≤ 2 ^ 53 → num (cs (toString i)) = some i) (msg : T → T) (keep : Kk → List Ev) :
    ∀ (l : List Ja.Cy) (o : Option T), (∀ c ∈ l, Plain c) → loop (mozStep num) msg keep ((l.map Ja.mozLine).map .line) o = ((l.flatMap fun c => .read :: keep (back c)) ++ [.read], .done) := by
  intro l
  induction l with
  | nil => intro o _; rfl
  | cons c l ih =>
    intro o h
    obtain ⟨x, hx⟩ := line_step h0 h1 (h c (by simp))
    have hne : Ja.mozLine c ≠ [] := by unfold Ja.mozLine; simp
    simp only [List.map_cons, loop, if_neg hne, hx, ih (some x) (fun c hc => h c (List.mem_cons_of_mem _ hc)), List.flatMap_cons, List.cons_append, List.append_assoc]
theorem mozBack_proven : MozBack := by
  intro num h0 h1 l now name d e h
  rw [file_lines l h, List.map_append]
  have k1 : ∀ num, mozStep num (cs "# http://curl.haxx.se/rfc/cookie_spec.html" ++ [10]) = (cs "# http://curl.haxx.se/rfc/cookie_spec.html", .skip) := fun num => by
    unfold mozStep; rw [show httpOnly.isPrefixOf (cs "# http://curl.haxx.se/rfc/cookie_spec.html" ++ [10]) = false by decide]
    dsimp only [Bool.false_eq_true, if_false]
    rw [if_pos (by decide +kernel)]; simp only [Prod.mk.injEq, and_true]; decide
  have k2 : ∀ num, mozStep num (cs "# This is a generated file!  Do not edit." ++ [10]) = (cs "# This is a generated file!  Do not edit.", .skip) := fun num => by
    unfold mozStep; rw [show httpOnly.isPrefixOf (cs "# This is a generated file!  Do not edit." ++ [10]) = false by decide]
    dsimp only [Bool.false_eq_true, if_false]
    rw [if_pos (by decide +kernel)]; simp only [Prod.mk.injEq, and_true]; decide
  have k3 : ∀ num, mozStep num ([] ++ [10]) = ([], .skip) := fun num => by
    unfold mozStep; rw [show httpOnly.isPrefixOf ([] ++ [10]) = false by decide]
    dsimp only [Bool.false_eq_true, if_false]
    rw [if_pos (by decide +kernel)]; simp only [Prod.mk.injEq, and_true]; decide
  have m : magic (cs "# Netscape HTTP Cookie File" ++ [10]) = true := by decide
  unfold mozLoad heads
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons, m, Bool.true_eq_false, if_false]
  simp only [loop, k1, k2]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), show ([10] : T) = [] ++ [10] from rfl, k3]
  simp only [loop_back h0 h1 _ _ l _ h]
  simp only [sets, List.cons_append, List.nil_append, List.append_assoc]

/-- The entry -/
def MozLoadValues : Prop := MozIs mozLoad ∧ (∀ f, MozIs f → f = mozLoad) ∧ MozBack
theorem mozLoadValues_proven : MozLoadValues := ⟨mozLoad_is, fun _ => moz_unique, mozBack_proven⟩

/-! ## Wrong functions -/

/-- Small numbers as texts -/
def num0 (t : T) : Option Int := match t with | [c] => if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else none | _ => none
def headL : Rd := .line (cs "# HTTP Cookie File\n")
def withStep (g : T × Out → T × Out) (pre : T → T := id) : LoadF := fun num now name d e rs => match rs with
  | .line t :: r => if magic t = false then mozLoad num now name d e rs else let x := loop (fun t => g (mozStep num (pre t))) (mozMsg name) (sets d e now) r none; (.now :: .read :: x.1, x.2)
  | _ => mozLoad num now name d e rs
def onC (g : Kk → Kk) : T × Out → T × Out | (l, .cookie c) => (l, .cookie (g c)) | x => x
/-- An empty name stays; HttpOnly lines are comments; blanks at the ends of a line are taken off, with the last empty field; a session cookie is not marked; one bad line is passed over; expired cookies are always set; the cookies of a bad file are lost; HttpOnly is not noted -/
def wName : LoadF := withStep (onC fun c => if c.value = none then { c with name := [], value := some c.name } else c)
def wOnly : LoadF := withStep id fun t => if httpOnly.isPrefixOf t then [35] else t
def wStrip : LoadF := withStep id strip
def wDiscard : LoadF := withStep (onC fun c => { c with discard := .num 0 })
def wBad : LoadF := withStep fun x => if x.2 = .bad then (x.1, .skip) else x
def wOld : LoadF := fun num now name d _ rs => mozLoad num now name d true rs
def wLost : LoadF := fun num now name d e rs => let x := mozLoad num now name d e rs; if x.2 = .done then x else (x.1.filter fun v => match v with | .set _ => false | _ => true, x.2)
def wRest : LoadF := withStep (onC fun c => { c with rest := [] })
theorem wrong_of {f : LoadF} (d e : Bool) (l : List String) (h : f num0 5 (cs "f") d e (headL :: l.map fun s => .line (cs s)) ≠ mozLoad num0 5 (cs "f") d e (headL :: l.map fun s => .line (cs s))) : ¬MozIs f :=
  fun hf => h (by rw [moz_unique hf])
def MozLoadWrong : Prop := ¬MozIs wName ∧ ¬MozIs wOnly ∧ ¬MozIs wStrip ∧ ¬MozIs wDiscard ∧ ¬MozIs wBad ∧ ¬MozIs wOld ∧ ¬MozIs wLost ∧ ¬MozIs wRest
set_option maxRecDepth 4000 in
theorem mozLoadWrong_proven : MozLoadWrong :=
  ⟨wrong_of true true ["a\tFALSE\t/\tFALSE\t\t\tx\n"] (by decide +kernel), wrong_of true true ["#HttpOnly_a\tFALSE\t/\tFALSE\t\tn\tx\n"] (by decide +kernel), wrong_of true true ["a\tFALSE\t/\tFALSE\t\tn\t\n"] (by decide +kernel),
   wrong_of false true ["a\tFALSE\t/\tFALSE\t0\tn\tx\n"] (by decide +kernel), wrong_of true true ["a\n"] (by decide +kernel), wrong_of true false ["a\tFALSE\t/\tFALSE\t5\tn\tx\n"] (by decide +kernel),
   wrong_of true true ["a\tFALSE\t/\tFALSE\t\tn\tx\n", "a\n"] (by decide +kernel), wrong_of true true ["#HttpOnly_a\tFALSE\t/\tFALSE\t\tn\tx\n"] (by decide +kernel)⟩
end PyLean.CoreLibs.ValMod.Jl
