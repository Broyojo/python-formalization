import PyLean.CoreLibs.ValMod.JarLoad

/-! # `LWPCookieJar._really_load` on the actual lines of a file (`Lib/http/cookiejar.py:1919-1993`) -/

namespace PyLean.CoreLibs.ValMod.Jl.Lwp

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt (Val startsDot)
open PyLean.CoreLibs.ValMod.Uq (dget dset dget_dset keys_dset)
open Wo (Reads bunch isTok joinText)
open Ja (Ps)

/-! ## The body -/

def bools : List T := [cs "port_spec", cs "path_spec", cs "domain_dot", cs "secure", cs "discard"]
def vals : List T := [cs "version", cs "port", cs "path", cs "domain", cs "expires", cs "comment", cs "commenturl"]
/-- What the body asks outside: `iso2time(t)`, made an int by `Cookie`, `none` for an exception; `int(t)`, `none` for a ValueError -/
structure Wl where
  iso : T → Option (Option Int)
  toInt : T → Option Int
/-- The pairs of `split_header_words([t])`, by its own body -/
def words (t : T) : List Ps := (Ja.pairsO (Ja.splitF (t.length + 2) (.lst [.str t]))).getD []
def valOf : Option T → Val | some t => .text t | none => .missing
/-- One pair (`:1947-1962`) on the dicts `standard` and `rest` -/
def pair (s : List (T × Val) × List (T × Val)) (p : T × Option T) : List (T × Val) × List (T × Val) :=
  let lc := lower p.1
  let k := if vals.contains lc || bools.contains lc then lc else p.1
  if bools.contains k then (dset s.1 k (match p.2 with | none => .yes | some t => .text t), s.2)
  else if vals.contains k then (dset s.1 k (valOf p.2), s.2)
  else (s.1, dset s.2 k (valOf p.2))
/-- The cookie of one list of pairs (`:1941-1984`) with the constructor (`:763-803`); `none` for any exception -/
def cookie (w : Wl) : Ps → Option Kk
  | [] => none
  | (name, value) :: ps =>
    let s := ps.foldl pair (bools.map fun k => (k, .num 0), [])
    let h (k : String) : Val := (dget s.1 (cs k)).getD .missing
    match (match h "expires" with | .text t => w.iso t | _ => some none) with
    | none => none
    | some ex => match h "domain" with
      | .text d => match (match h "version" with | .text t => (w.toInt t).map some | _ => some none) with
        | none => none
        | some ver =>
          if h "port" = .missing ∧ h "port_spec" = .yes then none
          else some ⟨ver, name, value, h "port", h "port_spec", lower d, startsDot d, h "domain_dot", h "path", h "path_spec", h "secure", ex, if ex = none then .yes else h "discard", h "comment", h "commenturl", s.2⟩
      | _ => none
/-- The cookies before the first exception, and whether there is one -/
def row (w : Wl) : List Ps → List Kk × Bool
  | [] => ([], false)
  | p :: r => match cookie w p with
    | none => ([], true)
    | some c => let x := row w r; (c :: x.1, x.2)
def header : T := cs "Set-Cookie3:"
def step (w : Wl) (t : T) : T × List Kk × Bool :=
  if header.isPrefixOf t = false then (t, [], false) else let l := strip (t.drop header.length); (l, row w (words l))
def msg (name line : T) : T := cs "invalid Set-Cookie3 format file " ++ repr name ++ cs ": " ++ repr line
def loop (stp : T → T × List Kk × Bool) (name : T) (keep : Kk → List Ev) : List Rd → Option T → Run
  | [], _ => ([.read], .done)
  | .os k :: _, _ => ([.read], .os k)
  | .other _ :: _, l => ([.read, .warn], match l with | none => .unbound | some l => .load (msg name l))
  | .line t :: r, _ =>
    if t = [] then ([.read], .done)
    else match stp t with
      | (l, c, true) => (.read :: c.flatMap keep ++ [.warn], .load (msg name l))
      | (l, c, false) => let x := loop stp name keep r (some l); (.read :: c.flatMap keep ++ x.1, x.2)
/-- `magic_re.search(t)`: `^\\#LWP-Cookies-(\\d+\\.\\d+)` with the digits of ASCII -/
def magic (t : T) : Bool :=
  let u := t.drop (cs "#LWP-Cookies-").length
  (cs "#LWP-Cookies-").isPrefixOf t && !(u.takeWhile digit).isEmpty && match u.dropWhile digit with | 46 :: c :: _ => digit c | _ => false
abbrev LoadF := Wl → Int → T → Bool → Bool → List Rd → Run
/-- **`LWPCookieJar._really_load(f, filename, ignore_discard, ignore_expires)`** (`:1919-1993`) -/
def load : LoadF := fun w now name d e rs =>
  match rs.headD (.line []) with
  | .os k => ([.read], .os k)
  | .other k => ([.read], .other k)
  | .line t =>
    if magic t = false then ([.read], .load (repr name ++ cs " does not look like a Set-Cookie3 (LWP) format file"))
    else let x := loop (step w) name (sets d e now) rs.tail none; (.read :: .now :: x.1, x.2)

/-! ## The specification -/

/-- The last pair with this name, in any case of letters -/
def last (ps : Ps) (k : T) : Option (Option T) := (ps.reverse.find? fun p => lower p.1 == k).map Prod.snd
def attr (ps : Ps) (k : String) : Val := match last ps (cs k) with | none => .missing | some v => valOf v
/-- A flag: False if it is not there, True if it has no value, else its text -/
def flagOf (ps : Ps) (k : String) : Val := match last ps (cs k) with | none => .num 0 | some none => .yes | some (some t) => .text t
def isKnown (k : T) : Prop := lower k ∈ vals ∨ lower k ∈ bools
instance (k : T) : Decidable (isKnown k) := by unfold isKnown; infer_instance
/-- The names, each at its first place -/
def firsts (l : List T) : List T := l.foldl (fun r k => if k ∈ r then r else r ++ [k]) []
/-- The other attributes: their names as they are written, in the order of their first places, each with its last value -/
def RestIs (ps : Ps) (rest : List (T × Val)) : Prop :=
  rest.map Prod.fst = firsts ((ps.map Prod.fst).filter fun k => ¬isKnown k) ∧ ∀ k, ¬isKnown k → dget rest k = ((ps.reverse.find? fun p => p.1 == k).map Prod.snd).map valOf
/-- **The cookie of a list of pairs**: the first is its name and value, the others are its attributes. It ends at the time that iso2time gives for `expires`; without one it ends with the session, whatever `discard` says. It needs a domain; a version has to be a number; a port that is said to be given has to be there. -/
def Gives (w : Wl) (l : Ps) (c : Kk) : Prop := ∃ name value ps d ex ver rest, l = (name, value) :: ps ∧ attr ps "domain" = .text d ∧
  (match attr ps "expires" with | .text t => w.iso t = some ex | _ => ex = none) ∧ (match attr ps "version" with | .text t => ∃ n, w.toInt t = some n ∧ ver = some n | _ => ver = none) ∧
  ¬(attr ps "port" = .missing ∧ flagOf ps "port_spec" = .yes) ∧ RestIs ps rest ∧
  c = { version := ver, name := name, value := value, port := attr ps "port", portSpecified := flagOf ps "port_spec", domain := lower d, domainSpecified := decide (d.head? = some 46), domainInitialDot := flagOf ps "domain_dot",
        path := attr ps "path", pathSpecified := flagOf ps "path_spec", secure := flagOf ps "secure", expires := ex, discard := if ex = none then .yes else flagOf ps "discard",
        comment := attr ps "comment", commentUrl := attr ps "commenturl", rest := rest }
inductive Row (w : Wl) : List Ps → List Kk → Bool → Prop
  | nil : Row w [] [] false
  | cons {p r c l b} (h : Gives w p c) (h1 : Row w r l b) : Row w (p :: r) (c :: l) b
  | stop {p r} (h : ¬∃ c, Gives w p c) : Row w (p :: r) [] true
/-- What a line says: nothing without `Set-Cookie3:` at its start; else the pairs of its header words, by the grammar of values-cookiejar-words -/
def Says (w : Wl) (t l : T) (c : List Kk) (b : Bool) : Prop :=
  (¬header <+: t ∧ l = t ∧ c = [] ∧ b = false) ∨ ∃ u is, t = header ++ u ∧ l = strip u ∧ Reads l is ∧ Row w (bunch is []) c b

theorem names_std : ∀ k ∈ vals ++ bools, k ∈ vals ↔ k ∉ bools := by decide
/-- The dicts after the pairs `ps` -/
structure Inv (ps : Ps) (s : List (T × Val) × List (T × Val)) : Prop where
  b : ∀ k ∈ bools, dget s.1 k = some (match last ps k with | none => .num 0 | some none => .yes | some (some t) => .text t)
  v : ∀ k ∈ vals, dget s.1 k = (last ps k).map valOf
  n : s.2.map Prod.fst = firsts ((ps.map Prod.fst).filter fun k => ¬isKnown k)
  r : ∀ k, ¬isKnown k → dget s.2 k = ((ps.reverse.find? fun p => p.1 == k).map Prod.snd).map valOf
theorem last_snoc (ps : Ps) (p : T × Option T) (k : T) : last (ps ++ [p]) k = if lower p.1 = k then some p.2 else last ps k := by
  unfold last; rw [List.reverse_append]
  by_cases h : lower p.1 = k <;> simp [List.find?, h]
theorem firsts_snoc (l : List T) (k : T) : firsts (l ++ [k]) = if k ∈ firsts l then firsts l else firsts l ++ [k] := by unfold firsts; rw [List.foldl_append]; rfl
theorem inv_step {ps : Ps} {s} (h : Inv ps s) (p : T × Option T) : Inv (ps ++ [p]) (pair s p) := by
  obtain ⟨hb, hv, hn, hr⟩ := h
  have hk : (vals.contains (lower p.1) || bools.contains (lower p.1)) = decide (isKnown p.1) := by
    unfold isKnown; rw [Bool.eq_iff_iff]; simp
  unfold pair
  simp only [hk]
  by_cases h : isKnown p.1
  · have nr : s.2.map Prod.fst = firsts (((ps ++ [p]).map Prod.fst).filter fun k => ¬isKnown k) ∧ ∀ k, ¬isKnown k → dget s.2 k = (((ps ++ [p]).reverse.find? fun p => p.1 == k).map Prod.snd).map valOf := by
      refine ⟨by rw [hn]; simp [h], fun k hk => ?_⟩
      rw [hr k hk, List.reverse_append]
      have : ¬p.1 = k := fun e => hk (e ▸ h)
      simp [List.find?, this]
    simp only [h, decide_true, if_true]
    by_cases c1 : lower p.1 ∈ bools
    · rw [if_pos (by simpa using c1)]
      refine ⟨fun k hk => ?_, fun k hk => ?_, nr.1, nr.2⟩ <;> rw [last_snoc] <;> dsimp only <;> rw [dget_dset]
      · by_cases e : lower p.1 = k
        · rw [if_pos e, if_pos e]; cases p.2 <;> rfl
        · rw [if_neg e, if_neg e, hb k hk]
      · have e : lower p.1 ≠ k := fun e => (names_std k (List.mem_append_left _ hk)).1 hk (e ▸ c1)
        rw [if_neg e, if_neg e, hv k hk]
    · have c2 : lower p.1 ∈ vals := h.resolve_right c1
      rw [if_neg (by simpa using c1), if_pos (by simpa using c2)]
      refine ⟨fun k hk => ?_, fun k hk => ?_, nr.1, nr.2⟩ <;> rw [last_snoc] <;> dsimp only <;> rw [dget_dset]
      · have e : lower p.1 ≠ k := fun e => c1 (e ▸ hk)
        rw [if_neg e, if_neg e, hb k hk]
      · by_cases e : lower p.1 = k
        · rw [if_pos e, if_pos e]; rfl
        · rw [if_neg e, if_neg e, hv k hk]
  · have hl : ∀ k, k ∈ bools ∨ k ∈ vals → lower p.1 ≠ k := fun k hk e => h (by unfold isKnown; rw [e]; exact hk.symm)
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    -- a name that is known only in lower case is itself no name of the lists
    have low_id : ∀ k ∈ bools ++ vals, lower k = k := by decide +kernel
    have c1 : p.1 ∉ bools := fun c => h (.inr (by rw [low_id _ (List.mem_append_left _ c)]; exact c))
    have c2 : p.1 ∉ vals := fun c => h (.inl (by rw [low_id _ (List.mem_append_right _ c)]; exact c))
    rw [if_neg (by simpa using c1), if_neg (by simpa using c2)]
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
    · rw [last_snoc, if_neg (hl k (.inl hk)), hb k hk]
    · rw [last_snoc, if_neg (hl k (.inr hk)), hv k hk]
    · dsimp only
      rw [keys_dset, List.map_append, List.filter_append, hn]
      have : List.filter (fun k => decide ¬isKnown k) (List.map Prod.fst [p]) = [p.1] := by simp [h]
      rw [this, firsts_snoc]
      split <;> rename_i q <;> simp only [q, if_true, if_false]
    · dsimp only
      rw [dget_dset, hr k hk, List.reverse_append]
      by_cases e : p.1 = k <;> simp [List.find?, e]
theorem inv_all (ps : Ps) : Inv ps (ps.foldl pair (bools.map fun k => (k, .num 0), [])) := by
  have key : ∀ (post pre : Ps) s, Inv pre s → Inv (pre ++ post) (post.foldl pair s) := by
    intro post
    induction post with
    | nil => intro pre s h; simpa using h
    | cons p r ih => intro pre s h; have := ih (pre ++ [p]) _ (inv_step h p); simpa using this
  have := key ps [] _ (⟨by decide, by decide, rfl, fun k _ => rfl⟩ : Inv [] (bools.map fun k => (k, .num 0), []))
  simpa using this
theorem dict_ext {a b : List (T × Val)} (h : a.map Prod.fst = b.map Prod.fst) (hn : (a.map Prod.fst).Nodup) (hd : ∀ k ∈ a.map Prod.fst, dget a k = dget b k) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons p a ih => cases b with
    | nil => cases h
    | cons q b =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.nodup_cons] at hn
      have h1 := hd p.1 (by simp)
      simp only [dget, if_true, h.1] at h1
      have : p = q := Prod.ext h.1 (Option.some.inj h1)
      subst this
      congr 1
      refine ih h.2 hn.2 fun k hk => ?_
      have := hd k (by simp only [List.map_cons, List.mem_cons]; exact .inr hk)
      have hne : p.1 ≠ k := fun e => hn.1 (e ▸ hk)
      simpa [dget, hne] using this
theorem firsts_nodup (l : List T) : (firsts l).Nodup ∧ ∀ k ∈ firsts l, k ∈ l := by
  have key : ∀ (m r : List T), r.Nodup → (m.foldl (fun r k => if k ∈ r then r else r ++ [k]) r).Nodup ∧ ∀ k ∈ m.foldl (fun r k => if k ∈ r then r else r ++ [k]) r, k ∈ r ∨ k ∈ m := by
    intro m
    induction m with
    | nil => intro r h; exact ⟨h, fun k hk => .inl hk⟩
    | cons a m ih =>
      intro r h
      by_cases ha : a ∈ r
      · simp only [List.foldl_cons, if_pos ha]; exact ⟨(ih r h).1, fun k hk => ((ih r h).2 k hk).imp id (List.mem_cons_of_mem _)⟩
      · have h' : (r ++ [a]).Nodup := by rw [List.nodup_append]; exact ⟨h, by simp, fun x hx y hy => by simp at hy; subst hy; exact fun e => ha (e ▸ hx)⟩
        simp only [List.foldl_cons, if_neg ha]
        refine ⟨(ih _ h').1, fun k hk => ?_⟩
        rcases (ih _ h').2 k hk with h1 | h1
        · rcases List.mem_append.1 h1 with h1 | h1
          · exact .inl h1
          · simp at h1; subst h1; exact .inr (by simp)
        · exact .inr (List.mem_cons_of_mem _ h1)
  exact ⟨(key l [] (by simp)).1, fun k hk => ((key l [] (by simp)).2 k hk).resolve_left (by simp)⟩
theorem rest_one {ps : Ps} {a b : List (T × Val)} (h : RestIs ps a) (h' : RestIs ps b) : a = b := by
  refine dict_ext (h.1.trans h'.1.symm) (h.1 ▸ (firsts_nodup _).1) fun k hk => ?_
  rw [h.1] at hk
  have := (firsts_nodup _).2 k hk
  rw [List.mem_filter] at this
  have hk' : ¬isKnown k := by simpa using this.2
  rw [h.2 k hk', h'.2 k hk']
theorem gives_one {w : Wl} {l : Ps} {c c' : Kk} (h : Gives w l c) (h' : Gives w l c') : c = c' := by
  obtain ⟨n, v, ps, d, ex, ver, rest, rfl, h1, h2, h3, h4, h5, rfl⟩ := h
  obtain ⟨n', v', ps', d', ex', ver', rest', h0, h1', h2', h3', h4', h5', rfl⟩ := h'
  simp only [List.cons.injEq, Prod.mk.injEq] at h0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
  rw [h1] at h1'; cases h1'
  cases rest_one h5 h5'
  have e1 : ex = ex' := by
    split at h2
    · rename_i t ht; rw [ht] at h2'; dsimp only at h2'; rw [h2] at h2'; exact Option.some.inj h2'
    · rename_i ht; subst h2; split at h2'
      · rename_i t ht'; exact absurd ht' (ht t)
      · exact h2'.symm
  have e2 : ver = ver' := by
    split at h3
    · rename_i t ht; rw [ht] at h3'; obtain ⟨a, a1, rfl⟩ := h3; obtain ⟨b, b1, rfl⟩ := h3'; rw [a1] at b1; cases b1; rfl
    · rename_i ht; subst h3; split at h3'
      · rename_i t ht'; exact absurd ht' (ht t)
      · exact h3'.symm
  subst e1 e2; rfl
theorem cookie_gives (w : Wl) (l : Ps) : (∀ c, cookie w l = some c → Gives w l c) ∧ (cookie w l = none → ¬∃ c, Gives w l c) := by
  cases l with
  | nil => exact ⟨fun c h => (by cases h), fun _ ⟨c, _, _, _, _, _, _, _, h, _⟩ => (by cases h)⟩
  | cons p ps =>
    obtain ⟨name, value⟩ := p
    have hi := inv_all ps
    unfold cookie
    dsimp only
    generalize hs : ps.foldl pair (bools.map fun k => (k, .num 0), []) = s at hi
    have ha : ∀ k : String, cs k ∈ vals → (dget s.1 (cs k)).getD .missing = attr ps k := fun k hk => by
      rw [hi.v _ hk]; unfold attr; cases last ps (cs k) <;> rfl
    have hf : ∀ k : String, cs k ∈ bools → (dget s.1 (cs k)).getD .missing = flagOf ps k := fun k hk => by
      rw [hi.b _ hk]; unfold flagOf; rfl
    simp only [ha "expires" (by decide), ha "domain" (by decide), ha "version" (by decide), ha "port" (by decide), ha "path" (by decide), ha "comment" (by decide), ha "commenturl" (by decide),
      hf "port_spec" (by decide), hf "domain_dot" (by decide), hf "path_spec" (by decide), hf "secure" (by decide), hf "discard" (by decide)]
    have hrest : RestIs ps s.2 := ⟨hi.n, hi.r⟩
    generalize hE : (match attr ps "expires" with | .text t => w.iso t | _ => some none) = E
    cases E with
    | none =>
      refine ⟨fun c h => (by cases h), fun _ => ?_⟩
      rintro ⟨c, n', v', ps', d, ex, ver, rest, h0, h1, h2, _⟩
      cases h0
      split at h2
      · rename_i t ht; rw [ht] at hE; dsimp only at hE; rw [h2] at hE; cases hE
      · rename_i ht; split at hE
        · rename_i t ht'; exact ht t ht'
        · cases hE
    | some ex =>
      have hE' : (match attr ps "expires" with | .text t => w.iso t = some ex | _ => ex = none) := by
        split at hE
        · exact hE
        · exact (Option.some.inj hE).symm
      dsimp only
      cases hd : attr ps "domain" with
      | text d =>
        dsimp only
        generalize hV : (match attr ps "version" with | .text t => (w.toInt t).map some | _ => some none) = V'
        cases V' with
        | none =>
          refine ⟨fun c h => (by cases h), fun _ => ?_⟩
          rintro ⟨c, n', v', ps', d, ex, ver, rest, h0, h1, h2, h3, _⟩
          cases h0
          split at h3
          · rename_i t ht; rw [ht] at hV; obtain ⟨n, h3, _⟩ := h3; dsimp only at hV; rw [h3] at hV; cases hV
          · rename_i ht; split at hV
            · rename_i t ht'; exact ht t ht'
            · cases hV
        | some ver =>
          have hV' : (match attr ps "version" with | .text t => ∃ n, w.toInt t = some n ∧ ver = some n | _ => ver = none) := by
            split at hV
            · rename_i t ht; generalize hn : w.toInt t = o at hV ⊢; cases o with
              | none => cases hV
              | some n => exact ⟨n, rfl, (Option.some.inj hV).symm⟩
            · exact (Option.some.inj hV).symm
          dsimp only
          by_cases hp : attr ps "port" = .missing ∧ flagOf ps "port_spec" = .yes
          · rw [if_pos hp]
            refine ⟨fun c h => (by cases h), fun _ => ?_⟩
            rintro ⟨c, n', v', ps', d, ex, ver, rest, h0, h1, h2, h3, h4, _⟩
            cases h0; exact h4 hp
          · rw [if_neg hp]
            refine ⟨fun c h => ?_, fun h => (by cases h)⟩
            refine ⟨name, value, ps, d, ex, ver, s.2, rfl, hd, hE', hV', hp, hrest, ?_⟩
            rw [← Option.some.inj h, dot_iff]
      | _ =>
        refine ⟨fun c h => (by cases h), fun _ => ?_⟩
        rintro ⟨c, n', v', ps', d, ex, ver, rest, h0, h1, _⟩
        cases h0; rw [hd] at h1; cases h1
theorem row_is (w : Wl) : ∀ l, Row w l (row w l).1 (row w l).2
  | [] => .nil
  | p :: r => by
    have h := cookie_gives w p
    unfold row
    cases hc : cookie w p with
    | none => exact .stop (h.2 hc)
    | some c => exact .cons (h.1 c hc) (row_is w r)
theorem row_one {w : Wl} {l : List Ps} {a a' : List Kk} {b b' : Bool} (h : Row w l a b) (h' : Row w l a' b') : (a, b) = (a', b') := by
  induction h generalizing a' b' with
  | nil => cases h'; rfl
  | cons h h1 ih => cases h' with
    | cons q q1 => cases gives_one h q; cases ih q1; rfl
    | stop q => exact absurd ⟨_, h⟩ q
  | stop h => cases h' with
    | cons q _ => exact absurd ⟨_, q⟩ h
    | stop _ => rfl
theorem words_is {t : T} {is : List Wo.Item} (h : Reads t is) : words t = bunch is [] := by
  unfold words
  have := Ja.split_law [(t, is)] (by simpa using h) (t.length + 2) (by simp) (by simp)
  rw [show ([(t, is)] : List (T × List Wo.Item)).map (.str ·.1) = [V.str t] from rfl] at this
  rw [this, Ja.pairs_lV]; simp
theorem step_says (w : Wl) (t : T) : Says w t (step w t).1 (step w t).2.1 (step w t).2.2 := by
  unfold step
  by_cases h : header.isPrefixOf t = false
  · rw [if_pos h]; exact .inl ⟨(fun hp => by rw [List.isPrefixOf_iff_prefix.2 hp] at h; cases h), rfl, rfl, rfl⟩
  · rw [if_neg h]
    obtain ⟨u, hu⟩ : header <+: t := List.isPrefixOf_iff_prefix.1 (by simpa using h)
    subst hu
    obtain ⟨is, hr⟩ := Wo.reads_ex _ (strip u) (Nat.lt_succ_self _)
    refine .inr ⟨u, is, rfl, by simp, by simpa using hr, ?_⟩
    dsimp only; rw [List.drop_left, words_is hr]; exact row_is w _
theorem says_one {w : Wl} {t l l' : T} {c c' : List Kk} {b b' : Bool} (h : Says w t l c b) (h' : Says w t l' c' b') : (l, c, b) = (l', c', b') := by
  rcases h with ⟨h, rfl, rfl, rfl⟩ | ⟨u, is, rfl, rfl, h1, h2⟩ <;> rcases h' with ⟨h', rfl, rfl, rfl⟩ | ⟨u', is', h0, rfl, h1', h2'⟩
  · rfl
  · exact absurd ⟨_, h0.symm⟩ h
  · exact absurd ⟨_, rfl⟩ h'
  · have := List.append_cancel_left h0; subst this
    cases Wo.reads_one h1 h1'
    cases row_one h2 h2'; rfl

/-- The lines after the first: each is read, and its cookies that the two flags let through are set, those before a fault too, before the next is read; the load ends with the file or at the first fault. -/
inductive Loads (w : Wl) (name : T) (keep : Kk → Bool) : Option T → List Rd → Run → Prop
  | eof {l} : Loads w name keep l [] ([.read], .done)
  | empty {l r} : Loads w name keep l (.line [] :: r) ([.read], .done)
  | os {l k r} : Loads w name keep l (.os k :: r) ([.read], .os k)
  | unbound {k r} : Loads w name keep none (.other k :: r) ([.read, .warn], .unbound)
  | other {l k r} : Loads w name keep (some l) (.other k :: r) ([.read, .warn], .load (msg name l))
  | bad {l t l' c r} (h0 : t ≠ []) (h : Says w t l' c true) : Loads w name keep l (.line t :: r) (.read :: (c.filter keep).map .set ++ [.warn], .load (msg name l'))
  | line {l t l' c r v e} (h0 : t ≠ []) (h : Says w t l' c false) (h1 : Loads w name keep (some l') r (v, e)) : Loads w name keep l (.line t :: r) (.read :: (c.filter keep).map .set ++ v, e)
theorem flat_keep (keep : Kk → Bool) (c : List Kk) : c.flatMap (fun c => if keep c = true then [Ev.set c] else []) = (c.filter keep).map .set := by
  induction c with
  | nil => rfl
  | cons a c ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp
theorem loop_loads (w : Wl) (name : T) (keep : Kk → Bool) : ∀ (rs : List Rd) (l : Option T), Loads w name keep l rs (loop (step w) name (fun c => if keep c then [.set c] else []) rs l) := by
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
      have hs := step_says w t
      rcases hq : step w t with ⟨l', c, _ | _⟩ <;> rw [hq] at hs <;> dsimp only <;> rw [flat_keep]
      · exact .line h hs (ih _)
      · exact .bad h hs
theorem loads_one {w : Wl} {name : T} {keep : Kk → Bool} {rs : List Rd} {l : Option T} {x y : Run} (h : Loads w name keep l rs x) (h' : Loads w name keep l rs y) : x = y := by
  induction h generalizing y with
  | eof => cases h'; rfl
  | empty => cases h' <;> first | rfl | contradiction
  | os => cases h'; rfl
  | unbound => cases h'; rfl
  | other => cases h'; rfl
  | bad h0 h => cases h' with
    | empty => contradiction
    | bad _ q => cases says_one h q; rfl
    | line _ q _ => cases says_one h q
  | line h0 h h1 ih => cases h' with
    | empty => contradiction
    | bad _ q => cases says_one h q
    | line _ q q1 => cases says_one h q; cases ih q1; rfl

/-- The head of a file: `#LWP-Cookies-`, digits, a dot and a digit -/
def Head (t : T) : Prop := ∃ a c u, t = cs "#LWP-Cookies-" ++ a ++ 46 :: c :: u ∧ a ≠ [] ∧ (∀ x ∈ a, digit x = true) ∧ digit c = true
theorem magic_iff (t : T) : magic t = true ↔ Head t := by
  unfold magic
  simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨u, rfl⟩, h1⟩, h2⟩
    rw [List.drop_left] at h1 h2
    split at h2
    · rename_i c r hr
      exact ⟨u.takeWhile digit, c, r, by rw [List.append_assoc, ← hr, List.takeWhile_append_dropWhile], h1, fun x hx => take_mem hx, h2⟩
    · cases h2
  · rintro ⟨a, c, u, rfl, h1, h2, h3⟩
    rw [List.append_assoc, List.drop_left]
    have := Wo.dropW_split digit a (46 :: c :: u) h2 (fun x hx => by simp at hx; subst hx; decide)
    rw [this.1, this.2]
    exact ⟨⟨⟨_, rfl⟩, h1⟩, h3⟩
/-- **The load of an LWP file.** The first line is read; its exception goes out; without a head LoadError; else the time is asked, and the other lines are as `Loads` and `Says` tell. -/
def LwpIs (f : LoadF) : Prop := ∀ w now name d e rs,
  (∀ k r, rs = .os k :: r → f w now name d e rs = ([.read], .os k)) ∧ (∀ k r, rs = .other k :: r → f w now name d e rs = ([.read], .other k)) ∧
  ∀ t r, (rs = .line t :: r ∨ rs = [] ∧ t = [] ∧ r = []) →
    (¬Head t → f w now name d e rs = ([.read], .load (repr name ++ cs " does not look like a Set-Cookie3 (LWP) format file"))) ∧
    (Head t → ∃ v x, Loads w name (Kk.kept d e now) none r (v, x) ∧ f w now name d e rs = (.read :: .now :: v, x))
theorem load_is : LwpIs load := by
  intro w now name d e rs
  refine ⟨fun k r h => by subst h; rfl, fun k r h => by subst h; rfl, fun t r h => ?_⟩
  have e1 : rs.headD (.line []) = .line t ∧ rs.tail = r := by rcases h with rfl | ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  rw [← magic_iff]
  unfold load
  rw [e1.1, e1.2]
  dsimp only
  exact ⟨fun h => by rw [if_pos (by simpa using h)], fun h => ⟨_, _, loop_loads w name _ r none, by rw [if_neg (by rw [h]; simp)]; rfl⟩⟩
theorem unique {f : LoadF} (h : LwpIs f) : f = load := by
  funext w now name d e rs
  obtain ⟨a1, a2, a3⟩ := h w now name d e rs
  obtain ⟨b1, b2, b3⟩ := load_is w now name d e rs
  have key : ∀ t r, (rs = .line t :: r ∨ rs = [] ∧ t = [] ∧ r = []) → f w now name d e rs = load w now name d e rs := by
    intro t r hr
    obtain ⟨p1, p2⟩ := a3 t r hr
    obtain ⟨q1, q2⟩ := b3 t r hr
    by_cases hh : Head t
    · obtain ⟨v, x, h1, h2⟩ := p2 hh
      obtain ⟨v', x', h1', h2'⟩ := q2 hh
      cases loads_one h1 h1'
      rw [h2, h2']
    · rw [p1 hh, q1 hh]
  cases rs with
  | nil => exact key [] [] (.inr ⟨rfl, rfl, rfl⟩)
  | cons a r => cases a with
    | line t => exact key t r (.inl rfl)
    | os k => rw [a1 k r rfl, b1 k r rfl]
    | other k => rw [a2 k r rfl, b2 k r rfl]
/-- The entry -/
def LwpLoadValues : Prop := LwpIs load ∧ ∀ f, LwpIs f → f = load
theorem lwpLoadValues_proven : LwpLoadValues := ⟨load_is, fun _ => unique⟩

/-! ## Wrong functions -/

/-- `iso2time` knows one text; numbers of one digit -/
def w0 : Wl := ⟨fun t => some (if t = cs "T" then some 9 else none), fun t => match t with | [c] => if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else none | _ => none⟩
def headL : Rd := .line (cs "#LWP-Cookies-2.0\n")
/-- The load with another reading of a line -/
def withStep (g : (T → T × List Kk × Bool) → T → T × List Kk × Bool) : LoadF := fun w now name d e rs => match rs with
  | .line t :: r => if magic t = false then load w now name d e rs else let x := loop (g (step w)) name (sets d e now) r none; (.read :: .now :: x.1, x.2)
  | _ => load w now name d e rs
def onC (g : Kk → Kk) (f : T → T × List Kk × Bool) (t : T) : T × List Kk × Bool := let x := f t; (x.1, x.2.1.map g, x.2.2)
/-- Names in `rest` in lower case; `discard` only as written; a domain never counts as given; the cookies before a fault of the same line are lost; a fault is passed over; any line is read, with or without `Set-Cookie3:`; the message has the whole line; expired cookies are set; a file without a head is read -/
def wLower : LoadF := withStep (onC fun c => { c with rest := c.rest.map fun p => (lower p.1, p.2) })
def wDiscard : LoadF := withStep (onC fun c => if c.expires = none then { c with discard := .num 0 } else c)
def wDomain : LoadF := withStep (onC fun c => { c with domainSpecified := false })
def wLost : LoadF := withStep fun f t => let x := f t; if x.2.2 then (x.1, [], true) else x
def wPass : LoadF := withStep fun f t => let x := f t; (x.1, x.2.1, false)
def wAny : LoadF := withStep fun f t => if header.isPrefixOf t then f t else f (header ++ t)
def wMsg : LoadF := withStep fun f t => (t, (f t).2)
def wOld : LoadF := fun w now name d _ rs => load w now name d true rs
def wHead : LoadF := fun w now name d e rs => load w now name d e (headL :: rs.tail)
theorem wrong_of {f : LoadF} (d e : Bool) (l : List String) (h : f w0 10 (cs "f") d e (headL :: l.map fun s => .line (cs s)) ≠ load w0 10 (cs "f") d e (headL :: l.map fun s => .line (cs s))) : ¬LwpIs f :=
  fun hf => h (by rw [unique hf])
def LwpLoadWrong : Prop := ¬LwpIs wLower ∧ ¬LwpIs wDiscard ∧ ¬LwpIs wDomain ∧ ¬LwpIs wLost ∧ ¬LwpIs wPass ∧ ¬LwpIs wAny ∧ ¬LwpIs wMsg ∧ ¬LwpIs wOld ∧ ¬LwpIs wHead
set_option maxRecDepth 8000 in
theorem lwpLoadWrong_proven : LwpLoadWrong :=
  ⟨wrong_of true true ["Set-Cookie3: a=1; domain=b; X=2\n"] (by decide +kernel), wrong_of false true ["Set-Cookie3: a=1; domain=b\n"] (by decide +kernel), wrong_of true true ["Set-Cookie3: a=1; domain=.b\n"] (by decide +kernel),
   wrong_of true true ["Set-Cookie3: a=1; domain=b, c\n"] (by decide +kernel), wrong_of true true ["Set-Cookie3: a=1\n"] (by decide +kernel), wrong_of true true ["a=1; domain=b\n"] (by decide +kernel),
   wrong_of true true ["Set-Cookie3: a=1\n"] (by decide +kernel), wrong_of true false ["Set-Cookie3: a=1; domain=b; expires=T\n"] (by decide +kernel),
   fun hf => absurd (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (unique hf) w0) 10) (cs "f")) true) true) [.line (cs "x\n")]) (by decide +kernel)⟩
end PyLean.CoreLibs.ValMod.Jl.Lwp
