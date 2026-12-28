import PyLean.TextLibs.Tb.World
import PyLean.CoreLibs.Cli.Steps

/-! `MIMEPart._find_body` and `MIMEPart.iter_attachments` (Lib/email/message.py:1021-1048, 1074-1127) on an actual tree of parts -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Pt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

/-- A part: its number, main type and subtype of `get_content_type()`, `is_attachment()`, `self['content-id']`, `get_param('start')`, whether the payload is a list, and the parts in it -/
inductive P
  | mk (id : Nat) (main sub : T) (att : Bool) (cid start : Option T) (lst : Bool) (kids : List P)
def P.id : P → Nat | .mk i .. => i
def P.main : P → T | .mk _ m .. => m
def P.sub : P → T | .mk _ _ s .. => s
def P.att : P → Bool | .mk _ _ _ a .. => a
def P.cid : P → Option T | .mk _ _ _ _ c .. => c
def P.start : P → Option T | .mk _ _ _ _ _ s .. => s
def P.lst : P → Bool | .mk _ _ _ _ _ _ l _ => l
def P.kids : P → List P | .mk _ _ _ _ _ _ _ k => k
/-- `if start:` -/
def named (s : Option T) : Bool := match s with | some (_ :: _) => true | _ => false

mutual
/-- `_find_body(self, part, preferencelist)`: all that it yields -/
def findBody (pr : List T) : P → List (Nat × P)
  | .mk id m s att cid st l ks =>
    let me := P.mk id m s att cid st l ks
    if att = true then [] else
    if m = cs "text" then (if s ∈ pr then [(pr.idxOf s, me)] else []) else
    if m ≠ cs "multipart" ∨ l = false then [] else
    if s ≠ cs "related" then findAll pr ks else
    (if cs "related" ∈ pr then [(pr.idxOf (cs "related"), me)] else []) ++
      match (if named st = true then findNamed pr st ks else none) with
      | some r => r
      | none => findFirst pr ks
/-- `for subpart in part.iter_parts(): yield from ...` -/
def findAll (pr : List T) : List P → List (Nat × P)
  | [] => []
  | k :: r => findBody pr k ++ findAll pr r
/-- `if subpart['content-id'] == start: candidate = subpart; break`, and the search in the candidate -/
def findNamed (pr : List T) (st : Option T) : List P → Option (List (Nat × P))
  | [] => none
  | k :: r => if k.cid = st then some (findBody pr k) else findNamed pr st r
/-- `subparts[0] if subparts else None` -/
def findFirst (pr : List T) : List P → List (Nat × P)
  | [] => []
  | k :: _ => findBody pr k
end

/-! ### What it gives -/
/-- The place of the root of a multipart/related: the first part whose content-id is start, else the first part -/
def rootAt (p : P) : Nat := if named p.start = true ∧ (p.kids.any fun k => k.cid = p.start) = true then p.kids.findIdx fun k => k.cid = p.start else 0
/-- The search goes from p to its part number i. -/
def goes (p : P) (i : Nat) : Bool := !p.att && p.main = cs "multipart" && p.lst && (p.sub ≠ cs "related" || i = rootAt p)
/-- The part at a place below p, if the search comes there -/
def sel (p : P) : List Nat → Option P
  | [] => some p
  | i :: r => if goes p i = true then (match p.kids[i]? with | some k => sel k r | none => none) else none
theorem sel_cons (p : P) (i : Nat) (r : List Nat) : sel p (i :: r) = if goes p i = true then (match p.kids[i]? with | some k => sel k r | none => none) else none := rfl
/-- What a part counts as: the subtype of a text, or related; nothing for an attachment and any other part -/
def key (p : P) : Option T := if p.att = true then none else if p.main = cs "text" then some p.sub else if p.main = cs "multipart" ∧ p.lst = true ∧ p.sub = cs "related" then some (cs "related") else none
def wanted (pr : List T) (p : P) : Prop := ∃ k, key p = some k ∧ k ∈ pr
def rank (pr : List T) (p : P) : Nat := pr.idxOf ((key p).getD [])
abbrev Fn := List T → P → List (Nat × P)
/-- What `_find_body` yields: exactly the parts at the places where the search comes that count as something in the list of preferences, each once with the first place of that in the list, in the order of the message (a part before those in it). -/
def FindBodyLaw (f : Fn) : Prop := ∀ pr p, ∃ l : List (List Nat × P), f pr p = l.map (fun x => (rank pr x.2, x.2)) ∧ l.Pairwise (fun a b => List.Lex (· < ·) a.1 b.1) ∧
  ∀ pos q, (pos, q) ∈ l ↔ sel p pos = some q ∧ wanted pr q

/-- One list of places for a part, or for the parts from number i on -/
def Good (pr : List T) (r : List (Nat × P)) (S : List Nat → P → Prop) : Prop := ∃ l : List (List Nat × P), r = l.map (fun x => (rank pr x.2, x.2)) ∧ l.Pairwise (fun a b => List.Lex (· < ·) a.1 b.1) ∧ ∀ pos q, (pos, q) ∈ l ↔ S pos q ∧ wanted pr q
theorem good_nil (pr : List T) (S : List Nat → P → Prop) (h : ∀ pos q, S pos q → ¬ wanted pr q) : Good pr [] S := ⟨[], rfl, .nil, fun pos q => by simpa using h pos q⟩
theorem good_down {pr : List T} {r : List (Nat × P)} {k : P} (i : Nat) (h : Good pr r fun pos q => sel k pos = some q) : Good pr r fun pos q => ∃ t, pos = i :: t ∧ sel k t = some q := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map fun x => (i :: x.1, x.2), by rw [h1, List.map_map]; rfl, ?_, fun pos q => ?_⟩
  · rw [List.pairwise_map]; exact h2.imp fun h => List.Lex.cons h
  · rw [List.mem_map]; constructor
    · rintro ⟨⟨t, q'⟩, m, e⟩; cases e; exact ⟨⟨t, rfl, ((h3 _ _).1 m).1⟩, ((h3 _ _).1 m).2⟩
    · rintro ⟨⟨t, rfl, s⟩, w⟩; exact ⟨(t, q), (h3 _ _).2 ⟨s, w⟩, rfl⟩
theorem good_app {pr : List T} {r1 r2 : List (Nat × P)} {S1 S2 : List Nat → P → Prop} (h1 : Good pr r1 S1) (h2 : Good pr r2 S2) (lt : ∀ a q b q', S1 a q → S2 b q' → List.Lex (· < ·) a b) : Good pr (r1 ++ r2) fun pos q => S1 pos q ∨ S2 pos q := by
  obtain ⟨l1, a1, b1, c1⟩ := h1; obtain ⟨l2, a2, b2, c2⟩ := h2
  refine ⟨l1 ++ l2, by rw [a1, a2, List.map_append], List.pairwise_append.2 ⟨b1, b2, fun x hx y hy => lt _ _ _ _ ((c1 x.1 x.2).1 hx).1 ((c2 y.1 y.2).1 hy).1⟩, fun pos q => ?_⟩
  rw [List.mem_append, c1, c2, or_and_right]
theorem good_iff {pr : List T} {r : List (Nat × P)} {S S' : List Nat → P → Prop} (h : Good pr r S) (e : ∀ pos q, wanted pr q → (S pos q ↔ S' pos q)) : Good pr r S' := by
  obtain ⟨l, a, b, c⟩ := h
  exact ⟨l, a, b, fun pos q => by rw [c]; exact ⟨fun ⟨x, w⟩ => ⟨(e _ _ w).1 x, w⟩, fun ⟨x, w⟩ => ⟨(e _ _ w).2 x, w⟩⟩⟩
/-- The parts of a list from number i on -/
def Below (i : Nat) (ks : List P) (pos : List Nat) (q : P) : Prop := ∃ j k t, ks[j]? = some k ∧ pos = (i + j) :: t ∧ sel k t = some q
theorem named_eq {pr : List T} {st : Option T} : ∀ (ks : List P), findNamed pr st ks = (ks[ks.findIdx fun k => k.cid = st]?).map (findBody pr)
  | [] => rfl
  | k :: r => by
    unfold findNamed; rw [List.findIdx_cons]
    by_cases h : k.cid = st
    · simp [h]
    · simp [h, named_eq r]
mutual
theorem find_good (pr : List T) : ∀ p : P, Good pr (findBody pr p) fun pos q => sel p pos = some q
  | .mk id m s att cid st l ks => by
    have down : ∀ {pos : List Nat} {q : P}, (∀ i, goes (P.mk id m s att cid st l ks) i = false) → sel (P.mk id m s att cid st l ks) pos = some q → q = P.mk id m s att cid st l ks := fun {pos q} g h => by
      cases pos with
      | nil => exact (Option.some.inj h).symm
      | cons i r => unfold sel at h; rw [g i] at h; cases h
    unfold findBody; dsimp only
    by_cases ha : att = true
    · rw [if_pos ha]; refine good_nil _ _ fun pos q h ⟨k, w, _⟩ => ?_
      rw [down (fun i => by simp [goes, P.att, ha]) h] at w; simp [key, P.att, ha] at w
    rw [if_neg ha]
    by_cases ht : m = cs "text"
    · have ng : ∀ i, goes (P.mk id m s att cid st l ks) i = false := fun i => by simp only [goes, P.main, ht]; rw [show decide (cs "text" = cs "multipart") = false by decide]; simp
      have ky : key (P.mk id m s att cid st l ks) = some s := by simp [key, P.att, P.main, P.sub, ha, ht]
      rw [if_pos ht]
      by_cases hs : s ∈ pr
      · rw [if_pos hs]
        refine ⟨[([], P.mk id m s att cid st l ks)], by simp [rank, ky], List.pairwise_singleton _ _, fun pos q => ?_⟩
        rw [List.mem_singleton]; constructor
        · intro h; cases h; exact ⟨rfl, s, ky, hs⟩
        · rintro ⟨h, _⟩; have := down ng h; subst this
          cases pos with
          | nil => rfl
          | cons i r => unfold sel at h; rw [ng i] at h; cases h
      · rw [if_neg hs]; refine good_nil _ _ fun pos q h ⟨k, w, i⟩ => ?_
        rw [down ng h, ky] at w; cases w; exact hs i
    rw [if_neg ht]
    by_cases hm : m ≠ cs "multipart" ∨ l = false
    · rw [if_pos hm]; refine good_nil _ _ fun pos q h ⟨k, w, _⟩ => ?_
      rw [down (fun i => by rcases hm with h | h <;> simp [goes, P.main, P.lst, h]) h] at w
      rcases hm with h | h <;> simp [key, P.main, P.lst, ha, ht, h] at w
    rw [if_neg hm]
    have hm1 : m = cs "multipart" := Classical.not_not.1 fun h => hm (.inl h)
    have hl : l = true := by cases l; exact absurd (.inr rfl) hm; rfl
    have ha' : att = false := by simpa using ha
    by_cases hr : s ≠ cs "related"
    · rw [if_pos hr]
      have ky : key (P.mk id m s att cid st l ks) = none := by simp [key, P.att, P.main, P.sub, ha, ht, hr]
      refine good_iff (all_good pr 0 ks) fun pos q w => ?_
      cases pos with
      | nil => constructor
               · rintro ⟨_, _, _, _, e, _⟩; cases e
               · intro h; cases h; obtain ⟨_, w, _⟩ := w; rw [ky] at w; cases w
      | cons i t =>
        have g : goes (P.mk id m s att cid st l ks) i = true := by simp [goes, P.att, P.main, P.lst, P.sub, ha', hm1, hl, hr]
        unfold sel; rw [if_pos g]; show _ ↔ (match ks[i]? with | some k => sel k t | none => none) = some q
        constructor
        · rintro ⟨j, k, t', e, h, z⟩; rw [Nat.zero_add] at h; cases h; rw [e]; exact z
        · intro h; cases e : ks[i]? with
          | none => rw [e] at h; cases h
          | some k => rw [e] at h; exact ⟨i, k, t, e, by rw [Nat.zero_add], h⟩
    rw [if_neg hr]
    have hr' : s = cs "related" := Classical.not_not.1 hr
    have ky : key (P.mk id m s att cid st l ks) = some (cs "related") := by
      unfold key; rw [if_neg (by simpa [P.att] using ha), if_neg (by simpa [P.main] using ht), if_pos ⟨by simpa [P.main] using hm1, by simpa [P.lst] using hl, by simpa [P.sub] using hr'⟩]
    have go : ∀ i, goes (P.mk id m s att cid st l ks) i = decide (i = rootAt (P.mk id m s att cid st l ks)) := fun i => by simp [goes, P.att, P.main, P.lst, P.sub, ha', hm1, hl, hr']
    have me : Good pr (if cs "related" ∈ pr then [(pr.idxOf (cs "related"), P.mk id m s att cid st l ks)] else []) fun pos q => pos = [] ∧ q = P.mk id m s att cid st l ks := by
      by_cases hs : cs "related" ∈ pr
      · rw [if_pos hs]
        refine ⟨[([], P.mk id m s att cid st l ks)], by simp [rank, ky], List.pairwise_singleton _ _, fun pos q => ?_⟩
        rw [List.mem_singleton, Prod.mk.injEq]; exact ⟨fun h => ⟨h, by rw [h.2]; exact ⟨_, ky, hs⟩⟩, fun h => h.1⟩
      · rw [if_neg hs]; refine good_nil _ _ fun pos q h ⟨k, w, i⟩ => ?_
        rw [h.2, ky] at w; cases w; exact hs i
    have rest : Good pr (match (if named st = true then findNamed pr st ks else none) with | some r => r | none => findFirst pr ks) fun pos q => ∃ k t, ks[rootAt (P.mk id m s att cid st l ks)]? = some k ∧ pos = rootAt (P.mk id m s att cid st l ks) :: t ∧ sel k t = some q := by
      have at' : ∀ i, Good pr (match ks[i]? with | some k => findBody pr k | none => []) fun pos q => ∃ k t, ks[i]? = some k ∧ pos = i :: t ∧ sel k t = some q := fun i => by
        cases e : ks[i]? with
        | none => exact good_nil _ _ fun pos q ⟨_, _, h, _⟩ => by cases h
        | some k => exact good_iff (good_down i (each_good pr ks i k e)) fun pos q _ => ⟨fun ⟨t, a, b⟩ => ⟨k, t, rfl, a, b⟩, fun ⟨k', t, a, b, c⟩ => by cases a; exact ⟨t, b, c⟩⟩
      have first : findFirst pr ks = match ks[0]? with | some k => findBody pr k | none => [] := by cases ks <;> rfl
      by_cases hn : named st = true
      · rw [if_pos hn, named_eq]
        by_cases ex : (ks.any fun k => k.cid = st) = true
        · have ro : rootAt (P.mk id m s att cid st l ks) = ks.findIdx fun k => k.cid = st := by unfold rootAt; rw [if_pos ⟨hn, ex⟩]; rfl
          rw [ro]
          have lt : (ks.findIdx fun k => decide (k.cid = st)) < ks.length := List.findIdx_lt_length.2 (by simpa using ex)
          have := at' (ks.findIdx fun k => k.cid = st)
          rw [List.getElem?_eq_getElem lt] at this ⊢; exact this
        · have ro : rootAt (P.mk id m s att cid st l ks) = 0 := by unfold rootAt; rw [if_neg fun h => ex h.2]
          rw [ro]
          have ge : ks.length ≤ (ks.findIdx fun k => decide (k.cid = st)) := by
            exact Nat.le_of_not_lt fun h => ex (by simpa using List.findIdx_lt_length.1 h)
          have := at' 0
          rw [List.getElem?_eq_none ge]; dsimp only [Option.map]; rw [first]; exact this
      · have ro : rootAt (P.mk id m s att cid st l ks) = 0 := by unfold rootAt; rw [if_neg fun h => hn h.1]
        rw [if_neg hn, ro, first]; exact at' 0
    refine good_iff (good_app me rest fun a q b q' h1 h2 => ?_) fun pos q _ => ?_
    · obtain ⟨rfl, _⟩ := h1; obtain ⟨_, _, _, rfl, _⟩ := h2; exact .nil
    · cases pos with
      | nil => constructor
               · rintro (⟨_, rfl⟩ | ⟨_, _, _, e, _⟩); rfl; cases e
               · intro h; cases h; exact .inl ⟨rfl, rfl⟩
      | cons i t =>
        rw [sel_cons, go]
        constructor
        · rintro (⟨e, _⟩ | ⟨k, t', e, h, z⟩); cases e
          cases h; rw [if_pos (by simp)]; show (match ks[_]? with | some k => sel k t | none => none) = some q; rw [e]; show sel k t = some q; exact z
        · intro h; by_cases d : i = rootAt (P.mk id m s att cid st l ks)
          · rw [if_pos (by simpa using d)] at h; replace h : (match ks[i]? with | some k => sel k t | none => none) = some q := h
            cases e : ks[i]? with
            | none => rw [e] at h; cases h
            | some k => rw [e] at h; replace h : sel k t = some q := h; exact .inr ⟨k, t, by rw [← d]; exact e, by rw [d], h⟩
          · rw [if_neg (by simpa using d)] at h; cases h
theorem all_good (pr : List T) (i : Nat) : ∀ ks : List P, Good pr (findAll pr ks) (Below i ks)
  | [] => good_nil _ _ fun _ _ ⟨_, _, _, h, _⟩ => by simp at h
  | k :: r => by
    refine good_iff (good_app (good_down i (find_good pr k)) (all_good pr (i + 1) r) ?_) fun pos q _ => ?_
    · rintro a q b q' ⟨t, rfl, _⟩ ⟨j, _, _, _, rfl, _⟩; exact .rel (by omega)
    · constructor
      · rintro (⟨t, h, z⟩ | ⟨j, k', t, e, h, z⟩)
        · exact ⟨0, k, t, rfl, h, z⟩
        · exact ⟨j + 1, k', t, by simpa using e, by rw [h]; congr 1; omega, z⟩
      · rintro ⟨j, k', t, e, h, z⟩
        cases j with
        | zero => cases (show k = k' by simpa using e); exact .inl ⟨t, h, z⟩
        | succ j => exact .inr ⟨j, k', t, by simpa using e, by rw [h]; congr 1; omega, z⟩
theorem each_good (pr : List T) : ∀ (ks : List P) (i : Nat) (k : P), ks[i]? = some k → Good pr (findBody pr k) fun pos q => sel k pos = some q
  | [], _, _, h => by simp at h
  | a :: r, 0, k, h => by cases (show a = k by simpa using h); exact find_good pr a
  | a :: r, i + 1, k, h => each_good pr r i k (by simpa using h)
end
theorem findBodyLaw_proven : FindBodyLaw findBody := fun pr p => find_good pr p

/-! ### iter_attachments -/
def bodyTypes : List (T × T) := [(cs "text", cs "plain"), (cs "text", cs "html"), (cs "multipart", cs "related"), (cs "multipart", cs "alternative")]
/-- `for part in parts:` with `seen` (:1121-1127) -/
def attLoop : List P → List T → List P
  | [], _ => []
  | p :: r, seen => if (p.main, p.sub) ∈ bodyTypes ∧ p.att = false ∧ p.sub ∉ seen then attLoop r (seen ++ [p.sub]) else p :: attLoop r seen
/-- `for part in parts:` of a multipart/related with start (:1106-1110) -/
def relLoop (st : Option T) : List P → Bool → List P → Bool × List P
  | [], f, a => (f, a)
  | p :: r, f, a => if p.cid = st then relLoop st r true a else relLoop st r f (a ++ [p])
def popEmpty : String × T := ("IndexError", cs "pop from empty list")
/-- `iter_attachments(self)`: what it yields, or the exception at the first `next()` -/
def iterAttachments (p : P) : Except (String × T) (List P) :=
  if p.main ≠ cs "multipart" ∨ p.sub = cs "alternative" then .ok [] else
  if p.lst = false then .ok [] else
  if p.sub = cs "related" then
    let (found, a) := if named p.start = true then relLoop p.start p.kids false [] else (false, [])
    if found = true then .ok a else match p.kids with
      | [] => .error popEmpty
      | _ :: r => .ok r
  else .ok (attLoop p.kids [])
/-- A part that can be the body -/
def bodyLike (p : P) : Bool := decide ((p.main, p.sub) ∈ bodyTypes) && !p.att
/-- The first part with its subtype that can be the body -/
def firstOf (ks : List P) (i : Nat) : Bool := match ks[i]? with
  | some p => bodyLike p && !(ks.take i).any fun q => bodyLike q && q.sub = p.sub
  | none => false
/-- `iter_attachments()`: nothing for a message that is no multipart, for a multipart/alternative, and for a payload that is no list. For a multipart/related all parts but those whose content-id is start, or, if start is not there or empty or no part has it, all but the first; without parts an IndexError. Else all parts in their order but the first text/plain, the first text/html, the first multipart/related and the first multipart/alternative that is no attachment. -/
def AttachmentsLaw (f : P → Except (String × T) (List P)) : Prop := ∀ p,
  (p.main ≠ cs "multipart" ∨ p.sub = cs "alternative" ∨ p.lst = false → f p = .ok []) ∧
  (p.main = cs "multipart" → p.lst = true → p.sub = cs "related" →
    ((named p.start = true ∧ ∃ k ∈ p.kids, k.cid = p.start) → f p = .ok (p.kids.filter fun k => k.cid ≠ p.start)) ∧
    (¬ (named p.start = true ∧ ∃ k ∈ p.kids, k.cid = p.start) → f p = if p.kids = [] then .error popEmpty else .ok p.kids.tail)) ∧
  (p.main = cs "multipart" → p.lst = true → p.sub ≠ cs "related" → p.sub ≠ cs "alternative" →
    f p = .ok (((List.range p.kids.length).filter fun i => !firstOf p.kids i).filterMap fun i => p.kids[i]?))
theorem relLoop_eq (st : Option T) : ∀ (l : List P) (f : Bool) (a : List P), relLoop st l f a = (f || l.any fun k => k.cid = st, a ++ l.filter fun k => k.cid ≠ st)
  | [], f, a => by simp [relLoop]
  | p :: r, f, a => by
    unfold relLoop; by_cases h : p.cid = st
    · rw [if_pos h, relLoop_eq]; simp [h]
    · rw [if_neg h, relLoop_eq]; simp [h]
theorem attLoop_eq (r : List P) : ∀ (pre : List P) (seen : List T), (∀ t, t ∈ seen ↔ ∃ q ∈ pre, bodyLike q = true ∧ q.sub = t) →
    attLoop r seen = ((List.range' pre.length r.length).filter fun i => !firstOf (pre ++ r) i).filterMap fun i => (pre ++ r)[i]? := by
  induction r with
  | nil => intros; rfl
  | cons p r ih =>
    intro pre seen hs
    have ap : pre ++ p :: r = (pre ++ [p]) ++ r := by simp
    have at' : (pre ++ p :: r)[pre.length]? = some p := by simp
    have fo : firstOf (pre ++ p :: r) pre.length = true ↔ ((p.main, p.sub) ∈ bodyTypes ∧ p.att = false ∧ p.sub ∉ seen) := by
      unfold firstOf; rw [at']; dsimp only; rw [List.take_left' rfl, hs]
      simp only [bodyLike, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, not_exists, not_and, and_assoc, Bool.not_eq_eq_eq_not, Bool.not_true]
    unfold attLoop
    rw [List.length_cons, List.range'_succ, List.filter_cons]
    have len : pre.length + 1 = (pre ++ [p]).length := by simp
    by_cases h : (p.main, p.sub) ∈ bodyTypes ∧ p.att = false ∧ p.sub ∉ seen
    · rw [if_pos h, if_neg (by rw [fo.2 h]; decide), len, ap]
      refine ih _ _ fun t => ?_
      rw [List.mem_append, hs, List.mem_singleton]
      constructor
      · rintro (⟨q, a, b⟩ | rfl)
        · exact ⟨q, List.mem_append_left _ a, b⟩
        · exact ⟨p, by simp, by simp [bodyLike, h.1, h.2.1], rfl⟩
      · rintro ⟨q, a, b, c⟩; rcases List.mem_append.1 a with a | a
        · exact .inl ⟨q, a, b, c⟩
        · cases List.mem_singleton.1 a; exact .inr c.symm
    · have fo' : firstOf (pre ++ p :: r) pre.length = false := by cases e : firstOf (pre ++ p :: r) pre.length; rfl; exact absurd (fo.1 e) h
      rw [if_neg h, if_pos (by rw [fo']; rfl), List.filterMap_cons, at']; dsimp only; rw [len, ap]
      congr 1
      refine ih _ _ fun t => ?_
      rw [hs]
      constructor
      · rintro ⟨q, a, b⟩; exact ⟨q, List.mem_append_left _ a, b⟩
      · rintro ⟨q, a, b, c⟩; rcases List.mem_append.1 a with a | a
        · exact ⟨q, a, b, c⟩
        · cases List.mem_singleton.1 a
          simp only [bodyLike, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at b
          have : p.sub ∈ seen := Classical.not_not.1 fun n => h ⟨b.1, b.2, n⟩
          rw [← c]; exact (hs _).1 this
theorem attachmentsLaw_proven : AttachmentsLaw iterAttachments := by
  intro p
  refine ⟨fun h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · unfold iterAttachments; rcases h with h | h | h
    · rw [if_pos (.inl h)]
    · rw [if_pos (.inr h)]
    · split <;> rfl
  · have b : iterAttachments p = (let (found, a) := if named p.start = true then relLoop p.start p.kids false [] else (false, []); if found = true then .ok a else match p.kids with | [] => .error popEmpty | _ :: r => .ok r) := by
      unfold iterAttachments; rw [if_neg (by rw [h3]; rintro (h | h); exact h h1; revert h; decide), if_neg (by rw [h2]; decide), if_pos h3]
    rw [b, relLoop_eq]
    constructor
    · rintro ⟨n, k, m, e⟩
      rw [if_pos n]; dsimp only; rw [if_pos (by simpa using ⟨k, m, e⟩)]; rfl
    · intro n
      have : (if named p.start = true then ((false || p.kids.any fun k => k.cid = p.start, [] ++ p.kids.filter fun k => k.cid ≠ p.start) : Bool × List P) else (false, [])).1 = false := by
        split
        · next q => cases e : p.kids.any fun k => k.cid = p.start with
          | false => rfl
          | true => exact absurd ⟨q, by simpa using e⟩ n
        · rfl
      dsimp only; rw [if_neg (by rw [this]; decide)]; cases p.kids <;> rfl
  · unfold iterAttachments; rw [if_neg (by rintro (h | h); exact h h1; exact h4 h), if_neg (by rw [h2]; decide), if_neg h3, attLoop_eq p.kids [] [] (by simp), List.range_eq_range']; rfl

/-! ### The laws fix the results; wrong functions -/
theorem lex_asymm : ∀ {a b : List Nat}, List.Lex (· < ·) a b → List.Lex (· < ·) b a → False
  | _, _, .nil, h => by cases h
  | _, _, .cons h, .cons h' => lex_asymm h h'
  | _, _, .cons h, .rel h' => Nat.lt_irrefl _ h'
  | _, _, .rel h, .cons h' => Nat.lt_irrefl _ h
  | _, _, .rel h, .rel h' => Nat.lt_asymm h h'
theorem sorted_eq {α : Type} (R : α → α → Prop) (as : ∀ a b, R a b → R b a → False) : ∀ (l m : List α), l.Pairwise R → m.Pairwise R → (∀ x, x ∈ l ↔ x ∈ m) → l = m
  | [], [], _, _, _ => rfl
  | [], b :: m, _, _, h => absurd ((h b).2 (.head _)) (by simp)
  | a :: l, [], _, _, h => absurd ((h a).1 (.head _)) (by simp)
  | a :: l, b :: m, hl, hm, h => by
    rw [List.pairwise_cons] at hl hm
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 (.head _)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h b).2 (.head _)) with e' | e'
        · exact e'.symm
        · exact (as _ _ (hl.1 _ e') (hm.1 _ e)).elim
    subst e
    rw [sorted_eq R as l m hl.2 hm.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩]
    · rcases List.mem_cons.1 ((h x).1 (.tail _ hx)) with e | e
      · subst e; exact (as _ _ (hl.1 _ hx) (hl.1 _ hx)).elim
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (.tail _ hx)) with e | e
      · subst e; exact (as _ _ (hm.1 _ hx) (hm.1 _ hx)).elim
      · exact e
theorem findBody_only {f : Fn} (h : FindBodyLaw f) (pr : List T) (p : P) : f pr p = findBody pr p := by
  obtain ⟨l, a, b, c⟩ := h pr p; obtain ⟨m, a', b', c'⟩ := findBodyLaw_proven pr p
  rw [a, a', sorted_eq _ (fun _ _ => lex_asymm) l m b b' fun x => (c x.1 x.2).trans (c' x.1 x.2).symm]
theorem attachments_only {f : P → Except (String × T) (List P)} (h : AttachmentsLaw f) (p : P) : f p = iterAttachments p := by
  obtain ⟨a, b, c⟩ := h p; obtain ⟨a', b', c'⟩ := attachmentsLaw_proven p
  by_cases h1 : p.main ≠ cs "multipart" ∨ p.sub = cs "alternative" ∨ p.lst = false
  · rw [a h1, a' h1]
  · have m : p.main = cs "multipart" := Classical.not_not.1 fun x => h1 (.inl x)
    have l : p.lst = true := by cases e : p.lst; exact absurd (.inr (.inr e)) h1; rfl
    by_cases r : p.sub = cs "related"
    · by_cases s : named p.start = true ∧ ∃ k ∈ p.kids, k.cid = p.start
      · rw [(b m l r).1 s, (b' m l r).1 s]
      · rw [(b m l r).2 s, (b' m l r).2 s]
    · rw [c m l r fun x => h1 (.inr (.inl x)), c' m l r fun x => h1 (.inr (.inl x))]
def txtP (i : Nat) (s : String) (att : Bool := false) (cid : Option T := none) : P := .mk i (cs "text") (cs s) att cid none false []
def mulP (i : Nat) (s : String) (ks : List P) (start : Option T := none) : P := .mk i (cs "multipart") (cs s) false none start true ks
def prefs : List T := [cs "related", cs "html", cs "plain"]
def ids (l : List (Nat × P)) : List (Nat × Nat) := l.map fun x => (x.1, x.2.id)
def unAtt : P → P | .mk i m s _ c st l k => .mk i m s false c st l k
/-- an attachment is searched too -/
theorem find_wrong1 : ¬ FindBodyLaw fun pr p => findBody pr (unAtt p) := fun H => by
  have := congrArg ids (findBody_only H prefs (txtP 1 "plain" true)); revert this; decide
/-- the root of a multipart/related is always its first part -/
theorem find_wrong2 : ¬ FindBodyLaw fun pr p => match p with | .mk i m s a c _ l k => findBody pr (.mk i m s a c none l k) := fun H => by
  have := congrArg (·.map (·.1)) (findBody_only H [cs "html"] (mulP 1 "related" [txtP 2 "plain", txtP 3 "html" false (some (cs "x"))] (some (cs "x")))); revert this; decide
/-- all parts of a multipart/related are searched, as those of any other multipart -/
theorem find_wrong3 : ¬ FindBodyLaw fun pr p => match p with | .mk i m s a c st l k => if s = cs "related" then findBody pr (.mk i m (cs "mixed") a c st l k) else findBody pr p := fun H => by
  have := congrArg ids (findBody_only H [cs "plain"] (mulP 1 "related" [txtP 2 "plain", txtP 3 "plain"])); revert this; decide
/-- the best part comes first -/
theorem find_wrong4 : ¬ FindBodyLaw fun pr p => (findBody pr p).filter (fun x => x.1 = 1) ++ (findBody pr p).filter (fun x => x.1 ≠ 1) := fun H => by
  have := congrArg ids (findBody_only H prefs (mulP 1 "alternative" [txtP 2 "plain", txtP 3 "html"])); revert this; decide
/-- a multipart/related is not given itself -/
theorem find_wrong5 : ¬ FindBodyLaw fun pr p => (findBody pr p).filter fun x => x.2.main ≠ cs "multipart" := fun H => by
  have := congrArg ids (findBody_only H prefs (mulP 1 "related" [txtP 2 "html"])); revert this; decide
def idsE (r : Except (String × T) (List P)) : Option (List Nat) := match r with | .ok l => some (l.map P.id) | .error _ => none
/-- of a multipart/related the first part is left out also if start names another -/
theorem att_wrong1 : ¬ AttachmentsLaw fun p => match p with | .mk i m s a c _ l k => iterAttachments (.mk i m s a c none l k) := fun H => by
  have := congrArg idsE (attachments_only H (mulP 1 "related" [txtP 2 "plain", txtP 3 "html" false (some (cs "x"))] (some (cs "x")))); revert this; decide
/-- a text/plain that is an attachment counts as the body -/
theorem att_wrong2 : ¬ AttachmentsLaw fun p => match iterAttachments p with | .ok l => .ok (l.filter fun q => ¬ (q.att = true ∧ (q.main, q.sub) ∈ bodyTypes)) | e => e := fun H => by
  have := congrArg idsE (attachments_only H (mulP 1 "mixed" [txtP 2 "plain" true])); revert this; decide
/-- every text/plain is left out, not only the first -/
theorem att_wrong3 : ¬ AttachmentsLaw fun p => match iterAttachments p with | .ok l => .ok (l.filter fun q => ¬ bodyLike q) | e => e := fun H => by
  have := congrArg idsE (attachments_only H (mulP 1 "mixed" [txtP 2 "plain", txtP 3 "plain"])); revert this; decide
/-- a multipart/related without parts gives nothing -/
theorem att_wrong4 : ¬ AttachmentsLaw fun p => match iterAttachments p with | .ok l => .ok l | .error _ => .ok [] := fun H => by
  have := congrArg idsE (attachments_only H (mulP 1 "related" [])); revert this; decide
/-- of a multipart/related with a start that no part has all parts are given -/
theorem att_wrong5 : ¬ AttachmentsLaw fun p => if p.main = cs "multipart" ∧ p.sub = cs "related" ∧ named p.start = true ∧ p.lst = true then .ok (p.kids.filter fun k => k.cid ≠ p.start) else iterAttachments p := fun H => by
  have := congrArg idsE (attachments_only H (mulP 1 "related" [txtP 2 "plain"] (some (cs "x")))); revert this; decide
def FindBodyLawHere : Prop := FindBodyLaw findBody
def AttachmentsLawHere : Prop := AttachmentsLaw iterAttachments
end PyLean.TextLibs.Em.Pt
