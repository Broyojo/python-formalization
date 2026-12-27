import PyLean.TextLibs.Hp.Shift

/-!
An `HTMLParser` whose handlers only record their calls, with the position of the parser at each, does what `Tok.lean` says: the modes, the text that
is left, the calls and the positions.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

abbrev Log := List ((Int × Int) × Ev)

/-- A handler that records its call and `getpos()`. -/
def recd (e : Ev) : M Log Unit := fun s => (.ok (), { s with u := s.u ++ [((s.lineno, s.offset), e)] })
def recorder : Handlers Log where
  starttag := fun t a => recd (.starttag t a)
  endtag := fun t => recd (.endtag t)
  startend := some fun t a => recd (.startendtag t a)
  data := fun t => recd (.data t)
  charref := fun t => recd (.charref t)
  entityref := fun t => recd (.entityref t)
  comment := fun t => recd (.comment t)
  decl := fun t => recd (.decl t)
  pi := fun t => recd (.pi t)
  unknown := fun t => recd (.unknown t)

section
variable {α β : Type}
def Does (m : M Log α) (s : PS Log) (Q : α → PS Log → Prop) (E : PyExc → Prop) : Prop := match m s with
  | (.ok a, s') => Q a s'
  | (.error e, _) => E e
variable {E : PyExc → Prop}
theorem does_bind (m : M Log α) (f : α → M Log β) (s : PS Log) (Q : β → PS Log → Prop) : Does (m >>= f) s Q E ↔ Does m s (fun a s => Does (f a) s Q E) E := by
  unfold Does; rw [bind_run]; rcases m s with ⟨e | a, s1⟩ <;> rfl
theorem does_pure (a : α) (s : PS Log) (Q : α → PS Log → Prop) : Does (pure a : M Log α) s Q E ↔ Q a s := Iff.rfl
theorem does_get (f : PS Log → α) (s : PS Log) (Q : α → PS Log → Prop) : Does (get f) s Q E ↔ Q (f s) s := Iff.rfl
theorem does_put (f : PS Log → PS Log) (s : PS Log) (Q : Unit → PS Log → Prop) : Does (put f) s Q E ↔ Q () (f s) := Iff.rfl
theorem does_raise (e : PyExc) (s : PS Log) (Q : α → PS Log → Prop) : Does (raise e : M Log α) s Q E ↔ E e := Iff.rfl
theorem does_lift (r : Py α) (s : PS Log) (Q : α → PS Log → Prop) : Does (liftP r) s Q E ↔ match r with
    | .ok a => Q a s
    | .error e => E e := by cases r <;> rfl
theorem does_ite (c : Prop) [Decidable c] (a b : M Log α) (s : PS Log) (Q : α → PS Log → Prop) :
    Does (if c then a else b) s Q E ↔ if c then Does a s Q E else Does b s Q E := by split <;> rfl
theorem Does.mono {m : M Log α} {s : PS Log} {Q Q' : α → PS Log → Prop} (h : Does m s Q E) (hq : ∀ a s, Q a s → Q' a s) : Does m s Q' E := by
  unfold Does at *; split at h <;> simp_all
theorem Does.both {E' : PyExc → Prop} {m : M Log α} {s : PS Log} {Q Q' : α → PS Log → Prop} (h : Does m s Q E) (hq : ∀ a s, Q a s → Q' a s)
    (he : ∀ e, E e → E' e) : Does m s Q' E' := by
  unfold Does at *; split at h <;> simp_all
end

macro "does" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [does_bind, does_ite, does_pure, does_get, does_put, does_lift, $l,*])

/-- The state of such a parser: the settings, the mode, `rawdata`, the text before the place where it is, and the record. -/
structure Sim (C : Cfg) (md : Md) (raw done : T) (log : Log) (s : PS Log) : Prop where
  convert : s.convert = C.convert
  scripting : s.scripting = C.scripting
  support : s.supportCdata = C.support
  cdata : s.cdataElements = ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs
  rcdata : s.rcdataElements = ["textarea", "title"].map cs
  int : s.interesting = md.int
  elem : s.cdataElem = md.elem
  esc : s.escapable = md.esc
  pos : (s.lineno, s.offset) = posOf done
  log : s.u = log
  raw : s.rawdata = raw
  pend : s.pending = []
  plen : s.pendingLen = 0

variable {C : Cfg} {md : Md} {raw done : T} {log : Log} {s : PS Log}

theorem Sim.recd {E : PyExc → Prop} (h : Sim C md raw done log s) (e : Ev) :
    Does (recd e) s (fun _ s' => Sim C md raw done (log ++ [(posOf done, e)]) s') E := by
  show Sim _ _ _ _ _ _
  exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, by rw [← h.log, ← h.pos], h.11, h.12, h.13⟩

/-! ### Positions -/

theorem posOf_append (a b : T) : posOf (a ++ b) = if 10 ∈ b then ((posOf a).1 + b.count 10, (tailLen 10 b : Int)) else ((posOf a).1, (posOf a).2 + b.length) := by
  unfold posOf
  have e : ∀ x : T, (x.reverse.takeWhile (· != 10)).length = tailLen 10 x := fun _ => rfl
  simp only [e, List.count_append]
  split
  · rename_i h
    rw [(tailLen_some h a).1]; simp only [Prod.mk.injEq, and_true]; omega
  · rename_i h
    have h1 : b.count 10 = 0 := List.count_eq_zero.2 h
    have h2 : (tailLen 10 (a ++ b)) = tailLen 10 a + b.length := by
      have hb := tailLen_none h
      unfold tailLen at hb ⊢
      have h3 : b.reverse.takeWhile (· != 10) = b.reverse := (List.takeWhile_sublist (l := b.reverse) (· != 10)).eq_of_length (by simpa using hb)
      rw [List.reverse_append, List.takeWhile_append, h3]
      simp; omega
    rw [h1, h2]; simp only [Prod.mk.injEq]; omega

theorem sl_nat (t : T) (i j : Nat) (hj : j ≤ t.length) (hi : i ≤ j) : sl t i j = (t.drop i).take (j - i) := by
  unfold sl; rw [clamp_of (by omega), clamp_of (by omega), List.drop_take]
  have e1 : min ((i : Int)).toNat t.length = i := by omega
  have e2 : min ((j : Int)).toNat t.length = j := by omega
  rw [e1, e2]

/-- `updatepos` keeps the position: the lines and the columns of the text up to `j`. -/
theorem Sim.move {E : PyExc → Prop} (h : Sim C md raw done log s) {i j : Nat} (hij : i ≤ j) (hj : j ≤ raw.length) :
    Does (updateposB i j) s (fun k s' => k = j ∧ Sim C md raw (done ++ (raw.drop i).take (j - i)) log s') E := by
  unfold updateposB
  rw [does_ite]
  split
  · have : j = i := by omega
    subst this
    refine ⟨rfl, ?_⟩
    simpa using h
  · rename_i hlt
    rw [does_bind, does_get, h.raw, sl_nat raw i j hj hij]
    have hp := posOf_append done ((raw.drop i).take (j - i))
    have hl : ((raw.drop i).take (j - i)).length = j - i := by rw [List.length_take, List.length_drop]; omega
    have h9 := h.pos
    have h1 : s.lineno = (posOf done).1 := by rw [← h9]
    have h2 : s.offset = (posOf done).2 := by rw [← h9]
    by_cases hm : 10 ∈ (raw.drop i).take (j - i)
    · have hc : ((raw.drop i).take (j - i)).count 10 ≠ 0 := by have := List.count_pos_iff.2 hm; omega
      rw [if_pos hm] at hp
      simp only []
      rw [if_pos hc, does_bind, does_get, does_bind, does_put]
      have hr : rfind raw 10 i j = some (j - 1 - tailLen 10 ((raw.drop i).take (j - i))) := by
        unfold rfind
        rw [sl_nat raw i j hj hij, rfindGo_eq, if_pos hm, hl, clamp_of (by omega)]
        congr 2; omega
      rw [hr]
      have := (tailLen_some hm []).2
      refine ⟨rfl, h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, ?_, h.10, h.11, h.12, h.13⟩
      rw [hp]
      simp only [Prod.mk.injEq]
      omega
    · have hc : ((raw.drop i).take (j - i)).count 10 = 0 := List.count_eq_zero.2 hm
      rw [if_neg hm] at hp
      simp only []
      rw [if_neg (by simp [hc]), does_bind, does_get, does_bind, does_put]
      refine ⟨rfl, h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, ?_, h.10, h.11, h.12, h.13⟩
      rw [hp]
      simp only [Prod.mk.injEq]
      omega

/-! ### The constructs -/

/-- `m`, from the state `s` at `j`, does what `tok` says of the text from there on. -/
def Gives (C : Cfg) (md : Md) (raw done : T) (log : Log) (j : Nat) (tok : Tok) (k : Int) (s' : PS Log) : Prop :=
  (tok = .wait ∧ k < 0 ∧ Sim C md raw done log s') ∨
  ∃ n evs md', tok = .eat n evs md' ∧ k = j + n ∧ 0 < n ∧ n ≤ raw.length - j ∧ Sim C md' raw done (log ++ evs.map (posOf done, ·)) s'

section
variable {j : Nat}

theorem sl0 (hj : j ≤ raw.length) {b : Int} (hb : 0 ≤ b) : sl raw j (j + b) = sl (raw.drop j) 0 b := by
  have := sl_drop raw hj (Int.le_refl 0) hb; rwa [Int.add_zero] at this
theorem starts0 (p : T) (hj : j ≤ raw.length) : startsAt raw p j = startsAt (raw.drop j) p 0 := by
  have := startsAt_drop raw p hj (Int.le_refl 0); rwa [Int.add_zero] at this
theorem rmatch0 {r : Rx} (hr : r.free = true) (hj : j ≤ raw.length) : rmatch r raw j = (rmatch r (raw.drop j) 0).map (Mt.up j) := by
  have := rmatch_free hr raw hj (Int.le_refl 0); rwa [Int.add_zero] at this

/-- Both patterns of a tag match where its name begins. -/
theorem tag_match {t : T} {a : Nat} {c : Nat} (hc : t[a]? = some c) (ha : isAlpha c = true) :
    (rmatch locatetagendRx t a).isSome ∧ (rmatch tagfindRx t a).isSome := by
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have hr : (atPos t a).rest = c :: t.drop (a + 1) := by
    simp only [atPos]
    have e : min ((a : Int)).toNat t.length = a := by omega
    rw [e, List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hc).2]
  constructor
  · exact (rmatch_law _ _ _).1.2 ⟨_, .seq (.set hr ha) (.seq .done (.seq .done (.seq .done (.seq (.right .eps) .eps))))⟩
  · exact (rmatch_law _ _ _).1.2 ⟨_, .seq (.grp (.seq (.set hr ha) (.seq .done .eps))) (.seq .done .eps)⟩

theorem open_alpha {t : T} (h : (rmatch starttagopenRx t 0).isSome = true) : ∃ c r, t = 60 :: c :: r ∧ isAlpha c = true := by
  obtain ⟨s', h⟩ := (rmatch_law _ _ _).1.1 h
  have hr : (atPos t 0).rest = t := by simp [atPos]
  cases h with
  | seq h1 h2 => cases h2 with
    | seq h2 h3 =>
      cases h1 with
      | set e1 p1 => cases h2 with
        | @set _ _ c r e2 p2 =>
          simp only [] at e2
          rw [hr] at e1
          refine ⟨c, r, ?_, p2⟩
          rw [e1, e2]; simp at p1; simp [p1]

theorem end_alpha {t : T} (h : (rmatch endtagopenRx t 0).isSome = true) : ∃ c r, t = 60 :: 47 :: c :: r ∧ isAlpha c = true := by
  obtain ⟨s', h⟩ := (rmatch_law _ _ _).1.1 h
  have hr : (atPos t 0).rest = t := by simp [atPos]
  cases h with
  | seq h1 h2 => cases h2 with
    | seq h2 h3 => cases h3 with
      | seq h3 h4 =>
        cases h1 with
        | set e1 p1 => cases h2 with
          | set e2 p2 => cases h3 with
            | @set _ _ c r e3 p3 =>
              simp only [] at e2 e3
              rw [hr] at e1
              refine ⟨c, r, ?_, p3⟩
              rw [e1, e2, e3]; simp at p1 p2; simp [p1, p2]

theorem tagEnd_spec {t : T} {c e : Nat} (h : tagEnd t c = some e) : c < e ∧ e ≤ t.length := by
  unfold tagEnd at h
  split at h
  · cases h
  · rename_i m hm
    have hb := rmatch_bounds hm
    have hl : locatetagendRx.least = 1 := rfl
    split at h
    · cases h; omega
    · cases h

/-- `check_for_whole_start_tag` and the like: the pattern on the whole text. -/
theorem whole_drop (hj : j < raw.length) {c : Nat} (hc : 1 ≤ c) {m : Mt} (hm : rmatch locatetagendRx (raw.drop j) c = some m) :
    rmatch locatetagendRx raw (j + c) = some (m.up j) ∧ (at? raw (((m.up j).stop : Int) - 1) = at? (raw.drop j) (m.stop - 1)) := by
  refine ⟨by rw [rmatch_drop _ raw hj (by omega), hm]; rfl, ?_⟩
  have hb := rmatch_bounds hm
  have hl : locatetagendRx.least = 1 := rfl
  rw [← at_drop raw (by omega)]
  congr 1; simp only [Mt.up]; omega

theorem startTok_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : (rmatch starttagopenRx (raw.drop j) 0).isSome = true) :
    Does (parseStarttagB (leaf recorder) j) s (Gives C md raw done log j (startTok C md (raw.drop j))) (fun e => startTok C md (raw.drop j) = .fail e) := by
  obtain rfl := h.raw
  obtain ⟨c, r, hc, ha⟩ := open_alpha ho
  obtain ⟨h1, h2⟩ := tag_match (t := s.rawdata.drop j) (a := 1) (c := c) (by rw [hc]; rfl) ha
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨w1, w2⟩ := whole_drop hj (Nat.le_refl 1) hm
  have hg2 : rmatch tagfindRx s.rawdata (j + 1) = some (g.up j) := by
    have := rmatch_drop tagfindRx s.rawdata hj (a := ((1 : Nat) : Int)) (by omega)
    rw [hg] at this; exact this
  have w1 : rmatch locatetagendRx s.rawdata (j + 1) = some (m.up j) := w1
  have hb := rmatch_bounds hm
  have hbg := rmatch_bounds hg
  have hl : locatetagendRx.least = 1 := rfl
  have hlg : tagfindRx.least = 1 := rfl
  have hlen : (s.rawdata.drop j).length = s.rawdata.length - j := List.length_drop ..
  unfold parseStarttagB startTok
  rw [does_bind, does_put, does_bind]
  show Does (checkWholeB j) _ _ _
  unfold checkWholeB
  rw [does_bind, does_get]
  simp only [w1, w2]
  have ht : tagEnd (s.rawdata.drop j) 1 = if at? (s.rawdata.drop j) (m.stop - 1) = some 62 then some m.stop else none := by
    unfold tagEnd
    have hm' : rmatch locatetagendRx (s.rawdata.drop j) ((1 : Nat) : Int) = some m := hm
    rw [hm']
  have hg' : rmatch tagfindRx (s.rawdata.drop j) 1 = some g := hg
  rw [ht, hg']
  by_cases h62 : at? (s.rawdata.drop j) (m.stop - 1) = some 62
  case neg =>
    simp only [h62, ne_eq, not_false_eq_true, if_true, if_false]
    does []
    exact .inl ⟨rfl, by decide, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩⟩
  simp only [h62, ne_eq, not_true_eq_false, if_true, if_false]
  does []
  rw [if_neg (by simp only [Mt.up]; omega)]
  simp only [hg2]
  does []
  have hs : attrLoop s.rawdata ((m.up j).stop : Nat) (s.rawdata.length + 1) ((g.up j).stop : Nat) [] =
      (attrLoop (s.rawdata.drop j) m.stop ((s.rawdata.drop j).length + 1) g.stop []).map fun r => ((j : Int) + r.1, r.2) := by
    have hf := attrLoop_fair (s.rawdata.drop j) m.stop ((s.rawdata.drop j).length + 1) g.stop [] (by omega) (by omega) (by omega)
    have e1 : (((m.up j).stop : Nat) : Int) = j + (m.stop : Int) := by simp only [Mt.up]; omega
    have e2 : (((g.up j).stop : Nat) : Int) = j + (g.stop : Int) := by simp only [Mt.up]; omega
    rw [e1, e2, attrLoop_shift s.rawdata hj _ _ _ _ (by omega), attrLoop_more (s.rawdata.drop j) m.stop ((s.rawdata.drop j).length + 1) (s.rawdata.length + 1) _ _ (by omega) hf]
  rw [hs]
  have hgr : (g.up j).group 1 = g.group 1 := rfl
  rw [hgr]
  have hk := attrLoop_pos (s.rawdata.drop j) m.stop ((s.rawdata.drop j).length + 1) g.stop []
  cases hr : attrLoop (s.rawdata.drop j) m.stop ((s.rawdata.drop j).length + 1) g.stop [] with
  | error x => rfl
  | ok q =>
    obtain ⟨k, attrs⟩ := q
    have hk0 : 0 ≤ k := by exact hk _ hr (Int.natCast_nonneg _)
    simp only [Except.map]
    have e1 : (((m.up j).stop : Nat) : Int) = j + (m.stop : Int) := by simp only [Mt.up]; omega
    rw [e1, sl_drop s.rawdata (Nat.le_of_lt hj) hk0 (by omega), sl0 (Nat.le_of_lt hj) (by omega)]
    generalize htag : lower ((g.group 1).getD []) = tag
    have st : ∀ (x : Option T) (y : T), Sim C md s.rawdata done log { s with starttagText := x, lasttag := y } := fun x y => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩
    have fin : ∀ (e : Ev) (md' : Md) (s' : PS Log), Sim C md' s.rawdata done (log ++ [(posOf done, e)]) s' →
        Gives C md s.rawdata done log j (.eat m.stop [e] md') (j + (m.stop : Int)) s' := fun e md' s' hs => .inr ⟨_, _, _, rfl, rfl, by omega, by omega, hs⟩
    generalize strip (sl (s.rawdata.drop j) k m.stop) = f
    by_cases f1 : f = cs ">"
    · have f2 : ¬ (f = cs "/>") := by rw [f1]; decide
      rw [if_neg (by simp [f1]), if_neg f2]
      simp only [if_pos f1]
      refine ((st _ _).recd _).mono fun _ s1 h1 => ?_
      have setm : ∀ (b : Bool), Does (setCdataModeB tag b) s1 (fun _ s' => Sim C ⟨if lower tag = cs "plaintext" then .eof else if b = true ∧ C.convert = false then .ampClose (lower tag) else .close (lower tag), some (lower tag), b⟩ s.rawdata done (log ++ [(posOf done, .starttag tag attrs)]) s')
          (fun _ => False) := by
        intro b
        unfold setCdataModeB
        does [h1.convert]
        by_cases p : lower tag = cs "plaintext"
        · simp only [p, if_true]; exact ⟨rfl, h1.2, h1.3, h1.4, h1.5, rfl, rfl, rfl, h1.9, h1.10, h1.11, h1.12, h1.13⟩
        · simp only [p, if_false]
          cases b <;> cases hcv : C.convert <;> simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_and, if_true, if_false, reduceCtorEq, and_self, and_true, and_false, false_and, Bool.false_eq_true] <;>
            exact ⟨hcv.symm, h1.2, h1.3, h1.4, h1.5, rfl, rfl, rfl, h1.9, h1.10, h1.11, h1.12, h1.13⟩
      have setg : ∀ (b : Bool) (md' : Md), md' = ⟨if lower tag = cs "plaintext" then .eof else if b = true ∧ C.convert = false then .ampClose (lower tag) else .close (lower tag), some (lower tag), b⟩ →
          Does ((leaf recorder).setCdataMode tag b) s1 (fun _ s' => Gives C md s.rawdata done log j (.eat m.stop [.starttag tag attrs] md') (j + (m.stop : Int)) s') (fun e => Tok.eat m.stop [.starttag tag attrs] md' = .fail e) := by
        intro b md' hmd
        exact (setm b).both (fun _ s' h => fin _ _ _ (hmd ▸ h)) fun _ h => h.elim
      rw [h1.cdata, h1.rcdata, h1.scripting]
      unfold modeAfter
      by_cases c1 : tag ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs
      · rw [if_pos (by simpa using c1), if_pos (.inl c1)]; exact setg false _ rfl
      rw [if_neg (by simpa using c1)]
      by_cases c2 : C.scripting = true ∧ tag = cs "noscript"
      · rw [if_pos (by simp [c2]), if_pos (.inr (.inl c2))]; exact setg false _ rfl
      rw [if_neg (by simpa using c2)]
      by_cases c3 : tag = cs "plaintext"
      · rw [if_pos c3, if_pos (.inr (.inr c3))]; exact setg false _ rfl
      have cn : ¬ (tag ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs ∨ (C.scripting = true ∧ tag = cs "noscript") ∨ tag = cs "plaintext") := by
        intro h; rcases h with h | h | h
        · exact c1 h
        · exact c2 h
        · exact c3 h
      rw [if_neg c3, if_neg cn]
      by_cases c4 : tag ∈ ["textarea", "title"].map cs
      · rw [if_pos (by simpa using c4), if_pos c4]; exact setg true _ rfl
      · rw [if_neg (by simpa using c4), if_neg c4]; exact fin _ _ _ h1
    · by_cases f2 : f = cs "/>"
      · rw [if_neg (by simp [f2]), if_pos f2]
        simp only [if_neg f1, if_pos f2]
        exact ((st _ _).recd _).mono fun _ s1 h1 => fin _ _ _ h1
      · rw [if_pos (by simp [f1, f2])]
        simp only [if_neg f1, if_neg f2]
        exact ((st _ _).recd _).mono fun _ s1 h1 => fin _ _ _ h1

theorem up_neg {k : Int} : (up j k < 0) = (k < 0) := by unfold up; split <;> simp <;> omega
theorem up_nn {k : Int} (h : ¬ k < 0) : up j k = j + k := if_neg h
theorem find_drop' (p : T) (hj : j ≤ raw.length) (a : Nat) : find raw p (j + (a : Int)) = up j (find (raw.drop j) p a) := find_drop raw p hj (Int.natCast_nonneg a)

/-- `find` for the end, and a call with what stands before it. -/
theorem upTo_gives (h : Sim C md raw done log s) (hj : j < raw.length) (p : T) (hp : p ≠ []) (a b : Nat) (ev : T → Ev) (hd : T → M Log Unit) (hh : ∀ t, hd t = recd (ev t)) :
    Does (if find raw p (j + (b : Int)) < 0 then pure (-1) else do hd (sl raw (j + (a : Int)) (find raw p (j + (b : Int)))); pure (find raw p (j + (b : Int)) + p.length)) s
      (Gives C md raw done log j (upTo md (raw.drop j) p a b ev)) (fun e => upTo md (raw.drop j) p a b ev = .fail e) := by
  have hb := find_bounds (t := raw.drop j) (p := p) (Int.natCast_nonneg b)
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  have hp1 : 0 < p.length := List.length_pos_iff.2 hp
  unfold upTo
  rw [find_drop' p (Nat.le_of_lt hj) b]
  simp only [up_neg]
  rw [does_ite]
  split
  · exact .inl ⟨rfl, by omega, h⟩
  · rename_i hn
    rw [up_nn hn, sl_drop raw (Nat.le_of_lt hj) (Int.natCast_nonneg a) (by omega), hh, does_bind]
    refine (h.recd _).mono fun _ s1 h1 => .inr ⟨_, _, _, rfl, ?_, ?_, ?_, h1⟩ <;> omega

theorem commentTok_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : startsAt (raw.drop j) (cs "<!--") 0 = true) :
    Does (parseCommentH (leaf recorder) j true) s (Gives C md raw done log j (commentTok md (raw.drop j))) (fun e => commentTok md (raw.drop j) = .fail e) := by
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  unfold parseCommentH commentTok
  rw [does_bind, does_get, h.raw, starts0 _ (Nat.le_of_lt hj), ho]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [rmatch_free rfl raw (Nat.le_of_lt hj) (by omega), rsearch_free rfl raw (Nat.le_of_lt hj) (by omega)]
  have e : ((rmatch commentabruptcloseRx (raw.drop j) 4).map (Mt.up j)).orElse (fun _ => (rsearch commentcloseRx' (raw.drop j) 4).map (Mt.up j)) =
      ((rmatch commentabruptcloseRx (raw.drop j) 4).orElse fun _ => rsearch commentcloseRx' (raw.drop j) 4).map (Mt.up j) := by
    cases rmatch commentabruptcloseRx (raw.drop j) 4 <;> rfl
  rw [e]
  have hb : ∀ m, ((rmatch commentabruptcloseRx (raw.drop j) 4).orElse fun _ => rsearch commentcloseRx' (raw.drop j) 4) = some m → m.start < m.stop ∧ m.stop ≤ (raw.drop j).length := by
    intro m hm
    cases h1 : rmatch commentabruptcloseRx (raw.drop j) 4 with
    | some x => rw [h1] at hm; cases hm
                have := rmatch_bounds h1; have hl : commentabruptcloseRx.least = 1 := rfl; omega
    | none => rw [h1] at hm
              have := rsearch_bounds hm; have hl : commentcloseRx'.least = 3 := rfl; omega
  cases hm : (rmatch commentabruptcloseRx (raw.drop j) 4).orElse fun _ => rsearch commentcloseRx' (raw.drop j) 4 with
  | none => exact .inl ⟨rfl, by omega, h⟩
  | some m =>
    have := hb m hm
    have e1 : (((m.up j).start : Nat) : Int) = j + (m.start : Int) := by simp only [Mt.up]; omega
    simp only [Option.map_some, if_true]
    rw [does_bind, e1, sl_drop raw (Nat.le_of_lt hj) (by omega) (by omega)]
    exact (h.recd _).mono fun _ s1 h1 => .inr ⟨m.stop, _, _, rfl, by simp only [Mt.up]; omega, by omega, by omega, h1⟩

theorem piTok_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : sl (raw.drop j) 0 2 = cs "<?") :
    Does (parsePiB (leaf recorder) j) s (Gives C md raw done log j (piTok md (raw.drop j))) (fun e => piTok md (raw.drop j) = .fail e) := by
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  unfold parsePiB piTok
  rw [does_bind, does_get, h.raw, sl0 (Nat.le_of_lt hj) (by omega), ho]
  simp only [ne_eq, not_true_eq_false, if_false]
  rw [rsearch_free rfl raw (Nat.le_of_lt hj) (by omega)]
  cases hm : rsearch picloseRx (raw.drop j) 2 with
  | none => exact .inl ⟨rfl, by omega, h⟩
  | some m =>
    have := rsearch_bounds hm; have hl : picloseRx.least = 1 := rfl
    have e1 : (((m.up j).start : Nat) : Int) = j + (m.start : Int) := by simp only [Mt.up]; omega
    simp only [Option.map_some]
    rw [does_bind, e1, sl_drop raw (Nat.le_of_lt hj) (by omega) (by omega)]
    exact (h.recd _).mono fun _ s1 h1 => .inr ⟨m.stop, _, _, rfl, by simp only [Mt.up]; omega, by omega, by omega, h1⟩

theorem bogus_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : sl (raw.drop j) 0 2 = cs "<!" ∨ sl (raw.drop j) 0 2 = cs "</") :
    Does (parseBogusCommentB (leaf recorder) j true) s (Gives C md raw done log j (upTo md (raw.drop j) [62] 2 2 .comment)) (fun e => upTo md (raw.drop j) [62] 2 2 .comment = .fail e) := by
  unfold parseBogusCommentB
  rw [does_bind, does_get, h.raw, sl0 (Nat.le_of_lt hj) (by omega)]
  rw [if_neg (by rcases ho with h | h <;> simp [h])]
  have := upTo_gives h hj [62] (by decide) 2 2 .comment (fun t => recd (.comment t)) fun _ => rfl
  have hb := find_bounds (t := raw) (p := [62]) (i := (j : Int) + 2) (by omega)
  have e : (find raw [62] (j + 2) = -1) = (find raw [62] (j + 2) < 0) := by
    simp only [eq_iff_iff]; omega
  simp only [e, if_true]
  exact this

theorem declTok_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : sl (raw.drop j) 0 2 = cs "<!") (hc : sl (raw.drop j) 0 4 ≠ cs "<!--") :
    Does (parseHtmlDeclarationB (mid recorder) j) s (Gives C md raw done log j (declTok C md (raw.drop j))) (fun e => declTok C md (raw.drop j) = .fail e) := by
  unfold parseHtmlDeclarationB declTok
  rw [does_bind, does_get, h.raw, sl0 (Nat.le_of_lt hj) (by omega), sl0 (Nat.le_of_lt hj) (by omega), sl0 (Nat.le_of_lt hj) (by omega), ho]
  rw [if_neg (by simp), if_neg hc, does_bind, does_get, h.support]
  by_cases c1 : sl (raw.drop j) 0 9 = cs "<![CDATA[" ∧ C.support = true
  · rw [if_pos (by simp [c1]), if_pos c1]
    exact upTo_gives h hj (cs "]]>") (by decide) 3 9 .unknown (fun t => recd (.unknown t)) fun _ => rfl
  rw [if_neg (by simpa using c1), if_neg c1]
  by_cases c2 : lower (sl (raw.drop j) 0 9) = cs "<!doctype"
  · rw [if_pos c2, if_pos c2]
    have := upTo_gives h hj [62] (by decide) 2 9 .decl (fun t => recd (.decl t)) fun _ => rfl
    have hb := find_bounds (t := raw) (p := [62]) (i := (j : Int) + 9) (by omega)
    have e : (find raw [62] (j + 9) = -1) = (find raw [62] (j + 9) < 0) := by
        simp only [eq_iff_iff]; omega
    simp only [e]
    exact this
  rw [if_neg c2, if_neg c2]
  exact bogus_gives h hj (.inl ho)

theorem endTok_gives (h : Sim C md raw done log s) (hj : j < raw.length) (ho : sl (raw.drop j) 0 2 = cs "</") :
    Does (parseEndtagB (mid recorder) j) s (Gives C md raw done log j (endTok md (raw.drop j))) (fun e => endTok md (raw.drop j) = .fail e) := by
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  have hf : find raw [62] (j + 2) = up j (find (raw.drop j) [62] 2) := find_drop' [62] (Nat.le_of_lt hj) 2
  unfold parseEndtagB endTok
  rw [does_bind, does_get, h.raw, sl0 (Nat.le_of_lt hj) (by omega), ho, rmatch0 rfl (Nat.le_of_lt hj), hf, sl_drop raw (Nat.le_of_lt hj) (by omega) (by omega)]
  rw [if_neg (by simp)]
  simp only [up_neg]
  by_cases c1 : find (raw.drop j) [62] 2 < 0
  · rw [if_pos c1, if_pos c1]; exact .inl ⟨rfl, by omega, h⟩
  rw [if_neg c1, if_neg c1]
  cases c2 : rmatch endtagopenRx (raw.drop j) 0 with
  | none =>
    simp only [Option.map_none, Option.isNone_none, Option.isSome_none, if_true, Bool.false_eq_true, if_false]
    by_cases c3 : sl (raw.drop j) 2 3 = cs ">"
    · rw [if_pos c3, if_pos c3]
      have : (2 : Int) < (raw.drop j).length := lt_of_sl (by omega) c3 (by decide)
      exact .inr ⟨3, [], md, rfl, rfl, by omega, by omega, by simpa using h⟩
    · rw [if_neg c3, if_neg c3]; exact bogus_gives h hj (.inr ho)
  | some x =>
    simp only [Option.map_some, Option.isNone_some, Option.isSome_some, if_true, Bool.false_eq_true, if_false]
    obtain ⟨c, r, hc, ha⟩ := end_alpha (t := raw.drop j) (by rw [c2]; rfl)
    obtain ⟨h1, h2⟩ := tag_match (t := raw.drop j) (a := 2) (c := c) (by rw [hc]; rfl) ha
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨w1, w2⟩ := whole_drop hj (by omega : 1 ≤ 2) hm
    have hg2 : rmatch tagfindRx raw (j + 2) = some (g.up j) := by
      have := rmatch_drop tagfindRx raw hj (a := ((2 : Nat) : Int)) (by omega)
      rw [hg] at this; exact this
    have w1 : rmatch locatetagendRx raw (j + 2) = some (m.up j) := w1
    have hb := rmatch_bounds hm
    have hl : locatetagendRx.least = 1 := rfl
    have ht : tagEnd (raw.drop j) 2 = if at? (raw.drop j) (m.stop - 1) = some 62 then some m.stop else none := by
      unfold tagEnd
      have hm' : rmatch locatetagendRx (raw.drop j) ((2 : Nat) : Int) = some m := hm
      rw [hm']
    have hg' : rmatch tagfindRx (raw.drop j) 2 = some g := hg
    simp only [w1, w2]
    rw [ht, hg']
    by_cases h62 : at? (raw.drop j) (m.stop - 1) = some 62
    · simp only [h62, ne_eq, not_true_eq_false, if_true, if_false, hg2]
      rw [does_bind]
      refine (h.recd _).mono fun _ s1 h1 => ?_
      show Does (clearCdataModeB >>= fun _ => _) _ _ _
      unfold clearCdataModeB
      does []
      exact .inr ⟨m.stop, _, _, rfl, by simp only [Mt.up]; omega, by omega, by omega, ⟨h1.1, h1.2, h1.3, h1.4, h1.5, rfl, rfl, rfl, h1.9, h1.10, h1.11, h1.12, h1.13⟩⟩
    · simp only [h62, ne_eq, not_false_eq_true, if_true, if_false]
      exact .inl ⟨rfl, by omega, h⟩
end

end PyLean.TextLibs.Hp
