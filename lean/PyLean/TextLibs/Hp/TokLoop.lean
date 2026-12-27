import PyLean.TextLibs.Hp.TokRun

/-! `goahead`, `feed` and `close` of the recording parser, and the function of `Tok.lean`. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

theorem calls_append : ∀ (a b : List Seg) (done : T), calls done (a ++ b) = calls done a ++ calls (done ++ (a.map (·.text)).flatten) b
  | [], b, done => by simp [calls]
  | s :: a, b, done => by simp [calls, calls_append a b, List.append_assoc]

variable {C : Cfg} {md : Md} {raw done : T} {log : Log} {s : PS Log}

theorem starts_len {t p : T} (h : startsAt t p 0 = true) : p.length ≤ t.length := by
  unfold startsAt slFrom clamp at h
  simpa using (List.isPrefixOf_iff_prefix.1 h).length_le

theorem starts_sl {t p : T} (h : startsAt t p 0 = true) : sl t 0 p.length = p := by
  have hl := starts_len h
  unfold startsAt slFrom clamp at h
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
  have hr : p ++ r = t := by simpa using hr
  subst hr
  unfold sl; rw [clamp_of (by omega), clamp_of (by omega)]
  have e : min ((p.length : Int)).toNat (p ++ r).length = p.length := by rw [List.length_append]; omega
  rw [e]; simp

/-- Where a pass ends in the text, and the state there. `more`: the loop goes on. -/
def After (C : Cfg) (raw done : T) (log : Log) (i : Nat) (r : Int ⊕ Int) (s' : PS Log) (o : List Seg × Md × T × Bool) : Prop :=
  ∃ k : Nat, ((o.2.2.2 = false ∧ r = .inr (k : Int)) ∨ (o.2.2.2 = true ∧ i < k ∧ (r = .inl (k : Int) ∨ (r = .inr (k : Int) ∧ k = raw.length)))) ∧ i ≤ k ∧ k ≤ raw.length ∧ raw.drop k = o.2.2.1 ∧ (raw.drop i).take (k - i) = (o.1.map (·.text)).flatten ∧
    Sim C o.2.1 raw (done ++ (o.1.map (·.text)).flatten) (log ++ calls done o.1) s'

/-- What stands at `j` in the text, as the end of a pass. -/
def EndAt (C : Cfg) (raw done : T) (log : Log) (j : Nat) (r : Int ⊕ Int) (s' : PS Log) (tok : Tok) (md : Md) : Prop := match tok with
  | .wait => r = .inr (j : Int) ∧ Sim C md raw done log s'
  | .fail _ => False
  | .eat n evs md' => (r = .inl ((j + n : Nat) : Int) ∨ (r = .inr ((j + n : Nat) : Int) ∧ j + n = raw.length)) ∧ 0 < n ∧ j + n ≤ raw.length ∧
      Sim C md' raw (done ++ (raw.drop j).take n) (log ++ evs.map (posOf done, ·)) s'

section
variable {j : Nat}

theorem slFrom0 (hj : j ≤ raw.length) (b : Nat) : slFrom raw (j + (b : Int)) = (raw.drop j).drop b := by
  rw [slFrom_drop raw hj (Int.natCast_nonneg b)]
  unfold slFrom
  rw [clamp_of (Int.natCast_nonneg b)]
  by_cases h : b ≤ (raw.drop j).length
  · congr 1; omega
  · rw [List.drop_eq_nil_of_le (as := raw.drop j) (i := b) (by omega), List.drop_eq_nil_of_le (by omega)]

theorem to_end (hj : j ≤ raw.length) : (raw.drop j).take (raw.length - j) = raw.drop j := List.take_of_length_le (by rw [List.length_drop]; omega)

theorem unfinished_does (h : Sim C md raw done log s) (hj : j < raw.length) (tok : Tok) (ho : openTok C md (raw.drop j) = some tok) {E : PyExc → Prop} :
    Does (gaUnfinished (mid2 recorder) raw j) s (fun _ s' => Sim C md raw done (log ++ (unfinished C (raw.drop j)).map (posOf done, ·)) s') E := by
  have hj' := Nat.le_of_lt hj
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  have nothing : Sim C md raw done (log ++ ([] : List Ev).map (posOf done, ·)) s := by simpa using h
  have s2 : slFrom raw (j + 2) = (raw.drop j).drop 2 := slFrom0 hj' 2
  have s3 : slFrom raw (j + 3) = (raw.drop j).drop 3 := slFrom0 hj' 3
  have hce : commentEnd raw j = j + commentEnd (raw.drop j) 0 := by
    unfold commentEnd
    have : slFrom raw ((j : Int) + 4) = slFrom (raw.drop j) (0 + 4) := slFrom_drop raw hj' (by omega)
    simp only [this, hlen]
    split
    · omega
    · split
      · omega
      · split <;> omega
  unfold gaUnfinished unfinished
  rw [rmatch0 rfl hj', starts0 _ hj', starts0 _ hj', starts0 _ hj', starts0 _ hj', starts0 _ hj', rmatch0 rfl hj', s2, s3, hce, sl0 hj' (by omega)]
  simp only [Option.isSome_map]
  by_cases c1 : (rmatch starttagopenRx (raw.drop j) 0).isSome = true
  · rw [if_pos c1, if_pos c1]; exact nothing
  rw [if_neg c1, if_neg c1]
  by_cases c2 : startsAt (raw.drop j) (cs "</") 0 = true
  · rw [if_pos c2, if_pos c2]
    by_cases c3 : (raw.drop j).length = 2
    · rw [if_pos (by omega), if_pos c3]
      have e : raw.drop j = cs "</" := by
        have := starts_sl c2
        have h2 : sl (raw.drop j) 0 ((cs "</").length : Nat) = raw.drop j := by
          have h4 : (cs "</").length = (raw.drop j).length := c3.symm
          rw [h4]; unfold sl; rw [clamp_of (by omega), clamp_of (by omega)]; simp
          exact to_end hj'
        rw [← h2]; exact this
      rw [e]; exact h.recd _
    rw [if_neg (by omega), if_neg c3]
    by_cases c4 : (rmatch endtagopenRx (raw.drop j) 0).isSome = true
    · rw [if_pos c4, if_pos c4]; exact nothing
    · rw [if_neg c4, if_neg c4]; exact h.recd _
  rw [if_neg c2, if_neg c2]
  by_cases c5 : startsAt (raw.drop j) (cs "<!--") 0 = true
  · rw [if_pos c5, if_pos c5]
    have h4 := starts_len c5
    have h4 : 4 ≤ (raw.drop j).length := h4
    have hcn : 0 ≤ commentEnd (raw.drop j) 0 := by
      unfold commentEnd; simp only []
      split
      · omega
      · split
        · omega
        · split <;> omega
    rw [sl_drop raw hj' (by omega) hcn]
    exact h.recd _
  rw [if_neg c5, if_neg c5, does_bind, does_get, h.support]
  by_cases c6 : startsAt (raw.drop j) (cs "<![CDATA[") 0 = true ∧ C.support = true
  · rw [if_pos (by simp [c6]), if_pos c6]; exact h.recd _
  rw [if_neg (by simpa using c6), if_neg c6]
  by_cases c7 : lower (sl (raw.drop j) 0 9) = cs "<!doctype"
  · rw [if_pos c7, if_pos c7]; exact h.recd _
  rw [if_neg c7, if_neg c7]
  by_cases c8 : startsAt (raw.drop j) (cs "<!") 0 = true
  · rw [if_pos c8, if_pos c8]; exact h.recd _
  rw [if_neg c8, if_neg c8]
  have c9 : startsAt (raw.drop j) (cs "<?") 0 = true := by
    unfold openTok at ho
    rw [if_neg c1, if_neg c2, if_neg c5] at ho
    split at ho
    · assumption
    · cases ho
  rw [if_pos c9]; exact h.recd _

theorem take4 {t : T} (h4 : sl t 0 4 = cs "<!--") : t.take 4 = cs "<!--" := by
  unfold sl at h4
  rw [clamp_of (by omega), clamp_of (by omega)] at h4
  by_cases hl4 : 4 ≤ t.length
  · have e4 : min ((4 : Int)).toNat t.length = 4 := by omega
    rw [e4] at h4; simpa using h4
  · have h5 := congrArg List.length h4
    have : (cs "<!--").length = 4 := rfl
    rw [List.length_drop, List.length_take, this] at h5
    omega

theorem markTok_does (e : Bool) (h : Sim C md raw done log s) (hj : j < raw.length) :
    Does (gaMarkup (mid2 recorder) raw e j) s (fun r s' => EndAt C raw done log j r s' (markTok C e md (raw.drop j)) md) (fun x => markTok C e md (raw.drop j) = .fail x) := by
  have hj' := Nat.le_of_lt hj
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  have after : ∀ (tok : Tok) (m : M Log Int), openTok C md (raw.drop j) = some tok → Does m s (Gives C md raw done log j tok) (fun x => tok = .fail x) →
      Does (m >>= fun k => if k < 0 then if (!e) = true then pure (.inr (j : Int)) else do
              gaUnfinished (mid2 recorder) raw j
              let i ← (mid2 recorder).updatepos j raw.length
              pure (.inl i)
            else do
              let i ← (mid2 recorder).updatepos j k
              pure (.inl i)) s (fun r s' => EndAt C raw done log j r s' (markTok C e md (raw.drop j)) md) (fun x => markTok C e md (raw.drop j) = .fail x) := by
    intro tok m ho hm
    unfold markTok; rw [ho, does_bind]
    refine hm.both (fun k s1 hg => ?_) fun x hx => by rw [hx]
    rcases hg with ⟨rfl, hk, h1⟩ | ⟨n, evs, md', rfl, rfl, hn, hn2, h1⟩
    · rw [if_pos hk]
      cases e with
      | false => exact ⟨rfl, h1⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        rw [does_bind]
        refine (unfinished_does h1 hj _ ho).mono fun _ s2 h2 => ?_
        rw [does_bind]
        refine (h2.move hj' (Nat.le_refl _)).mono fun k s3 h3 => ?_
        obtain ⟨rfl, h3⟩ := h3
        have e1 : j + (raw.length - j) = raw.length := by omega
        rw [hlen]
        exact ⟨.inl (by rw [e1]), by omega, by omega, h3⟩
    · rw [if_neg (by omega), does_bind]
      have e1 : ((j : Int) + n) = ((j + n : Nat) : Int) := by omega
      rw [e1]
      refine (h1.move (i := j) (j := j + n) (by omega) (by omega)).mono fun k s3 h3 => ?_
      obtain ⟨rfl, h3⟩ := h3
      have e2 : j + n - j = n := by omega
      rw [e2] at h3
      exact ⟨.inl rfl, hn, by omega, h3⟩
  unfold gaMarkup
  simp only []
  rw [rmatch0 rfl hj', starts0 _ hj', starts0 _ hj', starts0 _ hj', starts0 _ hj', Option.isSome_map]
  by_cases c1 : (rmatch starttagopenRx (raw.drop j) 0).isSome = true
  · rw [if_pos c1]; exact after _ _ (by unfold openTok; rw [if_pos c1]) (startTok_gives h hj c1)
  rw [if_neg c1]
  by_cases c2 : startsAt (raw.drop j) (cs "</") 0 = true
  · rw [if_pos c2]; exact after _ _ (by unfold openTok; rw [if_neg c1, if_pos c2]) (endTok_gives h hj (starts_sl c2))
  rw [if_neg c2]
  by_cases c3 : startsAt (raw.drop j) (cs "<!--") 0 = true
  · rw [if_pos c3]; exact after _ _ (by unfold openTok; rw [if_neg c1, if_neg c2, if_pos c3]) (commentTok_gives h hj c3)
  rw [if_neg c3]
  by_cases c4 : startsAt (raw.drop j) (cs "<?") 0 = true
  · rw [if_pos c4]; exact after _ _ (by unfold openTok; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]) (piTok_gives h hj (starts_sl c4))
  rw [if_neg c4]
  by_cases c5 : startsAt (raw.drop j) (cs "<!") 0 = true
  · rw [if_pos c5]
    refine after _ _ (by unfold openTok; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]) (declTok_gives h hj (starts_sl c5) fun h4 => c3 ?_)
    have := take4 h4
    unfold startsAt slFrom clamp
    simp only [Int.lt_irrefl, if_false, Int.toNat_zero, Nat.zero_min, List.drop_zero]
    exact List.isPrefixOf_iff_prefix.2 (this ▸ List.take_prefix 4 _)
  rw [if_neg c5]
  have ho : openTok C md (raw.drop j) = none := by unfold openTok; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5]
  unfold markTok; rw [ho]
  by_cases c6 : 1 < (raw.drop j).length ∨ e = true
  · rw [if_pos (by rcases c6 with h | h; exact .inl (by omega); exact .inr h)]
    simp only [if_pos c6]
    rw [does_bind]
    refine (h.recd _).mono fun _ s1 h1 => ?_
    rw [if_neg (by omega), does_bind]
    refine (h1.move (i := j) (j := j + 1) (by omega) (by omega)).mono fun k s3 h3 => ?_
    obtain ⟨rfl, h3⟩ := h3
    have e2 : j + 1 - j = 1 := by omega
    rw [e2] at h3
    exact ⟨.inl rfl, by omega, by omega, h3⟩
  · rw [if_neg (by intro h; rcases h with h | h; exact c6 (.inl (by omega)); exact c6 (.inr h))]
    simp only [if_neg c6]
    exact ⟨rfl, h⟩

theorem semi_drop {k : Nat} (hj : j ≤ raw.length) (hk : 1 ≤ k) : semiEnd raw ((j + k : Nat) : Int) = j + semiEnd (raw.drop j) k ∧ 0 ≤ semiEnd (raw.drop j) k ∧ semiEnd (raw.drop j) k ≤ k ∧ (k : Int) - 1 ≤ semiEnd (raw.drop j) k := by
  have e : (((j + k : Nat) : Int) - 1) = j + ((k : Int) - 1) := by omega
  have e2 : startsAt raw (cs ";") (((j + k : Nat) : Int) - 1) = startsAt (raw.drop j) (cs ";") ((k : Int) - 1) := by
    rw [e]; exact startsAt_drop raw _ hj (by omega)
  unfold semiEnd
  rw [e2]
  split <;> omega

/-- A move behind `j` and the end of the pass. -/
theorem step_does {n : Nat} {md' : Md} {evs : List Ev} {f : Int → Int ⊕ Int} {E : PyExc → Prop} (h : Sim C md' raw done (log ++ evs.map (posOf done, ·)) s) (hn : 0 < n) (hl : j + n ≤ raw.length)
    (hf : f = .inl ∨ (f = .inr ∧ j + n = raw.length)) :
    Does (do let i ← (mid2 recorder).updatepos j ((j + n : Nat) : Int); pure (f i)) s (fun r s' => EndAt C raw done log j r s' (.eat n evs md') md) E := by
  rw [does_bind]
  refine (h.move (i := j) (j := j + n) (by omega) hl).mono fun k s3 h3 => ?_
  obtain ⟨rfl, h3⟩ := h3
  have e2 : j + n - j = n := by omega
  rw [e2] at h3
  refine ⟨?_, hn, hl, h3⟩
  rcases hf with rfl | ⟨rfl, h⟩
  · exact .inl rfl
  · exact .inr ⟨rfl, h⟩

theorem charTok_does (e : Bool) (h : Sim C md raw done log s) (hj : j < raw.length) (ho : startsAt (raw.drop j) (cs "&#") 0 = true) :
    Does (gaCharref (mid2 recorder) raw e j) s (fun r s' => EndAt C raw done log j r s' (charTok e md (raw.drop j)) md) (fun x => charTok e md (raw.drop j) = .fail x) := by
  have hj' := Nat.le_of_lt hj
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  have h2 : 2 ≤ (raw.drop j).length := starts_len ho
  unfold gaCharref charTok
  rw [rmatch0 rfl hj', rmatch0 rfl hj', Option.isSome_map]
  cases hm : rmatch charrefRx (raw.drop j) 0 with
  | some m =>
    have hb := rmatch_bounds hm
    have hl : charrefRx.least = 4 := rfl
    obtain ⟨k1, k2, k3, k4⟩ := semi_drop (raw := raw) (k := m.stop) hj' (by omega)
    have e0 : m.start = 0 := by have := hb.1; omega
    have e1 : (((m.up j).start : Nat) : Int) = j + 0 := by simp only [Mt.up]; omega
    have e2 : (m.up j).stop = j + m.stop := by simp only [Mt.up]; omega
    simp only [Option.map_some]
    rw [e1, e2, k1, Int.natCast_add, sl_drop raw hj' (by omega) (by omega)]
    rw [does_bind]
    refine (h.recd _).mono fun _ s1 h1 => ?_
    have e3 : (j : Int) + semiEnd (raw.drop j) m.stop = ((j + (semiEnd (raw.drop j) m.stop).toNat : Nat) : Int) := by omega
    rw [e3]
    exact step_does h1 (by omega) (by omega) (.inl rfl)
  | none =>
    simp only [Option.map_none]
    by_cases c1 : (rmatch incompleteCharrefRx (raw.drop j) 0).isSome = true
    · rw [if_pos c1]; simp only [if_pos c1]
      cases e with
      | false => exact ⟨rfl, h⟩
      | true =>
        simp only [if_true]
        have s2 : slFrom raw (j + 2) = (raw.drop j).drop 2 := slFrom0 hj' 2
        rw [does_bind, s2]
        refine (h.recd _).mono fun _ s1 h1 => ?_
        have e1 : ((raw.length : Nat) : Int) = ((j + (raw.drop j).length : Nat) : Int) := by omega
        rw [e1]
        exact step_does h1 (by omega) (by omega) (.inr ⟨rfl, by omega⟩)
    · rw [if_neg c1]; simp only [if_neg c1]
      by_cases c2 : 3 < (raw.drop j).length
      · rw [if_pos (by omega)]; simp only [if_pos c2]
        rw [does_bind]
        refine (h.recd _).mono fun _ s1 h1 => ?_
        exact step_does (n := 2) h1 (by omega) (by omega) (.inl rfl)
      · rw [if_neg (by omega)]; simp only [if_neg c2]; exact ⟨rfl, h⟩

theorem entTok_does (e : Bool) (h : Sim C md raw done log s) (hj : j < raw.length) :
    Does (gaEntityref (mid2 recorder) raw e j) s (fun r s' => EndAt C raw done log j r s' (entTok e md (raw.drop j)) md) (fun x => entTok e md (raw.drop j) = .fail x) := by
  have hj' := Nat.le_of_lt hj
  have hlen : (raw.drop j).length = raw.length - j := List.length_drop ..
  unfold gaEntityref entTok
  rw [rmatch0 rfl hj', rmatch0 rfl hj', Option.isSome_map]
  cases hm : rmatch entityrefRx (raw.drop j) 0 with
  | some m =>
    have hb := rmatch_bounds hm
    have hl : entityrefRx.least = 3 := rfl
    obtain ⟨k1, k2, k3, k4⟩ := semi_drop (raw := raw) (k := m.stop) hj' (by omega)
    have e2 : (m.up j).stop = j + m.stop := by simp only [Mt.up]; omega
    have e4 : (m.up j).group 1 = m.group 1 := rfl
    simp only [Option.map_some]
    rw [e2, e4, k1, does_bind]
    refine (h.recd _).mono fun _ s1 h1 => ?_
    have e3 : (j : Int) + semiEnd (raw.drop j) m.stop = ((j + (semiEnd (raw.drop j) m.stop).toNat : Nat) : Int) := by omega
    rw [e3]
    exact step_does h1 (by omega) (by omega) (.inl rfl)
  | none =>
    simp only [Option.map_none]
    by_cases c1 : (rmatch incompleteRx (raw.drop j) 0).isSome = true
    · rw [if_pos c1]; simp only [if_pos c1]
      cases e with
      | false => exact ⟨rfl, h⟩
      | true =>
        simp only [if_true]
        have s2 : slFrom raw (j + 1) = (raw.drop j).drop 1 := slFrom0 hj' 1
        rw [does_bind, s2]
        refine (h.recd _).mono fun _ s1 h1 => ?_
        have e1 : ((raw.length : Nat) : Int) = ((j + (raw.drop j).length : Nat) : Int) := by omega
        rw [e1]
        exact step_does h1 (by omega) (by omega) (.inr ⟨rfl, by omega⟩)
    · rw [if_neg c1]; simp only [if_neg c1]
      by_cases c2 : 1 < (raw.drop j).length
      · rw [if_pos (by omega)]; simp only [if_pos c2]
        rw [does_bind]
        refine (h.recd _).mono fun _ s1 h1 => ?_
        exact step_does (n := 1) h1 (by omega) (by omega) (.inl rfl)
      · rw [if_neg (by omega)]; simp only [if_neg c2]; exact ⟨rfl, h⟩

theorem thing_does (e : Bool) (h : Sim C md raw done log s) (hj : j < raw.length) :
    Does (if startsAt raw (cs "<") j then gaMarkup (mid2 recorder) raw e j
      else if startsAt raw (cs "&#") j then gaCharref (mid2 recorder) raw e j
      else if startsAt raw (cs "&") j then gaEntityref (mid2 recorder) raw e j
      else assertErr "interesting.search() lied") s (fun r s' => EndAt C raw done log j r s' (thing C e md (raw.drop j)) md) (fun x => thing C e md (raw.drop j) = .fail x) := by
  have hj' := Nat.le_of_lt hj
  unfold thing
  rw [starts0 _ hj', starts0 _ hj', starts0 _ hj']
  by_cases c1 : startsAt (raw.drop j) (cs "<") 0 = true
  · rw [if_pos c1]; simp only [if_pos c1]; exact markTok_does e h hj
  rw [if_neg c1]; simp only [if_neg c1]
  by_cases c2 : startsAt (raw.drop j) (cs "&#") 0 = true
  · rw [if_pos c2]; simp only [if_pos c2]; exact charTok_does e h hj c2
  rw [if_neg c2]; simp only [if_neg c2]
  by_cases c3 : startsAt (raw.drop j) (cs "&") 0 = true
  · rw [if_pos c3]; simp only [if_pos c3]; exact entTok_does e h hj
  · rw [if_neg c3]; simp only [if_neg c3]; rfl
end

/-- A piece of data. -/
theorem data_does (h : Sim C md raw done log s) (t : T) :
    Does (gaData (mid2 recorder) t) s (fun _ s' => ∃ d, dataSeg C md t = .ok d ∧ d.text = t ∧ Sim C md raw done (log ++ d.evs.map (posOf done, ·)) s') (fun x => dataSeg C md t = .error x) := by
  unfold gaData dataSeg
  rw [does_bind, does_get, h.convert, h.esc]
  by_cases c : C.convert = true ∧ md.esc = true
  · rw [if_pos (by simp [c])]; simp only [if_pos c]
    rw [does_bind, does_lift]
    cases Html.unescape t with
    | error x => rfl
    | ok u => exact (h.recd _).mono fun _ s1 h1 => ⟨_, rfl, rfl, h1⟩
  · rw [if_neg (by simpa using c)]; simp only [if_neg c]
    exact (h.recd _).mono fun _ s1 h1 => ⟨_, rfl, rfl, h1⟩

theorem dataEnd_state (h : Sim C md raw done log s) (t : T) : dataLen C md t = (dataEnd t s 0).map Int.toNat := by
  unfold dataLen dataEnd cdataOn
  rw [h.convert, h.elem, h.int]

theorem dataEnd_le (t : T) (s : PS Log) (j : Int) (h : dataEnd t s 0 = some j) : j ≤ t.length := by
  unfold dataEnd at h
  have b := find_bounds (t := t) (p := [60]) (Int.le_refl 0)
  simp only [] at h
  split at h
  · split at h
    · split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · cases h
    · cases h; omega
  · split at h
    · rename_i m hm; cases h; have := rsearch_bounds hm; omega
    · split at h
      · cases h
      · cases h; omega

theorem pass_does (e : Bool) {i : Nat} (h : Sim C md raw done log s) (hi : i < raw.length) :
    Does (gaPass (mid2 recorder) raw e i) s (fun r s' => ∃ o, pass C e md (raw.drop i) = .ok o ∧ After C raw done log i r s' o) (fun x => pass C e md (raw.drop i) = .error x) := by
  have hi' := Nat.le_of_lt hi
  have hlen : (raw.drop i).length = raw.length - i := List.length_drop ..
  have ht : Does (gaText raw i) s (fun r s' => r = dataEnd raw s i ∧ s' = s) (fun x => pass C e md (raw.drop i) = .error x) := by
    unfold Does; rw [gaText_run]; exact ⟨rfl, rfl⟩
  unfold gaPass
  simp only []
  rw [if_pos (by omega), does_bind]
  refine ht.mono fun r s1 hr => ?_
  obtain ⟨rfl, rfl⟩ := hr
  rw [dataEnd_drop raw s1 hi]
  unfold pass
  rw [dataEnd_state h]
  cases hd : dataEnd (raw.drop i) s1 0 with
  | none => exact ⟨_, rfl, i, .inl ⟨rfl, rfl⟩, Nat.le_refl _, hi', rfl, by simp, by simpa [calls] using h⟩
  | some d =>
    have h1 := dataEnd_ge (raw.drop i) s1 0 (Int.le_refl 0) (by omega) d hd
    have h2 := dataEnd_le _ _ _ hd
    obtain ⟨n, rfl⟩ : ∃ n : Nat, d = n := ⟨d.toNat, by omega⟩
    simp only [Option.map_some, Int.toNat_natCast]
    have ecast : (i : Int) + n = ((i + n : Nat) : Int) := by omega
    have hdd : (raw.drop i).drop n = raw.drop (i + n) := List.drop_drop ..
    -- behind the data
    have rest : ∀ (ds : List Seg) (s : PS Log), (ds.map (·.text)).flatten = (raw.drop i).take n → Sim C md raw done (log ++ calls done ds) s →
        Does (do
          let i ← (mid2 recorder).updatepos i ((i + n : Nat) : Int)
          if i = raw.length then return .inr i
          else if startsAt raw (cs "<") i then gaMarkup (mid2 recorder) raw e i
          else if startsAt raw (cs "&#") i then gaCharref (mid2 recorder) raw e i
          else if startsAt raw (cs "&") i then gaEntityref (mid2 recorder) raw e i
          else assertErr "interesting.search() lied") s
          (fun r s' => ∃ o, (if raw.drop (i + n) = [] then (.ok (ds, md, [], false) : Py _) else match thing C e md (raw.drop (i + n)) with
            | .wait => .ok (ds, md, raw.drop (i + n), false)
            | .fail x => .error x
            | .eat k evs md' => .ok (ds ++ [⟨(raw.drop (i + n)).take k, evs⟩], md', (raw.drop (i + n)).drop k, true)) = .ok o ∧ After C raw done log i r s' o)
          (fun x => (if raw.drop (i + n) = [] then (.ok (ds, md, [], false) : Py _) else match thing C e md (raw.drop (i + n)) with
            | .wait => .ok (ds, md, raw.drop (i + n), false)
            | .fail x => .error x
            | .eat k evs md' => .ok (ds ++ [⟨(raw.drop (i + n)).take k, evs⟩], md', (raw.drop (i + n)).drop k, true)) = .error x) := by
      intro ds s hds hs
      rw [does_bind]
      refine (hs.move (i := i) (j := i + n) (by omega) (by omega)).mono fun k s2 hk => ?_
      obtain ⟨rfl, hs2⟩ := hk
      have e2 : i + n - i = n := by omega
      rw [e2, ← hds] at hs2
      by_cases hend : i + n = raw.length
      · have hnil : raw.drop (i + n) = [] := List.drop_eq_nil_of_le (by omega)
        rw [if_pos (by omega)]
        simp only [if_pos hnil]
        exact ⟨_, rfl, i + n, .inl ⟨rfl, rfl⟩, by omega, by omega, hnil, by rw [e2]; exact hds.symm, hs2⟩
      · have hnil : raw.drop (i + n) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        rw [if_neg (by omega)]
        simp only [if_neg hnil]
        refine (thing_does e hs2 (by omega)).both (fun r s3 h3 => ?_) fun x hx => by rw [hx]
        cases htk : thing C e md (raw.drop (i + n)) with
        | wait =>
          rw [htk] at h3
          exact ⟨_, rfl, i + n, .inl ⟨rfl, h3.1⟩, by omega, by omega, rfl, by rw [e2]; exact hds.symm, h3.2⟩
        | fail x => rw [htk] at h3; exact h3.elim
        | eat k evs md' =>
          rw [htk] at h3
          obtain ⟨h4, h5, h6, h7⟩ := h3
          have hd2 : (raw.drop (i + n)).drop k = raw.drop (i + n + k) := List.drop_drop ..
          have hsim : Sim C md' raw (done ++ ((ds ++ [(⟨(raw.drop (i + n)).take k, evs⟩ : Seg)]).map (·.text)).flatten) (log ++ calls done (ds ++ [⟨(raw.drop (i + n)).take k, evs⟩])) s3 := by
            rw [calls_append]
            simpa [calls, List.append_assoc] using h7
          have htk2 : (raw.drop i).take (i + n + k - i) = ((ds ++ [(⟨(raw.drop (i + n)).take k, evs⟩ : Seg)]).map (·.text)).flatten := by
            have e3 : i + n + k - i = n + k := by omega
            rw [e3, List.take_add, hdd, List.map_append, List.flatten_append, hds]; simp
          exact ⟨_, rfl, i + n + k, .inr ⟨rfl, by omega, h4⟩, by omega, h6, hd2.symm, htk2, hsim⟩
    have hdl : (raw.drop i).take n = [] ↔ n = 0 := by
      constructor
      · intro h; have := congrArg List.length h; rw [List.length_take] at this; simp only [List.length_nil] at this; omega
      · rintro rfl; rfl
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by omega), ecast]
      simp only [if_true, hdd]
      exact rest [] s1 rfl (by simpa [calls] using h)
    · rw [if_pos (by omega), does_bind, ecast]
      simp only [if_neg hn, hdd]
      have hsl : sl raw i ((i + n : Nat) : Int) = (raw.drop i).take n := by
        rw [sl_nat raw i (i + n) (by omega) (by omega)]; congr 1; omega
      rw [hsl]
      refine (data_does h _).both (fun _ s2 h3 => ?_) fun x hx => by rw [hx]; rfl
      obtain ⟨d, hd1, hd2, hd3⟩ := h3
      rw [hd1]
      exact rest [d] s2 (by simp [hd2]) (by simpa [calls] using hd3)

/-- The loop, from `i` on. -/
theorem passes_does (e : Bool) : ∀ (n f : Nat) (i : Nat) (md : Md) (done : T) (log : Log) (s : PS Log), Sim C md raw done log s → i ≤ raw.length → raw.length - i < n → raw.length - i < f →
    Does (whileX (gaPass (mid2 recorder) raw e) f i) s (fun k s' => ∃ segs md' r, passes C e n md (raw.drop i) = .ok (segs, md', r) ∧ ∃ k' : Nat, k = (k' : Int) ∧ k' ≤ raw.length ∧ raw.drop k' = r ∧
      raw.drop i = (segs.map (·.text)).flatten ++ r ∧ Sim C md' raw (done ++ (segs.map (·.text)).flatten) (log ++ calls done segs) s') (fun x => passes C e n md (raw.drop i) = .error x)
  | 0, _, _, _, _, _, _, _, _, h, _ => by omega
  | _, 0, _, _, _, _, _, _, _, _, h => by omega
  | n + 1, f + 1, i, md, done, log, s, h, hi, hn, hf => by
    rw [whileX, does_bind, passes]
    by_cases hend : i = raw.length
    · subst hend
      have hnil : raw.drop raw.length = [] := List.drop_length
      rw [if_pos hnil]
      have hg : gaPass (mid2 recorder) raw e raw.length s = (.ok (.inr (raw.length : Int)), s) := by
        unfold gaPass; simp only []; rw [if_neg (by omega)]; rfl
      unfold Does; rw [hg]
      exact ⟨_, _, _, rfl, raw.length, rfl, Nat.le_refl _, hnil, by rw [hnil]; rfl, by simpa [calls] using h⟩
    · have hnil : raw.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [if_neg hnil]
      refine (pass_does e h (by omega)).both (fun r s1 hr => ?_) fun x hx => by rw [hx]
      obtain ⟨⟨segs, md', r', more⟩, ho, k, hk, hik, hkl, hdr, htk, hs⟩ := hr
      rw [ho]
      simp only [] at hk hdr htk hs
      have hsplit : raw.drop i = (segs.map (·.text)).flatten ++ r' := by
        rw [← htk, ← hdr]
        conv => lhs; rw [← List.take_append_drop (k - i) (raw.drop i)]
        rw [List.drop_drop]; congr 2; omega
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hk⟩
      · exact ⟨_, _, _, rfl, k, rfl, hkl, hdr, hsplit, hs⟩
      · simp only []
        rcases hk with rfl | ⟨rfl, rfl⟩
        · have ih := passes_does e n f k md' _ _ s1 hs hkl (by omega) (by omega)
          rw [hdr] at ih
          refine ih.both (fun q s2 hq => ?_) fun x hx => by rw [hx]
          obtain ⟨segs2, md2, r2, h1, k2, h2, h3, h4, h5, h6⟩ := hq
          rw [h1]
          refine ⟨_, _, _, rfl, k2, h2, h3, h4, ?_, ?_⟩
          · rw [hsplit, h5]; simp
          · rw [calls_append]; simpa [List.append_assoc] using h6
        · have hr' : r' = [] := by rw [← hdr]; exact List.drop_length
          subst hr'
          have hp : passes C e n md' [] = .ok ([], md', []) := by
            cases n with
            | zero => omega
            | succ n => rw [passes, if_pos rfl]
          rw [hp]
          exact ⟨_, _, _, rfl, raw.length, rfl, Nat.le_refl _, List.drop_length, by simpa using hsplit, by simpa using hs⟩

theorem setRaw (h : Sim C md raw done log s) (r : T) : Sim C md r done log { s with rawdata := r } :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, rfl, h.12, h.13⟩

theorem slFrom_nat (t : T) (k : Nat) (hk : k ≤ t.length) : slFrom t k = t.drop k := by
  unfold slFrom; rw [clamp_of (by omega)]; congr 1; omega

/-- `goahead` -/
theorem go_does (e : Bool) (h : Sim C md raw done log s) :
    Does ((html recorder).goahead e) s (fun _ s' => ∃ segs md' r, go C e md raw = .ok (segs, md', r) ∧ raw = (segs.map (·.text)).flatten ++ r ∧
      Sim C md' r (done ++ (segs.map (·.text)).flatten) (log ++ calls done segs) s') (fun x => go C e md raw = .error x) := by
  show Does (goaheadB (mid2 recorder) (enough s) e) s _ _
  unfold goaheadB enough
  rw [does_bind, does_get, h.raw]
  simp only []
  rw [does_bind]
  have hp := passes_does e (raw.length + 1) (raw.length + 2) 0 md done log s h (Nat.zero_le _) (by omega) (by omega)
  rw [List.drop_zero] at hp
  unfold go
  refine hp.both (fun k s1 hk => ?_) fun x hx => by rw [hx]
  obtain ⟨segs, md', r, h1, k, rfl, h3, h4, h5, h6⟩ := hk
  rw [h1, does_ite]
  simp only []
  by_cases c : e = true ∧ r ≠ []
  · have hlt : k < raw.length := by
      rcases Nat.lt_or_ge k raw.length with h | h
      · exact h
      · exact absurd (h4 ▸ List.drop_eq_nil_of_le h) c.2
    rw [if_pos ⟨c.1, by omega⟩, if_pos c, does_bind]
    have hsl : sl raw k raw.length = r := by
      rw [sl_nat raw k raw.length (Nat.le_refl _) h3, ← h4]; exact List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [hsl]
    refine (data_does h6 r).both (fun _ s2 h7 => ?_) fun x hx => by rw [hx]
    obtain ⟨d, hd1, hd2, hd3⟩ := h7
    rw [hd1, does_bind]
    refine (hd3.move h3 (Nat.le_refl _)).mono fun q s3 h8 => ?_
    obtain ⟨rfl, h8⟩ := h8
    rw [does_put]
    refine ⟨_, _, _, rfl, by simp [h5, hd2], ?_⟩
    have hr : slFrom raw raw.length = [] := by rw [slFrom_nat _ _ (Nat.le_refl _)]; exact List.drop_length
    have ht : (raw.drop k).take (raw.length - k) = r := by rw [← h4]; exact List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [hr]
    rw [ht] at h8
    have := setRaw h8 []
    rw [calls_append]
    simpa [calls, hd2, List.append_assoc] using this
  · have hcond : ¬ (e = true ∧ (k : Int) < raw.length) := by
      rintro ⟨h, hlt⟩
      refine c ⟨h, fun hr => ?_⟩
      have := congrArg List.length h4; rw [hr, List.length_drop] at this; simp at this; omega
    rw [if_neg hcond, if_neg c, does_bind, does_pure, does_put, slFrom_nat _ _ h3, h4]
    exact ⟨_, _, _, rfl, h5, setRaw h6 _⟩

theorem go_end {t r : T} {segs : List Seg} {md' : Md} (h : go C true md t = .ok (segs, md', r)) : r = [] := by
  unfold go at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · rename_i hc; cases h; simpa using hc

/-- The recording parser between two calls. -/
structure QSim (C : Cfg) (q : Q) (done : T) (log : Log) (s : PS Log) : Prop where
  sim : Sim C q.md q.raw done log { s with pending := [], pendingLen := 0 }
  pend : s.pending.flatten = q.pend
  plen : s.pendingLen = q.pend.length
  thr : s.threshold = q.thr

theorem feed_does {q : Q} (h : QSim C q done log s) (d : T) :
    Does (feedB (html recorder) d) s (fun _ s' => ∃ segs q', feedQ C q d = .ok (segs, q') ∧ q.raw ++ q.pend ++ d = (segs.map (·.text)).flatten ++ q'.raw ++ q'.pend ∧
      QSim C q' (done ++ (segs.map (·.text)).flatten) (log ++ calls done segs) s') (fun x => feedQ C q d = .error x) := by
  unfold feedB feedQ
  does [h.plen]
  rw [h.thr]
  by_cases c : (q.pend ++ d).length < q.thr
  · have c' : (q.pend.length : Int) + d.length < q.thr := by rw [List.length_append] at c; omega
    rw [if_pos c', if_pos c]
    exact ⟨_, _, rfl, by simp, ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8, by simpa using h.1.9, by simpa [calls] using h.1.10, h.1.11, rfl, rfl⟩,
      by simp [h.pend], by simp, by simp⟩
  · have c' : ¬ ((q.pend.length : Int) + d.length < q.thr) := by rw [List.length_append] at c; omega
    rw [if_neg c', if_neg c]
    have main : ∀ s1 : PS Log, Sim C q.md (q.raw ++ q.pend ++ d) done log s1 → Does ((html recorder).goahead false >>= fun _ => get (·.rawdata) >>= fun r =>
        if r.length < s1.rawdata.length then put fun s => { s with threshold := 1 } else put fun s => { s with threshold := s.rawdata.length }) s1
        (fun _ s' => ∃ segs q', (match go C false q.md (q.raw ++ q.pend ++ d) with
          | .error x => (.error x : Py (List Seg × Q))
          | .ok (segs, md, r) => .ok (segs, ⟨md, r, [], if r.length < (q.raw ++ q.pend ++ d).length then 1 else r.length⟩)) = .ok (segs, q') ∧
          q.raw ++ q.pend ++ d = (segs.map (·.text)).flatten ++ q'.raw ++ q'.pend ∧ QSim C q' (done ++ (segs.map (·.text)).flatten) (log ++ calls done segs) s')
        (fun x => (match go C false q.md (q.raw ++ q.pend ++ d) with
          | .error x => (.error x : Py (List Seg × Q))
          | .ok (segs, md, r) => .ok (segs, ⟨md, r, [], if r.length < (q.raw ++ q.pend ++ d).length then 1 else r.length⟩)) = .error x) := by
      intro s1 h1
      rw [does_bind]
      refine (go_does false h1).both (fun _ s2 h2 => ?_) fun x hx => by rw [hx]
      obtain ⟨segs, md', r, g1, g2, g3⟩ := h2
      rw [g1, does_bind, does_get, g3.raw, h1.raw, does_ite, does_put, does_put]
      have g4 : ∀ x, Sim C md' r (done ++ (segs.map (·.text)).flatten) (log ++ calls done segs) { s2 with threshold := x, pending := [], pendingLen := 0 } := fun x =>
        ⟨g3.1, g3.2, g3.3, g3.4, g3.5, g3.6, g3.7, g3.8, g3.9, g3.10, g3.11, rfl, rfl⟩
      split <;> rename_i hlt
      · exact ⟨_, _, rfl, by simpa using g2, g4 _, by simp [g3.pend], by simp [g3.plen], by simp only [if_pos hlt]; rfl⟩
      · exact ⟨_, _, rfl, by simpa using g2, g4 _, by simp [g3.pend], by simp [g3.plen], by simp only [g3.raw, if_neg hlt]⟩
    by_cases hp : s.pending = []
    · rw [if_pos hp]
      have hq : q.pend = [] := by rw [← h.pend, hp]; rfl
      have key := main { s with rawdata := s.rawdata ++ d, pendingLen := 0 } ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8, h.1.9, h.1.10, (by
        have : s.rawdata = q.raw := h.1.11
        simp [this, hq]), hp, rfl⟩
      simp only [does_bind, does_ite, does_get, does_put] at key
      rw [h.thr] at key; exact key
    · rw [if_neg hp]
      have key := main { s with pending := [], rawdata := s.rawdata ++ (s.pending ++ [d]).flatten, pendingLen := 0 } ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8, h.1.9, h.1.10, (by
        have : s.rawdata = q.raw := h.1.11
        simp [this, h.pend]), rfl, rfl⟩
      simp only [does_bind, does_ite, does_get, does_put] at key
      rw [h.thr] at key; exact key

theorem close_does {q : Q} (h : QSim C q done log s) :
    Does (closeB (html recorder)) s (fun _ s' => ∃ segs, closeQ C q = .ok segs ∧ q.raw ++ q.pend = (segs.map (·.text)).flatten ∧ s'.u = log ++ calls done segs) (fun x => closeQ C q = .error x) := by
  have main : ∀ s1 : PS Log, Sim C q.md (q.raw ++ q.pend) done log s1 → Does ((html recorder).goahead true) s1
      (fun _ s' => ∃ segs, closeQ C q = .ok segs ∧ q.raw ++ q.pend = (segs.map (·.text)).flatten ∧ s'.u = log ++ calls done segs) (fun x => closeQ C q = .error x) := by
    intro s1 h1
    refine (go_does true h1).both (fun _ s2 h2 => ?_) fun x hx => by unfold closeQ; rw [hx]; rfl
    obtain ⟨segs, md', r, g1, g2, g3⟩ := h2
    have hr : r = [] := go_end g1
    refine ⟨segs, by unfold closeQ; rw [g1]; rfl, by rw [g2, hr, List.append_nil], g3.log⟩
  have hraw : s.rawdata = q.raw := h.1.11
  unfold closeB
  does []
  by_cases hp : s.pending = []
  · rw [if_neg (by simp [hp])]
    have hq : q.pend = [] := by rw [← h.pend, hp]; rfl
    exact main s ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8, h.1.9, h.1.10, by simp [hraw, hq], hp, by rw [h.plen, hq]; rfl⟩
  · rw [if_pos hp]
    exact main _ ⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6, h.1.7, h.1.8, h.1.9, h.1.10, by simp [hraw, h.pend], rfl, rfl⟩

/-- `feed` with each of the texts, and `close`. -/
def feeds {U : Type} (S : Meths U) : List T → M U Unit
  | [] => closeB S
  | d :: ds => feedB S d >>= fun _ => feeds S ds

theorem feeds_does : ∀ (ds : List T) (q : Q) (done : T) (log : Log) (s : PS Log), QSim C q done log s →
    Does (feeds (html recorder) ds) s (fun _ s' => ∃ segs, feedAll C q ds = .ok segs ∧ q.raw ++ q.pend ++ ds.flatten = (segs.map (·.text)).flatten ∧ s'.u = log ++ calls done segs)
      (fun x => feedAll C q ds = .error x)
  | [], q, done, log, s, h => (close_does h).mono fun _ _ h => by rw [feedAll]; simpa using h
  | d :: ds, q, done, log, s, h => by
    rw [feeds, does_bind, feedAll]
    refine (feed_does h d).both (fun _ s1 h1 => ?_) fun x hx => by rw [hx]
    obtain ⟨segs, q', g1, g2, g3⟩ := h1
    rw [g1]
    refine (feeds_does ds q' _ _ s1 g3).both (fun _ s2 h2 => ?_) fun x hx => by simp only [hx]; rfl
    obtain ⟨segs2, k1, k2, k3⟩ := h2
    refine ⟨segs ++ segs2, by simp only [k1]; rfl, ?_, by rw [k3, calls_append, List.append_assoc]⟩
    rw [List.map_append, List.flatten_append, ← k2, List.flatten_cons, ← List.append_assoc, g2]
    simp [List.append_assoc]

/-- A new parser with these settings, whose handlers record, fed with the texts and closed. -/
def record (C : Cfg) (ds : List T) : M Log Unit := do
  initB (html recorder) C.convert C.scripting
  setSupportCdata C.support
  feeds (html recorder) ds

/-- It does what the function `feedAll` says, with the same exception; its pieces are the text; and each call is made at the beginning of its piece. -/
theorem record_does (C : Cfg) (ds : List T) (s : PS Log) (h1 : s.cdataElements = ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs)
    (h2 : s.rcdataElements = ["textarea", "title"].map cs) :
    Does (record C ds) s (fun _ s' => ∃ segs, feedAll C {} ds = .ok segs ∧ ds.flatten = (segs.map (·.text)).flatten ∧ s'.u = s.u ++ calls [] segs)
      (fun x => feedAll C {} ds = .error x) := by
  unfold record initB baseInit
  does []
  rw [if_neg (by decide)]
  show Does resetB _ _ _
  unfold resetB baseReset setSupportCdata
  does []
  have := feeds_does (C := C) ds {} [] s.u
  refine (this _ ?_).mono fun _ _ h => by simpa using h
  exact ⟨⟨rfl, rfl, rfl, h1, h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end PyLean.TextLibs.Hp
