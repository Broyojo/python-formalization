import PyLean.CoreLibs.TraceMod.Write

/-! Lib/trace.py: `write_results` has its law, the law has one solution, and wrong functions. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

section
variable {ω : Type} (W : Disk ω)
theorem then_conv {α β : Type} {m : M ω α} {k : α → M ω β} {w : ω} {x : R β × ω} {P : α → ω → Prop} (h : Then x m w P) (hk : ∀ a v, P a v → x = k a v) : x = (m >>= k) w := by
  rcases hm : m w with ⟨e | a, v⟩
  · exact (h.1 _ _ hm).trans (bind_err m k hm).symm
  · exact (hk _ _ (h.2 _ _ hm)).trans (bind_ok m k hm).symm
theorem finish_conv (a : WArgs) (name : Txt) (hit : Dict Int Int) (sums : Sums) (dir module : Txt) (x : R Sums × ω) (u : ω) (h : Finish W a name hit sums dir module x u) : x = finish W a name hit sums (dir, module) u := by
  refine then_conv h fun m v h => then_conv h fun l v h => ?_
  unfold finish2
  refine then_conv (m := of _) h fun s v h => ?_
  -- the encoding
  rcases ho : W.openRead name v with ⟨e | f, v1⟩
  · exact (h.1 _ _ ho).trans (bind_err _ _ (bind_err _ _ ho)).symm
  · have h := h.2 _ _ ho
    rcases hd : W.detect f v1 with ⟨y, u'⟩
    obtain ⟨h1, h2⟩ := h _ _ hd
    rcases hc : W.close f u' with ⟨_ | e, z⟩
    · have he : encodingOf W name v = (y, z) := (bind_ok _ _ ho).trans (by dsimp only; rw [hd]; dsimp only; rw [hc])
      have h := h2 _ hc
      cases y with
      | error e => exact (h.1 _ _ rfl).trans (bind_err _ _ he).symm
      | ok enc =>
        refine Eq.trans ?_ (bind_ok _ _ he).symm
        have h := h.2 _ _ rfl
        refine then_conv (m := of _) h fun n v h => ?_
        obtain ⟨n1, n2⟩ := n
        refine then_conv h fun b v h => ?_
        by_cases hb : b = true ∧ n2 ≠ 0
        · rw [h.1 hb, hb.1, if_pos rfl, if_pos hb.2]; rfl
        · rw [h.2 hb]; cases b with
          | false => rfl
          | true => rw [if_pos rfl, if_neg (fun hh => hb ⟨rfl, hh⟩)]; rfl
    · have he : encodingOf W name v = (.error e, z) := (bind_ok _ _ ho).trans (by dsimp only; rw [hd]; dsimp only; rw [hc])
      exact (h1 _ _ hc).trans (bind_err _ _ he).symm
theorem one_is (a : WArgs) (raw : Txt) (hit : Dict Int Int) (sums : Sums) (w : ω) (hi : ¬isIgnored raw = true) :
    oneFile W a raw hit sums w = (truthD W a.ignoreMissing >>= fun i => if i = true then (of (W.isfile (sourceName raw)) >>= fun b => if (!b) = true then pure sums else (place W a (sourceName raw) >>= finish W a (sourceName raw) hit sums)) else (place W a (sourceName raw) >>= finish W a (sourceName raw) hit sums)) w := by
  unfold oneFile; rw [if_neg hi, funext (finish_is W a (sourceName raw) hit sums)]; rfl
theorem file_conv (a : WArgs) (raw : Txt) (hit : Dict Int Int) (sums : Sums) (x : R Sums × ω) (w : ω) (h : FileSteps W a raw hit sums x w) : x = oneFile W a raw hit sums w := by
  obtain ⟨h1, h2⟩ := h
  by_cases hi : isIgnored raw = true
  · unfold oneFile; rw [h1 ((ignored_iff raw).1 hi), if_pos hi]; rfl
  · have h := h2 (fun hh => hi ((ignored_iff raw).2 hh)) (sourceName raw) (fun b hb => (source_is (name := b ++ tx ".py") (fun b' h => by
      rw [hb] at h; rw [List.append_cancel_right h]) (fun hh => absurd hb (hh b)))) (fun hb => source_is (fun b h => absurd h (hb b)) (fun _ => rfl))
    rw [one_is W a raw hit sums w hi]
    have go : ∀ v, ((a.coverdir = none → Then x (W.abspath (sourceName raw)) v fun p w => ∀ m, Stem (sourceName raw) m → Finish W a (sourceName raw) hit sums (dirnameT p) m x w) ∧
      ∀ d, a.coverdir = some d → Then x (W.makedirs d true) v fun _ w => Then x (fun w => (fullmodname (sourceName raw) (W.path w), w)) w fun m w => Finish W a (sourceName raw) hit sums d m x w) →
        x = (place W a (sourceName raw) >>= finish W a (sourceName raw) hit sums) v := by
      intro v h
      rcases hc : a.coverdir with _ | d
      · have hp : place W a (sourceName raw) = (of (W.abspath (sourceName raw)) >>= fun p => pure (dirnameT p, modnameT (sourceName raw))) := by unfold place; rw [hc]
        rw [hp]
        have h := h.1 hc
        rcases hp : W.abspath (sourceName raw) v with ⟨e | p, u⟩
        · exact (h.1 _ _ hp).trans (bind_err _ _ (bind_err _ _ hp)).symm
        · have e1 : (of (W.abspath (sourceName raw)) >>= fun p => pure (dirnameT p, modnameT (sourceName raw)) : M ω (Txt × Txt)) v = (.ok (dirnameT p, modnameT (sourceName raw)), u) := bind_ok (of _) _ hp
          exact (finish_conv W a _ hit sums _ _ x u (h.2 _ _ hp _ (stem_text _))).trans (bind_ok _ _ e1).symm
      · have hp : place W a (sourceName raw) = (of (W.makedirs d true) >>= fun _ => (fun w => (fullmodname (sourceName raw) (W.path w), w) : M ω Txt) >>= fun m => pure (d, m)) := by unfold place; rw [hc]
        rw [hp]
        have h := h.2 d hc
        rcases hp : W.makedirs d true v with ⟨e | p, u⟩
        · exact (h.1 _ _ hp).trans (bind_err _ _ (bind_err _ _ hp)).symm
        · have h := h.2 _ _ hp
          rcases hm : fullmodname (sourceName raw) (W.path u) with e | m
          · have h' := h.1 e u (by show (fullmodname (sourceName raw) (W.path u), u) = _; rw [hm])
            exact h'.trans (bind_err _ _ ((bind_ok _ _ hp).trans (bind_err _ _ (by show (fullmodname _ (W.path u), u) = _; rw [hm])))).symm
          · have h' := h.2 m u (by show (fullmodname (sourceName raw) (W.path u), u) = _; rw [hm])
            exact (finish_conv W a _ hit sums _ _ x u h').trans (bind_ok _ _ ((bind_ok _ _ hp).trans (bind_ok _ _ (by show (fullmodname _ (W.path u), u) = _; rw [hm])))).symm
    refine then_conv h fun i v h => ?_
    cases i with
    | false => exact go v (h.1 rfl)
    | true => refine then_conv (m := of _) (h.2 rfl) fun b v h => ?_
              cases b with
              | false => exact h.1 rfl
              | true => exact go v (h.2 rfl)
theorem files_eq (a : WArgs) : ∀ (l : Dict Txt (Dict Int Int)) (s : Sums) (w : ω) (r : R Sums) (v : ω), FilesRun W a l s w r v → allFiles W a l s w = (r, v)
  | _, _, _, _, _, .nil _ _ => rfl
  | _, _, _, _, _, .stop f h l s w e v h1 => bind_err _ _ (file_conv W a f h s _ w h1).symm
  | _, _, _, _, _, .next f h l s w t v r u h1 h2 => (bind_ok _ _ (file_conv W a f h s _ w h1).symm).trans (files_eq a l t v r u h2)
theorem files_all (a : WArgs) (l : Dict Txt (Dict Int Int)) (s : Sums) (w : ω) : ∃ r v, FilesRun W a l s w r v := by
  induction l generalizing s w with
  | nil => exact ⟨_, _, .nil s w⟩
  | cons p l ih =>
    have h := file_steps W a p.1 p.2 s w
    rcases hx : oneFile W a p.1 p.2 s w with ⟨e | t, v⟩
    · rw [hx] at h; exact ⟨_, _, .stop p.1 p.2 l s w e v h⟩
    · rw [hx] at h; obtain ⟨r, u, hr⟩ := ih t v; exact ⟨r, u, .next p.1 p.2 l s w t v r u h hr⟩
/-- The table has every module once. -/
theorem set_nodup {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (v : V) (h : d.keys.Nodup) : (d.set k v).keys.Nodup := by rw [keys_set]; exact addTo_nodup [k] _ h
theorem one_nodup (a : WArgs) (raw hit) (s t : Sums) (w v) (hs : s.keys.Nodup) (h : oneFile W a raw hit s w = (.ok t, v)) : t.keys.Nodup := by
  have key : ∀ q u, finish W a (sourceName raw) hit s q u = (.ok t, v) → t.keys.Nodup := by
    intro q u h
    unfold finish at h
    have peel : ∀ {α β : Type} (m : M ω α) (k : α → M ω β) (w : ω) (b : β) (v : ω), (m >>= k) w = (.ok b, v) → ∃ a u, k a u = (.ok b, v) := by
      intro α β m k w b v h
      rcases hm : m w with ⟨e | a, u⟩
      · rw [bind_err m k hm] at h; cases h
      · rw [bind_ok m k hm] at h; exact ⟨a, u, h⟩
    obtain ⟨_, _, h⟩ := peel _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := peel _ _ _ _ _ h
    unfold finish2 at h
    obtain ⟨_, _, h⟩ := peel _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := peel _ _ _ _ _ h
    obtain ⟨⟨n1, n2⟩, _, h⟩ := peel _ _ _ _ _ h
    obtain ⟨b, _, h⟩ := peel _ _ _ _ _ h
    cases b with
    | false => cases h; exact hs
    | true =>
      by_cases h0 : n2 ≠ 0
      · rw [if_pos rfl, if_pos h0] at h; cases h; exact set_nodup _ _ _ hs
      · rw [if_pos rfl, if_neg h0] at h; cases h; exact hs
  have hp : ∀ u, (place W a (sourceName raw) >>= finish W a (sourceName raw) hit s) u = (.ok t, v) → t.keys.Nodup := by
    intro u h
    rcases hm : place W a (sourceName raw) u with ⟨e | q, u'⟩
    · rw [bind_err _ _ hm] at h; cases h
    · rw [bind_ok _ _ hm] at h; exact key _ _ h
  by_cases hi : isIgnored raw = true
  · unfold oneFile at h; rw [if_pos hi] at h; cases h; exact hs
  · rw [one_is W a raw hit s w hi] at h
    rcases ht : truthD W a.ignoreMissing w with ⟨e | b, u⟩
    · have := h.symm.trans (bind_err _ _ ht); cases this
    · have h := (bind_ok _ _ ht).symm.trans h
      cases b with
      | false => exact hp u h
      | true =>
        have h : (of (W.isfile (sourceName raw)) >>= fun b => if (!b) = true then pure s else (place W a (sourceName raw) >>= finish W a (sourceName raw) hit s)) u = (.ok t, v) := h
        rcases hf : W.isfile (sourceName raw) u with ⟨e | b, u'⟩
        · rw [bind_err (of _) _ hf] at h; cases h
        · rw [bind_ok (of _) _ hf] at h
          cases b with
          | false => cases h; exact hs
          | true => exact hp u' h
theorem files_nodup (a : WArgs) (l : Dict Txt (Dict Int Int)) (s t : Sums) (w v) (hs : s.keys.Nodup) (h : allFiles W a l s w = (.ok t, v)) : t.keys.Nodup := by
  induction l generalizing s w with
  | nil => cases h; exact hs
  | cons p l ih =>
    rcases hx : oneFile W a p.1 p.2 s w with ⟨e | t', v'⟩
    · have := h.symm.trans (bind_err _ _ hx); cases this
    · exact ih t' v' (one_nodup W a _ _ s t' w v' hs hx) ((bind_ok _ _ hx).symm.trans h)
theorem save_steps (s : Results Key Fn (Fn × Fn)) (o : Ob) (w : ω) : SaveSteps W s o (save W s o w) w := by
  refine then_of (k := fun b => if b = true then saveBody W s o else pure ()) rfl fun b v hx => ⟨fun hb => by subst hb; exact hx, fun hb y z hy => ?_⟩
  subst hb
  replace hx : save W s o w = saveBody W s o v := hx
  unfold saveBody at hx
  have hr : tryWrite W s o v = (y, z) := by
    unfold tryWrite
    rcases hy with ⟨e, h, rfl⟩ | ⟨f, u, q, t, h1, h2, ⟨e, h3, rfl⟩ | ⟨h3, rfl⟩⟩
    · simp only [h]
    · simp only [h1, h2, h3]
    · simp only [h1, h2, h3]
  rw [hr] at hx
  refine ⟨fun h => by subst h; exact hx, fun e h => ?_⟩
  subst h
  refine ⟨fun ho => by rw [hx]; simp only [ho, Bool.false_eq_true, ite_false], fun ho => ⟨fun e' u h => by rw [hx]; simp only [ho, ite_true, h], fun t u h q n hs => ?_⟩⟩
  rw [hx]; simp only [ho, ite_true, h]
  cases hs with
  | stop _ _ _ e _ g => simp only [g, ended]
  | next _ _ _ v' _ _ g g' =>
    cases g' with
    | stop _ _ _ e _ g2 => simp only [g, g2, ended]
    | next _ _ _ v2 _ _ g2 g3 => cases g3; simp only [g, g2, ended]
theorem save_one (s : Results Key Fn (Fn × Fn)) (o : Ob) (w : ω) (x y : R Unit × ω) (h : SaveSteps W s o x w) (g : SaveSteps W s o y w) : x = y := by
  rcases ht : truthD W o w with ⟨e | b, v⟩
  · rw [h.1 _ _ ht, g.1 _ _ ht]
  · obtain ⟨h1, h2⟩ := h.2 _ _ ht; obtain ⟨g1, g2⟩ := g.2 _ _ ht
    cases b with
    | false => rw [h1 rfl, g1 rfl]
    | true =>
      have : ∃ y z, ((∃ e, W.openWrite o v = (.error e, z) ∧ y = .error e) ∨ ∃ f u q t, W.openWrite o v = (.ok f, u) ∧ W.dump f s u = (q, t) ∧ ((∃ e, W.close f t = (some e, z) ∧ y = .error e) ∨ W.close f t = (none, z) ∧ y = q)) := by
        rcases h1 : W.openWrite o v with ⟨e | f, u⟩
        · exact ⟨_, _, .inl ⟨e, rfl, rfl⟩⟩
        · rcases h2 : W.dump f s u with ⟨q, t⟩
          rcases h3 : W.close f t with ⟨_ | e, z⟩
          · exact ⟨_, z, .inr ⟨f, u, q, t, rfl, h2, .inr ⟨h3, rfl⟩⟩⟩
          · exact ⟨_, z, .inr ⟨f, u, q, t, rfl, h2, .inl ⟨e, h3, rfl⟩⟩⟩
      obtain ⟨r, z, hr⟩ := this
      obtain ⟨a1, a2⟩ := h2 rfl _ _ hr; obtain ⟨b1, b2⟩ := g2 rfl _ _ hr
      cases r with
      | ok _ => rw [a1 rfl, b1 rfl]
      | error e =>
        obtain ⟨a3, a4⟩ := a2 _ rfl; obtain ⟨b3, b4⟩ := b2 _ rfl
        cases ho : W.isOS e with
        | false => rw [a3 ho, b3 ho]
        | true =>
          rcases hs : W.str e z with ⟨e' | t, u⟩
          · rw [(a4 ho).1 _ _ hs, (b4 ho).1 _ _ hs]
          · obtain ⟨q, n, hq⟩ := steps_all ω [W.err (tx "Can't save counts files because " ++ t), W.err [10]] u
            rw [(a4 ho).2 _ _ hs _ _ hq, (b4 ho).2 _ _ hs _ _ hq]
theorem write_law : WriteLaw @writeResults := by
  intro ω W s o a w hn hg1 hg2 x t1 t2 d h1 h2 h3 q v hs
  have h1 := called_is hg1 h1; have h2 := callers_is hg2 h2; have h3 := grouped_is hn h3
  subst h1 h2 h3
  have ho := outs_eq W _ hs
  rw [outs_append] at ho
  let rest : M ω Unit := allFiles W a (perFile s.counts) [] >>= fun sums => truthD W a.summary >>= fun b => (if b = true then (if (!sums.isEmpty) = true then outs W (sumTexts sums) else pure ()) else pure ()) >>= fun _ => save W s o
  have hx : x = ((outs W (calledTexts s.called.keys) >>= fun _ => outs W (callerTexts s.callers.keys)) >>= fun _ => rest) w := by
    have e : writeResults W s o a = (outs W (calledTexts s.called.keys) >>= fun _ => outs W (callerTexts s.callers.keys) >>= fun _ => rest) := by
      unfold writeResults
      congr 1; funext _; congr 1; funext _
      show _ = rest
      dsimp only [rest]
      congr 1; funext sums; congr 1; funext b
      cases b with
      | false => rfl
      | true => cases hs : (!sums.isEmpty) <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] <;> rfl
    show writeResults W s o a w = _
    rw [e]
    rcases hc : outs W (calledTexts s.called.keys) w with ⟨e | _, u⟩
    · rw [bind_err _ _ hc, bind_err _ _ (bind_err _ _ hc)]
    · rw [bind_ok _ _ hc]
      show (outs W (callerTexts s.callers.keys) >>= fun _ => rest) u = _
      rcases hd : outs W (callerTexts s.callers.keys) u with ⟨e | _, z⟩
      · rw [bind_err _ _ hd, bind_err _ _ ((bind_ok _ _ hc).trans hd)]
      · rw [bind_ok _ _ hd, bind_ok _ _ ((bind_ok _ _ hc).trans hd)]
  refine ⟨fun e hq => ?_, fun hq r u hr => ?_⟩
  · subst hq; exact hx.trans (bind_err _ _ ho)
  · subst hq
    have hx := hx.trans (bind_ok _ _ ho)
    have hf := files_eq W a _ _ _ _ _ hr
    refine ⟨fun e he => ?_, fun sums he => ?_⟩
    · subst he; exact hx.trans (bind_err _ _ hf)
    · subst he
      have hx := hx.trans (bind_ok _ _ hf)
      refine then_of hx fun b w' hx => ⟨fun hb => ?_, fun hb hs t ht q z hq => ?_⟩
      · have : x = save W s o w' := by
          rw [hx]
          rcases hb with rfl | rfl
          · rfl
          · cases b <;> rfl
        rw [this]; exact save_steps W s o w'
      · subst hb
        have ht := sums_is (files_nodup W a _ _ _ _ _ (by simp [Dict.keys]) hf) ht
        subst ht
        have hs : (!sums.isEmpty) = true := by simpa using hs
        rw [if_pos rfl, if_pos hs] at hx
        have ho := outs_eq W _ hq
        refine ⟨fun e he => ?_, fun he => ?_⟩
        · subst he; exact hx.trans (bind_err _ _ ho)
        · subst he; have hx := hx.trans (bind_ok _ _ ho); rw [hx]; exact save_steps W s o z
/-- The law has one solution. -/
theorem write_one {f : WriteFn} (h : WriteLaw @f) (s : Results Key Fn (Fn × Fn)) (o a w) (hn : s.counts.keys.Nodup) (h1 : ∀ x ∈ s.called.keys, Good x) (h2 : ∀ p ∈ s.callers.keys, Good p.1 ∧ Good p.2) :
    f W s o a w = writeResults W s o a w := by
  have c1 : ∃ t, CalledTexts s.called.keys t := by
    by_cases h : s.called.keys = []
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨h, _, sorted_sort _ _, rfl⟩⟩
  have c2 : ∃ t, CallerTexts s.callers.keys t := by
    by_cases h : s.callers.keys = []
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨h, _, sorted_sort _ _, rfl⟩⟩
  obtain ⟨t1, c1⟩ := c1; obtain ⟨t2, c2⟩ := c2
  obtain ⟨q, v, hq⟩ := steps_all ω ((t1 ++ t2).map W.out) w
  obtain ⟨a1, a2⟩ := h ω W s o a w hn h1 h2 t1 t2 _ c1 c2 rfl q v hq
  obtain ⟨b1, b2⟩ := write_law ω W s o a w hn h1 h2 t1 t2 _ c1 c2 rfl q v hq
  rcases q with _ | e
  · obtain ⟨r, u, hr⟩ := files_all W a _ [] v
    obtain ⟨a3, a4⟩ := a2 rfl r u hr; obtain ⟨b3, b4⟩ := b2 rfl r u hr
    rcases r with e | sums
    · exact (a3 _ rfl).trans (b3 _ rfl).symm
    · have a5 := a4 _ rfl; have b5 := b4 _ rfl
      rcases ht : truthD W a.summary u with ⟨e | b, z⟩
      · exact (a5.1 _ _ ht).trans (b5.1 _ _ ht).symm
      · obtain ⟨a6, a7⟩ := a5.2 _ _ ht; obtain ⟨b6, b7⟩ := b5.2 _ _ ht
        by_cases hb : b = false ∨ sums = []
        · exact save_one W s o z _ _ (a6 hb) (b6 hb)
        · have hb1 : b = true := by cases b with | true => rfl | false => exact absurd (.inl rfl) hb
          have hb2 : sums ≠ [] := fun h => hb (.inr h)
          obtain ⟨q, n, hq⟩ := steps_all ω ((_ : List Txt).map W.out) z
          obtain ⟨a8, a9⟩ := a7 hb1 hb2 _ ⟨_, sorted_sort _ _, rfl⟩ q n hq; obtain ⟨b8, b9⟩ := b7 hb1 hb2 _ ⟨_, sorted_sort _ _, rfl⟩ q n hq
          rcases q with _ | e
          · exact save_one W s o n _ _ (a9 rfl) (b9 rfl)
          · exact (a8 _ rfl).trans (b8 _ rfl).symm
  · exact (a1 _ rfl).trans (b1 _ rfl).symm
end

/-! ### Wrong functions -/

/-- A log of what is done. Every file has one line, which ran. "/m" is not there; "/q" cannot be opened (OSError 10). -/
def DW : Disk (List Nat) where
  out t w := (none, w ++ t)
  err t w := (none, w ++ 2 :: t)
  truth n w := (.ok (n = 1), w ++ [n])
  isfile n w := (.ok (n ≠ tx "/m"), w)
  abspath n w := (.ok n, w)
  makedirs d b w := (if b then .ok () else .error (.ext 12), w ++ 3 :: d)
  path _ := [.txt (tx "/a")]
  lnotab n w := (.ok [], w ++ 4 :: n)
  getlines n w := (.ok [], w ++ 5 :: n)
  openRead n w := (if n = tx "/q" then .error (.ext 10) else .ok 1, w ++ [6])
  detect _ w := (.error (.ext 11), w)
  close _ w := (none, w ++ [7])
  writeFile p _ _ h _ w := (.ok (1, h.length), w ++ 8 :: p)
  openWrite _ w := (.error (.ext 10), w ++ [9])
  dump _ _ w := (.ok (), w)
  isOS e := e = .ext 10
  str _ w := (.ok [83], w)
def DW2 : Disk (List Nat) := { DW with detect := fun _ w => (.ok [], w) }
section
variable {ω : Type} (W : Disk ω)
/-- Unsorted functions; the pairs without the arrows; the file of the module left as `.pyc`; missing files passed over always; `coverdir` not made; the file not closed after an exception; the summary without the check that there are modules; an OSError at the end goes out; the counts of all files for each -/
def wWr1 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω :=
  (outs W (if s.called.isEmpty then [] else line1 [] ++ line1 [tx "functions called:"] ++ s.called.keys.flatMap fun f => line1 [tx "filename: " ++ f.file ++ tx ", modulename: " ++ modText f.mod ++ tx ", funcname: " ++ f.name]) >>= fun _ => writeResults W { s with called := [] } o a) w
def wWr2 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with out := fun t w => if t = tx "  -->" then (none, w) else W.out t w } s o a w
def wWr3 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults W { s with counts := s.counts.map fun p => ((p.1.1 ++ (if (tx ".pyc").isSuffixOf p.1.1 then [99] else []), p.1.2), p.2) } o a w
def wWr4 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults W s o { a with ignoreMissing := .num 1 } w
def wWr5 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with makedirs := fun _ _ w => (.ok (), w) } s o a w
/-- `os.makedirs(dir)`, which raises for a directory that is there -/
def wWr10 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with makedirs := fun d _ => W.makedirs d false } s o a w
def wWr6 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with close := fun _ w => (none, w) } s o a w
def wWr7 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := (writeResults W s .none a >>= fun _ => truthD W a.summary >>= fun b => (if b = true ∧ s.counts = [] then outs W (sumTexts []) else pure ()) >>= fun _ => save W s o) w
def wWr8 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with isOS := fun _ => false } s o a w
def wWr9 (s : Results Key Fn (Fn × Fn)) (o : Ob) (a : WArgs) (w : ω) : R Unit × ω := writeResults { W with writeFile := fun p l t _ e w => W.writeFile p l t (s.counts.map fun q => (q.1.2, q.2)) e w } s o a w
end
def g1 : Fn := ⟨[98], some [98], [102]⟩
def g2 : Fn := ⟨[97], some [97], [103]⟩
def sNone : Results Key Fn (Fn × Fn) := ⟨[], [], []⟩
def cnt (l : List (Txt × Int)) : Results Key Fn (Fn × Fn) := ⟨l.map fun p => (p, 1), [], []⟩
theorem good1 : Good g1 := by unfold Good; decide +kernel
theorem good2 : Good g2 := by unfold Good; decide +kernel
theorem no_called : ∀ x ∈ Dict.keys ([] : Dict Fn Int), Good x := by simp [Dict.keys]
theorem no_callers : ∀ p ∈ Dict.keys ([] : Dict (Fn × Fn) Int), Good p.1 ∧ Good p.2 := by simp [Dict.keys]
theorem cnt_one {f : WriteFn} (h : WriteLaw @f) (W : Disk (List Nat)) (l : List (Txt × Int)) (o a) (hn : (cnt l).counts.keys.Nodup) : f W (cnt l) o a [] = writeResults W (cnt l) o a [] := write_one W h _ o a [] hn no_called no_callers
theorem wWr1_no : ¬WriteLaw @wWr1 := fun h => absurd (write_one DW2 h ⟨[], [(g1, 1), (g2, 1)], []⟩ .none {} [] (by simp [Dict.keys]) (by simp only [Dict.keys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨good1, good2⟩) no_callers) (by decide +kernel)
theorem wWr2_no : ¬WriteLaw @wWr2 := fun h => absurd (write_one DW2 h ⟨[], [], [((g1, g2), 1)]⟩ .none {} [] (by simp [Dict.keys]) no_called (by simp only [Dict.keys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact ⟨good1, good2⟩)) (by decide +kernel)
theorem wWr3_no : ¬WriteLaw @wWr3 := fun h => absurd (cnt_one h DW2 [(tx "/a.pyc", 1)] .none {} (by decide +kernel)) (by decide +kernel)
theorem wWr4_no : ¬WriteLaw @wWr4 := fun h => absurd (cnt_one h DW2 [(tx "/m", 1)] .none {} (by decide +kernel)) (by decide +kernel)
theorem wWr5_no : ¬WriteLaw @wWr5 := fun h => absurd (cnt_one h DW2 [(tx "/b", 1)] .none { coverdir := some [100] } (by decide +kernel)) (by decide +kernel)
theorem wWr10_no : ¬WriteLaw @wWr10 := fun h => absurd (cnt_one h DW2 [(tx "/b", 1)] .none { coverdir := some [100] } (by decide +kernel)) (by decide +kernel)
theorem wWr6_no : ¬WriteLaw @wWr6 := fun h => absurd (cnt_one h DW [(tx "/b", 1)] .none {} (by decide +kernel)) (by decide +kernel)
theorem wWr7_no : ¬WriteLaw @wWr7 := fun h => absurd (cnt_one h DW2 [] .none { summary := .num 1 } (by decide +kernel)) (by decide +kernel)
theorem wWr8_no : ¬WriteLaw @wWr8 := fun h => absurd (cnt_one h DW2 [] (.num 1) {} (by decide +kernel)) (by decide +kernel)
theorem wWr9_no : ¬WriteLaw @wWr9 := fun h => absurd (cnt_one h DW2 [(tx "/b", 1), (tx "/c", 2)] .none { summary := .num 1 } (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.TraceMod
