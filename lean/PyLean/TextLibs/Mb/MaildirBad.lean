import PyLean.TextLibs.Mb.MaildirLaw

/-! Wrong functions for the laws of `Maildir`: none fulfils them. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.Md

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd)
open PyLean.Binary64 (F64)

/-- cur holds `a:2,S`, `c`, the hidden `.x` and the directory `d`; new holds `n` and another `c`; tmp holds t1 of time 0 and t2 of time 100000. -/
def v0 : View where
  list p := if p = cs "p/cur" then [cs "a:2,S", cs "c", cs ".x", cs "d"] else if p = cs "p/new" then [cs "n", cs "c:"] else if p = cs "p/tmp" then [cs "t1", cs "t2"] else []
  isdir p := p = cs "p/cur/d"
  has p := true
  data p := p ++ [13, 10]
  mt p := fl 9
  at_ p := if tails "1" p = true then fl 0 else fl 100000
/-- The log has the files that were removed. -/
def vv (u : Wd) : View := u.log.foldl (fun v e => v.del (e.headD [])) v0
/-- The time is 200000; the open file is the last path. -/
def cw : MdW Wd Nat := { mw with
  linesep := [13, 10]
  now := fun u => (.ok (fl 200000), u)
  listdir := fun p u => (.ok ((vv u).list p), u)
  isdir := fun p u => (.ok ((vv u).isdir p), u)
  exists_ := fun p u => (.ok ((vv u).has p), u)
  mtime := fun p u => (.ok ((vv u).mt p), u)
  atime := fun p u => (.ok ((vv u).at_ p), u)
  openF := fun p _ u => (.ok 1, { u with data := p })
  read := fun _ _ u => (.ok (v0.data u.data), u)
  close := fun _ u => (.ok (), u)
  rename := fun _ _ u => (.ok (), u)
  remove := fun p u => (.ok (), { u with log := u.log ++ [[p]] }) }
theorem vv_data (u : Wd) (p : T) : (vv u).data p = v0.data p := by
  unfold vv; generalize v0 = v; induction u.log generalizing v with | nil => rfl | cons e l ih => exact ih (v.del _)
theorem cw_cleans : Cleans cw vv where
  now u := ⟨_, u, rfl, rfl⟩
  list p u := ⟨u, rfl, rfl⟩
  isdir p u := ⟨u, rfl, rfl⟩
  has p u := ⟨u, rfl, rfl⟩
  mt p u := ⟨u, rfl, rfl⟩
  open_ p u h := ⟨1, { u with data := p }, { u with data := p }, { u with data := p }, rfl, by rw [vv_data]; rfl, rfl⟩
  at_ p u := ⟨u, rfl, rfl⟩
  rm p u h := ⟨{ u with log := u.log ++ [[p]] }, rfl, by unfold vv; rw [List.foldl_append]; rfl⟩
theorem keys_not {G : MdFns} (h : ∀ r s' u', G.keys cw () s2 = (.ok r, s', u') → (∀ k, k ∈ r ↔ ∃ e ∈ names v0 (cs "p/cur") ++ names v0 (cs "p/new"), stem 58 e = k) → r.Nodup → (G.len cw () s2).1 = .ok r.length → (G.has cw (cs "n") s2).1 = .ok (decide (cs "n" ∈ r)) → (G.bytes cw (cs "c") (s', u')).1 = .ok (cs "p/new/c:" ++ [10]) → False) : ¬KeysLaw G := by
  intro H
  obtain ⟨r, s', u', a, _, b, c, d, e, f⟩ := H _ _ cw vv cw_cleans.toReads m2 w0 (by decide) (by decide) (fun _ _ _ _ => rfl) (fun q => absurd q (by decide +kernel))
  exact h r s' u' a c b d (e _) ((f (cs "c")).trans (by decide +kernel))
theorem got {α S : Type} {x : Py α × S} {a b : α} {s : S} (h : x = (.ok a, s)) (g : x.1 = .ok b) : a = b := by rw [h] at g; injection g
/-- The table is not read again; directories, and hidden names, are messages; `len` counts the files; `in` does not read the table again; `get_bytes` does not change the line ends; the file in cur comes before the one in new. -/
theorem keysLaw_wrong : (¬KeysLaw { keys := fun W _ => do there W ((← self_).toc.map (·.1)) }) ∧
    (¬KeysLaw { keys := fun W _ => iterkeys { W with isdir := fun p => do let _ ← W.isdir p; return false } }) ∧
    (¬KeysLaw { keys := fun W _ => iterkeys { W with listdir := fun p => do return (← W.listdir p).map (·.filter (· ≠ 46)) } }) ∧
    (¬KeysLaw { len := fun W _ => do Md.refresh W; let s ← self_; return (← low (W.listdir s.cur)).length + (← low (W.listdir s.new)).length }) ∧
    (¬KeysLaw { has := fun W k => do return (getD_ (← self_).toc k).isSome }) ∧
    (¬KeysLaw { bytes := fun W k => getBytes { W with linesep := [10] } k }) ∧
    ¬KeysLaw { bytes := fun W k => do let p ← Md.lookup W k; set_ (fun s => { s with toc := put s.toc k (cs "cur" ++ p.drop 3) }); getBytes W k } := by
  refine ⟨keys_not fun r s' u' a b _ _ _ _ => ?_, keys_not fun r s' u' a b _ _ _ _ => ?_, keys_not fun r s' u' a b _ _ _ _ => ?_, keys_not fun r s' u' a b _ c _ _ => ?_, keys_not fun r s' u' a b _ _ c _ => ?_, keys_not fun r s' u' a b _ _ _ c => ?_, keys_not fun r s' u' a b _ _ _ c => ?_⟩
  · have := got a (b := [cs "a", cs "b"]) (by decide +kernel); subst this; exact absurd ((b (cs "n")).2 ⟨cs "n", by decide +kernel⟩) (by decide)
  · have := got a (b := [cs "a", cs "c", cs "d", cs "n"]) (by decide +kernel); subst this
    obtain ⟨e, m, q⟩ := (b (cs "d")).1 (by decide); revert e; decide +kernel
  · have := got a (b := [cs "a", cs "c", cs "x", cs "n"]) (by decide +kernel); subst this
    obtain ⟨e, m, q⟩ := (b (cs "x")).1 (by decide); revert e; decide +kernel
  · have := got a (b := [cs "a", cs "c", cs "n"]) (by decide +kernel); subst this; exact absurd c (by decide +kernel)
  · have := got a (b := [cs "a", cs "c", cs "n"]) (by decide +kernel); subst this; exact absurd c (by decide +kernel)
  · have e : ((({} : MdFns).keys cw () s2).2.1, (({} : MdFns).keys cw () s2).2.2) = (s', u') := congrArg Prod.snd a
    rw [← e] at c; exact absurd c (by decide +kernel)
  · have e : ((({} : MdFns).keys cw () s2).2.1, (({} : MdFns).keys cw () s2).2.2) = (s', u') := congrArg Prod.snd a
    rw [← e] at c; exact absurd c (by decide +kernel)
theorem clean_not {G : MdFns} (q : T) (h : (vv (G.clean cw () s2).2.2).has q ≠ ((vv w0).dels (old (vv w0) (fl 200000) (cs "p/tmp"))).has q) : ¬CleanLaw G := by
  intro H
  obtain ⟨u', a, b⟩ := H _ _ cw vv cw_cleans m2 w0 w0 (fl 200000) rfl (fun _ _ => rfl) (by decide +kernel)
  exact h (by rw [show G.clean cw () s2 = _ from a]; exact congrArg (fun v => v.has q) b)
/-- All files of tmp are removed; none; also old files of cur; those older than an hour. -/
theorem cleanLaw_wrong : (¬CleanLaw { clean := fun W _ => Md.clean { W with atime := fun p => do let _ ← W.atime p; return fl 0 } }) ∧
    (¬CleanLaw { clean := fun W _ => Md.clean { W with remove := fun _ => return () } }) ∧
    (¬CleanLaw { clean := fun W _ => do Md.clean W; let s ← self_; cleanAll W (fl 300000) s.cur (← low (W.listdir s.cur)) }) ∧
    ¬CleanLaw { clean := fun W _ => Md.clean { W with now := do return F64.add (← W.now) (fl 126000) } } :=
  ⟨clean_not (cs "p/tmp/t2") (by decide +kernel), clean_not (cs "p/tmp/t1") (by decide +kernel), clean_not (cs "p/cur/a:2,S") (by decide +kernel), clean_not (cs "p/tmp/t2") (by decide +kernel)⟩
def st (r : Py Unit × Mdir × Wd) : Mdir × Wd := r.2
theorem okv {S : Type} {x : Py Unit × S} (h : x.1 = .ok ()) : x = (.ok (), x.2) := by rcases x with ⟨_, _⟩; dsimp only at h; rw [h]
theorem there_cw (k : T) (s : Mdir × Wd) (h : s.2.log = []) : There cw k s := fun p _ => ⟨s.2, by show (Except.ok ((vv s.2).has _), s.2) = _; unfold vv; rw [h]; rfl⟩
/-- `set_info` leaves the table; `get_info` gives what is behind the first separator; the flags are not sorted; `set_flags` keeps the old ones; `add_flag` drops them. -/
theorem infoLaw_wrong : (¬InfoLaw { setInfo := fun W a => do let t := (← self_).toc; Md.setInfo W a.1 a.2; set_ fun s => { s with toc := t } }) ∧
    (¬InfoLaw { info := fun W k => do return ((← Md.lookup W k).dropWhile (· ≠ 58)).drop 1 }) ∧
    (¬InfoLaw { setFlags := fun W a => match a.2 with | .inl f => Md.setInfo W a.1 (.inl (cs "2," ++ uniq f)) | _ => Md.setFlags W a.1 a.2 }) ∧
    (¬InfoLaw { setFlags := fun W a => Md.addFlag W a.1 a.2 }) ∧
    ¬InfoLaw { addFlag := fun W a => Md.setFlags W a.1 a.2 } := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · exact absurd ((H _ _ cw ka (cs "x") s2 _).1 (okv (by decide +kernel)) (there_cw _ _ (by decide +kernel))) (by decide +kernel)
  · exact absurd ((H _ _ cw ka (cs "x:y") s2 _).1 (okv (by decide +kernel)) (there_cw _ _ (by decide +kernel))) (by decide +kernel)
  · obtain ⟨r, a, b⟩ := (H _ _ cw ka (cs "TF") s2 _).2.1 (by decide) (okv (by decide +kernel)) (there_cw _ _ (by decide +kernel))
    rw [flags_one a (flags_sort _) fun _ => Iff.rfl] at b; exact absurd b (by decide +kernel)
  · obtain ⟨r, a, b⟩ := (H _ _ cw ka (cs "TF") s2 _).2.1 (by decide) (okv (by decide +kernel)) (there_cw _ _ (by decide +kernel))
    rw [flags_one a (flags_sort _) fun _ => Iff.rfl] at b; exact absurd b (by decide +kernel)
  · obtain ⟨r, a, b⟩ := (H _ _ cw ka (cs "TF") s2 _).2.2 (cs "S") s2 (by decide +kernel) (by decide) (okv (by decide +kernel)) (there_cw _ _ (by decide +kernel))
    rw [flags_one a (flags_sort _) fun _ => Iff.rfl] at b; exact absurd b (by decide +kernel)
end PyLean.TextLibs.Mb.Md
