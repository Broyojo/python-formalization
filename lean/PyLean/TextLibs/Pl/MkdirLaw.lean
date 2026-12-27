import PyLean.TextLibs.Fs.Tree
import PyLean.TextLibs.Pl.Outer

/-!
`Path.mkdir` (Lib/pathlib/__init__.py:1201-1224) on the file system of Fs/Kernel.lean: the body of Outer.lean runs, `os.mkdir` is the call of the kernel, `parent` drops the last name, and `mkdir` of a
path is the body again. With `parents` exactly the directories that are missing are made.
-/

namespace PyLean.TextLibs.Pl.Mk

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Fs
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run)

/-- `p.parent`: a root and '.' are their own parent, and that of one name is '.'. -/
def parTxt (t : Txt) : Txt := if t.comps = [] then t else if t.abs = false ∧ t.comps.length = 1 then { comps := [dot] } else t.head
abbrev Args := O × Option O × Option O × Option O × Option O
abbrev Body := World FS O → Args → F Unit
/-- The world of `mkdir`, with `rec` for its own calls -/
def base (rec : Args → F Unit) : World FS O := { fsW {} with
  attr := fun n o => if n = "parent" then pure (.path (parTxt (asTxt o))) else pure .none
  test := fun n a => if n = "_ == _" then pure (decide (asTxt (a.getD 0 .none) = asTxt (a.getD 1 .none))) else pure false
  call := fun n a =>
    let g (i : Nat) : O := a.getD i .none
    let run (x : Args) : F O := do rec x; pure .none
    if n = "os.mkdir(_, _)" then upd fun s => s.mkdir (asTxt (g 0)) else
    if n = "_.is_dir()" then fun s => (.ok (.bool (kindIs s none (asTxt (g 0)) true isDirK)), s) else
    if n = "_.mkdir(mode=_, parents=_, exist_ok=_, parent_mode=_)" then run (g 0, some (g 1), some (g 2), some (g 3), some (g 4)) else
    if n = "_.mkdir(parents=_, exist_ok=_)" then run (g 0, none, some (g 1), some (g 2), none) else
    if n = "_.mkdir(_, parents=_, exist_ok=_)" then run (g 0, some (g 1), some (g 2), some (g 3), none) else pure .none }
/-- A body with at most `n` calls of itself inside each other -/
def runs (f : Body) : Nat → Args → F Unit
  | 0 => f (base fun _ => raise .none)
  | n + 1 => f (base (runs f n))

/-- The text of `Path(p)`: without empty names, '.' and a slash at the end; '.' if nothing is left -/
def pathTxt (t : Txt) : Txt := let l := t.comps.filter fun c => c ≠ [] ∧ c ≠ dot; { t with comps := if t.abs = false ∧ l = [] then [dot] else l, slash := false }
/-- `Path(p).mkdir(parents=…, exist_ok=…)`, compared with the kernel by difftest/textlibs_fs.py -/
def mkdirF (t : Txt) (parents ok : Bool) (pmode : Option O) : F Unit := let t := pathTxt t; runs mkdir (t.comps.length + 1) (.path t, none, some (.bool parents), some (.bool ok), pmode)
/-- `pre` leads to the directory `D`, in which there is no `m`. The path is `pre`, `m` and then `r`. -/
structure Missing (s : FS) (t : Txt) (D : Path) (m : Name) (r : List Name) : Prop where
  wf : Wf s
  slash : t.slash = false
  names : ∀ c ∈ m :: r, Plain c
  free : s.get (D ++ [m]) = none
  dir : s.isDir D = true
  way : ∃ pre p0, t.comps = pre ++ m :: r ∧ s.start none t = .ok p0 ∧ Fs.walk s true 40 p0 pre = .ok D
/-- The directories `l`, each in the one before it, the first in `D` -/
def dirs (s : FS) (D : Path) : List Name → FS
  | [] => s
  | m :: r => dirs (s.add (D ++ [m]) .dir) (D ++ [m]) r
theorem dirs_append (c : Name) : ∀ (l : List Name) (s : FS) (D : Path), dirs s D (l ++ [c]) = (dirs s D l).add (D ++ l ++ [c]) .dir := by
  intro l; induction l with
  | nil => intro s D; simp [dirs]
  | cons m r ih => intro s D; simp only [List.cons_append, dirs]; rw [ih]; simp
/-- With `parents`: all that is missing on the way is a directory after it, and nothing else has changed. Without it: FileNotFoundError and no change if more than the last name is missing. -/
def Law (f : Body) : Prop := ∀ (s : FS) (t : Txt) (D : Path) (m : Name) (r : List Name) (n : Nat) (mode ok pmode : Option O), Missing s t D m r → r.length ≤ n →
  (runs f n (.path t, mode, some (.bool true), ok, pmode) s = (.ok (), dirs s D (m :: r)) ∧ Ext s (dirs s D (m :: r)) ∧ ∀ q, (dirs s D (m :: r)).view q = if ∃ k, k ≤ r.length ∧ q = D ++ m :: r.take k then some .dir else s.view q) ∧
  (r ≠ [] → runs f n (.path t, mode, some (.bool false), ok, pmode) s = (.error (.err .ENOENT), s))
/-- If `os.mkdir` fails otherwise, as where something is already: no change, and no exception just if `exist_ok` is true and the path is a directory. -/
def Fails (f : Body) : Prop := ∀ (s : FS) (t : Txt) (e : Errno) (n : Nat) (mode parents ok pmode : Option O), s.mkdir t = .error e → e ≠ .ENOENT →
  runs f n (.path t, mode, parents, ok, pmode) s = (if truthy (ok.getD (.bool false)) = true ∧ kindIs s none t true isDirK = true then .ok () else .error (.err e), s)

theorem walk_missing (s : FS) {c : Name} {D : Path} {r : List Name} (hr : r ≠ []) (hD : s.isDir D = true) (hc : Plain c) (hn : s.get (D ++ [c]) = none) :
    ∀ (k : Nat) (l : List Name) (p : Path), Fs.walk s true k p l = .ok D → Fs.walk s false k p (l ++ c :: r) = .error .ENOENT := by
  intro k
  have inner (deep deep' : Path → List Name → R Path) (H : ∀ l p, deep' p l = .ok D → deep p (l ++ c :: r) = .error .ENOENT) : ∀ (l : List Name) (p : Path), walkIn s true deep' p l = .ok D → walkIn s false deep p (l ++ c :: r) = .error .ENOENT := by
    intro l
    induction l with
    | nil =>
      intro p h; rw [walkIn_nil] at h; cases h
      rw [List.nil_append, walkIn_plain hD hc, hn]; dsimp only; rw [ite_eq_right hr]
    | cons x l ih =>
      intro p h
      rw [List.cons_append]
      unfold walkIn at h ⊢
      by_cases h0 : s.isDir p = false
      · rw [ite_eq_left h0] at h; cases h
      rw [ite_eq_right h0] at h ⊢
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h ⊢; exact ih p h
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h ⊢; exact ih _ h
      rw [ite_eq_right h2] at h ⊢
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h ⊢
      · split at h
        · cases h; obtain ⟨i, e'⟩ := isDir_iff.1 hD; rw [e] at e'; cases e'
        · cases h
      · exact ih _ h
      · rw [ite_eq_right (by simp)] at h ⊢
        rw [← List.append_assoc]; exact H _ _ h
      · exact ih _ h
  induction k with
  | zero => exact inner _ _ fun _ _ h => nomatch h
  | succ k ih => exact inner _ _ ih

section
variable (rec : Args → F Unit)
theorem c_os (t : Txt) (x : O) (s : FS) : (base rec).call "os.mkdir(_, _)" [.path t, x] s = (match s.mkdir t with | .ok s' => (.ok .none, s') | .error e => (.error (.err e), s)) := rfl
theorem c_isdir (t : Txt) (s : FS) : (base rec).call "_.is_dir()" [.path t] s = (.ok (.bool (kindIs s none t true isDirK)), s) := rfl
theorem c_pmode (t : Txt) (a b c d : O) : (base rec).call "_.mkdir(mode=_, parents=_, exist_ok=_, parent_mode=_)" [.path t, a, b, c, d] = (do rec (.path t, some a, some b, some c, some d); pure .none) := rfl
theorem c_par (t : Txt) (a b : O) : (base rec).call "_.mkdir(parents=_, exist_ok=_)" [.path t, a, b] = (do rec (.path t, none, some a, some b, none); pure .none) := rfl
theorem c_again (t : Txt) (a b c : O) : (base rec).call "_.mkdir(_, parents=_, exist_ok=_)" [.path t, a, b, c] = (do rec (.path t, some a, some b, some c, none); pure .none) := rfl
theorem c_parent (t : Txt) : (base rec).attr "parent" (.path t) = pure (.path (parTxt t)) := rfl
theorem c_eq (a b : Txt) : (base rec).test "_ == _" [.path a, .path b] = pure (decide (a = b)) := rfl
theorem c_truth (o : O) : (base rec).truth o = pure (truthy o) := rfl
theorem c_exc (c : String) (e : Errno) : (base rec).isExc c (.err e) = (c == "OSError" || c == errName e) := rfl
theorem c_bool (b : Bool) : (base rec).bool b = .bool b := rfl
/-- `os.mkdir` does it. -/
theorem mkdir_done {s u : FS} {t : Txt} (h : s.mkdir t = .ok u) (mode parents ok pmode : Option O) : mkdir (base rec) (.path t, mode, parents, ok, pmode) s = (.ok (), u) := by
  unfold mkdir; dsimp only; unfold tryX do_; rw [bind_run, c_os, h]; rfl
theorem mkdir_fails {s : FS} {t : Txt} {e : Errno} (h : s.mkdir t = .error e) (he : e ≠ .ENOENT) (mode parents ok pmode : Option O) :
    mkdir (base rec) (.path t, mode, parents, ok, pmode) s = (if truthy (ok.getD (.bool false)) = true ∧ kindIs s none t true isDirK = true then .ok () else .error (.err e), s) := by
  have n1 : ("FileNotFoundError" == "OSError" || "FileNotFoundError" == errName e) = false := by cases e <;> first | exact absurd rfl he | rfl
  unfold mkdir; dsimp only; unfold tryX do_; rw [bind_run, c_os, h]; dsimp only
  unfold on2 on; rw [c_exc, c_exc, n1, c_bool]
  simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_or, ite_true, bind_run, c_truth, pure_run]
  cases truthy (ok.getD (.bool false))
  · simp [bind_run, pure_run, raise_run]
  · simp only [Bool.true_eq_false, ite_false, bind_run, asks, c_isdir, c_truth, pure_run, truthy, true_and]
    cases kindIs s none t true isDirK <;> simp [pure_run, raise_run]
theorem mkdir_missing {s : FS} {t : Txt} (h : s.mkdir t = .error .ENOENT) (mode ok pmode : Option O) :
    mkdir (base rec) (.path t, mode, some (.bool false), ok, pmode) s = (.error (.err .ENOENT), s) ∧
    (parTxt t ≠ t → ∀ u, (∀ mode pmode, rec (.path (parTxt t), mode, some (.bool true), some (.bool true), pmode) s = (.ok (), u)) →
      mkdir (base rec) (.path t, mode, some (.bool true), ok, pmode) s = match rec (.path t, some (mode.getD (.int 511)), some (.bool false), some (ok.getD (.bool false)), none) u with | (.ok _, v) => (.ok (), v) | (.error e, v) => (.error e, v)) := by
  constructor
  · unfold mkdir; dsimp only; unfold tryX do_; rw [bind_run, c_os, h]; dsimp only
    unfold on2; rw [c_exc]; rfl
  · intro hp u hu
    unfold mkdir; dsimp only; unfold tryX; rw [show do_ (base rec) "os.mkdir(_, _)" [.path t, mode.getD ((base rec).int 511)] s = (.error (.err .ENOENT), s) by unfold do_; rw [bind_run, c_os, h]]
    dsimp only
    unfold on2; rw [c_exc, show ("FileNotFoundError" == "OSError" || "FileNotFoundError" == errName .ENOENT) = true from rfl]
    simp only [ite_true]; unfold mkdirMissing
    simp only [Option.getD_some, bind_run, c_truth, pure_run, truthy, Bool.true_eq_false, ite_false, c_parent, c_eq, hp, decide_false, Bool.false_eq_true]
    have A (x : F O) (hx : x s = (.ok .none, u)) (k : F Unit) : (do let _ ← x; k) s = k u := by rw [bind_run, hx]
    have K : ∀ x : F O, x s = (.ok .none, u) → (do let _ ← x; do_ (base rec) "_.mkdir(_, parents=_, exist_ok=_)" [.path t, mode.getD ((base rec).int 511), (base rec).bool false, ok.getD ((base rec).bool false)] : F Unit) s =
        match rec (.path t, some (mode.getD (.int 511)), some (.bool false), some (ok.getD (.bool false)), none) u with | (.ok _, v) => (.ok (), v) | (.error e, v) => (.error e, v) := by
      intro x hx; rw [A x hx]; unfold do_; rw [bind_run, c_again, bind_run]
      rw [show (base rec).int 511 = .int 511 from rfl, c_bool]
      rcases rec (.path t, some (mode.getD (.int 511)), some (.bool false), some (ok.getD (.bool false)), none) u with ⟨_ | _, _⟩ <;> rfl
    split
    · exact K _ (by simp only [c_bool, c_pmode, bind_run, hu, pure_run])
    · exact K _ (by simp only [c_bool, c_par, bind_run, hu, pure_run])
end
theorem runs_eq (n : Nat) : ∃ rec, runs mkdir n = mkdir (base rec) := by cases n <;> exact ⟨_, rfl⟩
theorem fails_proven : Fails mkdir := fun s t e n mode parents ok pmode h he => by obtain ⟨rec, r⟩ := runs_eq n; rw [r]; exact mkdir_fails rec h he mode parents ok pmode
theorem law_missing {s : FS} {t : Txt} {D : Path} {m : Name} {r : List Name} (h : Missing s t D m r) (hr : r ≠ []) : s.mkdir t = .error .ENOENT := by
  obtain ⟨pre, p0, e, h1, h2⟩ := h.way
  have : s.locate none t false = .error .ENOENT := by
    unfold FS.locate; rw [ite_eq_right (by simp [e]), h1, e]; exact walk_missing s hr h.dir (h.names m List.mem_cons_self) h.free _ _ _ h2
  unfold FS.mkdir; rw [this]; rfl
theorem mkdir_last {s : FS} {t : Txt} {D : Path} {c : Name} {pre : List Name} {p0 : Path} (hw : Wf s) (e : t.comps = pre ++ [c]) (h1 : s.start none t = .ok p0) (h2 : Fs.walk s true 40 p0 pre = .ok D)
    (hD : s.isDir D = true) (pc : Plain c) (hf : s.get (D ++ [c]) = none) : s.mkdir t = .ok (s.add (D ++ [c]) .dir) ∧ Put s (s.add (D ++ [c]) .dir) (D ++ [c]) .dir := by
  have lo : s.locate none t false = .ok (D ++ [c]) := by
    unfold FS.locate; rw [ite_eq_right (by simp [e]), h1, e]; exact walk_join s false hD pc (.inl rfl) _ _ _ h2
  exact ⟨mkdir_of lo (by simp [Txt.special, Txt.last, e, pc.2.1, pc.2.2]) hf, add_put (k := .dir) hw hD pc hf (fun _ h => nomatch h) (by decide)⟩
theorem start_ext {s u : FS} (E : Ext s u) {t : Txt} {p : Path} (h : s.start none t = .ok p) : u.start none t = .ok p := by
  unfold FS.start at h ⊢; split
  · rename_i a; rw [ite_eq_left a] at h; exact h
  · rename_i a; rw [ite_eq_right a] at h; dsimp only at h ⊢; rw [E.cwd]; split at h
    · rename_i g; rw [ite_eq_left (E.get _ _ g)]; exact h
    · cases h
theorem prefixes {D q : Path} {m c : Name} {r : List Name} : (∃ k, k ≤ (r ++ [c]).length ∧ q = D ++ m :: (r ++ [c]).take k) ↔ q = D ++ (m :: r) ++ [c] ∨ ∃ k, k ≤ r.length ∧ q = D ++ m :: r.take k := by
  constructor
  · rintro ⟨k, hk, rfl⟩; by_cases h : k ≤ r.length
    · exact .inr ⟨k, h, by rw [List.take_append_of_le_length h]⟩
    · exact .inl (by rw [List.take_of_length_le (by simp at hk ⊢; omega)]; simp)
  · rintro (rfl | ⟨k, h, rfl⟩)
    · exact ⟨r.length + 1, by simp, by rw [List.take_of_length_le (by simp)]; simp⟩
    · exact ⟨k, by simp; omega, by rw [List.take_append_of_le_length h]⟩
/-- What there is after it, without `mkdir`: the new directories are found by the text. -/
theorem dirs_there {s : FS} {D : Path} {m : Name} {pre : List Name} {p0 : Path} (hw : Wf s) (h2 : Fs.walk s true 40 p0 pre = .ok D) (hD : s.isDir D = true) (hf : s.get (D ++ [m]) = none) :
    ∀ (l : Nat) (r : List Name), r.length = l → (∀ c ∈ m :: r, Plain c) → Ext s (dirs s D (m :: r)) ∧ (∀ q, (dirs s D (m :: r)).view q = if ∃ k, k ≤ r.length ∧ q = D ++ m :: r.take k then some .dir else s.view q) ∧
      Fs.walk (dirs s D (m :: r)) true 40 p0 (pre ++ m :: r) = .ok (D ++ m :: r) ∧ (dirs s D (m :: r)).isDir (D ++ m :: r) = true := by
  have dir_of {u : FS} {q : Path} (h : u.view q = some .dir) : u.isDir q = true := by
    unfold FS.view at h; unfold FS.isDir; rcases e : u.get q with _ | ⟨i, _ | _ | _⟩ <;> rw [e] at h <;> simp_all [FS.seen]
  -- one more directory, after a text that leads to one
  have one {u : FS} {A : Path} {c : Name} {l : List Name} (w : Wf u) (a : Fs.walk u true 40 p0 l = .ok A) (d : u.isDir A = true) (pc : Plain c) (f : u.get (A ++ [c]) = none) :
      Put u (u.add (A ++ [c]) .dir) (A ++ [c]) .dir ∧ Fs.walk (u.add (A ++ [c]) .dir) true 40 p0 (l ++ [c]) = .ok (A ++ [c]) ∧ (u.add (A ++ [c]) .dir).isDir (A ++ [c]) = true := by
    have P := add_put (k := .dir) w d pc f (fun _ h => nomatch h) (by decide)
    have d' : (u.add (A ++ [c]) .dir).isDir (A ++ [c]) = true := dir_of (by rw [P.new, ite_eq_left rfl])
    obtain ⟨i, e⟩ := isDir_iff.1 d
    exact ⟨P, walk_join _ true (P.toExt.dir d) pc (.inr (dir_nolink d')) _ _ _ (walk_mono P.get (.inl rfl) (.inl ⟨_, e, .inl rfl⟩) _ _ _ a), d'⟩
  intro l; induction l with
  | zero =>
    intro r hl hp; cases List.length_eq_zero_iff.1 hl
    have ⟨P, a, d⟩ := one hw h2 hD (hp m List.mem_cons_self) hf
    exact ⟨P.toExt, fun q => by show (s.add _ _).view q = _; rw [P.new]; congr 1; simp, a, d⟩
  | succ l ih =>
    intro r hl hp
    rcases List.eq_nil_or_concat r with rfl | ⟨r, c, rfl⟩
    · cases hl
    rw [List.concat_eq_append] at *
    have ⟨E, V, a, d⟩ := ih r (by simp at hl; exact hl) fun c m => hp c (by simp at m ⊢; rcases m with m | m <;> simp [m])
    have f : (dirs s D (m :: r)).get (D ++ (m :: r) ++ [c]) = none := by
      refine view_none.1 ?_; rw [V, ite_eq_right]
      · refine view_none.2 ?_
        -- nothing is below what is not there
        have up : ∀ (r : List Name), s.get (D ++ [m] ++ r) = none := by
          intro r; generalize hn : r.length = n
          induction n generalizing r with
          | zero => cases List.length_eq_zero_iff.1 hn; simpa using hf
          | succ n ih =>
            rcases List.eq_nil_or_concat r with rfl | ⟨r, x, rfl⟩
            · cases hn
            · rw [List.concat_eq_append] at hn ⊢; cases g : s.get (D ++ [m] ++ (r ++ [x])) with
              | none => rfl
              | some y => rw [← List.append_assoc] at g; obtain ⟨i, e⟩ := isDir_iff.1 (hw.up _ _ _ g); rw [ih r (by simpa using hn)] at e; cases e
        have := up (r ++ [c]); simpa using this
      · rintro ⟨k, h, e⟩; have := congrArg List.length e; simp at this; omega
    have ⟨P, a', d'⟩ := one E.wf a d (hp c (by simp)) f
    rw [← List.cons_append, dirs_append]
    refine ⟨E.trans P.toExt, fun q => ?_, by simpa using a', by simpa using d'⟩
    rw [P.new, V]; by_cases h : q = D ++ (m :: r) ++ [c]
    · rw [ite_eq_left h, ite_eq_left (prefixes.2 (.inl h))]
    · rw [ite_eq_right h]; congr 1; exact propext ⟨fun x => prefixes.2 (.inr x), fun x => (prefixes.1 x).resolve_left h⟩
theorem law_made {s : FS} {D : Path} {m : Name} : ∀ (l : Nat) (r : List Name), r.length = l → ∀ {t : Txt} {n : Nat} (mode ok pmode : Option O), Missing s t D m r → r.length ≤ n →
    runs mkdir n (.path t, mode, some (.bool true), ok, pmode) s = (.ok (), dirs s D (m :: r)) := by
  intro l
  induction l with
  | zero =>
    intro r hl t n mode ok pmode h _
    cases List.length_eq_zero_iff.1 hl
    obtain ⟨pre, p0, e, h1, h2⟩ := h.way
    obtain ⟨rec, R⟩ := runs_eq n
    rw [R]; exact mkdir_done rec (mkdir_last h.wf e h1 h2 h.dir (h.names m List.mem_cons_self) h.free).1 ..
  | succ l ih =>
    intro r hl t n mode ok pmode h hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases List.eq_nil_or_concat r with rfl | ⟨r, c, rfl⟩
    · cases hl
    rw [List.concat_eq_append] at *
    simp only [List.length_append, List.length_cons, List.length_nil] at hl hn
    have ME := law_missing h (by simp)
    obtain ⟨pre, p0, e, h1, h2⟩ := h.way
    have hh : t.head.comps = pre ++ m :: r := by rw [Txt.head, e]; dsimp only; rw [← List.cons_append, ← List.append_assoc, List.dropLast_concat]
    have PT : parTxt t = t.head := by unfold parTxt; rw [ite_eq_right (by simp [e]), ite_eq_right (by simp [e]; omega)]
    have PN : parTxt t ≠ t := by rw [PT]; intro x; have := congrArg (fun t => t.comps.length) x; rw [hh, e] at this; simp at this
    have hp : ∀ c ∈ m :: r, Plain c := fun c m => h.names c (by simp at m ⊢; rcases m with m | m <;> simp [m])
    have H' : Missing s t.head D m r := ⟨h.wf, rfl, hp, h.free, h.dir, pre, p0, hh, h1, h2⟩
    have ⟨E, V, a, d⟩ := dirs_there h.wf h2 h.dir h.free _ r rfl hp
    have ⟨E', V', _⟩ := dirs_there h.wf h2 h.dir h.free _ (r ++ [c]) rfl h.names
    have f : (dirs s D (m :: r)).get (D ++ m :: r ++ [c]) = none := by
      refine view_none.1 ?_; rw [V, ite_eq_right (by rintro ⟨k, h, e⟩; have := congrArg List.length e; simp at this; omega)]
      refine view_none.2 ?_
      cases g : s.get (D ++ m :: r ++ [c]) with
      | none => rfl
      | some y =>
        have : ∀ (r : List Name) y, s.get (D ++ [m] ++ r) ≠ some y := by
          intro r; generalize hn : r.length = n
          induction n generalizing r with
          | zero => cases List.length_eq_zero_iff.1 hn; intro y; rw [List.append_nil, h.free]; exact fun h => nomatch h
          | succ n ih =>
            rcases List.eq_nil_or_concat r with rfl | ⟨r, x, rfl⟩
            · cases hn
            · intro y g; rw [List.concat_eq_append] at hn g; rw [← List.append_assoc] at g; obtain ⟨i, e⟩ := isDir_iff.1 (h.wf.up _ _ _ g); exact ih r (by simpa using hn) _ e
        exact (this (r ++ [c]) y (by simpa using g)).elim
    show mkdir (base (runs mkdir n)) _ s = _
    rw [(mkdir_missing (runs mkdir n) ME mode ok pmode).2 PN _ fun mode pmode => by rw [PT]; exact ih r (by omega) mode _ pmode H' (by omega)]
    obtain ⟨rec, R⟩ := runs_eq n
    rw [R, mkdir_done rec (mkdir_last (pre := pre ++ m :: r) E.wf (by simp [e]) (start_ext E h1) a d (h.names c (by simp)) f).1, ← List.cons_append, dirs_append]
theorem law_proven : Law mkdir := fun s t D m r n mode ok pmode h hn => by
  obtain ⟨pre, p0, e, h1, h2⟩ := h.way
  have ⟨E, V, _⟩ := dirs_there h.wf h2 h.dir h.free _ r rfl h.names
  refine ⟨⟨law_made _ r rfl mode ok pmode h hn, E, V⟩, fun hr => ?_⟩
  obtain ⟨rec, R⟩ := runs_eq n; rw [R]; exact (mkdir_missing rec (law_missing h hr) mode ok pmode).1

/-! Wrong bodies -/

section
variable (W : World FS O)
/-- The parent is made, and then not the path itself. -/
def noSecond : Args → F Unit := fun (self, mode, parents, ok, _) => tryX (do_ W "os.mkdir(_, _)" [self, mode.getD .none]) (on W "FileNotFoundError" fun e => do
  if (← W.truth (parents.getD (.bool false))) = false then raise e else do_ W "_.mkdir(parents=_, exist_ok=_)" [← W.attr "parent" self, .bool true, ok.getD (.bool false)])
/-- The parent is made without `parents`. -/
def noParents : Args → F Unit := fun (self, mode, parents, ok, _) => tryX (do_ W "os.mkdir(_, _)" [self, mode.getD .none]) (on W "FileNotFoundError" fun e => do
  if (← W.truth (parents.getD (.bool false))) = false then raise e else
  do_ W "_.mkdir(parents=_, exist_ok=_)" [← W.attr "parent" self, .bool false, .bool true]
  do_ W "_.mkdir(_, parents=_, exist_ok=_)" [self, .none, .bool false, ok.getD (.bool false)])
/-- `parents` is not looked at. -/
def always : Args → F Unit := fun (self, mode, _, ok, pmode) => mkdir W (self, mode, some (.bool true), ok, pmode)
/-- `exist_ok` is enough, whatever is there. -/
def anyThing : Args → F Unit := fun (self, mode, _, ok, _) => tryX (do_ W "os.mkdir(_, _)" [self, mode.getD .none]) (on W "OSError" fun e => do
  if (← W.truth (ok.getD (.bool false))) = false then raise e else return ())
/-- `exist_ok` is not looked at. -/
def noOk : Args → F Unit := fun (self, mode, _, _, _) => do_ W "os.mkdir(_, _)" [self, mode.getD .none]
/-- A directory is no failure, even without `exist_ok`. -/
def dirOk : Args → F Unit := fun (self, mode, _, _, _) => tryX (do_ W "os.mkdir(_, _)" [self, mode.getD .none]) (on W "OSError" fun e => do if (← asks W "_.is_dir()" [self]) = true then return () else raise e)
end
def a3 : Txt := { abs := true, comps := [[97], [98], [99]] }
theorem wf0 : Wf {} where
  root := rfl
  keys := by decide
  up p c n h := by have : p ++ [c] = [] := by unfold FS.get at h; simp [List.lookup] at h; split at h <;> simp_all
                   simp at this
  inos p q n m a b _ := by
    have k {p n} (h : ({} : FS).get p = some n) : p = [] := by unfold FS.get at h; simp [List.lookup] at h; split at h <;> simp_all
    rw [k a, k b]
  fresh p n h := by unfold FS.get at h; simp [List.lookup] at h; split at h <;> simp_all; rw [← h]
  names p c n h := by have : p ++ [c] = [] := by unfold FS.get at h; simp [List.lookup] at h; split at h <;> simp_all
                      simp at this
  links p i t h := by unfold FS.get at h; simp [List.lookup] at h; split at h <;> simp_all
theorem miss3 : Missing {} a3 [] [97] [[98], [99]] := ⟨wf0, rfl, by unfold Plain; decide, by decide, rfl, [], [], rfl, rfl, rfl⟩
def okay (r : Res FS O Unit) : Bool := match r.1 with | .ok _ => true | .error _ => false
def made (r : Res FS O Unit) (p : Path) : Bool := r.2.isDir p
theorem wrong_noSecond : ¬Law noSecond := fun h => by
  have := (h _ _ _ _ _ 2 none none none miss3 (by decide)).1.1; have := congrArg (made · [[97], [98], [99]]) this; revert this; decide +kernel
theorem wrong_noParents : ¬Law noParents := fun h => by
  have := (h _ _ _ _ _ 2 none none none miss3 (by decide)).1.1; have := congrArg okay this; revert this; decide +kernel
theorem wrong_always : ¬Law always := fun h => by
  have := (h _ _ _ _ _ 2 none none none miss3 (by decide)).2 (by decide); have := congrArg okay this; revert this; decide +kernel
/-- '/a' is a file, '/b' a directory. -/
def two : FS := { nodes := [([], ⟨0, .dir⟩), ([[97]], ⟨1, .file⟩), ([[98]], ⟨2, .dir⟩)], next := 3 }
theorem wrong_anyThing : ¬Fails anyThing := fun h => by
  have := h two { abs := true, comps := [[97]] } .EEXIST 0 none none (some (.bool true)) none rfl (by decide); have := congrArg okay this; revert this; decide +kernel
theorem wrong_noOk : ¬Fails noOk := fun h => by
  have := h two { abs := true, comps := [[98]] } .EEXIST 0 none none (some (.bool true)) none rfl (by decide); have := congrArg okay this; revert this; decide +kernel
theorem wrong_dirOk : ¬Fails dirOk := fun h => by
  have := h two { abs := true, comps := [[98]] } .EEXIST 0 none none none none rfl (by decide); have := congrArg okay this; revert this; decide +kernel
end PyLean.TextLibs.Pl.Mk
