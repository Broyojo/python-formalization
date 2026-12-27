import PyLean.TextLibs.Zm.CloseSpec

/-! What `extract`, `extractall`, `_sanitize_windows_name` and `_extract_member` do (Lib/zipfile/__init__.py:1871-1975). -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-- The table of the class once the function has run: each of the seven characters `:<>|"?*` to `_`, unless there was a table already -/
def filled (z : Zip) : Zip := { z with winTable := if z.winTable = [] then [(58, 95), (60, 95), (62, 95), (124, 95), (34, 95), (63, 95), (42, 95)] else z.winTable }
/-- The characters go through the table, each part loses the spaces and dots at its end, and the parts that are empty then are left out. -/
def cleaned (z : Zip) (sep : Nat) (name : T) : T := joinWith sep (((splitAt sep (name.map fun c => ((filled z).winTable.lookup c).getD c)).map rstrip).filter (· ≠ []))
def WinSpec (f : T → Nat → Z U T) : Prop := ∀ name sep s, f name sep s = (.ok (cleaned s.1 sep name), filled s.1, s.2)
theorem win_proven : WinSpec (U := U) winName := by
  intro name sep ⟨z, u⟩
  by_cases h : z.winTable = []
  · simp only [winName, bind_run, self_, set_, h, if_true, pure_run, cleaned, filled]; rfl
  · have : filled z = z := by unfold filled; rw [if_neg h]
    simp only [winName, bind_run, self_, h, if_false, pure_run, cleaned, this]

/-- The parts that are not empty, `.` or `..` -/
def safe (sep : Nat) (a : T) : T := joinWith sep ((splitAt sep a).filter fun p => ¬(p = [] ∨ p = cs "." ∨ p = cs ".."))
/-- The name inside the target directory. With `_ignore_invalid_names` a name with a drive or a root, or with a part `..`, is left out, and one that `_sanitize_windows_name` would change, and one of which nothing is left if the entry is no directory; without it the last is a ValueError and the others are cut. The table for Windows is
only made if the separator is a backslash, and not if the name has been left out before. -/
def InnerSpec (f : Info → Z U (Option T)) : Prop := ∀ i s,
  let (drive, root, a) := W.paths.splitroot (native W.os i.name)
  let b := safe W.os.sep a
  let c := if W.os.sep = 92 then cleaned s.1 92 b else b
  let s' := if W.os.sep = 92 then (filled s.1, s.2) else s
  f i s = if s.1.skipBad = true ∧ (drive ≠ [] ∨ root ≠ [] ∨ cs ".." ∈ splitAt W.os.sep a) then (.ok none, s)
    else if s.1.skipBad = true ∧ (c ≠ b ∨ (c = [] ∧ isDir W.os i = false)) then (.ok none, s')
    else if c = [] ∧ isDir W.os i = false then (.error (.valueError "Empty filename."), s')
    else (.ok (some c), s')
theorem inner_proven : InnerSpec W (innerName W) := by
  intro i ⟨z, u⟩
  obtain ⟨⟨d, r, a⟩, hq⟩ : ∃ q, W.paths.splitroot (native W.os i.name) = q := ⟨_, rfl⟩
  unfold innerName
  simp only [bind_run, self_, hq]
  have hs : joinWith W.os.sep ((splitAt W.os.sep a).filter (· ∉ [[], cs ".", cs ".."])) = safe W.os.sep a := by
    unfold safe; congr 1; congr 1; funext p; simp
  rw [hs]
  generalize safe W.os.sep a = b
  by_cases h4 : W.os.sep = 92
  · have hw := win_proven (U := U) b 92 (z, u)
    dsimp only at hw
    simp only [h4, if_true]
    generalize cleaned z 92 b = c at hw ⊢
    cases hk : z.skipBad <;> cases h5 : isDir W.os i <;> by_cases h1 : d = [] <;> by_cases h2 : r = [] <;> by_cases h3 : cs ".." ∈ splitAt 92 a <;> rcases Decidable.em (c = b) with rfl | h6 <;> by_cases h7 : c = [] <;>
      simp_all [pure_run, raise_run, bind_run]
  · simp only [h4, if_false]
    cases hk : z.skipBad <;> cases h5 : isDir W.os i <;> by_cases h1 : d = [] <;> by_cases h2 : r = [] <;> by_cases h3 : cs ".." ∈ splitAt W.os.sep a <;> by_cases h7 : b = [] <;>
      simp [h1, h2, h3, h7, pure_run, raise_run, bind_run]
/-- `os.mkdir` unless there is a directory; one that has come meanwhile is no error. -/
def MakeSteps (t : T) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop :=
  Wv.Sub (W.paths.isdir t) s.1 s.2 R fun b u => if b = true then k (s.1, u) else match W.paths.mkdir t u with
    | (.ok _, u) => k (s.1, u)
    | (.error e, u) => if W.paths.isExists e = true then Wv.Sub (W.paths.isdir t) s.1 u R fun b u => if b = true then k (s.1, u) else Err R e (s.1, u) else Err R e (s.1, u)
theorem unit_all (p : Unit → Prop) : (∀ a, p a) ↔ p () := ⟨fun h => h (), fun h _ => h⟩
theorem make_iff (t : T) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (low (makeDir W t) s) R k ↔ MakeSteps W t s R (k ()) := by
  rw [Wv.low_iff']
  unfold MakeSteps makeDir Wv.Sub
  simp only [bind_run]
  rcases hd : W.paths.isdir t s.2 with ⟨e | b, u⟩
  · simp
  · cases b
    · simp only [if_true, tryX]
      rcases hm : W.paths.mkdir t u with ⟨e | x, v⟩
      · cases hx : W.paths.isExists e
        · simp [Err, hm, hx]
        · rcases hv : W.paths.isdir t v with ⟨e' | b, w⟩
          · simp [hm, hx, hv, bind_run]
          · cases b <;> simp [hm, hx, hv, Err, bind_run, raise_run, pure_run, unit_all]
      · simp [hm, unit_all]
    · simp [pure_run, unit_all]
theorem make_sub (t : T) (c : Zip) (u : U) (R : ZR U β) (k : Zip × U → Prop) : MakeSteps W t (c, u) R k ↔ Wv.Sub (makeDir W t) c u R fun _ v => k (c, v) :=
  ((Wv.low_iff' (makeDir W t) (c, u) R fun _ => k).symm.trans (make_iff W t (c, u) R fun _ => k)).symm
/-- A name is looked up. If its name inside of the target directory is none, that is the answer. Else the path is joined and normalized, its directory is made if there is none; an entry for a directory is made as one, and any other is opened with the password that is given and copied to the new file in pieces, after which the new
file and the member are closed, whatever happened. The answer is the path. -/
def MemberOutSteps (fuel : Nat) : Nm × T × Pwd → Zip × U → ZR U (Option T) → Prop := fun a s R =>
  let go := fun (r : Nat) (s : Zip × U) => let i := s.1.objs.getD r {}
    Then (innerName W i s) R fun n s => match n with
    | none => Ret R none s
    | some n =>
      let t := W.paths.normpath (W.paths.join a.2.1 n)
      let up := W.paths.dirname t
      let fin := fun (s : Zip × U) => if isDir W.os i = true then MakeSteps W t s R fun s => Ret R (some t) s
        else Then (openR W (.info r) a.2.2 s) R fun f s => Then (Using W f (do
          let o ← low (low (low (W.openF t (cs "wb"))))
          finallyX (copyX (extRead (extOf W f.n) fuel (some W.bufsize)) (fun d => low (low (low (do let _ ← W.write o d)))) fuel) (low (low (low (W.close o))))) s) R fun _ s => Ret R (some t) s
      if up = [] then fin s else Wv.Sub (W.paths.exists_ up) s.1 s.2 R fun b u => if b = true then fin (s.1, u) else Wv.Sub (W.paths.makedirs up) s.1 u R fun _ u => fin (s.1, u)
  match a.1 with
  | .info r => go r s
  | .name t => Then (getinfo t s) R go
theorem memberOut_only (fuel : Nat) : Only (MemberOutSteps W fuel) fun a => extractMember W fuel a.1 a.2.1 a.2.2 := by
  intro a s R
  obtain ⟨m, t, p⟩ := a
  rw [then_run]
  unfold extractMember MemberOutSteps
  have key : ∀ (r : Nat) (s s' : Zip × U) (n : Option T), (match n with
      | none => Ret R none s'
      | some n =>
        let t' := W.paths.normpath (W.paths.join t n)
        let up := W.paths.dirname t'
        let fin := fun (s' : Zip × U) => if isDir W.os (s.1.objs.getD r {}) = true then MakeSteps W t' s' R fun s => Ret R (some t') s
          else Then (openR W (.info r) p s') R fun f s => Then (Using W f (do
            let o ← low (low (low (W.openF t' (cs "wb"))))
            finallyX (copyX (extRead (extOf W f.n) fuel (some W.bufsize)) (fun d => low (low (low (do let _ ← W.write o d)))) fuel) (low (low (low (W.close o))))) s) R fun _ s => Ret R (some t') s
        if up = [] then fin s' else Wv.Sub (W.paths.exists_ up) s'.1 s'.2 R fun b u => if b = true then fin (s'.1, u) else Wv.Sub (W.paths.makedirs up) s'.1 u R fun _ u => fin (s'.1, u)) ↔
      Then (extractTo W fuel r (s.1.objs.getD r {}) t p n s') R fun a s => R = (.ok a, s) := by
    intro r s s' n
    unfold extractTo
    cases n with
    | none => simp only [then_pure, Ret]
    | some n =>
      dsimp only
      generalize W.paths.normpath (W.paths.join t n) = t'
      by_cases hu : W.paths.dirname t' = [] <;> simp only [hu, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> ways [make_iff, using_eq]
      · goz
        exact make_sub W t' s'.1 s'.2 R fun s => R = (.ok (some t'), s)
      · refine Wv.sub_congr fun b u => ?_
        cases b <;> simp only [if_true, if_false, Bool.false_eq_true, reduceCtorEq] <;> goz <;> exact make_sub W t' _ _ R fun s => R = (.ok (some t'), s)
  cases m <;> dsimp only <;> ways []
  · exact then_congr fun r s => then_congr fun n s' => key r s s' n
  · exact then_congr fun n s' => key _ s s' n
/-- No path is the current directory; any other goes through `os.fspath`. -/
def TargetSteps (path : Option P) (s : Zip × U) (R : ZR U β) (k : T → Zip × U → Prop) : Prop := match path with
  | none => Wv.Sub W.paths.getcwd s.1 s.2 R fun t u => k t (s.1, u)
  | some p => Wv.Sub (W.fspath p) s.1 s.2 R fun t u => k t (s.1, u)
theorem target_iff (path : Option P) (s : Zip × U) (R : ZR U β) (k : T → Zip × U → Prop) : Then (low (targetDir W path) s) R k ↔ TargetSteps W path s R k := by
  rw [Wv.low_iff']; cases path <;> exact Iff.rfl
def ExtractSteps (fuel : Nat) : Nm × Option P × Pwd → Zip × U → ZR U (Option T) → Prop := fun a s R => TargetSteps W a.2.1 s R fun t s => R = extractMember W fuel a.1 t a.2.2 s
theorem extract_only (fuel : Nat) : Only (ExtractSteps W fuel) fun a => extract W fuel a.1 a.2.1 a.2.2 := by
  intro a s R
  rw [then_run]
  unfold extract ExtractSteps
  rw [then_bind, target_iff]
  cases a.2.1 <;> exact Wv.sub_congr fun t u => then_run
/-- The members that are given, or all names, one after another with the same directory and password; the first exception ends it. The names are those of `namelist`, so one that is there twice is extracted twice, and they are taken before the directory is asked for. What `_extract_member` answers is not given back. -/
def ExtractallSteps (fuel : Nat) : Option P × Option (List Nm) × Pwd → Zip × U → ZR U Unit → Prop := fun a s R =>
  TargetSteps W a.1 s R fun t s' =>
    let rec go : List Nm → Zip × U → Prop
      | [], s => Ret R () s
      | m :: l, s => Then (extractMember W fuel m t a.2.2 s) R fun _ s => go l s
    go (a.2.1.getD (s.1.files.map fun r => .name (s.1.objs.getD r {}).name)) s'
theorem extractall_only (fuel : Nat) : Only (ExtractallSteps W fuel) fun a => extractall W fuel a.1 a.2.1 a.2.2 := by
  intro a s R
  obtain ⟨p, m, w⟩ := a
  rw [then_run]
  have key : ∀ t l s, ExtractallSteps.go W fuel (p, m, w) R t l s ↔ Then (extractall.go W fuel w t l s) R fun a s => R = (.ok a, s) := by
    intro t l
    induction l with
    | nil => intro s; simp only [ExtractallSteps.go, extractall.go, then_pure, Ret]
    | cons m l ih =>
      intro s
      simp only [ExtractallSteps.go, extractall.go]
      rw [then_bind]
      exact then_congr fun _ s => ih s
  unfold extractall ExtractallSteps
  cases m <;> dsimp only <;> rw [then_bind]
  · have hn : namelist s = (.ok (s.1.files.map fun r => (s.1.objs.getD r {}).name), s) := rfl
    rw [hn, then_ok]
    show _ ↔ Then ((low (targetDir W p) >>= fun t => extractall.go W fuel w t ((s.1.files.map fun r => (s.1.objs.getD r {}).name).map Nm.name)) s) R _
    rw [then_bind, target_iff]
    cases p <;> exact Wv.sub_congr fun t u => by
      have e : (s.1.files.map fun r => (s.1.objs.getD r {}).name).map Nm.name = s.1.files.map fun r => .name (s.1.objs.getD r {}).name := by simp [List.map_map, Function.comp_def]
      rw [e]; exact key _ _ _
  · rw [then_pure, then_bind, target_iff]
    cases p <;> exact Wv.sub_congr fun t u => key _ _ _
end
end PyLean.TextLibs.Zm
