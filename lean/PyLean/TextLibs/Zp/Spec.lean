import PyLean.TextLibs.Zp.Path

/-! What the bodies of Lib/zipfile/_path/__init__.py do, step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.UnicodeObj (unicodeRepr)
open PyLean.TextLibs.Wv (low self_ set_ lift within Within sub_congr within_congr)

/-! ### Texts and lists -/

theorem dw_idem (f : Nat → Bool) : ∀ l : T, (l.dropWhile f).dropWhile f = l.dropWhile f
  | [] => rfl
  | a :: r => by
    by_cases h : f a = true
    · simp only [List.dropWhile_cons, h, if_true]; exact dw_idem f r
    · simp [List.dropWhile_cons, h]
theorem rsl_idem (p : T) : rsl (rsl p) = rsl p := by simp only [rsl, List.reverse_reverse, dw_idem]
theorem dw_len (f : Nat → Bool) (l : T) : (l.dropWhile f).length ≤ l.length := (List.dropWhile_sublist f).length_le
theorem rsl_len (p : T) : (rsl p).length ≤ p.length := by simpa [rsl] using dw_len (· == 47) p.reverse
theorem dirname_rsl (p : T) : rsl (dirnameT p) = rsl (headT p) := by unfold dirnameT; split <;> simp [rsl_idem]
theorem dw_last (l : T) (h : l.dropWhile (· == 47) = l) (hne : l ≠ []) : (l.dropWhile (· != 47)).length < l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a r =>
    have ha : (a == 47) = false := by
      cases hc : a == 47 with
      | false => rfl
      | true =>
        simp only [List.dropWhile_cons, hc, if_true] at h
        have h1 := congrArg List.length h; have h2 := dw_len (· == 47) r
        simp only [List.length_cons] at h1; omega
    have : (a != 47) = true := by simp [bne, ha]
    simp only [List.dropWhile_cons, this, if_true, List.length_cons]
    have := dw_len (· != 47) r; omega
theorem dirname_len (p : T) (h : rsl p = p) (hne : p ≠ []) : (dirnameT p).length < p.length := by
  have h1 : (headT p).length < p.length := by
    have := dw_last p.reverse (by have := congrArg List.reverse h; simpa [rsl] using this) (by simpa using hne)
    simpa [headT] using this
  unfold dirnameT; split
  · exact h1
  · exact Nat.lt_of_le_of_lt (rsl_len _) h1
theorem anc_stop (k : Nat) (p : T) (h : rsl p = []) : ancGo k p = [] := by cases k <;> simp [ancGo, h]
/-- The loop goes on with a text that is stripped, or is over -/
theorem anc_strip (k : Nat) (p : T) : ancGo k (dirnameT p) = ancGo k (rsl (dirnameT p)) := by
  rw [dirname_rsl]; unfold dirnameT
  by_cases h : rsl (headT p) = []
  · rw [if_pos h, h, anc_stop k _ h, anc_stop k _ (by rfl)]
  · rw [if_neg h]
theorem anc_fuel : ∀ (k j : Nat) (p : T), rsl p = p → p.length < k → p.length < j → ancGo k p = ancGo j p
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | k + 1, j + 1, p, h, h1, h2 => by
    simp only [ancGo]
    by_cases h0 : rsl p = []
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      have hl := dirname_len p h (by intro hc; subst hc; exact h0 rfl)
      have hr := rsl_len (dirnameT p)
      rw [anc_strip, anc_strip j, anc_fuel k j _ (rsl_idem _) (by omega) (by omega)]
/-- `_ancestry`: nothing if there are only slashes; else the path without the slashes at its end, and then the ancestry of its `dirname`. This fixes the function, since the texts get shorter. -/
def AncestrySpec (f : T → List T) : Prop := ∀ p, f p = if rsl p = [] then [] else rsl p :: f (dirnameT (rsl p))
theorem ancestry_proven : AncestrySpec ancestry := by
  intro p
  unfold ancestry
  rw [ancGo, rsl_idem]
  by_cases h : rsl p = []
  · simp [h]
  · rw [if_neg h, if_neg h, anc_strip]
    have hl := dirname_len (rsl p) (rsl_idem p) h
    have h1 := rsl_len p; have h2 := rsl_len (dirnameT (rsl p))
    rw [anc_fuel p.length ((dirnameT (rsl p)).length + 1) _ (rsl_idem _) (by omega) (by omega)]
/-- `_parents`: the ancestry without its first item -/
def ParentsSpec (f : T → List T) : Prop := ∀ p, f p = (ancestry p).tail
theorem parents_proven : ParentsSpec parents := fun p => by simp [parents]
/-- `_difference`: the items that are not in the second, in their order and as often as they are there -/
def DifferenceSpec (f : List T → List T → List T) : Prop := (∀ s, f [] s = []) ∧ (∀ x m s, x ∈ s → f (x :: m) s = f m s) ∧ ∀ x m s, x ∉ s → f (x :: m) s = x :: f m s
theorem difference_proven : DifferenceSpec difference := ⟨fun _ => rfl, fun x m s h => by simp [difference, h], fun x m s h => by simp [difference, h]⟩
theorem mem_dedupe (x : T) : ∀ l : List T, x ∈ dedupe l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: r => by
    simp only [dedupe, List.mem_cons, List.mem_filter, mem_dedupe x r, decide_eq_true_eq]
    by_cases h : x = a <;> simp [h]
theorem idx_ne {a x : T} {r : List T} (h : a ≠ x) : (a :: r).idxOf x = r.idxOf x + 1 := by simp [List.idxOf_cons, beq_eq_false_iff_ne.2 h, cond]
/-- In the order of their first places -/
theorem dedupe_order : ∀ l : List T, (dedupe l).Pairwise fun x y => l.idxOf x < l.idxOf y
  | [] => List.Pairwise.nil
  | a :: r => by
    refine List.Pairwise.cons ?_ ?_
    · intro y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      rw [List.idxOf_cons_self, idx_ne (Ne.symm hy.2)]; omega
    · refine ((dedupe_order r).filter _).imp_of_mem ?_
      intro x y hx hy h
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      rw [idx_ne (Ne.symm hx.2), idx_ne (Ne.symm hy.2)]; omega
/-- `_implied_dirs`: the parents of all names, name by name and the nearest first, each with a slash. A text is in the answer exactly if it is one of them and no name itself; and the answer has them in the order of their first places, so each once. -/
def ImpliedSpec (f : List T → List T) : Prop := ∀ names, let all := difference ((names.flatMap parents).map (· ++ [47])) names
  (∀ d, d ∈ f names ↔ d ∉ names ∧ ∃ n ∈ names, ∃ p ∈ parents n, d = p ++ [47]) ∧ (f names).Pairwise fun x y => all.idxOf x < all.idxOf y
theorem implied_proven : ImpliedSpec implied := by
  intro names
  refine ⟨fun d => ?_, dedupe_order _⟩
  simp only [implied, mem_dedupe, difference, List.mem_filter, List.mem_map, List.mem_flatMap, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, ⟨n, hn, hp⟩, rfl⟩, h⟩; exact ⟨h, n, hn, p, hp, rfl⟩
  · rintro ⟨h, n, hn, p, hp, rfl⟩; exact ⟨⟨p, ⟨n, hn, hp⟩, rfl⟩, h⟩

section
variable {U O α β : Type} (W : PW U O)
abbrev HR (U O α : Type) := Res (Zip O × U) α

/-! ### The archives -/

/-- `__init__`: the arguments are kept in `_saved___init__` first, also if `ZipFile.__init__`, which gets them all, then raises -/
def StateInitSteps : List O × Kw O → Zip O × U → HR U O Unit → Prop := fun a s R => R = W.zinit a.1 a.2 ({ s.1 with saved := some a }, s.2)
theorem stateInit_only : Only (StateInitSteps W) fun a => stateInit W a.1 a.2 := fun _ _ _ => Iff.rfl
/-- `__getstate__`: what is kept, or an AttributeError with the name of the class; nothing changes -/
def GetStateSpec (f : H U O (List O × Kw O)) : Prop := ∀ s, f s = (match s.1.saved with | some a => .ok a | none => .error (.named "AttributeError" ("'" ++ s.1.cls.name ++ "' object has no attribute '_saved___init__'")), s)
theorem getState_proven : GetStateSpec (U := U) (O := O) getState := by
  intro s; simp only [getState, bind_run, self_]
  cases s.1.saved with
  | none => simp [bind_run, self_, raise_run, toString, String.append_assoc]
  | some a => rfl
/-- `__setstate__`: only `ZipFile.__init__` with the arguments; `_saved___init__` is not set -/
def SetStateSteps : List O × Kw O → Zip O × U → HR U O Unit → Prop := fun a s R => R = W.zinit a.1 a.2 s
theorem setState_only : Only (SetStateSteps W) (setState W) := fun _ _ _ => Iff.rfl

/-- The names of the entries, and with the directories that they imply behind them -/
def own (z : Zip O) : List T := z.files.map (·.name)
def full (z : Zip O) : List T := own z ++ implied (own z)
/-- What `namelist()` gives, and the archive after it: a `FastLookup` makes the list once, and keeps it -/
def seen (z : Zip O) : List T := match z.cls with | .zip => own z | .complete => full z | .fast => z.cnames.getD (full z)
def seenZ (z : Zip O) : Zip O := match z.cls with | .fast => { z with cnames := some (z.cnames.getD (full z)) } | _ => z
/-- The same for the set of names, which a `FastLookup` keeps too -/
def setOf (z : Zip O) : List T := match z.cls with | .fast => z.cset.getD (dedupe (seen z)) | _ => dedupe (seen z)
def setZ (z : Zip O) : Zip O := match z.cls with | .fast => (match z.cset with | some _ => z | none => { seenZ z with cset := some (dedupe (seen z)) }) | _ => z
/-- `CompleteDirs.namelist` gives the names and the implied directories, made anew by each call. `FastLookup.namelist` and `_namelist` give the list that is kept, or make this one and keep it. -/
def NamesSpec (complete prop fast : H U O (List T)) : Prop := (∀ s, complete s = (.ok (full s.1), s)) ∧
  (∀ s, prop s = (.ok (s.1.cnames.getD (full s.1)), { s.1 with cnames := some (s.1.cnames.getD (full s.1)) }, s.2)) ∧ ∀ s, fast s = prop s
theorem names_proven : NamesSpec (U := U) (O := O) cNames fNamesProp fNames := by
  refine ⟨fun s => rfl, fun s => ?_, fun s => rfl⟩
  rcases s with ⟨z, u⟩
  simp only [fNamesProp, bind_run, self_]
  cases h : z.cnames with
  | none => simp [bind_run, cNames, zfNames, self_, pure_run, set_, full, own]
  | some l => simp only [pure_run, Option.getD_some]; rw [← h]
theorem names_run (s : Zip O × U) : names s = (.ok (seen s.1), seenZ s.1, s.2) := by
  rcases s with ⟨z, u⟩
  simp only [names, bind_run, self_, seen, seenZ]
  cases h : z.cls with
  | zip => rfl
  | complete => rfl
  | fast =>
    refine (names_proven.2.1 (z, u)).trans ?_
    simp only [h]
/-- `CompleteDirs._name_set` is the set of what `namelist` of the object gives, which a `FastLookup` keeps. `FastLookup._name_set` and `_name_set_prop` give the set that is kept, or make this one and keep it. As lists: each name once. -/
def SetSpec (complete prop fast : H U O (List T)) : Prop := (∀ s, complete s = (.ok (dedupe (seen s.1)), seenZ s.1, s.2)) ∧
  (∀ s, prop s = match s.1.cset with | some l => (.ok l, s) | none => (.ok (dedupe (seen s.1)), { seenZ s.1 with cset := some (dedupe (seen s.1)) }, s.2)) ∧ ∀ s, fast s = prop s
theorem cSet_run (s : Zip O × U) : cSet s = (.ok (dedupe (seen s.1)), seenZ s.1, s.2) := by simp only [cSet, bind_run, names_run, pure_run]
theorem set_proven : SetSpec (U := U) (O := O) cSet fSetProp fSet := by
  refine ⟨cSet_run, fun s => ?_, fun s => rfl⟩
  simp only [fSetProp, bind_run, self_]
  cases h : s.1.cset with
  | none => simp [bind_run, cSet_run, set_, pure_run]
  | some l => rfl
/-- `self._name_set()`: a plain `ZipFile` has none -/
theorem nameSet_run (s : Zip O × U) (h : s.1.cls ≠ .zip) : nameSet s = (.ok (setOf s.1), setZ s.1, s.2) := by
  rcases s with ⟨z, u⟩
  simp only [nameSet, bind_run, self_, setOf, setZ]
  cases hc : z.cls with
  | zip => exact absurd hc h
  | complete => simp only [cSet_run, seenZ, hc]
  | fast =>
    refine (set_proven.2.1 (z, u)).trans ?_
    dsimp only
    cases z.cset <;> rfl
def noSet : PyExc := .named "AttributeError" "'ZipFile' object has no attribute '_name_set'"
theorem nameSet_zip (s : Zip O × U) (h : s.1.cls = .zip) : nameSet s = (.error noSet, s) := by simp only [nameSet, bind_run, self_, h]; rfl
/-- The set of names, and the archive after it was asked for -/
def OnSet (s : Zip O × U) (R : HR U O β) (k : List T → Zip O × U → Prop) : Prop := if s.1.cls = .zip then Err R noSet s else k (setOf s.1) (setZ s.1, s.2)
theorem onSet_iff (s : Zip O × U) (R : HR U O β) (k : List T → Zip O × U → Prop) : Then (nameSet s) R k ↔ OnSet s R k := by
  unfold OnSet; split
  · rename_i h; rw [nameSet_zip s h]; exact then_error _ _ _ _
  · rename_i h; rw [nameSet_run s h]; exact then_ok _ _ _ _
theorem onNames_iff (s : Zip O × U) (R : HR U O β) (k : List T → Zip O × U → Prop) : Then (names s) R k ↔ k (seen s.1) (seenZ s.1, s.2) := by rw [names_run]; exact then_ok _ _ _ _

/-- `resolve_dir`: the name with a slash if that is a name and the name itself is none; else the name -/
def ResolveSteps : T → Zip O × U → HR U O T → Prop := fun n s R => OnSet s R fun l s => if n ∉ l ∧ n ++ [47] ∈ l then Ret R (n ++ [47]) s else Ret R n s
theorem resolve_only : Only (ResolveSteps (U := U) (O := O)) resolveDir := by
  intro n s R; rw [then_run]; simp only [resolveDir, ResolveSteps]; ways [onSet_iff]
  unfold OnSet; split
  · rfl
  · dsimp only; split <;> rfl
def noItem (n : T) : PyExc := .keyError (str (cs "There is no item named " ++ unicodeRepr n ++ cs " in the archive"))
/-- `getinfo`: the entry that the name has in `NameToInfo`. Without one, a name that ends in a slash and is in the set of names gives a new `ZipInfo` of this name, which the archive does not keep; any other name is the KeyError of `ZipFile.getinfo`. The set is asked for only then. -/
def GetInfoSteps : T → Zip O × U → HR U O Inf → Prop := fun n s R => match s.1.names.lookup n with
  | some i => Ret R i s
  | none => if n.getLast? ≠ some 47 then Err R (noItem n) s else OnSet s R fun l s => if n ∉ l then Err R (noItem n) s else Ret R { id := none, name := n } s
theorem getInfo_only : Only (GetInfoSteps (U := U) (O := O)) getInfo := by
  intro n s R; rw [then_run]; simp only [getInfo, GetInfoSteps, impliedInfo]; ways [onSet_iff]
  cases s.1.names.lookup n <;> dsimp only <;> ways [onSet_iff] <;> exact Iff.rfl
/-- `make`: a `CompleteDirs`, so a `FastLookup` too, is given back as it is; another archive is given back itself with a new class, `CompleteDirs` if there is no r in its mode, else the class asked for, and nothing else changed. Anything else is the only argument for a new object of the class. -/
def MakeSteps : Cls × Src O → U → Res U (Bool × Zip O) → Prop := fun a s R => match a.2 with
  | .zip z => if z.cls = .zip then Ret R (true, { z with cls := if 114 ∈ z.mode then a.1 else .complete }) s else Ret R (true, z) s
  | .other x => Within (W.zinit [x] []) { cls := a.1, saved := some ([x], []) } s R fun _ z s => Ret R (false, z) s
theorem make_only : Only (MakeSteps W) fun a => make W a.1 a.2 := by
  rintro ⟨c, x⟩ s R; rw [then_run]
  cases x with
  | zip z =>
    simp only [make, MakeSteps]; ways []
    by_cases h : z.cls = .zip <;> by_cases h' : 114 ∈ z.mode <;> simp [h, h']
  | other x => simp only [make, MakeSteps]; ways []; exact Iff.rfl
/-- The names are written one after another, with no bytes; the first exception ends it -/
def Written : List T → Zip O × U → HR U O Unit → Prop
  | [], s, R => Ret R () s
  | n :: r, s, R => Then (W.writestr n s) R fun _ s => Written r s R
theorem written_iff : ∀ (l : List T) (s : Zip O × U) (R : HR U O Unit), R = writeAll W l s ↔ Written W l s R
  | [], s, R => Iff.rfl
  | n :: r, s, R => by rw [then_run]; simp only [writeAll, Written]; ways []; exact then_congr fun _ s => by rw [← then_run]; exact written_iff r s R
/-- `inject`: each directory that the names of the archive imply is written. The names are asked for once, before the first is written. -/
def InjectSteps : Zip O × U → HR U O Unit → Prop := fun s R => Written W (implied (seen s.1)) (seenZ s.1, s.2) R
theorem inject_only : Only (fun (_ : Unit) => InjectSteps W) fun _ => inject W := by
  intro _ s R; refine (written_iff W _ _ R).symm.trans ?_; simp only [inject, bind_run, names_run]

/-! ### `Path` -/

/-- An encoding given twice is a TypeError; one that is not given is None. `io.text_encoding` gets it with the stack level 3, on PyPy before 7.3.19 the level 4. Its answer comes back with the other arguments as they are. -/
def ExtractSteps : List O × Kw O → U → Res U (O × List O × Kw O) → Prop := fun a s R =>
  let level : Int := if W.impl = cs "pypy" ∧ older W.pypy = true then 4 else 3
  let go (e : O) (r : List O) : Prop := Then (W.textEnc e level s) R fun e s => Ret R (e, r, a.2.filter (·.1 ≠ cs "encoding")) s
  match a.1, a.2.lookup (cs "encoding") with
  | [], none => go W.none []
  | [], some e => go e []
  | e :: r, none => go e r
  | _ :: _, some _ => Err R (.typeError "_extract_text_encoding() got multiple values for argument 'encoding'") s
theorem extract_only : Only (ExtractSteps W) fun a => extract W a.1 a.2 := by
  rintro ⟨a, k⟩ s R; rw [then_run]
  have hl : (3 + if W.impl = cs "pypy" ∧ older W.pypy = true then 1 else 0 : Int) = if W.impl = cs "pypy" ∧ older W.pypy = true then 4 else 3 := by split <;> rfl
  simp only [extract, ExtractSteps, hl]
  cases a <;> cases k.lookup (cs "encoding") <;> ways [] <;> simp [then_bind, then_pure, tooMany, Ret, Err, toString, then_raise] <;> rfl
/-- `Path.__init__`: `root` is what `FastLookup.make` gives for the source, `at` the text -/
def InitSteps : Src O × T → U → Res U ((Bool × Zip O) × T) → Prop := fun a s R => Then (make W .fast a.1 s) R fun r s => Ret R (r, a.2) s
theorem init_only : Only (InitSteps W) fun a => initP W a.1 a.2 := by
  rintro ⟨x, a⟩ s R; rw [then_run]; simp only [initP, InitSteps]; ways []
/-- The archive after a path was made on it: one that is a `CompleteDirs` stays as it is -/
def made (z : Zip O) : Zip O := if z.cls = .zip then { z with cls := if 114 ∈ z.mode then .fast else .complete } else z
/-- `_next`: a path of the same class on the same archive, with the given text -/
def NextSpec (f : Nat → T → H U O Pth) : Prop := ∀ c a s, f c a s = (.ok ⟨c, a⟩, made s.1, s.2)
theorem next_proven : NextSpec (next W) := by
  intro c a s
  have : make W .fast (.zip s.1) s.2 = (.ok (true, made s.1), s.2) := by
    simp only [make, made]; by_cases h : s.1.cls = .zip <;> by_cases h' : 114 ∈ s.1.mode <;> simp [h, h', pure_run]
  simp only [next, bind_run, self_, low, initP, this, pure_run, set_]
/-- `__str__`: the name of the archive, `:zipfile:` if it has none, joined with `at` if that is not empty. `__repr__`: the class, and the reprs of the name of the archive and of `at`. Neither changes anything. -/
def StrSpec (f : T → H U O T) : Prop := ∀ a s, f a s = (.ok (let root := s.1.filename.getD (cs ":zipfile:"); if a = [] then root else joinT root [a]), s)
theorem str_proven : StrSpec (U := U) (O := O) strP := by intro a s; simp only [strP, bind_run, self_, pure_run, strOf]; by_cases h : a = [] <;> simp [h]
def ReprSpec (f : Pth → H U O T) : Prop := ∀ p s, f p s = (.ok (W.clsName p.cls ++ cs "(" ++ (match s.1.filename with | some f => unicodeRepr f | none => cs "None") ++ cs ", " ++ unicodeRepr p.at_ ++ cs ")"), s)
theorem repr_proven : ReprSpec W (reprP W) := fun _ _ => rfl
/-- `__eq__`: NotImplemented (none) for another class, not only for one that is no path; else True exactly if the archive is the same object and `at` the same text. `__hash__` is the hash of these two, so without the class. -/
def EqSpec (f : Key → Key → Option Bool) : Prop := (∀ s o, s.cls ≠ o.cls → f s o = none) ∧ ∀ s o, s.cls = o.cls → ∃ b, f s o = some b ∧ (b = true ↔ s = o)
theorem eq_proven : EqSpec eqP := by
  refine ⟨fun s o h => by simp [eqP, h], fun s o h => ⟨decide (s.root = o.root ∧ s.at_ = o.at_), by simp [eqP, h], ?_⟩⟩
  rcases s with ⟨a, b, c⟩; rcases o with ⟨a', b', c'⟩; simp_all
def HashSpec (f : Key → M U Int) : Prop := ∀ s, f s = W.hash s.root s.at_
theorem hash_proven : HashSpec W (hashP W) := fun _ => rfl
/-- `is_dir`: `at` is empty or ends in a slash; the archive is not asked. -/
def IsDirSpec (f : T → Bool) : Prop := ∀ a, f a = true ↔ a = [] ∨ ∃ b, a = b ++ [47]
theorem isDir_proven : IsDirSpec isDir := by
  intro a; simp only [isDir, Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨b, h⟩ => by subst h; simp⟩
  obtain ⟨b, hb⟩ := List.getLast?_eq_some_iff.1 h; exact ⟨b, hb⟩
/-- `exists`: `at` is in the set of names. `is_file`: that, and `is_dir` is not true. -/
def ExistsSteps : T → Zip O × U → HR U O Bool → Prop := fun a s R => OnSet s R fun l s => Ret R (decide (a ∈ l)) s
def IsFileSteps : T → Zip O × U → HR U O Bool → Prop := fun a s R => OnSet s R fun l s => Ret R (decide (a ∈ l) && !isDir a) s
theorem exists_only : Only (ExistsSteps (U := U) (O := O)) exists_ := by intro a s R; rw [then_run]; simp only [exists_, ExistsSteps]; ways [onSet_iff]
theorem isFile_only : Only (IsFileSteps (U := U) (O := O)) isFile := by intro a s R; rw [then_run]; simp only [isFile, exists_, IsFileSteps]; ways [onSet_iff]
/-- `open`: a directory is an IsADirectoryError and an empty mode an IndexError. If the first letter of the mode is r, a path that does not exist is a FileNotFoundError; the text of both is that of the path. The archive opens `at` with only the first letter and the password. With a b in the mode, more arguments are a ValueError, after the member was opened, which stays open; else the stream is given. Without a b it is wrapped, with the encoding, and all other arguments passed on. -/
def OpenSteps : T × T × List O × O × Kw O → Zip O × U → HR U O Nat → Prop := fun a s R =>
  let (at_, mode, args, pwd, kw) := a
  if isDir at_ = true then Err R (.named "IsADirectoryError" (str (strOf s.1 at_))) s
  else match mode with
  | [] => Err R (.indexError "string index out of range") s
  | m :: _ =>
    let go (s : Zip O × U) : Prop := Then (W.zopen at_ [m] pwd s) R fun f s =>
      if 98 ∈ mode then if args = [] ∧ kw = [] then Ret R f s else Err R (.valueError "encoding args invalid for binary operation") s
      else Wv.Sub (extract W args kw) s.1 s.2 R fun e u => Wv.Sub (W.wrap f e.1 e.2.1 e.2.2) s.1 u R fun n u => Ret R n (s.1, u)
    if m = 114 then OnSet s R fun l s => if at_ ∉ l then Err R (.named "FileNotFoundError" (str (strOf s.1 at_))) s else go s
    else go s
theorem open_only : Only (OpenSteps W) fun a => openP W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  rintro ⟨a, mode, args, pwd, kw⟩ s R; rw [then_run]; simp only [openP, OpenSteps]
  by_cases h : isDir a = true
  · simp only [h, if_true]; ways [strP]
  · simp only [h, if_false, Bool.false_eq_true]
    cases mode with
    | nil => dsimp only; ways []
    | cons m r =>
      dsimp only; ways [missing, strP, exists_, onSet_iff]
      have key : ∀ s : Zip O × U, (Then (W.zopen a [m] pwd s) R fun f s => if 98 ∈ m :: r then if args ≠ [] ∨ kw ≠ [] then R = (.error (.valueError "encoding args invalid for binary operation"), s) else R = (.ok f, s)
          else Wv.Sub (extract W args kw) s.1 s.2 R fun e u => Wv.Sub (W.wrap f e.1 e.2.1 e.2.2) s.1 u R fun n u => R = (.ok n, s.1, u)) ↔
          Then (W.zopen a [m] pwd s) R fun f s => if 98 ∈ m :: r then if args = [] ∧ kw = [] then R = (.ok f, s) else R = (.error (.valueError "encoding args invalid for binary operation"), s)
          else Wv.Sub (extract W args kw) s.1 s.2 R fun e u => Wv.Sub (W.wrap f e.1 e.2.1 e.2.2) s.1 u R fun n u => R = (.ok n, s.1, u) := by
        intro s; refine then_congr fun f s => ite_iff ?_ Iff.rfl
        by_cases h1 : args = [] <;> by_cases h2 : kw = [] <;> simp [h1, h2]
      by_cases hm : m = 114
      · simp only [hm, if_true]; subst hm; unfold OnSet; split
        · exact Iff.rfl
        · dsimp only
          by_cases ha : a ∈ setOf s.1
          · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, if_false, not_true_eq_false]; exact (key _).symm
          · simp only [ha, decide_false, Bool.not_false, if_true, not_false_eq_true]
      · simp only [hm, if_false, Bool.false_eq_true]; exact (key _).symm
/-- `filename`: `pathlib.Path` of the name of the archive, joined with `at`. `_base`: `PurePosixPath` of `at`, for the root `filename`. -/
def FilenameSteps : T → Zip O × U → HR U O O → Prop := fun a s R => Wv.Sub (W.plib s.1.filename) s.1 s.2 R fun q u => Wv.Sub (W.pjoin q a) s.1 u R fun q u => Ret R q (s.1, u)
theorem filename_only : Only (FilenameSteps W) (filenameP W) := by intro a s R; rw [then_run]; simp only [filenameP, FilenameSteps]; ways []
def BaseSteps : T → Zip O × U → HR U O O → Prop := fun a s R => if a = [] then FilenameSteps W a s R else Wv.Sub (W.pure_ a) s.1 s.2 R fun q u => Ret R q (s.1, u)
theorem base_only : Only (BaseSteps W) (base W) := by
  intro a s R; simp only [base, BaseSteps]
  by_cases h : a = []
  · subst h; simp only [ne_eq, not_true_eq_false, if_false, if_true]; exact filename_only W [] s R
  · simp only [ne_eq, h, not_false_eq_true, if_true, if_false]; rw [then_run]; ways []
/-- `name`, `suffix`, `suffixes` and `stem` are the attributes of the same name of `_base()`. -/
def AttrsSpec (name suffix suffixes stem : T → H U O O) : Prop :=
  let ask (n : String) : T → Zip O × U → HR U O O → Prop := fun a s R => Then (base W a s) R fun q s => Wv.Sub (W.pattr q n) s.1 s.2 R fun v u => Ret R v (s.1, u)
  Only (ask "name") name ∧ Only (ask "suffix") suffix ∧ Only (ask "suffixes") suffixes ∧ Only (ask "stem") stem
theorem attrs_proven : AttrsSpec W (nameP W) (suffixP W) (suffixesP W) (stemP W) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a s R <;> rw [then_run] <;> simp only [nameP, suffixP, suffixesP, stemP] <;> ways []
/-- `__enter__`, `read()` of what it gives, and `__exit__` of the stream also after an exception of `read`, whose place an exception of `__exit__` takes -/
def WithSteps : Nat → U → Res U O → Prop := fun f s R => Then (W.enter f s) R fun v s => ∃ R1, R1 = W.read v s ∧ Then (W.exit f R1.2) R fun _ s => R = (R1.1, s)
theorem with_only : Only (WithSteps W) (withRead W) := by
  intro f s R; rw [then_run]; simp only [withRead, WithSteps]; ways []
  exact then_congr fun v s => by rw [← then_run]; exact finally_ex fun _ => Iff.rfl
/-- `read_text`: the encoding is found first; then `open` with the mode r, that encoding and all other arguments, of which `pwd` is the password and `mode` a TypeError; all is read in a `with`. `read_bytes`: the same with the mode rb and no arguments. -/
def ReadTextSteps : T × List O × Kw O → Zip O × U → HR U O O → Prop := fun a s R => Wv.Sub (extract W a.2.1 a.2.2) s.1 s.2 R fun e u =>
  if (e.2.2.lookup (cs "mode")).isSome = true then Err R (.typeError "Path.open() got multiple values for argument 'mode'") (s.1, u)
  else Then (openP W a.1 (cs "r") (e.1 :: e.2.1) ((e.2.2.lookup (cs "pwd")).getD W.none) (e.2.2.filter (·.1 ≠ cs "pwd")) (s.1, u)) R fun f s => Wv.Sub (withRead W f) s.1 s.2 R fun v u => Ret R v (s.1, u)
theorem readText_only : Only (ReadTextSteps W) fun a => readText W a.1 a.2.1 a.2.2 := by
  rintro ⟨a, l, k⟩ s R; rw [then_run]; simp only [readText, ReadTextSteps]; ways []; exact Iff.rfl
def ReadBytesSteps : T → Zip O × U → HR U O O → Prop := fun a s R => Then (openP W a (cs "rb") [] W.none [] s) R fun f s => Wv.Sub (withRead W f) s.1 s.2 R fun v u => Ret R v (s.1, u)
theorem readBytes_only : Only (ReadBytesSteps W) (readBytes W) := by intro a s R; rw [then_run]; simp only [readBytes, ReadBytesSteps]; ways []
/-- `_is_child`: the `dirname` of the other without the slashes at its end is this one without them. -/
def IsChildSpec (f : T → T → Bool) : Prop := ∀ a p, f a p = true ↔ dirnameT (rsl p) = rsl a
theorem isChild_proven : IsChildSpec isChild := fun a p => by simp [isChild]
theorem made_idem (z : Zip O) : made (made z) = made z := by unfold made; by_cases h : z.cls = .zip <;> by_cases h' : 114 ∈ z.mode <;> simp [h, h']
theorem children_run (c : Nat) (a : T) : ∀ (l : List T) (s : Zip O × U), children W c a l s = (.ok ((l.filter (isChild a)).map (⟨c, ·⟩)), if l = [] then s.1 else made s.1, s.2)
  | [], s => rfl
  | n :: r, s => by
    simp only [children, bind_run, next_proven W c n s, children_run c a r, pure_run]
    have : (if r = [] then made s.1 else made (made s.1)) = made s.1 := by split <;> simp [made_idem]
    rw [this]; by_cases h : isChild a n = true <;> simp [h]
/-- `iterdir`: a path that is no directory is a ValueError. Else for each text of `namelist()` that is a child, in its order and as often as it is there, a path of the same class on the same archive. -/
def IterdirSpec (f : Pth → H U O (List Pth)) : Prop := ∀ p s, f p s = if isDir p.at_ = false then (.error (.valueError "Can't listdir a file"), s) else
  (.ok (((seen s.1).filter (isChild p.at_)).map (⟨p.cls, ·⟩)), if seen s.1 = [] then seenZ s.1 else made (seenZ s.1), s.2)
theorem iterdir_proven : IterdirSpec (iterdir W) := by
  intro p s; unfold iterdir
  by_cases h : isDir p.at_ = false
  · simp only [h, if_true]; rfl
  · simp only [h, if_false]; simp [bind_run, names_run, children_run]
/-- `match`: `PurePosixPath(at).match(pattern)` -/
def MatchSteps : T × T → Zip O × U → HR U O Bool → Prop := fun a s R => Wv.Sub (W.pure_ a.1) s.1 s.2 R fun q u => Wv.Sub (W.pmatch q a.2) s.1 u R fun b u => Ret R b (s.1, u)
theorem match_only : Only (MatchSteps W) fun a => matchP W a.1 a.2 := by intro a s R; rw [then_run]; simp only [matchP, MatchSteps]; ways []
/-- `is_symlink`: the bits 28 to 31 of `external_attr` of the entry are 10 (S_IFLNK); a path without an entry is the KeyError of `getinfo`, the root too. -/
def LinkSteps : T → Zip O × U → HR U O Bool → Prop := fun a s R => Then (getInfo a s) R fun i s => Ret R (decide (i.attr / 2 ^ 28 % 16 = 10)) s
theorem isLink_eq (n : Nat) : isLink n = decide (n / 2 ^ 28 % 16 = 10) := by
  unfold isLink; rw [decide_eq_decide]
  have h1 : (n >>> 16) &&& 0xF000 = ((n >>> 16) >>> 12 % 16) <<< 12 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight (n >>> 16)]
    rw [show (0xF000 : Nat) = (2 ^ 4 - 1) <<< 12 from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 12 ≤ i
    · simp [h, Nat.add_sub_cancel' h, Bool.and_comm]
    · simp [h]
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.shiftLeft_eq]
  have : (2 ^ 16 * 2 ^ 12 : Nat) = 2 ^ 28 := by decide
  rw [this]; omega
theorem link_only : Only (LinkSteps (U := U) (O := O)) isSymlink := by intro a s R; rw [then_run]; simp only [isSymlink, LinkSteps, isLink_eq]; ways []
/-- Each name is asked for in turn, and gives a path if it matches -/
def Matched (c f : Nat) : List T → Zip O × U → HR U O β → (List Pth → Zip O × U → Prop) → Prop
  | [], s, _, k => k [] s
  | n :: r, s, R, k => Wv.Sub (W.full f n) s.1 s.2 R fun b u => if b = true then Matched c f r (made s.1, u) R fun l s => k (⟨c, n⟩ :: l) s else Matched c f r (s.1, u) R k
theorem matched_iff (c f : Nat) : ∀ (l : List T) (s : Zip O × U) (R : HR U O β) (k : List Pth → Zip O × U → Prop), Then (matching W c f l s) R k ↔ Matched W c f l s R k
  | [], s, R, k => by simp only [matching, Matched]; ways []
  | n :: r, s, R, k => by
    simp only [matching, Matched]; ways [next_proven W c n, then_ok, matched_iff c f r]
/-- `glob`: an empty pattern is a ValueError. The pattern is `re.escape(at)` with the translation of the text for the separator `/` behind it, compiled; each name of `namelist()` that it matches in full gives a path. `rglob` is `glob` with `**/` in front. -/
def GlobSteps : Pth × T → Zip O × U → HR U O (List Pth) → Prop := fun a s R => if a.2 = [] then Err R (.valueError "Unacceptable pattern: ''") s else
  Wv.Sub (W.escape a.1.at_) s.1 s.2 R fun pre u => Wv.Sub (W.trans [47] a.2) s.1 u R fun t u => Wv.Sub (W.compile (pre ++ t)) s.1 u R fun f u => Matched W a.1.cls f (seen s.1) (seenZ s.1, u) R (Ret R)
theorem glob_only : Only (GlobSteps W) fun a => glob W a.1 a.2 := by
  intro a s R; rw [then_run]; simp only [glob, GlobSteps]; ways [onNames_iff, matched_iff]; exact Iff.rfl
def RglobSpec (f : Pth → T → H U O (List Pth)) : Prop := ∀ p t, f p t = glob W p (42 :: 42 :: 47 :: t)
theorem rglob_proven : RglobSpec W (rglob W) := fun p t => by simp only [rglob]; rw [show cs "**/" = [42, 42, 47] from by decide]; rfl
/-- `joinpath` and `/`: `at` and the texts are joined, `resolve_dir` may put a slash behind, and that is the path. -/
def JoinSteps : Pth × List T → Zip O × U → HR U O Pth → Prop := fun a s R => Then (resolveDir (joinT a.1.at_ a.2) s) R fun n s => Ret R ⟨a.1.cls, n⟩ (made s.1, s.2)
theorem join_only : Only JoinSteps fun a => joinpath W a.1 a.2 := by
  intro a s R; rw [then_run]; simp only [joinpath, JoinSteps]; ways [next_proven W a.1.cls, then_ok]
/-- `relative_to`: `posixpath.relpath` of the text of this path and that of `other.joinpath(*extra)`. The other path may be in another archive, which then keeps its set of names; an exception of `joinpath` goes on. -/
def RelSteps : T × Option (Zip O) × Pth × List T → Zip O × U → HR U O (T × Option (Zip O)) → Prop := fun a s R =>
  let (at_, oz, o, extra) := a
  let mine := strOf s.1 at_
  match oz with
  | none => Then (joinpath W o extra s) R fun p s => Wv.Sub (W.relpath mine (strOf s.1 p.at_)) s.1 s.2 R fun t u => Ret R (t, none) (s.1, u)
  | some z => Wv.Sub (fun u => Wv.within z (joinpath W o extra) u) s.1 s.2 R fun p u => Wv.Sub (W.relpath mine (strOf p.2 p.1.at_)) s.1 u R fun t u => Ret R (t, some p.2) (s.1, u)
theorem joinStr_run (o : Pth) (e : List T) (s : Zip O × U) : joinStr W o e s = match joinpath W o e s with | (.ok p, s) => (.ok (strOf s.1 p.at_), s) | (.error x, s) => (.error x, s) := by
  simp only [joinStr, bind_run]; rcases joinpath W o e s with ⟨x | p, s⟩ <;> rfl
theorem rel_only : Only (RelSteps W) fun a => relativeTo W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  rintro ⟨a, oz, o, e⟩ s R; rw [then_run]; simp only [relativeTo, RelSteps, strP]
  cases oz with
  | none =>
    dsimp only; ways [joinStr_run]
    rcases joinpath W o e s with ⟨x | p, s⟩
    · simp only [then_error]
    · simp only [then_ok]
  | some z =>
    dsimp only; ways []
    unfold Wv.Sub Wv.within; simp only [joinStr_run]
    rcases joinpath W o e (z, s.2) with ⟨x | p, s'⟩ <;> simp
/-- `parent`: for the root the `parent` of `filename`, an object of `pathlib`. Else the path of the `dirname` of `at` without the slashes at its end, with one slash behind it if it is not empty. -/
def ParentSteps : Pth → Zip O × U → HR U O (O ⊕ Pth) → Prop := fun p s R => if p.at_ = [] then FilenameThen s R
    else Ret R (.inr ⟨p.cls, if dirnameT (rsl p.at_) = [] then [] else dirnameT (rsl p.at_) ++ [47]⟩) (made s.1, s.2)
  where FilenameThen (s : Zip O × U) (R : HR U O (O ⊕ Pth)) : Prop := Then (filenameP W [] s) R fun q s => Wv.Sub (W.pattr q "parent") s.1 s.2 R fun v u => Ret R (.inl v) (s.1, u)
theorem parent_only : Only (ParentSteps W) (parent W) := by
  rintro ⟨c, a⟩ s R; rw [then_run]; simp only [parent, ParentSteps, ParentSteps.FilenameThen, parentAt]
  by_cases h : a = []
  · subst h; simp only [if_true]; ways []
  · simp only [h, if_false]; ways [next_proven W c, then_ok]
    by_cases h' : dirnameT (rsl a) = [] <;> simp [h']
end
end PyLean.TextLibs.Zp
