import PyLean.TextLibs.Pm.Proc

/-! Lib/platform.py: _mac_ver_xml, mac_ver, ios_ver, android_ver with its inner function, _platform, _parse_args and _main

A module that is imported, a class or a function of another module is a call under its name; so is a function of this module that another one calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### _mac_ver_xml (:474-493), mac_ver (:496-513) -/
def plist : V := st "/System/Library/CoreServices/SystemVersion.plist"
def noPl : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'pl' where it is not associated with a value")
def macXml : M V := do
  let e ← call "os.path.exists" [plist]
  ifV e (importing "plistlib" (return .none) do
    let f ← call "open" [plist, st "rb"]
    let pl ← withM (raise noPl) f fun f => call "plistlib.load" [f]
    let r ← Xr.keyOf pl "ProductVersion"
    let u ← call "os.uname"
    let m ← method ".machine" u []
    let old ← Xs.inM m (Dt.tupleV [st "ppc", st "Power Macintosh"])
    ifV old (return trio r (trio (st "") (st "") (st "")) (st "PowerPC")) (return trio r (trio (st "") (st "") (st "")) m)) (return .none)
/-- An error that __exit__ hides leaves pl without a value. -/
def MacXmlAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.exists" [st "/System/Library/CoreServices/SystemVersion.plist"] s) y fun e s => IfV e w s y (fun s => Importing "plistlib" w s y (fun s => y = (.ok .none, s)) fun s =>
  On (w.ask "open" [st "/System/Library/CoreServices/SystemVersion.plist", st "rb"] s) y fun f s => Got (WithM (fun s x => x = (.error noPl, s)) f (fun f s x => x = w.ask "plistlib.load" [f] s) w s) y fun pl s =>
  Got (KeyAt pl "ProductVersion" w s) y fun r s => On (w.ask "os.uname" [] s) y fun u s => Got (Method ".machine" u [] [] w s) y fun m s => Got (Xs.InAt m (Dt.tupleV [st "ppc", st "Power Macintosh"]) w s) y fun old s =>
    IfV old w s y (fun s => y = (.ok (trio r (trio (st "") (st "") (st "")) (st "PowerPC")), s)) fun s => y = (.ok (trio r (trio (st "") (st "") (st "")) m), s)) fun s => y = (.ok .none, s)
theorem macXml_iff {w s y} : MacXmlAt w s y ↔ y = macXml w s := by
  unfold macXml; rw [bind_run]
  refine on_iff fun _ _ => ifV_iff (fun _ => importing_iff (fun _ => Iff.rfl) fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => Iff.rfl) fun _ _ => got_iff (fun _ => key_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def macVer (release versioninfo machine : O) : M V := do
  let i ← call "_mac_ver_xml"
  if i ≠ .none then return i else return trio (dflt release (st "")) (dflt versioninfo (trio (st "") (st "") (st ""))) (dflt machine (st ""))
def MacVerAt (release versioninfo machine : O) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_mac_ver_xml" [] s) y fun i s => (i ≠ .none → y = (.ok i, s)) ∧
  (¬i ≠ .none → ∀ r, Arg release (st "") r → ∀ v, Arg versioninfo (trio (st "") (st "") (st "")) v → ∀ m, Arg machine (st "") m → y = (.ok (trio r v m), s))
theorem macVer_iff {r v m w s y} : MacVerAt r v m w s y ↔ y = macVer r v m w s := by
  unfold macVer; rw [bind_run]; exact on_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [arg_all]; exact Iff.rfl)

/-! ### ios_ver (:523-536), android_ver (:542-576) -/
def iosFields : List String := ["system", "release", "model", "is_simulator"]
/-- A new object of a class of namedtuple(): the name of the class and the members -/
def namedV (n : String) (l : List V) : V := V.list [cls n, V.list l]
def iosVer (n : Nat) (system release model is_simulator : O) : M V := do
  let plain : M V := return namedV "IOSVersionInfo" [dflt system (st ""), dflt release (st ""), dflt model (st ""), dflt is_simulator (.bool false)]
  let p ← glob "sys.platform"
  if p = st "ios" then do
    let _ ← call "import" [st "_ios_support"]
    let r ← call "_ios_support.get_platform_ios"
    if r ≠ .none then do let l ← starred n r; record "IOSVersionInfo" iosFields l (namedV "IOSVersionInfo" l) else plain
  else plain
def IosVerAt (n : Nat) (system release model is_simulator : O) (w : World) (s : S) (y : R V) : Prop :=
  let Plain (s : S) : Prop := ∀ a, Arg system (st "") a → ∀ b, Arg release (st "") b → ∀ c, Arg model (st "") c → ∀ d, Arg is_simulator (.bool false) d → y = (.ok (namedV "IOSVersionInfo" [a, b, c, d]), s)
  Glob s "sys.platform" y fun p => (p = st "ios" → On (w.ask "import" [st "_ios_support"] s) y fun _ s => On (w.ask "_ios_support.get_platform_ios" [] s) y fun r s =>
    (r ≠ .none → Got (Starred n r w s) y fun l s => Record "IOSVersionInfo" ["system", "release", "model", "is_simulator"] l (namedV "IOSVersionInfo" l) s y) ∧ (¬r ≠ .none → Plain s)) ∧ (¬p = st "ios" → Plain s)
theorem iosVer_iff {n a b c d w s y} : IosVerAt n a b c d w s y ↔ y = iosVer n a b c d w s := by
  unfold IosVerAt iosVer; dsimp only; simp only [arg_all, bind_run]
  exact glob_iff fun _ => by
    rw [ite_run]
    exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => by rw [ite_run]; exact if_iff (by rw [bind_run]; exact got_iff (fun _ => starred_iff) fun _ _ => record_iff) Iff.rfl) Iff.rfl
theorem starred_le {n v} : Le (starred n v) (starred (n + 1) v) := by unfold starred; cases seqOf v; exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => forNext_le _ _); exact le_refl _
theorem le_glob {β : Type} {n : String} {k k' : V → M β} (h : ∀ v, Le (k v) (k' v)) : Le (do let v ← glob n; k v) (do let v ← glob n; k' v) := le_bind (le_refl _) h
theorem iosVer_settled (a b c d : O) : Settled fun n => iosVer n a b c d := settled fun _ => le_glob fun _ => le_ite (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_bind starred_le fun _ => le_refl _) (le_refl _)) (le_refl _)
/-- `b.decode("UTF-8", "backslashreplace")`, for bytes or an object -/
def slashed (b : V) : M V := onSome (rawOf b) (fun t => match UnicodeObj.utf8Decode t .backslashreplace with | .ok u => return .str u | .error _ => raise badShape) (method "decode" b [st "UTF-8", st "backslashreplace"])
def Slashed (b : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf b) (fun t => (∀ u, UnicodeObj.utf8Decode t .backslashreplace = .ok u → y = (.ok (.str u), s)) ∧ ((∀ u, UnicodeObj.utf8Decode t .backslashreplace ≠ .ok u) → y = (.error badShape, s)))
  (Method "decode" b [st "UTF-8", st "backslashreplace"] [] w s y)
theorem slashed_iff {b w s y} : Slashed b w s y ↔ y = slashed b w s := onSome_iff (fun t => by
  cases UnicodeObj.utf8Decode t .backslashreplace with
  | ok u => exact ⟨fun q => q.1 u rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun n => absurd rfl (n u)⟩⟩
  | error e => exact ⟨fun q => q.2 fun _ h => (by cases h), fun q => ⟨fun _ h => (by cases h), fun _ => q⟩⟩) method_iff
/-- getprop (:553-563), for the function g that was found in libc.so -/
def getprop (g : V) (name : String) (default : V) : M V := do
  let b ← call "create_string_buffer" [.int 92]
  let n ← applyV g [bytesV (cs name), b]
  let z ← cmpM .eq n (.int 0)
  ifV z (return default) (do let v ← method ".value" b []; slashed v)
def GetPropAt (g : V) (name : String) (default : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "create_string_buffer" [.int 92] s) y fun b s => Got (ApplyAt g [bytesV (cs name), b] w s) y fun n s => Got (CmpAt .eq n (.int 0) w s) y fun z s =>
  IfV z w s y (fun s => y = (.ok default, s)) fun s => Got (Method ".value" b [] [] w s) y fun v s => Slashed v w s y
theorem getprop_iff {g n d w s y} : GetPropAt g n d w s y ↔ y = getprop g n d w s := by
  unfold getprop; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => apply_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => slashed_iff
def props (g r a m o d : V) : M V := do
  let r ← getprop g "ro.build.version.release" r
  let a ← intE (← getprop g "ro.build.version.sdk" a)
  let m ← getprop g "ro.product.manufacturer" m
  let o ← getprop g "ro.product.model" o
  let d ← getprop g "ro.product.device" d
  let e ← cmpM .eq (← getprop g "ro.kernel.qemu" (st "0")) (st "1")
  return namedV "AndroidVer" [r, a, m, o, d, e]
def Props (g r a m o d : V) (w : World) (s : S) (y : R V) : Prop := Got (GetPropAt g "ro.build.version.release" r w s) y fun r s => Got (GetPropAt g "ro.build.version.sdk" a w s) y fun a s => Got (IntE a w s) y fun a s =>
  Got (GetPropAt g "ro.product.manufacturer" m w s) y fun m s => Got (GetPropAt g "ro.product.model" o w s) y fun o s => Got (GetPropAt g "ro.product.device" d w s) y fun d s => Got (GetPropAt g "ro.kernel.qemu" (st "0") w s) y fun q s =>
    Got (CmpAt .eq q (st "1") w s) y fun e s => y = (.ok (namedV "AndroidVer" [r, a, m, o, d, e]), s)
theorem props_iff {g r a m o d w s y} : Props g r a m o d w s y ↔ y = props g r a m o d w s := by
  unfold props; simp only [bind_run]
  exact got_iff (fun _ => getprop_iff) fun _ _ => got_iff (fun _ => getprop_iff) fun _ _ => got_iff (fun _ => intE_iff) fun _ _ => got_iff (fun _ => getprop_iff) fun _ _ => got_iff (fun _ => getprop_iff) fun _ _ => got_iff (fun _ => getprop_iff) fun _ _ =>
    got_iff (fun _ => getprop_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => Iff.rfl
def androidVer (release api_level manufacturer model device is_emulator : O) : M V := do
  let plain : M V := return namedV "AndroidVer" [dflt release (st ""), dflt api_level (.int 0), dflt manufacturer (st ""), dflt model (st ""), dflt device (st ""), dflt is_emulator (.bool false)]
  let p ← glob "sys.platform"
  if p = st "android" then importing "ctypes" plain do
    let l ← call "CDLL" [st "libc.so"]
    let g ← method ".__system_property_get" l []
    let _ ← call "setattr" [g, st "argtypes", Dt.tupleV [cls "c_char_p", cls "c_char_p"]]
    props g (dflt release (st "")) (dflt api_level (.int 0)) (dflt manufacturer (st "")) (dflt model (st "")) (dflt device (st ""))
  else plain
/-- On Android the five values that are given stand in for a property that is not there; is_emulator, given or not, is not looked at. -/
def AndroidVerAt (release api_level manufacturer model device is_emulator : O) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg release (st "") r → ∀ a, Arg api_level (.int 0) a → ∀ m, Arg manufacturer (st "") m → ∀ o, Arg model (st "") o → ∀ d, Arg device (st "") d →
  ∀ e, Arg is_emulator (.bool false) e → Glob s "sys.platform" y fun p => (p = st "android" → Importing "ctypes" w s y (fun s => y = (.ok (namedV "AndroidVer" [r, a, m, o, d, e]), s)) fun s => On (w.ask "CDLL" [st "libc.so"] s) y fun l s =>
    Got (Method ".__system_property_get" l [] [] w s) y fun g s => On (w.ask "setattr" [g, st "argtypes", Dt.tupleV [cls "c_char_p", cls "c_char_p"]] s) y fun _ s => Props g r a m o d w s y) ∧
  (¬p = st "android" → y = (.ok (namedV "AndroidVer" [r, a, m, o, d, e]), s))
theorem androidVer_iff {r a m o d e w s y} : AndroidVerAt r a m o d e w s y ↔ y = androidVer r a m o d e w s := by
  unfold AndroidVerAt androidVer; simp only [arg_all, bind_run]
  exact glob_iff fun _ => by
    rw [ite_run]
    exact if_iff (importing_iff (fun _ => Iff.rfl) fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => props_iff) Iff.rfl

/-! ### _platform (:626-641) -/
def stopX : X := builtinX "RuntimeError" [] (cs "generator raised StopIteration")
/-- `len(x)` as filter asks it: a dict has a number of keys, and an instance of a subclass of str the length of its text. -/
def lenF (v : V) : M V := fun w s => onSome (pairsOf v) (fun l => return .int l.length) (onSome (textIn v s) (fun t => return .int t.length) (lenM v)) w s
def LenF (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (pairsOf v) (fun l => y = (.ok (.int l.length), s)) (OnSome (textIn v s) (fun t => y = (.ok (.int t.length), s)) (LenAt v w s y))
theorem lenF_iff {v w s y} : LenF v w s y ↔ y = lenF v w s := by unfold lenF; exact onSome_iff (fun _ => Iff.rfl) (onSome_iff (fun _ => Iff.rfl) len_iff)
/-- `x.strip() for x in filter(len, args)`, all of it: what join takes before it looks at the first member -/
def strips : List V → List V → M (List V)
  | [], a => return a
  | x :: l, a => fun w s => Else ((do let n ← lenF x; ifV n (return true) (return false) : M Bool) w s) ["StopIteration"] (fun _ s => (.ok a, s)) fun b s =>
      if b = true then Else (stripE x w s) ["StopIteration"] (fun _ s => (.error stopX, s)) fun t s => strips l (a ++ [t]) w s else strips l a w s
/-- A StopIteration of len ends filter, and so the loop; one of strip becomes a RuntimeError. -/
def Strips (w : World) (y : R (List V)) : List V → List V → S → Prop
  | [], a, s => y = (.ok a, s)
  | x :: l, a, s => Tried (fun z : R Bool => Got (LenF x w s) z fun n s => IfV n w s z (fun s => z = (.ok true, s)) fun s => z = (.ok false, s)) ["StopIteration"] y (fun _ s => y = (.ok a, s)) fun b s =>
      (b = true → Tried (StripE x w s) ["StopIteration"] y (fun _ s => y = (.error stopX, s)) fun t s => Strips w y l (a ++ [t]) s) ∧ (¬b = true → Strips w y l a s)
theorem strips_iff {w y} : ∀ l a s, Strips w y l a s ↔ y = strips l a w s
  | [], _, _ => Iff.rfl
  | x :: l, a, s => tried_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => lenF_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ =>
      if_iff (tried_iff (fun _ => stripE_iff) (fun _ _ => Iff.rfl) fun _ _ => strips_iff l _ _) (strips_iff l _ _)
def cleaned (c : Nat) : Nat := if c = 32 then 95 else if c ∈ cs "/\\:;\"()" then 45 else c
/-- Each run of dashes becomes one. -/
def oneDash : T → T
  | [] => []
  | c :: r => if c = 45 ∧ r.head? = some 45 then oneDash r else c :: oneDash r
/-- u is t with a dash for each longest run of dashes. -/
def OneDash (t u : T) : Prop := (¬[45, 45] <:+: u) ∧ Runs u t
where Runs : T → T → Prop
  | [], t => t = []
  | c :: u, t => (c = 45 → ∃ k t', t = List.replicate (k + 1) 45 ++ t' ∧ Runs u t') ∧ (c ≠ 45 → ∃ t', t = c :: t' ∧ Runs u t')
theorem oneDash_head : ∀ t, (oneDash t).head? = t.head?
  | [] => rfl
  | c :: r => by
    unfold oneDash; split
    · rename_i h; rw [oneDash_head r, h.2, h.1]; rfl
    · rfl
theorem oneDash_runs : ∀ t, OneDash.Runs (oneDash t) t
  | [] => rfl
  | c :: r => by
    unfold oneDash; split
    · rename_i h
      have ih := oneDash_runs r
      have hd := (oneDash_head r).trans h.2
      cases hr : oneDash r with
      | nil => rw [hr] at hd; cases hd
      | cons d u =>
        rw [hr] at hd ih; cases hd
        obtain ⟨k, t', e, q⟩ := ih.1 rfl
        exact ⟨fun _ => ⟨k + 1, t', by rw [h.1, e, List.replicate_succ (n := k + 1)]; rfl, q⟩, fun n => absurd rfl n⟩
    · exact ⟨fun e => ⟨0, r, by rw [e]; rfl, oneDash_runs r⟩, fun _ => ⟨r, rfl, oneDash_runs r⟩⟩
theorem oneDash_none : ∀ t, ¬[45, 45] <:+: oneDash t
  | [] => by simp [oneDash]
  | c :: r => by
    unfold oneDash; split
    · exact oneDash_none r
    · rename_i h
      intro q
      rcases List.infix_cons_iff.1 q with p | p
      · obtain ⟨u, e⟩ := p
        have e1 := congrArg List.head? e; have e2 := congrArg (fun l => l.tail.head?) e
        simp only [List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, Option.some.injEq] at e1 e2
        exact h ⟨e1.symm, by rw [← oneDash_head]; exact e2.symm⟩
      · exact oneDash_none r p
theorem oneDash_rep : ∀ k t, t.head? ≠ some 45 → oneDash (List.replicate (k + 1) 45 ++ t) = 45 :: oneDash t
  | 0, t, h => by show oneDash (45 :: t) = _; rw [oneDash, if_neg (by simp [h])]
  | k + 1, t, h => by rw [List.replicate_succ, List.cons_append, oneDash, if_pos ⟨rfl, by rw [List.replicate_succ]; rfl⟩]; exact oneDash_rep k t h
theorem runs_head : ∀ u t, OneDash.Runs u t → t.head? = u.head?
  | [], _, h => by rw [show _ = _ from h]
  | c :: u, t, h => by
    by_cases e : c = 45
    · obtain ⟨k, t', rfl, _⟩ := h.1 e; rw [e, List.replicate_succ]; rfl
    · obtain ⟨t', rfl, _⟩ := h.2 e; rfl
theorem runs_one : ∀ u t, ¬[45, 45] <:+: u → OneDash.Runs u t → u = oneDash t
  | [], t, _, h => by rw [show t = [] from h]; rfl
  | c :: u, t, n, h => by
    have n' : ¬[45, 45] <:+: u := fun q => n (q.trans (List.suffix_cons c u).isInfix)
    by_cases e : c = 45
    · obtain ⟨k, t', rfl, q⟩ := h.1 e
      have hh : t'.head? ≠ some 45 := by
        rw [runs_head u t' q]; intro a
        cases u with
        | nil => cases a
        | cons d u => cases a; exact n ⟨[], u, by rw [e]; rfl⟩
      rw [oneDash_rep k t' hh, ← runs_one u t' n' q, e]
    · obtain ⟨t', rfl, q⟩ := h.2 e
      unfold oneDash; rw [if_neg fun a => e a.1, ← runs_one u t' n' q]
theorem oneDash_iff {t u} : OneDash t u ↔ u = oneDash t := ⟨fun q => runs_one u t q.1 q.2, fun q => by rw [q]; exact ⟨oneDash_none t, oneDash_runs t⟩⟩
def cutDash (t : T) : T := (t.reverse.dropWhile (· == 45)).reverse
def CutDash (t u : T) : Prop := (∃ k, t = u ++ List.replicate k 45) ∧ u.getLast? ≠ some 45
theorem cutDash_iff {t u} : CutDash t u ↔ u = cutDash t := by
  unfold CutDash cutDash
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    rw [List.reverse_append, List.reverse_replicate]
    have a : ∀ k (l : T), (List.replicate k 45 ++ l).dropWhile (· == 45) = l.dropWhile (· == 45) := by
      intro k l; induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by rfl), ih]
    rw [a]
    have b : u.reverse.dropWhile (· == 45) = u.reverse := by
      cases hu : u.reverse with
      | nil => rfl
      | cons c l => rw [List.dropWhile_cons, if_neg]; intro e; apply h; rw [← List.head?_reverse, hu, eq_of_beq e]; rfl
    rw [b, List.reverse_reverse]
  · rintro rfl
    have a : ∀ l : T, ∃ k, l = List.replicate k 45 ++ l.dropWhile (· == 45) := by
      intro l; induction l with
      | nil => exact ⟨0, rfl⟩
      | cons c l ih =>
        by_cases h : (c == 45) = true
        · obtain ⟨k, e⟩ := ih; exact ⟨k + 1, by rw [List.dropWhile_cons, if_pos h, List.replicate_succ, List.cons_append, ← e, eq_of_beq h]⟩
        · exact ⟨0, by rw [List.dropWhile_cons, if_neg h]; rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨k, e⟩ := a t.reverse
      exact ⟨k, by have := congrArg List.reverse e; rwa [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this⟩
    · rw [List.getLast?_reverse]
      intro e
      have : ∀ l : T, (l.dropWhile (· == 45)).head? ≠ some 45 := by
        intro l; induction l with
        | nil => simp
        | cons c l ih =>
          by_cases h : (c == 45) = true
          · rw [List.dropWhile_cons, if_pos h]; exact ih
          · rw [List.dropWhile_cons, if_neg h]; intro e; apply h; cases e; rfl
      exact this _ e
def tidy (t : T) : T := cutDash (oneDash (replT (cs "unknown") [] (t.map cleaned)))
/-- A blank becomes an underscore and each of the seven signs a dash; then 'unknown' is taken out, a run of dashes becomes one, and those at the end go. -/
def Tidy (t u : T) : Prop := ∀ a, ReplT (cs "unknown") [] (t.map fun c => if c = 32 then 95 else if c ∈ cs "/\\:;\"()" then 45 else c) a → ∀ b, OneDash a b → CutDash b u
theorem tidy_iff {t u} : Tidy t u ↔ u = tidy t := by simp only [Tidy, replT_iff, oneDash_iff, cutDash_iff, forall_eq]; exact Iff.rfl
def platformOf (args : List V) : M V := do let l ← strips args []; let t ← joinS (cs "-") 0 l []; return .str (tidy t)
def PlatformOfAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Strips w z args [] s) y fun l s => Got (JoinS (cs "-") s · 0 l []) y fun t s => ∀ u, Tidy t u → y = (.ok (.str u), s)
theorem platformOf_iff {a w s y} : PlatformOfAt a w s y ↔ y = platformOf a w s := by
  unfold platformOf; simp only [bind_run]; exact got_iff (fun _ => strips_iff _ _ _) fun _ _ => got_iff (fun _ => joinS_iff _ _ _) fun _ _ => by simp only [tidy_iff, forall_eq]; exact Iff.rfl

/-! ### _parse_args (:1400-1424), _main (:1427-1433) -/
def argsKw : List (T × V) := [(cs "nargs", st "*"), (cs "choices", V.list [st "nonaliased", st "terse"])]
def terseKw : List (T × V) := [(cs "action", st "store_true"), (cs "help", st "return only the absolute minimum information needed to identify the platform")]
def nonaliasedKw : List (T × V) := [(cs "dest", st "aliased"), (cs "action", st "store_false"), (cs "help", st "disable system/OS name aliasing. If aliasing is enabled, some platforms report system names different from their common names, e.g. SunOS is reported as Solaris")]
def parseArgs (args : V) : M V := do
  let _ ← call "import" [st "argparse"]
  let p ← call "argparse.ArgumentParser"
  let _ ← method "add_argument" p [st "args"] argsKw
  let _ ← method "add_argument" p [st "--terse"] terseKw
  let _ ← method "add_argument" p [st "--nonaliased"] nonaliasedKw
  method "parse_args" p [args]
def ParseArgsAt (args : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "argparse"] s) y fun _ s => On (w.ask "argparse.ArgumentParser" [] s) y fun p s =>
  Got (Method "add_argument" p [st "args"] [(cs "nargs", st "*"), (cs "choices", V.list [st "nonaliased", st "terse"])] w s) y fun _ s =>
  Got (Method "add_argument" p [st "--terse"] [(cs "action", st "store_true"), (cs "help", st "return only the absolute minimum information needed to identify the platform")] w s) y fun _ s =>
  Got (Method "add_argument" p [st "--nonaliased"] [(cs "dest", st "aliased"), (cs "action", st "store_false"),
    (cs "help", st "disable system/OS name aliasing. If aliasing is enabled, some platforms report system names different from their common names, e.g. SunOS is reported as Solaris")] w s) y fun _ s => Method "parse_args" p [args] [] w s y
theorem parseArgs_iff {a w s y} : ParseArgsAt a w s y ↔ y = parseArgs a w s := by
  unfold parseArgs; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => method_iff
def mainP (args : O) : M V := do
  let a ← call "_parse_args" [dflt args .none]
  let t ← method ".terse" a []
  let terse ← ifV t (return t) (do let l ← method ".args" a []; Xs.inM (st "terse") l)
  let b ← method ".aliased" a []
  let aliased ← ifV b (do let l ← method ".args" a []; let i ← Xs.inM (st "nonaliased") l; ifV i (return .bool false) (return .bool true)) (return b)
  let p ← call "platform" [aliased, terse]
  let _ ← call "print" [p]
  return .none
def MainAt (args : O) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg args .none g → On (w.ask "_parse_args" [g] s) y fun a s => Got (Method ".terse" a [] [] w s) y fun t s =>
  Got (fun z => IfV t w s z (fun s => z = (.ok t, s)) fun s => Got (Method ".args" a [] [] w s) z fun l s => Xs.InAt (st "terse") l w s z) y fun terse s => Got (Method ".aliased" a [] [] w s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => Got (Method ".args" a [] [] w s) z fun l s => Got (Xs.InAt (st "nonaliased") l w s) z fun i s => IfV i w s z (fun s => z = (.ok (.bool false), s)) fun s => z = (.ok (.bool true), s)) fun s => z = (.ok b, s)) y fun aliased s =>
  On (w.ask "platform" [aliased, terse] s) y fun p s => On (w.ask "print" [p] s) y fun _ s => y = (.ok .none, s)
theorem mainP_iff {a w s y} : MainAt a w s y ↔ y = mainP a w s := by
  unfold MainAt mainP; simp only [arg_all, bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Xs.in_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ =>
    got_iff (fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
