import PyLean.TextLibs.Cm.Spec
import PyLean.TextLibs.Za.Body

/-! A statement for each function of Lib/zipapp.py: every step in its order, up to the outcome `R`. -/

namespace PyLean.TextLibs.Za

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Lc (one_res Give give_iff cut_some cut_none split_proven)
open PyLean.TextLibs.Wv (lift lift_iff)

section
variable {U A F α β : Type} (W : World U A F)

theorem then_pair (r : Res U α) (R : Res U α) : Then r R (fun a s => R = (.ok a, s)) ↔ R = r := then_last r R
/-- The archive is opened if it is a path, and closed after the body, also after an exception, where an exception of closing is the outcome; a file is used as it is and stays open. `P f s` says what the
outcomes of the body are. -/
def OpenThen (a : A) (mode : T) (P : F → U → Res U α → Prop) (s : U) (R : Res U β) (k : α → U → Prop) : Prop :=
  if W.isPath a = true then Then (W.open_ a mode s) R fun f s => ∀ R1, P f s R1 → Then (W.close f R1.2) R fun _ s => Then (R1.1, s) R k
  else ∀ R1, P (W.file a) s R1 → Then R1 R k
theorem open_iff (a : A) (mode : T) (P : F → U → Res U α → Prop) (b : F → M U α) (h : ∀ f s R1, P f s R1 ↔ R1 = b f s) (s : U) (R : Res U β) (k : α → U → Prop) : Then (maybeOpen W a mode b s) R k ↔ OpenThen W a mode P s R k := by
  unfold maybeOpen OpenThen; split
  · rw [then_bind]; nx; rename_i f s
    rw [then_finally]; exact (one_res (Q := fun R1 => Then (W.close f R1.2) R fun _ s => Then (R1.1, s) R k) (h f s)).symm
  · exact (one_res (Q := fun R1 => Then R1 R k) (h _ s)).symm
/-- For any body `b` -/
def MaybeSteps (b : F → M U α) (a : A × T) (s : U) (R : Res U α) : Prop := OpenThen W a.1 a.2 (fun f s R1 => R1 = b f s) s R fun x s => Ret R x s
theorem maybe_only (b : F → M U α) : Only (MaybeSteps W b) fun a => maybeOpen W a.1 a.2 b := fun a s R => by rw [then_run]; exact (open_iff W a.1 a.2 _ b (fun _ _ _ => Iff.rfl) s R _).symm

/-- Nothing for None and `''`; else one write of `#!`, the encoded interpreter and a line end -/
def PrefixSteps (a : F × Option T) (s : U) (R : Res U Unit) : Prop := ((a.2 = none ∨ a.2 = some []) → Ret R () s) ∧ ∀ i, a.2 = some i → i ≠ [] → Then (W.encode i s) R fun b s => R = W.write a.1 (cs "#!" ++ b ++ cs "\n") s
theorem prefix_iff (f : F) (i : Option T) (s : U) (R : Res U Unit) : PrefixSteps W (f, i) s R ↔ R = writePrefix W f i s := by
  unfold PrefixSteps
  match i with
  | none => exact ⟨fun h => h.1 (.inl rfl), fun h => ⟨fun _ => h, fun _ e => by cases e⟩⟩
  | some [] => exact ⟨fun h => h.1 (.inr rfl), fun h => ⟨fun _ => h, fun i e hi => by cases e; exact absurd rfl hi⟩⟩
  | some (c :: i) =>
    have e : (R = writePrefix W f (some (c :: i)) s) ↔ Then (W.encode (c :: i) s) R fun b s => R = W.write f (cs "#!" ++ b ++ cs "\n") s := by
      rw [then_run]; unfold writePrefix; rw [then_bind]; nx; exact then_run.symm
    rw [e]; exact ⟨fun h => h.2 _ rfl (by simp), fun h => ⟨fun h' => by simp at h', fun i e _ => by cases e; exact h⟩⟩
theorem prefix_only : Only (PrefixSteps W) fun a => writePrefix W a.1 a.2 := fun a s R => prefix_iff W a.1 a.2 s R
/-- The mode of the file with the bit for the owner to run it -/
def ExecSteps (a : A) (s : U) (R : Res U Unit) : Prop := Then (W.mode a s) R fun m s => R = W.chmod a (m ||| 64) s
theorem exec_iff (a : A) (s : U) (R : Res U Unit) : ExecSteps W a s R ↔ R = makeExec W a s := by rw [then_run]; unfold ExecSteps makeExec; rw [then_bind]; nx; exact then_run
/-- Two bytes of the source are read, and the line to its end if they are `#!`. Then the target is opened, and gets the new first line, the two bytes if they were not `#!`, and the rest of the source. After
both are closed, a target that is a path can be run, if there is an interpreter. -/
def CopySteps (a : A × A × Option T) (s : U) (R : Res U Unit) : Prop := let (old, new, i) := a
  OpenThen W old (cs "rb") (fun src s R1 => Then (W.read src 2 s) R1 fun two s =>
    let go (first : T) (s : U) : Prop := OpenThen W new (cs "wb") (fun dst s R2 => Then (writePrefix W dst i s) R2 fun _ s => Then (W.write dst first s) R2 fun _ s => R2 = W.copy src dst s) s R1 fun _ s => Ret R1 () s
    if two = cs "#!" then Then (W.readline src s) R1 fun _ s => go [] s else go two s) s R fun _ s =>
  if given i = true ∧ W.isPath new = true then ExecSteps W new s R else Ret R () s
theorem copy_iff (old new : A) (i : Option T) (s : U) (R : Res U Unit) : CopySteps W (old, new, i) s R ↔ R = copyArchive W old new i s := by
  rw [then_run]; unfold CopySteps copyArchive; dsimp only; rw [then_bind]
  have inner : ∀ (src : F) (first : T) (s : U) (R1 : Res U Unit), (OpenThen W new (cs "wb") (fun dst s R2 => Then (writePrefix W dst i s) R2 fun _ s => Then (W.write dst first s) R2 fun _ s => R2 = W.copy src dst s) s R1 fun _ s => Ret R1 () s) ↔
      Then (maybeOpen W new (cs "wb") (fun dst => do writePrefix W dst i; W.write dst first; W.copy src dst) s) R1 fun a s => R1 = (.ok a, s) := fun src first s R1 =>
    (open_iff W new (cs "wb") _ _ (fun dst s R2 => by rw [then_run, then_bind]; nx; rw [then_bind]; nx; exact then_run) s R1 _).symm
  rw [open_iff W old (cs "rb") _ _ (fun src s R1 => ?_) s R]
  · refine iff_of_eq (congrArg _ (funext fun _ => funext fun s => propext ?_))
    split
    · exact (exec_iff W new s R).trans then_run
    · exact (then_pure _ _ _ _).symm
  · rw [then_run, then_bind]; unfold skipLine; rw [then_bind]; nx; split
    · rw [then_bind]; nx; rw [then_pure]; exact inner _ _ _ _
    · rw [then_pure]; exact inner _ _ _ _
theorem copy_only : Only (CopySteps W) fun a => copyArchive W a.1 a.2.1 a.2.2 := fun a s R => copy_iff W a.1 a.2.1 a.2.2 s R

/-- `s` without the bytes 9 to 13 and 32 at its ends -/
def BStrip (s m : T) : Prop := ∃ l r, s = l ++ m ++ r ∧ (∀ c ∈ l, isWs c = true) ∧ (∀ c ∈ r, isWs c = true) ∧ (∀ c, m.head? = some c → isWs c = false) ∧ ∀ c, m.getLast? = some c → isWs c = false
theorem bstrip_iff (s m : T) : bstrip s = m ↔ BStrip s m := by
  have key : ∀ l r m : T, (∀ c ∈ l, isWs c = true) → (∀ c ∈ r, isWs c = true) → (∀ c, m.head? = some c → isWs c = false) → (∀ c, m.getLast? = some c → isWs c = false) → bstrip (l ++ m ++ r) = m := by
    intro l r m h1 h2 h3 h4
    unfold bstrip
    by_cases hm : m = []
    · subst hm
      have : (l ++ [] ++ r).dropWhile isWs = [] := by have := Cm.split_dropWhile isWs [] (by simp) (l ++ r) (fun c hc => by rcases List.mem_append.1 hc with h | h; exact h1 c h; exact h2 c h); simpa using this
      rw [this]; rfl
    · have e : (l ++ m ++ r).dropWhile isWs = m ++ r := by
        rw [List.append_assoc]; refine Cm.split_dropWhile _ _ (fun c hc => h3 c ?_) l h1
        rw [List.head?_append] at hc; cases m with
        | nil => exact absurd rfl hm
        | cons x m => exact hc
      rw [e, List.reverse_append, Cm.split_dropWhile _ m.reverse (fun c hc => by rw [List.head?_reverse] at hc; exact h4 c hc) _ (fun c hc => h2 c (by simpa using hc)), List.reverse_reverse]
  constructor
  · rintro rfl
    obtain ⟨l, h1, h2, h3⟩ := Cm.dropWhile_split isWs s
    obtain ⟨r, g1, g2, g3⟩ := Cm.dropWhile_split isWs (s.dropWhile isWs).reverse
    have g : s.dropWhile isWs = bstrip s ++ r.reverse := by have := congrArg List.reverse g1; rw [List.reverse_reverse, List.reverse_append] at this; exact this
    refine ⟨l, r.reverse, ?_, h2, fun c hc => g2 c (by simpa using hc), fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.append_assoc, ← g]; exact h1
    · refine h3 c ?_; rw [g, List.head?_append, hc]; rfl
    · unfold bstrip at hc; rw [List.getLast?_reverse] at hc; exact g3 c hc
  · rintro ⟨l, r, rfl, h1, h2, h3, h4⟩; exact key l r m h1 h2 h3 h4
/-- None if the first two bytes are not `#!`; else the rest of the line without blanks at its ends, decoded -/
def GetSteps (a : A) (s : U) (R : Res U (Option T)) : Prop := OpenThen W a (cs "rb") (fun f s R1 => Then (W.read f 2 s) R1 fun two s =>
  if two = cs "#!" then Then (W.readline f s) R1 fun l s => ∀ m, BStrip l m → Then (W.decode m s) R1 fun t s => Ret R1 (some t) s else Ret R1 none s) s R fun x s => Ret R x s
theorem get_iff (a : A) (s : U) (R : Res U (Option T)) : GetSteps W a s R ↔ R = getInterpreter W a s := by
  rw [then_run]; refine (open_iff W a (cs "rb") _ _ (fun f s R1 => ?_) s R _).symm
  rw [then_run, then_bind]; nx; split
  · simp only [then_bind]; nx; rename_i l s
    rw [Cm.the (bstrip_iff l)]; nx; exact (then_pure _ _ _ _).symm
  · exact (then_pure _ _ _ _).symm
theorem get_only : Only (GetSteps W) (getInterpreter W) := fun a s R => get_iff W a s R

/-! ### `create_archive` -/

/-- Identifiers with dots between them -/
def Dotted (s : T) : Prop := ∃ l : List T, l ≠ [] ∧ s = Lc.join [46] l ∧ ∀ p ∈ l, 46 ∉ p ∧ W.isIdent p = true
theorem dotted_iff (s : T) : dottedOk W s = true ↔ Dotted W s := by
  unfold dottedOk Dotted
  constructor
  · intro h; obtain ⟨h1, h2, h3⟩ := (split_proven 46 s _).1 rfl
    exact ⟨_, h2, h1.symm, fun p hp => ⟨h3 p hp, List.all_eq_true.1 h p hp⟩⟩
  · rintro ⟨l, h1, rfl, h2⟩
    rw [(split_proven 46 _ l).2 ⟨rfl, h1, fun p hp => (h2 p hp).1⟩]; exact List.all_eq_true.2 fun p hp => (h2 p hp).2
/-- `module:function`, both dotted names, gives the text of `__main__.py`; everything else is ZipAppError. -/
def MainPySpec (f : T → Py T) : Prop := (∀ mod fn, Dotted W mod → Dotted W fn → 58 ∉ mod → f (mod ++ 58 :: fn) = .ok (mainText mod fn)) ∧
  ∀ s, (∀ mod fn, s = mod ++ 58 :: fn → 58 ∉ mod → ¬(Dotted W mod ∧ Dotted W fn)) → f s = .error (zipErr ("Invalid entry point: " ++ String.ofList (s.map Char.ofNat)))
theorem mainPy_proven : MainPySpec W (mainPy W) := by
  refine ⟨fun mod fn h1 h2 h3 => ?_, fun s h => ?_⟩
  · unfold mainPy; rw [cut_some.2 ⟨rfl, h3⟩]; dsimp only; rw [if_pos ⟨(dotted_iff W _).2 h1, (dotted_iff W _).2 h2⟩]
  · unfold mainPy
    cases hc : Lc.cut 58 s with
    | none => rfl
    | some x =>
      obtain ⟨mod, fn⟩ := x
      obtain ⟨h1, h2⟩ := cut_some.1 hc
      dsimp only; rw [if_neg fun h' => h mod fn h1 h2 ⟨(dotted_iff W _).1 h'.1, (dotted_iff W _).1 h'.2⟩]
/-- The value of an equal key is replaced, and that key stays; a new key comes last. -/
def PutSpec (f : List (A × A) → A → A → List (A × A)) : Prop := (∀ l k' v' r k v, (∀ x ∈ l, W.same x.1 k = false) → W.same k' k = true → f (l ++ (k', v') :: r) k v = l ++ (k', v) :: r) ∧
  ∀ d k v, (∀ x ∈ d, W.same x.1 k = false) → f d k v = d ++ [(k, v)]
theorem put_proven : PutSpec W (put W) := by
  constructor
  · intro l k' v' r k v
    induction l with
    | nil => intro _ h; simp [put, h]
    | cons x l ih => intro h1 h; obtain ⟨a, b⟩ := x; simp only [List.cons_append, put]; rw [if_neg (by simp [h1 (a, b) (by simp)]), ih (fun x hx => h1 x (by simp [hx])) h]
  · intro d k v
    induction d with
    | nil => intro _; rfl
    | cons x l ih => intro h1; obtain ⟨a, b⟩ := x; simp only [List.cons_append, put]; rw [if_neg (by simp [h1 (a, b) (by simp)]), ih (fun x hx => h1 x (by simp [hx]))]
/-- For each path in order: the path from the source, and the filter if there is one -/
def FilesThen (src : A) (filter : Option (A → M U Bool)) (R : Res U β) (k : List (A × A) → U → Prop) : List A → List (A × A) → U → Prop
  | [], d, s => k d s
  | p :: r, d, s => Then (W.rel p src s) R fun q s => match filter with
    | none => FilesThen src filter R k r (put W d p q) s
    | some f => Then (f q s) R fun b s => if b = true then FilesThen src filter R k r (put W d p q) s else FilesThen src filter R k r d s
theorem files_iff (src : A) (filter : Option (A → M U Bool)) (R : Res U β) (k : List (A × A) → U → Prop) : ∀ l d s, Then (filesToAdd W src filter l d s) R k ↔ FilesThen W src filter R k l d s
  | [], d, s => then_pure _ _ _ _
  | p :: r, d, s => by
    unfold filesToAdd FilesThen; rw [then_bind]; nx; rename_i q s
    cases filter with
    | none => dsimp only; rw [then_bind, then_pure, if_pos rfl]; exact files_iff src none R k r _ s
    | some f => dsimp only; rw [then_bind]; nx; rename_i b s; rw [files_iff src (some f) R k r _ s]; split <;> exact Iff.rfl
/-- Each file under its path from the source with slashes -/
def AddThen (z : F) (R : Res U β) (k : U → Prop) : List (A × A) → U → Prop
  | [], s => k s
  | (p, q) :: r, s => Then (W.posix q s) R fun n s => Then (W.zwrite z p n s) R fun _ s => AddThen z R k r s
theorem add_iff (z : F) (R : Res U β) (k : U → Prop) : ∀ l s, Then (addAll W z l s) R (fun _ s => k s) ↔ AddThen W z R k l s
  | [], s => then_pure _ _ _ _
  | (p, q) :: r, s => by unfold addAll AddThen; simp only [then_bind]; nx; nx; exact add_iff z R k r _
/-- In the open target: the first line, then the zip file with the files and `__main__.py` if it is made, closed after that in any case -/
def ZipThen (t : A) (i : Option T) (deflate : Bool) (files : List (A × A)) (py : Option T) (s : U) (R : Res U β) (k : U → Prop) : Prop := OpenThen W t (cs "wb") (fun fd s R1 => Then (writePrefix W fd i s) R1 fun _ s =>
  Then (W.zip fd deflate s) R1 fun z s => ∀ R2 : Res U Unit, AddThen W z R2 (fun s => (py = none → Ret R2 () s) ∧ ∀ t, py = some t → R2 = W.zstr z (cs "__main__.py") t s) files s → Then (W.zclose z R2.2) R1 fun _ s => R1 = (R2.1, s)) s R fun _ s => k s
theorem zip_iff (t : A) (i : Option T) (deflate : Bool) (files : List (A × A)) (py : Option T) (s : U) (R : Res U β) (k : U → Prop) : Then (writeZip W t i deflate files py s) R (fun _ s => k s) ↔ ZipThen W t i deflate files py s R k := by
  refine open_iff W t (cs "wb") _ _ (fun fd s R1 => ?_) s R _
  rw [then_run, then_bind]; nx; rw [then_bind]; nx; rename_i z s
  rw [then_finally]
  refine (one_res (Q := fun R2 : Res U Unit => Then (W.zclose z R2.2) R1 fun _ s => R1 = (R2.1, s)) (r := (do
      addAll W z files
      match py with | none => return () | some t => W.zstr z (cs "__main__.py") t : M U Unit) s) fun R2 => ?_).trans ?_
  · rw [then_run, then_bind, add_iff]
    refine iff_of_eq ?_; congr 1; funext s; refine propext ?_
    cases py with
    | none => exact ⟨fun h => (then_pure _ _ _ _).2 (h.1 rfl), fun h => ⟨fun _ => (then_pure _ _ _ _).1 h, fun _ e => by cases e⟩⟩
    | some t => exact ⟨fun h => then_run.1 (h.2 t rfl), fun h => ⟨fun e => (by cases e), fun _ e => by cases e; exact then_run.2 h⟩⟩
  · nx; exact (then_last _ _).symm
/-- The source has no `exists()`, or both or none of `main` and `__main__.py`: ZipAppError. Then the entry point is looked at, before the target; the target is `source.pyz`, a file, or a path; the files are
listed before the target is opened; a target that is one of them is ZipAppError. At the end a path can be run if there is an interpreter. -/
def DirSteps (src : A) (target : Option A) (i main : Option T) (filter : Option (A → M U Bool)) (deflate : Bool) (s : U) (R : Res U Unit) : Prop := Then (W.exists_ src s) R fun e s =>
  if e = false then Err R (zipErr "Source does not exist") s else Then (W.child src (cs "__main__.py") s) R fun m s => Then (W.isFile m s) R fun has s =>
  if given main = true ∧ has = true then Err R (zipErr "Cannot specify entry point if the source has __main__.py") s else if given main = false ∧ has = false then Err R (zipErr "Archive has no entry point") s else
  Give (if given main = true then (mainPy W (main.getD [])).map some else .ok none) s R fun py =>
  let go (t : A) (s : U) : Prop := Then (W.tree src s) R fun l s => FilesThen W src filter R (fun files s =>
    if ∃ p ∈ files, W.same p.1 t = true then Then (W.text t s) R fun x s => Err R (zipErr ("The target archive " ++ String.ofList (x.map Char.ofNat) ++ " overwrites one of the source files.")) s else
    ZipThen W t i deflate files py s R fun s => if given i = true then Then (W.hasattr t (cs "write") s) R fun b s => if b = true then Ret R () s else ExecSteps W t s R else Ret R () s) l [] s
  match target with
  | none => Then (W.suffix src (cs ".pyz") s) R go
  | some t => Then (W.hasattr t (cs "write") s) R fun b s => if b = true then go t s else Then (W.path t s) R go
theorem target_iff (src : A) (target : Option A) (s : U) (R : Res U β) (go : A → U → Prop) : Then (targetOf W src target s) R go ↔ match target with
  | none => Then (W.suffix src (cs ".pyz") s) R go
  | some t => Then (W.hasattr t (cs "write") s) R fun b s => if b = true then go t s else Then (W.path t s) R go := by
  unfold targetOf; cases target with
  | none => exact Iff.rfl
  | some t => dsimp only; rw [then_bind]; nx; split
              · exact then_pure _ _ _ _
              · exact Iff.rfl
theorem dir_iff (src : A) (target : Option A) (i main : Option T) (filter : Option (A → M U Bool)) (deflate : Bool) (s : U) (R : Res U Unit) : DirSteps W src target i main filter deflate s R ↔ R = fromDir W src target i main filter deflate s := by
  rw [then_run]; unfold DirSteps fromDir; rw [then_bind]; nx
  split
  · exact (then_raise _ _ _ _).symm
  rw [then_bind]; nx; rw [then_bind]; nx
  split
  · exact (then_raise _ _ _ _).symm
  split
  · exact (then_raise _ _ _ _).symm
  rw [then_bind, give_iff]; refine Lc.give_congr fun py => ?_
  dsimp only
  rw [then_bind, target_iff]
  have go : ∀ t s, (Then (W.tree src s) R fun l s => FilesThen W src filter R (fun files s =>
      if ∃ p ∈ files, W.same p.1 t = true then Then (W.text t s) R fun x s => Err R (zipErr ("The target archive " ++ String.ofList (x.map Char.ofNat) ++ " overwrites one of the source files.")) s else
      ZipThen W t i deflate files py s R fun s => if given i = true then Then (W.hasattr t (cs "write") s) R fun b s => if b = true then Ret R () s else ExecSteps W t s R else Ret R () s) l [] s) ↔ Then ((do
        let files ← filesToAdd W src filter (← W.tree src) []
        if files.any (fun p => W.same p.1 t) = true then raise (zipErr ("The target archive " ++ String.ofList ((← W.text t).map Char.ofNat) ++ " overwrites one of the source files.")) else
        writeZip W t i deflate files py
        execTarget W t i : M U Unit) s) R fun a s => R = (.ok a, s) := by
    intro t s
    rw [then_bind]; nx; rw [then_bind, files_iff]
    refine iff_of_eq ?_; congr 1; funext files s; refine propext ?_
    by_cases h : ∃ p ∈ files, W.same p.1 t = true
    · rw [if_pos h, if_pos (List.any_eq_true.2 h), then_bind]; nx; exact (then_raise _ _ _ _).symm
    · rw [if_neg h, if_neg fun h' => h (List.any_eq_true.1 h'), then_bind, zip_iff]
      refine iff_of_eq ?_; congr 1; funext s; refine propext ?_
      unfold execTarget; split
      · rw [then_bind]; nx; split
        · exact (then_pure _ _ _ _).symm
        · exact (exec_iff W t _ R).trans then_run
      · exact (then_pure _ _ _ _).symm
  cases target with
  | none => dsimp only; nx; exact go _ _
  | some t => dsimp only; nx; split
              · exact go _ _
              · nx; exact go _ _
/-- An object with `read` and `readline`, or a path to a file, is copied; everything else is a directory. -/
def CreateSteps (filter : Option (A → M U Bool)) (a : A × Option A × Option T × Option T × Bool) (s : U) (R : Res U Unit) : Prop := let (source, target, i, main, deflate) := a
  let copy (x : A) (s : U) : Prop := CopySteps W (x, target.getD W.noneA, i) s R
  let path (s : U) : Prop := Then (W.path source s) R fun p s => Then (W.isFile p s) R fun b s => if b = true then copy p s else DirSteps W p target i main filter deflate s R
  Then (W.hasattr source (cs "read") s) R fun b s => if b = true then Then (W.hasattr source (cs "readline") s) R fun b s => if b = true then copy source s else path s else path s
theorem create_iff (filter : Option (A → M U Bool)) (source : A) (target : Option A) (i main : Option T) (deflate : Bool) (s : U) (R : Res U Unit) :
    CreateSteps W filter (source, target, i, main, deflate) s R ↔ R = createArchive W source target i main filter deflate s := by
  rw [then_run]; unfold CreateSteps createArchive sourceOf hasBoth; dsimp only
  have path : ∀ s, (Then (W.path source s) R fun p s => Then (W.isFile p s) R fun b s => if b = true then CopySteps W (p, target.getD W.noneA, i) s R else DirSteps W p target i main filter deflate s R) ↔
      Then ((do let p ← W.path source; return (p, ← W.isFile p) : M U (A × Bool)) s) R fun x s => Then ((if x.2 = true then copyArchive W x.1 (target.getD W.noneA) i else fromDir W x.1 target i main filter deflate) s) R fun a s => R = (.ok a, s) := by
    intro s; rw [then_bind]; nx; rw [then_bind]; nx; rw [then_pure]; dsimp only; split
    · exact (copy_iff ..).trans then_run
    · exact (dir_iff ..).trans then_run
  simp only [then_bind]; nx; split
  · nx; split
    · rw [then_pure]; exact (copy_iff ..).trans then_run
    · simpa only [then_bind] using path _
  · rw [then_pure, if_neg (by simp)]; simpa only [then_bind] using path _
theorem create_only (filter : Option (A → M U Bool)) : Only (CreateSteps W filter) fun a => createArchive W a.1 a.2.1 a.2.2.1 a.2.2.2.1 filter a.2.2.2.2 := fun a s R => create_iff W filter a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 s R

/-! ### `main` -/

/-- The six arguments are declared and parsed. `--info` prints the interpreter of a file, or `<none>`, and exits with 0; else a source that is a file needs another output and no `--main`; then `create_archive`
without a filter. -/
def MainSteps (_ : Unit) (s : U) (R : Res U Unit) : Prop := Then (W.parse decls s) R fun a s =>
  if a.info = true then Then (W.isfileT a.source s) R fun b s => if b = false then Err R (quit "Can only get info for an archive file") s else
    Then (getInterpreter W (W.ofT a.source) s) R fun i s => Then (W.print (cs "Interpreter: " ++ if i = none ∨ i = some [] then cs "<none>" else i.getD []) s) R fun _ s => Err R (quit "0") s
  else let go (s : U) : Prop := CreateSteps W none (W.ofT a.source, a.output.map W.ofT, a.python, a.main, a.compress) s R
    let here (s : U) : Prop := Err R (quit "In-place editing of archives is not supported") s
    let ok (s : U) : Prop := if a.main = none ∨ a.main = some [] then go s else Err R (quit "Cannot change the main function when copying") s
    Then (W.isfileT a.source s) R fun b s => if b = false then go s else match a.output with
      | none => here s
      | some o => Then (W.existsT o s) R fun b s => if b = false then ok s else Then (W.samefile a.source o s) R fun b s => if b = true then here s else ok s
theorem given_iff (i : Option T) : given i = true ↔ ¬(i = none ∨ i = some []) := by
  match i with
  | none => simp [given]
  | some [] => simp [given]
  | some (c :: i) => simp [given]
theorem main_only : Only (MainSteps W) fun _ => main W := by
  intro _ s R; rw [then_run]; unfold MainSteps main; rw [then_bind]; nx; rename_i a s
  split
  · unfold showInfo; rw [then_bind]; nx; split
    · exact (then_raise _ _ _ _).symm
    · rw [then_bind]; nx; rename_i i s
      have : (if given i = true then i.getD [] else cs "<none>") = if i = none ∨ i = some [] then cs "<none>" else i.getD [] := by
        by_cases h : i = none ∨ i = some []
        · rw [if_pos h, if_neg fun h' => (given_iff i).1 h' h]
        · rw [if_neg h, if_pos ((given_iff i).2 h)]
      rw [this, then_bind]; nx; exact (then_raise _ _ _ _).symm
  · dsimp only
    have go : ∀ s, CreateSteps W none (W.ofT a.source, a.output.map W.ofT, a.python, a.main, a.compress) s R ↔ Then (createArchive W (W.ofT a.source) (a.output.map W.ofT) a.python a.main none a.compress s) R fun a s => R = (.ok a, s) := fun s => (create_iff ..).trans then_run
    have ok : ∀ s, (if a.main = none ∨ a.main = some [] then CreateSteps W none (W.ofT a.source, a.output.map W.ofT, a.python, a.main, a.compress) s R else Err R (quit "Cannot change the main function when copying") s) ↔
        Then ((if given a.main = true then raise (quit "Cannot change the main function when copying") else createArchive W (W.ofT a.source) (a.output.map W.ofT) a.python a.main none a.compress : M U Unit) s) R fun a s => R = (.ok a, s) := fun s => by
      by_cases h : a.main = none ∨ a.main = some []
      · rw [if_pos h, if_neg fun h' => (given_iff _).1 h' h]; exact go s
      · rw [if_neg h, if_pos ((given_iff _).2 h)]; exact (then_raise _ _ _ _).symm
    rw [then_bind]; nx; rename_i b s
    cases b
    · simp only [if_true, Bool.false_eq_true, if_false]; exact go s
    · simp only [Bool.true_eq_false, if_false, if_true]
      rw [then_bind]; unfold inPlace
      cases ho : a.output with
      | none => dsimp only; rw [then_pure, if_pos rfl]; exact (then_raise _ _ _ _).symm
      | some o =>
        rw [ho] at ok
        dsimp only; rw [then_bind]; nx; rename_i b s
        cases b
        · simp only [if_true, Bool.false_eq_true, if_false]; rw [then_pure]; simp only [Bool.false_eq_true, if_false]; exact ok s
        · simp only [Bool.true_eq_false, if_false, if_true]; nx; split
          · exact (then_raise _ _ _ _).symm
          · exact ok _

/-! ### The first line, in memory -/

/-- What is left of the source, and what the target has -/
abbrev Mem := T × T
def upto (s : T) : T := s.takeWhile (· ≠ 10) ++ (s.dropWhile (· ≠ 10)).take 1
/-- Two file objects: `true` is read from the source, `false` is written to the target. Texts are encoded as they are. -/
def mem : World Mem Bool Bool where
  isPath _ := false
  file a := a
  noneA := false
  open_ a _ := return a
  close _ := return ()
  read _ n := fun s => (.ok (s.1.take n.toNat), (s.1.drop n.toNat, s.2))
  readline _ := fun s => (.ok (upto s.1), (s.1.drop (upto s.1).length, s.2))
  write _ t := fun s => (.ok (), (s.1, s.2 ++ t))
  copy _ _ := fun s => (.ok (), ([], s.2 ++ s.1))
  encode t := return t
  decode t := return t
  mode _ := return 0
  chmod _ _ := return ()
  hasattr _ _ := return true
  path a := return a
  isFile _ := return true
  exists_ _ := return true
  child a _ := return a
  suffix a _ := return a
  tree _ := return []
  rel a _ := return a
  posix _ := return []
  text _ := return []
  same a b := a == b
  isIdent _ := true
  zip f _ := return f
  zwrite _ _ _ := return ()
  zstr _ _ _ := return ()
  zclose _ := return ()
  parse _ := return ⟨[], none, none, none, false, false⟩
  ofT _ := true
  isfileT _ := return true
  existsT _ := return true
  samefile _ _ := return false
  print _ := return ()
/-- An archive without its first line, if that starts with `#!` -/
def payload (s : T) : T := if s.take 2 = cs "#!" then (s.dropWhile (· ≠ 10)).drop 1 else s
/-- `_copy_archive` with an interpreter `i` that has no line end writes `#!`, `i`, a line end, and the archive without its first line. Without that line this is the same archive again; and `get_interpreter` of it
is `i` without blanks at its ends. -/
def FirstLine : Prop := ∀ s i : T, i ≠ [] → 10 ∉ i → let new := cs "#!" ++ i ++ cs "\n" ++ payload s
  copyArchive mem true false (some i) (s, []) = (.ok (), ([], new)) ∧ copyArchive mem true false none (s, []) = (.ok (), ([], payload s)) ∧ payload new = payload s ∧ (getInterpreter mem true (new, [])).1 = .ok (some (bstrip i))
theorem upto_drop : ∀ s : T, s.drop (upto s).length = (s.dropWhile (· ≠ 10)).drop 1
  | [] => rfl
  | c :: s => by
    by_cases h : c = 10
    · subst h; simp [upto]
    · have e : upto (c :: s) = c :: upto s := by unfold upto; rw [List.takeWhile_cons_of_pos (by simpa using h), List.dropWhile_cons_of_pos (by simpa using h)]; rfl
      rw [e, List.length_cons, List.drop_succ_cons, upto_drop s, List.dropWhile_cons_of_pos (by simpa using h)]
theorem upto_line (i r : T) (h : 10 ∉ i) : upto (i ++ 10 :: r) = i ++ [10] ∧ ((i ++ 10 :: r).dropWhile (· ≠ 10)) = 10 :: r := by
  induction i with
  | nil => simp [upto]
  | cons c i ih =>
    have hc : c ≠ 10 := fun e => h (by simp [e])
    obtain ⟨h1, h2⟩ := ih fun h' => h (by simp [h'])
    unfold upto at h1 ⊢
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hc), List.dropWhile_cons_of_pos (by simpa using hc), List.cons_append, h1]; exact ⟨rfl, h2⟩
theorem first_line : FirstLine := by
  intro s i hi hn new
  have hd : ∀ s : T, s.take 2 = cs "#!" → s = 35 :: 33 :: s.drop 2 := fun s h => by have := List.take_append_drop 2 s; rw [h] at this; exact this.symm
  have hdrop : s.take 2 = cs "#!" → (s.drop 2).drop (upto (s.drop 2)).length = payload s := fun h => by
    rw [upto_drop]; unfold payload; rw [if_pos h]; conv => rhs; rw [hd s h]
    rfl
  have hskip : skipLine mem true (s, []) = (.ok (if s.take 2 = cs "#!" then [] else s.take 2), (if s.take 2 = cs "#!" then payload s else s.drop 2, [])) := by
    unfold skipLine; rw [bind_run]
    show (if s.take 2 = cs "#!" then _ else _ : M Mem T) (s.drop 2, []) = _
    by_cases h : s.take 2 = cs "#!"
    · simp only [if_pos h]; rw [← hdrop h]; rfl
    · simp only [if_neg h]; rfl
  have hc : ∀ i : Option T, copyArchive mem true false i (s, []) = (.ok (), ([], (writePrefix mem false i ([], [])).2.2 ++ payload s)) := by
    intro i
    have hw : ∀ s, writePrefix mem false i s = (.ok (), (s.1, s.2 ++ (writePrefix mem false i ([], [])).2.2)) := fun s => by
      match i with
      | none => simp [writePrefix, pure_run]
      | some [] => simp [writePrefix, pure_run]
      | some (c :: i) => rfl
    have hp : (if s.take 2 = cs "#!" then [] else s.take 2) ++ (if s.take 2 = cs "#!" then payload s else s.drop 2) = payload s := by
      by_cases h : s.take 2 = cs "#!"
      · simp only [if_pos h]; rfl
      · simp only [if_neg h]; rw [List.take_append_drop]; unfold payload; rw [if_neg h]
    unfold copyArchive
    rw [if_neg (by simp [mem])]
    show ((do let two ← skipLine mem true; do writePrefix mem false i; mem.write false two; mem.copy true false : M Mem Unit) >>= fun _ => pure ()) (s, []) = _
    rw [bind_run, bind_run, hskip]; dsimp only; rw [bind_run, hw]; dsimp only
    show ((.ok (), ([], (([] ++ (writePrefix mem false i ([], [])).2.2) ++ if s.take 2 = cs "#!" then [] else s.take 2) ++ if s.take 2 = cs "#!" then payload s else s.drop 2)) : Res Mem Unit) = _
    rw [List.append_assoc, hp, List.nil_append]
  have hnew : new = 35 :: 33 :: (i ++ 10 :: payload s) := by simp [new, cs]
  obtain ⟨u1, u2⟩ := upto_line i (payload s) hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]
    cases i with
    | nil => exact absurd rfl hi
    | cons c i => rfl
  · rw [hc]; rfl
  · rw [hnew]
    show (if cs "#!" = cs "#!" then _ else _) = _
    rw [if_pos rfl, List.dropWhile_cons_of_pos (by decide), List.dropWhile_cons_of_pos (by decide), u2]; rfl
  · rw [hnew]
    show (.ok (some (bstrip (upto (i ++ 10 :: payload s)))) : Py (Option T)) = _
    rw [u1]
    obtain ⟨l, r, h1, h2, h3, h4, h5⟩ := (bstrip_iff i _).1 rfl
    rw [(bstrip_iff (i ++ [10]) (bstrip i)).2 ⟨l, r ++ [10], by rw [← List.append_assoc, ← h1], h2, fun c hc => by
      rcases List.mem_append.1 hc with h | h
      · exact h3 c h
      · rw [List.mem_singleton.1 h]; rfl, h4, h5⟩]
end
end PyLean.TextLibs.Za
