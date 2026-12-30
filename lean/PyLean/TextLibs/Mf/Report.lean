import PyLean.TextLibs.Mf.Scan

/-! Lib/modulefinder.py: find_all_submodules, report, any_missing_maybe, replace_paths_in_code and test(), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Lists of texts -/
def textList : List V → Option (List T) | [] => some [] | .str t :: l => (textList l).map (t :: ·) | _ :: _ => none
theorem textList_iff : ∀ {l : List V} {r}, textList l = some r ↔ l = r.map .str
  | [], r => by cases r <;> simp [textList]
  | v :: l, r => by
    cases v with
    | str t => cases r with
      | nil => simp [textList]
      | cons a r => simp only [textList, Option.map_eq_some_iff, List.cons.injEq, List.map_cons, V.str.injEq]; exact ⟨fun ⟨b, e, h, g⟩ => ⟨h, by rw [← g]; exact textList_iff.1 e⟩, fun ⟨h, g⟩ => ⟨r, textList_iff.2 g, h, rfl⟩⟩
    | _ => cases r <;> simp [textList]
def Texts (l : List V) (A : List T → Prop) (B : Prop) : Prop := (∀ r : List T, l = r.map .str → A r) ∧ ((¬∃ r : List T, l = r.map .str) → B)
theorem texts_iff {β : Type} {l : List V} {A : List T → Prop} {B} {y : R β} {a : List T → R β} {b : R β} (h : ∀ r, A r ↔ y = a r) (g : (¬∃ r : List T, l = r.map .str) → (B ↔ y = b)) : Texts l A B ↔ y = (match textList l with | some r => a r | none => b) := by
  unfold Texts; cases p : textList l with
  | some r => have e := textList_iff.1 p; exact ⟨fun k => (h r).1 (k.1 r e), fun k => ⟨fun q e' => (by have := textList_iff.2 e'; rw [p] at this; cases this; exact (h _).2 k), fun n => absurd ⟨r, e⟩ n⟩⟩
  | none => have n : ¬∃ r : List T, l = r.map .str := fun ⟨r, e⟩ => (by rw [textList_iff.2 e] at p; cases p); exact ⟨fun k => (g n).1 (k.2 n), fun k => ⟨fun q e' => absurd ⟨q, e'⟩ n, fun _ => (g n).2 k⟩⟩
/-- `sorted(v)`: texts by their code points; other members are given to the builtin function, which compares them. -/
def sortedM (v : V) : M (List V) := do let l ← iterM v; match textList l with | some r => return (sortNames r).map .str | none => do iterM (← call "sorted" [V.list l])
def SortedAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Iter v w s y fun l s => Texts l (fun r => ∀ q, Sorted r q → K (q.map .str) s) (On (w.ask "sorted" [V.list l] s) y fun v s => Iter v w s y K)
theorem sortedAt_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SortedAt v w s y K ↔ y = Then (sortedM v w s) k := by
  unfold SortedAt sortedM; rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  refine (texts_iff (a := fun r => k ((sortNames r).map .str) s) (b := Then (call "sorted" [V.list l] [] w s) fun v s => Then (iterM v w s) k) (fun r => (one_iff fun _ => sorted_iff).trans (h _ _)) (fun _ => on_iff fun _ _ => iter_iff h)).trans ?_
  cases textList l with | some r => exact Iff.rfl | none => dsimp only; rw [bind_run, then_then]
/-- `', '.join(l)` -/
def glued : List T → T | [] => [] | [a] => a | a :: l => a ++ (cs ", " ++ glued l)
/-- The TypeError of join() for the first member that is no text; the name of the type of an object is not known here. -/
def joinBad : Nat → List V → X | i, .str _ :: l => joinBad (i + 1) l | i, v :: _ => if isObj v = true then badShape else notStrX i (kindName v) | _, [] => badShape
inductive JoinBad : Nat → List V → X → Prop
  | later {i t l e} : JoinBad (i + 1) l e → JoinBad i (.str t :: l) e
  | obj {i v l} : isObj v = true → JoinBad i (v :: l) badShape
  | here {i v l} : (∀ t, v ≠ .str t) → ¬isObj v = true → JoinBad i (v :: l) (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 (kindName v) ++ cs " found")))))
theorem joinBad_iff : ∀ {l : List V} {i e}, (¬∃ r : List T, l = r.map .str) → (JoinBad i l e ↔ e = joinBad i l)
  | [], _, _, n => absurd ⟨[], rfl⟩ n
  | v :: l, i, e, n => by
    by_cases p : ∃ t, v = .str t
    · obtain ⟨t, rfl⟩ := p
      have n' : ¬∃ r : List T, l = r.map .str := fun ⟨r, g⟩ => n ⟨t :: r, by rw [g]; rfl⟩
      unfold joinBad; rw [← joinBad_iff n']
      exact ⟨fun h => by cases h with | later h => exact h | obj h => cases h | here h => exact absurd rfl (h t), .later⟩
    · have p' : ∀ t, v ≠ .str t := fun t q => p ⟨t, q⟩
      have e' : joinBad i (v :: l) = if isObj v = true then badShape else notStrX i (kindName v) := by cases v <;> first | rfl | exact absurd rfl (p' _)
      rw [e']; split
      · rename_i q; exact ⟨fun h => by cases h with | later => exact absurd rfl (p' _) | obj => rfl | here _ g => exact absurd q g, fun h => h ▸ .obj q⟩
      · rename_i q; exact ⟨fun h => by cases h with | later => exact absurd rfl (p' _) | obj g => exact absurd g q | here => rfl, fun h => h ▸ .here p' q⟩
def joinM' (l : List V) : M T := match textList l with | some r => return glued r | none => raise (joinBad 0 l)
def JoinAt {β : Type} (l : List V) (s : S) (y : R β) (K : T → S → Prop) : Prop := Texts l (fun r => K ((List.intersperse (cs ", ") r).flatten) s) (∀ e, JoinBad 0 l e → y = (.error e, s))
theorem glued_is : ∀ l : List T, (List.intersperse (cs ", ") l).flatten = glued l
  | [] => rfl
  | [a] => by simp [glued]
  | a :: b :: l => by have := glued_is (b :: l); simp only [List.intersperse_cons_cons, List.flatten_cons, glued] at this ⊢; rw [this]
theorem joinAt_iff {β : Type} {l s} {w : World} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : JoinAt l s y K ↔ y = Then (joinM' l w s) k := by
  unfold JoinAt joinM'; simp only [glued_is]
  refine (texts_iff (a := fun r => k (glued r) s) (b := (.error (joinBad 0 l), s)) (fun r => h _ _) (fun n => (one_iff (P := JoinBad 0 l) (c := joinBad 0 l) fun _ => joinBad_iff n))).trans ?_
  cases textList l <;> exact Iff.rfl

/-! ### report (:505-537) -/
def pad25 (t : T) : T := t ++ List.replicate (25 - t.length) 32
/-- `"%-25s" % v`: a tuple would be the arguments of the format, and is outside. -/
def nameCol (v : V) : M T := if isTuple v = true then raise badShape else do let t ← strA v; return pad25 t
def NameCol {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isTuple v = true → y = (.error badShape, s)) ∧ (¬isTuple v = true → StrA v w s y fun t s => K (t ++ List.replicate (25 - t.length) 32) s)
theorem nameCol_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NameCol v w s y K ↔ y = Then (nameCol v w s) k := by
  unfold NameCol nameCol; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; simp only [bind_run, then_then, pure_run, then_ok]; exact strA_iff fun _ _ => h _ _
/-- One module that was found -/
def reportOne (o key : V) : M Unit := do
  let m ← itemGet (← readP o "modules") key
  let b ← truthM (← readP m "__path__")
  out1 (if b = true then st "P" else st "m")
  let t ← nameCol key; let f ← orV (← readP m "__file__") (st ""); let _ ← call "print" [.str t, f]; return ()
def ReportOne {β : Type} (o : V) (w : World) (y : R β) (key : V) (s : S) (K : S → Prop) : Prop := ReadP o "modules" w s y fun d s => ItemGet d key w s y fun m s => ReadP m "__path__" w s y fun p s => Truth p w s y fun b s =>
  let Line : S → Prop := fun s => NameCol key w s y fun t s => ReadP m "__file__" w s y fun f s => OrV f (.str []) w s y fun f s => On (w.ask "print" [.str t, f] s) y fun _ s => K s
  (b = true → Out1 (.str (cs "P")) w s y Line) ∧ (¬b = true → Out1 (.str (cs "m")) w s y Line)
theorem reportOne_iff {β : Type} {o w} {y : R β} (key s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ReportOne o w y key s K ↔ y = Then (reportOne o key w s) k := by
  unfold ReportOne reportOne; simp only [bind_run, then_then, pure_run, then_ok]
  refine readP_iff fun _ _ => itemGet_iff fun _ _ => readP_iff fun _ _ => truth_iff fun b _ => ?_
  have line : ∀ m s, (NameCol key w s y fun t s => ReadP m "__file__" w s y fun f s => OrV f (.str []) w s y fun f s => On (w.ask "print" [.str t, f] s) y fun _ s => K s) ↔ y = Then (nameCol key w s) fun t s => Then (readP m "__file__" w s) fun f s => Then (orV f (st "") w s) fun f s => Then (call "print" [.str t, f] [] w s) fun _ s => k () s :=
    fun _ _ => nameCol_iff fun _ _ => readP_iff fun _ _ => orV_iff fun _ _ => on_iff fun _ _ => h _
  cases b
  · exact ⟨fun g => (out1_iff fun _ => line _ _).1 (g.2 (by decide)), fun g => ⟨fun q => (by cases q), fun _ => (out1_iff fun _ => line _ _).2 g⟩⟩
  · exact ⟨fun g => (out1_iff fun _ => line _ _).1 (g.1 rfl), fun g => ⟨fun _ => (out1_iff fun _ => line _ _).2 g, fun q => absurd rfl q⟩⟩
/-- One module that was not found, and who asked for it -/
def reportBad (o name : V) : M Unit := do
  let d ← itemGet (← readP o "badmodules") name; let l ← sortedM (← meth d "keys"); let t ← joinM' l; let _ ← call "print" [st "?", name, st "imported from", .str t]; return ()
def ReportBad {β : Type} (o : V) (w : World) (y : R β) (name : V) (s : S) (K : S → Prop) : Prop := ReadP o "badmodules" w s y fun d s => ItemGet d name w s y fun d s => Meth d "keys" [] w s y fun v s => SortedAt v w s y fun l s => JoinAt l s y fun t s =>
  On (w.ask "print" [.str (cs "?"), name, .str (cs "imported from"), .str t] s) y fun _ s => K s
theorem reportBad_iff {β : Type} {o w} {y : R β} (name s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ReportBad o w y name s K ↔ y = Then (reportBad o name w s) k := by
  unfold ReportBad reportBad; simp only [bind_run, then_then, pure_run, then_ok]
  exact readP_iff fun _ _ => itemGet_iff fun _ _ => meth_iff fun _ _ => sortedAt_iff fun _ _ => joinAt_iff fun _ _ => on_iff fun _ _ => h _
/-- A part of the report: nothing for a false list, else an empty line, the heading and a line for each name -/
def badPart (o l : V) (head : M Unit) : M Unit := do if (← truthM l) = true then do let _ ← call "print"; head; let l ← iterM l; Ut.eachM (reportBad o) l else return ()
def BadPart {β : Type} (o l : V) (Head : S → (S → Prop) → Prop) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Truth l w s y fun b s => (b = true → On (w.ask "print" [] s) y fun _ s => Head s fun s => Iter l w s y fun l s => Ut.Each (ReportBad o w y) l s K) ∧ (¬b = true → K s)
theorem badPart_iff {β : Type} {o l head w s} {Head : S → (S → Prop) → Prop} {y : R β} {K} {k : Unit → S → R β} (hh : ∀ s K (k : Unit → S → R β), (∀ s, K s ↔ y = k () s) → (Head s K ↔ y = Then (head w s) k)) (h : ∀ s, K s ↔ y = k () s) :
    BadPart o l Head w s y K ↔ y = Then (badPart o l head w s) k := by
  unfold BadPart badPart; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact truth_iff fun _ _ => if_iff (on_iff fun _ _ => hh _ _ _ fun _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => reportBad_iff v s K k h) h) (h _)
def missHead : M Unit := do let _ ← call "print" [st "Missing modules:"]; return ()
def maybeHead : M Unit := do out1 (st "Submodules that appear to be missing, but could also be"); let _ ← call "print" [st "global names in the parent package:"]; return ()
def report (o : V) : M V := do
  let _ ← call "print"; let _ ← call "print" [st "  Name                      File"]; let _ ← call "print" [st "  ----                      ----"]
  let l ← sortedM (← meth (← readP o "modules") "keys"); Ut.eachM (reportOne o) l
  let (a, b) ← unpackTwo (← meth o "any_missing_maybe")
  badPart o a missHead; badPart o b maybeHead; return .none
def ReportAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "print" [] s) y fun _ s => On (w.ask "print" [.str (cs "  Name                      File")] s) y fun _ s => On (w.ask "print" [.str (cs "  ----                      ----")] s) y fun _ s =>
  ReadP o "modules" w s y fun d s => Meth d "keys" [] w s y fun v s => SortedAt v w s y fun l s => Ut.Each (ReportOne o w y) l s fun s => Meth o "any_missing_maybe" [] w s y fun v s => UnpackTwo v w s y fun a b s =>
    BadPart o a (fun s K => On (w.ask "print" [.str (cs "Missing modules:")] s) y fun _ s => K s) w s y fun s =>
    BadPart o b (fun s K => Out1 (.str (cs "Submodules that appear to be missing, but could also be")) w s y fun s => On (w.ask "print" [.str (cs "global names in the parent package:")] s) y fun _ s => K s) w s y fun s => y = (.ok .none, s)
theorem report_iff {o w s y} : ReportAt o w s y ↔ y = report o w s := by
  unfold ReportAt report; simp only [bind_run]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => sortedAt_iff fun _ _ => Ut.each_iff (fun v s K k h => reportOne_iff v s K k h) fun _ => meth_iff fun _ _ => unpackTwo_iff fun _ _ _ =>
    badPart_iff (fun _ _ _ h => by unfold missHead; simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun _ _ => h _) fun _ => badPart_iff (fun _ _ _ h => by unfold maybeHead; simp only [bind_run, then_then, pure_run, then_ok]; exact out1_iff fun _ => on_iff fun _ _ => h _) fun _ => Iff.rfl

/-! ### any_missing_maybe (:547-591) -/
/-- `v.rfind(".")` for a v that is no text: an object is outside of the law. -/
def noRfind (v : V) : X := if (rawIn v).isSome = true then typeX (cs "argument should be integer or bytes-like object, not 'str'") else if isObj v = true then badShape else builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'rfind'"))
/-- Where a bad name goes: `some true` to the missing ones, `some false` to those that may be missing, `none` to neither -/
def placeOf (o v : V) : M (Option (Bool × T)) := do
  if (← inC v (← readP o "excludes")) = true then return none
  else textOr v (fun t => match Pdb.cutR 46 t with
    | none => return some (true, t)
    | some (pkg, sub) => do
      let p ← meth (← readP o "modules") "get" [.str pkg]
      if p = .none then return some (true, t)
      else if (← inM (.str pkg) (← itemGet (← readP o "badmodules") v)) = true then return some (true, t)
      else if (← inM (.str sub) (← readP p "globalnames")) = true then return none
      else if (← truthM (← readP p "starimports")) = true then return some (false, t) else return some (true, t)) (raise (noRfind v))
def PlaceAt {β : Type} (o : V) (w : World) (y : R β) (v : V) (s : S) (K : Option (Bool × T) → S → Prop) : Prop := ReadP o "excludes" w s y fun e s => InC v e w s y fun b s => (b = true → K none s) ∧ (¬b = true → TextOr v (fun t =>
    (¬(46 : Nat) ∈ t → K (some (true, t)) s) ∧ (∀ pkg sub, t = pkg ++ 46 :: sub → ¬(46 : Nat) ∈ sub → ReadP o "modules" w s y fun d s => Meth d "get" [.str pkg] w s y fun p s => (p = .none → K (some (true, t)) s) ∧ (¬p = .none →
      ReadP o "badmodules" w s y fun d s => ItemGet d v w s y fun d s => InAt (.str pkg) d w s y fun b s => (b = true → K (some (true, t)) s) ∧ (¬b = true → ReadP p "globalnames" w s y fun g s => InAt (.str sub) g w s y fun b s => (b = true → K none s) ∧
        (¬b = true → ReadP p "starimports" w s y fun q s => Truth q w s y fun b s => (b = true → K (some (false, t)) s) ∧ (¬b = true → K (some (true, t)) s))))))
  (y = (.error (noRfind v), s)))
theorem dot_iff {β : Type} {t : T} {y : R β} {A : Prop} {B : T → T → Prop} {a : R β} {b : T → T → R β} (h1 : A ↔ y = a) (h2 : ∀ p q, B p q ↔ y = b p q) :
    ((¬(46 : Nat) ∈ t → A) ∧ ∀ p q, t = p ++ 46 :: q → ¬(46 : Nat) ∈ q → B p q) ↔ y = (match Pdb.cutR 46 t with | none => a | some (p, q) => b p q) := by
  cases e : Pdb.cutR 46 t with
  | none => have n := Pdb.cutR_none.1 e; exact ⟨fun g => h1.1 (g.1 n), fun g => ⟨fun _ => h1.2 g, fun p q r => absurd (by rw [r]; simp) n⟩⟩
  | some c =>
    obtain ⟨p, q⟩ := c; have n := Pdb.cutR_iff.1 e
    exact ⟨fun g => (h2 _ _).1 (g.2 _ _ n.1 n.2), fun g => ⟨fun m => absurd (by rw [n.1]; simp) m, fun p' q' r m => (by have := Pdb.cutR_iff.2 ⟨r, m⟩; rw [e] at this; cases this; exact (h2 _ _).2 g)⟩⟩
theorem placeAt_iff {β : Type} {o w} {y : R β} (v s) (K : Option (Bool × T) → S → Prop) (k : Option (Bool × T) → S → R β) (h : ∀ v s, K v s ↔ y = k v s) : PlaceAt o w y v s K ↔ y = Then (placeOf o v w s) k := by
  unfold PlaceAt placeOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine readP_iff fun _ _ => inC_iff fun _ s => if_iff (h _ _) (textOr_then (fun t => ?_) Iff.rfl)
  refine (dot_iff (h _ _) fun pkg sub => readP_iff fun _ _ => meth_iff fun p _ => if_iff (h _ _) (readP_iff fun _ _ => itemGet_iff fun _ _ => in_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => in_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (h _ _))))).trans ?_
  cases Pdb.cutR 46 t with
  | none => exact Iff.rfl
  | some c => simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
/-- The names of one of the two places -/
def picked (b : Bool) (l : List (Option (Bool × T))) : List T := l.filterMap fun x => match x with | some (c, t) => if c = b then some t else none | none => none
def anyMaybe (o : V) : M V := do
  let r ← Tm.eachM (placeOf o) (← iterM (← readP o "badmodules"))
  return V.list [← newM 0 (V.list ((sortNames (picked true r)).map .str)), ← newM 1 (V.list ((sortNames (picked false r)).map .str))]
def AnyMaybeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "badmodules" w s y fun v s => Iter v w s y fun l s => Tm.EachAt (PlaceAt o w y) l s fun r s =>
  ∀ a, Sorted (picked true r) a → ∀ b, Sorted (picked false r) b → y = (.ok (V.list [newV s 0 (V.list (a.map .str)), newV s 1 (V.list (b.map .str))]), s)
theorem anyMaybe_iff {o w s y} : AnyMaybeAt o w s y ↔ y = anyMaybe o w s := by
  unfold AnyMaybeAt anyMaybe; simp only [bind_run, newM_run, then_ok]
  exact readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (F := PlaceAt o w y) (f := placeOf o) (fun v s K k h => placeAt_iff v s K k h) fun _ _ => (one_iff fun _ => sorted_iff).trans (one_iff fun _ => sorted_iff)

/-! ### find_all_submodules (:274-300) -/
/-- What `name[:-len(suff)]` is for the first suffix with `name[-len(suff):] == suff`; for an empty suffix both cuts are at the front. -/
def modOf : List T → T → Option T
  | [], _ => none
  | x :: l, t => if x = [] then (if t = [] then some [] else modOf l t) else if x.isSuffixOf t = true then some (t.take (t.length - x.length)) else modOf l t
inductive ModOf : List T → T → Option T → Prop
  | none {t} : ModOf [] t none
  | hit {x l m t} : x ≠ [] → t = m ++ x → ModOf (x :: l) t (some m)
  | empty {l} : ModOf ([] :: l) [] (some [])
  | miss {x l t r} : (x = [] → t ≠ []) → (x ≠ [] → ∀ m, t ≠ m ++ x) → ModOf l t r → ModOf (x :: l) t r
theorem modOf_iff : ∀ {l t r}, ModOf l t r ↔ r = modOf l t
  | [], t, r => ⟨fun h => by cases h; rfl, fun h => h ▸ .none⟩
  | x :: l, t, r => by
    unfold modOf
    by_cases e : x = []
    · subst e; rw [ite_eq_left rfl]
      by_cases u : t = []
      · subst u; rw [ite_eq_left rfl]; exact ⟨fun h => by cases h with | hit n _ => exact absurd rfl n | empty => rfl | miss n => exact absurd rfl (n rfl), fun h => h ▸ .empty⟩
      · rw [ite_eq_right u, ← modOf_iff]; exact ⟨fun h => by cases h with | hit n _ => exact absurd rfl n | empty => exact absurd rfl u | miss _ _ h => exact h, .miss (fun _ => u) fun n => absurd rfl n⟩
    · rw [ite_eq_right e]
      by_cases p : x.isSuffixOf t = true
      · rw [ite_eq_left p]; obtain ⟨m, g⟩ := List.isSuffixOf_iff_suffix.1 p
        have c : t.take (t.length - x.length) = m := by rw [← g]; simp
        rw [c]
        exact ⟨fun h => by cases h with | hit _ g' => rw [List.append_cancel_right (g.trans g')] | empty => exact absurd rfl e | miss _ n => exact absurd g.symm (n e m), fun h => h ▸ .hit e g.symm⟩
      · rw [ite_eq_right p, ← modOf_iff]
        exact ⟨fun h => by cases h with | hit _ g => exact absurd (List.isSuffixOf_iff_suffix.2 ⟨_, g.symm⟩) p | empty => exact absurd rfl e | miss _ _ h => exact h, .miss (fun q => absurd q e) fun _ m q => p (List.isSuffixOf_iff_suffix.2 ⟨m, q.symm⟩)⟩
/-- `if mod and mod != "__init__": modules[mod] = mod`, for the keys of the dict in their order -/
def grow (a : List T) : Option T → List T | some m => if m = [] ∨ m = cs "__init__" ∨ m ∈ a then a else a ++ [m] | none => a
/-- The names that os.listdir() gives, one after the other. Bytes, which it gives for a directory in bytes, end in no text. -/
def growAll (sfx : List T) : List T → List V → M (List T)
  | a, [] => return a
  | a, v :: l => match v with
    | .str t => growAll sfx (grow a (modOf sfx t)) l
    | v => if (rawIn v).isSome = true then growAll sfx a l else raise badShape
def GrowAll {β : Type} (sfx : List T) (s : S) (y : R β) (K : List T → S → Prop) : List T → List V → Prop
  | a, [] => K a s
  | a, v :: l => (∀ t, v = .str t → ∀ r, ModOf sfx t r → ∀ b, ((∃ m, r = some m ∧ m ≠ [] ∧ m ≠ cs "__init__" ∧ m ∉ a ∧ b = a ++ [m]) ∨ ((∀ m, r = some m → m = [] ∨ m = cs "__init__" ∨ m ∈ a) ∧ b = a)) → GrowAll sfx s y K b l) ∧
    ((∀ t, v ≠ .str t) → ((rawIn v).isSome = true → GrowAll sfx s y K a l) ∧ (¬(rawIn v).isSome = true → y = (.error badShape, s)))
theorem grow_iff {a r b} : ((∃ m, r = some m ∧ m ≠ [] ∧ m ≠ cs "__init__" ∧ m ∉ a ∧ b = a ++ [m]) ∨ ((∀ m, r = some m → m = [] ∨ m = cs "__init__" ∨ m ∈ a) ∧ b = a)) ↔ b = grow a r := by
  cases r with
  | none => simp [grow]
  | some m =>
    unfold grow; dsimp only; by_cases p : m = [] ∨ m = cs "__init__" ∨ m ∈ a
    · rw [ite_eq_left p]; exact ⟨fun h => h.elim (fun ⟨n, e, h1, h2, h3, _⟩ => (by cases e; exact absurd p (by simp [h1, h2, h3]))) (·.2), fun h => .inr ⟨fun n e => (by cases e; exact p), h⟩⟩
    · rw [ite_eq_right p]; have q := not_or.1 p; have q' := not_or.1 q.2
      exact ⟨fun h => h.elim (fun ⟨n, e, _, _, _, h⟩ => (by cases e; exact h)) fun h => absurd (h.1 m rfl) p, fun h => .inl ⟨m, rfl, q.1, q'.1, q'.2, h⟩⟩
theorem growAll_iff {β : Type} {sfx s} {w : World} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l a}, GrowAll sfx s y K a l ↔ y = Then (growAll sfx a l w s) k
  | [], _ => h _ _
  | v :: l, a => by
    unfold GrowAll growAll
    refine (Pdb.Out.Dt.Ut.isText_cases (n := v) (a := fun t => Then (growAll sfx (grow a (modOf sfx t)) l w s) k) (b := fun v => if (rawIn v).isSome = true then Then (growAll sfx a l w s) k else (.error badShape, s)) (fun t => ?_) (if_iff (growAll_iff h) Iff.rfl)).trans ?_
    · exact (one_iff fun _ => modOf_iff).trans ((one_iff fun _ => grow_iff).trans (growAll_iff h))
    · cases v <;> dsimp only <;> first | rw [ite_run, then_ite]; rfl | rfl
/-- One directory: an OSError of os.listdir() is told, and the next one follows. -/
def listOne (o : V) (sfx a : List T) (d : V) : M (List T) := do
  match ← tryE (call "os.listdir" [d]) ["OSError"] with
  | .inl _ => do tell o "msg" 2 "can't list directory" [d]; return a
  | .inr v => do growAll sfx a (← iterM v)
def ListOne {β : Type} (o : V) (sfx a : List T) (d : V) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop :=
  Or (w.ask "os.listdir" [d] s) ["OSError"] y (fun _ s => Tell o "msg" 2 "can't list directory" [d] w s y fun s => K a s) fun v s => Iter v w s y fun l s => GrowAll sfx s y K a l
theorem listOne_iff {β : Type} {o sfx a d w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ListOne o sfx a d w s y K ↔ y = Then (listOne o sfx a d w s) k := by
  unfold ListOne listOne; simp only [bind_run, then_then, tryE_run]; rw [then_else]
  refine or_iff (fun _ _ => ?_) fun _ _ => ?_
  · simp only [bind_run, then_then, pure_run, then_ok]; exact tell_iff fun _ => h _ _
  · simp only [bind_run, then_then]; exact iter_iff fun _ _ => growAll_iff h
def listAll (o : V) (sfx : List T) : List T → List V → M (List T) | a, [] => return a | a, d :: l => do let a ← listOne o sfx a d; listAll o sfx a l
def ListAll {β : Type} (o : V) (sfx : List T) (w : World) (y : R β) : List T → List V → S → (List T → S → Prop) → Prop | a, [], s, K => K a s | a, d :: l, s, K => ListOne o sfx a d w s y fun a s => ListAll o sfx w y a l s K
theorem listAll_iff {β : Type} {o sfx w} {y : R β} : ∀ {l a s K} {k : List T → S → R β}, (∀ v s, K v s ↔ y = k v s) → (ListAll o sfx w y a l s K ↔ y = Then (listAll o sfx a l w s) k)
  | [], _, _, _, _, h => h _ _
  | _ :: _, _, _, _, _, h => by unfold ListAll listAll; rw [bind_run, then_then]; exact listOne_iff fun _ _ => listAll_iff h
/-- `suffixes += importlib.machinery.<n>[:]`, for a list of texts -/
def addSfx (n : String) (a : List T) : M (List T) := do let l ← iterM (← cutM (← readP (cls "importlib.machinery") n) "slice(None, None, None)" fun _ l => l); match textList l with | some r => return a ++ r | none => raise badShape
def AddSfx {β : Type} (n : String) (a : List T) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := ReadP (.meth (cs "importlib.machinery")) n w s y fun v s => Cut v "slice(None, None, None)" (fun _ l => l) w s y fun v s => Iter v w s y fun l s => Texts l (fun r => K (a ++ r) s) (y = (.error badShape, s))
theorem addSfx_iff {β : Type} {n a w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AddSfx n a w s y K ↔ y = Then (addSfx n a w s) k := by
  unfold AddSfx addSfx; simp only [bind_run, then_then]
  refine readP_iff fun _ _ => cut_iff fun _ _ => iter_iff fun l s => (texts_iff (a := fun r => k (a ++ r) s) (b := (.error badShape, s)) (fun _ => h _ _) fun _ => Iff.rfl).trans ?_
  cases textList l <;> exact Iff.rfl
/-- `d.keys()` for a dict with these keys: a view, no list -/
def keysV (l : List T) : V := V.list [cls "dict_keys", listV (l.map .str)]
/-- a is self and m. -/
def findAll (a : V × V) : M V := do
  if (← truthM (← readP a.2 "__path__")) = true then do
    let x ← addSfx "EXTENSION_SUFFIXES" []; let x ← addSfx "SOURCE_SUFFIXES" x; let x ← addSfx "BYTECODE_SUFFIXES" x
    let l ← iterM (← readP a.2 "__path__"); let r ← listAll a.1 x [] l; return keysV r
  else return .none
def FindAllAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "__path__" w s y fun p s => Truth p w s y fun b s => (b = true →
    AddSfx "EXTENSION_SUFFIXES" [] w s y fun x s => AddSfx "SOURCE_SUFFIXES" x w s y fun x s => AddSfx "BYTECODE_SUFFIXES" x w s y fun x s => ReadP a.2 "__path__" w s y fun p s => Iter p w s y fun l s => ListAll a.1 x w y [] l s fun r s =>
      y = (.ok (V.list [.meth (cs "dict_keys"), listV (r.map .str)]), s)) ∧ (¬b = true → y = (.ok .none, s))
theorem findAll_iff {a w s y} : FindAllAt a w s y ↔ y = findAll a w s := by
  unfold FindAllAt findAll; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (addSfx_iff fun _ _ => addSfx_iff fun _ _ => addSfx_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => listAll_iff fun _ _ => Iff.rfl) Iff.rfl

/-! ### replace_paths_in_code (:593-614) -/
/-- `len(f)` for a text or a tuple -/
def lenOf (v : V) : Nat := match v with | .str t => t.length | v => ((seqIn v).getD []).length
/-- The file name after the first pair (f, r) with `original.startswith(f)`; t is original. -/
def newPath (k : Kinds) (t : T) : List V → M V
  | [] => return .str t
  | p :: l => do let (f, r) ← unpackTwo p; if (← prefixM k t f) = true then plusM "+" (k.see r) (.str (t.drop (lenOf (k.see f)))) else newPath k t l
def NewPath {β : Type} (k : Kinds) (t : T) (w : World) (y : R β) : List V → S → (V → S → Prop) → Prop
  | [], s, K => K (.str t) s
  | p :: l, s, K => UnpackTwo p w s y fun f r s => PrefixAt k t f s y fun b s => (b = true → PlusAt "+" (k.see r) (.str (t.drop (lenOf (k.see f)))) w s y K) ∧ (¬b = true → NewPath k t w y l s K)
theorem newPath_iff {β : Type} {c t w} {y : R β} : ∀ {l s K} {k : V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (NewPath c t w y l s K ↔ y = Then (newPath c t l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold NewPath newPath; simp only [bind_run, ite_run, then_then, then_ite]; exact unpackTwo_iff fun _ _ _ => prefixAt_iff (w := w) fun _ _ => if_iff (plusAt_iff h) (newPath_iff h)
/-- `v != t` for a text t: a list, a tuple, bytes and a float always differ. -/
def differs (v : V) (t : T) : M Bool := if isObj v = true ∨ plain v = true then do truthM (← Ut.neM v (.str t)) else return true
def Differs {β : Type} (v : V) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true ∨ plain v = true → NotSame v (.str t) w s y fun e s => Truth e w s y K) ∧ (¬(isObj v = true ∨ plain v = true) → K true s)
theorem differs_iff {β : Type} {v t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Differs v t w s y K ↔ y = Then (differs v t w s) k := by
  unfold Differs differs; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (notSame_iff fun _ _ => truth_iff h) (h _ _)
/-- The message about the file name, once for each -/
def told1 (o : V) (t : T) (n : V) : M Unit := do
  if (← truthM (← readP o "debug")) = true then do
    if (← inC (.str t) (← readP o "processed_paths")) = true then return ()
    else do
      let d ← differs n t; let f ← readP o "msgout"; let a ← reprM (.str t)
      if d = true then do let b ← reprM n; let _ ← callV f [.int 2, .str (cs "co_filename " ++ (a ++ (cs " changed to " ++ b)))]
      else do let _ ← callV f [.int 2, .str (cs "co_filename " ++ (a ++ cs " remains unchanged"))]
      let _ ← meth (← readP o "processed_paths") "append" [.str t]; return ()
  else return ()
def Told1 {β : Type} (o : V) (t : T) (n : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "debug" w s y fun g s => Truth g w s y fun b s => (b = true → ReadP o "processed_paths" w s y fun p s => InC (.str t) p w s y fun b s => (b = true → K s) ∧ (¬b = true →
    Differs n t w s y fun d s => ReadP o "msgout" w s y fun f s => Repr (.str t) w s y fun a s =>
      let Done : S → Prop := fun s => ReadP o "processed_paths" w s y fun p s => Meth p "append" [.str t] w s y fun _ s => K s
      (d = true → Repr n w s y fun b s => Called f [.int 2, .str (cs "co_filename " ++ (a ++ (cs " changed to " ++ b)))] [] w s y fun _ s => Done s) ∧ (¬d = true → Called f [.int 2, .str (cs "co_filename " ++ (a ++ cs " remains unchanged"))] [] w s y fun _ s => Done s))) ∧ (¬b = true → K s)
theorem told1_iff {β : Type} {o t n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Told1 o t n w s y K ↔ y = Then (told1 o t n w s) k := by
  unfold Told1 told1; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => inC_iff fun _ _ => if_iff (h _) (differs_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ =>
    if_iff (repr_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => h _) (called_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => h _))) (h _)
/-- One constant: a code object is replaced. -/
def constOne (o co c : V) : M V := do let t ← call "type" [co]; if (← isA "isinstance" [c, t]) = true then meth o "replace_paths_in_code" [c] else return c
def ConstOne {β : Type} (o co : V) (w : World) (y : R β) (c : V) (s : S) (K : V → S → Prop) : Prop := On (w.ask "type" [co] s) y fun t s => IsA "isinstance" [c, t] w s y fun b s => (b = true → Meth o "replace_paths_in_code" [c] w s y K) ∧ (¬b = true → K c s)
theorem constOne_iff {β : Type} {o co w} {y : R β} (c s) (K : V → S → Prop) (k : V → S → R β) (h : ∀ v s, K v s ↔ y = k v s) : ConstOne o co w y c s K ↔ y = Then (constOne o co c w s) k := by
  unfold ConstOne constOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (meth_iff h) (h _ _)
/-- a is the types of the objects, self and co. -/
def replacePaths (a : Kinds × V × V) : M V := do
  let o := a.2.1; let co := a.2.2
  let t ← call "os.path.normpath" [← readP co "co_filename"]
  textOr t (fun t => do
    let n ← newPath a.1 t (← iterM (← readP o "replace_paths")); told1 o t n
    let l ← Tm.eachM (constOne o co) (← iterM (← readP co "co_consts"))
    methK co "replace" [] [(cs "co_consts", V.list l), (cs "co_filename", n)]) (raise badShape)
def ReplacePathsAt (a : Kinds × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2.2 "co_filename" w s y fun f s => On (w.ask "os.path.normpath" [f] s) y fun t s => TextOr t (fun t =>
  ReadP a.2.1 "replace_paths" w s y fun v s => Iter v w s y fun l s => NewPath a.1 t w y l s fun n s => Told1 a.2.1 t n w s y fun s => ReadP a.2.2 "co_consts" w s y fun v s => Iter v w s y fun l s => Tm.EachAt (ConstOne a.2.1 a.2.2 w y) l s fun l s =>
    MethK a.2.2 "replace" [] [(cs "co_consts", V.list l), (cs "co_filename", n)] w s y fun v s => y = (.ok v, s)) (y = (.error badShape, s))
theorem replacePaths_iff {a w s y} : ReplacePathsAt a w s y ↔ y = replacePaths a w s := by
  unfold ReplacePathsAt replacePaths; simp only [bind_run]
  refine readP_iff fun _ _ => on_iff fun _ _ => textOr_iff (fun t => ?_) Iff.rfl
  simp only [bind_run]
  exact readP_iff fun _ _ => iter_iff fun _ _ => newPath_iff fun _ _ => told1_iff fun _ => readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (F := ConstOne a.2.1 a.2.2 w y) (f := constOne a.2.1 a.2.2) (fun v s K k h => constOne_iff v s K k h) fun _ _ =>
    (methK_iff' fun _ _ => Iff.rfl).trans (by rw [then_pure])

/-! ### test() (:617-673) -/
structure Opts where
  debug : Int := 1
  domods : Bool := false
  addpath : List V := []
  exclude : List V := []
/-- One pair of getopt.getopt() -/
def optOne (d : Opts) (p : V) : M Opts := do
  let (o, a) ← unpackTwo p
  textOr o (fun o => textOr a (fun t =>
    if o = cs "-d" then return { d with debug := d.debug + 1 }
    else if o = cs "-m" then return { d with domods := true }
    else if o = cs "-p" then do
      match ← readP osV "pathsep" with
      | .str [c] => return { d with addpath := d.addpath ++ (Pdb.splitC c t).map .str }
      | _ => raise badShape
    else if o = cs "-q" then return { d with debug := 0 }
    else if o = cs "-x" then return { d with exclude := d.exclude ++ [.str t] }
    else return d) (raise badShape)) (raise badShape)
def OneChar (v : V) (A : Nat → Prop) (B : Prop) : Prop := (∀ c, v = .str [c] → A c) ∧ ((¬∃ c, v = .str [c]) → B)
theorem oneChar_iff {β : Type} {v : V} {A : Nat → Prop} {B} {y : β} {a : Nat → β} {b : β} (h : ∀ c, A c ↔ y = a c) (g : B ↔ y = b) : OneChar v A B ↔ y = (match v with | .str [c] => a c | _ => b) := by
  unfold OneChar; split
  · rename_i c; exact ⟨fun k => (h c).1 (k.1 c rfl), fun k => ⟨fun _ e => (by cases e; exact (h _).2 k), fun n => absurd ⟨c, rfl⟩ n⟩⟩
  · rename_i n; exact ⟨fun k => g.1 (k.2 fun ⟨c, e⟩ => n c e), fun k => ⟨fun c e => absurd e (n c), fun _ => g.2 k⟩⟩
def OptOne {β : Type} (d : Opts) (p : V) (w : World) (s : S) (y : R β) (K : Opts → S → Prop) : Prop := UnpackTwo p w s y fun o a s => TextOr o (fun o => TextOr a (fun t =>
    (o = cs "-d" → K ⟨d.debug + 1, d.domods, d.addpath, d.exclude⟩ s) ∧ (o = cs "-m" → K ⟨d.debug, true, d.addpath, d.exclude⟩ s) ∧
    (o = cs "-p" → ReadP (.meth (cs "os")) "pathsep" w s y fun c s => OneChar c (fun c => ∀ l, l ≠ [] ∧ Pdb.glueC c l = t ∧ (∀ p ∈ l, c ∉ p) → K ⟨d.debug, d.domods, d.addpath ++ l.map .str, d.exclude⟩ s) (y = (.error badShape, s))) ∧
    (o = cs "-q" → K ⟨0, d.domods, d.addpath, d.exclude⟩ s) ∧ (o = cs "-x" → K ⟨d.debug, d.domods, d.addpath, d.exclude ++ [.str t]⟩ s) ∧
    (o ≠ cs "-d" → o ≠ cs "-m" → o ≠ cs "-p" → o ≠ cs "-q" → o ≠ cs "-x" → K d s)) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem optOne_iff {β : Type} {d p w s} {y : R β} {K} {k : Opts → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OptOne d p w s y K ↔ y = Then (optOne d p w s) k := by
  unfold OptOne optOne; simp only [bind_run, then_then]
  refine unpackTwo_iff fun _ _ s => textOr_then (fun o => textOr_then (fun t => ?_) Iff.rfl) Iff.rfl
  simp only [ite_run, then_ite, pure_run, then_ok, bind_run, then_then]
  have path : (ReadP (.meth (cs "os")) "pathsep" w s y fun c s => OneChar c (fun c => ∀ l, l ≠ [] ∧ Pdb.glueC c l = t ∧ (∀ p ∈ l, c ∉ p) → K ⟨d.debug, d.domods, d.addpath ++ l.map .str, d.exclude⟩ s) (y = (.error badShape, s))) ↔
      y = Then (readP osV "pathsep" w s) fun v s => Then ((match v with | .str [c] => return { d with addpath := d.addpath ++ (Pdb.splitC c t).map .str } | _ => raise badShape : M Opts) w s) k := by
    refine readP_iff fun v s => (oneChar_iff (a := fun c => k { d with addpath := d.addpath ++ (Pdb.splitC c t).map .str } s) (b := (.error badShape, s)) (fun c => (one_iff (P := fun l => l ≠ [] ∧ Pdb.glueC c l = t ∧ ∀ p ∈ l, c ∉ p) (c := Pdb.splitC c t) fun l => Pdb.splitC_iff.symm.trans eq_comm).trans (h _ _)) Iff.rfl).trans ?_
    split <;> rfl
  rw [path, h, h, h, h, h]
  by_cases h1 : o = cs "-d"
  · subst h1; simp [cs]
  by_cases h2 : o = cs "-m"
  · subst h2; simp [cs]
  by_cases h3 : o = cs "-p"
  · subst h3; simp [cs]
  by_cases h4 : o = cs "-q"
  · subst h4; simp [cs]
  by_cases h5 : o = cs "-x"
  · subst h5; simp [cs]
  simp [h1, h2, h3, h4, h5]
def optAll : Opts → List V → M Opts | d, [] => return d | d, p :: l => do let d ← optOne d p; optAll d l
def OptAll {β : Type} (w : World) (y : R β) : Opts → List V → S → (Opts → S → Prop) → Prop | d, [], s, K => K d s | d, p :: l, s, K => OptOne d p w s y fun d s => OptAll w y d l s K
theorem optAll_iff {β : Type} {w} {y : R β} : ∀ {l d s K} {k : Opts → S → R β}, (∀ v s, K v s ↔ y = k v s) → (OptAll w y d l s K ↔ y = Then (optAll d l w s) k)
  | [], _, _, _, _, h => h _ _
  | _ :: _, _, _, _, _, h => by unfold OptAll optAll; rw [bind_run, then_then]; exact optOne_iff fun _ _ => optAll_iff h
/-- One further argument; m is domods. -/
def argOne (f : V) (m : Bool) (v : V) : M Bool := textOr v (fun t =>
  if t = cs "-m" then return true
  else if m = true then do
    if (cs ".*").isSuffixOf t = true then do let g ← readP f "import_hook"; let _ ← callV g [.str (t.take (t.length - 2)), .none, ← newM 0 (V.list [st "*"])]; return m
    else do let _ ← meth f "import_hook" [.str t]; return m
  else do let _ ← meth f "load_file" [.str t]; return m) (raise badShape)
def ArgOne {β : Type} (f : V) (m : Bool) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := TextOr v (fun t => (t = cs "-m" → K true s) ∧ (¬t = cs "-m" →
  (m = true → (∀ u, t = u ++ cs ".*" → ReadP f "import_hook" w s y fun g s => Called g [.str u, .none, newV s 0 (V.list [.str (cs "*")])] [] w s y fun _ s => K m s) ∧ ((¬∃ u, t = u ++ cs ".*") → Meth f "import_hook" [.str t] w s y fun _ s => K m s)) ∧
  (¬m = true → Meth f "load_file" [.str t] w s y fun _ s => K m s))) (y = (.error badShape, s))
theorem argOne_iff {β : Type} {f m v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ArgOne f m v w s y K ↔ y = Then (argOne f m v w s) k := by
  unfold ArgOne argOne; refine textOr_then (fun t => ?_) Iff.rfl
  simp only [ite_run, then_ite, pure_run, then_ok, bind_run, then_then, newM_run]
  refine if_iff (h _ _) (if_iff ?_ (meth_iff fun _ _ => h _ _))
  by_cases p : (cs ".*").isSuffixOf t = true
  · rw [ite_eq_left p]; obtain ⟨u, rfl⟩ := List.isSuffixOf_iff_suffix.1 p
    have c : (u ++ cs ".*").take ((u ++ cs ".*").length - 2) = u := by simp [cs]
    rw [c]; refine Iff.trans ⟨fun g => g.1 u rfl, fun g => ⟨fun u' e => (by rw [← List.append_cancel_right e]; exact g), fun n => absurd ⟨u, rfl⟩ n⟩⟩ (readP_iff fun _ _ => called_iff fun _ _ => h _ _)
  · rw [ite_eq_right p]; have n : ¬∃ u, t = u ++ cs ".*" := fun ⟨u, e⟩ => p (List.isSuffixOf_iff_suffix.2 ⟨u, e.symm⟩)
    exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun u e => absurd ⟨u, e⟩ n, fun _ => g⟩⟩ (meth_iff fun _ _ => h _ _)
def argAll (f : V) : Bool → List V → M Unit | _, [] => return () | m, v :: l => do let m ← argOne f m v; argAll f m l
def ArgAll {β : Type} (f : V) (w : World) (y : R β) : Bool → List V → S → (S → Prop) → Prop | _, [], s, K => K s | m, v :: l, s, K => ArgOne f m v w s y fun m s => ArgAll f w y m l s K
theorem argAll_iff {β : Type} {f w} {y : R β} : ∀ {l m s K} {k : Unit → S → R β}, (∀ s, K s ↔ y = k () s) → (ArgAll f w y m l s K ↔ y = Then (argAll f m l w s) k)
  | [], _, _, _, _, h => h _
  | _ :: _, _, _, _, _, h => by unfold ArgAll argAll; rw [bind_run, then_then]; exact argOne_iff fun _ _ => argAll_iff h
/-- What comes after the options: l is the list of the arguments. -/
def testRun (d : Opts) (l : List V) : M V := do
  let script := l.headD (st "hello.py")
  let p ← cutM (← readP sysV "path") "slice(None, None, None)" fun _ l => l
  let e ← call "os.path.dirname" [script]
  match kdOf p with
  | .lst [] => raise (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range"))
  | .lst (_ :: r) => do
    let path := d.addpath ++ e :: r
    (if 1 < d.debug then do let _ ← call "print" [st "path:"]; Ut.eachM (fun v => do let t ← repA v; let _ ← call "print" [st "   ", .str t]; return ()) path else return ())
    let f ← call "ModuleFinder" [← newM 0 (V.list path), .int d.debug, ← newM 1 (V.list d.exclude)]
    argAll f d.domods l.tail; let _ ← meth f "run_script" [script]; let _ ← meth f "report"; return f
  | _ => raise badShape
def ListIs (v : V) (A : List V → Prop) (B : Prop) : Prop := (∀ l, kdOf v = .lst l → A l) ∧ ((∀ l, kdOf v ≠ .lst l) → B)
theorem listIs_iff {β : Type} {v : V} {A : List V → Prop} {B} {y : β} {a : List V → β} {b : β} (h : ∀ c, A c ↔ y = a c) (g : B ↔ y = b) : ListIs v A B ↔ y = (match kdOf v with | .lst l => a l | _ => b) := by
  unfold ListIs; cases kdOf v with
  | lst l => exact ⟨fun k => (h l).1 (k.1 l rfl), fun k => ⟨fun _ e => (by cases e; exact (h _).2 k), fun n => absurd rfl (n l)⟩⟩
  | _ => exact ⟨fun k => g.1 (k.2 fun _ e => by cases e), fun k => ⟨fun _ e => (by cases e), fun _ => g.2 k⟩⟩
/-- `if c: A` -/
def Opt (c : Prop) (A : S → (S → Prop) → Prop) (s : S) (K : S → Prop) : Prop := (c → A s K) ∧ (¬c → K s)
def TestRun (d : Opts) (l : List V) (w : World) (s : S) (y : R V) : Prop := ∀ script, (l = [] ∧ script = .str (cs "hello.py")) ∨ (∃ r, l = script :: r) →
  ReadP (.meth (cs "sys")) "path" w s y fun p s => Cut p "slice(None, None, None)" (fun _ l => l) w s y fun p s => On (w.ask "os.path.dirname" [script] s) y fun e s => ListIs p (fun q => (q = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)) ∧
    ∀ c r, q = c :: r → (Opt (1 < d.debug) (fun s K => On (w.ask "print" [.str (cs "path:")] s) y fun _ s => Ut.Each (fun v s K => RepW w y .whole v s fun t s => On (w.ask "print" [.str (cs "   "), .str t] s) y fun _ s => K s) (d.addpath ++ e :: r) s K) s fun s =>
      On (w.ask "ModuleFinder" [newV s 0 (V.list (d.addpath ++ e :: r)), .int d.debug, newV s 1 (V.list d.exclude)] s) y fun f s => ArgAll f w y d.domods l.tail s fun s => Meth f "run_script" [script] w s y fun _ s => Meth f "report" [] w s y fun _ s => y = (.ok f, s))) (y = (.error badShape, s))
theorem cons_iff {β : Type} {l : List V} {A : Prop} {B : V → List V → Prop} {y : β} {a : β} {b : V → List V → β} (h : A ↔ y = a) (g : ∀ c r, B c r ↔ y = b c r) : ((l = [] → A) ∧ ∀ c r, l = c :: r → B c r) ↔ y = (match l with | [] => a | c :: r => b c r) := by
  cases l with
  | nil => exact ⟨fun k => h.1 (k.1 rfl), fun k => ⟨fun _ => h.2 k, fun _ _ e => by cases e⟩⟩
  | cons c r => exact ⟨fun k => (g _ _).1 (k.2 c r rfl), fun k => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact (g _ _).2 k)⟩⟩
theorem testRun_iff {d l w s y} : TestRun d l w s y ↔ y = testRun d l w s := by
  unfold TestRun testRun Opt
  refine (one_iff (c := l.headD (st "hello.py")) fun x => ?_).trans ?_
  · cases l with
    | nil => exact ⟨fun h => h.elim (·.2) fun ⟨_, e⟩ => (by cases e), fun h => .inl ⟨rfl, h⟩⟩
    | cons a l => exact ⟨fun h => h.elim (fun ⟨e, _⟩ => (by cases e)) fun ⟨_, e⟩ => (by cases e; rfl), fun h => .inr ⟨l, by rw [h]; rfl⟩⟩
  simp only [bind_run]
  refine readP_iff fun _ _ => cut_iff fun p _ => on_iff fun e s => ?_
  refine (listIs_iff (a := fun q => match q with
    | [] => (raise (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")) : M V) w s
    | _ :: r => (do
        (if 1 < d.debug then do let _ ← call "print" [st "path:"]; Ut.eachM (fun v => do let t ← repA v; let _ ← call "print" [st "   ", .str t]; return ()) (d.addpath ++ e :: r) else return ())
        let f ← call "ModuleFinder" [← newM 0 (V.list (d.addpath ++ e :: r)), .int d.debug, ← newM 1 (V.list d.exclude)]
        argAll f d.domods l.tail; let _ ← meth f "run_script" [l.headD (st "hello.py")]; let _ ← meth f "report"; return f : M V) w s) (b := (.error badShape, s)) (fun q => cons_iff Iff.rfl fun _ r => ?_) Iff.rfl).trans ?_
  · simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, newM_run]
    have go : ∀ s, (On (w.ask "ModuleFinder" [newV s 0 (V.list (d.addpath ++ e :: r)), .int d.debug, newV s 1 (V.list d.exclude)] s) y fun f s => ArgAll f w y d.domods l.tail s fun s => Meth f "run_script" [l.headD (st "hello.py")] w s y fun _ s => Meth f "report" [] w s y fun _ s => y = (.ok f, s)) ↔
        y = Then (call "ModuleFinder" [newV s 0 (V.list (d.addpath ++ e :: r)), .int d.debug, newV s 1 (V.list d.exclude)] [] w s) fun f s => Then (argAll f d.domods l.tail w s) fun _ s => Then (meth f "run_script" [l.headD (st "hello.py")] w s) fun _ s => Then (meth f "report" [] w s) fun _ s => (.ok f, s) :=
      fun s => on_iff fun f _ => argAll_iff fun _ => meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
    exact if_iff (on_iff fun _ _ => Ut.each_iff (f := fun v => do let t ← repA v; let _ ← call "print" [st "   ", .str t]; return ()) (fun _ _ _ _ h => by simp only [bind_run, then_then, pure_run, then_ok]; exact repW_iff fun _ _ => on_iff fun _ _ => h _) fun _ => go _) (go _)
  · cases kdOf p with | lst q => cases q <;> rfl | _ => rfl
/-- test() has no argument. -/
def testM (_ : Unit) : M V := do
  let _ ← call "import" [st "getopt"]
  let a ← cutM (← readP sysV "argv") "slice(1, None, None)" fun _ => List.drop 1
  match ← tryE (call "getopt.getopt" [a, st "dmp:qx:"]) ["GetoptError"] with
  | .inl e => do let _ ← call "print" [excObj e]; return .none
  | .inr v => do
    let (opts, args) ← unpackTwo v; let d ← optAll {} (← iterM opts)
    match kdOf args with | .lst l => testRun d l | _ => raise badShape
def TestAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "getopt")] s) y fun _ s => ReadP (.meth (cs "sys")) "argv" w s y fun a s => Cut a "slice(1, None, None)" (fun _ => List.drop 1) w s y fun a s =>
  Or (w.ask "getopt.getopt" [a, .str (cs "dmp:qx:")] s) ["GetoptError"] y (fun e s => On (w.ask "print" [excObj e] s) y fun _ s => y = (.ok .none, s)) fun v s => UnpackTwo v w s y fun opts args s => Iter opts w s y fun l s =>
    OptAll w y ⟨1, false, [], []⟩ l s fun d s => ListIs args (fun l => TestRun d l w s y) (y = (.error badShape, s))
theorem testM_iff {a w s y} : TestAt a w s y ↔ y = testM a w s := by
  unfold TestAt testM; simp only [bind_run, tryE_run]
  refine on_iff fun _ _ => readP_iff fun _ _ => cut_iff fun _ _ => or_iff (fun _ _ => ?_) fun _ _ => ?_
  · exact on_iff fun _ _ => Iff.rfl
  · refine unpackTwo_iff fun _ args _ => iter_iff fun _ _ => optAll_iff fun d s => (listIs_iff (a := fun l => testRun d l w s) (b := (.error badShape, s)) (fun _ => testRun_iff) Iff.rfl).trans ?_
    dsimp only; cases kdOf args <;> rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
