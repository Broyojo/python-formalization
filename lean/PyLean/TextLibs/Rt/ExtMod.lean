import PyLean.TextLibs.Rt.Frame2
import PyLean.TextLibs.Tb.Suggest

/-! `_find_incompatible_extension_module` (Lib/traceback.py:2064-2090) on names and directories. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Xm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt.Fr (V St Mt lost openT nextT forT_nil)

/-- `importlib.machinery.EXTENSION_SUFFIXES`; whether os.name is nt; the names in `importlib.resources.files(p)` in the order of `iterdir()`, or its exception; the names in the directories of sys.path -/
structure Disk where
  suffixes : List T
  nt : Bool
  files : T → Except PyExc (List T)
  top : Except PyExc (List T)
def rpart (t : T) : T × T := match t.reverse.dropWhile (· != 46) with | _ :: m => (m.reverse, (t.reverse.takeWhile (· != 46)).reverse) | [] => ([], t)
def dirOf : Except PyExc (List T) → Mt V | .ok l => pure (.lst (l.map .str)) | .error e => raise e
def xmCall (w : Disk) (n : String) (a : List V) : Mt V := match n, a with
  | "import importlib.machinery", [] => pure .none
  | "import importlib.resources.readers", [] => pure .none
  | "importlib.machinery.EXTENSION_SUFFIXES", [] => pure (.lst (w.suffixes.map .str))
  | "_[_]", [.lst l, .int i] => match at_ l i with | some v => pure v | none => raise (.indexError "list index out of range")
  | "_.removeprefix(_)", [.str t, .str p] => pure (.str (if p.isPrefixOf t = true then t.drop p.length else t))
  | "_.rpartition(_)", [.str t, .str [46]] => pure (.tup [.str (rpart t).1, .str (if 46 ∈ t then [46] else []), .str (rpart t).2])
  | "importlib.resources.files(_)", [.str p] => dirOf (w.files p)
  | "sys.path", [] => pure (.name "sys.path")
  | "filter(os.path.isdir, _)", [v] => pure v
  | "map(pathlib.Path, _)", [v] => pure v
  | "importlib.resources.readers.MultiplexedPath(*_)", [_] => dirOf w.top
  | "_.iterdir()", [v] => pure v
  | "iter(_)", [.lst l] => openT l
  | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
  | "_.startswith(_)", [.str a, .str b] => pure (.bool (b.isPrefixOf a))
  | "_.endswith(_)", [.str a, .str b] => pure (.bool (b.isSuffixOf a))
  | _, _ => lost
def wX (w : Disk) (c : String → List V → Option (Mt V)) : World St V := { Fr.world fun n a => (c n a).getD (xmCall w n a) with
  attr := fun n o => if n = "name" then pure o else lost
  test := fun n a => match n, a with | "os.name == 'nt'", [] => pure w.nt | _, _ => lost
  triple := fun v => match v with | .tup [a, b, c] => pure (a, b, c) | _ => lost }
abbrev XmFn := Disk → Nat → V → Mt V
def xmReal : XmFn := fun w n => findIncompatible (wX w fun _ _ => none) n
/-- The module name is a package, a dot and a name without a dot, or a name without a dot alone. -/
def Parts (name parent child : T) : Prop := 46 ∉ child ∧ (name = parent ++ 46 :: child ∨ (name = child ∧ parent = []))
/-- The untagged suffix is the last one; on Windows without `_d` in front -/
def Untagged (w : Disk) (u : T) : Prop := ∃ l u0, w.suffixes = l ++ [u0] ∧ ((w.nt = true ∧ u0 = cs "_d" ++ u) ∨ (u = u0 ∧ (w.nt = true → ¬∃ r, u0 = cs "_d" ++ r)))
/-- The file name begins with the module's name and a dot, and ends with the suffix. -/
def Built (child u file : T) : Prop := (∃ a, file = child ++ 46 :: a) ∧ ∃ b, file = b ++ u
/-- None for an empty name or no suffixes. Else, in the directories of the package, or in those of sys.path for a name without a package, the first file that is `Built`, or None; an exception of the package goes out. -/
def FindLaw (f : XmFn) : Prop := ∀ (w : Disk) (n : Nat) (name : T) (s : St),
  ((name = [] ∨ w.suffixes = []) → f w n (.str name) s = (.ok .none, s)) ∧
  ∀ parent child u, name ≠ [] → Parts name parent child → Untagged w u →
    (∀ e, (if parent = [] then w.top else w.files parent) = .error e → f w n (.str name) s = (.error e, s)) ∧
    ∀ l, (if parent = [] then w.top else w.files parent) = .ok l → l.length < n → ∃ s' v, f w n (.str name) s = (.ok v, s') ∧ s'.heap = s.heap ∧
      ((∃ x a b, v = .str x ∧ l = a ++ x :: b ∧ Built child u x ∧ ∀ y ∈ a, ¬Built child u y) ∨ (v = .none ∧ ∀ y ∈ l, ¬Built child u y))
def FindReal : Prop := FindLaw xmReal

theorem bk {α β : Type} {m : Mt α} {f : α → Mt β} {s s' : St} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
theorem drop_all (p : Nat → Bool) : ∀ l : T, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: l, h => by rw [List.dropWhile_cons_of_pos (h x (by simp))]; exact drop_all p l fun y hy => h y (by simp [hy])
theorem rpart_ok {name parent child : T} (h : Parts name parent child) : rpart name = (parent, child) := by
  obtain ⟨hc, rfl | ⟨rfl, rfl⟩⟩ := h
  · have h1 : ∀ x ∈ child.reverse, (x != 46) = true := by intro x hx; simp; rintro rfl; exact hc (by simpa using hx)
    unfold rpart
    rw [show (parent ++ 46 :: child).reverse = child.reverse ++ 46 :: parent.reverse by simp, List.dropWhile_append_of_pos h1, List.takeWhile_append_of_pos h1]
    simp
  · unfold rpart
    rw [drop_all _ _ (by intro x hx; simp; rintro rfl; exact hc (by simpa using hx))]
theorem built_iff (child u x : T) : ((child ++ [46]).isPrefixOf x && u.isSuffixOf x) = true ↔ Built child u x := by
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix]
  constructor
  · rintro ⟨⟨a, h⟩, b, h'⟩; exact ⟨⟨a, by rw [← h]; simp⟩, b, h'.symm⟩
  · rintro ⟨⟨a, h⟩, b, h'⟩; exact ⟨⟨a, by rw [h]; simp⟩, b, h'.symm⟩
theorem pass_run (w : Disk) (child u : T) (k : Nat) : ∀ (l : List T) (n : Nat) (s : St), l.length < n → s.its k = l.map .str →
    ∃ s' v, findIncompatible.findPass (wX w fun _ _ => none) (.str child) (.str u) (.it k) n s = (.ok v, s') ∧ s'.heap = s.heap ∧
      ((∃ x a b, v = V.str x ∧ l = a ++ x :: b ∧ Built child u x ∧ ∀ y ∈ a, ¬Built child u y) ∨ (v = V.none ∧ ∀ y ∈ l, ¬Built child u y))
  | [], n + 1, s, _, h => by
    refine ⟨s, .none, ?_, rfl, .inr ⟨rfl, by simp⟩⟩
    unfold findIncompatible.findPass
    refine (bk (a := none) (s' := s) ?_).trans rfl
    show nextT (.it k) s = _; rw [Fr.nextT_run, h]; rfl
  | x :: l, n + 1, s, hn, h => by
    have nx : (wX w fun _ _ => none).next (.it k) s = (.ok (some (.str x)), pop s k (l.map .str)) := by show nextT (.it k) s = _; rw [Fr.nextT_run, h]; rfl
    have hb := built_iff child u x
    by_cases b : Built child u x
    · refine ⟨pop s k (l.map .str), .str x, ?_, rfl, .inl ⟨x, [], l, rfl, rfl, b, by simp⟩⟩
      have hb := hb.2 b; rw [Bool.and_eq_true] at hb
      unfold findIncompatible.findPass
      refine (bk nx).trans ((bk (a := V.str x) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.str (child ++ [46])) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.bool ((child ++ [46]).isPrefixOf x)) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := (child ++ [46]).isPrefixOf x) (s' := pop s k (l.map .str)) rfl).trans ?_))))
      rw [hb.1]
      rw [if_pos rfl]
      refine (bk (a := V.str x) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.bool (u.isSuffixOf x)) (s' := pop s k (l.map .str)) rfl).trans ?_)
      refine (bk (a := u.isSuffixOf x) (s' := pop s k (l.map .str)) rfl).trans ?_
      rw [hb.2]; rfl
    · obtain ⟨s', v, e, e2, e3⟩ := pass_run w child u k l n (pop s k (l.map .str)) (by simpa using hn) (by simp [pop])
      refine ⟨s', v, ?_, e2, ?_⟩
      · have hb := mt hb.1 b
        unfold findIncompatible.findPass
        refine (bk nx).trans ((bk (a := V.str x) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.str (child ++ [46])) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.bool ((child ++ [46]).isPrefixOf x)) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := (child ++ [46]).isPrefixOf x) (s' := pop s k (l.map .str)) rfl).trans ?_))))
        cases h1 : (child ++ [46]).isPrefixOf x with
        | false => exact (bk (a := false) (s' := pop s k (l.map .str)) rfl).trans e
        | true =>
          have h2 : u.isSuffixOf x = false := by rw [h1, Bool.true_and] at hb; exact Bool.eq_false_iff.2 hb
          rw [if_pos rfl]
          refine (bk (a := V.str x) (s' := pop s k (l.map .str)) rfl).trans ((bk (a := V.bool (u.isSuffixOf x)) (s' := pop s k (l.map .str)) rfl).trans ?_)
          refine (bk (a := u.isSuffixOf x) (s' := pop s k (l.map .str)) rfl).trans ?_
          rw [h2]; exact e
      · rcases e3 with ⟨y, a, c, e3, rfl, e5, e6⟩ | ⟨e3, e4⟩
        · exact .inl ⟨y, x :: a, c, e3, rfl, e5, fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact b; exact e6 z hz⟩
        · exact .inr ⟨e3, fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact b; exact e4 z hz⟩
  | l, 0, _, hn, _ => absurd hn (by omega)
theorem suffix_ok (w : Disk) (u0 u : T) (s : St) (h : (w.nt = true ∧ u0 = cs "_d" ++ u) ∨ (u = u0 ∧ (w.nt = true → ¬∃ r, u0 = cs "_d" ++ r))) :
    (if w.nt = true then (wX w fun _ _ => none).call "_.removeprefix(_)" [.str u0, .str (cs "_d")] else pure (.str u0) : Mt V) s = (.ok (.str u), s) := by
  rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
  · rw [if_pos h]; show (Except.ok (V.str (if (cs "_d").isPrefixOf (cs "_d" ++ u) = true then (cs "_d" ++ u).drop (cs "_d").length else _)), s) = _
    rw [if_pos (List.isPrefixOf_iff_prefix.2 ⟨u, rfl⟩), List.drop_left]
  · split
    · next hn =>
      show (Except.ok (V.str (if (cs "_d").isPrefixOf u = true then u.drop (cs "_d").length else u)), s) = _
      rw [if_neg]; intro h1; obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h1; exact h hn ⟨r, hr.symm⟩
    · rfl
theorem last_at {α : Type} (l : List α) (x : α) : at_ (l ++ [x]) (-1) = some x := by
  unfold at_; rw [if_neg (by decide), if_pos (by simp; omega)]
  have : (((l ++ [x]).length : Int) + -1).toNat = l.length := by simp; omega
  rw [this]; simp
theorem findReal_proven : FindReal := by
  intro w n name s
  refine ⟨fun h => ?_, fun parent child u hne hp hu => ?_⟩
  · unfold xmReal findIncompatible
    refine (bk (a := V.none) (s' := s) rfl).trans ((bk (a := V.none) (s' := s) rfl).trans ?_)
    by_cases hn : name = []
    · subst hn; rfl
    · have hs := h.resolve_left hn
      cases name with
      | nil => exact absurd rfl hn
      | cons c t =>
        refine (bk (a := true) (s' := s) rfl).trans ?_
        rw [if_pos rfl]
        refine (bk (a := V.lst (w.suffixes.map .str)) (s' := s) rfl).trans ((bk (a := !(w.suffixes.map V.str).isEmpty) (s' := s) rfl).trans ?_)
        rw [hs]; rfl
  · obtain ⟨sl, u0, hs, hu⟩ := hu
    have start : ∀ k : V → Mt V, ((do
        let tr ← if parent ≠ [] then dirOf (w.files parent) else dirOf w.top
        k tr : Mt V) s) = (match (if parent = [] then w.top else w.files parent) with | .ok l => k (.lst (l.map .str)) s | .error e => (.error e, s)) := by
      intro k
      by_cases h : parent = []
      · rw [if_neg (by simpa using h), if_pos h, bind_run]; cases w.top <;> rfl
      · rw [if_pos h, if_neg h, bind_run]; cases w.files parent <;> rfl
    have body : xmReal w n (.str name) s = (do
        let tr ← if parent ≠ [] then dirOf (w.files parent) else dirOf w.top
        let it ← (wX w fun _ _ => none).call "iter(_)" [tr]
        findIncompatible.findPass (wX w fun _ _ => none) (.str child) (.str u) it n : Mt V) s := by
      unfold xmReal findIncompatible
      refine (bk (a := V.none) (s' := s) rfl).trans ((bk (a := V.none) (s' := s) rfl).trans ?_)
      cases name with
      | nil => exact absurd rfl hne
      | cons c t =>
        refine (bk (a := true) (s' := s) rfl).trans ?_
        rw [if_pos rfl]
        refine (bk (a := V.lst (w.suffixes.map .str)) (s' := s) rfl).trans ((bk (a := !(w.suffixes.map V.str).isEmpty) (s' := s) rfl).trans ?_)
        rw [show (!(w.suffixes.map V.str).isEmpty) = true by rw [hs]; simp]
        dsimp only
        rw [if_neg (by simp)]
        refine (bk (a := V.lst (w.suffixes.map .str)) (s' := s) rfl).trans ?_
        refine (bk (a := V.str u0) (s' := s) ?_).trans ?_
        · show (match at_ (w.suffixes.map V.str) (-1) with | some v => pure v | none => raise (.indexError "list index out of range") : Mt V) s = _
          rw [hs, List.map_append, show [u0].map V.str = [V.str u0] from rfl, last_at]; rfl
        refine (bk (a := w.nt) (s' := s) rfl).trans ?_
        have sfx := suffix_ok w u0 u s hu
        by_cases hw : w.nt = true
        · rw [if_pos hw] at sfx ⊢
          refine (bk sfx).trans ?_
          refine (bk (a := V.tup [V.str parent, V.str (if 46 ∈ c :: t then [46] else []), V.str child]) (s' := s) ?_).trans ?_
          · show (Except.ok (V.tup [V.str (rpart (c :: t)).1, _, V.str (rpart (c :: t)).2]), s) = _; rw [rpart_ok hp]
          refine (bk (a := (V.str parent, V.str (if 46 ∈ c :: t then [46] else []), V.str child)) (s' := s) rfl).trans ?_
          cases parent with
          | nil => rfl
          | cons a b => rfl
        · rw [if_neg hw] at sfx ⊢
          have : u0 = u := by injection (congrArg Prod.fst sfx) with h; injection h
          subst this
          refine (bk (a := V.str u0) (s' := s) rfl).trans ?_
          refine (bk (a := V.tup [V.str parent, V.str (if 46 ∈ c :: t then [46] else []), V.str child]) (s' := s) ?_).trans ?_
          · show (Except.ok (V.tup [V.str (rpart (c :: t)).1, _, V.str (rpart (c :: t)).2]), s) = _; rw [rpart_ok hp]
          refine (bk (a := (V.str parent, V.str (if 46 ∈ c :: t then [46] else []), V.str child)) (s' := s) rfl).trans ?_
          cases parent with
          | nil => rfl
          | cons a b => rfl
    rw [body, start]
    refine ⟨fun e he => by rw [he], fun l hl hn => ?_⟩
    rw [hl]; dsimp only
    obtain ⟨s', v, e1, e2, e3⟩ := pass_run w child u s.top l n (begun s (l.map .str)) hn (by simp [begun])
    exact ⟨s', v, (bk (Fr.openT_run _ s)).trans e1, e2, e3⟩

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def got (r : Out PyExc St V) : Option T := match r.1 with | .ok (.str t) => some t | _ => none
def dk (l : List String) : Disk := ⟨[".abi3.so", ".so"].map cs, false, fun p => if p = cs "p.q" then .ok (l.map cs) else .ok [], .ok (l.map cs)⟩
def s0 : St := stOf []
theorem find_at {f : XmFn} (h : FindLaw f) (l : List String) (name parent child file : String) (a : Nat) (h1 : cs name ≠ []) (h2 : Parts (cs name) (cs parent) (cs child)) (h3 : (if cs parent = [] then (dk l).top else (dk l).files (cs parent)).toOption = some (l.map cs)) (hl : l.length < 9)
    (hf : (l.map cs).find? (fun x => (cs child ++ [46]).isPrefixOf x && (cs ".so").isSuffixOf x) = some (cs file)) : got (f (dk l) 9 (.str (cs name)) s0) = some (cs file) := by
  have h4 : (if cs parent = [] then (dk l).top else (dk l).files (cs parent)) = .ok (l.map cs) := by
    cases h : (if cs parent = [] then (dk l).top else (dk l).files (cs parent)) with
    | ok x => rw [h] at h3; simp [Except.toOption] at h3; rw [h3]
    | error e => rw [h] at h3; cases h3
  obtain ⟨s', v, e, _, h5⟩ := ((h (dk l) 9 (cs name) s0).2 _ _ (cs ".so") h1 h2 ⟨[cs ".abi3.so"], cs ".so", rfl, .inr ⟨rfl, by intro h; cases h⟩⟩).2 _ h4 (by simpa using hl)
  rw [e]
  have h6 := List.find?_eq_some_iff_append.1 hf
  obtain ⟨p, a1, b1, e6, h7⟩ := h6
  rcases h5 with ⟨x, a, b, rfl, h8, h9, h10⟩ | ⟨_, h8⟩
  · have : (l.map cs).find? (fun x => (cs child ++ [46]).isPrefixOf x && (cs ".so").isSuffixOf x) = some x := List.find?_eq_some_iff_append.2 ⟨(built_iff _ _ _).2 h9, a, b, h8, fun y hy => by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 (mt (built_iff _ _ _).1 (h10 y hy))⟩
    rw [hf] at this; cases this; rfl
  · exact absurd ((built_iff _ _ _).1 p) (h8 _ (by rw [e6]; simp))
def bad (c : String → List V → Option (Mt V)) : XmFn := fun w n => findIncompatible (wX w c) n
/-- The name without its dot (`ab.so` for `a`); any suffix; the package up to the first dot; the last file instead of the first; the suffix without a look at the whole end -/
theorem find_wrong :
    ¬FindLaw (bad fun n a => match n, a with | "_.startswith(_)", [.str a, .str b] => some (pure (.bool (b.dropLast.isPrefixOf a))) | _, _ => none) ∧
    ¬FindLaw (bad fun n a => match n, a with | "_.endswith(_)", _ => some (pure (.bool true)) | _, _ => none) ∧
    ¬FindLaw (bad fun n a => match n, a with | "_.rpartition(_)", [.str t, _] => some (pure (Fr.partT t 46)) | _, _ => none) ∧
    ¬FindLaw (bad fun n a => match n, a with | "_.iterdir()", [.lst l] => some (pure (.lst l.reverse)) | _, _ => none) ∧
    ¬FindLaw (bad fun n a => match n, a with | "_[_]", [.lst l, _] => some (pure (l.head?.getD .none)) | _, _ => none) :=
  ⟨fun h => no (find_at h ["ab.so", "a.x.so"] "a" "" "a" "a.x.so" 0 (by decide) ⟨by decide, .inr ⟨rfl, rfl⟩⟩ rfl (by decide) (by decide +kernel)),
   fun h => no (find_at h ["a.py", "a.x.so"] "a" "" "a" "a.x.so" 0 (by decide) ⟨by decide, .inr ⟨rfl, rfl⟩⟩ rfl (by decide) (by decide +kernel)),
   fun h => no (find_at h ["a.so"] "p.q.a" "p.q" "a" "a.so" 0 (by decide) ⟨by decide, .inl (by decide)⟩ rfl (by decide) (by decide +kernel)),
   fun h => no (find_at h ["a.x.so", "a.y.so"] "a" "" "a" "a.x.so" 0 (by decide) ⟨by decide, .inr ⟨rfl, rfl⟩⟩ rfl (by decide) (by decide +kernel)),
   fun h => no (find_at h ["a.so"] "a" "" "a" "a.so" 0 (by decide) ⟨by decide, .inr ⟨rfl, rfl⟩⟩ rfl (by decide) (by decide +kernel))⟩
end PyLean.TextLibs.Rt.Xm
