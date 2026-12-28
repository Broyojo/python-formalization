import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.ValMod.Stamps
import PyLean.CoreLibs.SubprocMod.Flags

/-! _use_posix_spawn of subprocess on an actual platform and text of the libc version -/

namespace PyLean.CoreLibs.ValMod.Psx
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open PyLean.TextLibs.Url (splitOn joinWith)

/-- What the function asks: does `os` have posix_spawn, the variable _PYTHON_SUBPROCESS_USE_POSIX_SPAWN, sys.platform, and what os.confstr gives or raises -/
structure Cfg where
  has : Bool
  env : Option T
  plat : T
  conf : Except V V
/-- `t.split(maxsplit=1)` -/
def split1 (t : T) : List T :=
  let u := lstrip t
  let w := u.takeWhile fun c => !isSpace c
  let r := lstrip (u.dropWhile fun c => !isSpace c)
  if w = [] then [] else if r = [] then [w] else [w, r]
/-- `a >= b` for tuples of ints -/
def geT : List V → List V → Bool
  | _, [] => true
  | [], _ :: _ => false
  | .int a :: l, .int b :: m => if a = b then geT l m else decide (b < a)
  | _, _ => false
def Wps (c : Cfg) : World Unit V := { (vW (fun _ _ => none) cmps : World Unit V) with
  call := fun n a => match n, a with
    | "os.environ.get(_)", [.str _] => pure (match c.env with | some t => .str t | none => .none)
    | "int(_)", [.str t] => (match HttpMod.intOfStr t with | some i => pure (.int i) | none => raise (.exc "ValueError" []))
    | "sys.platform", [] => pure (.str c.plat)
    | "os.confstr(_)", [.str _] => (match c.conf with | .ok v => pure v | .error e => raise e)
    | "_.split(maxsplit=_)", [.str t, .int 1] => pure (.lst ((split1 t).map .str))
    | "_.split(maxsplit=_)", [.none, .int 1] => raise (bad "AttributeError" "'NoneType' object has no attribute 'split'")
    | "_[_]", [.lst l, .int i] => itemV (.lst l) i
    | "_.split(_)", [.str t, .str [46]] => pure (.lst ((splitOn [46] t).map .str))
    | _, _ => unmodelled
  test := fun n a => match n, a with
    | "hasattr(_, 'posix_spawn')", [.name "os"] => pure c.has
    | "_ >= _", [.tup a, .tup b] => pure (geT a b)
    | n, a => match cmps n a with | some b => pure b | none => unmodelled }
def spawnF (c : Cfg) : Except V V := (runG (usePosixSpawn (gW (Wps c)) ((match c.conf with | .ok (.str t) => t.length | _ => 0) + 2) ()) ()).1

/-- `t` is the word `w`, white space, and `r`, which begins with another character; white space before `w` is allowed. -/
def Two (t w r : T) : Prop := ∃ a b, t = a ++ w ++ b ++ r ∧ a.all isSpace = true ∧ w ≠ [] ∧ w.all (fun c => !isSpace c) = true ∧ b ≠ [] ∧ b.all isSpace = true ∧ ∃ x y, r = x :: y ∧ isSpace x = false
/-- A decimal number, short enough for int() -/
def Dec (x : T) : Prop := x ≠ [] ∧ (∀ c ∈ x, digit c = true) ∧ x.length ≤ 4300
def SpawnLaw (f : Cfg → Except V V) : Prop := ∀ c,
  (c.has = false → f c = .ok (.bool false)) ∧
  (c.has = true →
    (c.env = some (cs "1") → f c = .ok (.bool true)) ∧ (c.env = some (cs "0") → f c = .ok (.bool false)) ∧
    (c.env ≠ some (cs "0") → c.env ≠ some (cs "1") →
      (c.plat = cs "darwin" ∨ c.plat = cs "sunos5" → f c = .ok (.bool true)) ∧
      (c.plat ≠ cs "darwin" → c.plat ≠ cs "sunos5" →
        (∀ e, c.conf = .error e → f c = if isExcV "AttributeError" e || isExcV "ValueError" e || isExcV "OSError" e then .ok (.bool false) else .error e) ∧
        (c.conf = .ok .none → f c = .ok (.bool false)) ∧
        (∀ t, c.conf = .ok (.str t) → (∃ b, f c = .ok (.bool b)) ∧
          (f c = .ok (.bool true) → c.plat = cs "linux" ∧ ∃ r, Two t (cs "glibc") r ∧ ∀ x, Field 46 x r → HttpMod.intOfStr x ≠ none) ∧
          (∀ x l, c.plat = cs "linux" → Two t (cs "glibc") (joinWith [46] (x :: l)) → (∀ y ∈ x :: l, Dec y) →
            (f c = .ok (.bool true) ↔ 2 < numOf x ∨ numOf x = 2 ∧ ∃ y m, l = y :: m ∧ 24 ≤ numOf y))))))

/-- The body from the text on -/
def good (plat t : T) : Bool := match split1 t with
  | [w, r] => let l := (splitOn [46] r).map HttpMod.intOfStr
    l.all Option.isSome && plat == cs "linux" && w == cs "glibc" && geT (l.map fun o => .int (o.getD 0)) [.int 2, .int 24]
  | _ => false
def intB {U : Type} (W : World U V) (l : List V) (x : V) : M U V (List V) := do
  let i ← W.call "int(_)" [x]
  return (l ++ [i])
theorem ints_run (c : Cfg) : ∀ (l : List T) (b : List V) (s : Unit), listF (intB (Wps c)) (l.map .str) b s = if (l.map HttpMod.intOfStr).all Option.isSome = true then (.ok (b ++ (l.map HttpMod.intOfStr).map fun o => .int (o.getD 0)), s) else (.error (.exc "ValueError" []), s)
  | [], b, s => by simp [listF_nil, pure_run]
  | x :: l, b, s => by
    have a1 : ∀ s, (Wps c).call "int(_)" [.str x] s = (match HttpMod.intOfStr x with | some i => pure (.int i) | none => raise (.exc "ValueError" []) : M Unit V V) s := fun _ => rfl
    rw [List.map_cons, listF_cons]
    unfold intB
    rw [bind_run, a1]
    cases h : HttpMod.intOfStr x with
    | none => simp [raise_run, h]
    | some i =>
      dsimp only [pure_run]
      have := ints_run c l (b ++ [.int i]) s
      unfold intB at this
      rw [this]; simp [h]
theorem fields_len (d : Nat) : ∀ t : T, (fields d t).length ≤ t.length + 1
  | [] => by simp [fields]
  | c :: t => by
    have := fields_len d t
    unfold fields; split
    · simp; omega
    · cases h : fields d t with
      | nil => simp [TextLibs.Url.consHead]
      | cons a l => rw [h] at this; simp [TextLibs.Url.consHead] at this ⊢; omega
theorem dw_len (p : Nat → Bool) (t : T) : (t.dropWhile p).length ≤ t.length := (List.dropWhile_sublist p).length_le
theorem split1_len (t w r : T) (h : split1 t = [w, r]) : r.length ≤ t.length := by
  unfold split1 at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with _ h; injection h with h _
      rw [← h]; unfold lstrip
      exact Nat.le_trans (dw_len _ _) (Nat.le_trans (dw_len _ _) (dw_len _ _))
def verr : V := .exc "ValueError" []
theorem good_run (c : Cfg) (t : T) (h : c.conf = .ok (.str t)) : ∃ s, goodLibc (gW (Wps c)) (t.length + 2) () ⟨(), []⟩ = (.ok (good c.plat t), s) ∨ goodLibc (gW (Wps c)) (t.length + 2) () ⟨(), []⟩ = (.error verr, s) ∧ good c.plat t = false := by
  have a1 : ∀ s, (gW (Wps c)).call "os.confstr(_)" [(gW (Wps c)).s "CS_GNU_LIBC_VERSION"] s = (.ok (.str t), s) := fun s => by
    show up (match c.conf with | .ok v => pure v | .error e => raise e : M Unit V V) s = _
    rw [h]; rfl
  have a2 : ∀ s, (gW (Wps c)).call "_.split(maxsplit=_)" [.str t, (gW (Wps c)).int 1] s = (.ok (.lst ((split1 t).map .str)), s) := fun _ => rfl
  have a3 : ∀ l s, (gW (Wps c)).num "len(_)" [.lst l] s = (.ok (l.length : Int), s) := fun _ _ => rfl
  have a4 : ∀ s, (raise ((gW (Wps c)).exc "ValueError" []) : M (G Unit) V Bool) s = (.error verr, s) := fun _ => rfl
  unfold goodLibc
  rw [bind_run, a1]; dsimp only
  rw [bind_run, a2]; dsimp only
  rw [bind_run, a3]; dsimp only
  match hs : split1 t with
  | [] => rw [if_pos (by simp), a4]; exact ⟨_, .inr ⟨rfl, by unfold good; rw [hs]⟩⟩
  | [w] => rw [if_pos (by simp), a4]; exact ⟨_, .inr ⟨rfl, by unfold good; rw [hs]⟩⟩
  | w :: r :: x :: l => rw [if_pos (by simp; omega), a4]; exact ⟨_, .inr ⟨rfl, by unfold good; rw [hs]⟩⟩
  | [w, r] =>
    rw [if_neg (by simp)]
    have b1 : ∀ s, (gW (Wps c)).call "_[_]" [.lst ([w, r].map .str), (gW (Wps c)).int 0] s = (.ok (.str w), s) := fun _ => rfl
    have b2 : ∀ s, (gW (Wps c)).call "_[_]" [.lst ([w, r].map .str), (gW (Wps c)).int 1] s = (.ok (.str r), s) := fun _ => rfl
    have b3 : ∀ s, (gW (Wps c)).call "_.split(_)" [.str r, (gW (Wps c)).s "."] s = (.ok (.lst ((splitOn [46] r).map .str)), s) := fun _ => rfl
    have b4 : ∀ s, (gW (Wps c)).call "sys.platform" [] s = (.ok (.str c.plat), s) := fun _ => rfl
    have b5 : ∀ (x : T) (y : String) s, (gW (Wps c)).test "_ == _" [.str x, (gW (Wps c)).s y] s = (.ok (x == cs y), s) := fun _ _ _ => rfl
    have b6 : ∀ l s, (gW (Wps c)).test "_ >= _" [(gW (Wps c)).tup l, (gW (Wps c)).tup [(gW (Wps c)).int 2, (gW (Wps c)).int 24]] s = (.ok (geT l [.int 2, .int 24]), s) := fun _ _ => rfl
    have hn : ((splitOn [46] r).map V.str).length < t.length + 2 := by
      have := fields_len 46 r; have := split1_len t w r hs
      rw [List.length_map, fields_eq]; omega
    obtain ⟨s2, h2⟩ := sim_over (Wps c) (t.length + 2) (.lst ((splitOn [46] r).map .str)) _ rfl hn ([] : List V) (body := intB (gW (Wps c))) (body' := intB (Wps c)) (fun b x _ => by unfold intB; sim) () []
    rw [ints_run] at h2
    rw [bind_run, b1]; dsimp only
    rw [bind_run, b2]; dsimp only
    rw [bind_run, b3]; dsimp only
    rw [bind_run, show (over (gW (Wps c)) (t.length + 2) (.lst ((splitOn [46] r).map .str)) [] fun l x => do let i ← (gW (Wps c)).call "int(_)" [x]; return (l ++ [i])) ⟨(), []⟩ = _ from h2]
    unfold good; rw [hs]; dsimp only
    by_cases h3 : ((splitOn [46] r).map HttpMod.intOfStr).all Option.isSome = true
    · rw [if_pos h3]; dsimp only
      rw [bind_run, b4]; dsimp only
      rw [bind_run, b5]; dsimp only
      rw [h3, Bool.true_and]
      cases h4 : (c.plat == cs "linux")
      · rw [if_pos rfl]; exact ⟨_, .inl (by simp [pure_run]; rfl)⟩
      · rw [if_neg (by simp), bind_run, b5]; dsimp only
        cases h5 : (w == cs "glibc")
        · rw [if_pos rfl]; exact ⟨_, .inl (by simp [pure_run]; rfl)⟩
        · rw [if_neg (by simp), List.nil_append, b6]; exact ⟨_, .inl (by simp; rfl)⟩
    · rw [if_neg h3]; exact ⟨_, .inr ⟨rfl, by simp [Bool.not_eq_true _ ▸ h3]⟩⟩
theorem conf_err (c : Cfg) (n : Nat) (e : V) (h : c.conf = .error e ∨ c.conf = .ok .none ∧ e = bad "AttributeError" "'NoneType' object has no attribute 'split'") : ∃ s, goodLibc (gW (Wps c)) n () ⟨(), []⟩ = (.error e, s) := by
  unfold goodLibc
  rcases h with h | ⟨h, rfl⟩
  · have a1 : ∀ s, (gW (Wps c)).call "os.confstr(_)" [(gW (Wps c)).s "CS_GNU_LIBC_VERSION"] s = (.error e, s) := fun s => by
      show up (match c.conf with | .ok v => pure v | .error e => raise e : M Unit V V) s = _
      rw [h]; rfl
    rw [bind_run, a1]; exact ⟨_, rfl⟩
  · have a1 : ∀ s, (gW (Wps c)).call "os.confstr(_)" [(gW (Wps c)).s "CS_GNU_LIBC_VERSION"] s = (.ok .none, s) := fun s => by
      show up (match c.conf with | .ok v => pure v | .error e => raise e : M Unit V V) s = _
      rw [h]; rfl
    rw [bind_run, a1]; exact ⟨_, rfl⟩
/-- The three classes are caught. -/
def okR : Except V Bool → Except V V
  | .ok b => .ok (.bool b)
  | .error e => if isExcV "AttributeError" e || isExcV "ValueError" e || isExcV "OSError" e then .ok (.bool false) else .error e
theorem okR_err (e : V) : okR (.error e) = if (isExcV "AttributeError" e || isExcV "ValueError" e || isExcV "OSError" e) = true then .ok (.bool false) else .error e := rfl
theorem tryX_err {U α : Type} (m : M U V α) (g : V → Option (M U V α)) (s0 : U) (e : V) (s : U) (h : m s0 = (.error e, s)) : tryX m g s0 = match g e with | some k => k s | none => (.error e, s) := by
  unfold Cli.tryX; rw [h]; dsimp only; cases g e <;> rfl
/-- The part before the text -/
theorem spawn_run (c : Cfg) (n : Nat) (r : Except V Bool) (s : G Unit) (h : goodLibc (gW (Wps c)) n () ⟨(), []⟩ = (r, s)) :
    (runG (usePosixSpawn (gW (Wps c)) n ()) ()).1 = if c.has = false then .ok (.bool false) else if c.env = some (cs "0") then .ok (.bool false) else if c.env = some (cs "1") then .ok (.bool true) else if c.plat = cs "darwin" ∨ c.plat = cs "sunos5" then .ok (.bool true)
      else okR r := by
  have a1 : ∀ s, (gW (Wps c)).test "hasattr(_, 'posix_spawn')" [(gW (Wps c)).glob "os"] s = (.ok c.has, s) := fun _ => rfl
  have a2 : ∀ s, (gW (Wps c)).call "os.environ.get(_)" [(gW (Wps c)).s "_PYTHON_SUBPROCESS_USE_POSIX_SPAWN"] s = (.ok (match c.env with | some t => .str t | none => .none), s) := fun _ => rfl
  have a3 : ∀ (x : T) (y : String) s, (gW (Wps c)).test "_ == _" [.str x, (gW (Wps c)).s y] s = (.ok (x == cs y), s) := fun _ _ _ => rfl
  have a4 : ∀ (y : String) s, (gW (Wps c)).test "_ == _" [.none, (gW (Wps c)).s y] s = (.ok false, s) := fun _ _ => rfl
  have a5 : ∀ s, (gW (Wps c)).call "sys.platform" [] s = (.ok (.str c.plat), s) := fun _ => rfl
  have key : (do
      let p ← (gW (Wps c)).call "sys.platform" []
      let b ← oneOf2 (gW (Wps c)) p ("darwin") ("sunos5")
      if b = true then do
        return ((gW (Wps c)).bool true)
      else do
        let r ← (tryX (do goodLibc (gW (Wps c)) n ()) (onAny (gW (Wps c)) ["AttributeError", "ValueError", "OSError"] fun _ => do return false))
        return ((gW (Wps c)).bool r) : M (G Unit) V V) ⟨(), []⟩ = ((if c.plat = cs "darwin" ∨ c.plat = cs "sunos5" then .ok (.bool true)
      else okR r : Except V V), if c.plat = cs "darwin" ∨ c.plat = cs "sunos5" then ⟨(), []⟩ else s) := by
    unfold oneOf2
    rw [bind_run, a5]; dsimp only
    rw [bind_run, bind_run, a3]; dsimp only
    by_cases h1 : c.plat = cs "darwin"
    · rw [if_pos (by simpa using h1), if_pos (.inl h1), if_pos (.inl h1)]; rfl
    · rw [if_neg (by simpa using h1), a3]; dsimp only
      by_cases h2 : c.plat = cs "sunos5"
      · rw [if_pos (by simpa using h2), if_pos (.inr h2), if_pos (.inr h2)]; rfl
      · rw [if_neg (by simpa using h2), if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2])]
        rw [bind_run]
        cases r with
        | ok b => unfold Cli.tryX; rw [h]; rfl
        | error e =>
          have ho : onAny (gW (Wps c)) ["AttributeError", "ValueError", "OSError"] (fun _ => (do return false : M (G Unit) V Bool)) e = if (isExcV "AttributeError" e || isExcV "ValueError" e || isExcV "OSError" e) = true then some (do return false) else none := by
            show (if (isExcV "AttributeError" e || (isExcV "ValueError" e || (isExcV "OSError" e || false))) = true then _ else _) = _
            rw [Bool.or_false, Bool.or_assoc]
          rw [tryX_err _ _ _ e s h, ho]
          rw [okR_err]
          generalize (isExcV "AttributeError" e || isExcV "ValueError" e || isExcV "OSError" e) = q
          cases q <;> rfl
  unfold runG usePosixSpawn
  rw [bind_run, a1]; dsimp only
  cases hh : c.has with
  | false => rfl
  | true =>
    rw [if_neg (by simp), if_neg (by simp), bind_run, a2]; dsimp only
    cases he : c.env with
    | none =>
      rw [if_neg (by simp), if_neg (by simp)]
      unfold oneOf2 at key ⊢
      rw [bind_run, bind_run, a4]; dsimp only
      rw [if_neg (by simp), a4]; dsimp only
      rw [if_neg (by simp), key]
    | some x =>
      by_cases h0 : x = cs "0"
      · subst h0; rw [if_pos rfl]; rfl
      · by_cases h1 : x = cs "1"
        · subst h1; rw [if_neg (by decide +kernel), if_pos rfl]; rfl
        · rw [if_neg (by simpa using h0), if_neg (by simpa using h1)]
          unfold oneOf2 at key ⊢
          rw [bind_run, bind_run, a3]; dsimp only
          rw [if_neg (by simpa using h0), a3]; dsimp only
          rw [if_neg (by simpa using h1), key]

/-! ### The law -/
theorem all_tw (p : Nat → Bool) (t : T) : (t.takeWhile p).all p = true := List.all_takeWhile
theorem dw_all (p : Nat → Bool) (a r : T) (h : a.all p = true) : (a ++ r).dropWhile p = r.dropWhile p ∧ (a ++ r).takeWhile p = a ++ r.takeWhile p := by
  have := List.all_eq_true.1 h
  exact ⟨List.dropWhile_append_of_pos this, List.takeWhile_append_of_pos this⟩
theorem dw_head (p : Nat → Bool) : ∀ t : T, t.dropWhile p ≠ [] → ∃ x y, t.dropWhile p = x :: y ∧ p x = false
  | [], h => absurd rfl h
  | c :: t, h => by
    by_cases hc : p c = true
    · rw [List.dropWhile_cons_of_pos hc] at h ⊢; exact dw_head p t h
    · rw [List.dropWhile_cons_of_neg hc]; exact ⟨c, t, rfl, by simpa using hc⟩
theorem split1_iff (t w r : T) : split1 t = [w, r] ↔ Two t w r := by
  constructor
  · intro h
    unfold split1 lstrip at h; dsimp only at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        injection h with h3 h; injection h with h4 _
        have e1 := List.takeWhile_append_dropWhile (p := isSpace) (l := t)
        generalize ht : t.dropWhile isSpace = u at *
        have e2 := List.takeWhile_append_dropWhile (p := fun c => !isSpace c) (l := u)
        generalize hu : u.dropWhile (fun c => !isSpace c) = v at *
        have e3 := List.takeWhile_append_dropWhile (p := isSpace) (l := v)
        obtain ⟨x, y, h5, h6⟩ := dw_head isSpace v h2
        refine ⟨t.takeWhile isSpace, v.takeWhile isSpace, ?_, all_tw _ _, by rw [← h3]; exact h1, by rw [← h3]; exact all_tw _ _, ?_, all_tw _ _, x, y, by rw [← h4]; exact h5, h6⟩
        · rw [← h3, ← h4]; conv => lhs; rw [← e1, ← e2, ← e3]
          simp [List.append_assoc]
        · intro h7
          have hv : v ≠ [] := by intro h8; rw [h8] at h2; exact h2 rfl
          obtain ⟨x', y', h9, h10⟩ := dw_head (fun c => !isSpace c) u (by rw [hu]; exact hv)
          rw [hu] at h9; rw [h9, List.takeWhile_cons_of_pos (by simpa using h10)] at h7; cases h7
  · rintro ⟨a, b, rfl, ha, hw, hw2, hb, hb2, x, y, rfl, hx⟩
    cases w with
    | nil => exact absurd rfl hw
    | cons w0 w =>
      cases b with
      | nil => exact absurd rfl hb
      | cons b0 b =>
        have hw0 : isSpace w0 = false := by simpa using (List.all_eq_true.1 hw2) w0 (by simp)
        have hb0 : isSpace b0 = true := (List.all_eq_true.1 hb2) b0 (by simp)
        have e1 : lstrip (a ++ w0 :: w ++ b0 :: b ++ x :: y) = (w0 :: w) ++ (b0 :: (b ++ x :: y)) := by
          unfold lstrip
          rw [show a ++ w0 :: w ++ b0 :: b ++ x :: y = a ++ (w0 :: (w ++ b0 :: (b ++ x :: y))) by simp, (dw_all _ a _ ha).1, List.dropWhile_cons_of_neg (by simp [hw0])]; rfl
        unfold split1; dsimp only
        rw [e1, (dw_all _ (w0 :: w) _ hw2).1, (dw_all _ (w0 :: w) _ hw2).2, List.takeWhile_cons_of_neg (by simp [hb0]), List.dropWhile_cons_of_neg (by simp [hb0]), List.append_nil]
        have e2 : lstrip (b0 :: (b ++ x :: y)) = x :: y := by
          unfold lstrip
          rw [show b0 :: (b ++ x :: y) = (b0 :: b) ++ (x :: y) from rfl, (dw_all _ (b0 :: b) _ hb2).1, List.dropWhile_cons_of_neg (by simp [hx])]
        rw [e2, if_neg (by simp), if_neg (by simp)]
theorem good_dec (x : T) (l : List T) (t : T) (h : Two t (cs "glibc") (joinWith [46] (x :: l))) (hd : ∀ y ∈ x :: l, Dec y) : good (cs "linux") t = true ↔ 2 < numOf x ∨ numOf x = 2 ∧ ∃ y m, l = y :: m ∧ 24 ≤ numOf y := by
  have h1 : splitOn [46] (joinWith [46] (x :: l)) = x :: l := (TextLibs.Url.splitOn_iff 46 _ _).2 ⟨by simp, rfl, fun y hy h2 => by
    have := (hd y hy).2.1 46 h2; revert this; decide⟩
  have h2 : (x :: l).map HttpMod.intOfStr = (x :: l).map fun y => some ((numOf y : Nat) : Int) := List.map_congr_left fun y hy => int_digits y (hd y hy).2.1 (hd y hy).1 (hd y hy).2.2
  unfold good
  rw [(split1_iff _ _ _).2 h]; dsimp only
  rw [h1, h2, List.map_map]
  have h3 : ((x :: l).map fun y => some ((numOf y : Nat) : Int)).all Option.isSome = true := by simp
  rw [h3]
  simp only [beq_self_eq_true, Bool.true_and, List.map_cons, Function.comp, Option.getD_some, geT]
  by_cases e : numOf x = 2
  · rw [if_pos (by omega)]
    cases l with
    | nil => simp [geT, e]
    | cons y l =>
      simp only [List.map_cons, geT, Function.comp, Option.getD_some]
      by_cases e2 : numOf y = 24
      · rw [if_pos (by omega)]; simp [e, e2]
      · rw [if_neg (by omega)]; simp [e]; omega
  · rw [if_neg (by omega)]; simp [e]; omega
theorem spawnLaw_proven : SpawnLaw spawnF := by
  intro c
  have key : ∀ r s, goodLibc (gW (Wps c)) ((match c.conf with | .ok (.str t) => t.length | _ => 0) + 2) () ⟨(), []⟩ = (r, s) → spawnF c = _ := fun r s h => spawn_run c _ r s h
  have ex : ∃ r s, goodLibc (gW (Wps c)) ((match c.conf with | .ok (.str t) => t.length | _ => 0) + 2) () ⟨(), []⟩ = (r, s) := ⟨_, _, rfl⟩
  obtain ⟨r, s, h⟩ := ex
  have k := key r s h
  refine ⟨fun h1 => by rw [k, if_pos h1], fun h1 => ?_⟩
  rw [if_neg (by simp [h1])] at k
  refine ⟨fun h2 => by rw [k, h2, if_neg (by decide +kernel), if_pos rfl], fun h2 => by rw [k, if_pos h2], fun h2 h3 => ?_⟩
  rw [if_neg h2, if_neg h3] at k
  refine ⟨fun h4 => by rw [k, if_pos h4], fun h4 h5 => ?_⟩
  rw [if_neg (by simp [h4, h5])] at k
  refine ⟨fun e he => ?_, fun he => ?_, fun t ht => ?_⟩
  · obtain ⟨s', h6⟩ := conf_err c ((match c.conf with | .ok (.str t) => t.length | _ => 0) + 2) e (.inl he)
    rw [h6] at h; injection h with h _; rw [k, ← h]; rfl
  · obtain ⟨s', h6⟩ := conf_err c ((match c.conf with | .ok (.str t) => t.length | _ => 0) + 2) _ (.inr ⟨he, rfl⟩)
    rw [h6] at h; injection h with h _; rw [k, ← h]; rfl
  · have hg : spawnF c = .ok (.bool (good c.plat t)) := by
      obtain ⟨s', h6⟩ := good_run c t ht
      rw [ht] at h; dsimp only at h
      rcases h6 with h6 | ⟨h6, h7⟩
      · rw [h6] at h; injection h with h _; rw [k, ← h]; rfl
      · rw [h6] at h; injection h with h _; rw [k, ← h, h7]; rfl
    refine ⟨⟨_, hg⟩, fun h6 => ?_, fun x l hp hT hd => ?_⟩
    · rw [hg] at h6; injection h6 with h6; injection h6 with h6
      unfold good at h6
      split at h6
      · rename_i w r' h7
        simp only [Bool.and_eq_true, beq_iff_eq] at h6
        obtain ⟨⟨⟨h8, h9⟩, h10⟩, _⟩ := h6
        subst h10
        refine ⟨h9, r', (split1_iff _ _ _).1 h7, fun x hx h11 => ?_⟩
        have := List.all_eq_true.1 h8 _ (List.mem_map_of_mem ((mem_split 46 x r').2 hx))
        rw [h11] at this; cases this
      · cases h6
    · rw [hg, hp, ← good_dec x l t hT hd]
      exact ⟨fun h => by injection h with h; injection h, fun h => by rw [h]⟩

/-- another text of the version -/
def conf' (c : Cfg) (f : T → T → T) : Cfg := match c.conf with
  | .ok (.str t) => (match split1 t with | [w, r] => { c with conf := .ok (.str (f w r)) } | _ => c)
  | _ => c
/-- compares the versions as texts -/
def sp_w1 (c : Cfg) : Except V V := spawnF (conf' c fun w r => w ++ [32] ++ if cs "2.24" ≤ r then cs "2.24" else cs "2.0")
/-- looks at the first number alone -/
def sp_w2 (c : Cfg) : Except V V := spawnF (conf' c fun w r => w ++ [32] ++ r.takeWhile (· != 46) ++ cs ".24")
/-- does not look at the name of the library -/
def sp_w3 (c : Cfg) : Except V V := spawnF (conf' c fun _ r => cs "glibc " ++ r)
/-- does not look at the platform -/
def sp_w4 (c : Cfg) : Except V V := spawnF { c with plat := if c.plat = cs "darwin" ∨ c.plat = cs "sunos5" then c.plat else cs "linux" }
def isT : Except V V → Bool | .ok (.bool b) => b | _ => false
theorem sp_old (f : Cfg → Except V V) (hf : SpawnLaw f) (t x y : T) (h : split1 t = [cs "glibc", joinWith [46] [x, y]]) (hx : Dec x) (hy : Dec y) (h2 : ¬(2 < numOf x ∨ numOf x = 2 ∧ 24 ≤ numOf y)) : isT (f ⟨true, none, cs "linux", .ok (.str t)⟩) = false := by
  have h3 := ((((hf ⟨true, none, cs "linux", .ok (.str t)⟩).2 rfl).2.2 (by simp) (by simp)).2 (show cs "linux" ≠ _ by decide +kernel) (show cs "linux" ≠ _ by decide +kernel)).2.2 t rfl
  obtain ⟨⟨b, h4⟩, _, h5⟩ := h3
  have h6 := h5 x [y] rfl ((split1_iff _ _ _).1 h) (by simp [hx, hy])
  cases b with
  | false => rw [h4]; rfl
  | true =>
    exfalso; apply h2
    rcases h6.1 h4 with h7 | ⟨h7, y', m, h8, h9⟩
    · exact .inl h7
    · injection h8 with h8 _; subst h8; exact .inr ⟨h7, h9⟩
theorem sp_name (f : Cfg → Except V V) (hf : SpawnLaw f) (p t w r : T) (hp : p ≠ cs "darwin") (hp2 : p ≠ cs "sunos5") (h : split1 t = [w, r]) (h2 : p ≠ cs "linux" ∨ w ≠ cs "glibc") : isT (f ⟨true, none, p, .ok (.str t)⟩) = false := by
  have h3 := ((((hf ⟨true, none, p, .ok (.str t)⟩).2 rfl).2.2 (by simp) (by simp)).2 hp hp2).2.2 t rfl
  obtain ⟨⟨b, h4⟩, h5, _⟩ := h3
  cases b with
  | false => rw [h4]; rfl
  | true =>
    obtain ⟨h6, r', h7, _⟩ := h5 h4
    rw [(split1_iff _ _ _).2 h7] at h; injection h with h _
    rcases h2 with h2 | h2
    · exact absurd h6 h2
    · exact absurd h.symm h2
theorem sp_w1_no : ¬SpawnLaw sp_w1 := fun hf => by
  have := sp_old _ hf (cs "glibc 2.4") (cs "2") (cs "4") (by decide +kernel) (by unfold Dec; decide +kernel) (by unfold Dec; decide +kernel) (by decide +kernel)
  revert this; decide +kernel
theorem sp_w2_no : ¬SpawnLaw sp_w2 := fun hf => by
  have := sp_old _ hf (cs "glibc 2.17") (cs "2") (cs "17") (by decide +kernel) (by unfold Dec; decide +kernel) (by unfold Dec; decide +kernel) (by decide +kernel)
  revert this; decide +kernel
theorem sp_w3_no : ¬SpawnLaw sp_w3 := fun hf => by
  have := sp_name _ hf (cs "linux") (cs "musl 2.30") (cs "musl") (cs "2.30") (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
  revert this; decide +kernel
theorem sp_w4_no : ¬SpawnLaw sp_w4 := fun hf => by
  have := sp_name _ hf (cs "gnu0") (cs "glibc 2.30") (cs "glibc") (cs "2.30") (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel))
  revert this; decide +kernel
/-- The law of the body itself -/
def SpawnReal : Prop := SpawnLaw spawnF
theorem spawnReal_proven : SpawnReal := spawnLaw_proven
end PyLean.CoreLibs.ValMod.Psx
