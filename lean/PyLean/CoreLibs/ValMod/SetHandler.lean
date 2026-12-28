import PyLean.CoreLibs.ValMod.LinesLaws
import PyLean.CoreLibs.EmailRest.Content

/-! `ContentManager._find_set_handler`, Lib/email/contentmanager.py:40-59, and `_append_doc`, Lib/email/_policybase.py:103-106, on actual values -/

namespace PyLean.CoreLibs.ValMod.Hl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.EmailRest
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT)

/-- A class: which one it is, and its three names, `mod` empty if it has no `__module__` -/
structure Cl where
  id : Nat
  mod : T
  qual : T
  name : T
/-- A key of the registry: a class, a text or None -/
inductive Key where
  | cls (i : Nat)
  | txt (t : T)
  | non
deriving DecidableEq
def Cl.v (c : Cl) : V := .obj "type" [("id", .int c.id), ("__module__", .str c.mod), ("__qualname__", .str c.qual), ("__name__", .str c.name)]
def keyOf : V → Option Key
  | .obj "type" (("id", .int i) :: _) => some (.cls i.toNat)
  | .str t => some (.txt t)
  | .none => some .non
  | _ => none
/-- The handlers by their keys, the first one of a key -/
abbrev Reg := List (Key × V)
def Reg.at (r : Reg) (k : Key) : Option V := (r.find? fun p => decide (p.1 = k)).map (·.2)
def shT (r : Reg) (mro : List Cl) (m : String) (a : List V) : Option (M (List V) V V) := match m, a with
  | "type(_)", [_] => some (pure (.obj "type" [("__mro__", .tup (mro.map Cl.v))]))
  | "iter(_)", [.tup l] => some fun _ => (.ok (.name "it"), l)
  | "getattr(_, '__module__', _)", [.obj _ l, d] => some (pure ((look "__module__" l).getD d))
  | "'.'.join(_)", [.tup l] => some (match Sm.joinV [46] l with | some t => pure (.str t) | none => unmodelled)
  | "_.join(_)", [.str [46], .tup l] => some (match Sm.joinV [46] l with | some t => pure (.str t) | none => unmodelled)
  | "_[_]", [.name "handlers", k] => some (match (keyOf k).bind r.at with | some h => pure h | none => raise (.exc "KeyError" [k]))
  | _, _ => none
def Wsh (r : Reg) (mro : List Cl) : World (List V) V := { vW (shT r mro) (fun m a => match m, a with | "_ in _", [k, .name "handlers"] => (keyOf k).map fun k => (r.at k).isSome | _, _ => none) with
  next := fun _ s => match s with | x :: t => (.ok (some x), t) | [] => (.ok none, []) }
def cmV : V := .obj "ContentManager" [("set_handlers", .name "handlers")]
/-- `module.qualname`, or the qualname alone for an empty module -/
def Cl.full (c : Cl) : T := if c.mod = [] then c.qual else c.mod ++ 46 :: c.qual
/-- The keys under which a class is looked for, in this order -/
def Cl.keys (c : Cl) : List Key := [.cls c.id, .txt c.full, .txt c.qual, .txt c.name]
def keysOf (mro : List Cl) : List Key := mro.flatMap Cl.keys ++ [.non]
theorem orSet_v {α : Type} (r : Reg) (mro : List Cl) (kv : V) (k : Key) (hk : keyOf kv = some k) (found : V → α) (rest : M (List V) V α) (s : List V) :
    orSet (Wsh r mro) cmV kv found rest s = match r.at k with | some h => (.ok (found h), s) | none => rest s := by
  have a1 : (Wsh r mro).attr "set_handlers" cmV s = (.ok (.name "handlers"), s) := rfl
  have a2 : isIn (Wsh r mro) kv (.name "handlers") s = (.ok (r.at k).isSome, s) := by
    show (match (keyOf kv).map fun k => (r.at k).isSome with | some b => pure b | none => unmodelled : M (List V) V Bool) s = _; rw [hk]; rfl
  have a3 : idx (Wsh r mro) (.name "handlers") kv s = (match r.at k with | some h => (.ok h, s) | none => (.error (.exc "KeyError" [kv]), s)) := by
    show (match (keyOf kv).bind r.at with | some h => pure h | none => raise (.exc "KeyError" [kv]) : M (List V) V V) s = _
    rw [hk]; show (match r.at k with | some h => pure h | none => raise _ : M (List V) V V) s = _
    cases r.at k <;> rfl
  unfold orSet
  simp only [bind_run, a1, a2]
  cases h : r.at k with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  | some x => simp only [Option.isSome_some, ite_true, bind_run, a1, a3, h, pure_run]
theorem setClass_v (r : Reg) (mro : List Cl) (b : V) (c : Cl) (s : List V) :
    setClass (Wsh r mro) cmV b c.v s = (.ok (match c.keys.findSome? r.at with | some h => .inr (.inr h) | none => .inl (if isNoneV b = true then .str c.full else b)), s) := by
  have a1 : (Wsh r mro).attr "__qualname__" c.v s = (.ok (.str c.qual), s) := rfl
  have a2 : (Wsh r mro).attr "__name__" c.v s = (.ok (.str c.name), s) := rfl
  have a3 : (Wsh r mro).call "getattr(_, '__module__', _)" [c.v, (Wsh r mro).s ""] s = (.ok (.str c.mod), s) := rfl
  have a4 : (Wsh r mro).truth (.str c.mod) s = (.ok (!c.mod.isEmpty), s) := rfl
  have a5 : TextLibs.Op.join (Wsh r mro) "." ((Wsh r mro).tup [.str c.mod, .str c.qual]) s = (.ok (.str (c.mod ++ 46 :: c.qual)), s) := by
    show (match Sm.joinV [46] [.str c.mod, .str c.qual] with | some t => pure (.str t) | none => unmodelled : M (List V) V V) s = _
    have : Sm.joinV [46] [.str c.mod, .str c.qual] = some (c.mod ++ 46 :: c.qual) := by simp [Sm.joinV]
    rw [this]; rfl
  have a6 : ∀ v, (Wsh r mro).isNone v = isNoneV v := fun _ => id rfl
  have k1 : keyOf c.v = some (.cls c.id) := rfl
  have hf : ∀ (K : V → M (List V) V (V ⊕ (V ⊕ V))), (if (!c.mod.isEmpty) = true then TextLibs.Op.join (Wsh r mro) "." ((Wsh r mro).tup [.str c.mod, .str c.qual]) >>= K else pure (.str c.qual) >>= K) s = K (.str c.full) s := by
    intro K; unfold Cl.full
    cases h : c.mod with
    | nil => rfl
    | cons x t => rw [h] at a5; simp only [List.isEmpty_cons, Bool.not_false, ite_true, bind_run, a5, reduceCtorEq, ite_false]
  unfold setClass
  rw [orSet_v r mro _ _ k1]
  unfold Cl.keys
  rw [List.findSome?_cons]
  cases h1 : r.at (.cls c.id) with
  | some h => rfl
  | none =>
    dsimp only
    rw [bind_run, a1]; dsimp only
    rw [bind_run, a3]; dsimp only
    rw [bind_run, a4]; dsimp only
    refine (hf _).trans ?_
    rw [orSet_v r mro _ _ (show keyOf (.str c.full) = some (.txt c.full) from rfl), List.findSome?_cons]
    cases h2 : r.at (.txt c.full) with
    | some h => rfl
    | none =>
      dsimp only
      rw [orSet_v r mro _ _ (show keyOf (.str c.qual) = some (.txt c.qual) from rfl), List.findSome?_cons]
      cases h3 : r.at (.txt c.qual) with
      | some h => rfl
      | none =>
        dsimp only
        rw [bind_run, a2]; dsimp only
        rw [orSet_v r mro _ _ (show keyOf (.str c.name) = some (.txt c.name) from rfl), List.findSome?_cons]
        cases h4 : r.at (.txt c.name) with
        | some h => rfl
        | none => rfl
theorem findSet_v (r : Reg) (c : Cl) (cl : List Cl) (n : Nat) (hn : cl.length + 1 < n) (obj msg : V) (s : List V) :
    (findSet (Wsh r (c :: cl)) n (cmV, msg, obj) s).1 = match (keysOf (c :: cl)).findSome? r.at with | some h => .ok h | none => .error (.exc "KeyError" [.str c.full]) := by
  have a1 : (Wsh r (c :: cl)).call "type(_)" [obj] s = (.ok (.obj "type" [("__mro__", .tup ((c :: cl).map Cl.v))]), s) := rfl
  have a2 : (Wsh r (c :: cl)).attr "__mro__" (.obj "type" [("__mro__", .tup ((c :: cl).map Cl.v))]) s = (.ok (.tup ((c :: cl).map Cl.v)), s) := rfl
  unfold findSet
  simp only [bind_run, a1, a2]
  generalize hR : overE (Wsh r (c :: cl)) n _ _ _ _ s = R
  have key : (∃ h, R.1 = .ok (.inr h) ∧ (keysOf (c :: cl)).findSome? r.at = some h) ∨ (R.1 = .ok (.inl (.str c.full)) ∧ (keysOf (c :: cl)).findSome? r.at = r.at .non) := by
    rw [← hR]
    refine for_rel (G := Unit) (Wsh r (c :: cl)) (.tup ((c :: cl).map Cl.v)) (.name "it") s (fun l _ => l) ((c :: cl).map Cl.v) () rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l (b : V) _ => ∃ ys, l = ys.map Cl.v ∧ (keysOf (c :: cl)).findSome? r.at = (keysOf ys).findSome? r.at ∧ ((b = .none ∧ ys = c :: cl) ∨ b = .str c.full))
      (fun (R : Except V (V ⊕ V)) _ => (∃ h, R = .ok (.inr h) ∧ (keysOf (c :: cl)).findSome? r.at = some h) ∨ (R = .ok (.inl (.str c.full)) ∧ (keysOf (c :: cl)).findSome? r.at = r.at .non)) ?_ ?_ n (by simpa using hn) V.none ⟨c :: cl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rintro b g x t ⟨ys, h1, h2, h3⟩
      cases ys with
      | nil => cases h1
      | cons y ys =>
        injection h1 with h1 h4; subst h1 h4
        rw [setClass_v]
        have h5 : (keysOf (y :: ys)).findSome? r.at = (y.keys.findSome? r.at).or ((keysOf ys).findSome? r.at) := by unfold keysOf; rw [List.flatMap_cons, List.append_assoc, List.findSome?_append]
        rw [h5] at h2
        cases hy : y.keys.findSome? r.at with
        | some h => rw [hy] at h2; exact .inl ⟨h, rfl, h2⟩
        | none =>
          rw [hy] at h2
          refine ⟨(), rfl, ys, rfl, h2, .inr ?_⟩
          rcases h3 with ⟨rfl, h3⟩ | rfl
          · injection h3 with h3; subst h3; rfl
          · rfl
    · rintro b g ⟨ys, h1, h2, h3⟩
      cases ys with
      | cons _ _ => cases h1
      | nil =>
        rcases h3 with ⟨_, h3⟩ | rfl
        · cases h3
        · refine .inr ⟨rfl, h2.trans ?_⟩
          show List.findSome? r.at [Key.non] = _
          rw [List.findSome?_cons]; cases r.at .non <;> rfl
  rcases R with ⟨R, s'⟩
  rcases key with ⟨h, h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1; subst h1; rw [h2]; rfl
  · dsimp only at h1; subst h1; rw [h2]
    show (orSet (Wsh r (c :: cl)) cmV (Wsh r (c :: cl)).none id _ s').1 = _
    rw [orSet_v r _ _ .non rfl]
    cases r.at .non <;> rfl

/-! ### _append_doc -/

def adT (m : String) (a : List V) : Option (M Unit V V) := match m, a with
  | "_.rsplit(_, _)", [.str t, .str [10], .int 1] => some (pure (.lst (if 10 ∈ t then [.str (t.reverse.dropWhile (· ≠ 10)).tail.reverse, .str (t.reverse.takeWhile (· ≠ 10)).reverse] else [.str t])))
  | "_.split(_, _)", [.str t, .str [10], .int 1] => some (pure (.lst (if 10 ∈ t then [.str (t.takeWhile (· ≠ 10)), .str (t.dropWhile (· ≠ 10)).tail] else [.str t])))
  | m, a => txt m a
def Wad : World Unit V := vW adT cmps
def docF (d a : T) : Except V V := (appendDoc Wad (.str d, .str a) ()).1
/-- `h` is `d` without its last line, all of it if it has one line only. -/
def Heads (d h : T) : Prop := (10 ∉ d ∧ h = d) ∨ ∃ l, d = h ++ 10 :: l ∧ 10 ∉ l
def DocLaw (f : T → T → Except V V) : Prop := ∀ d a, (∀ l r, a = l ++ 10 :: r → 10 ∉ l → ∃ h, Heads d h ∧ f d a = .ok (.str (h ++ 10 :: r))) ∧ (10 ∉ a → f d a = .error (bad "IndexError" "list index out of range"))
theorem docF_v : DocLaw docF := by
  intro d a
  obtain ⟨h, hh, h1⟩ : ∃ h, Heads d h ∧ ∀ K : V → M Unit V V, ((Wad.call "_.rsplit(_, _)" [.str d, Wad.s "\n", Wad.int 1] >>= fun l => idx Wad l (Wad.int 0)) >>= K) () = K (.str h) () := by
    by_cases hd : 10 ∈ d
    · refine ⟨(d.reverse.dropWhile (· ≠ 10)).tail.reverse, .inr ⟨(d.reverse.takeWhile (· ≠ 10)).reverse, ?_, ?_⟩, fun K => ?_⟩
      · have h2 : d.reverse.takeWhile (· ≠ 10) ++ d.reverse.dropWhile (· ≠ 10) = d.reverse := List.takeWhile_append_dropWhile
        cases hq : d.reverse.dropWhile (· ≠ 10) with
        | nil =>
          rw [hq, List.append_nil] at h2
          have := Wo.takeW_all (· ≠ 10) d.reverse 10 (by rw [h2]; simpa using hd)
          simp at this
        | cons c t =>
          have hc := Wo.dropW_head (· ≠ 10) d.reverse c (by rw [hq]; rfl)
          have hc : c = 10 := by simpa using hc
          subst hc
          rw [hq] at h2
          have := congrArg List.reverse h2
          rw [List.reverse_reverse] at this
          exact this.symm.trans (by simp)
      · intro h; have := Wo.takeW_all (· ≠ 10) d.reverse 10 (List.mem_reverse.1 h); simp at this
      · have : Wad.call "_.rsplit(_, _)" [.str d, Wad.s "\n", Wad.int 1] () = (.ok (.lst [.str (d.reverse.dropWhile (· ≠ 10)).tail.reverse, .str (d.reverse.takeWhile (· ≠ 10)).reverse]), ()) := by
          show ((Except.ok (V.lst (if 10 ∈ d then _ else _)), ()) : R Unit) = _; rw [ite_eq_left hd]
        rw [bind_run, bind_run, this]; rfl
    · refine ⟨d, .inl ⟨hd, rfl⟩, fun K => ?_⟩
      have : Wad.call "_.rsplit(_, _)" [.str d, Wad.s "\n", Wad.int 1] () = (.ok (.lst [.str d]), ()) := by
        show ((Except.ok (V.lst (if 10 ∈ d then _ else _)), ()) : R Unit) = _; rw [ite_eq_right hd]
      rw [bind_run, bind_run, this]; rfl
  have e : docF d a = (((Wad.call "_.rsplit(_, _)" [.str d, Wad.s "\n", Wad.int 1] >>= fun l => idx Wad l (Wad.int 0)) >>= fun h => do
      let added ← idx Wad (← Wad.call "_.split(_, _)" [.str a, Wad.s "\n", Wad.int 1]) (Wad.int 1)
      add Wad (← add Wad h (Wad.s "\n")) added) ()).1 := by
    unfold docF appendDoc
    simp only [bind_run]
    rcases Wad.call "_.rsplit(_, _)" [.str d, Wad.s "\n", Wad.int 1] () with ⟨_ | _, _⟩ <;> rfl
  constructor
  · intro l r ha hl
    refine ⟨h, hh, ?_⟩
    have hm : 10 ∈ a := by rw [ha]; simp
    have hs := Wo.dropW_split (· ≠ 10) l (10 :: r) (fun c hc => by simp; rintro rfl; exact hl hc) (by simp)
    have h2 : Wad.call "_.split(_, _)" [.str a, Wad.s "\n", Wad.int 1] () = (.ok (.lst [.str l, .str r]), ()) := by
      show ((Except.ok (V.lst (if 10 ∈ a then _ else _)), ()) : R Unit) = _; rw [ite_eq_left hm, ha, hs.1, hs.2]; rfl
    rw [e, h1]; simp only [bind_run, h2]
    show (Except.ok (V.str ((h ++ [10]) ++ r)) : Except V V) = _
    simp
  · intro ha
    have h2 : Wad.call "_.split(_, _)" [.str a, Wad.s "\n", Wad.int 1] () = (.ok (.lst [.str a]), ()) := by
      show ((Except.ok (V.lst (if 10 ∈ a then _ else _)), ()) : R Unit) = _; rw [ite_eq_right ha]
    rw [e, h1]; simp only [bind_run, h2]; rfl

/-! ### The statement and wrong functions -/

def setF (r : Reg) (mro : List Cl) (n : Nat) : Except V V := (findSet (Wsh r mro) n (cmV, .name "msg", .name "obj") []).1
/-- `h` is the handler of the first of the keys that is in the registry. -/
def First (r : Reg) (ks : List Key) (h : V) : Prop := ∃ a k b, ks = a ++ k :: b ∧ (∀ x ∈ a, r.at x = none) ∧ r.at k = some h
/-- The keys are, for each class of the `__mro__`, the class, its full path, its qualname and its name, and None after all classes; with none of them a KeyError has the full path of the class of the object. -/
def SetLaw (f : Reg → List Cl → Nat → Except V V) : Prop := ∀ (r : Reg) (c : Cl) (cl : List Cl) n, cl.length + 1 < n →
  (∀ h, First r (keysOf (c :: cl)) h → f r (c :: cl) n = .ok h) ∧ ((∀ k ∈ keysOf (c :: cl), r.at k = none) → f r (c :: cl) n = .error (.exc "KeyError" [.str c.full]))
def FindValues : Prop := SetLaw setF ∧ DocLaw docF ∧ ∀ d h h', Heads d h → Heads d h' → h' = h
theorem first_some {r : Reg} {ks : List Key} {h : V} (hf : First r ks h) : ks.findSome? r.at = some h := by
  obtain ⟨a, k, b, rfl, h1, h2⟩ := hf
  rw [List.findSome?_append, List.findSome?_eq_none_iff.2 h1, Option.none_or, List.findSome?_cons, h2]
theorem heads_one {d h h' : T} (a : Heads d h) (b : Heads d h') : h' = h := by
  have key : ∀ {x l : T}, d = x ++ 10 :: l → 10 ∉ l → x = (d.reverse.dropWhile (· ≠ 10)).tail.reverse := by
    intro x l h1 h2
    have := (Wo.dropW_split (· ≠ 10) l.reverse (10 :: x.reverse) (fun c hc => by simp; rintro rfl; exact h2 (List.mem_reverse.1 hc)) (by simp)).1
    rw [h1, show (x ++ 10 :: l).reverse = l.reverse ++ 10 :: x.reverse by simp, this]; simp
  rcases a with ⟨a1, a2⟩ | ⟨l, a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨m, b1, b2⟩
  · rw [a2, b2]
  · exact absurd (by rw [b1]; simp) a1
  · exact absurd (by rw [a1]; simp) b1
  · rw [key b1 b2, key a1 a2]
theorem findValues_proven : FindValues := by
  refine ⟨fun r c cl n hn => ⟨fun h hf => ?_, fun hf => ?_⟩, docF_v, fun _ _ _ h h' => heads_one h h'⟩
  · unfold setF; rw [findSet_v r c cl n hn, first_some hf]
  · unfold setF; rw [findSet_v r c cl n hn, List.findSome?_eq_none_iff.2 hf]
/-- By another list of keys -/
def setBad (ks : List Cl → List Key) (r : Reg) (mro : List Cl) (_ : Nat) : Except V V := match (ks mro).findSome? r.at with | some h => .ok h | none => .error (.exc "KeyError" [match mro with | c :: _ => .str c.full | [] => .none])
def intO (r : Except V V) : Option Int := match r with | .ok (.int i) => some i | _ => none
theorem set_no (ks : List Cl → List Key) (r : Reg) (c : Cl) (cl : List Cl) (a b : List Key) (k : Key) (i : Int) (h0 : keysOf (c :: cl) = a ++ k :: b) (h1 : ∀ x ∈ a, (r.at x).isNone = true) (h2 : intO ((r.at k).elim (.error .none) .ok) = some i) (h3 : intO (setBad ks r (c :: cl) 0) ≠ some i) : ¬SetLaw (setBad ks) := by
  intro hf
  cases h4 : r.at k with
  | none => rw [h4] at h2; cases h2
  | some v =>
    rw [h4] at h2
    have := (hf r c cl (cl.length + 2) (by omega)).1 v ⟨a, k, b, h0, fun x hx => Option.isNone_iff_eq_none.1 (h1 x hx), h4⟩
    exact h3 ((congrArg intO this).trans h2)
def kA : Cl := ⟨1, cs "m", cs "B.A", cs "A"⟩
def kO : Cl := ⟨0, cs "builtins", cs "object", cs "object"⟩
/-- None before the classes -/
theorem set_w1 : ¬SetLaw (setBad fun m => .non :: m.flatMap Cl.keys) := set_no _ [(.non, .int 1), (.cls 1, .int 2)] kA [kO] [] _ (.cls 1) 2 rfl (by decide) (by decide) (by decide)
/-- All classes first, and then the names -/
theorem set_w2 : ¬SetLaw (setBad fun m => m.map (.cls ·.id) ++ m.flatMap (fun c => c.keys.tail) ++ [.non]) := set_no _ [(.cls 0, .int 1), (.txt (cs "A"), .int 2)] kA [kO] [.cls 1, .txt (cs "m.B.A"), .txt (cs "B.A")] _ (.txt (cs "A")) 2 rfl (by decide) (by decide) (by decide)
/-- Only the class of the object, not those above it -/
theorem set_w3 : ¬SetLaw (setBad fun m => (m.take 1).flatMap Cl.keys ++ [.non]) := set_no _ [(.cls 0, .int 1)] kA [kO] kA.keys _ (.cls 0) 1 rfl (by decide) (by decide) (by decide)
/-- The name before the full path -/
theorem set_w4 : ¬SetLaw (setBad fun m => m.flatMap (fun c => [.cls c.id, .txt c.name, .txt c.full, .txt c.qual]) ++ [.non]) := set_no _ [(.txt (cs "A"), .int 1), (.txt (cs "m.B.A"), .int 2)] kA [kO] [.cls 1] _ (.txt (cs "m.B.A")) 2 rfl (by decide) (by decide) (by decide)

theorem doc_no (g : T → T → T) (h l r x : T) (hl : 10 ∉ l) (hx : 10 ∉ x) (hn : g (h ++ 10 :: x) (l ++ 10 :: r) ≠ h ++ 10 :: r) : ¬DocLaw fun d a => if 10 ∈ a then .ok (.str (g d a)) else .error (bad "IndexError" "list index out of range") := by
  intro hf
  obtain ⟨h', h1, h2⟩ := (hf (h ++ 10 :: x) (l ++ 10 :: r)).1 l r rfl hl
  dsimp only at h2
  rw [ite_eq_left (by simp)] at h2
  injection h2 with h2; injection h2 with h2
  rw [heads_one (.inr ⟨x, rfl, hx⟩) h1] at h2
  exact hn h2
def tailOf (a : T) : T := (a.dropWhile (· ≠ 10)).tail
def headOf (d : T) : T := (d.reverse.dropWhile (· ≠ 10)).tail.reverse
/-- The last line of the first text stays. -/
theorem doc_w1 : ¬DocLaw fun d a => if 10 ∈ a then .ok (.str (d ++ 10 :: tailOf a)) else .error (bad "IndexError" "list index out of range") := doc_no (fun d a => d ++ 10 :: tailOf a) (cs "a") (cs "+") (cs "b") (cs "  ") (by decide) (by decide) (by decide)
/-- The first line of the second text stays. -/
theorem doc_w2 : ¬DocLaw fun d a => if 10 ∈ a then .ok (.str (headOf d ++ 10 :: a)) else .error (bad "IndexError" "list index out of range") := doc_no (fun d a => headOf d ++ 10 :: a) (cs "a") (cs "+") (cs "b") (cs "  ") (by decide) (by decide) (by decide)
/-- Nothing between the two -/
theorem doc_w3 : ¬DocLaw fun d a => if 10 ∈ a then .ok (.str (headOf d ++ tailOf a)) else .error (bad "IndexError" "list index out of range") := doc_no (fun d a => headOf d ++ tailOf a) (cs "a") (cs "+") (cs "b") (cs "  ") (by decide) (by decide) (by decide)
end PyLean.CoreLibs.ValMod.Hl
