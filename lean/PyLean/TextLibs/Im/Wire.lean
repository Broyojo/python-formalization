import PyLean.TextLibs.Im.Dates
import PyLean.TextLibs.ReApi

/-! Lib/imaplib.py: what the methods of IMAP4 for the exchange with the server are made of: reprs, the dicts of self, debug output, `str(v, encoding)`, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def onSome {α β : Type} (o : Option α) (p : α → M β) (q : M β) : M β := match o with | some a => p a | none => q
def OnSome {α : Type} (o : Option α) (P : α → Prop) (Q : Prop) : Prop := (∀ a, o = some a → P a) ∧ (o = none → Q)
theorem onSome_iff {α β : Type} {o : Option α} {P : α → Prop} {Q : Prop} {y : R β} {p : α → M β} {q : M β} {w s} (h1 : ∀ a, P a ↔ y = p a w s) (h2 : Q ↔ y = q w s) : OnSome o P Q ↔ y = onSome o p q w s := by
  cases o with
  | some a => exact ⟨fun l => (h1 a).1 (l.1 a rfl), fun l => ⟨fun _ e => (by cases e; exact (h1 a).2 l), fun e => by cases e⟩⟩
  | none => exact ⟨fun l => h2.1 (l.2 rfl), fun l => ⟨fun _ e => (by cases e), fun _ => h2.2 l⟩⟩
theorem got_then {α β γ : Type} {P : R α → Prop} {m : M α} {k : α → M β} {g : β → S → R γ} {y : R γ} {K : α → S → Prop} {w s} (h0 : ∀ x, P x ↔ x = m w s) (h : ∀ a s, K a s ↔ y = Then (k a w s) g) : Got P y K ↔ y = Then ((m >>= k) w s) g := by
  rw [bind_run, then_then]; exact got_iff h0 h

/-! ### `repr(v)` and `str(v)` -/
def eachText (f : V → M T) : List V → M (List T) | [] => return [] | x :: l => do let t ← f x; return t :: (← eachText f l)
def EachText (F : V → S → (T → S → Prop) → Prop) : List V → S → (List T → S → Prop) → Prop | [], s, K => K [] s | x :: l, s, K => F x s fun t s => EachText F l s fun ts s => K (t :: ts) s
theorem eachText_iff {β : Type} {f : V → M T} {F : V → S → (T → S → Prop) → Prop} {w} {y : R β} (h : ∀ v s (K : T → S → Prop) (k : T → S → R β), (∀ t s, K t s ↔ y = k t s) → (F v s K ↔ y = Then (f v w s) k)) :
    ∀ (l : List V) (s : S) (K : List T → S → Prop) (k : List T → S → R β), (∀ t s, K t s ↔ y = k t s) → (EachText F l s K ↔ y = Then (eachText f l w s) k)
  | [], s, _, _, hk => hk _ _
  | x :: l, s, _, k, hk => by
    unfold EachText eachText; simp only [bind_run, then_then, pure_run, then_ok]
    exact h _ _ _ _ fun t s => eachText_iff h l s _ (fun ts s => k (t :: ts) s) fun ts s => hk _ _
def commas (l : List T) : T := List.intercalate (cs ", ") l
/-- The texts of the keys and the values in turn, as they stand in the repr of a dict -/
def pairTexts : List T → List T | k :: v :: l => (k ++ (cs ": " ++ v)) :: pairTexts l | _ => []
def flatPairs (l : List (V × V)) : List V := l.flatMap fun p => [p.1, p.2]
theorem onSome_then {α β γ : Type} {o : Option α} {P : α → Prop} {Q : Prop} {y : R γ} {p : α → M β} {q : M β} {g : β → S → R γ} {w s} (h1 : ∀ a, P a ↔ y = Then (p a w s) g) (h2 : Q ↔ y = Then (q w s) g) : OnSome o P Q ↔ y = Then (onSome o p q w s) g := by
  cases o with
  | some a => exact ⟨fun l => (h1 a).1 (l.1 a rfl), fun l => ⟨fun _ e => (by cases e; exact (h1 a).2 l), fun e => by cases e⟩⟩
  | none => exact ⟨fun l => h2.1 (l.2 rfl), fun l => ⟨fun _ e => (by cases e), fun _ => h2.2 l⟩⟩
/-- The text of a float, for repr() and str(), which `float_repr` always gives; m is for any other value. -/
def orFloat (v : V) (m : M T) : M T := onSome (Dt.Ut.fltOf v) (fun x => onSome (Binary64.float_repr x) (fun t => return t) (raise badShape)) m
def OrFloat {β : Type} (v : V) (s : S) (y : R β) (K : T → S → Prop) (Q : Prop) : Prop := OnSome (Dt.Ut.fltOf v) (fun x => OnSome (Binary64.float_repr x) (fun t => K t s) (y = (.error badShape, s))) Q
theorem orFloat_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} {Q : Prop} {m : M T} (h : ∀ t s, K t s ↔ y = k t s) (h2 : Q ↔ y = Then (m w s) k) : OrFloat v s y K Q ↔ y = Then (orFloat v m w s) k :=
  onSome_then (fun _ => onSome_then (fun _ => h _ _) Iff.rfl) h2
/-- `repr(v)`: of a list, a tuple, a dict and bytes by their members, n levels deep at most; the repr of an object is asked. -/
def reprN : Nat → V → M T
  | 0, _ => raise badShape
  | n + 1, v => onSome (rawOf v) (fun t => return (if v = bytesV t then PyLean.TextLibs.Re.bytesRepr t else cs "bytearray(" ++ (PyLean.TextLibs.Re.bytesRepr t ++ cs ")"))) <|
    onSome (tupleOf v) (fun l => do let ts ← eachText (reprN n) l; return 40 :: (commas ts ++ cs (if l.length = 1 then ",)" else ")"))) <| onSome (listOf v) (fun l => do let ts ← eachText (reprN n) l; return 91 :: (commas ts ++ cs "]")) <|
    onSome (pairsOf v) (fun l => do let ts ← eachText (reprN n) (flatPairs l); return 123 :: (commas (pairTexts ts) ++ cs "}")) (orFloat v (reprM v))
def ReprN {β : Type} (w : World) (y : R β) : Nat → V → S → (T → S → Prop) → Prop
  | 0, _, s, _ => y = (.error badShape, s)
  | n + 1, v, s, K => OnSome (rawOf v) (fun t => (v = bytesV t → K (PyLean.TextLibs.Re.bytesRepr t) s) ∧ (¬v = bytesV t → K (cs "bytearray(" ++ (PyLean.TextLibs.Re.bytesRepr t ++ cs ")")) s)) <|
    OnSome (tupleOf v) (fun l => EachText (ReprN w y n) l s fun ts s => (l.length = 1 → K (cs "(" ++ (commas ts ++ cs ",)")) s) ∧ (¬l.length = 1 → K (cs "(" ++ (commas ts ++ cs ")")) s)) <|
    OnSome (listOf v) (fun l => EachText (ReprN w y n) l s fun ts s => K (cs "[" ++ (commas ts ++ cs "]")) s) <|
    OnSome (pairsOf v) (fun l => EachText (ReprN w y n) (flatPairs l) s fun ts s => K (cs "{" ++ (commas (pairTexts ts) ++ cs "}")) s) (OrFloat v s y K (Repr v w s y K))
theorem reprN_iff {β : Type} {w} {y : R β} : ∀ n v s (K : T → S → Prop) (k : T → S → R β), (∀ t s, K t s ↔ y = k t s) → (ReprN w y n v s K ↔ y = Then (reprN n v w s) k)
  | 0, _, _, _, _, _ => Iff.rfl
  | n + 1, v, s, K, k, hk => by
    unfold ReprN reprN
    refine onSome_then (fun t => ?_) (onSome_then (fun l => ?_) (onSome_then (fun l => ?_) (onSome_then (fun l => ?_) (orFloat_iff hk (repr_iff hk)))))
    · by_cases e : v = bytesV t
      · simp only [e, not_true, false_implies, and_true, true_implies, ite_true]; exact hk _ _
      · simp only [e, not_false_eq_true, true_implies, false_implies, true_and, ite_false]; exact hk _ _
    · rw [bind_run, then_then]
      refine eachText_iff (fun v s K k h => reprN_iff n v s K k h) l s _ _ fun ts s => ?_
      by_cases e : l.length = 1
      · simp only [e, not_true, false_implies, and_true, true_implies, ite_true]; exact hk _ _
      · simp only [e, not_false_eq_true, true_implies, false_implies, true_and, ite_false]; exact hk _ _
    · rw [bind_run, then_then]
      exact eachText_iff (fun v s K k h => reprN_iff n v s K k h) l s _ _ fun ts s => hk _ _
    · rw [bind_run, then_then]
      exact eachText_iff (fun v s K k h => reprN_iff n v s K k h) _ s _ _ fun ts s => hk _ _
/-! The levels that a value needs -/
/-- The number of the pieces that v is made of; no member of a container has as many as the container. -/
def bulk : V → Nat | .cons h t => bulk h + bulk t + 1 | .dict l => bulk l + 1 | _ => 0
theorem bulk_mem : ∀ {v : V} {l : List V} {x : V}, v.members = some l → x ∈ l → bulk x < bulk v
  | .nil, l, x, h, m => by cases h; cases m
  | .cons a t, l, x, h, m => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    show bulk x < bulk a + bulk t + 1; rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := bulk_mem hr m; omega
  | .none, _, _, h, _ | .bool _, _, _, h, _ | .int _, _, _, h, _ | .str _, _, _, h, _ | .obj _, _, _, h, _ | .meth _, _, _, h, _ | .dict _, _, _, h, _ => by cases h
theorem bulk_tuple {v l x} (h : tupleOf v = some l) (m : x ∈ l) : bulk x < bulk v := by
  unfold tupleOf at h; split at h
  · split at h
    · have := bulk_mem h m; show bulk x < 0 + bulk _ + 1; omega
    · cases h
  · cases h
theorem bulk_list {v l x} (h : listOf v = some l) (m : x ∈ l) : bulk x < bulk v := by unfold listOf at h; split at h; cases h; exact bulk_mem h m
theorem bulk_pairs {v l x} (h : pairsOf v = some l) (m : x ∈ flatPairs l) : bulk x < bulk v := by
  unfold pairsOf at h; split at h
  · rename_i d
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    have key : ∀ (r : List V) (l : List (V × V)), r.mapM (fun p : V => match p with | .cons k (.cons v .nil) => some (k, v) | _ => none) = some l → ∀ p ∈ l, V.cons p.1 (.cons p.2 .nil) ∈ r := by
      intro r; induction r with
      | nil => intro l h p hp; cases h; cases hp
      | cons a r ih =>
        intro l h p hp
        rw [List.mapM_cons] at h
        obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        rcases List.mem_cons.1 hp with rfl | hp
        · split at hq
          · cases hq; exact List.mem_cons_self
          · cases hq
        · exact List.mem_cons_of_mem _ (ih _ hl _ hp)
    have := bulk_mem hr (key _ _ h p hp)
    change bulk p.1 + (bulk p.2 + 0 + 1) + 1 < bulk d at this
    show bulk x < bulk d + 1
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · cases List.mem_singleton.1 m; omega
  · cases h
theorem eachText_same {f g : V → M T} : ∀ {l : List V}, (∀ x ∈ l, f x = g x) → eachText f l = eachText g l
  | [], _ => rfl
  | x :: l, h => by unfold eachText; rw [h x (by simp), eachText_same fun y m => h y (by simp [m])]
/-- Two numbers of levels above the bulk of v give the same: neither runs out. -/
theorem reprN_same : ∀ {n m : Nat} {v : V}, bulk v < n → bulk v < m → reprN n v = reprN m v
  | 0, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, h => absurd h (by omega)
  | n + 1, m + 1, v, hn, hm => by
    unfold reprN
    cases h1 : rawOf v with
    | some _ => rfl
    | none =>
      cases h2 : tupleOf v with
      | some l => simp only [onSome]; rw [eachText_same (g := reprN m) fun x hx => have := bulk_tuple h2 hx; reprN_same (by omega) (by omega)]
      | none =>
        cases h3 : listOf v with
        | some l => simp only [onSome]; rw [eachText_same (g := reprN m) fun x hx => have := bulk_list h3 hx; reprN_same (by omega) (by omega)]
        | none =>
          cases h4 : pairsOf v with
          | some l => simp only [onSome]; rw [eachText_same (g := reprN m) fun x hx => have := bulk_pairs h4 hx; reprN_same (by omega) (by omega)]
          | none => rfl
/-- `repr(v)`: as many levels as v can need, so that a container of any depth is written -/
def reprV (v : V) : M T := reprN (bulk v + 1) v
def ReprV {β : Type} (w : World) (y : R β) (v : V) (s : S) (K : T → S → Prop) : Prop := ReprN w y (bulk v + 1) v s K
theorem reprV_iff {β : Type} {w} {y : R β} (v s) (K : T → S → Prop) (k : T → S → R β) (h : ∀ t s, K t s ↔ y = k t s) : ReprV w y v s K ↔ y = Then (reprV v w s) k := reprN_iff _ v s K k h
/-- More levels change nothing. -/
theorem reprV_enough {n v} (h : bulk v < n) : reprN n v = reprV v := reprN_same h (Nat.lt_succ_self _)
/-- `'%s' % v` for a v that is no tuple by itself: the str of bytes, a list, a tuple and a dict is their repr. -/
def strN (v : V) : M T := if (rawOf v).isSome = true ∨ (tupleOf v).isSome = true ∨ (listOf v).isSome = true ∨ (pairsOf v).isSome = true then reprV v else orFloat v (strM v)
def StrN {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((rawOf v).isSome = true ∨ (tupleOf v).isSome = true ∨ (listOf v).isSome = true ∨ (pairsOf v).isSome = true → ReprV w y v s K) ∧ (¬((rawOf v).isSome = true ∨ (tupleOf v).isSome = true ∨ (listOf v).isSome = true ∨ (pairsOf v).isSome = true) → OrFloat v s y K (Str v w s y K))
theorem strN_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : StrN v w s y K ↔ y = Then (strN v w s) k := by
  unfold strN; rw [ite_run, then_ite]; exact if_iff (reprV_iff _ _ _ _ h) (orFloat_iff h (str_iff h))
/-- `lead % v`, where the one place is a %r at the end: a tuple as v is taken apart. -/
def leadR (lead : String) (v : V) : M V := do return .str (cs lead ++ (← pctM (reprV) v))
def LeadR (lead : String) (v : V) (w : World) (s : S) (y : R V) : Prop := PctAt (fun v K => ReprV w y v s K) v s y fun t s => y = (.ok (.str (cs lead ++ t)), s)
theorem leadR_iff {l v w s y} : LeadR l v w s y ↔ y = leadR l v w s := by unfold leadR; rw [bind_run]; exact pctM_iff (fun v K k h => reprV_iff v s K k h) fun _ _ => Iff.rfl
/-- `lead % v`, where the one place is a %s at the end, for a v that is no tuple -/
def leadS (lead : String) (v : V) : M V := do return .str (cs lead ++ (← strN v))
def LeadS (lead : String) (v : V) (w : World) (s : S) (y : R V) : Prop := StrN v w s y fun t s => y = (.ok (.str (cs lead ++ t)), s)
theorem leadS_iff {l v w s y} : LeadS l v w s y ↔ y = leadS l v w s := by unfold leadS; rw [bind_run]; exact strN_iff fun _ _ => Iff.rfl

/-! ### `if self.debug >= n` and the exceptions of the class -/
def dbg {β : Type} (n : Nat) (a b : M β) : M β := do ifV (← cmpM .ge (← im "debug") (.int n)) a b
def Dbg {β : Type} (n : Nat) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := Im s "debug" y fun d => Got (CmpAt .ge d (.int n) w s) y fun r s => IfV r w s y A B
theorem dbg_iff {β : Type} {n w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : Dbg n w s y A B ↔ y = dbg n a b w s := by
  unfold dbg; simp only [bind_run]; exact im_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff h1 h2
def mesg (v : V) : M V := call "self._mesg" [v]
def errX (t : T) : X := builtinX "error" [] t
def abortX (t : T) : X := builtinX "abort" ["error"] t
def readonlyX (t : T) : X := builtinX "readonly" ["abort", "error"] t
/-- `self._mesg(lead % v)` from debug 4 on, else `self._log(lead % v)` -/
def noted (lead : String) (v : V) : M V := dbg 4 (do mesg (← leadR lead v)) (do call "self._log" [← leadR lead v])
def Noted (lead : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Dbg 4 w s y (fun s => Got (LeadR lead v w s) y fun t s => y = w.ask "self._mesg" [t] s) fun s => Got (LeadR lead v w s) y fun t s => y = w.ask "self._log" [t] s
theorem noted_iff {l v w s y} : Noted l v w s y ↔ y = noted l v w s := dbg_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => leadR_iff) fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => leadR_iff) fun _ _ => Iff.rfl

/-! ### The dicts untagged_responses, tagged_commands and _cmd_log, and that of the module, Commands -/
/-- The key is hashed, and then the pairs of the dict i that was loaded from p before are looked at. -/
def hashedD (p : String) (i k : V) : M (List (V × V)) := do let _ ← hashAs "dict key" k; pairsD p i
def HashedD {β : Type} (p : String) (i k : V) (w : World) (s : S) (y : R β) (K : List (V × V) → S → Prop) : Prop := Got (HashAs "dict key" k w s) y fun _ s => PairsD p i s y (K · s)
theorem hashedD_iff {β : Type} {p i k w s} {y : R β} {K : List (V × V) → S → Prop} {f : List (V × V) → S → R β} (h : ∀ l s, K l s ↔ y = f l s) : HashedD p i k w s y K ↔ y = Then (hashedD p i k w s) f := by
  unfold hashedD; simp only [bind_run, then_then]; exact got_iff (fun _ => hashAs_iff) fun _ s => pairsD_iff (h · s)
/-- `d.get(k)` for the dict d that is i, where none stands for a key that is not there -/
def getD (p : String) (i k : V) : M (Option V) := do let l ← hashedD p i k; fun _ s => (.ok (findIn s k l), s)
/-- What follows `if k in d` for the value v, and what else -/
def GetD {β : Type} (p : String) (i k : V) (w : World) (s : S) (y : R β) (Yes : V → S → Prop) (No : S → Prop) : Prop := HashedD p i k w s y fun l s => FindIn s k l (Yes · s) (No s)
theorem getD_iff {β : Type} {p i k w s} {y : R β} {Yes : V → S → Prop} {No : S → Prop} {f : V → M β} {q : M β} (h1 : ∀ v s, Yes v s ↔ y = f v w s) (h2 : ∀ s, No s ↔ y = q w s) : GetD p i k w s y Yes No ↔ y = (do onSome (← getD p i k) f q) w s := by
  unfold getD; simp only [bind_run, then_then]
  refine hashedD_iff fun l s => (findIn_iff (h1 · s) (h2 s)).trans (iff_of_eq (congrArg (y = ·) ?_))
  rw [then_ok]; cases findIn s k l <;> rfl
/-- `d[k] = v` -/
def putD (p : String) (i k v : V) : M V := do let l ← hashedD p i k; fun w s => writeD p i (store (keyText s) k v l) w s
def PutD (p : String) (i k v : V) (w : World) (s : S) (y : R V) : Prop := HashedD p i k w s y fun l s => ∀ r, StoreAt (keyText s) l k v r → WriteD p i r s y
theorem putD_iff {p i k v w s y} : PutD p i k v w s y ↔ y = putD p i k v w s := by unfold putD; rw [bind_run]; exact hashedD_iff fun _ _ => all_store.trans writeD_iff
/-- `self.n`, and which dict it is now -/
def loaded (n : String) : M V := do let _ ← im n; whichM ("self." ++ n)
def Loaded {β : Type} (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := Im s n y fun _ => K (whichD ("self." ++ n) s)
theorem loaded_iff {β : Type} {n w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ i, K i ↔ y = k i s) : Loaded n s y K ↔ y = Then (loaded n w s) k := by
  unfold loaded; rw [bind_run, then_then]; exact im_iff fun _ => h _
/-- `self.n.get(k)`, where none stands for a key that is not there -/
def getK (n : String) (k : V) : M (Option V) := do getD ("self." ++ n) (← loaded n) k
/-- What follows `if k in self.n` for the value v, and what else -/
def GetK {β : Type} (n : String) (k : V) (w : World) (s : S) (y : R β) (Yes : V → S → Prop) (No : S → Prop) : Prop := Loaded n s y fun i => GetD ("self." ++ n) i k w s y Yes No
theorem getK_iff {β : Type} {n k w s} {y : R β} {Yes : V → S → Prop} {No : S → Prop} {p : V → M β} {q : M β} (h1 : ∀ v s, Yes v s ↔ y = p v w s) (h2 : ∀ s, No s ↔ y = q w s) : GetK n k w s y Yes No ↔ y = (do onSome (← getK n k) p q) w s := by
  unfold getK; simp only [bind_run, then_then]
  exact loaded_iff fun i => (getD_iff h1 h2).trans (by rw [bind_run])
/-- `self.n[k] = v` -/
def putK (n : String) (k v : V) : M V := do putD ("self." ++ n) (← loaded n) k v
def PutK (n : String) (k v : V) (w : World) (s : S) (y : R V) : Prop := Loaded n s y fun i => PutD ("self." ++ n) i k v w s y
theorem putK_iff {n k v w s y} : PutK n k v w s y ↔ y = putK n k v w s := by unfold putK; rw [bind_run]; exact loaded_iff fun _ => putD_iff
/-- A KeyError whose one argument is the key itself, which the state shows under a name of its own. Its text, the repr of the key, is made when somebody asks for it, and is empty here. -/
def noKey {β : Type} (k : V) : M β := fun _ s => (.error (builtinX "KeyError" ["LookupError"]), s.put [(cs "the missing key", k)])
def NoKey {β : Type} (k : V) (s : S) (y : R β) : Prop := y = (.error (builtinX "KeyError" ["LookupError"]), s.put [(cs "the missing key", k)])
theorem noKey_iff {β : Type} {k w s} {y : R β} : NoKey k s y ↔ y = noKey k w s := Iff.rfl
def eraseK (f : V → V) (k : V) : List (V × V) → List (V × V) | [] => [] | p :: l => if Dt.Ut.keyEq (f p.1) (f k) = true then l else p :: eraseK f k l
def Erased (f : V → V) (l : List (V × V)) (k : V) (r : List (V × V)) : Prop := (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, ¬Dt.Ut.KeyEq (f q.1) (f k)) → Dt.Ut.KeyEq (f p.1) (f k) → r = a ++ b) ∧ ((∀ q ∈ l, ¬Dt.Ut.KeyEq (f q.1) (f k)) → r = l)
theorem erase_hit {f : V → V} {k} : ∀ {a p b}, (∀ q ∈ a, ¬Dt.Ut.KeyEq (f q.1) (f k)) → Dt.Ut.KeyEq (f p.1) (f k) → eraseK f k (a ++ p :: b) = a ++ b
  | [], p, b, _, m => by show eraseK f k (p :: b) = b; unfold eraseK; rw [if_pos (same_k.1 m)]
  | q :: a, p, b, n, m => by
    show eraseK f k (q :: (a ++ p :: b)) = q :: (a ++ b)
    unfold eraseK; rw [if_neg fun e => n q (by simp) (same_k.2 e), erase_hit (fun z h => n z (by simp [h])) m]
theorem erase_mis {f : V → V} {k} : ∀ {l}, (∀ q ∈ l, ¬Dt.Ut.KeyEq (f q.1) (f k)) → eraseK f k l = l
  | [], _ => rfl
  | q :: l, n => by unfold eraseK; rw [if_neg fun e => n q (by simp) (same_k.2 e), erase_mis fun z h => n z (by simp [h])]
theorem erased_iff {f l k r} : Erased f l k r ↔ r = eraseK f k l := by
  rcases first_or f k l with ⟨a, p, b, rfl, n, m⟩ | n
  · rw [erase_hit n m]
    exact ⟨fun q => q.1 a p b rfl n m, fun q => ⟨fun a' p' b' e n' m' => by rw [q, ← erase_hit n m, e, erase_hit n' m'], fun n' => absurd m (n' p (by simp))⟩⟩
  · rw [erase_mis n]; exact ⟨fun q => q.2 n, fun q => ⟨fun a p b e _ m => absurd m (n p (by rw [e]; simp)), fun _ => q⟩⟩
/-- `del self.n[k]` -/
def delK (n : String) (k : V) : M V := do
  let i ← loaded n
  let l ← hashedD ("self." ++ n) i k
  onSome (← (fun _ s => (.ok (findIn s k l), s) : M (Option V))) (fun _ w s => writeD ("self." ++ n) i (eraseK (keyText s) k l) w s) (noKey k)
def DelK (n : String) (k : V) (w : World) (s : S) (y : R V) : Prop := Loaded n s y fun i => HashedD ("self." ++ n) i k w s y fun l s => FindIn s k l (fun _ => ∀ r, Erased (keyText s) l k r → WriteD ("self." ++ n) i r s y) (NoKey k s y)
theorem delK_iff {n k w s y} : DelK n k w s y ↔ y = delK n k w s := by
  unfold delK; simp only [bind_run]
  refine loaded_iff fun i => hashedD_iff fun l s => (findIn_iff (p := fun _ => writeD ("self." ++ n) i (eraseK (keyText s) k l) w s) (fun _ => by simp only [erased_iff, forall_eq]; exact writeD_iff) (noKey_iff (w := w))).trans (iff_of_eq (congrArg (y = ·) ?_))
  rw [then_ok]; cases findIn s k l <;> rfl

/-! ### `str(v, self._encoding)` and `v.decode(self._encoding, 'replace')` -/
def plainEnc (e : V) : Bool := decide (e = st "ascii") || decide (e = st "utf-8")
/-- `str(v, e)`: bytes of ascii, for one of the two encodings that the class sets; other bytes are an error for ascii. All else is asked. -/
def strIn (v e : V) : M V := match textOf e with
  | none => call "str" [v, e]
  | some _ => match rawOf v with
    | some t => if plainEnc e = true ∧ ∀ c ∈ t, c < 128 then return .str t else if e = st "ascii" then asciiOf v else call "str" [v, e]
    | none => if (textOf v).isSome = true then raise (typeX (cs "decoding str is not supported")) else if known v = true then raise (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf v ++ cs " found"))) else call "str" [v, e]
def StrIn (v e : V) (w : World) (s : S) (y : R V) : Prop := (∀ u, textOf e = some u →
    (∀ t, rawOf v = some t → ((e = st "ascii" ∨ e = st "utf-8") ∧ (∀ c ∈ t, c < 128) → y = (.ok (.str t), s)) ∧ (¬((e = st "ascii" ∨ e = st "utf-8") ∧ ∀ c ∈ t, c < 128) → (e = st "ascii" → AsciiAt v w s y) ∧ (¬e = st "ascii" → y = w.ask "str" [v, e] s))) ∧
    (rawOf v = none → ((textOf v).isSome = true → y = (.error (typeX (cs "decoding str is not supported")), s)) ∧ (¬(textOf v).isSome = true → (known v = true → y = (.error (typeX (cs "decoding to str: need a bytes-like object, " ++ (kindOf v ++ cs " found"))), s)) ∧ (¬known v = true → y = w.ask "str" [v, e] s)))) ∧
  (textOf e = none → y = w.ask "str" [v, e] s)
theorem plainEnc_iff {e} : plainEnc e = true ↔ (e = st "ascii" ∨ e = st "utf-8") := by simp [plainEnc]
theorem strIn_iff {v e w s y} : StrIn v e w s y ↔ y = strIn v e w s := by
  unfold StrIn strIn
  cases textOf e with
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some u =>
    refine Iff.trans ⟨fun q => q.1 u rfl, fun q => ⟨fun _ _ => q, fun e => by cases e⟩⟩ ?_
    dsimp only
    cases rawOf v with
    | some t =>
      refine Iff.trans ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ ?_
      dsimp only; simp only [ite_run, plainEnc_iff]; exact if_iff Iff.rfl (if_iff ascii_iff Iff.rfl)
    | none =>
      refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
      dsimp only; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
/-- `v.decode(e, 'replace')` for the two encodings that the class sets: for ascii U+FFFD stands for each byte above 127; UTF-8 is the codec of UnicodeObj/CodecUtf8.lean. -/
def decodeR (v e : V) : M V := onSome (rawOf v) (fun t => if e = st "ascii" then return .str (t.map fun c => if c < 128 then c else 0xFFFD) else if e = st "utf-8" then (match UnicodeObj.utf8Decode t .replace with | .ok u => return .str u | .error _ => raise badShape) else raise badShape) (method "decode" v [e, st "replace"])
def DecodeR (v e : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun t => (e = st "ascii" → y = (.ok (.str (t.map fun c => if c < 128 then c else 0xFFFD)), s)) ∧ (¬e = st "ascii" →
  (e = st "utf-8" → (∀ u, UnicodeObj.utf8Decode t .replace = .ok u → y = (.ok (.str u), s)) ∧ ((∀ u, UnicodeObj.utf8Decode t .replace ≠ .ok u) → y = (.error badShape, s))) ∧ (¬e = st "utf-8" → y = (.error badShape, s)))) (Method "decode" v [e, st "replace"] [] w s y)
theorem decodeR_iff {v e w s y} : DecodeR v e w s y ↔ y = decodeR v e w s := onSome_iff (fun t => by
  simp only [ite_run]; refine if_iff Iff.rfl (if_iff ?_ Iff.rfl)
  cases UnicodeObj.utf8Decode t .replace with
  | ok u => exact ⟨fun q => q.1 u rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun n => absurd rfl (n u)⟩⟩
  | error x => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩) method_iff

/-! ### _match (:1433-1442) and _new_tag (:1445-1450) -/
/-- `self.mo.group(k)` -/
def group (k : String) : M V := do method "group" (← im "mo") [st k]
def Group (k : String) (w : World) (s : S) (y : R V) : Prop := Im s "mo" y fun m => Method "group" m [st k] [] w s y
theorem group_iff {k w s y} : Group k w s y ↔ y = group k w s := by unfold group; rw [bind_run]; exact im_iff fun _ => method_iff
/-- The debug line of a match: `'\tmatched %r => %r' % (cre.pattern, self.mo.groups())` -/
def matchedMesg (cre : V) : M Unit := do
  let p ← reprV (← method ".pattern" cre [])
  let g ← reprV (← method "groups" (← im "mo") [])
  let _ ← mesg (.str (cs "\tmatched " ++ (p ++ (cs " => " ++ g))))
  pure ()
def matchS (cre x : V) : M V := do
  let m ← method "match" cre [x]
  set "self.mo" m
  if (← im "mo") = .none then pure () else dbg 5 (matchedMesg cre) (pure ())
  return .bool (decide ((← im "mo") ≠ .none))
/-- The match, or None, is kept in self.mo, and the answer is whether there is one; self.mo is read again each time. -/
def MatchAt (cre x : V) (w : World) (s : S) (y : R V) : Prop := Got (Method "match" cre [x] [] w s) y fun m s => ∀ s1, s1 = s.put [(cs "self.mo", m)] → 
  let Ends (s : S) : Prop := Im s "mo" y fun m => (m = .none → y = (.ok (.bool false), s)) ∧ (m ≠ .none → y = (.ok (.bool true), s))
  Im s1 "mo" y fun m => (m = .none → Ends s1) ∧ (¬m = .none → Dbg 5 w s1 y (fun s => Got (Method ".pattern" cre [] [] w s) y fun p s => ReprV w y p s fun p s =>
    Im s "mo" y fun m => Got (Method "groups" m [] [] w s) y fun g s => ReprV w y g s fun g s => On (w.ask "self._mesg" [.str (cs "\tmatched " ++ (p ++ (cs " => " ++ g)))] s) y fun _ s => Ends s) Ends)
theorem dbg_then {β γ : Type} {n w s} {y : R γ} {A B : S → Prop} {a b : M β} {g : β → S → R γ} (h1 : ∀ s, A s ↔ y = Then (a w s) g) (h2 : ∀ s, B s ↔ y = Then (b w s) g) : Dbg n w s y A B ↔ y = Then (dbg n a b w s) g := by
  unfold dbg; simp only [bind_run, then_then]; exact im_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => by rw [ifV_then]; exact ifV_iff h1 h2
theorem matchS_iff {c x w s y} : MatchAt c x w s y ↔ y = matchS c x w s := by
  have ends : ∀ s, (Im s "mo" y fun m => (m = .none → y = (.ok (.bool false), s)) ∧ (m ≠ .none → y = (.ok (.bool true), s))) ↔ y = Then (im "mo" w s) fun m s => (.ok (.bool (decide (m ≠ .none))), s) := fun s => im_iff fun m => by by_cases h : m = .none <;> simp [h]
  unfold matchS MatchAt; simp only [bind_run, forall_eq]
  refine got_iff (fun _ => method_iff) fun m s => ?_
  rw [set_run, then_ok]
  refine im_iff fun m => ?_
  simp only [ite_run, then_ite]
  refine if_iff (ends _) (dbg_then (fun s => ?_) ends)
  unfold matchedMesg; simp only [bind_run, then_then]
  exact got_iff (fun _ => method_iff) fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => on_iff fun _ s => ends s
def newTag : M V := do
  let p ← im "tagpre"
  let n ← strN (← im "tagnum")
  let tag ← addM p (← bytesIn (.str n) (← im "_encoding"))
  set "self.tagnum" (← addM (← im "tagnum") (.int 1))
  let _ ← putK "tagged_commands" tag .none
  return tag
/-- The tag is tagpre with the number, which goes up by one; the tag is a key of tagged_commands, with None. -/
def NewTagAt (w : World) (s : S) (y : R V) : Prop := Im s "tagpre" y fun p => Im s "tagnum" y fun n => StrN n w s y fun n s => Im s "_encoding" y fun e => Got (BytesIn (.str n) e w s) y fun b s => Got (AddAt p b w s) y fun tag s =>
  Im s "tagnum" y fun n => Got (AddAt n (.int 1) w s) y fun n s => Got (PutK "tagged_commands" tag .none w (s.put [(cs "self.tagnum", n)])) y fun _ s => y = (.ok tag, s)
theorem newTag_iff {w s y} : NewTagAt w s y ↔ y = newTag w s := by
  unfold newTag; simp only [bind_run]
  refine im_iff fun _ => im_iff fun _ => strN_iff fun _ _ => im_iff fun _ => got_iff (fun _ => bytesIn_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => add_iff) fun _ s => ?_
  rw [set_run, then_ok]; exact got_iff (fun _ => putK_iff) fun _ _ => Iff.rfl

/-! ### _get_line (:1414-1430) -/
/-- `line.endswith(b'\r\n')` -/
def crlfEnd (v : V) : M V := onSome (rawOf v) (fun t => return .bool (decide (cs "\r\n" <:+ t))) (if (textOf v).isSome = true then raise (typeX (cs "endswith first arg must be str or a tuple of str, not bytes")) else method "endswith" v [bytesV (cs "\r\n")])
def CrlfEnd (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun t => ((∃ a, t = a ++ [13, 10]) → y = (.ok (.bool true), s)) ∧ (¬(∃ a, t = a ++ [13, 10]) → y = (.ok (.bool false), s)))
  (((textOf v).isSome = true → y = (.error (typeX (cs "endswith first arg must be str or a tuple of str, not bytes")), s)) ∧ (¬(textOf v).isSome = true → Method "endswith" v [bytesV (cs "\r\n")] [] w s y))
theorem crlfEnd_iff {v w s y} : CrlfEnd v w s y ↔ y = crlfEnd v w s := onSome_iff (fun t => by
  have : (∃ a, t = a ++ [13, 10]) ↔ cs "\r\n" <:+ t := ⟨fun ⟨a, e⟩ => ⟨a, e.symm⟩, fun ⟨a, e⟩ => ⟨a, e.symm⟩⟩
  rw [this]; by_cases h : cs "\r\n" <:+ t <;> simp [h, pure_run]) (by rw [ite_run]; exact if_iff Iff.rfl method_iff)
def lastTwo {α : Type} (l : List α) : List α := l.take (l.length - 2)
def abortWith (lead : String) (v : V) : M V := do let t ← pctM (reprV) v; raise (abortX (cs lead ++ t))
def AbortWith (lead : String) (v : V) (w : World) (s : S) (y : R V) : Prop := PctAt (fun v K => ReprV w y v s K) v s y fun t s => y = (.error (abortX (cs lead ++ t)), s)
theorem abortWith_iff {l v w s y} : AbortWith l v w s y ↔ y = abortWith l v w s := by unfold abortWith; rw [bind_run]; exact pctM_iff (fun v K k h => reprV_iff v s K k h) fun _ _ => Iff.rfl
def getLine : M V := do
  let line ← call "self.readline"
  ifV line (do ifV (← crlfEnd line) (do let l ← sliceOf line "[:-2]" lastTwo; let _ ← noted "< " l; return l) (abortWith "socket error: unterminated line: " line)) (raise (abortX (cs "socket error: EOF")))
def GetLineAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.readline" [] s) y fun line s => IfV line w s y
  (fun s => Got (CrlfEnd line w s) y fun e s => IfV e w s y (fun s => Got (SliceOf line "[:-2]" lastTwo w s) y fun l s => Got (Noted "< " l w s) y fun _ s => y = (.ok l, s)) fun s => AbortWith "socket error: unterminated line: " line w s y)
  fun s => y = (.error (abortX (cs "socket error: EOF")), s)
theorem getLine_iff {w s y} : GetLineAt w s y ↔ y = getLine w s := by
  unfold getLine; simp only [bind_run]
  exact on_iff fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => crlfEnd_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => noted_iff) fun _ _ => Iff.rfl) fun _ => abortWith_iff) fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
