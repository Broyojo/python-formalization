import PyLean.TextLibs.Xs.Dispatch

/-! Lib/xmlrpc/server.py: SimpleXMLRPCRequestHandler (:424-567), with the laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

abbrev hd (n : String) : M V := ownA n "SimpleXMLRPCRequestHandler"
abbrev Hd {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s n "SimpleXMLRPCRequestHandler" y K
/-- Calls one after another, whose answers are not looked at -/
def askAll : List (String × List V) → M V | [] => return .none | (f, a) :: l => do let _ ← call f a; askAll l
/-- The same, and K behind the last one -/
def Asks {β : Type} (w : World) (y : R β) (K : S → Prop) : List (String × List V) → S → Prop | [], s => K s | (f, a) :: l, s => On (w.ask f a s) y fun _ s => Asks w y K l s
theorem asks_iff {β : Type} {w} {y : R β} {K : S → Prop} {k : S → R β} (h : ∀ s, K s ↔ y = k s) : ∀ l s, Asks w y K l s ↔ y = Then (askAll l w s) fun _ s => k s
  | [], s => h s
  | (f, a) :: l, s => by unfold Asks askAll; rw [bind_run, then_then]; exact on_iff fun _ _ => asks_iff h l _
def header (n v : String) : String × List V := ("self.send_header", [st n, st v])
def ended_ : String × List V := ("self.end_headers", [])

/-! ### accept_encodings (:448-457) -/
def space (c : Nat) : Bool := UnicodeObj.isSpace c
def skipS (t : T) : T := t.dropWhile space
def nameChar (c : Nat) : Bool := !space c && decide (c ≠ 59)
def numChar (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57) || decide (c = 46)
/-- `(;\s* q \s*=\s* ([0-9\.]+))?`, at the head of t -/
def weight (t : T) : Option T := match t with
  | 59 :: t => match skipS t with
    | q :: t => if q = 113 ∨ q = 81 then (match skipS t with
      | 61 :: t => if (skipS t).takeWhile numChar = [] then none else some ((skipS t).takeWhile numChar)
      | _ => none) else none
    | [] => none
  | _ => none
/-- `aepattern.match(t)`: its groups 1 and 3 -/
def coding (t : T) : Option (T × Option T) := if (skipS t).takeWhile nameChar = [] then none else some ((skipS t).takeWhile nameChar, weight (skipS ((skipS t).dropWhile nameChar)))
def Spaces (a : T) : Prop := ∀ c ∈ a, space c = true
def Stops (p : Nat → Bool) (r : T) : Prop := ∀ c, r.head? = some c → p c = false
/-- t is a ';', a q or Q, a '=' and the longest text v of digits and points, with whitespace between them, and any rest. -/
def Weighs (t v : T) : Prop := ∃ (a : T) (q : Nat) (b c r : T), t = 59 :: (a ++ q :: (b ++ 61 :: (c ++ (v ++ r)))) ∧ Spaces a ∧ Spaces b ∧ Spaces c ∧ (q = 113 ∨ q = 81) ∧ v ≠ [] ∧ (∀ d ∈ v, numChar d = true) ∧ Stops numChar r
/-- t is whitespace, the name n without whitespace and ';', whitespace, and the rest u, which begins with neither. -/
def Named (t n u : T) : Prop := ∃ a b : T, t = a ++ (n ++ (b ++ u)) ∧ Spaces a ∧ Spaces b ∧ n ≠ [] ∧ (∀ d ∈ n, nameChar d = true) ∧ Stops nameChar (b ++ u) ∧ Stops space u
theorem cut_ {p : Nat → Bool} : ∀ {a r : T}, (∀ c ∈ a, p c = true) → Stops p r → (a ++ r).takeWhile p = a ∧ (a ++ r).dropWhile p = r
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], c :: r, _, h => by have := h c rfl; simp [List.takeWhile, List.dropWhile, this]
  | c :: a, r, h, k => by
    have := h c (by simp); have ih := cut_ (a := a) (r := r) (fun d hd => h d (by simp [hd])) k
    simp only [List.cons_append, List.takeWhile, List.dropWhile, this, ih.1, ih.2, and_self]
theorem whole {p : Nat → Bool} : ∀ t : T, t = t.takeWhile p ++ t.dropWhile p ∧ (∀ c ∈ t.takeWhile p, p c = true) ∧ Stops p (t.dropWhile p)
  | [] => ⟨rfl, by simp, fun _ h => by cases h⟩
  | c :: t => by
    have ih := whole (p := p) t
    by_cases h : p c = true
    · simp only [List.takeWhile, List.dropWhile, h]; exact ⟨by rw [List.cons_append, ← ih.1], fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ h) (ih.2.1 d), ih.2.2⟩
    · have h : p c = false := by simpa using h
      simp only [List.takeWhile, List.dropWhile, h]; exact ⟨rfl, by simp, fun d hd => by cases hd; exact h⟩
theorem stops_space {c : Nat} {r : T} (h : space c = false) : Stops space (c :: r) := fun _ e => by cases e; exact h
theorem num_stop {v r : T} (h : v ≠ []) (k : ∀ d ∈ v, numChar d = true) : Stops space (v ++ r) := fun c e => by
  cases v with
  | nil => exact absurd rfl h
  | cons d v =>
    cases e; have := k c (by simp)
    unfold numChar at this; simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    have lt : c < 58 := by omega
    have ge : 46 ≤ c := by omega
    have all : ∀ c, c < 58 → 46 ≤ c → space c = false := by decide +kernel
    exact all c lt ge
theorem weighs_some {t v : T} : Weighs t v → weight t = some v := by
  rintro ⟨a, q, b, c, r, rfl, ha, hb, hc, hq, hv, hd, hr⟩
  have sq : space q = false := by rcases hq with rfl | rfl <;> decide +kernel
  have e1 : skipS (a ++ q :: (b ++ 61 :: (c ++ (v ++ r)))) = q :: (b ++ 61 :: (c ++ (v ++ r))) := (cut_ ha (stops_space sq)).2
  have e2 : skipS (b ++ 61 :: (c ++ (v ++ r))) = 61 :: (c ++ (v ++ r)) := (cut_ hb (stops_space (by decide +kernel))).2
  have e3 : skipS (c ++ (v ++ r)) = v ++ r := (cut_ hc (num_stop hv hd)).2
  unfold weight; simp only [e1, if_pos hq, e2, e3, (cut_ hd hr).1, if_neg hv]
theorem some_weighs {t v : T} (h : weight t = some v) : Weighs t v := by
  unfold weight at h
  split at h
  · rename_i t
    have w1 := whole (p := space) t
    split at h
    · rename_i q t2 e1
      by_cases hq : q = 113 ∨ q = 81
      · rw [if_pos hq] at h
        have w2 := whole (p := space) t2
        split at h
        · rename_i t3 e2
          have w3 := whole (p := space) t3
          have w4 := whole (p := numChar) (skipS t3)
          split at h
          · cases h
          · rename_i hv
            cases h
            refine ⟨_, q, _, _, _, ?_, w1.2.1, w2.2.1, w3.2.1, hq, hv, w4.2.1, w4.2.2⟩
            have k3 : t3 = t3.takeWhile space ++ ((skipS t3).takeWhile numChar ++ (skipS t3).dropWhile numChar) := by rw [← w4.1]; exact w3.1
            have k2 : t2 = t2.takeWhile space ++ 61 :: t3 := by rw [← e2]; exact w2.1
            have k1 : t = t.takeWhile space ++ q :: t2 := by rw [← e1]; exact w1.1
            rw [← k3, ← k2, ← k1]
        · cases h
      · rw [if_neg hq] at h; cases h
    · cases h
  · cases h
theorem named_coding {t n u : T} : Named t n u → coding t = some (n, weight u) := by
  rintro ⟨a, b, rfl, ha, hb, hn, hd, hs, hu⟩
  have s1 : Stops space (n ++ (b ++ u)) := fun c e => by
    cases n with
    | nil => exact absurd rfl hn
    | cons d n => cases e; have := hd c (by simp); unfold nameChar at this; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
  have e1 : skipS (a ++ (n ++ (b ++ u))) = n ++ (b ++ u) := (cut_ ha s1).2
  unfold coding; rw [e1, (cut_ hd hs).1, (cut_ hd hs).2, if_neg hn]; rw [show skipS (b ++ u) = u from (cut_ hb hu).2]
theorem coding_named {t n q} (h : coding t = some (n, q)) : ∃ u, Named t n u ∧ q = weight u := by
  unfold coding at h
  split at h
  · cases h
  · rename_i hn
    cases h
    have w1 := whole (p := space) t
    have w2 := whole (p := nameChar) (skipS t)
    have w3 := whole (p := space) ((skipS t).dropWhile nameChar)
    exact ⟨_, ⟨_, _, by rw [← w3.1, ← w2.1]; exact w1.1, w1.2.1, w3.2.1, hn, w2.2.1, by rw [← w3.1]; exact w2.2.2, w3.2.2⟩, rfl⟩
def one_ : V := cls "1.0"
/-- What one part of the header does to the dict r -/
def weightV (q : Option T) : M V := match q with | some v => call "float" [.str v] | none => return one_
def acceptOne (e : T) (r : List (V × V)) : M (List (V × V)) := match coding e with
  | none => return r
  | some (n, q) => do let v ← weightV q; return store id (.str n) v r
/-- A part with a name stores its weight, float of the text behind `;q=`, or 1.0 without one, under the name; a part without a name is passed over. -/
def AcceptOne (w : World) (e : T) (r : List (V × V)) (s : S) (y : R (List (V × V))) : Prop := (∀ n u, Named e n u →
    (∀ v, Weighs u v → On (w.ask "float" [.str v] s) y fun v s => ∀ r', StoreAt id r (.str n) v r' → y = (.ok r', s)) ∧ ((¬∃ v, Weighs u v) → ∀ r', StoreAt id r (.str n) (cls "1.0") r' → y = (.ok r', s))) ∧
  ((¬∃ n u, Named e n u) → y = (.ok r, s))
theorem all_storeR {f k v l s} {y : R (List (V × V))} : (∀ r, StoreAt f l k v r → y = (.ok r, s)) ↔ y = (.ok (store f k v l), s) := all_store (P := fun r => y = (.ok r, s))
theorem acceptOne_iff {w e r s y} : AcceptOne w e r s y ↔ y = acceptOne e r w s := by
  unfold acceptOne
  cases h : coding e with
  | none => exact ⟨fun q => q.2 fun ⟨n, u, k⟩ => (by rw [named_coding k] at h; cases h), fun q => ⟨fun n u k => (by rw [named_coding k] at h; cases h), fun _ => q⟩⟩
  | some p =>
    obtain ⟨n, q⟩ := p
    obtain ⟨u, hu, e1⟩ := coding_named h
    have key : ((∀ v, Weighs u v → On (w.ask "float" [.str v] s) y fun v s => ∀ r', StoreAt id r (.str n) v r' → y = (.ok r', s)) ∧ ((¬∃ v, Weighs u v) → ∀ r', StoreAt id r (.str n) (cls "1.0") r' → y = (.ok r', s))) ↔
        y = (do let v ← weightV q; return store id (.str n) v r : M (List (V × V))) w s := by
      cases q with
      | some v =>
        have hv := some_weighs e1.symm
        rw [bind_run]
        refine Iff.trans ⟨fun g => g.1 v hv, fun g => ⟨fun v' hv' => ?_, fun g' => absurd ⟨v, hv⟩ g'⟩⟩ (on_iff fun _ _ => all_storeR)
        have := (weighs_some hv').symm.trans e1.symm; cases this; exact g
      | none => exact Iff.trans ⟨fun g => g.2 fun ⟨v, hv⟩ => (by rw [weighs_some hv] at e1; cases e1), fun g => ⟨fun v hv => (by rw [weighs_some hv] at e1; cases e1), fun _ => g⟩⟩ all_storeR
    refine Iff.trans ⟨fun g => g.1 n u hu, fun g => ⟨fun n' u' h' => ?_, fun g' => absurd ⟨n, u, hu⟩ g'⟩⟩ key
    have e2 := (named_coding h').symm.trans h
    injection e2 with e2; injection e2 with e3 e4; subst e3
    have same : ∀ v, Weighs u' v ↔ Weighs u v := fun v => ⟨fun k => some_weighs (e1 ▸ e4 ▸ weighs_some k), fun k => some_weighs (by rw [e4, e1]; exact weighs_some k)⟩
    simp only [same]; exact g
def overT (l : List T) (r : List (V × V)) : M (List (V × V)) := match l with | [] => return r | e :: l => do overT l (← acceptOne e r)
def OverT (w : World) (y : R V) : List T → List (V × V) → S → Prop | [], r, s => y = (.ok (dictV r), s) | e :: l, r, s => Got (AcceptOne w e r s) y fun r s => OverT w y l r s
theorem overT_iff {w y} : ∀ l r s, OverT w y l r s ↔ y = Then (overT l r w s) fun r s => (.ok (dictV r), s)
  | [], _, _ => Iff.rfl
  | e :: l, r, s => by unfold OverT overT; rw [bind_run, then_then]; exact got_iff (fun _ => acceptOne_iff) fun _ _ => overT_iff l _ _
/-- `h.get(name, default)` of the headers, which are no plain dict -/
def fromHeaders (h : V) (args : List V) : M V := if (pairsOf h).isSome = true then raise badShape else method "get" h args
def FromHeaders (h : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := ((pairsOf h).isSome = true → y = (.error badShape, s)) ∧ (¬(pairsOf h).isSome = true → Method "get" h args [] w s y)
theorem fromHeaders_iff {h a w s y} : FromHeaders h a w s y ↔ y = fromHeaders h a w s := by unfold fromHeaders; rw [ite_run]; exact if_iff Iff.rfl method_iff
def allTexts : List V → Option (List T) | [] => some [] | v :: l => match textOf v, allTexts l with | some t, some r => some (t :: r) | _, _ => none
theorem allTexts_iff : ∀ {l r}, allTexts l = some r ↔ l = r.map V.str
  | [], r => by cases r <;> simp [allTexts]
  | v :: l, r => by
    unfold allTexts
    have ih := @allTexts_iff l
    cases r with
    | nil => cases textOf v <;> cases allTexts l <;> simp
    | cons t r =>
      constructor
      · intro h; split at h
        · rename_i t' r' h1 h2; cases h; rw [ih.1 h2]; cases v <;> cases h1; rfl
        · cases h
      · intro h; cases h; rw [ih.2 rfl]; rfl
/-- `v.split(",")`: an object is asked, for a list of texts -/
def splitM (v : V) : M (List T) := match textOf v with
  | some t => return Dt.splitC 44 t
  | none => if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else do
    match (listOf (← method "split" v [st ","])).bind allTexts with
    | some l => return l
    | none => raise badShape
def SplitAt (v : V) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := (∀ t, textOf v = some t → ∀ l, Dt.Parts 44 t l → K l s) ∧ (textOf v = none → ((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧
  (¬(rawOf v).isSome = true → Got (Method "split" v [st ","] [] w s) y fun r s => (∀ l : List T, listOf r = some (l.map V.str) → K l s) ∧ ((¬∃ l : List T, listOf r = some (l.map V.str)) → y = (.error badShape, s))))
theorem split_iff {v w s y K} {k : List T → S → R V} (h : ∀ l s, K l s ↔ y = k l s) : SplitAt v w s y K ↔ y = Then (splitM v w s) k := by
  refine (optR_iff (p := fun t => k (Dt.splitC 44 t) s) (q := Then ((if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else do
      match (listOf (← method "split" v [st ","])).bind allTexts with
      | some l => return l
      | none => raise badShape : M (List T)) w s) k) (fun t => ?_) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · exact ⟨fun q => (h _ _).1 (q _ (Dt.parts_iff.2 rfl)), fun q l e => by rw [Dt.parts_iff.1 e]; exact (h _ _).2 q⟩
  · rw [ite_run, then_ite]
    refine if_iff Iff.rfl ?_
    rw [bind_run, then_then]
    refine got_iff (fun _ => method_iff) fun r s => ?_
    have e : ∀ l : List T, listOf r = some (l.map V.str) ↔ (listOf r).bind allTexts = some l := fun l => by
      cases listOf r with
      | none => simp
      | some a => simp only [Option.bind_some, allTexts_iff, Option.some.injEq]
    simp only [e]
    cases (listOf r).bind allTexts with
    | some l => exact ⟨fun q => (h _ _).1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact (h _ _).2 q), fun n => absurd ⟨l, rfl⟩ n⟩⟩
    | none => exact ⟨fun q => q.2 (by rintro ⟨_, e⟩; cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  · unfold splitM; cases textOf v <;> rfl
def acceptEncodings : M V := do
  let ae ← fromHeaders (← hd "self.headers") [st "Accept-Encoding", st ""]
  return dictV (← overT (← splitM ae) [])
/-- A new dict of the parts of the header between the commas. -/
def AcceptAt (w : World) (s : S) (y : R V) : Prop := Hd s "self.headers" y fun h => Got (FromHeaders h [st "Accept-Encoding", st ""] w s) y fun ae s => SplitAt ae w s y fun l s => OverT w y l [] s
theorem accept_iff {w s y} : AcceptAt w s y ↔ y = acceptEncodings w s := by
  unfold acceptEncodings; simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => fromHeaders_iff) fun ae s => split_iff fun l s => overT_iff l [] s

/-! ### is_rpc_path_valid (:459-464) -/
/-- The same object on both sides: a list or a tuple does not ask `==` for it. A float is known by its bits, so that a nan is in a list that has it. -/
def sameO (a b : V) : Bool := match a, b with | .obj n, .obj m => decide (n = m) | a, b => (Dt.Ut.fltOf b).isSome && decide (a = b)
def anyEq (v : V) : List V → M V | [] => return .bool false | x :: l => if sameO x v = true then return .bool true else do ifV (← cmpM .eq x v) (return .bool true) (anyEq v l)
def AnyEq (v : V) (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok (.bool false), s) | x :: l, s => ((∃ n, x = .obj n ∧ v = .obj n) ∨ ((Dt.Ut.fltOf v).isSome = true ∧ x = v) → y = (.ok (.bool true), s)) ∧ (¬((∃ n, x = .obj n ∧ v = .obj n) ∨ ((Dt.Ut.fltOf v).isSome = true ∧ x = v)) → Got (CmpAt .eq x v w s) y fun r s => IfV r w s y (fun s => y = (.ok (.bool true), s)) (AnyEq v w y l))
theorem anyEq_iff {v w y} : ∀ l s, AnyEq v w y l s ↔ y = anyEq v l w s
  | [], _ => Iff.rfl
  | x :: l, s => by
    have e : ((∃ n, x = .obj n ∧ v = .obj n) ∨ ((Dt.Ut.fltOf v).isSome = true ∧ x = v)) ↔ sameO x v = true := by
      constructor
      · rintro (⟨n, rfl, rfl⟩ | ⟨h, rfl⟩)
        · simp [sameO]
        · unfold sameO; split
          · simp
          · simp [h]
      · intro h; unfold sameO at h; split at h
        · rename_i n m; exact .inl ⟨n, rfl, by rw [of_decide_eq_true h]⟩
        · rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact .inr h
    unfold AnyEq anyEq; rw [ite_run, e]
    exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) (anyEq_iff l))
/-- The class of the left operand in the message of str: the name of the type of an object, which the state has, cut at 100 bytes -/
def leftName (v : V) (s : S) : T := match v with
  | .obj n => ((UnicodeObj.CodecsPy.cutUtf8 100 ((match s.attrs (cs "type of " ++ Bd.num n) with | some (.str t) => t | _ => cs "object").map Char.ofNat)).map Char.toNat)
  | v => kindOf v
def leftX (n : T) : X := typeX (cs "'in <string>' requires string as left operand, not " ++ n)
def noBox (c : V) : X := typeX (cs "argument of type '" ++ (kindOf c ++ cs "' is not a container or iterable"))
def noByte : X := builtinX "ValueError" [] (cs "byte must be in range(0, 256)")
def noRaw (v : V) : X := typeX (cs "a bytes-like object is required, not '" ++ (kindOf v ++ cs "'"))
/-- `v in c` for the bytes t of c (Objects/bytes_methods.c:641-656): a number is one byte, bytes are a part; an object is asked by the call as a whole. -/
def inRaw (v c : V) (t : T) : M V := match numOf v with
  | some i => if 0 ≤ i ∧ i < 256 then return .bool (decide (∃ b ∈ t, (b : Int) = i)) else raise noByte
  | none => match rawOf v with
    | some u => return .bool (decide (u <:+: t))
    | none => if known v = true then raise (noRaw v) else call "in" [v, c]
def InRaw (v c : V) (t : T) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → (0 ≤ i ∧ i < 256 → ((∃ b ∈ t, (b : Int) = i) → y = (.ok (.bool true), s)) ∧ (¬(∃ b ∈ t, (b : Int) = i) → y = (.ok (.bool false), s))) ∧ (¬(0 ≤ i ∧ i < 256) → y = (.error noByte, s))) ∧
  (numOf v = none → (∀ u, rawOf v = some u → (u <:+: t → y = (.ok (.bool true), s)) ∧ (¬u <:+: t → y = (.ok (.bool false), s))) ∧ (rawOf v = none → (known v = true → y = (.error (noRaw v), s)) ∧ (¬known v = true → y = w.ask "in" [v, c] s)))
theorem yes_no {p : Prop} [Decidable p] {s : S} {y : R V} : ((p → y = (.ok (.bool true), s)) ∧ (¬p → y = (.ok (.bool false), s))) ↔ y = (.ok (.bool (decide p)), s) := by by_cases h : p <;> simp [h]
theorem inRaw_iff {v c t w s y} : InRaw v c t w s y ↔ y = inRaw v c t w s := by
  have r : ((∀ u, rawOf v = some u → (u <:+: t → y = (.ok (.bool true), s)) ∧ (¬u <:+: t → y = (.ok (.bool false), s))) ∧ (rawOf v = none → (known v = true → y = (.error (noRaw v), s)) ∧ (¬known v = true → y = w.ask "in" [v, c] s))) ↔
      y = (match rawOf v with | some u => return .bool (decide (u <:+: t)) | none => if known v = true then raise (noRaw v) else call "in" [v, c] : M V) w s :=
    (optR_iff (p := fun u => (.ok (.bool (decide (u <:+: t))), s)) (q := (if known v = true then raise (noRaw v) else call "in" [v, c] : M V) w s) (fun _ => yes_no) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) (by cases rawOf v <;> rfl)))
  refine (optR_iff (p := fun i => (if 0 ≤ i ∧ i < 256 then return .bool (decide (∃ b ∈ t, (b : Int) = i)) else raise noByte : M V) w s) (fun i => ?_) r).trans (iff_of_eq (congrArg (y = ·) (by unfold inRaw; cases numOf v <;> rfl)))
  rw [ite_run]; exact if_iff yes_no Iff.rfl
/-- `v in c`: a list or a tuple by ==; a dict by its keys, after the hash of v; bytes and a bytearray by a byte or a part; a text by its parts, where an instance of a subclass of str is its text; None and a number, a float among them, are a TypeError; an object is asked. -/
def inM (v c : V) : M V := match (match listOf c with | some l => some l | none => tupleOf c) with
  | some l => anyEq v l
  | none => match pairsOf c with
    | some l => do let _ ← hashAs "dict key" v; fun _ s => (.ok (.bool (findIn s v l).isSome), s)
    | none => match rawOf c with
      | some t => inRaw v c t
      | none => match textOf c with
        | some u => fun _ s => (match textOf (keyText s v) with
          | some t => (.ok (.bool (decide (t <:+: u))), s)
          | none => (.error (leftX (leftName v s)), s))
        | none => if known c = true then raise (noBox c) else do ifV (← call "in" [v, c]) (return .bool true) (return .bool false)
def InAt (v c : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, listOf c = some l ∨ (listOf c = none ∧ tupleOf c = some l) → AnyEq v w y l s) ∧ (listOf c = none → tupleOf c = none →
  (∀ l, pairsOf c = some l → Got (HashAs "dict key" v w s) y fun _ s => FindIn s v l (fun _ => y = (.ok (.bool true), s)) (y = (.ok (.bool false), s))) ∧ (pairsOf c = none →
  (∀ t, rawOf c = some t → InRaw v c t w s y) ∧ (rawOf c = none →
  (∀ u, textOf c = some u → (∀ t, textOf (keyText s v) = some t → (t <:+: u → y = (.ok (.bool true), s)) ∧ (¬t <:+: u → y = (.ok (.bool false), s))) ∧ (textOf (keyText s v) = none → y = (.error (leftX (leftName v s)), s))) ∧ (textOf c = none →
  (known c = true → y = (.error (noBox c), s)) ∧ (¬known c = true → On (w.ask "in" [v, c] s) y fun r s => IfV r w s y (fun s => y = (.ok (.bool true), s)) fun s => y = (.ok (.bool false), s))))))
theorem in_iff {v c w s y} : InAt v c w s y ↔ y = inM v c w s := by
  unfold InAt inM
  cases hl : listOf c with
  | some l => exact ⟨fun q => (anyEq_iff _ _).1 (q.1 l (.inl rfl)), fun q => ⟨fun l' h => (by rcases h with h | h; cases h; exact (anyEq_iff _ _).2 q; cases h.1), fun h => by cases h⟩⟩
  | none => cases ht : tupleOf c with
    | some l => exact ⟨fun q => (anyEq_iff _ _).1 (q.1 l (.inr ⟨rfl, rfl⟩)), fun q => ⟨fun l' h => (by rcases h with h | h; cases h; cases h.2; exact (anyEq_iff _ _).2 q), fun _ h => by cases h⟩⟩
    | none =>
      refine Iff.trans ⟨fun q => q.2 rfl rfl, fun q => ⟨fun l' h => (by rcases h with h | h; cases h; cases h.2), fun _ _ => q⟩⟩ ?_
      cases pairsOf c with
      | some l =>
        refine Iff.trans ⟨fun q => q.1 l rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ ?_
        dsimp only; rw [bind_run]
        refine got_iff (fun _ => hashAs_iff) fun _ s => (findIn_iff (p := fun _ => (.ok (.bool true), s)) (q := (.ok (.bool false), s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
        cases findIn s v l <;> rfl
      | none =>
        refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
        cases rawOf c with
        | some t => exact Iff.trans ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ inRaw_iff
        | none =>
          refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
          cases textOf c with
          | some u =>
            refine Iff.trans ⟨fun q => q.1 u rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ ?_
            dsimp only
            cases textOf (keyText s v) with
            | some t => exact Iff.trans ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ yes_no
            | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
          | none =>
            refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ ?_
            dsimp only; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl)
def pathValid : M V := do ifV (← hd "self.rpc_paths") (do let p ← hd "self.path"; inM p (← hd "self.rpc_paths")) (return .bool true)
/-- `self.path in self.rpc_paths`; without paths every one is right. -/
def PathValidAt (w : World) (s : S) (y : R V) : Prop := Hd s "self.rpc_paths" y fun c => IfV c w s y (fun s => Hd s "self.path" y fun p => Hd s "self.rpc_paths" y fun c => InAt p c w s y) fun s => y = (.ok (.bool true), s)
theorem pathValid_iff {w s y} : PathValidAt w s y ↔ y = pathValid w s := by unfold pathValid; rw [bind_run]; exact own_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact own_iff fun _ => own_iff fun _ => in_iff) fun _ => Iff.rfl

/-! ### report_404, log_request and decode_request_content (:537-567) -/
def notFound : List (String × List V) := [("self.send_response", [.int 404]), header "Content-type" "text/plain", header "Content-length" "12", ended_]
/-- `self.wfile.write(v)`, and None -/
def writeOut (v : V) : M V := do let _ ← method "write" (← hd "self.wfile") [v]; return .none
def WriteOut (v : V) (w : World) (y : R V) (s : S) : Prop := Hd s "self.wfile" y fun f => Got (Method "write" f [v] [] w s) y fun _ s => y = (.ok .none, s)
theorem writeOut_iff {v w s y} : WriteOut v w y s ↔ y = writeOut v w s := by unfold writeOut; simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def report404 : M V := do let _ ← askAll notFound; writeOut (bytesV (cs "No such page"))
def Report404At (w : World) (s : S) (y : R V) : Prop := Asks w y (WriteOut (bytesV (cs "No such page")) w y) [("self.send_response", [.int 404]), ("self.send_header", [st "Content-type", st "text/plain"]), ("self.send_header", [st "Content-length", st "12"]), ("self.end_headers", [])] s
theorem report404_iff {w s y} : Report404At w s y ↔ y = report404 w s := by unfold report404; rw [bind_run]; exact asks_iff (fun _ => writeOut_iff) _ _
def logRequest (code size : V) : M V := do ifV (← method ".logRequests" (← hd "self.server") []) (do let _ ← call "BaseHTTPRequestHandler.log_request" [me, code, size]; return .none) (return .none)
/-- Only when logRequests of the server is true, the method of the base class is called with both. -/
def LogRequestAt (code size : V) (w : World) (s : S) (y : R V) : Prop := Hd s "self.server" y fun v => Got (Method ".logRequests" v [] [] w s) y fun l s => IfV l w s y (fun s => On (w.ask "BaseHTTPRequestHandler.log_request" [me, code, size] s) y fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem logRequest_iff {c z w s y} : LogRequestAt c z w s y ↔ y = logRequest c z w s := by
  unfold logRequest; simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- `v.lower()`: of a text of ascii characters computed, else asked -/
def lowerM (v : V) : M V := match textOf v with
  | some t => if t.all (fun c => decide (c < 128)) = true then return .str (t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) else call "lower" [v]
  | none => if (rawOf v).isSome = true then raise badShape else method "lower" v []
def LowerAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → ((∀ c ∈ t, c < 128) → y = (.ok (.str (t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)), s)) ∧ (¬(∀ c ∈ t, c < 128) → y = w.ask "lower" [v] s)) ∧
  (textOf v = none → ((rawOf v).isSome = true → y = (.error badShape, s)) ∧ (¬(rawOf v).isSome = true → Method "lower" v [] [] w s y))
theorem lower_iff {v w s y} : LowerAt v w s y ↔ y = lowerM v w s := by
  refine (optR_iff (p := fun t => (if t.all (fun c => decide (c < 128)) = true then return .str (t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) else call "lower" [v] : M V) w s) (q := (if (rawOf v).isSome = true then raise badShape else method "lower" v [] : M V) w s)
    (fun t => ?_) (by rw [ite_run]; exact if_iff Iff.rfl method_iff)).trans (iff_of_eq (congrArg (y = ·) (by unfold lowerM; cases textOf v <;> rfl)))
  have : (∀ c ∈ t, c < 128) ↔ t.all (fun c => decide (c < 128)) = true := by simp
  rw [ite_run, this]; exact if_iff Iff.rfl Iff.rfl
/-- `send_response(code, text)`, the length 0 and the end of the headers; None -/
def refuse (code : Int) (t : T) : M V := askAll [("self.send_response", [.int code, .str t]), header "Content-length" "0", ended_]
def Refuse (code : Int) (t : T) (w : World) (y : R V) (s : S) : Prop := Asks w y (fun s => y = (.ok .none, s)) [("self.send_response", [.int code, .str t]), ("self.send_header", [st "Content-length", st "0"]), ("self.end_headers", [])] s
theorem refuse_iff {c t w s y} : Refuse c t w y s ↔ y = refuse c t w s := by
  refine (asks_iff (k := fun s => (.ok .none, s)) (fun _ => Iff.rfl) _ _).trans (iff_of_eq (congrArg (y = ·) ?_))
  show Then (askAll _ w s) _ = askAll _ w s
  simp only [askAll, bind_run, then_then]; rfl
def unknownCoding (e : V) : M V := do let t ← Dt.pctR e; refuse 501 (cs "encoding " ++ (t ++ cs " not supported"))
def UnknownCoding (e : V) (w : World) (y : R V) (s : S) : Prop := Dt.PctR e w s y fun t s => Refuse 501 (cs "encoding " ++ (t ++ cs " not supported")) w y s
theorem unknownCoding_iff {e w y s} : UnknownCoding e w y s ↔ y = unknownCoding e w s := by
  unfold unknownCoding; rw [bind_run]; exact Dt.pctM_iff (f := Dt.reprM) (F := fun v K => Dt.Repr v w s y K) (fun _ _ _ h => Dt.repr_iff h) fun _ _ => refuse_iff
def gunzip (data e : V) : M V := tryX (call "gzip_decode" [data]) ["NotImplementedError", "ValueError"] fun x => if x.is "NotImplementedError" = true then unknownCoding e else refuse 400 (cs "error decoding gzip content")
def Gunzip (data e : V) (w : World) (y : R V) (s : S) : Prop := Or (w.ask "gzip_decode" [data] s) ["NotImplementedError", "ValueError"] y (fun x s => (x.is "NotImplementedError" = true → UnknownCoding e w y s) ∧ (¬x.is "NotImplementedError" = true → Refuse 400 (cs "error decoding gzip content") w y s)) fun v s => y = (.ok v, s)
theorem gunzip_iff {d e w y s} : Gunzip d e w y s ↔ y = gunzip d e w s := by unfold gunzip; rw [try_run]; exact or_iff (fun _ _ => by rw [ite_run]; exact if_iff unknownCoding_iff refuse_iff) fun _ _ => Iff.rfl
def decodeContent (data : V) : M V := do
  let e ← lowerM (← fromHeaders (← hd "self.headers") [st "content-encoding", st "identity"])
  ifV (← cmpM .eq e (st "identity")) (return data) (do ifV (← cmpM .eq e (st "gzip")) (gunzip data e) (unknownCoding e))
/-- Data in the encoding identity, also when the request names none, is the answer itself; of gzip what gzip_decode gives. For another encoding, and when there is no gzip here, the client gets the status 501; for data that is no gzip 400; then the answer is None. Every other exception goes on. An exception of the answer 501 or 400 goes on too. -/
def DecodeContentAt (data : V) (w : World) (s : S) (y : R V) : Prop := Hd s "self.headers" y fun h => Got (FromHeaders h [st "content-encoding", st "identity"] w s) y fun e s => Got (LowerAt e w s) y fun e s => Got (CmpAt .eq e (st "identity") w s) y fun r s =>
  IfV r w s y (fun s => y = (.ok data, s)) fun s => Got (CmpAt .eq e (st "gzip") w s) y fun r s => IfV r w s y
    (Gunzip data e w y) (UnknownCoding e w y)
theorem decodeContent_iff {d w s y} : DecodeContentAt d w s y ↔ y = decodeContent d w s := by
  unfold decodeContent; simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => fromHeaders_iff) fun _ _ => got_iff (fun _ => lower_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by
    rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => gunzip_iff) fun _ => unknownCoding_iff

/-! ### do_POST (:466-535) -/
def IsNumber {β : Type} (v : V) (s : S) (y : R β) (K : Int → Prop) : Prop := (∀ i, v = .int i → K i) ∧ ((∀ i, v ≠ .int i) → y = (.error badShape, s))
theorem isNumber_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Int → S → R β} {w} (h : ∀ i, K i ↔ y = k i s) : IsNumber v s y K ↔ y = Then (number v w s) k := by
  unfold IsNumber number
  cases v with
  | int i => exact ⟨fun q => (h i).1 (q.1 i rfl), fun q => ⟨fun _ e => (by cases e; exact (h i).2 q), fun e => absurd rfl (e i)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- The body, in pieces: at most n of them -/
def readAll : Nat → Int → List V → M (List V)
  | 0, _, _ => raise fuelX
  | n + 1, size, l => if size = 0 then return l else do
    let chunk ← method "read" (← hd "self.rfile") [.int (min size 10485760)]
    ifV chunk (do let k ← number (← lenM chunk); readAll n (size - k) (l ++ [chunk])) (return l)
/-- As long as the rest of the size is not 0, a piece of at most 10 MiB is read; a false piece ends it. -/
def ReadAll (w : World) (y : R (List V)) : Nat → Int → List V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, size, l, s => (size = 0 → y = (.ok l, s)) ∧ (¬size = 0 → Hd s "self.rfile" y fun f => Got (Method "read" f [.int (min size 10485760)] [] w s) y fun c s =>
    IfV c w s y (fun s => Got (LenAt c w s) y fun k s => IsNumber k s y fun k => ReadAll w y n (size - k) (l ++ [c]) s) fun s => y = (.ok l, s))
theorem readAll_iff {w y} : ∀ n z l s, ReadAll w y n z l s ↔ y = readAll n z l w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, z, l, s => by
    unfold ReadAll readAll; rw [ite_run]
    exact if_iff Iff.rfl (by simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => isNumber_iff fun _ => readAll_iff n _ _ _) fun _ => Iff.rfl)
theorem le_ifT {β : Type} {v : V} {a a' b b' : M β} (h1 : Le a a') (h2 : Le b b') : Le (ifV v a b) (ifV v a' b') := by unfold ifV; exact le_ite h2 (le_ifM h1 h2)
theorem readAll_le : ∀ n z l, Le (readAll n z l) (readAll (n + 1) z l)
  | 0, _, _ => le_none _
  | n + 1, z, l => by
    unfold readAll
    exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifT (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => readAll_le n _ _) (le_refl _))
/-- `b''.join(l)`, i members on, with t the bytes before them -/
def joinBytes : List V → Nat → T → M V
  | [], _, t => return bytesV t
  | v :: l, i, t => match rawOf v with
    | some u => joinBytes l (i + 1) (t ++ u)
    | none => if known v = true then raise (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (kindOf v ++ cs " found"))))) else raise badShape
/-- The pieces one behind another; the first that is no bytes and no bytearray is a TypeError with its place. -/
def JoinBytes (s : S) (y : R V) : List V → Nat → T → Prop
  | [], _, t => y = (.ok (bytesV t), s)
  | v :: l, i, t => (∀ u, v = bytesV u ∨ v = arrayV u → JoinBytes s y l (i + 1) (t ++ u)) ∧ ((¬∃ u, v = bytesV u ∨ v = arrayV u) →
    (known v = true → y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (kindOf v ++ cs " found"))))), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem joinBytes_iff {s y w} : ∀ l i t, JoinBytes s y l i t ↔ y = joinBytes l i t w s
  | [], _, _ => Iff.rfl
  | v :: l, i, t => by
    unfold JoinBytes joinBytes
    cases h : rawOf v with
    | some u => exact Iff.trans ⟨fun q => q.1 u (raw_iff.1 h), fun q => ⟨fun u' h' => (by have := h.symm.trans (raw_iff.2 h'); cases this; exact q), fun n => absurd ⟨u, raw_iff.1 h⟩ n⟩⟩ (joinBytes_iff l _ _)
    | none =>
      refine Iff.trans ⟨fun q => q.2 fun ⟨u, h'⟩ => (by rw [raw_iff.2 h'] at h; cases h), fun q => ⟨fun u h' => (by rw [raw_iff.2 h'] at h; cases h), fun _ => q⟩⟩ ?_
      dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `getattr(self, '_dispatch', None)` -/
def ownDispatch : M V := fun _ s => (.ok ((s.attrs (cs "self._dispatch")).getD .none), s)
def toServer (data : V) : M V := do
  let v ← hd "self.server"
  if known v = true then raise (attrX v "_marshaled_dispatch") else do
    let d ← ownDispatch
    let p ← hd "self.path"
    call "_marshaled_dispatch" [v, data, d, p]
/-- The try block: the answer of the server; none when the client has its answer already -/
def tried (n : Nat) : M (Option V) := do
  let size ← number (← call "int" [← itemOf (← hd "self.headers") (st "content-length")])
  let data ← call "self.decode_request_content" [← joinBytes (← readAll n size []) 0 []]
  if data = .none then return none else do return some (← toServer data)
def ToServer (data : V) (w : World) (s : S) (y : R (Option V)) : Prop := Hd s "self.server" y fun v => (known v = true → y = (.error (attrX v "_marshaled_dispatch"), s)) ∧ (¬known v = true → ∀ d, Arg (s.attrs (cs "self._dispatch")) .none d → Hd s "self.path" y fun p =>
  On (w.ask "_marshaled_dispatch" [v, data, d, p] s) y fun r s => y = (.ok (some r), s))
/-- The length header is the size of the body; the body is read, joined and decoded, and the result, when it is not None, goes to the server, with _dispatch of self, when a subclass has one, and the path. -/
def TriedAt (n : Nat) (w : World) (s : S) (y : R (Option V)) : Prop := Hd s "self.headers" y fun h => Got (ItemOfAt h (st "content-length") w s) y fun v s => On (w.ask "int" [v] s) y fun k s => IsNumber k s y fun size => Got (fun z => ReadAll w z n size [] s) y fun l s =>
  Got (fun z => JoinBytes s z l 0 []) y fun b s => On (w.ask "self.decode_request_content" [b] s) y fun d s => (d = .none → y = (.ok none, s)) ∧ (¬d = .none → ToServer d w s y)
theorem toServer_iff {d w s y} : ToServer d w s y ↔ y = Then (toServer d w s) fun r s => (.ok (some r), s) := by
  unfold toServer; rw [bind_run, then_then]
  refine own_iff fun v => ?_
  rw [ite_run, then_ite]
  refine if_iff Iff.rfl ?_
  have e : ∀ d', Arg (s.attrs (cs "self._dispatch")) V.none d' ↔ d' = (s.attrs (cs "self._dispatch")).getD .none := fun d' => by
    refine arg_iff.trans (iff_of_eq (congrArg (d' = ·) ?_)); cases s.attrs (cs "self._dispatch") <;> rfl
  simp only [e, forall_eq, bind_run, then_then]
  exact own_iff (k := fun p s' => Then (w.ask "_marshaled_dispatch" [v, d, (s.attrs (cs "self._dispatch")).getD .none, p] s') fun r s => (.ok (some r), s)) fun _ => on_iff fun _ _ => Iff.rfl
theorem tried_iff' {n w s y} : TriedAt n w s y ↔ y = tried n w s := by
  unfold tried; simp only [bind_run]
  exact own_iff fun _ => got_iff (fun _ => itemOf_iff) fun _ _ => on_iff fun _ _ => isNumber_iff fun _ => got_iff (fun _ => readAll_iff _ _ _ _) fun _ _ => got_iff (fun _ => joinBytes_iff _ _ _) fun _ _ => on_iff fun _ _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact toServer_iff)
/-- `str(trace.encode('ASCII', 'backslashreplace'), 'ASCII')` -/
def onlyAscii (t : T) : T := t.flatMap fun c => if c < 128 then [c] else escaped c
def traced (e : X) : M V := do
  let t ← strE e
  let _ ← call "self.send_header" [st "X-exception", .str t]
  let trace ← text (← call "traceback.format_exc" [] (handling e))
  call "self.send_header" [st "X-traceback", .str (onlyAscii trace)]
def lastTwo : List (String × List V) := [header "Content-length" "0", ended_]
def failed (e : X) : M V := do
  let _ ← call "self.send_response" [.int 500]
  if (← call "hasattr" [← hd "self.server", st "_send_traceback_header"]).truth = true then do
    ifV (← method "._send_traceback_header" (← hd "self.server") []) (do let _ ← traced e; askAll lastTwo) (askAll lastTwo)
  else askAll lastTwo
/-- The status 500 without a body. Only when the server has a true _send_traceback_header, the text of the exception and its traceback go into two headers, the traceback with each character that is not ascii as `\\x..`, `\\u....` or `\\U........`. -/
def FailedAt (e : X) (w : World) (y : R V) (s : S) : Prop := On (w.ask "self.send_response" [.int 500] s) y fun _ s => Hd s "self.server" y fun v => On (w.ask "hasattr" [v, st "_send_traceback_header"] s) y fun h s =>
  let End (s : S) : Prop := Asks w y (fun s => y = (.ok .none, s)) [("self.send_header", [st "Content-length", st "0"]), ("self.end_headers", [])] s
  (h.truth = true → Hd s "self.server" y fun v => Got (Method "._send_traceback_header" v [] [] w s) y fun g s => IfV g w s y (fun s => StrE e w s y fun t s => On (w.ask "self.send_header" [st "X-exception", .str t] s) y fun _ s =>
    On (w.ask "traceback.format_exc" [] s [(cs "sys.exception()", excObj e)]) y fun f s => IsText f s y fun f => On (w.ask "self.send_header" [st "X-traceback", .str (f.flatMap fun c => if c < 128 then [c] else escaped c)] s) y fun _ s => End s) End) ∧ (¬h.truth = true → End s)
theorem failed_iff {e w y s} : FailedAt e w y s ↔ y = Then (failed e w s) fun _ s => (.ok .none, s) := by
  have fin : ∀ s, Asks w y (fun s => y = (.ok .none, s)) [("self.send_header", [st "Content-length", st "0"]), ("self.end_headers", [])] s ↔ y = Then (askAll lastTwo w s) fun _ s => (.ok V.none, s) := fun s => asks_iff (fun _ => Iff.rfl) _ _
  unfold failed; simp only [bind_run, then_then]
  refine on_iff fun _ _ => own_iff fun _ => on_iff fun _ _ => ?_
  rw [ite_run, then_ite]
  refine if_iff ?_ (fin _)
  simp only [bind_run, then_then]
  refine own_iff fun _ => got_iff (fun _ => method_iff) fun g s => ?_
  refine (ifV_iff (a := (do let _ ← traced e; askAll lastTwo) >>= fun _ => return V.none) (b := askAll lastTwo >>= fun _ => return V.none) (fun s => ?_) fun s => fin s).trans (iff_of_eq (congrArg (y = ·) ifV_then.symm))
  unfold traced; simp only [bind_run, then_then]
  exact strE_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => fin _
/-- `if q:` for the weight q of an encoding: 0.0 is false. -/
def ifQ {β : Type} (q : V) (a b : M β) : M β := if q = cls "0.0" then b else ifV q a b
def IfQ {β : Type} (q : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := (q = cls "0.0" → B s) ∧ (¬q = cls "0.0" → IfV q w s y A B)
theorem ifQ_iff {β : Type} {q w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfQ q w s y A B ↔ y = ifQ q a b w s := by unfold ifQ; rw [ite_run]; exact if_iff (h2 _) (ifV_iff h1 h2)
/-- `d.get("gzip", 0)` -/
def gzipOf (d : V) : M V := match pairsOf d with | some l => fun _ s => (.ok ((findIn s (st "gzip") l).getD (.int 0)), s) | none => method "get" d [st "gzip", .int 0]
def GzipOf (d : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, pairsOf d = some l → FindIn s (st "gzip") l (fun v => y = (.ok v, s)) (y = (.ok (.int 0), s))) ∧ (pairsOf d = none → Method "get" d [st "gzip", .int 0] [] w s y)
theorem gzipOf_iff {d w s y} : GzipOf d w s y ↔ y = gzipOf d w s := by
  refine (optR_iff (p := fun l => (.ok ((findIn s (st "gzip") l).getD (.int 0)), s)) (fun l => (findIn_iff (p := fun v => (.ok v, s)) (q := (.ok (.int 0), s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by cases findIn s (st "gzip") l <;> rfl)))) method_iff).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold gzipOf; cases pairsOf d <;> rfl
def sendIt (r : V) : M V := do
  let t ← strM (← lenM r)
  let _ ← askAll [("self.send_header", [st "Content-length", .str t]), ended_]
  writeOut r
def SendIt (r : V) (w : World) (y : R V) (s : S) : Prop := Got (LenAt r w s) y fun n s => Str n w s y fun t s => Asks w y (WriteOut r w y) [("self.send_header", [st "Content-length", .str t]), ("self.end_headers", [])] s
theorem sendIt_iff {r w y s} : SendIt r w y s ↔ y = sendIt r w s := by unfold sendIt; simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => str_iff fun _ _ => asks_iff (fun _ => writeOut_iff) _ _
/-- The answer goes through gzip_encode, and a header says so; a NotImplementedError of the one leaves it as it is, and one of the other leaves it packed. -/
def packed (r : V) : M V := fun w s => Else (call "gzip_encode" [r] [] w s) ["NotImplementedError"] (fun _ s => sendIt r w s) fun z s => Else (call "self.send_header" [st "Content-Encoding", st "gzip"] [] w s) ["NotImplementedError"] (fun _ s => sendIt z w s) fun _ s => sendIt z w s
def Packed (r : V) (w : World) (y : R V) (s : S) : Prop := Or (w.ask "gzip_encode" [r] s) ["NotImplementedError"] y (fun _ s => SendIt r w y s) fun z s => Or (w.ask "self.send_header" [st "Content-Encoding", st "gzip"] s) ["NotImplementedError"] y (fun _ s => SendIt z w y s) fun _ s => SendIt z w y s
theorem packed_iff {r w y s} : Packed r w y s ↔ y = packed r w s := or_iff (fun _ _ => sendIt_iff) fun _ _ => or_iff (fun _ _ => sendIt_iff) fun _ _ => sendIt_iff
def sendBack (r : V) : M V := do
  let _ ← askAll [("self.send_response", [.int 200]), header "Content-type" "text/xml"]
  if (← hd "self.encode_threshold") = .none then sendIt r else do
    let n ← lenM r
    ifV (← cmpM .gt n (← hd "self.encode_threshold")) (do ifQ (← gzipOf (← call "self.accept_encodings")) (packed r) (sendIt r)) (sendIt r)
/-- The status 200 and the type; an answer longer than encode_threshold, when this is not None, is packed when the client takes gzip with a weight that is not 0; then the length of what is sent, the end of the headers and the answer. -/
def SendBack (r : V) (w : World) (y : R V) (s : S) : Prop := Asks w y (fun s => Hd s "self.encode_threshold" y fun t => (t = .none → SendIt r w y s) ∧ (¬t = .none → Got (LenAt r w s) y fun n s => Hd s "self.encode_threshold" y fun t => Got (CmpAt .gt n t w s) y fun g s =>
  IfV g w s y (fun s => On (w.ask "self.accept_encodings" [] s) y fun d s => Got (GzipOf d w s) y fun q s => IfQ q w s y (Packed r w y) (SendIt r w y)) (SendIt r w y))) [("self.send_response", [.int 200]), ("self.send_header", [st "Content-type", st "text/xml"])] s
theorem sendBack_iff {r w y s} : SendBack r w y s ↔ y = sendBack r w s := by
  unfold sendBack; rw [bind_run]
  refine asks_iff (fun s => ?_) _ _
  rw [bind_run]; refine own_iff fun _ => ?_
  rw [ite_run]; refine if_iff sendIt_iff ?_
  simp only [bind_run]
  exact got_iff (fun _ => len_iff) fun _ _ => own_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => gzipOf_iff) fun _ _ => ifQ_iff (fun _ => packed_iff) fun _ => sendIt_iff) fun _ => sendIt_iff
/-- What do_POST does with a path that is right -/
def post (n : Nat) : M V := do match ← tryX (tried n) ["Exception"] (fun e => do let _ ← failed e; return none) with
  | some r => sendBack r
  | none => return .none
def doPost (n : Nat) : M V := do ifV (← call "self.is_rpc_path_valid") (post n) (do let _ ← call "self.report_404"; return .none)
/-- A path that is not right gets report_404 and nothing is read. Else the request is read, decoded and dispatched. Any Exception of this gives the status 500; one of the sending of the answer goes on, and so does an exception that is no Exception. When the decoding has answered already, nothing more is sent. The answer is None. -/
def DoPostAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.is_rpc_path_valid" [] s) y fun v s => IfV v w s y
  (fun s => Tried (TriedAt n w s) ["Exception"] y (fun e s => FailedAt e w y s) fun o s => (∀ r, o = some r → SendBack r w y s) ∧ (o = none → y = (.ok .none, s)))
  fun s => On (w.ask "self.report_404" [] s) y fun _ s => y = (.ok .none, s)
theorem doPost_iff {n w s y} : DoPostAt n w s y ↔ y = doPost n w s := by
  unfold doPost; rw [bind_run]
  refine on_iff fun _ _ => ifV_iff (fun s => ?_) fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
  unfold post; rw [bind_run, try_run]
  refine Iff.trans ?_ (iff_of_eq (congrArg (y = ·) (else_ok (g := fun e s => (do let _ ← failed e; return none : M (Option V)) w s) (k := fun o s => (match o with | some r => sendBack r | none => return .none : M V) w s) (g' := fun e s => Then (failed e w s) fun _ s => (.ok .none, s))
    fun _ _ => by rw [bind_run, then_then]; rfl).symm))
  refine tried_iff (fun _ => tried_iff') (fun _ _ => failed_iff) fun o s => ?_
  cases o with
  | some r => exact Iff.trans ⟨fun q => q.1 r rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ sendBack_iff
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
theorem doPost_settled : Settled doPost := settled fun n => by
  unfold doPost post
  refine le_bind (le_refl _) fun _ => le_ifV (le_bind (le_try (by decide +kernel) ?_ fun _ => le_refl _) fun _ => le_refl _) (le_refl _)
  unfold tried
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (readAll_le n _ _) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
