import PyLean.TextLibs.Im.Quote

/-! Lib/imaplib.py: _Authenticator (:1846-1889), the helpers for flags and dates (:1891-1989) and the module's __getattr__ (:2100-2106), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### `.*X`: the last place of the line where X matches -/
def lastAt {α : Type} (f : T → Option α) : T → Option α
  | [] => f []
  | c :: r => if c = 10 then f (c :: r) else match lastAt f r with | some x => some x | none => f (c :: r)
/-- o is what At says at the last place that has no line feed before it. -/
def LastAt {α : Type} (At : T → α → Prop) (t : T) (o : Option α) : Prop :=
  (∀ a u x, t = a ++ u → 10 ∉ a → At u x → (∀ a' u' x', t = a' ++ u' → 10 ∉ a' → At u' x' → a'.length ≤ a.length) → o = some x) ∧ ((∀ a u x, t = a ++ u → 10 ∉ a → ¬At u x) → o = none)
theorem lastAt_has {α : Type} {At : T → α → Prop} {f : T → Option α} (h : ∀ u x, At u x ↔ f u = some x) : ∀ t, (∃ a u x, t = a ++ u ∧ 10 ∉ a ∧ At u x ∧ (∀ a' u' x', t = a' ++ u' → 10 ∉ a' → At u' x' → a'.length ≤ a.length) ∧ lastAt f t = some x) ∨ ((∀ a u x, t = a ++ u → 10 ∉ a → ¬At u x) ∧ lastAt f t = none)
  | [] => by
    show _ ∨ _ ∧ f [] = none
    have k : ∀ {a u : T}, [] = a ++ u → a = [] ∧ u = [] := fun e => List.append_eq_nil_iff.1 e.symm
    cases e : f [] with
    | some x => exact .inl ⟨[], [], x, rfl, by simp, (h _ _).2 e, fun _ _ _ e _ _ => (by rw [(k e).1]; exact Nat.le_refl _), e⟩
    | none => exact .inr ⟨fun _ _ _ e' _ q => (by rw [(k e').2, h, e] at q; cases q), rfl⟩
  | c :: r => by
    by_cases hc : c = 10
    · have d : lastAt f (c :: r) = f (c :: r) := by rw [lastAt, if_pos hc]
      have k : ∀ {a u : T}, c :: r = a ++ u → 10 ∉ a → a = [] ∧ u = c :: r := fun {a u} e n => by
        cases a with
        | nil => exact ⟨rfl, e.symm⟩
        | cons d a => cases e; exact absurd (by rw [hc]; exact List.mem_cons_self) n
      rw [d]
      cases e : f (c :: r) with
      | some x => exact .inl ⟨[], _, x, rfl, by simp, (h _ _).2 e, fun _ _ _ e n _ => (by rw [(k e n).1]; exact Nat.le_refl _), rfl⟩
      | none => exact .inr ⟨fun _ _ _ e' n q => (by rw [(k e' n).2, h, e] at q; cases q), rfl⟩
    · rcases lastAt_has h r with ⟨a, u, x, rfl, n, q, m, e⟩ | ⟨no, e⟩
      · refine .inl ⟨c :: a, u, x, rfl, by simp [n, Ne.symm hc], q, fun a' u' x' e' n' q' => ?_, by rw [lastAt, if_neg hc, e]⟩
        cases a' with
        | nil => simp
        | cons d a' => obtain ⟨_, e3⟩ := List.cons.inj e'; exact Nat.succ_le_succ (m a' u' x' e3 (fun z => n' (List.mem_cons_of_mem _ z)) q')
      · have d : lastAt f (c :: r) = f (c :: r) := by rw [lastAt, if_neg hc, e]
        have k : ∀ {a u : T} {x}, c :: r = a ++ u → 10 ∉ a → At u x → a = [] ∧ u = c :: r := fun {a u x} e' n q => by
          cases a with
          | nil => exact ⟨rfl, e'.symm⟩
          | cons d a => obtain ⟨_, e'⟩ := List.cons.inj e'; exact absurd q (no a u x e' fun z => n (List.mem_cons_of_mem _ z))
        rw [d]
        cases e : f (c :: r) with
        | some x => exact .inl ⟨[], _, x, rfl, by simp, (h _ _).2 e, fun _ _ _ e n q => (by rw [(k e n q).1]; exact Nat.le_refl _), rfl⟩
        | none => exact .inr ⟨fun _ _ _ e' n q => (by have := (k e' n q).2; rw [this, h, e] at q; cases q), rfl⟩
theorem lastAt_iff {α : Type} {At : T → α → Prop} {f : T → Option α} (h : ∀ u x, At u x ↔ f u = some x) {t o} : LastAt At t o ↔ o = lastAt f t := by
  rcases lastAt_has h t with ⟨a, u, x, e, n, q, m, k⟩ | ⟨no, k⟩
  · rw [k]
    refine ⟨fun l => l.1 a u x e n q m, fun l => ⟨fun a' u' x' e' n' q' m' => ?_, fun z => absurd q (z a u x e n)⟩⟩
    have h1 := Nat.le_antisymm (m a' u' x' e' n' q') (m' a u x e n q)
    obtain ⟨rfl, rfl⟩ := List.append_inj (e.symm.trans e') h1.symm
    rw [l, ← (h _ _).1 q, (h _ _).1 q']
  · rw [k]; exact ⟨fun l => l.2 no, fun l => ⟨fun a u x e n q _ => absurd q (no a u x e n), fun _ => l⟩⟩

/-! ### ParseFlags -/
/-- The white space of bytes.split() -/
def blankB (c : Nat) : Bool := (decide (9 ≤ c) && decide (c ≤ 13)) || decide (c = 32)
def cutAt (p : Nat → Bool) : Nat → T → List T
  | 0, _ => []
  | n + 1, t => let t := t.dropWhile p
    if t = [] then [] else t.takeWhile (fun c => !p c) :: cutAt p n (t.dropWhile fun c => !p c)
/-- ws are the words of s, with bytes of p between, before and behind them. -/
def CutAt (p : Nat → Bool) : List T → T → Prop
  | [], s => (∀ c ∈ s, p c = true)
  | w :: ws, s => ∃ a t, s = a ++ (w ++ t) ∧ (∀ c ∈ a, p c = true) ∧ w ≠ [] ∧ (∀ c ∈ w, p c = false) ∧ (∀ c, t.head? = some c → p c = true) ∧ CutAt p ws t
theorem cutAt_iff (p : Nat → Bool) : ∀ (n : Nat) (s : T), s.length < n → ∀ ws, CutAt p ws s ↔ ws = cutAt p n s
  | 0, _, h, _ => by omega
  | n + 1, s, h, ws => by
    unfold cutAt; simp only
    by_cases e : s.dropWhile p = []
    · rw [if_pos e]
      have hs : (∀ c ∈ s, p c = true) := fun c hc => by
        rw [while_split (p := p) s, e, List.append_nil] at hc; exact while_all c hc
      cases ws with
      | nil => exact ⟨fun _ => rfl, fun _ => hs⟩
      | cons w ws =>
        refine ⟨fun ⟨a, t, h1, _, h2, h3, _⟩ => ?_, fun q => by cases q⟩
        cases w with
        | nil => exact absurd rfl h2
        | cons c w => have := hs c (by rw [h1]; simp); rw [h3 c List.mem_cons_self] at this; cases this
    · rw [if_neg e]
      have hsplit := while_split (p := p) s
      have hsplit2 := while_split (p := fun c => !p c) (s.dropWhile p)
      have hhead : ∀ c, (s.dropWhile p).head? = some c → p c = false := fun c hc => while_head (p := p) (l := s) hc
      cases ws with
      | nil =>
        refine ⟨fun k => ?_, fun q => by cases q⟩
        exfalso; cases hd : s.dropWhile p with
        | nil => exact e hd
        | cons c r => have h1 := hhead c (by rw [hd]; rfl); rw [k c (by rw [hsplit, hd]; simp)] at h1; cases h1
      | cons w ws =>
        have short : ((s.dropWhile p).dropWhile fun c => !p c).length < n := by
          cases hd : s.dropWhile p with
          | nil => exact absurd hd e
          | cons c r =>
            have h1 := hhead c (by rw [hd]; rfl)
            have h2 : (c :: r).length ≤ s.length := by rw [← hd]; exact (List.dropWhile_sublist _).length_le
            rw [List.dropWhile_cons_of_pos (by simp [h1])]
            have h3 := (List.dropWhile_sublist (fun c => !p c) (l := r)).length_le
            simp only [List.length_cons] at h2; omega
        have ih := cutAt_iff p n _ short ws
        constructor
        · rintro ⟨a, t, rfl, h1, h2, h3, h4, h5⟩
          have e1 : (a ++ (w ++ t)).dropWhile p = w ++ t := (Pdb.takeWhile_stop (p := p) (w := a) (r := w ++ t) h1 fun c hc => by
            cases w with | nil => exact absurd rfl h2 | cons x w => cases hc; exact h3 _ List.mem_cons_self).2
          have e2 := Pdb.takeWhile_stop (p := fun c => !p c) (w := w) (r := t) (fun c hc => by simp [h3 c hc]) fun c hc => by simp [h4 c hc]
          rw [e1, e2.2] at ih; rw [e1, e2.1, e2.2, ← ih.1 h5]
        · intro q
          obtain ⟨rfl, q2⟩ := List.cons.inj q
          refine ⟨s.takeWhile p, _, by rw [← hsplit2]; exact hsplit, while_all, fun z => ?_, fun c hc => by simpa using while_all (p := fun c => !p c) c hc, fun c hc => ?_, ih.2 q2⟩
          · cases hd : s.dropWhile p with
            | nil => exact e hd
            | cons c r => rw [hd, List.takeWhile_cons_of_pos (by simp [hhead c (by rw [hd]; rfl)])] at z; cases z
          · simpa using while_head (p := fun c => !p c) hc

/-- `FLAGS \((?P<flags>[^\)]*)\)` at the head of u -/
def FlagsHere (u f : T) : Prop := ∃ r, u = cs "FLAGS (" ++ (f ++ 41 :: r) ∧ 41 ∉ f
def flagsHere (u : T) : Option T := if cs "FLAGS (" <+: u then (match (u.drop 7).dropWhile (· != 41) with | [] => none | _ :: _ => some ((u.drop 7).takeWhile (· != 41))) else none
theorem flagsHere_iff (u f : T) : FlagsHere u f ↔ flagsHere u = some f := by
  unfold flagsHere
  constructor
  · rintro ⟨r, rfl, n⟩
    have e : (cs "FLAGS (" ++ (f ++ 41 :: r)).drop 7 = f ++ 41 :: r := List.drop_left (l₁ := cs "FLAGS (")
    have k := run_split (· != 41) (a := f) (b := 41 :: r) (fun d m => by simp; rintro rfl; exact n m) (fun d e => by cases e; rfl)
    rw [if_pos (List.prefix_append _ _), e, k.1, k.2]
  · intro h; split at h
    · rename_i p; obtain ⟨v, rfl⟩ := p
      have e : (cs "FLAGS (" ++ v).drop 7 = v := List.drop_left (l₁ := cs "FLAGS (")
      rw [e] at h
      obtain ⟨a, b, rfl, h1, h2⟩ := run_has (· != 41) v
      have k := run_split (· != 41) h1 h2
      rw [k.1, k.2] at h
      cases b with
      | nil => cases h
      | cons c b => cases h; have := h2 c rfl; simp at this; subst this; exact ⟨b, rfl, fun m => by have := h1 _ m; simp at this⟩
    · cases h
def parseFlags (resp : V) : M V := do
  match lastAt flagsHere (← octets resp) with
  | none => return Dt.tupleV []
  | some f => return Dt.tupleV ((cutAt blankB (f.length + 1) f).map bytesV)
/-- The words between the parentheses of the last FLAGS of the first line, as a tuple of bytes; an empty tuple without one -/
def ParseFlagsAt (resp : V) (w : World) (s : S) (y : R V) : Prop := Octets resp w s y fun t s => ∀ o, LastAt FlagsHere t o → (o = none → y = (.ok (Dt.tupleV []), s)) ∧ ∀ f, o = some f → ∀ ws, CutAt blankB ws f → y = (.ok (Dt.tupleV (ws.map bytesV)), s)
theorem parseFlags_iff {r w s y} : ParseFlagsAt r w s y ↔ y = parseFlags r w s := by
  unfold parseFlags; rw [bind_run]
  refine octets_iff fun t s => ?_
  simp only [lastAt_iff flagsHere_iff, forall_eq, cutAt_iff blankB _ _ (Nat.lt_succ_self _)]
  cases lastAt flagsHere t with
  | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
  | some f => exact ⟨fun q => q.2 f rfl, fun q => ⟨fun e => (by cases e), fun _ e => by cases e; exact q⟩⟩

/-! ### Internaldate2tuple -/
structure Stamp where
  (p d m1 m2 m3 y1 y2 y3 y4 h1 h2 n1 n2 s1 s2 z a1 a2 b1 b2 : Nat)
  deriving DecidableEq
def Stamp.text (x : Stamp) : T := cs "INTERNALDATE \"" ++ [x.p, x.d, 45, x.m1, x.m2, x.m3, 45, x.y1, x.y2, x.y3, x.y4, 32, x.h1, x.h2, 58, x.n1, x.n2, 58, x.s1, x.s2, 32, x.z, x.a1, x.a2, x.b1, x.b2, 34]
def digit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
/-- The day has a blank or 0 to 3 first, the month a capital and two small letters, the zone + or -; all else are digits. -/
def Stamp.Good (x : Stamp) : Prop := (x.p = 32 ∨ (48 ≤ x.p ∧ x.p ≤ 51)) ∧ digit x.d ∧ (65 ≤ x.m1 ∧ x.m1 ≤ 90) ∧ (97 ≤ x.m2 ∧ x.m2 ≤ 122) ∧ (97 ≤ x.m3 ∧ x.m3 ≤ 122) ∧ digit x.y1 ∧ digit x.y2 ∧ digit x.y3 ∧ digit x.y4 ∧ digit x.h1 ∧ digit x.h2 ∧ digit x.n1 ∧ digit x.n2 ∧
  digit x.s1 ∧ digit x.s2 ∧ (x.z = 43 ∨ x.z = 45) ∧ digit x.a1 ∧ digit x.a2 ∧ digit x.b1 ∧ digit x.b2
instance (c) : Decidable (digit c) := by unfold digit; infer_instance
instance (x : Stamp) : Decidable x.Good := by unfold Stamp.Good; infer_instance
def StampHere (u : T) (x : Stamp) : Prop := x.Good ∧ ∃ r, u = x.text ++ r
def readStamp (u : T) : Option Stamp := match u.drop 14 with
  | p :: d :: _ :: m1 :: m2 :: m3 :: _ :: y1 :: y2 :: y3 :: y4 :: _ :: h1 :: h2 :: _ :: n1 :: n2 :: _ :: s1 :: s2 :: _ :: z :: a1 :: a2 :: b1 :: b2 :: _ =>
    let x : Stamp := ⟨p, d, m1, m2, m3, y1, y2, y3, y4, h1, h2, n1, n2, s1, s2, z, a1, a2, b1, b2⟩; if x.Good ∧ x.text <+: u then some x else none
  | _ => none
theorem readStamp_iff (u : T) (x : Stamp) : StampHere u x ↔ readStamp u = some x := by
  constructor
  · rintro ⟨g, r, rfl⟩
    have e : (x.text ++ r).drop 14 = [x.p, x.d, 45, x.m1, x.m2, x.m3, 45, x.y1, x.y2, x.y3, x.y4, 32, x.h1, x.h2, 58, x.n1, x.n2, 58, x.s1, x.s2, 32, x.z, x.a1, x.a2, x.b1, x.b2, 34] ++ r := rfl
    unfold readStamp; rw [e]; exact if_pos ⟨g, List.prefix_append _ _⟩
  · intro h; unfold readStamp at h; split at h
    · dsimp only at h; split at h
      · rename_i q; cases h; obtain ⟨r, e⟩ := q.2; exact ⟨q.1, r, e.symm⟩
      · cases h
    · cases h
def two (a b : Nat) : Int := (a - 48) * 10 + (b - 48)
def Stamp.day (x : Stamp) : Int := if x.p = 32 then x.d - 48 else two x.p x.d
def Stamp.year (x : Stamp) : Int := two x.y1 x.y2 * 100 + two x.y3 x.y4
/-- Seconds east of UTC -/
def Stamp.zone (x : Stamp) : Int := (if x.z = 45 then -1 else 1) * ((two x.a1 x.a2 * 60 + two x.b1 x.b2) * 60)
def monthNames : List T := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map cs
def monthErr (m : T) : X := builtinX "KeyError" ["LookupError"] (cs "b'" ++ (m ++ cs "'"))
def dated (x : Stamp) (k : Nat) : M V := do
  let u ← call "calendar.timegm" [Dt.tupleV [.int x.year, .int (k + 1), .int x.day, .int (two x.h1 x.h2), .int (two x.n1 x.n2), .int (two x.s1 x.s2), .int (-1), .int (-1), .int (-1)]]
  call "time.localtime" [← minus u x.zone]
def internaldate (resp : V) : M V := do
  match lastAt readStamp (← octets resp) with
  | none => return .none
  | some x => match monthNames.idxOf? [x.m1, x.m2, x.m3] with | none => raise (monthErr [x.m1, x.m2, x.m3]) | some k => dated x k
def InternaldateAt (resp : V) (w : World) (s : S) (y : R V) : Prop := Octets resp w s y fun t s => ∀ o, LastAt StampHere t o → (o = none → y = (.ok .none, s)) ∧ ∀ x, o = some x →
  ([x.m1, x.m2, x.m3] ∉ monthNames → y = (.error (monthErr [x.m1, x.m2, x.m3]), s)) ∧ ∀ k : Nat, monthNames[k]? = some [x.m1, x.m2, x.m3] →
    On (w.ask "calendar.timegm" [Dt.tupleV [.int x.year, .int (k + 1), .int x.day, .int (two x.h1 x.h2), .int (two x.n1 x.n2), .int (two x.s1 x.s2), .int (-1), .int (-1), .int (-1)]] s) y fun u s => Got (Minus u x.zone w s) y fun v s => y = w.ask "time.localtime" [v] s
theorem names_at : ∀ i < 12, ∀ m, monthNames[i]? = some m → monthNames.idxOf? m = some i := by
  have : ∀ i < 12, ∀ m ∈ monthNames, monthNames[i]? = some m → monthNames.idxOf? m = some i := by decide +kernel
  exact fun i h m e => this i h m (List.mem_of_getElem? e) e
theorem month_iff {m : T} {y : R V} {p : X} {s : S} {q : Nat → R V} : ((m ∉ monthNames → y = (.error p, s)) ∧ ∀ k : Nat, monthNames[k]? = some m → y = q k) ↔ y = match monthNames.idxOf? m with | none => (.error p, s) | some k => q k := by
  by_cases h : m ∈ monthNames
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    have e' : monthNames[i]? = some m := by rw [List.getElem?_eq_getElem hi, e]
    have k := names_at i hi m e'
    rw [k]
    exact ⟨fun z => z.2 i e', fun z => ⟨fun n => absurd h n, fun j f => by
      have hj : j < 12 := (List.getElem?_eq_some_iff.1 f).1
      have := names_at j hj m f; rw [k] at this; cases this; exact z⟩⟩
  · have : monthNames.idxOf? m = none := by rw [List.idxOf?_eq_none_iff]; exact h
    rw [this]; exact ⟨fun z => z.1 h, fun z => ⟨fun _ => z, fun k f => absurd (List.mem_of_getElem? f) h⟩⟩
theorem internaldate_iff {r w s y} : InternaldateAt r w s y ↔ y = internaldate r w s := by
  unfold internaldate; rw [bind_run]
  refine octets_iff fun t s => ?_
  simp only [lastAt_iff readStamp_iff, forall_eq]
  cases lastAt readStamp t with
  | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
  | some x =>
    refine Iff.trans ⟨fun q => q.2 x rfl, fun q => ⟨fun e => (by cases e), fun _ e => by cases e; exact q⟩⟩ ?_
    refine Iff.trans (and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => ?_) (month_iff (q := fun k => dated x k w s) |>.trans (iff_of_eq (congrArg (y = ·) ?_)))
    · unfold dated; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => minus_iff) fun _ _ => Iff.rfl
    · dsimp only; cases monthNames.idxOf? [x.m1, x.m2, x.m3] <;> rfl

/-! ### Int2AP -/
def apLoop : Nat → Nat → T → T
  | 0, _, val => val
  | n + 1, num, val => if num = 0 then val else apLoop n (num / 16) ((65 + num % 16) :: val)
theorem le_isA {β : Type} {yes v c} {a a' b b' : M β} (h1 : Le a a') (h2 : Le b b') : Le (isA yes v c a b) (isA yes v c a' b') := le_ite (le_ite h1 h2) (le_bind (le_refl _) fun _ => le_ite h1 h2)
def absM (v : V) : M V := match numOf v with | some i => return .int i.natAbs | none => if known v = true then raise (typeX (cs "bad operand type for abs(): '" ++ (kindOf v ++ cs "'"))) else call "abs" [v]
def toInt (v : V) : M V := match numOf v with | some i => return .int i | none => call "int" [v]
def int2AP (num : V) : M V := do
  match ← toInt (← absM num) with
  | .int i => if 0 ≤ i then return bytesV (apLoop (i.natAbs + 1) i.natAbs []) else raise badShape
  | _ => raise badShape
/-- t has the digits of n in base 16, with the letters from A to P for them, and no A at the front; 0 has none. -/
def APOf (n : Nat) (t : T) : Prop := ∃ ds : List Nat, t = ds.map (fun d => (cs "ABCDEFGHIJKLMNOP").getD d 0) ∧ (∀ d ∈ ds, d < 16) ∧ ofHex ds = n ∧ (ds = [] ∨ 16 ^ (ds.length - 1) ≤ n)
def AbsAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → y = (.ok (.int i.natAbs), s)) ∧ (numOf v = none → (known v = true → y = (.error (typeX (cs "bad operand type for abs(): '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = w.ask "abs" [v] s))
def ToInt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → y = (.ok (.int i), s)) ∧ (numOf v = none → y = w.ask "int" [v] s)
theorem abs_iff {v w s y} : AbsAt v w s y ↔ y = absM v w s := by
  refine (optR_iff (p := fun (i : Int) => (.ok (.int i.natAbs), s)) (fun _ => Iff.rfl) (if_iff (c := known v = true) Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold absM; cases numOf v with
  | some i => rfl
  | none => dsimp only; rw [ite_run]; rfl
theorem toInt_iff {v w s y} : ToInt v w s y ↔ y = toInt v w s := by
  refine (optR_iff (p := fun i => (.ok (.int i), s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold toInt; cases numOf v <;> rfl
def Int2APAt (num : V) (w : World) (s : S) (y : R V) : Prop := Got (AbsAt num w s) y fun a s => Got (ToInt a w s) y fun i s => (∀ n : Nat, i = .int n → ∀ t, APOf n t → y = (.ok (bytesV t), s)) ∧ ((∀ n : Nat, i ≠ .int n) → y = (.error badShape, s))
def digitsOf : Nat → Nat → List Nat | 0, _ => [] | k + 1, n => if n = 0 then [] else digitsOf k (n / 16) ++ [n % 16]
theorem letter : ∀ d < 16, (cs "ABCDEFGHIJKLMNOP").getD d 0 = 65 + d := by decide +kernel
theorem apLoop_eq : ∀ k n acc, apLoop k n acc = (digitsOf k n).map (65 + ·) ++ acc
  | 0, _, _ => rfl
  | k + 1, n, acc => by
    unfold apLoop digitsOf; split
    · rfl
    · rw [apLoop_eq k]; simp
theorem digitsOf_spec : ∀ k n, n < k → (∀ d ∈ digitsOf k n, d < 16) ∧ ofHex (digitsOf k n) = n ∧ (digitsOf k n = [] ∨ 16 ^ ((digitsOf k n).length - 1) ≤ n)
  | 0, _, h => by omega
  | k + 1, n, h => by
    unfold digitsOf; split
    · rename_i e; subst e; exact ⟨by simp, rfl, .inl rfl⟩
    · rename_i e
      obtain ⟨h1, h2, h3⟩ := digitsOf_spec k (n / 16) (by omega)
      refine ⟨fun d m => ?_, ?_, .inr ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact h1 d m
        · rw [List.mem_singleton.1 m]; omega
      · rw [ofHex_append, h2]; simp [ofHex]; omega
      · rw [List.length_append]; show 16 ^ ((digitsOf k (n / 16)).length + 1 - 1) ≤ n; rw [Nat.add_sub_cancel]
        rcases h3 with h3 | h3
        · rw [h3]; simp; omega
        · generalize (digitsOf k (n / 16)).length = l at h3 ⊢
          cases l with
          | zero => simp; omega
          | succ l => rw [Nat.add_sub_cancel] at h3; rw [Nat.pow_succ]; omega
theorem ap_iff {n : Nat} {t} : APOf n t ↔ t = apLoop (n + 1) n [] := by
  have m : ∀ {l : List Nat}, (∀ d ∈ l, d < 16) → (l.map fun d => (cs "ABCDEFGHIJKLMNOP").getD d 0) = l.map (65 + ·) := fun h => List.map_congr_left fun d hd => letter d (h d hd)
  obtain ⟨h1, h2, h3⟩ := digitsOf_spec (n + 1) n (Nat.lt_succ_self _)
  rw [apLoop_eq, List.append_nil]
  constructor
  · rintro ⟨ds, rfl, k0, k1, k3⟩
    have short : ∀ {a b : List Nat}, (∀ d ∈ b, d < 16) → ofHex b = n → ofHex a = n → (a = [] ∨ 16 ^ (a.length - 1) ≤ n) → a.length ≤ b.length := fun {a b} l1 e1 e2 h => by
      rcases h with rfl | h
      · simp
      · have := ofHex_lt l1; rw [e1] at this
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 16)).1 (Nat.lt_of_le_of_lt h this); omega
    have e : ds = digitsOf (n + 1) n := ofHex_one (Nat.le_antisymm (short h1 h2 k1 k3) (short k0 k1 h2 h3)) k0 h1 (k1.trans h2.symm)
    rw [m k0, e]
  · rintro rfl; exact ⟨_, (m h1).symm, h1, h2, h3⟩
theorem int2AP_iff {v w s y} : Int2APAt v w s y ↔ y = int2AP v w s := by
  unfold int2AP; simp only [bind_run]
  refine got_iff (fun _ => abs_iff) fun _ _ => got_iff (fun _ => toInt_iff) fun i s => ?_
  simp only [ap_iff, forall_eq]
  have no : (∀ n : Nat, i ≠ .int n) → (((∀ n : Nat, i = .int n → y = (.ok (bytesV (apLoop (n + 1) n [])), s)) ∧ ((∀ n : Nat, i ≠ .int n) → y = (.error badShape, s))) ↔ y = (.error badShape, s)) := fun h => ⟨fun q => q.2 h, fun q => ⟨fun n e => absurd e (h n), fun _ => q⟩⟩
  cases i with
  | int i =>
    dsimp only; by_cases h : 0 ≤ i
    · rw [if_pos h]; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact ⟨fun q => q.1 n rfl, fun q => ⟨fun m e => by cases e; exact q, fun e => absurd rfl (e n)⟩⟩
    · rw [if_neg h]; exact no fun n e => by cases e; omega
  | _ => exact no fun n e => by cases e

/-! ### _Authenticator -/
def authInit (mechinst : V) : M V := do set "self.mech" mechinst; return .none
def AuthInitAt (m : V) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.mech", m)])
/-- `v[:-1]`, `v[:n]` and `v[n:]` of a text, bytes, a bytearray, a list or a tuple -/
def sliced (v : V) (f : {α : Type} → List α → List α) : Option V := match textOf v with
  | some t => some (.str (f t))
  | none => match rawOf v with
    | some t => some (if v = bytesV t then bytesV (f t) else arrayV (f t))
    | none => match listOf v with | some l => some (V.list (f l)) | none => (tupleOf v).map fun l => Dt.tupleV (f l)
def sliceOf (v : V) (sign : String) (f : {α : Type} → List α → List α) : M V := match sliced v f with
  | some u => return u
  | none => if v = .none ∨ (numOf v).isSome = true then raise (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))) else if known v = true then raise badShape else call sign [v]
def Sliced (v : V) (f : {α : Type} → List α → List α) (o : Option V) : Prop := (∀ t, v = .str t → o = some (.str (f t))) ∧ (∀ t, v = bytesV t → o = some (bytesV (f t))) ∧ (∀ t, v = arrayV t → o = some (arrayV (f t))) ∧ (∀ l, listOf v = some l → o = some (V.list (f l))) ∧ (∀ l, tupleOf v = some l → rawOf v = none → o = some (Dt.tupleV (f l))) ∧
  (textOf v = none → rawOf v = none → listOf v = none → tupleOf v = none → o = none)
theorem sliced_iff {v} {f : {α : Type} → List α → List α} {o} : Sliced v f o ↔ o = sliced v f := by
  have ne : ∀ t u : T, bytesV t ≠ arrayV u := fun t u e => absurd (V.meth.inj (V.cons.inj e).1) (by decide)
  have lo : ∀ {l}, listOf v = some l → tupleOf v = none ∧ rawOf v = none := fun {l} h => by
    unfold listOf at h; split at h
    · cases h
    · rename_i n; exact ⟨by cases e : tupleOf v <;> simp_all, by cases e : rawOf v <;> simp_all⟩
  unfold Sliced sliced
  cases h1 : textOf v with
  | some t =>
    have e : v = .str t := by unfold textOf at h1; split at h1 <;> cases h1; rfl
    subst e; exact ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun e => by cases e⟩⟩
  | none =>
    have n1 : ∀ t, v ≠ .str t := fun t e => by subst e; cases h1
    dsimp only
    cases h2 : rawOf v with
    | some t =>
      have nl : ∀ l, listOf v ≠ some l := fun l e => by rw [(lo e).2] at h2; cases h2
      dsimp only
      rcases raw_iff.1 h2 with e | e
      · rw [if_pos e]; subst e; exact ⟨fun q => q.2.1 t rfl, fun q => ⟨fun _ e => absurd e (n1 _), fun _ e => (by cases e; exact q), fun u e => absurd e (ne _ _), fun l e => absurd e (nl l), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩
      · rw [if_neg (by rw [e]; exact fun e => ne _ _ e.symm)]; subst e; exact ⟨fun q => q.2.2.1 t rfl, fun q => ⟨fun _ e => absurd e (n1 _), fun u e => absurd e.symm (ne _ _), fun _ e => (by cases e; exact q), fun l e => absurd e (nl l), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩
    | none =>
      have n2 : ∀ t, v ≠ bytesV t := fun t e => by rw [raw_iff.2 (.inl e)] at h2; cases h2
      have n3 : ∀ t, v ≠ arrayV t := fun t e => by rw [raw_iff.2 (.inr e)] at h2; cases h2
      dsimp only
      cases h3 : listOf v with
      | some l => 
        have := (lo h3).1
        exact ⟨fun q => q.2.2.2.1 l rfl, fun q => ⟨fun _ e => absurd e (n1 _), fun _ e => absurd e (n2 _), fun _ e => absurd e (n3 _), fun _ e => (by cases e; exact q), fun _ e => (by rw [this] at e; cases e), fun _ _ e => by cases e⟩⟩
      | none => cases h4 : tupleOf v with
        | some l => exact ⟨fun q => q.2.2.2.2.1 l rfl rfl, fun q => ⟨fun _ e => absurd e (n1 _), fun _ e => absurd e (n2 _), fun _ e => absurd e (n3 _), fun _ e => (by cases e), fun _ e _ => (by cases e; exact q), fun _ _ _ e => by cases e⟩⟩
        | none => exact ⟨fun q => q.2.2.2.2.2 rfl rfl rfl rfl, fun q => ⟨fun _ e => absurd e (n1 _), fun _ e => absurd e (n2 _), fun _ e => absurd e (n3 _), fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ _ => q⟩⟩
def SliceOf (v : V) (sign : String) (f : {α : Type} → List α → List α) (w : World) (s : S) (y : R V) : Prop := ∀ o, Sliced v f o → (∀ u, o = some u → y = (.ok u, s)) ∧ (o = none →
  (v = .none ∨ (numOf v).isSome = true → y = (.error (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true) → (known v = true → y = (.error badShape, s)) ∧ (¬known v = true → y = w.ask sign [v] s)))
theorem sliceOf_iff {v sign w s y} {f : {α : Type} → List α → List α} : SliceOf v sign f w s y ↔ y = sliceOf v sign f w s := by
  simp only [SliceOf, sliced_iff, forall_eq]
  refine (optR_iff (p := fun u => (.ok u, s)) (fun _ => Iff.rfl) (if_iff (c := v = .none ∨ (numOf v).isSome = true) Iff.rfl (if_iff (c := known v = true) Iff.rfl Iff.rfl))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold sliceOf; cases sliced v f with
  | some u => rfl
  | none => dsimp only; simp only [ite_run]; rfl
/-- One turn with the piece t: what b2a_base64 gives is put behind oup without its last byte, the line feed. -/
def addPiece (oup t : V) : M V := do
  let e ← call "binascii.b2a_base64" [t]
  ifV e (do addM oup (← sliceOf e "[:-1]" List.dropLast)) (return oup)
def AddPiece (oup t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "binascii.b2a_base64" [t] s) y fun e s => IfV e w s y (fun s => Got (SliceOf e "[:-1]" List.dropLast w s) y fun u s => AddAt oup u w s y) fun s => y = (.ok oup, s)
theorem addPiece_iff {o t w s y} : AddPiece o t w s y ↔ y = addPiece o t w s := by
  unfold addPiece; rw [bind_run]
  exact on_iff fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => add_iff) fun _ => Iff.rfl
def pieces : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | n + 1, inp, oup => ifV inp (do
      ifV (← cmpM .gt (← lenM inp) (.int 48)) (do let t ← sliceOf inp "[:48]" (List.take 48); let r ← sliceOf inp "[48:]" (List.drop 48); pieces n r (← addPiece oup t)) (do pieces n (bytesV []) (← addPiece oup inp))) (return oup)
/-- Pieces of 48 bytes, the last one with what is left -/
def Pieces (w : World) (y : R V) : Nat → V → V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, inp, oup, s => IfV inp w s y (fun s => Got (LenAt inp w s) y fun l s => Got (CmpAt .gt l (.int 48) w s) y fun b s => IfV b w s y
      (fun s => Got (SliceOf inp "[:48]" (List.take 48) w s) y fun t s => Got (SliceOf inp "[48:]" (List.drop 48) w s) y fun r s => Got (AddPiece oup t w s) y fun o s => Pieces w y n r o s)
      fun s => Got (AddPiece oup inp w s) y fun o s => Pieces w y n (bytesV []) o s) fun s => y = (.ok oup, s)
theorem pieces_iff {w y} : ∀ n i o s, Pieces w y n i o s ↔ y = pieces n i o w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, i, o, s => ifV_iff (fun _ => by
      simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff
        (fun _ => by simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => addPiece_iff) fun _ _ => pieces_iff n _ _ _)
        fun _ => by simp only [bind_run]; exact got_iff (fun _ => addPiece_iff) fun _ _ => pieces_iff n _ _ _) fun _ => Iff.rfl
theorem pieces_le : ∀ n i o, Le (pieces n i o) (pieces (n + 1) i o)
  | 0, _, _ => le_none _
  | n + 1, i, o => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => pieces_le n _ _) (le_bind (le_refl _) fun _ => pieces_le n _ _)) (le_refl _)
/-- `inp.encode('utf-8')` -/
def utf8Of (v : V) : M V := match textOf v with | some t => toUtf8 t | none => method "encode" v [st "utf-8"]
def Utf8Of (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → ToUtf8 t s y) ∧ (textOf v = none → Method "encode" v [st "utf-8"] [] w s y)
theorem utf8Of_iff {v w s y} : Utf8Of v w s y ↔ y = utf8Of v w s := by
  refine (optR_iff (p := fun t => toUtf8 t w s) (fun _ => codedBy_iff) method_iff).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold utf8Of; cases textOf v <;> rfl
def authEncode (n : Nat) (inp : V) : M V := do pieces n (← isA (isStr inp) inp (cls "str") (utf8Of inp) (return inp)) (bytesV [])
def AuthEncodeAt (n : Nat) (inp : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IsA (isStr inp) inp (cls "str") w s z (fun s => Utf8Of inp w s z) fun s => z = (.ok inp, s)) y fun i s => Pieces w y n i (bytesV []) s
theorem authEncode_iff {n i w s y} : AuthEncodeAt n i w s y ↔ y = authEncode n i w s := by
  unfold authEncode; rw [bind_run]; exact got_iff (fun _ => isA_iff (fun _ => utf8Of_iff) fun _ => Iff.rfl) fun _ _ => pieces_iff _ _ _ _
theorem authEncode_settled (i : V) : Settled fun n => authEncode n i := settled fun n => le_bind (le_refl _) fun _ => pieces_le n _ _
def authDecode (inp : V) : M V := ifV inp (call "binascii.a2b_base64" [inp]) (return bytesV [])
def AuthDecodeAt (inp : V) (w : World) (s : S) (y : R V) : Prop := IfV inp w s y (fun s => y = w.ask "binascii.a2b_base64" [inp] s) fun s => y = (.ok (bytesV []), s)
theorem authDecode_iff {i w s y} : AuthDecodeAt i w s y ↔ y = authDecode i w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- self.mech is read before self.decode is called. -/
def authProcess (data : V) : M V := do
  let f ← ownA "self.mech" "_Authenticator"
  let r ← applyV f [← call "self.decode" [data]]
  if r = .none then return bytesV [42] else call "self.encode" [r]
def AuthProcessAt (data : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.mech" "_Authenticator" y fun f => On (w.ask "self.decode" [data] s) y fun d s => Got (ApplyAt f [d] w s) y fun r s => (r = .none → y = (.ok (bytesV (cs "*")), s)) ∧ (¬r = .none → y = w.ask "self.encode" [r] s)
theorem authProcess_iff {d w s y} : AuthProcessAt d w s y ↔ y = authProcess d w s := by
  unfold authProcess; simp only [bind_run]
  exact own_iff fun _ => on_iff fun _ _ => got_iff (fun _ => apply_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl

/-! ### Time2Internaldate -/
/-- A name of the module time, in the state -/
def clock (n : String) : M V := fun _ s => match s.attrs (cs ("time." ++ n)) with | some v => (.ok v, s) | none => (.error badShape, s)
def Clock (s : S) (n : String) (y : R V) (K : V → Prop) : Prop := (∀ v, s.attrs (cs ("time." ++ n)) = some v → K v) ∧ (s.attrs (cs ("time." ++ n)) = none → y = (.error badShape, s))
theorem clock_iff {n w s y} {K : V → Prop} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : Clock s n y K ↔ y = Then (clock n w s) k := by
  refine (optR_iff (p := fun v => k v s) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold clock; cases s.attrs (cs ("time." ++ n)) <;> rfl
/-- `-v` -/
def negM (v : V) : M V := match numOf v with | some i => return .int (-i) | none => if known v = true then raise (typeX (cs "bad operand type for unary -: '" ++ (kindOf v ++ cs "'"))) else call "neg" [v]
def NegAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → y = (.ok (.int (-i)), s)) ∧ (numOf v = none → (known v = true → y = (.error (typeX (cs "bad operand type for unary -: '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = w.ask "neg" [v] s))
theorem neg_iff {v w s y} : NegAt v w s y ↔ y = negM v w s := by
  refine (optR_iff (p := fun (i : Int) => (.ok (.int (-i)), s)) (fun _ => Iff.rfl) (if_iff (c := known v = true) Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold negM; cases numOf v with
  | some i => rfl
  | none => dsimp only; rw [ite_run]; rfl
/-- `getattr(v, "tm_gmtoff", None)`: a plain tuple has none. -/
def gmtoffOf (v : V) : M V := if known v = true then return .none else call "getattr" [v, st "tm_gmtoff", .none]
def GmtoffOf (v : V) (w : World) (s : S) (y : R V) : Prop := (known v = true → y = (.ok .none, s)) ∧ (¬known v = true → y = w.ask "getattr" [v, st "tm_gmtoff", .none] s)
theorem gmtoffOf_iff {v w s y} : GmtoffOf v w s y ↔ y = gmtoffOf v w s := by unfold gmtoffOf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def standard (_ : V) : M V := do negM (← clock "timezone")
/-- The offset of a tuple without tm_gmtoff, by its flag for summer time -/
def zoneOf (v : V) : M V := do
  ifV (← clock "daylight") (do
    let d ← itemOf v (.int 8)
    let d ← ifV (← cmpM .eq d (.int (-1))) (do itemOf (← call "time.localtime" [← call "time.mktime" [v]]) (.int 8)) (return d)
    let a ← clock "timezone"
    let b ← clock "altzone"
    negM (← itemOf (Dt.tupleV [a, b]) d)) (standard v)
def ZoneOf (v : V) (w : World) (s : S) (y : R V) : Prop := Clock s "daylight" y fun b => IfV b w s y
  (fun s => Got (ItemOfAt v (.int 8) w s) y fun d s => Got (CmpAt .eq d (.int (-1)) w s) y fun e s =>
    Got (fun z => IfV e w s z (fun s => On (w.ask "time.mktime" [v] s) z fun m s => On (w.ask "time.localtime" [m] s) z fun l s => ItemOfAt l (.int 8) w s z) fun s => z = (.ok d, s)) y fun d s =>
    Clock s "timezone" y fun a => Clock s "altzone" y fun b => Got (ItemOfAt (Dt.tupleV [a, b]) d w s) y fun g s => NegAt g w s y)
  fun s => Clock s "timezone" y fun a => NegAt a w s y
theorem zoneOf_iff {v w s y} : ZoneOf v w s y ↔ y = zoneOf v w s := by
  unfold zoneOf standard; rw [bind_run]
  refine clock_iff fun _ => ifV_iff (fun _ => ?_) fun _ => by rw [bind_run]; exact clock_iff fun _ => neg_iff
  simp only [bind_run]
  exact got_iff (fun _ => itemOf_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => itemOf_iff) fun _ => Iff.rfl) fun _ _ =>
    clock_iff fun _ => clock_iff fun _ => got_iff (fun _ => itemOf_iff) fun _ _ => neg_iff
/-- The members of `*u`, which are taken when the call is made, behind the other arguments -/
def starred (n : Nat) (u : V) : M (List V) := match seqOf u with
  | some l => return l
  | none => if known u = true then raise (noStar u) else do forNext (← call "iter" [u]) (fun x a => return a ++ [x]) n []
def Starred (n : Nat) (u : V) (w : World) (s : S) (y : R (List V)) : Prop := (∀ l, seqOf u = some l → y = (.ok l, s)) ∧ (seqOf u = none → (known u = true → y = (.error (noStar u), s)) ∧
  (¬known u = true → On (w.ask "iter" [u] s) y fun it s => ForNext it (fun x a s z => z = (.ok (a ++ [x]), s)) w n [] s y))
theorem starred_iff {n u w s y} : Starred n u w s y ↔ y = starred n u w s := by
  refine (optR_iff (p := fun l => (.ok l, s)) (q := if known u = true then (.error (noStar u), s) else Then (w.ask "iter" [u] s) fun it s => forNext it (fun x a => return a ++ [x]) n [] w s) (fun _ => Iff.rfl)
    (if_iff Iff.rfl (on_iff fun _ _ => forNext_iff (body := fun x a => return a ++ [x]) (fun _ _ _ _ => Iff.rfl) _ _ _ _))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold starred; cases seqOf u with
  | some l => rfl
  | none => dsimp only; rw [ite_run]; rfl
def fromTuple (n : Nat) (v : V) : M V := do
  let g ← gmtoffOf v
  let g ← (if g = .none then zoneOf v else return g : M V)
  let d ← call "timedelta" [] [(cs "seconds", g)]
  let u ← sliceOf v "[:6]" (List.take 6)
  let z ← call "timezone" [d]
  call "datetime" (← starred n u) [(cs "tzinfo", z)]
def FromTuple (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (GmtoffOf v w s) y fun g s => Got (fun z => (g = .none → ZoneOf v w s z) ∧ (¬g = .none → z = (.ok g, s))) y fun g s => On (w.ask "timedelta" [] s [(cs "seconds", g)]) y fun d s => Got (SliceOf v "[:6]" (List.take 6) w s) y fun u s =>
  On (w.ask "timezone" [d] s) y fun z s => Got (Starred n u w s) y fun l s => y = w.ask "datetime" l s [(cs "tzinfo", z)]
theorem fromTuple_iff {n v w s y} : FromTuple n v w s y ↔ y = fromTuple n v w s := by
  unfold fromTuple; simp only [bind_run]
  exact got_iff (fun _ => gmtoffOf_iff) fun _ _ => got_iff (fun _ => by rw [ite_run]; exact if_iff zoneOf_iff Iff.rfl) fun _ _ => on_iff fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => starred_iff) fun _ _ => Iff.rfl
def unknownX : X := valueX "date_time not of a known type"
/-- `(v[0], v[-1]) == ('"', '"')`: both ends are read before one is compared. -/
def quotedText (v : V) (a b : M V) : M V := do
  let x ← endOf v false
  let z ← endOf v true
  ifV (← cmpM .eq x (st "\"")) (do ifV (← cmpM .eq z (st "\"")) a b) b
def QuotedText (v : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := Got (EndOf v false w s) y fun x s => Got (EndOf v true w s) y fun z s => Got (CmpAt .eq x (st "\"") w s) y fun r s => IfV r w s y (fun s => Got (CmpAt .eq z (st "\"") w s) y fun r s => IfV r w s y A B) B
theorem quotedText_iff {v w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : QuotedText v w s y A B ↔ y = quotedText v a b w s := by
  unfold quotedText; simp only [bind_run]
  exact got_iff (fun _ => endOf_iff) fun _ _ => got_iff (fun _ => endOf_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff h1 h2) h2
/-- The first is empty, so that January is 1. -/
def monthList : V := V.list (.str [] :: monthNames.map .str)
def monthText (d : V) : M T := do match textOf (← itemOf monthList (← method ".month" d [])) with | some t => return t | none => raise badShape
def written (d : V) : M V := do let m ← monthText d; method "strftime" d [.str (cs "\"%d-" ++ (m ++ cs "-%Y %H:%M:%S %z\""))]
def Written (d : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".month" d [] [] w s) y fun m s => Got (ItemOfAt monthList m w s) y fun t s => (∀ t', textOf t = some t' → Method "strftime" d [.str (cs "\"%d-" ++ (t' ++ cs "-%Y %H:%M:%S %z\""))] [] w s y) ∧ (textOf t = none → y = (.error badShape, s))
theorem written_iff {d w s y} : Written d w s y ↔ y = written d w s := by
  unfold written monthText; simp only [bind_run, then_then]
  refine got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => itemOf_iff) fun t s => ?_
  refine (optR_iff (p := fun t => method "strftime" d [.str (cs "\"%d-" ++ (t ++ cs "-%Y %H:%M:%S %z\""))] [] w s) (fun _ => method_iff) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases textOf t <;> rfl
def time2Internaldate (n : Nat) (v : V) : M V :=
  isA (numOf v).isSome v (Dt.tupleV [cls "int", cls "float"]) (do written (← method "astimezone" (← call "datetime.fromtimestamp" [v, cls "timezone.utc"]) []))
    (isA (tupleOf v).isSome v (cls "tuple") (do written (← fromTuple n v))
      (isA false v (cls "datetime") (do if (← call ".tzinfo" [v]) = .none then raise (valueX "date_time must be aware") else written v)
        (isA (isStr v) v (cls "str") (quotedText v (return v) (raise unknownX)) (raise unknownX))))
def Time2InternaldateAt (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop :=
  IsA (numOf v).isSome v (Dt.tupleV [cls "int", cls "float"]) w s y (fun s => On (w.ask "datetime.fromtimestamp" [v, cls "timezone.utc"] s) y fun d s => Got (Method "astimezone" d [] [] w s) y fun d s => Written d w s y) fun s =>
  IsA (tupleOf v).isSome v (cls "tuple") w s y (fun s => Got (FromTuple n v w s) y fun d s => Written d w s y) fun s =>
  IsA false v (cls "datetime") w s y (fun s => On (w.ask ".tzinfo" [v] s) y fun z s => (z = .none → y = (.error (valueX "date_time must be aware"), s)) ∧ (¬z = .none → Written v w s y)) fun s =>
  IsA (isStr v) v (cls "str") w s y (fun s => QuotedText v w s y (fun s => y = (.ok v, s)) fun s => y = (.error (valueX "date_time not of a known type"), s)) fun s => y = (.error (valueX "date_time not of a known type"), s)
theorem time2Internaldate_iff {n v w s y} : Time2InternaldateAt n v w s y ↔ y = time2Internaldate n v w s :=
  isA_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => written_iff) fun _ =>
  isA_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => fromTuple_iff) fun _ _ => written_iff) fun _ =>
  isA_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl written_iff) fun _ =>
  isA_iff (fun _ => quotedText_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
theorem starred_le (n u) : Le (starred n u) (starred (n + 1) u) := by
  unfold starred
  cases seqOf u with
  | some l => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => forNext_le n _)
theorem time2Internaldate_settled (v : V) : Settled fun n => time2Internaldate n v := settled fun n =>
  le_isA (le_refl _) (le_isA (le_bind (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun u => le_bind (le_refl _) fun _ => le_bind (starred_le n u) fun _ => le_refl _) fun _ => le_refl _) (le_refl _))

/-! ### __getattr__ of the module -/
def moduleGetattr (name : V) : M V := do
  ifV (← cmpM .eq name (st "__version__")) (do let _ ← call "_deprecated" [st "__version__"] [(cs "remove", Dt.tupleV [.int 3, .int 20])]; return st "2.60") (do
    let m ← (fun _ s => match s.attrs (cs "__name__") with | some v => (.ok v, s) | none => (.error badShape, s) : M V)
    let a ← reprM m
    let b ← reprM name
    raise (builtinX "AttributeError" [] (cs "module " ++ (a ++ (cs " has no attribute " ++ b)))))
def ModuleGetattrAt (name : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq name (st "__version__") w s) y fun r s => IfV r w s y (fun s => On (w.ask "_deprecated" [st "__version__"] s [(cs "remove", Dt.tupleV [.int 3, .int 20])]) y fun _ s => y = (.ok (st "2.60"), s)) fun s =>
  (∀ m, s.attrs (cs "__name__") = some m → Repr m w s y fun a s => Repr name w s y fun b s => y = (.error (builtinX "AttributeError" [] (cs "module " ++ (a ++ (cs " has no attribute " ++ b)))), s)) ∧ (s.attrs (cs "__name__") = none → y = (.error badShape, s))
theorem moduleGetattr_iff {n w s y} : ModuleGetattrAt n w s y ↔ y = moduleGetattr n w s := by
  unfold moduleGetattr; rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun s => ?_
  refine (optR_iff (p := fun m => Then (reprM m w s) fun a s => Then (reprM n w s) fun b s => (.error (builtinX "AttributeError" [] (cs "module " ++ (a ++ (cs " has no attribute " ++ b)))), s)) (fun _ => repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  simp only [bind_run]; cases s.attrs (cs "__name__") <;> rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
