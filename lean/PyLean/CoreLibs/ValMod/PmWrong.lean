import PyLean.CoreLibs.ValMod.PmVal

/-! Two statements about the parameters that are false, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Pm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open Wo (joinT)

def ParamValues : Prop := KeptLaw keptF ∧ SetLaw setF ∧ DelLaw delF ∧ BoundLaw boundF
theorem paramValues_proven : ParamValues := ⟨keptLaw_proven, setLaw_proven, delLaw_proven, boundLaw_proven⟩

def okIs (r : Except V (List T)) (l : List T) : Bool := match r with | .ok m => decide (m = l) | .error _ => false
theorem okIs_eq {r : Except V (List T)} {l : List T} (h : okIs r l = true) : r = .ok l := by
  unfold okIs at h
  cases r with
  | ok m => rw [of_decide_eq_true h]
  | error e => cases h
def ct : T := cs "Content-Type"
/-- A message with `Content-Type: text/plain; a=...` -/
def pa (l : List Prm) : Pa := ⟨fun _ => [], fun _ => [], fun _ => l, fun _ _ => l, fun _ => cs "('utf-8', '', '\"x\"')", fun _ => none⟩
def tp : Prm := (cs "text/plain", .str [])
def seta (k v : T) : SetA := ⟨k, .str v, ct, true, .none, [], false⟩

/-- set_param gives a parameter that is in the header the new value, in its place. -/
def SetReplaces : Prop := ∀ p hs a t l, ix a.header hs = some t → a.replace = false → p.refuse a.header = none → (∃ x ∈ p.prm t a.requote, isPrm a.param x = true) →
  fmtAll a.requote ((p.prm t a.requote).map fun x => if isPrm a.param x = true then (a.param, a.val) else x) = .ok l → ix a.header (setF p hs a).2 = some (together l)
theorem setReplaces_refuted : ¬SetReplaces := by
  intro h
  have := h (pa [tp, (cs "a", .str [])]) [(ct, cs "text/plain; a=\"\"")] (seta (cs "a") (cs "x")) (cs "text/plain; a=\"\"") [cs "text/plain", cs "a=\"x\""] (by decide +kernel) rfl rfl ⟨(cs "a", .str []), by simp [pa], by decide +kernel⟩ (okIs_eq (by decide +kernel))
  exact absurd this (by decide +kernel)
/-- set_boundary keeps the other parameters: one with the tuple of RFC 2231 is in the new text as `name*=`. -/
def BoundaryKeeps : Prop := ∀ p hs b t k l, ix (cs "content-type") hs = some t → (k, V.tup l) ∈ p.kept t → (∀ h, p.refuse h = none) → lower k ≠ cs "boundary" → ∃ t' x y, ix (cs "content-type") (boundF p hs b).2 = some t' ∧ t' = x ++ (k ++ cs "*=") ++ y
def pr : Pa := pa [(cs "multipart/mixed", .str []), (cs "name", .tup [.str (cs "utf-8"), .str [], .str (cs "\"x\"")])]
theorem boundaryKeeps_refuted : ¬BoundaryKeeps := by
  intro h
  obtain ⟨t, x, y, h1, h2⟩ := h pr [(ct, cs "multipart/mixed; name*=utf-8''x")] (cs "b") (cs "multipart/mixed; name*=utf-8''x") (cs "name") [.str (cs "utf-8"), .str [], .str (cs "\"x\"")] (by decide +kernel) (by simp [pr, pa]) (fun _ => rfl) (by decide +kernel)
  have h3 : ix (cs "content-type") (boundF pr [(ct, cs "multipart/mixed; name*=utf-8''x")] (cs "b")).2 = some (cs "multipart/mixed; name=('utf-8', '', '\"x\"'); boundary=\"b\"") := by decide +kernel
  rw [h3] at h1; injection h1 with h1; subst h1
  have h4 : 42 ∈ cs "multipart/mixed; name=('utf-8', '', '\"x\"'); boundary=\"b\"" := by rw [h2]; simp [cs]
  exact absurd h4 (by decide)

/-! ### Wrong functions -/

/-- splits at the last `=` -/
def kp_w1 (p : Pa) (hs : Heads) (d : V) (h : T) : Except V V := match ix h hs with
  | none => .ok d
  | some t => .ok (.lst ((p.dec ((p.split t).map fun t => if 61 ∈ t then (strip ((t.reverse.dropWhile (· != 61)).drop 1).reverse, strip (t.reverse.takeWhile (· != 61)).reverse) else (strip t, []))).map prV))
/-- does not strip the value -/
def kp_w2 (p : Pa) (hs : Heads) (d : V) (h : T) : Except V V := match ix h hs with
  | none => .ok d
  | some t => .ok (.lst ((p.dec ((p.split t).map fun t => if 61 ∈ t then (strip (t.takeWhile (· != 61)), (t.dropWhile (· != 61)).drop 1) else (strip t, []))).map prV))
/-- leaves a piece without `=` out -/
def kp_w3 (p : Pa) (hs : Heads) (d : V) (h : T) : Except V V := match ix h hs with
  | none => .ok d
  | some t => .ok (.lst ((p.dec (((p.split t).filter fun t => t.contains 61).map half)).map prV))
theorem halves_one {t : T} {r : T × T} (h : Halves t r) : r = half t := by
  unfold half
  rcases h with ⟨h1, h2⟩ | ⟨a, b, rfl, h1, h2⟩
  · rw [if_neg h1, h2]
  · rw [if_pos (by simp), h2]
    have h3 := Wo.dropW_split (· != 61) a (61 :: b) (fun d hd => by simp; rintro rfl; exact h1 hd) (by simp)
    rw [h3.1, h3.2]; rfl
def pairOf : V → Option (T × T) | .tup [.str a, .str b] => some (a, b) | _ => none
def pairsO (r : Except V V) : List (T × T) := match r with | .ok (.lst l) => l.filterMap pairOf | _ => []
/-- `_parseparam` gives one piece, `decode_params` nothing new. -/
def pk (t : T) : Pa := ⟨fun _ => [t], fun l => l.map fun x => (x.1, .str x.2), fun _ => [], fun _ _ => [], fun _ => [], fun _ => none⟩
theorem kp_no (f : Pa → Heads → V → T → Except V V) (t : T) (h : pairsO (f (pk t) [(ct, t)] .none ct) ≠ [half t]) : ¬KeptLaw f := by
  intro hf
  obtain ⟨l, h1, h2, h3⟩ := (hf (pk t) [(ct, t)] .none ct).2 t (by unfold ix isNamed; simp)
  have h1' : l.length = 1 := h1
  match l, h1' with
  | [r], _ =>
    have : r = half t := halves_one (h2 0 t r rfl rfl)
    subst this
    rw [h3] at h; exact h rfl
theorem kp_w1_no : ¬KeptLaw kp_w1 := kp_no _ (cs "a=b=c") (by decide +kernel)
theorem kp_w2_no : ¬KeptLaw kp_w2 := kp_no _ (cs "a= b") (by decide +kernel)
theorem kp_w3_no : ¬KeptLaw kp_w3 := kp_no _ (cs "a") (by decide +kernel)

/-- puts the new parameter at the end -/
def st_w1 (p : Pa) (hs : Heads) (a : SetA) : Except V Unit × Heads := match ix a.header hs with
  | some t => match fmtAll a.requote (((p.prm t a.requote).filter fun x => !isPrm a.param x) ++ [(a.param, a.val)]) with | .ok l => (.ok (), (hs.filter fun x => !isNamed a.header x) ++ [(a.header, together l)]) | .error e => (.error e, hs)
  | none => setF p hs a
/-- compares the names with their case -/
def st_w2 (p : Pa) (hs : Heads) (a : SetA) : Except V Unit × Heads := match ix a.header hs with
  | some t => match fmtAll a.requote (if (p.prm t a.requote).any (fun x => x.1 == a.param) then (p.prm t a.requote).map fun x => if x.1 = a.param then (a.param, a.val) else x else p.prm t a.requote ++ [(a.param, a.val)]) with | .ok l => (.ok (), (hs.filter fun x => !isNamed a.header x) ++ [(a.header, together l)]) | .error e => (.error e, hs)
  | none => setF p hs a
/-- leaves the header in its place among the headers -/
def st_w3 (p : Pa) (hs : Heads) (a : SetA) : Except V Unit × Heads := setF p hs { a with replace := true }
/-- drops the language and the charset -/
def st_w4 (p : Pa) (hs : Heads) (a : SetA) : Except V Unit × Heads := setF p hs { a with charset := .none }
theorem has_dec (p : Pa) (hs : Heads) (n k : T) (b : Bool) (h : truthV (match ix n hs with | some t => ((p.prm t true).find? (isPrm k)).elim V.none (·.2) | none => .none) = b) : Has p hs n k ↔ b = true :=
  ⟨fun x => h.symm.trans ((has_iff p hs n k).1 x), fun x => (has_iff p hs n k).2 (h.trans x)⟩
theorem st_no (f : Pa → Heads → SetA → Except V Unit × Heads) (p : Pa) (hs : Heads) (a : SetA) (t : T) (l : List T) (ht : ix a.header hs = some t)
    (h1 : truthV (match ix a.header hs with | some t => ((p.prm t true).find? (isPrm a.param)).elim V.none (·.2) | none => .none) = true) (hr : a.replace = false) (hq : p.refuse a.header = none)
    (h2 : fmtAll a.requote ((p.prm t a.requote).map fun x => if isPrm a.param x = true then (a.param, a.val) else x) = .ok l)
    (h3 : ix a.header hs ≠ some (together l)) (h : (f p hs a).2 ≠ (hs.filter fun x => !isNamed a.header x) ++ [(a.header, together l)]) : ¬SetLaw f := by
  intro hf
  have := (hf p hs a).1 ((has_dec p hs a.header a.param true h1).2 rfl) t ht
  rw [h2] at this
  have this : Stored p a.header (together l) a.replace hs (f p hs a) := this
  unfold Stored at this; rw [if_neg h3, hr, if_neg (by simp), hq] at this
  rw [this] at h; exact h rfl
def hs2 : Heads := [(ct, cs "t"), (cs "X", cs "y")]
theorem st_w1_no : ¬SetLaw st_w1 := st_no _ (pa [tp, (cs "a", .str (cs "1")), (cs "b", .str (cs "2"))]) hs2 (seta (cs "a") (cs "x")) (cs "t") [cs "text/plain", cs "a=\"x\"", cs "b=\"2\""] (by decide +kernel) (by decide +kernel) rfl rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem st_w2_no : ¬SetLaw st_w2 := st_no _ (pa [tp, (cs "A", .str (cs "1"))]) hs2 (seta (cs "a") (cs "x")) (cs "t") [cs "text/plain", cs "a=\"x\""] (by decide +kernel) (by decide +kernel) rfl rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem st_w3_no : ¬SetLaw st_w3 := st_no _ (pa [tp, (cs "a", .str (cs "1"))]) hs2 (seta (cs "a") (cs "x")) (cs "t") [cs "text/plain", cs "a=\"x\""] (by decide +kernel) (by decide +kernel) rfl rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem st_w4_no : ¬SetLaw st_w4 := st_no _ (pa [tp, (cs "a", .str (cs "1"))]) hs2 { seta (cs "a") (cs "x") with charset := .str (cs "utf-8") } (cs "t") [cs "text/plain", cs "a*=utf-8''x"] (by decide +kernel) (by decide +kernel) rfl rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- compares the names with their case -/
def dl_w1 (p : Pa) (hs : Heads) (k n : T) (q : Bool) : Except V Unit × Heads := match ix n hs with
  | some t => match fmtAll q ((p.prm t q).filter fun x => x.1 != k) with | .ok l => (.ok (), (hs.filter fun x => !isNamed n x) ++ [(n, together l)]) | .error e => (.error e, hs)
  | none => (.ok (), hs)
/-- takes only the first of the name away -/
def dl_w2 (p : Pa) (hs : Heads) (k n : T) (q : Bool) : Except V Unit × Heads := match ix n hs with
  | some t => match fmtAll q ((p.prm t q).eraseP (isPrm k)) with | .ok l => (.ok (), (hs.filter fun x => !isNamed n x) ++ [(n, together l)]) | .error e => (.error e, hs)
  | none => (.ok (), hs)
/-- does not quote the values again -/
def dl_w3 (p : Pa) (hs : Heads) (k n : T) (_ : Bool) : Except V Unit × Heads := delF p hs k n false
theorem dl_no (f : Pa → Heads → T → T → Bool → Except V Unit × Heads) (p : Pa) (l : List T) (hq : p.refuse ct = none) (h2 : fmtAll true ((p.prm (cs "t") true).filter fun x => !isPrm (cs "a") x) = .ok l)
    (h3 : cs "t" ≠ together l) (h : (f p hs2 (cs "a") ct true).2 ≠ [(cs "X", cs "y"), (ct, together l)]) : ¬DelLaw f := by
  intro hf
  have hi : ix ct hs2 = some (cs "t") := by decide +kernel
  have := (hf p hs2 (cs "a") ct true).2 (cs "t") hi
  rw [h2] at this
  have this : Stored p ct (together l) false hs2 (f p hs2 (cs "a") ct true) := this
  unfold Stored at this; rw [hi, if_neg (fun h' => h3 (by injection h')), if_neg (by simp), hq] at this
  rw [this] at h
  have h4 : hs2.filter (fun x => !isNamed ct x) = [(cs "X", cs "y")] := by decide +kernel
  rw [h4] at h; exact h rfl
theorem dl_w1_no : ¬DelLaw dl_w1 := dl_no _ (pa [tp, (cs "A", .str (cs "1"))]) [cs "text/plain"] rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem dl_w2_no : ¬DelLaw dl_w2 := dl_no _ (pa [tp, (cs "a", .str (cs "1")), (cs "a", .str (cs "2"))]) [cs "text/plain"] rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem dl_w3_no : ¬DelLaw dl_w3 := dl_no _ (pa [tp, (cs "b", .str (cs "1"))]) [cs "text/plain", cs "b=\"1\""] rfl (okIs_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- puts the boundary at the end always -/
def bd_w1 (p : Pa) (hs : Heads) (b : T) : Except V Unit × Heads := boundF { p with kept := fun t => (p.kept t).filter fun x => lower x.1 != cs "boundary" } hs b
/-- does not quote it -/
def bd_w2 (p : Pa) (hs : Heads) (b : T) : Except V Unit × Heads := match ix (cs "content-type") hs with
  | some t => (.ok (), hs.map fun h => if lower h.1 = cs "content-type" then (h.1, joinT (cs "; ") ((p.kept t).map (fun x => if lower x.1 = cs "boundary" then cs "boundary=" ++ b else written p.rep x))) else h)
  | none => boundF p hs b
/-- puts the header at the end -/
def bd_w3 (p : Pa) (hs : Heads) (b : T) : Except V Unit × Heads := let r := boundF p hs b; (r.1, (r.2.filter fun x => !isNamed ct x) ++ r.2.filter (isNamed ct))
theorem bd_no (f : Pa → Heads → T → Except V Unit × Heads) (h : (f (pa [tp, (cs "BOUNDARY", .str (cs "1")), (cs "c", .str (cs "2"))]) hs2 (cs "b")).2 ≠ [(ct, cs "text/plain; boundary=\"b\"; c=2"), (cs "X", cs "y")]) : ¬BoundLaw f := by
  intro hf
  have := (hf (pa [tp, (cs "BOUNDARY", .str (cs "1")), (cs "c", .str (cs "2"))]) hs2 (cs "b") (by
    intro t x hx; left; simp [pa, tp] at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩) (fun _ _ => rfl)).2 (cs "t") (by decide +kernel)
  rw [this] at h; exact h (by decide +kernel)
theorem bd_w1_no : ¬BoundLaw bd_w1 := bd_no _ (by decide +kernel)
theorem bd_w2_no : ¬BoundLaw bd_w2 := bd_no _ (by decide +kernel)
theorem bd_w3_no : ¬BoundLaw bd_w3 := bd_no _ (by decide +kernel)
end PyLean.CoreLibs.ValMod.Pm
