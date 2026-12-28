import PyLean.CoreLibs.ValMod.CkSave
import PyLean.CoreLibs.ValMod.Words3
import PyLean.CoreLibs.ValMod.DateLaws

/-! Statements about the headers, cookies and jars of http.cookiejar on actual values, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)
open Wo

/-- Pairs of a name and a text or nothing -/
abbrev Ps := List (T × Option T)

/-! ### Header words -/

/-- The list that `split_header_words` gives -/
def splitF (n : Nat) (v : V) : Except V V := match splitHeaderWords Wsh n v ⟨[], none, none⟩ with
  | (.ok (.name "result"), s) => .ok (match s.out with | some l => .lst l | none => .none) | (.ok _, _) => .error .none | (.error e, _) => .error e
def joinF (n : Nat) (v : V) : Except V V := (joinHeaderWords Wjo n v ⟨[], [], none, none⟩).1
def nsF (cy : Int) (n : Nat) (v : V) : Except V V := match parseNsHeaders (Wns fun t => (http2time (Wpt cy) (.str t) ()).1) n v ⟨[], [], none, none⟩ with
  | (.ok (.name "result"), s) => .ok (match s.out with | some l => .lst l | none => .none) | (.ok _, _) => .error .none | (.error e, _) => .error e
def Tokens (l : Ps) : Prop := ∀ p ∈ l, p.1 ≠ [] ∧ ∀ c ∈ p.1, isTok c = true
/-- The items of each text by the grammar `Reads`, their pairs in one list for each stretch between commas -/
def SplitLaw (f : Nat → V → Except V V) : Prop := ∀ (xs : List (T × List Item)), (∀ x ∈ xs, Reads x.1 x.2) → ∀ n, xs.length < n → (∀ x ∈ xs, x.1.length < n) → f n (.lst (xs.map (.str ·.1))) = .ok (.lst ((xs.flatMap (bunch ·.2 [])).map lV))
def JoinLaw (f : Nat → V → Except V V) : Prop := ∀ (ls : List Ps) n, ls.length < n → (∀ l ∈ ls, l.length < n) → f n (.lst (ls.map lV)) = .ok (.str (joinText ls))
/-- The header without its parameters, the parameters of a header, by `;`, `=` and the blanks; the dates by the body of `http2time` -/
def NsLaw (cy : Int) (f : Nat → V → Except V V) : Prop := ∀ (hs : List T) n, hs.length < n → (∀ t ∈ hs, t.length + 1 < n) → f n (.lst (hs.map .str)) = allOf (fun t => (http2time (Wpt cy) (.str t) ()).1) (hs.map (fields 59))
def WordValues : Prop :=
  SplitLaw splitF ∧ (∀ t, ∃ is, Reads t is ∧ ∀ is', Reads t is' → is' = is) ∧ JoinLaw joinF ∧
  (∀ ls : List Ps, (∀ l ∈ ls, Tokens l) → ∀ n, 1 < n → (joinText ls).length < n → splitF n (.lst [.str (joinText ls)]) = .ok (.lst ((ls.filter (· ≠ [])).map lV))) ∧
  ∀ cy, 0 ≤ cy ∧ cy ≤ 9000 → NsLaw cy (nsF cy) ∧ (∀ p, Param p (param p).1 (param p).2 ∧ ∀ k v, Param p k v → (k, v) = param p) ∧ ∀ t : T, t.length ≤ 4300 → (http2time (Wpt cy) (.str t) ()).1 = httpSecs cy t
theorem split_law : SplitLaw splitF := fun xs hx n h1 h2 => by
  obtain ⟨s', h, h3⟩ := Wo.split_v n xs hx h1 h2
  unfold splitF; rw [h]; simp only [h3]
theorem back_of {f : Nat → V → Except V V} (hf : SplitLaw f) (ls : List Ps) (h : ∀ l ∈ ls, Tokens l) (n : Nat) (h1 : 1 < n) (h2 : (joinText ls).length < n) : f n (.lst [.str (joinText ls)]) = .ok (.lst ((ls.filter (· ≠ [])).map lV)) := by
  obtain ⟨is, h3, h4⟩ := split_join ls h
  have := hf [(joinText ls, is)] (by simpa using h3) n h1 (by simpa using h2)
  rw [show ([(joinText ls, is)] : List (T × List Item)).map (.str ·.1) = [V.str (joinText ls)] from rfl] at this
  rw [this]; simp [h4]
theorem wordValues_proven : WordValues := by
  refine ⟨split_law, fun t => ?_, fun ls n h1 h2 => ?_, back_of split_law, fun cy hc => ⟨fun hs n h1 h2 => ?_, param_is, fun t ht => by rw [http2time_v cy () t ht hc]⟩⟩
  · obtain ⟨is, h⟩ := reads_ex _ t (Nat.lt_succ_self _)
    exact ⟨is, h, fun _ h' => reads_one h' h⟩
  · obtain ⟨s', h⟩ := join_v n ls h1 h2
    unfold joinF; rw [h]
  · obtain ⟨r, s', h, h3⟩ := parseNs_v _ n hs h1 h2
    unfold nsF; rw [h]
    cases r with
    | error e => exact h3.symm
    | ok v => obtain ⟨rfl, o, h4, h5⟩ := h3; simp only [h4]; exact h5.symm

/-! ### Wrong functions for the words -/

/-- What a function of the pairs makes of the right answer -/
def redo (g : List Ps → List Ps) (n : Nat) (v : V) : Except V V := match splitF n v with
  | .ok (.lst l) => .ok (.lst ((g (l.map fun x => match x with | .lst l => l.map (fun p => match p with | .tup [.str a, .str b] => (a, some b) | .tup [.str a, _] => (a, none) | _ => ([], none)) | _ => [])).map lV))
  | r => r
/-- The pairs of a result, to compare -/
def pairsO (r : Except V V) : Option (List Ps) := match r with
  | .ok (.lst l) => some (l.map fun x => match x with | .lst l => l.map (fun p => match p with | .tup [.str a, .str b] => (a, some b) | .tup [.str a, _] => (a, none) | _ => ([], none)) | _ => [])
  | _ => none
theorem pairs_lV (ls : List Ps) : pairsO (.ok (.lst (ls.map lV))) = some ls := by
  have : ∀ l : Ps, (l.map pV).map (fun p => match p with | .tup [.str a, .str b] => ((a, some b) : T × Option T) | .tup [.str a, _] => (a, none) | _ => ([], none)) = l := by
    intro l; rw [List.map_map]
    conv => rhs; rw [← List.map_id l]
    refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨a, _ | b⟩ <;> rfl
  simp only [pairsO, List.map_map, Option.some.injEq]
  conv => rhs; rw [← List.map_id ls]
  exact List.map_congr_left fun l _ => this l
theorem split_no (f : Nat → V → Except V V) (ls : List Ps) (h : (ls.all fun l => l.all fun p => p.1 ≠ [] ∧ p.1.all isTok = true) = true) (h0 : ls.filter (· ≠ []) = ls) (h2 : (joinText ls).length < 99) (hn : pairsO (f 99 (.lst [.str (joinText ls)])) ≠ some ls) : ¬SplitLaw f := by
  intro hf
  have ht : ∀ l ∈ ls, Tokens l := fun l hl p hp => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h l hl) p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, List.all_eq_true.1 this.2⟩
  rw [back_of hf ls ht 99 (by omega) h2, h0, pairs_lV] at hn
  exact hn rfl
/-- By every comma, `;` and `=`, also those between quotes -/
def splitBad1 (_ : Nat) : V → Except V V
  | .lst l => .ok (.lst ((l.flatMap fun v => match v with
    | .str t => (fields 44 t).map fun h => (fields 59 h).map fun p => ((param p).1, (param p).2.map unq)
    | _ => []).map lV))
  | _ => .error .none
theorem redo_no (g : List Ps → List Ps) (ls : List Ps) (h : (ls.all fun l => l.all fun p => p.1 ≠ [] ∧ p.1.all isTok = true) = true) (h0 : ls.filter (· ≠ []) = ls) (h2 : (joinText ls).length < 99) (hn : g ls ≠ ls) : ¬SplitLaw (redo g) := by
  refine split_no _ ls h h0 h2 ?_
  have ht : ∀ l ∈ ls, Tokens l := fun l hl p hp => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h l hl) p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, List.all_eq_true.1 this.2⟩
  unfold redo
  rw [back_of split_law ls ht 99 (by omega) h2, h0]
  have := pairs_lV ls
  simp only [pairsO, Option.some.injEq] at this ⊢
  rw [this]
  have := pairs_lV (g ls)
  simp only [pairsO, Option.some.injEq] at this
  rw [this]; simpa using hn
def x1 : List Ps := [[(cs "a", some (cs "1,2")), (cs "b", none)]]
def x2 : List Ps := [[(cs "a", some (cs "x\"y"))]]
def x3 : List Ps := [[(cs "a", none)], [(cs "b", none)]]
theorem split_w1 : ¬SplitLaw splitBad1 := split_no _ x1 (by decide) (by decide) (by decide) (by decide)
/-- The backslashes stay in the value. -/
theorem split_w2 : ¬SplitLaw (redo (·.map (·.map fun p => (p.1, p.2.map escq)))) := redo_no _ x2 (by decide) (by decide) (by decide) (by decide)
/-- One list for a text, whatever its commas -/
theorem split_w3 : ¬SplitLaw (redo fun ls => [ls.flatten]) := redo_no _ x3 (by decide) (by decide) (by decide) (by decide)
/-- A name without `=` with the value "" -/
theorem split_w4 : ¬SplitLaw (redo (·.map (·.map fun p => (p.1, some (p.2.getD []))))) := redo_no _ x3 (by decide) (by decide) (by decide) (by decide)

/-- A function of the pairs, on the value -/
def onPs (g : List Ps → T) (_ : Nat) (v : V) : Except V V := match pairsO (.ok v) with | some l => .ok (.str (g l)) | none => .error .none
theorem join_no (g : List Ps → T) (ls : List Ps) (h1 : (ls.length < 9 ∧ (ls.all fun l => l.length < 9) = true)) (h : g ls ≠ joinText ls) : ¬JoinLaw (onPs g) := by
  intro hf
  have := hf ls 9 h1.1 (fun l hl => by simpa using List.all_eq_true.1 h1.2 l hl)
  unfold onPs at this
  rw [pairs_lV] at this
  exact h (V.str.inj (Except.ok.inj this))
def joinWith (one : T × Option T → T) (sep : String) (ls : List Ps) : T := joinT (cs sep) ((ls.filter (· ≠ [])).map fun l => joinT (cs "; ") (l.map one))
/-- No quotes at all -/
theorem join_w1 : ¬JoinLaw (onPs (joinWith (fun p => match p.2 with | none => p.1 | some v => p.1 ++ 61 :: v) ", ")) := join_no _ x1 (by decide) (by decide)
/-- Quotes, but no backslash before a quote in the value -/
theorem join_w2 : ¬JoinLaw (onPs (joinWith (fun p => match p.2 with | none => p.1 | some v => if v ≠ [] ∧ v.all isJt = true then p.1 ++ 61 :: v else p.1 ++ 61 :: 34 :: (v ++ [34])) ", ")) := join_no _ x2 (by decide) (by decide)
/-- An empty value without quotes -/
theorem join_w3 : ¬JoinLaw (onPs (joinWith (fun p => match p.2 with | none => p.1 | some v => if v.all isJt = true then p.1 ++ 61 :: v else p.1 ++ 61 :: 34 :: (escq v ++ [34])) ", ")) := join_no _ [[(cs "a", some [])]] (by decide) (by decide)
/-- An empty list gives an empty part. -/
theorem join_w4 : ¬JoinLaw (onPs fun ls => joinT (cs ", ") (ls.map fun l => joinT (cs "; ") (l.map showP))) := join_no _ [[], [(cs "a", none)]] (by decide) (by decide)

/-- `parse_ns_headers` with another reading of a parameter and other ends -/
def nsBad (one : T → T × Option T) (at1 : T × Option T → T × Option T) (ver : Bool) (_ : Nat) (v : V) : Except V V := match v with
  | .lst l => .ok (.lst ((l.map fun v => match v with
    | .str t => (match (fields 59 t).map one with | [] => [] | p :: ps => p :: ps.map at1 ++ if ver = true then [(cs "version", some (cs "0"))] else [])
    | _ => []).map lV))
  | _ => .error .none
theorem ns_no (f : Nat → V → Except V V) (t : String) (w : List Ps) (h1 : (cs t).length < 98) (h2 : ∀ h, allOf h [fields 59 (cs t)] = .ok (.lst (w.map lV))) (h : pairsO (f 99 (.lst [.str (cs t)])) ≠ some w) : ¬NsLaw 2000 f := by
  intro hf
  have := hf [cs t] 99 (by simp) (by intro u hu; rw [List.mem_singleton.1 hu]; omega)
  rw [show ([cs t].map V.str) = [V.str (cs t)] from rfl] at this
  rw [this, show [cs t].map (fields 59) = [fields 59 (cs t)] from rfl, h2, pairs_lV] at h
  exact h rfl
def lowK (p : T × Option T) : T × Option T := (if lower p.1 ∈ known then lower p.1 else p.1, p.2)
/-- The names keep their capitals. -/
theorem ns_w1 : ¬NsLaw 2000 (nsBad param id true) := ns_no _ "a=1; Path=/" [[(cs "a", some (cs "1")), (cs "path", some (cs "/")), (cs "version", some (cs "0"))]] (by decide) (fun _ => rfl) (by decide)
/-- No version is added. -/
theorem ns_w2 : ¬NsLaw 2000 (nsBad param lowK false) := ns_no _ "a=1; Path=/" [[(cs "a", some (cs "1")), (cs "path", some (cs "/")), (cs "version", some (cs "0"))]] (by decide) (fun _ => rfl) (by decide)
/-- The name of the cookie too is put in lower case if it is that of an attribute. -/
theorem ns_w3 : ¬NsLaw 2000 (nsBad (fun p => lowK (param p)) lowK true) := ns_no _ "Path=1" [[(cs "Path", some (cs "1")), (cs "version", some (cs "0"))]] (by decide) (fun _ => rfl) (by decide)
/-- A name without `=` with the value "" -/
theorem ns_w4 : ¬NsLaw 2000 (nsBad (fun p => ((param p).1, some ((param p).2.getD []))) lowK true) := ns_no _ "a=1; secure" [[(cs "a", some (cs "1")), (cs "secure", none), (cs "version", some (cs "0"))]] (by decide) (fun _ => rfl) (by decide)
end PyLean.CoreLibs.ValMod.Ja
