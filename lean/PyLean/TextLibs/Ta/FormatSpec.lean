import PyLean.TextLibs.Ta.WriteSpec
import PyLean.TextLibs.Ta.BackSpec

/-!
The three formats, `tobuf`, `frombuf` and the values of pax records.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-! ### Steps -/

section
variable {α β : Type} {s : Info}
theorem s_lift {x : Py α} {k : α → IM β} : (lift x >>= k) s = match x with | .ok a => k a s | .error e => (.error e, s) := by cases x <;> rfl
theorem s_set {f : Info → Info} {k : Unit → IM β} : (setI f >>= k) s = k () (f s) := rfl
theorem s_get {k : Info → IM β} : (getI >>= k) s = k s s := rfl
theorem s_key {n : String} {x : Option T} {k : T → IM β} : (key n x >>= k) s = match x with | some a => k a s | none => (.error (keyErr n), s) := by cases x <;> rfl
theorem s_raise {e : PyExc} : (raise e : IM β) s = (.error e, s) := rfl
theorem s_pure {a : α} : (pure a : IM α) s = (.ok a, s) := rfl
theorem s_lift' {x : Py α} : (lift x : IM α) s = (x, s) := rfl
theorem s_pure' {a : α} {k : α → IM β} : (pure a >>= k) s = k a s := rfl
end

theorem keyErr_l : keyErr "linkname" = .keyError "'linkname'" := rfl
theorem keyErr_n : keyErr "name" = .keyError "'name'" := rfl

/-! ### ustar -/

/-- What `create_ustar_header` gives, and what is in the dictionary then: magic always; prefix and name only if the name is longer than 100 bytes and could be cut. linkname is looked at first. -/
def UstarSpec (f : Txt → T → T → IM B) : Prop := ∀ (W : Txt) (e r : T) (i : Info),
  let j := { i with magic := some [117, 115, 116, 97, 114, 0, 48, 48] }
  (i.linkname = none → f W e r i = (.error (.keyError "'linkname'"), j)) ∧ ∀ l, i.linkname = some l →
    (∀ x, W.enc e r l = .error x → f W e r i = (.error x, j)) ∧ ∀ lb, W.enc e r l = .ok lb → (100 < lb.length → f W e r i = (.error (.valueError "linkname is too long"), j)) ∧ (lb.length ≤ 100 →
      (i.name = none → f W e r i = (.error (.keyError "'name'"), j)) ∧ ∀ n, i.name = some n → (∀ x, W.enc e r n = .error x → f W e r i = (.error x, j)) ∧ ∀ nb, W.enc e r n = .ok nb →
        (nb.length ≤ 100 → f W e r i = (createHeader W j 0 e r, j)) ∧ (100 < nb.length →
          (∀ x, posixSplit W n e r = .error x → f W e r i = (.error x, j)) ∧ ∀ p m, posixSplit W n e r = .ok (p, m) → f W e r i = (createHeader W { j with prefix_ := some p, name := some m } 0 e r, { j with prefix_ := some p, name := some m })))
theorem ustar_spec : UstarSpec createUstar := by
  intro W e r i; dsimp only
  refine ⟨fun h => ?_, fun l h => ⟨fun x hx => ?_, fun lb hl => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun n h2 => ⟨fun x hx => ?_, fun nb hn => ⟨fun h3 => ?_, fun h3 => ⟨fun x hx => ?_, fun p m hs => ?_⟩⟩⟩⟩⟩⟩⟩
  all_goals unfold createUstar
  all_goals simp only [s_set, s_get, s_key, s_lift, s_lift', s_raise, posixMagic, valueErr, keyErr_l, keyErr_n] at *
  all_goals simp [*, s_set, s_get, s_key, s_lift, s_lift', s_raise, keyErr_n, Nat.not_lt.2]

/-! ### GNU -/

/-- Before the header, whose numbers are in the format of GNU, come a block pair for a linkname and one for a name of more than 100 bytes, in this order. The header has the whole name, of which the first 100 bytes find room. The dictionary gets magic. -/
def GnuSpec (f : Txt → T → T → IM B) : Prop := ∀ (W : Txt) (e r : T) (i : Info),
  let j := { i with magic := some [117, 115, 116, 97, 114, 32, 32, 0] }
  let long := fun (s : T) (ty : B) (b : B) => if 100 < b.length then createGnuLong W s ty e r else .ok []
  (i.linkname = none → f W e r i = (.error (.keyError "'linkname'"), j)) ∧ ∀ l, i.linkname = some l →
    (∀ x, W.enc e r l = .error x → f W e r i = (.error x, j)) ∧ ∀ lb, W.enc e r l = .ok lb → (∀ x, long l [75] lb = .error x → f W e r i = (.error x, j)) ∧ ∀ b1, long l [75] lb = .ok b1 →
      (i.name = none → f W e r i = (.error (.keyError "'name'"), j)) ∧ ∀ n, i.name = some n → (∀ x, W.enc e r n = .error x → f W e r i = (.error x, j)) ∧ ∀ nb, W.enc e r n = .ok nb →
        (∀ x, long n [76] nb = .error x → f W e r i = (.error x, j)) ∧ ∀ b2, long n [76] nb = .ok b2 → f W e r i = ((createHeader W j 1 e r).map (b1 ++ b2 ++ ·), j)
theorem gnu_spec : GnuSpec createGnu := by
  intro W e r i; dsimp only
  refine ⟨fun h => ?_, fun l h => ⟨fun x hx => ?_, fun lb hl => ⟨fun x hx => ?_, fun b1 h1 => ⟨fun h2 => ?_, fun n h2 => ⟨fun x hx => ?_, fun nb hn => ⟨fun x hx => ?_, fun b2 h3 => ?_⟩⟩⟩⟩⟩⟩
  all_goals unfold createGnu
  all_goals simp only [s_set, s_get, s_key, s_lift, s_lift', s_raise, gnuMagic, valueErr, keyErr_l, keyErr_n] at *
  · simp [*]
  · simp [*]
  · split at hx
    · next c => simp [*, s_lift]
    · cases hx
  · split at h1
    · next c => simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
    · next c => cases h1; simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
  · split at h1
    · next c => simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
    · next c => cases h1; simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
  · split at hx
    · next d => split at h1
                · next c => simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
                · next c => cases h1; simp [*, s_lift, s_key, s_get, s_pure', keyErr_n]
    · cases hx
  · split at h3 <;> split at h1
    · next d c => simp only [h, h2, hl, hn, if_pos c, if_pos d, s_lift, s_key, h1, h3, s_get]; generalize createHeader W _ 1 e r = o; cases o <;> rfl
    · next d c => cases h1; simp only [h, h2, hl, hn, if_neg c, if_pos d, s_lift, s_key, h3, s_get, s_pure']; generalize createHeader W _ 1 e r = o; cases o <;> rfl
    · next d c => cases h3; simp only [h, h2, hl, hn, if_pos c, if_neg d, s_lift, s_key, h1, s_get, s_pure']; generalize createHeader W _ 1 e r = o; cases o <;> rfl
    · next d c => cases h1; cases h3; simp only [h, h2, hl, hn, if_neg c, if_neg d, s_lift, s_key, s_get, s_pure']; generalize createHeader W _ 1 e r = o; cases o <;> rfl

/-! ### pax -/

/-- HasKey the dictionary `pax` the key? -/
def HasKey (pax : List (T × T)) (k : T) : Prop := ∃ v, (k, v) ∈ pax
instance (pax : List (T × T)) (k : T) : Decidable (HasKey pax k) := decidable_of_iff (∃ q ∈ pax, q.1 = k) ⟨fun ⟨q, h, e⟩ => ⟨q.2, by rw [← e]; exact h⟩, fun ⟨v, h⟩ => ⟨_, h, rfl⟩⟩
/-- The record that a text field needs: none if pax has the key; else the value, if ASCII cannot encode it or it is longer than its field -/
def textRec (W : Txt) (pax : List (T × T)) (name key : String) (v : Option (Option T)) (n : Nat) : Py (List (T × T)) :=
  if HasKey pax (cs key) then .ok [] else match v with
    | none => .error (.keyError ("'" ++ name ++ "'"))
    | some none => .error (.named "AttributeError" "'NoneType' object has no attribute 'encode'")
    | some (some s) => match W.enc (cs "ascii") (cs "strict") s with
      | .ok _ => .ok (if n < s.length then [(cs key, s)] else [])
      | .error e => if e.className = "UnicodeEncodeError" then .ok [(cs key, s)] else .error e
/-- What is in the dictionary for a number field then, and the record that it needs: a number that is not from 0 to 8^(digits-1)-1 becomes 0, any other float its round; both need a record with str of the first value, unless pax has the key. -/
def numRec (W : Txt) (pax : List (T × T)) (key : String) (v : Option Num) (digits : Nat) : Option Num × Py (List (T × T)) :=
  let rec_ := fun x : Num => if HasKey pax (cs key) then .ok [] else (W.str x).map fun s => [(cs key, s)]
  let fits := fun n : Int => (0 ≤ n ∧ n < 8 ^ (digits - 1) : Bool)
  match v with
  | none => (none, .error (.keyError ("'" ++ key ++ "'")))
  | some .none => (v, .error (.typeError "'<=' not supported between instances of 'int' and 'NoneType'"))
  | some (.int n) => if fits n then (v, .ok []) else (some (.int 0), rec_ (.int n))
  | some (.float x) => match W.round x with
    | .error e => (v, .error e)
    | .ok n => (some (.int (if fits n then n else 0)), rec_ (.float x))
/-- One after another, up to the first exception -/
def joinRecs : List (Py (List (T × T))) → Py (List (T × T))
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok a :: r => (joinRecs r).map (a ++ ·)
/-- `v` if all of `l` are fine, else `old`: a field behind an exception is as it was. -/
def upTo (l : List (Py (List (T × T)))) (v old : Option Num) : Option Num := match joinRecs l with | .ok _ => v | .error _ => old
/-- The texts and numbers are looked at in the order name, linkname, uname, gname, uid, gid, size, mtime. The records are those of pax_headers, which is not changed, and then those that the fields need, in this order. If there is one, the pax header comes first. The header has the new numbers and is in ASCII with ? for other characters. In the dictionary magic is set, and
each number up to the one with the first exception. -/
def PaxSpec (f : Txt → List (T × T) → T → IM B) : Prop := ∀ (W : Txt) (pax : List (T × T)) (enc : T) (i : Info),
  let texts := [textRec W pax "name" "path" (i.name.map some) 100, textRec W pax "linkname" "linkpath" (i.linkname.map some) 100, textRec W pax "uname" "uname" i.uname 32, textRec W pax "gname" "gname" i.gname 32]
  let u := numRec W pax "uid" i.uid 8; let g := numRec W pax "gid" i.gid 8; let z := numRec W pax "size" i.size 12; let m := numRec W pax "mtime" i.mtime 12
  let j := { i with magic := some [117, 115, 116, 97, 114, 0, 48, 48], uid := upTo texts u.1 i.uid, gid := upTo (texts ++ [u.2]) g.1 i.gid, size := upTo (texts ++ [u.2, g.2]) z.1 i.size, mtime := upTo (texts ++ [u.2, g.2, z.2]) m.1 i.mtime }
  f W pax enc i = (match joinRecs (texts ++ [u.2, g.2, z.2, m.2]) with
    | .error e => .error e
    | .ok more => (if pax ++ more = [] then .ok [] else createPaxGeneric W (pax ++ more) (cs "x") enc) >>= fun b => (createHeader W j 0 (cs "ascii") (cs "replace")).map (b ++ ·), j)
theorem dget_has (pax : List (T × T)) (k : T) : (dget pax k).isSome = true ↔ HasKey pax k := by
  unfold dget HasKey; rw [Option.isSome_map, List.find?_isSome]
  exact ⟨fun ⟨q, h, e⟩ => ⟨q.2, by have := of_decide_eq_true e; rw [← this]; exact h⟩, fun ⟨v, h⟩ => ⟨_, h, by simp⟩⟩
theorem dset_new {pax : List (T × T)} {k v : T} (h : ¬HasKey pax k) : dset pax k v = pax ++ [(k, v)] := by
  unfold dset; rw [if_neg]; intro hc; rw [List.any_eq_true] at hc; obtain ⟨q, hq, e⟩ := hc
  exact h ⟨q.2, by have := of_decide_eq_true e; rw [← this]; exact hq⟩
/-- The keys of the records so far are not that of the field. -/
def Other (more : List (T × T)) (k : T) : Prop := ∀ q ∈ more, q.1 ≠ k
theorem has_app {pax more : List (T × T)} {k : T} (h : Other more k) : HasKey (pax ++ more) k ↔ HasKey pax k :=
  ⟨fun ⟨v, hv⟩ => ⟨v, (List.mem_append.1 hv).resolve_right fun h' => h _ h' rfl⟩, fun ⟨v, hv⟩ => ⟨v, List.mem_append_left _ hv⟩⟩
theorem text_eq (W : Txt) (pax more : List (T × T)) (name key : String) (v : Option (Option T)) (n : Nat) (h : Other more (cs key)) :
    paxText W name v (cs key) n (pax ++ more) = (textRec W pax name key v n).map (pax ++ more ++ ·) := by
  unfold paxText textRec; by_cases c : HasKey pax (cs key)
  · rw [if_pos ((dget_has _ _).2 ((has_app h).2 c)), if_pos c]; simp [Except.map]
  · have c' : ¬HasKey (pax ++ more) (cs key) := fun h' => c ((has_app h).1 h')
    rw [if_neg (fun h' => c' ((dget_has _ _).1 h')), if_neg c]
    rcases v with _ | _ | s
    · rfl
    · rfl
    · simp only [asciiT, strictT, isUEE, beq_iff_eq]
      cases W.enc (cs "ascii") (cs "strict") s with
      | ok b => dsimp only; by_cases l : n < s.length
                · rw [if_pos l, if_pos l, dset_new c']; rfl
                · rw [if_neg l, if_neg l]; simp [Except.map]
      | error e => dsimp only; split
                   · rw [dset_new c']; rfl
                   · rfl
theorem has_isNone {pax more : List (T × T)} {k : T} (h : Other more k) : ((dget (pax ++ more) k).isSome = false) ↔ ¬HasKey pax k := by
  rw [← has_app h, ← dget_has]; simp
theorem num_step (W : Txt) (pax more : List (T × T)) (key : String) (get : Info → Option Num) (put : Info → Num → Info) (d : Nat) (i : Info) (h : Other more (cs key)) {β : Type} (k : List (T × T) → IM β)
    (hp : ∀ x, get i = some x → put i x = i) :
    (paxNum W key get put d (pax ++ more) >>= k) i = (let r := numRec W pax key (get i) d; let j := match r.1 with | some x => put i x | none => i
      match r.2 with | .ok a => k (pax ++ (more ++ a)) j | .error e => (.error e, j)) := by
  have E : paxNum W key get put d (pax ++ more) i = (let r := numRec W pax key (get i) d; (r.2.map (pax ++ more ++ ·), match r.1 with | some x => put i x | none => i)) := by
    have rc : ∀ (x : Num) (j : Info), (if (dget (pax ++ more) (cs key)).isSome = false then (do return dset (pax ++ more) (cs key) (← lift (W.str x)) : IM (List (T × T))) else pure (pax ++ more)) j = ((if HasKey pax (cs key) then Except.ok [] else (W.str x).map fun s => [(cs key, s)]).map (pax ++ more ++ ·), j) := by
      intro x j; by_cases c : HasKey pax (cs key)
      · rw [if_neg (fun h' => (has_isNone h).1 h' c), if_pos c, s_pure]; simp [Except.map]
      · rw [if_pos ((has_isNone h).2 c), if_neg c]
        rw [s_lift]; cases W.str x with
        | error e => rfl
        | ok s => dsimp only [Except.map]; rw [s_pure, dset_new (fun h' => c ((has_app h).1 h'))]
    unfold paxNum numRec; rw [s_get]; dsimp only
    rcases hg : get i with _ | ⟨n | x | _⟩
    · rfl
    · dsimp only; rw [s_pure']
      by_cases c : 0 ≤ n ∧ n < 8 ^ (d - 1)
      · simp [c, s_pure', Except.map, hp _ hg, s_pure]
      · have := rc (.int n) (put i (.int 0))
        simp only [c, not_false_eq_true, decide_true, decide_false, if_true, if_false, Bool.true_or, true_and, Bool.false_eq_true, s_set]; exact this
    · dsimp only; rw [s_lift]; cases W.round x with
      | error e => dsimp only; rw [hp _ hg]; rfl
      | ok n =>
        have := rc (.float x) (put i (.int (if 0 ≤ n ∧ n < 8 ^ (d - 1) then n else 0)))
        by_cases c : 0 ≤ n ∧ n < 8 ^ (d - 1) <;>
          (simp only [c, not_false_eq_true, not_true_eq_false, decide_true, decide_false, if_true, if_false, Bool.or_true, true_and, and_self, Bool.false_eq_true, s_set] at this ⊢; exact this)
    · dsimp only; rw [hp _ hg]; rfl
  have B : ∀ (m : IM (List (T × T))) (r : Py (List (T × T))) (j : Info), m i = (r, j) → (m >>= k) i = match r with | .ok a => k a j | .error e => (.error e, j) := by
    intro m r j h; cases r <;> simp only [bind, h]
  rw [B _ _ _ E]; dsimp only; cases (numRec W pax key (get i) d).2 <;> simp [Except.map]
theorem textRec_other {W : Txt} {pax : List (T × T)} {name key : String} {v : Option (Option T)} {n : Nat} {a : List (T × T)} (h : textRec W pax name key v n = .ok a) {k : T} (hk : cs key ≠ k) : Other a k := by
  intro q hq; unfold textRec at h; split at h
  · cases h; cases hq
  · split at h
    · cases h
    · cases h
    · split at h
      · split at h <;> cases h <;> simp at hq; rw [hq]; exact hk
      · split at h <;> cases h; simp at hq; rw [hq]; exact hk
theorem numRec_other {W : Txt} {pax : List (T × T)} {key : String} {v : Option Num} {n : Nat} {a : List (T × T)} (h : (numRec W pax key v n).2 = .ok a) {k : T} (hk : cs key ≠ k) : Other a k := by
  have rc : ∀ x : Num, (if HasKey pax (cs key) then Except.ok [] else (W.str x).map fun s => [(cs key, s)]) = .ok a → Other a k := by
    intro x h q hq; split at h
    · cases h; cases hq
    · cases e : W.str x with
      | error y => rw [e] at h; cases h
      | ok s => rw [e] at h; cases h; simp at hq; rw [hq]; exact hk
  unfold numRec at h; dsimp only at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h; intro q hq; cases hq
    · exact rc _ h
  · split at h
    · cases h
    · exact rc _ h
theorem other_app {a b : List (T × T)} {k : T} (h : Other a k) (h' : Other b k) : Other (a ++ b) k := fun q hq => (List.mem_append.1 hq).elim (h q) (h' q)
theorem text_step (W : Txt) (pax more : List (T × T)) (name key : String) (v : Option (Option T)) (n : Nat) (h : Other more (cs key)) {β : Type} (k : List (T × T) → IM β) (i : Info) :
    (lift (paxText W name v (cs key) n (pax ++ more)) >>= k) i = match textRec W pax name key v n with | .ok a => k (pax ++ (more ++ a)) i | .error e => (.error e, i) := by
  rw [text_eq W pax more name key v n h, s_lift]; cases textRec W pax name key v n <;> simp [Except.map]
theorem numRec_none {W : Txt} {pax : List (T × T)} {key : String} {v : Option Num} {n : Nat} (h : (numRec W pax key v n).1 = none) : v = none := by
  rcases v with _ | ⟨x | x | _⟩
  · rfl
  · unfold numRec at h; dsimp only at h; split at h <;> cases h
  · unfold numRec at h; dsimp only at h; split at h <;> cases h
  · cases h
theorem put_eq {W : Txt} {pax : List (T × T)} {key : String} {v : Option Num} {n : Nat} {f : Option Num → Info} {s : Info} (h : f v = s) : (match (numRec W pax key v n).1 with | some x => f (some x) | none => s) = f (numRec W pax key v n).1 := by
  cases e : (numRec W pax key v n).1 with
  | some x => rfl
  | none => dsimp only; rw [← h, numRec_none e]
theorem pax_spec : PaxSpec createPax := by
  intro W pax enc i; dsimp only
  have t1 := text_step W pax [] "name" "path" (i.name.map some) 100 (by simp [Other]) (β := B)
  simp only [List.append_nil, List.nil_append] at t1
  unfold createPax; rw [s_set, s_get]; dsimp only; rw [t1]
  cases r1 : textRec W pax "name" "path" (i.name.map some) 100 with | error e => simp [joinRecs, upTo, posixMagic] | ok a1 => ?_
  dsimp only
  rw [text_step W pax a1 "linkname" "linkpath" _ _ (textRec_other r1 (by decide))]
  cases r2 : textRec W pax "linkname" "linkpath" (i.linkname.map some) 100 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a2 => ?_
  dsimp only
  rw [text_step W pax (a1 ++ a2) "uname" "uname" _ _ (other_app (textRec_other r1 (by decide)) (textRec_other r2 (by decide)))]
  cases r3 : textRec W pax "uname" "uname" i.uname 32 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a3 => ?_
  dsimp only
  rw [text_step W pax (a1 ++ a2 ++ a3) "gname" "gname" _ _ (other_app (other_app (textRec_other r1 (by decide)) (textRec_other r2 (by decide))) (textRec_other r3 (by decide)))]
  cases r4 : textRec W pax "gname" "gname" i.gname 32 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a4 => ?_
  dsimp only
  have o4 : ∀ k, cs "path" ≠ k → cs "linkpath" ≠ k → cs "uname" ≠ k → cs "gname" ≠ k → Other (a1 ++ a2 ++ a3 ++ a4) k := fun k h1 h2 h3 h4 => other_app (other_app (other_app (textRec_other r1 h1) (textRec_other r2 h2)) (textRec_other r3 h3)) (textRec_other r4 h4)
  rw [num_step W pax (a1 ++ a2 ++ a3 ++ a4) "uid" (·.uid) (fun i v => { i with uid := some v }) 8 _ (o4 _ (by decide) (by decide) (by decide) (by decide)) _ (by rintro x h; dsimp only at h ⊢; rw [← h])]
  dsimp only
  rw [put_eq (f := fun v => { i with magic := some posixMagic, uid := v }) rfl]
  cases r5 : (numRec W pax "uid" i.uid 8).2 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a5 => ?_
  dsimp only
  rw [num_step W pax (a1 ++ a2 ++ a3 ++ a4 ++ a5) "gid" (·.gid) (fun i v => { i with gid := some v }) 8 _ (other_app (o4 _ (by decide) (by decide) (by decide) (by decide)) (numRec_other r5 (by decide))) _ (by rintro x h; dsimp only at h ⊢; rw [← h])]
  dsimp only
  rw [put_eq (f := fun v => { i with magic := some posixMagic, uid := (numRec W pax "uid" i.uid 8).1, gid := v }) rfl]
  cases r6 : (numRec W pax "gid" i.gid 8).2 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a6 => ?_
  dsimp only
  rw [num_step W pax (a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6) "size" (·.size) (fun i v => { i with size := some v }) 12 _ (other_app (other_app (o4 _ (by decide) (by decide) (by decide) (by decide)) (numRec_other r5 (by decide))) (numRec_other r6 (by decide))) _ (by rintro x h; dsimp only at h ⊢; rw [← h])]
  dsimp only
  rw [put_eq (f := fun v => { i with magic := some posixMagic, uid := (numRec W pax "uid" i.uid 8).1, gid := (numRec W pax "gid" i.gid 8).1, size := v }) rfl]
  cases r7 : (numRec W pax "size" i.size 12).2 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a7 => ?_
  dsimp only
  rw [num_step W pax (a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7) "mtime" (·.mtime) (fun i v => { i with mtime := some v }) 12 _ (other_app (other_app (other_app (o4 _ (by decide) (by decide) (by decide) (by decide)) (numRec_other r5 (by decide))) (numRec_other r6 (by decide))) (numRec_other r7 (by decide))) _ (by rintro x h; dsimp only at h ⊢; rw [← h])]
  dsimp only
  rw [put_eq (f := fun v => { i with magic := some posixMagic, uid := (numRec W pax "uid" i.uid 8).1, gid := (numRec W pax "gid" i.gid 8).1, size := (numRec W pax "size" i.size 12).1, mtime := v }) rfl]
  cases r8 : (numRec W pax "mtime" i.mtime 12).2 with | error e => simp [joinRecs, upTo, posixMagic, Except.map] | ok a8 => ?_
  dsimp only
  have ne : pax ++ (a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8) = pax ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ [])))))))) := by simp only [List.append_assoc, List.append_nil]
  rw [ne]
  simp only [joinRecs, Except.map, upTo, List.cons_append, List.nil_append]
  generalize pax ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ [])))))))) = all
  by_cases c : all = []
  · rw [if_neg (not_not_intro c), if_pos c, s_pure', s_get, s_lift]
    rw [show asciiT = cs "ascii" from rfl, show replaceT = cs "replace" from rfl, show posixMagic = [117, 115, 116, 97, 114, 0, 48, 48] from rfl]
    simp only [bind, Except.bind]; generalize createHeader W _ 0 (cs "ascii") (cs "replace") = o; cases o <;> rfl
  · rw [if_pos c, if_neg c, s_lift, show ([120] : B) = cs "x" from rfl]
    cases createPaxGeneric W all (cs "x") enc with
    | error e => rfl
    | ok b =>
      dsimp only; rw [s_get, s_lift]
      rw [show asciiT = cs "ascii" from rfl, show replaceT = cs "replace" from rfl, show posixMagic = [117, 115, 116, 97, 114, 0, 48, 48] from rfl]
      simp only [bind, Except.bind]; generalize createHeader W _ 0 (cs "ascii") (cs "replace") = o; cases o <;> rfl

/-! ### `tobuf` -/

/-- With None in mode, uid, gid, mtime, uname or gname the first of these is a ValueError with its name, whatever the format is. Then 0, 1 and 2 are the three formats; pax gets `encoding`, but not `errors`; any other format is a ValueError. The member is not changed: only the dictionary of get_info is. -/
def TobufSpec {F : Type} (f : Txt → TI F → Int → T → T → Py B) : Prop := ∀ (W : Txt) (t : TI F) (fmt : Int) (e r : T),
  let bad := fun s : String => f W t fmt e r = .error (.valueError s)
  if t.mode = none then bad "mode may not be None" else if t.uid = none then bad "uid may not be None" else if t.gid = none then bad "gid may not be None" else if t.mtime = .none then bad "mtime may not be None" else if t.uname = none then bad "uname may not be None" else if t.gname = none then bad "gname may not be None" else
    (fmt = 0 → f W t fmt e r = (createUstar W e r (getInfo t)).1) ∧ (fmt = 1 → f W t fmt e r = (createGnu W e r (getInfo t)).1) ∧ (fmt = 2 → f W t fmt e r = (createPax W t.pax e (getInfo t)).1) ∧ (fmt ≠ 0 → fmt ≠ 1 → fmt ≠ 2 → bad "invalid format")
theorem tobuf_spec {F : Type} : TobufSpec (F := F) tobuf := by
  intro W t fmt e r; dsimp only
  have n1 : ∀ o : Option Int, numOf o = .none ↔ o = none := fun o => by cases o <;> simp [numOf]
  have fn : firstNone (getInfo t) = if t.mode = none then some "mode" else if t.uid = none then some "uid" else if t.gid = none then some "gid" else if t.mtime = .none then some "mtime" else if t.uname = none then some "uname" else if t.gname = none then some "gname" else none := by
    rw [getInfo_spec]; unfold firstNone; dsimp only
    have so : ∀ {α : Type} (a b : α), (some a = some b) = (a = b) := fun a b => by simp
    have m1 : (t.mode.map (· % 4096) = none) = (t.mode = none) := by cases t.mode <;> simp
    have u1 : (numOf t.uid = .none) = (t.uid = none) := propext (n1 _)
    have g1 : (numOf t.gid = .none) = (t.gid = none) := propext (n1 _)
    rw [ite_congr ((so _ _).trans m1) (fun _ => rfl) (fun _ => ite_congr ((so _ _).trans u1) (fun _ => rfl) (fun _ => ite_congr ((so _ _).trans g1) (fun _ => rfl) (fun _ => ite_congr (so _ _) (fun _ => rfl) (fun _ => ite_congr (so _ _) (fun _ => rfl) (fun _ => ite_congr (so _ _) (fun _ => rfl) (fun _ => rfl))))))]
  unfold tobuf; dsimp only; rw [fn]
  by_cases b0 : t.mode = none
  · rw [if_pos b0, if_pos b0]; rfl
  rw [if_neg b0, if_neg b0]
  by_cases b1 : t.uid = none
  · rw [if_pos b1, if_pos b1]; rfl
  rw [if_neg b1, if_neg b1]
  by_cases b2 : t.gid = none
  · rw [if_pos b2, if_pos b2]; rfl
  rw [if_neg b2, if_neg b2]
  by_cases b3 : t.mtime = .none
  · rw [if_pos b3, if_pos b3]; rfl
  rw [if_neg b3, if_neg b3]
  by_cases b4 : t.uname = none
  · rw [if_pos b4, if_pos b4]; rfl
  rw [if_neg b4, if_neg b4]
  by_cases b5 : t.gname = none
  · rw [if_pos b5, if_pos b5]; rfl
  rw [if_neg b5, if_neg b5]
  refine ⟨fun h => by subst h; rfl, fun h => by subst h; rfl, fun h => by subst h; rfl, fun h0 h1 h2 => by dsimp only; rw [if_neg h0, if_neg h1, if_neg h2]; rfl⟩
/-- A block is read with the look at old directories. -/
def FrombufIs {F : Type} (f : Txt → B → T → T → Py (TI F)) : Prop := ∀ W b e r, f W b e r = frombuf' W b e r true
theorem frombuf_is {F : Type} : FrombufIs (F := F) frombuf := fun _ _ _ _ => rfl

/-! ### Values of pax records -/

/-- The value in `encoding`, strict; if that is a UnicodeDecodeError, in the other encoding with the other handler; any other exception goes on. -/
def DecodeSpec (f : Txt → B → T → T → T → Py T) : Prop := ∀ (W : Txt) (v : B) (enc fb er : T), (∀ t, W.dec enc (cs "strict") v = .ok t → f W v enc fb er = .ok t) ∧
  ∀ x, W.dec enc (cs "strict") v = .error x → f W v enc fb er = if x.className = "UnicodeDecodeError" then W.dec fb er v else .error x
theorem decode_spec : DecodeSpec decodePax := by
  intro W v enc fb er; refine ⟨fun t h => ?_, fun x h => ?_⟩ <;> (unfold decodePax; rw [show strictT = cs "strict" from rfl, h])
  simp only [isUDE, beq_iff_eq]

section
variable {F : Type}
/-- A ValueError is `d`; other exceptions go on. -/
def orElse {α : Type} (x : Py α) (d : α) : Py α := match x with | .error e => if e.className = "ValueError" then .ok d else .error e | x => x
/-- The keys that count, and the change that each makes: the name for path is without `/` at its end, that for GNU.sparse.name is as it is; a number that int or float refuses with a ValueError is 0, but for the two sizes of GNU this is the exception. -/
def table (W : Txt) (v : T) : List (String × Py (TI F → TI F)) :=
  [("path", .ok fun t => { t with name := (v.reverse.dropWhile (· = 47)).reverse }), ("GNU.sparse.name", .ok fun t => { t with name := v }), ("linkpath", .ok fun t => { t with linkname := v }), ("uname", .ok fun t => { t with uname := some v }), ("gname", .ok fun t => { t with gname := some v }),
   ("GNU.sparse.size", (W.int v).map fun n t => { t with size := n }), ("GNU.sparse.realsize", (W.int v).map fun n t => { t with size := n }), ("size", (orElse (W.int v) 0).map fun n t => { t with size := n }), ("uid", (orElse (W.int v) 0).map fun n t => { t with uid := some n }), ("gid", (orElse (W.int v) 0).map fun n t => { t with gid := some n }),
   ("mtime", (orElse ((W.float v).map Num.float) (.int 0)).map fun n t => { t with mtime := n })]
/-- The change of one record; no change for a key that is not in the table -/
def change (W : Txt) (k v : T) : Py (TI F → TI F) := match (table W v).find? fun q => decide (k = cs q.1) with | some q => q.2 | none => .ok id
/-- One change after another in the order of the dictionary; then pax_headers is the dictionary. With an exception the changes before it stay, and pax_headers is the old one. -/
def ApplySpec (f : Txt → List (T × T) → M (TI F) Unit) : Prop := ∀ (W : Txt) (t : TI F),
  let upto := fun (l : List (T × T)) (fs : List (TI F → TI F)) => l.map (fun q => change W q.1 q.2) = fs.map Except.ok
  (∀ pax fs, upto pax fs → f W pax t = (.ok (), { fs.foldl (fun t g => g t) t with pax := pax })) ∧
  ∀ l fs k v r x, upto l fs → change (F := F) W k v = .error x → f W (l ++ (k, v) :: r) t = (.error x, fs.foldl (fun t g => g t) t)
theorem rstrip_47 (n : T) : rstrip [47] n = (n.reverse.dropWhile (· = 47)).reverse := by unfold rstrip; congr 2; funext c; simp [List.contains_iff_mem, List.elem_eq_mem]
theorem k1 : cs "GNU.sparse.name" = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 110, 97, 109, 101] := by decide
theorem k2 : cs "GNU.sparse.size" = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 115, 105, 122, 101] := by decide
theorem k3 : cs "GNU.sparse.realsize" = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 114, 101, 97, 108, 115, 105, 122, 101] := by decide
theorem k4 : cs "path" = [112, 97, 116, 104] := by decide
theorem k5 : cs "linkpath" = [108, 105, 110, 107, 112, 97, 116, 104] := by decide
theorem k6 : cs "uname" = [117, 110, 97, 109, 101] := by decide
theorem k7 : cs "gname" = [103, 110, 97, 109, 101] := by decide
theorem k8 : cs "size" = [115, 105, 122, 101] := by decide
theorem k9 : cs "uid" = [117, 105, 100] := by decide
theorem k10 : cs "gid" = [103, 105, 100] := by decide
theorem k11 : cs "mtime" = [109, 116, 105, 109, 101] := by decide
theorem one_eq (W : Txt) (t : TI F) (k v : T) : applyOne W t k v = (change W k v).map (· t) := by
  have oi : ∀ x : Py Int, applyOne.orInt x = orElse x 0 := fun x => by cases x <;> rfl
  have oz : ∀ x : Py Num, orZero x = orElse x (.int 0) := fun x => by cases x <;> rfl
  unfold applyOne change table; simp only [oi, oz, rstrip_47, List.find?_cons, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11]
  by_cases h1 : k = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 110, 97, 109, 101]
  · subst h1; rfl
  by_cases h2 : k = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 115, 105, 122, 101]
  · subst h2; show (W.int v).map _ = ((W.int v).map _).map _; cases W.int v <;> rfl
  by_cases h3 : k = [71, 78, 85, 46, 115, 112, 97, 114, 115, 101, 46, 114, 101, 97, 108, 115, 105, 122, 101]
  · subst h3; show (W.int v).map _ = ((W.int v).map _).map _; cases W.int v <;> rfl
  by_cases h4 : k = [112, 97, 116, 104]
  · subst h4; rfl
  by_cases h5 : k = [108, 105, 110, 107, 112, 97, 116, 104]
  · subst h5; rfl
  by_cases h6 : k = [117, 110, 97, 109, 101]
  · subst h6; rfl
  by_cases h7 : k = [103, 110, 97, 109, 101]
  · subst h7; rfl
  by_cases h8 : k = [115, 105, 122, 101]
  · subst h8; show (orElse (W.int v) 0).map _ = ((orElse (W.int v) 0).map _).map _; cases orElse (W.int v) 0 <;> rfl
  by_cases h9 : k = [117, 105, 100]
  · subst h9; show (orElse (W.int v) 0).map _ = ((orElse (W.int v) 0).map _).map _; cases orElse (W.int v) 0 <;> rfl
  by_cases h10 : k = [103, 105, 100]
  · subst h10; show (orElse (W.int v) 0).map _ = ((orElse (W.int v) 0).map _).map _; cases orElse (W.int v) 0 <;> rfl
  by_cases h11 : k = [109, 116, 105, 109, 101]
  · subst h11; show (orElse _ _).map _ = ((orElse ((W.float v).map Num.float) (.int 0)).map _).map _; cases orElse ((W.float v).map Num.float) (.int 0) <;> rfl
  · rw [if_neg h1, if_neg (by simp [h2, h3]), if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, decide_false]; rfl
theorem go_ok (W : Txt) : ∀ (l r : List (T × T)) (fs : List (TI F → TI F)) (t : TI F), l.map (fun q => change W q.1 q.2) = fs.map Except.ok → applyPax.go W (l ++ r) t = applyPax.go W r (fs.foldl (fun t g => g t) t)
  | [], r, fs, t, h => by cases fs with | nil => rfl | cons f fs => cases h
  | q :: l, r, fs, t, h => by
    cases fs with
    | nil => cases h
    | cons f fs =>
      simp only [List.map_cons, List.cons.injEq] at h
      have e := one_eq W t q.1 q.2; rw [h.1] at e
      show applyPax.go W ((q.1, q.2) :: (l ++ r)) t = _
      conv => lhs; unfold applyPax.go; simp only [bind, e, Except.map]
      exact go_ok W l r fs (f t) h.2
theorem apply_spec : ApplySpec (F := F) applyPax := by
  intro W t; dsimp only
  refine ⟨fun pax fs h => ?_, fun l fs k v r x h hx => ?_⟩
  · have := go_ok W pax [] fs t h; rw [List.append_nil] at this
    unfold applyPax; simp only [bind, this]; rfl
  · have := go_ok W l ((k, v) :: r) fs t h
    unfold applyPax; simp only [bind, this]
    unfold applyPax.go; simp only [bind, one_eq, hx, Except.map]
end
end PyLean.TextLibs.Ta
