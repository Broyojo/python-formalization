import PyLean.Pickle.CW.SaveObj
import PyLean.Pickle.CW.Dump

/-! Wrong functions that the laws of the C pickler's `save_*` functions refuse. Most are the mirror with one call taken out or changed. -/

namespace PyLean.Pickle.CW
open PyLean

/-- How often an iterator was asked, and what was called -/
abbrev S := Nat × List Nat
def lg (n : Nat) : Step S := fun w s => (.ok (), w, (s.1, s.2 ++ [n]))
def lgP {α : Type} (n : Nat) (a : Except Exc α) : Pub → S → Except Exc α × Pub × S := fun p s => (a, p, (s.1, s.2 ++ [n]))
def drp {ω : Type} : Step ω := fun w s => (.ok (), w, s)
/-- 99 cannot be saved, and the repr of 89 raises. An exception with a note is another one, with the text of the note. -/
def EV (xs : List Nat) (ps : List (Option (Nat × Nat))) : Env S where
  save x := if x = 99 then fail (.user 1) else lg x
  savePers x := lg (3000 + x)
  memoPut o := lg (1000 + o)
  memoGet o := lg (2000 + o)
  seen _ o := decide (o = 7)
  fastIn o := if o = 98 then fail (.user 2) else lg 6000
  fastOut o := if o = 97 then fail (.user 3) else lg 7000
  deeper := lg 5000
  reduce _ r := lg (match r with | .empty _ => 8000 | .encode d => 8100 + d.length | .ofBytes _ d => 8200 + d.length | .ofList _ l => 8300 + l.length | .typeOf x => 8400 + x)
  writeB h _ _ := lg (h.foldl (fun n b => 256 * n + b.toNat) 0)
  note e t := match e with | .user n => .py (.named (toString n) t) | e => e
  fullName o := "m.C" ++ toString o
  repr k := lgP 4600 (if k = 89 then .error (.user 9) else .ok (toString k))
  list _ _ := xs
  dict _ _ := ps
  set _ _ := xs.map some
  tuple _ := xs
  bytes _ _ := xs.map Nat.toUInt8
  iter o := lgP 4000 (if o = 96 then .error (.user 4) else .ok 5)
  next _ p s := (.ok xs[s.1]?, p, (s.1 + 1, s.2))
  nextPair _ p s := (.ok ps[s.1]?, p, (s.1 + 1, s.2))
  items o := lgP 4100 (if o = 96 then .error (.user 4) else .ok 6)
  toList o := lgP 4200 (if o = 96 then .error (.user 4) else .ok xs)
  view o _ := if o = 95 then .error (.user 5) else .ok ⟨o ≠ 94, o ≠ 93⟩
  callCb _ o := lgP 4300 (if o = 92 then .error (.user 6) else .ok 1)
  truth _ p s := (if xs = [] then .error (.user 8) else .ok false, p, s)
  pid _ o := lgP 4400 (if o = 91 then .error (.user 7) else if o = 90 then .ok none else .ok (some 11))
  str _ := lgP 4500 (.ok xs)
  typeName _ := "T"
  addr _ := "0x1"
def w1 (p : Nat) (b f : Int) : W := { newPickler with proto := p, write := some 7, pub := { newPickler.pub with bin := b, fast := f } }
def s0 : S := (0, [])
def ob {α : Type} (r : Except Exc α × W × S) : Except Exc α × Option Bytes × S := (r.1, r.2.1.out, r.2.2)
def soft {ω : Type} (f : Step ω) : Step ω := fun w s => (.ok (), (f w s).2)
def recode {ω : Type} (a b : UInt8) (r : R ω) : R ω := (r.1, { r.2.1 with out := r.2.1.out.map fun l => l.map fun x => if x = a then b else x }, r.2.2)
/-- No note -/
def noNote {ω : Type} (E : Env ω) : Env ω := { E with note := fun e _ => e }
/-- The text of a note with other words -/
def reword {ω : Type} (E : Env ω) : Env ω := { E with note := fun e t => E.note e (String.ofList ("while".toList ++ t.toList.drop 4)) }
/-- Every container has the same name in the note. -/
def noName {ω : Type} (E : Env ω) : Env ω := { E with fullName := fun _ => "object" }
/-- A repr that raises is replaced by a text. -/
def safeRepr {ω : Type} (q : Nat → Q ω String) : Nat → Q ω String := fun k p s => match q k p s with | (.error _, r) => (.ok "<unrepresentable>", r) | r => r
/-- No `memo_put` -/
def noPut {ω : Type} (E : Env ω) : Env ω := { E with memoPut := fun _ => drp }
/-- An exception of a part is swallowed. -/
def quiet {ω : Type} (E : Env ω) : Env ω := { E with save := fun x => soft (E.save x) }
/-- A change of the size is not noticed. -/
def noSize {ω : Type} (r : R ω) : R ω := match r with | (.error (.py (.named "RuntimeError" _)), r) => (.ok (), r) | r => r
/-- Only a smaller size is noticed: `b` is the size at the end, `a` the first one. -/
def grown {ω : Type} (a b : Nat) (r : R ω) : R ω := if a < b then noSize r else r

/-! ### Fast mode -/
/-- 51 levels -/
def wFe1 : FastIn := fun E o w => if w.nest = 49 then (.ok (), { w with nest := 50 }) else fastEnter E o w
def wFe2 : FastIn := fun E o w => let r := fastEnter E o w; (r.1, { r.2 with nest := w.nest + 1 })
def wFe3 : FastIn := fun E o w => fastEnter { E with addr := fun _ => "" } o w
def wFe4 : FastIn := fun E o w => fastEnter E o { w with fastMemo := [] }
def wn (n : Int) (l : List Nat) : W := { w1 4 1 1 with nest := n, fastMemo := l }
theorem wFe1_no : ¬FastEnterLaw @wFe1 := fun h => absurd (congrArg (·.2.fastMemo) ((h S (EV [] []) 1 (wn 49 [])).2.1 (by decide) (by decide))) (by decide +kernel)
theorem wFe2_no : ¬FastEnterLaw @wFe2 := fun h => absurd (congrArg (·.2.nest) ((h S (EV [] []) 1 (wn 49 [1])).2.2 (by decide) (by decide))) (by decide +kernel)
theorem wFe3_no : ¬FastEnterLaw @wFe3 := fun h => absurd (congrArg (·.1) ((h S (EV [] []) 1 (wn 49 [1])).2.2 (by decide) (by decide))) (by decide +kernel)
theorem wFe4_no : ¬FastEnterLaw @wFe4 := fun h => absurd (congrArg (·.1) ((h S (EV [] []) 1 (wn 49 [1])).2.2 (by decide) (by decide))) (by decide +kernel)
def wFv1 : Nat → W → Except Exc Unit × W := fun o w => let r := fastLeave o w; (r.1, { r.2 with fastMemo := w.fastMemo })
def wFv2 : Nat → W → Except Exc Unit × W := fun o w => (.ok (), (fastLeave o w).2)
def wFv3 : Nat → W → Except Exc Unit × W := fun o w => let r := fastLeave o w; (r.1, { r.2 with nest := w.nest })
theorem wFv1_no : ¬FastLeaveLaw wFv1 := fun h => absurd (congrArg (·.2.fastMemo) ((h 1 (wn 50 [1])).2.1 (by decide) (by decide))) (by decide +kernel)
theorem wFv2_no : ¬FastLeaveLaw wFv2 := fun h => absurd (congrArg (·.1) ((h 1 (wn 50 [])).2.2 (by decide) (by decide))) (by decide +kernel)
theorem wFv3_no : ¬FastLeaveLaw wFv3 := fun h => absurd (congrArg (·.2.nest) ((h 1 (wn 4 [])).1 (by decide))) (by decide +kernel)

/-! ### Atoms and buffers -/
def wSf1 : SaveFloat := fun _ b => put (0x47 :: leBytes b 8)
/-- The protocol decides. -/
def wSf2 : SaveFloat := fun r b w s => let z := saveFloat r b { w with pub := { w.pub with bin := w.proto } } s; (z.1, { z.2.1 with pub := w.pub }, z.2.2)
def wSf3 : SaveFloat := fun r b w s => if w.pub.bin ≠ 0 then saveFloat r b w s else seq [put [0x46], put (r b).toUTF8.toList] w s
theorem adds0 {w u : W} {d : Bytes} (h : Adds w d u) (hf : w.framing = false) (ho : w.out = some []) : u.out = some d := by rw [(h [] ho).2 (.inl hf)]; rfl
theorem wSf1_no : ¬SaveFloatLaw @wSf1 := fun h => absurd (adds0 ((h S (fun _ => "1.0") 1 (w1 4 1 0) s0).2.2.1 (by decide)) rfl rfl) (by decide +kernel)
theorem wSf2_no : ¬SaveFloatLaw @wSf2 := fun h => absurd (adds0 ((h S (fun _ => "1.0") 1 (w1 4 0 0) s0).2.2.2 (by decide)) rfl rfl) (by decide +kernel)
theorem wSf3_no : ¬SaveFloatLaw @wSf3 := fun h => absurd (adds0 ((h S (fun _ => "1.0") 1 (w1 4 0 0) s0).2.2.2 (by decide)) rfl rfl) (by decide +kernel)
def lift {ω : Type} (p : Nat → Nat) (f : Step ω) : Step ω := fun w s => let r := f { w with proto := p w.proto } s; (r.1, { r.2.1 with proto := w.proto }, r.2.2)
def wSb1 : SV := fun E => saveBytes (noPut E)
/-- One protocol later -/
def wSb2 : SV := fun E o => lift (· - 1) (saveBytes E o)
/-- SHORT_BINBYTES only below 255 -/
def wSb3 : SV := fun E o w s => if (E.bytes o s).length = 255 ∧ 3 ≤ w.proto then seq [E.writeB (0x42 :: leBytes 255 4) (E.bytes o s) o, E.memoPut o] w s else saveBytes E o w s
def wSb4 : SV := fun E o w s => if w.proto < 3 then E.reduce o (.encode (E.bytes o s)) w s else saveBytes E o w s
theorem wSb1_no : ¬SaveBytesLaw @wSb1 := fun h => absurd (congrArg ob (((h S (EV [1] []) 1 (w1 4 1 0) s0).2 (by decide)).1 (by decide))) (by decide +kernel)
theorem wSb2_no : ¬SaveBytesLaw @wSb2 := fun h => absurd (congrArg ob (((h S (EV [1] []) 1 (w1 3 1 0) s0).2 (by decide)).1 (by decide))) (by decide +kernel)
theorem wSb3_no : ¬SaveBytesLaw @wSb3 := fun h => absurd (congrArg ob (((h S (EV (List.replicate 255 1) []) 1 (w1 3 1 0) s0).2 (by decide)).1 (by decide +kernel))) (by decide +kernel)
theorem wSb4_no : ¬SaveBytesLaw @wSb4 := fun h => absurd (congrArg ob (((h S (EV [] []) 1 (w1 2 1 0) s0).1 (by decide)).1 (by decide))) (by decide +kernel)
def wBa1 : SV := fun E => saveByteArray (noPut E)
def wBa2 : SV := fun E o => lift (· + 1) (saveByteArray E o)
def wBa3 : SV := fun E o w s => if w.proto < 5 then saveByteArray E o w s else seq [E.writeB (0x96 :: leBytes (E.bytes o s).length 4) (E.bytes o s) o, E.memoPut o] w s
theorem wBa1_no : ¬SaveByteArrayLaw @wBa1 := fun h => absurd (congrArg ob ((h S (EV [1] []) 1 (w1 5 1 0) s0).2 (by decide))) (by decide +kernel)
theorem wBa2_no : ¬SaveByteArrayLaw @wBa2 := fun h => absurd (congrArg ob (((h S (EV [1] []) 1 (w1 4 1 0) s0).1 (by decide)).2 (by decide))) (by decide +kernel)
theorem wBa3_no : ¬SaveByteArrayLaw @wBa3 := fun h => absurd (congrArg ob ((h S (EV [1] []) 1 (w1 5 1 0) s0).2 (by decide))) (by decide +kernel)
def wc : W := { w1 5 1 0 with cb := some 3 }
/-- An exception of the callback is taken for no answer. -/
def wBu1 : SV := fun E => saveBuffer { E with callCb := fun c o p s => match E.callCb c o p s with | (.error _, r) => (.ok 0, r) | r => r }
def wBu2 : SV := fun E => saveBuffer { E with view := fun o s => (E.view o s).map fun v => { v with contiguous := true } }
def wBu3 : SV := fun E => saveBuffer { E with view := fun o s => (E.view o s).map fun v => { v with readonly := true } }
def wBu4 : SV := fun E => saveBuffer { E with truth := fun r p s => match E.truth r p s with | (.error _, r) => (.ok true, r) | r => r }
theorem wBu1_no : ¬SaveBufferLaw @wBu1 := fun h => absurd (congrArg ob ((((h S (EV [1] []) 92 wc s0).2 (by decide)).2 _ rfl).2 (by decide) |>.2 _ rfl |>.1 _ _ _ rfl)) (by decide +kernel)
theorem wBu2_no : ¬SaveBufferLaw @wBu2 := fun h => absurd (congrArg ob ((((h S (EV [1] []) 94 wc s0).2 (by decide)).2 _ rfl).1 (by decide))) (by decide +kernel)
theorem wBu3_no : ¬SaveBufferLaw @wBu3 := fun h => absurd (congrArg ob (((((h S (EV [1] []) 93 (w1 5 1 0) s0).2 (by decide)).2 _ rfl).2 (by decide) |>.1 rfl).2 (by decide))) (by decide +kernel)
theorem wBu4_no : ¬SaveBufferLaw @wBu4 := fun h => absurd (congrArg ob ((((h S (EV [] []) 1 wc s0).2 (by decide)).2 _ rfl).2 (by decide) |>.2 _ rfl |>.2 _ _ _ rfl |>.1 _ _ _ rfl)) (by decide +kernel)

/-! ### Tuples -/
def wSt1 : StoreTuple := fun E => storeTuple (noNote E)
def wSt2 : StoreTuple := fun E o i => storeTuple E o (i + 1)
def wSt3 : StoreTuple := fun E => storeTuple (quiet E)
def wSt4 : StoreTuple := fun E => storeTuple (reword E)
def wSt5 : StoreTuple := fun E => storeTuple (noName E)
theorem wSt1_no : ¬StoreTupleLaw @wSt1 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (EV [] []) 1 [1, 99])) (by decide +kernel)
theorem wSt2_no : ¬StoreTupleLaw @wSt2 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (EV [] []) 1 [1, 99])) (by decide +kernel)
theorem wSt3_no : ¬StoreTupleLaw @wSt3 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (EV [] []) 1 [1, 99, 2])) (by decide +kernel)
theorem wSt4_no : ¬StoreTupleLaw @wSt4 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (EV [] []) 1 [1, 99])) (by decide +kernel)
theorem wSt5_no : ¬StoreTupleLaw @wSt5 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (EV [] []) 1 [1, 99])) (by decide +kernel)
def wTu1 : SV := fun E => saveTuple (noNote E)
def wTu2 : SV := fun E => saveTuple (noPut E)
/-- A tuple that holds itself is made twice. -/
def wTu3 : SV := fun E => saveTuple { E with seen := fun _ _ => false }
/-- TUPLE1 to TUPLE3 only from protocol 3 on -/
def wTu4 : SV := fun E o w s => if w.proto = 2 then lift (fun _ => 1) (saveTuple E o) w s else saveTuple E o w s
theorem wTu1_no : ¬SaveTupleLaw @wTu1 := fun h => absurd (congrArg ob (((h S (EV [99] []) 1 (w1 4 1 0) s0).2 (by decide) true (by decide)).1 _ _ _ rfl)) (by decide +kernel)
theorem wTu2_no : ¬SaveTupleLaw @wTu2 := fun h => absurd (congrArg ob ((((h S (EV [1] []) 1 (w1 4 1 0) s0).2 (by decide) true (by decide)).2 _ _ rfl).1 (by decide) 0x85 (by decide) (by decide))) (by decide +kernel)
theorem wTu3_no : ¬SaveTupleLaw @wTu3 := fun h => absurd (congrArg ob ((((h S (EV [1] []) 7 (w1 4 1 0) s0).2 (by decide) true (by decide)).2 _ _ rfl).2 (by decide) |>.1 rfl)) (by decide +kernel)
theorem wTu4_no : ¬SaveTupleLaw @wTu4 := fun h => absurd (congrArg ob ((((h S (EV [1] []) 1 (w1 2 1 0) s0).2 (by decide) true (by decide)).2 _ _ rfl).1 (by decide) 0x85 (by decide) (by decide))) (by decide +kernel)

/-! ### Lists -/
/-- The list (1, 2), the dict {1: 1, 2: 2} and the set {2} have the items `ys` after 2 is saved. -/
def Echange (ys : List Nat) : Env S := { EV [] [] with
  list := fun _ s => if 2 ∈ s.2 then ys else [1, 2]
  dict := fun _ s => if 2 ∈ s.2 then ys.map fun x => some (x, x) else [some (1, 1), some (2, 2)]
  set := fun _ s => if 2 ∈ s.2 then ys.map some else [some 2] }
def wLe1 : SV := fun E => batchListExact (noNote E)
def wLe2 : SV := fun E o w s => recode 0x65 0x75 (batchListExact E o w s)
def wLe3 : SV := fun E o w s => noSize (batchListExact E o w s)
def wLe4 : SV := fun E => batchListExact (quiet E)
/-- Batches of 999 -/
def wLe5 : SV := fun E o w s => if (E.list o s).length = 1000 then seq (plan (fun i x => noted E ("when serializing " ++ E.fullName o ++ " item " ++ toString i) (E.save x)) (some [0x61]) [0x65] 0 ((E.list o s).take 999) ++ [E.save 1, put [0x61]]) w s else batchListExact E o w s
/-- Another number of items is noticed only if there are fewer. -/
def wLe6 : SV := fun E o w s => let r := batchListExact E o w s; grown (E.list o s).length (E.list o r.2.2).length r
def wLe7 : SV := fun E => batchListExact (reword E)
theorem wLe1_no : ¬ListExactLaw @wLe1 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 1 (w1 4 1 0) s0).1 [1, 99] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wLe2_no : ¬ListExactLaw @wLe2 := fun h => absurd (congrArg ob ((h S (EV [1, 2] []) 1 (w1 4 1 0) s0).1 [1, 2] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wLe3_no : ¬ListExactLaw @wLe3 := fun h => by
  have a := (((h S (Echange []) 1 (w1 4 1 0) s0).2 (by decide) 0 0 _ _ .start).2 (.inr (by decide)) 2 2 _ _ (.item (.item .none ⟨rfl, rfl⟩ rfl) ⟨rfl, rfl⟩ rfl)).2 (.inr ⟨by decide, by unfold ItemEnd; decide +kernel⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wLe6_no : ¬ListExactLaw @wLe6 := fun h => by
  have a := (((h S (Echange [1, 2, 3]) 1 (w1 4 1 0) s0).2 (by decide) 0 0 _ _ .start).2 (.inr (by decide)) 3 3 _ _ (.item (.item (.item .none ⟨rfl, rfl⟩ rfl) ⟨rfl, rfl⟩ rfl) ⟨rfl, rfl⟩ rfl)).2 (.inr ⟨by decide, by unfold ItemEnd; decide +kernel⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wLe7_no : ¬ListExactLaw @wLe7 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 1 (w1 4 1 0) s0).1 [1, 99] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wLe4_no : ¬ListExactLaw @wLe4 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 1 (w1 4 1 0) s0).1 [1, 99] (by decide) (fun _ => rfl))) (by decide +kernel)
def Equiet (n : Nat) : Env S := { EV (List.replicate n 1) [] with save := fun _ => drp }
theorem wLe5_no : ¬ListExactLaw @wLe5 := fun h => absurd (congrArg ob ((h S (Equiet 1000) 1 (w1 4 1 0) s0).1 (List.replicate 1000 1) (by decide +kernel) (fun _ => rfl))) (by decide +kernel)
theorem feeds (xs ps) (o : Nat) : Feeds ((EV xs ps).next o) xs Prod.fst := fun _ _ => ⟨.inl rfl, rfl⟩
theorem feedsP (xs ps) (o : Nat) : Feeds ((EV xs ps).nextPair o) ps Prod.fst := fun _ _ => ⟨.inl rfl, rfl⟩
theorem keeps (xs ps) (x : Nat) : Keeps Prod.fst ((EV xs ps).save x) := by
  intro w s _; simp only [EV]; split <;> rfl
def wBl1 : BatchF := fun E => batchList (noNote E)
def wBl2 : BatchF := fun E m it o w s => recode 0x61 0x73 (batchList E m it o w s)
/-- The batches are those of protocol 0. -/
def wBl3 : BatchF := fun E m it o => lift (fun _ => 0) (batchList E m it o)
def wBl4 : BatchF := fun E => batchList (quiet E)
def wBl5 : BatchF := fun E => batchList (reword E)
def wBl6 : BatchF := fun E => batchList (noName E)
theorem wBl1_no : ¬BatchListLaw @wBl1 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 5 1 1 (w1 4 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).2 (by decide))) (by decide +kernel)
theorem wBl2_no : ¬BatchListLaw @wBl2 := fun h => absurd (congrArg ob ((h S (EV [1] []) 5 1 1 (w1 0 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).1 (by decide))) (by decide +kernel)
theorem wBl3_no : ¬BatchListLaw @wBl3 := fun h => absurd (congrArg ob ((h S (EV [1, 2] []) 5 1 1 (w1 4 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).2 (by decide))) (by decide +kernel)
theorem wBl4_no : ¬BatchListLaw @wBl4 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 5 1 1 (w1 4 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).2 (by decide))) (by decide +kernel)
theorem wBl5_no : ¬BatchListLaw @wBl5 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 5 1 1 (w1 4 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).2 (by decide))) (by decide +kernel)
theorem wBl6_no : ¬BatchListLaw @wBl6 := fun h => absurd (congrArg ob ((h S (EV [1, 99] []) 5 1 1 (w1 4 1 0) s0 _ _ (feeds _ _ _) (keeps _ _) rfl (by decide)).2 (by decide))) (by decide +kernel)
theorem around0 {E : Env S} {o Body w s z} (h : Around E o Body w s z) (hf : w.pub.fast = 0) (v : R S) (hv : ∀ r, Body w s r → r = v) (h0 : v.2.1.pub.fast = 0) : z = v := by
  obtain ⟨r, a, b⟩ := h.1 hf
  have := hv r a; subst this; exact b.1 h0
theorem around1 {E : Env S} {o Body w s z} (h : Around E o Body w s z) (hf : w.pub.fast ≠ 0) (wa sa) (ha : E.fastIn o w s = (.ok (), wa, sa)) (v : R S) (hv : ∀ r, Body wa sa r → r = v) (h0 : v.2.1.pub.fast ≠ 0) (wb sb)
    (hb : E.fastOut o v.2.1 v.2.2 = (.ok (), wb, sb)) : z = (v.1, wb, sb) := by
  obtain ⟨r, a, b⟩ := (h.2 hf).2 _ _ ha
  have := hv r a; subst this; exact (b.2 h0).2 _ _ hb
def noLeave {ω : Type} (E : Env ω) : Env ω := { E with fastOut := fun _ => drp }
def ex : Step S := lg 7100
def ba (it : Nat) : Step S := lg (7200 + it)
def wSl1 : SaveList := fun E => saveList (noPut E)
def wSl2 : SaveList := fun E => saveList { E with deeper := drp }
/-- `iter()` is not used in protocol 0. -/
def wSl3 : SaveList := fun E x _ => saveList E x (fun _ => x)
def wSl4 : SaveList := fun E => saveList (noLeave E)
/-- DICT in place of LIST -/
def wSl5 : SaveList := fun E x b o w s => recode 0x6c 0x64 (saveList E x b o w s)
theorem wSl1_no : ¬SaveListLaw @wSl1 := fun h => absurd (congrArg ob (around0 (h S (EV [1] []) ex ba 1 (w1 4 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) rfl)) (by decide +kernel)
theorem wSl2_no : ¬SaveListLaw @wSl2 := fun h => absurd (congrArg ob (around0 (h S (EV [1] []) ex ba 1 (w1 4 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) rfl)) (by decide +kernel)
theorem wSl3_no : ¬SaveListLaw @wSl3 := fun h => absurd (congrArg ob (around0 (h S (EV [1] []) ex ba 1 (w1 0 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).2 (by decide) |>.2 _ _ _ rfl) rfl)) (by decide +kernel)
theorem wSl4_no : ¬SaveListLaw @wSl4 := fun h => absurd (congrArg ob (around1 (h S (EV [1] []) ex ba 1 (w1 4 1 1) s0) (by decide) _ _ rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) (by decide +kernel) _ _ rfl)) (by decide +kernel)
theorem wSl5_no : ¬SaveListLaw @wSl5 := fun h => absurd (congrArg ob (around0 (h S (EV [1] []) ex ba 1 (w1 0 0 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).2 (by decide) |>.2 _ _ _ rfl) rfl)) (by decide +kernel)
def wSd1 : SaveList := fun E => saveDict (noPut E)
def wSd2 : SaveList := fun E => saveDict { E with deeper := drp }
def wSd3 : SaveList := fun E x _ => saveDict E x (fun _ => x)
def wSd4 : SaveList := fun E => saveDict (noLeave E)
def wSd5 : SaveList := fun E x b o w s => recode 0x7d 0x5d (saveDict E x b o w s)
theorem wSd1_no : ¬SaveDictLaw @wSd1 := fun h => absurd (congrArg ob (around0 (h S (EV [] [some (1, 2)]) ex ba 1 (w1 4 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) rfl)) (by decide +kernel)
theorem wSd2_no : ¬SaveDictLaw @wSd2 := fun h => absurd (congrArg ob (around0 (h S (EV [] [some (1, 2)]) ex ba 1 (w1 4 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) rfl)) (by decide +kernel)
theorem wSd3_no : ¬SaveDictLaw @wSd3 := fun h => absurd (congrArg ob (around0 (h S (EV [] [some (1, 2)]) ex ba 1 (w1 0 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).2 (by decide) |>.2 _ _ _ rfl) rfl)) (by decide +kernel)
theorem wSd4_no : ¬SaveDictLaw @wSd4 := fun h => absurd (congrArg ob (around1 (h S (EV [] [some (1, 2)]) ex ba 1 (w1 4 1 1) s0) (by decide) _ _ rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) (by decide +kernel) _ _ rfl)) (by decide +kernel)
theorem wSd5_no : ¬SaveDictLaw @wSd5 := fun h => absurd (congrArg ob (around0 (h S (EV [] [some (1, 2)]) ex ba 1 (w1 4 1 0) s0) rfl _ (fun _ b => (((b _ rfl).2 _ _ rfl).2 (by decide)).1 (by decide)) rfl)) (by decide +kernel)

/-! ### Dicts -/
def wDe1 : SV := fun E => batchDictExact (noNote E)
def wDe2 : SV := fun E o w s => recode 0x73 0x75 (batchDictExact E o w s)
def wDe3 : SV := fun E o w s => noSize (batchDictExact E o w s)
def wDe4 : SV := fun E => batchDictExact (quiet E)
/-- The value first -/
def wDe5 : SV := fun E => batchDictExact { E with dict := fun o s => (E.dict o s).map fun e => e.map Prod.swap }
/-- Another number of items is noticed only if there are fewer. -/
def wDe6 : SV := fun E o w s => let r := batchDictExact E o w s; grown (count (E.dict o s)) (count (E.dict o r.2.2)) r
/-- A key whose repr raises has another text in the note. -/
def wDe7 : SV := fun E => batchDictExact { E with repr := safeRepr E.repr }
theorem entry {α : Type} {l : S → List (Option α)} {s : S} {i : Nat} {x : α} (h : (l s)[i]? = some (some x)) : EntryAt l s i x (i + 1) := ⟨i, Nat.le_refl _, rfl, h, fun _ a b => absurd b (by omega)⟩
theorem wDe1_no : ¬DictExactLaw @wDe1 := fun h => absurd (congrArg ob ((h S (EV [] [some (1, 99)]) 1 (w1 4 1 0) s0).1 [some (1, 99)] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wDe2_no : ¬DictExactLaw @wDe2 := fun h => absurd (congrArg ob ((h S (EV [] [none, some (1, 2)]) 1 (w1 4 1 0) s0).1 [none, some (1, 2)] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wDe3_no : ¬DictExactLaw @wDe3 := fun h => by
  have a := (((h S (Echange []) 1 (w1 4 1 0) s0).2 (by decide +kernel) 0 0 _ _ .start).2 (.inr (by decide)) 2 2 _ _ (.item (.item .none (entry (x := (1, 1)) rfl) rfl) (entry (x := (2, 2)) rfl) rfl)).2 (.inr ⟨by decide, by intro x; simp [Echange, s0, lg, seq, notedKey, wr]⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wDe6_no : ¬DictExactLaw @wDe6 := fun h => by
  have a := (((h S (Echange [1, 2, 3]) 1 (w1 4 1 0) s0).2 (by decide +kernel) 0 0 _ _ .start).2 (.inr (by decide)) 3 3 _ _ (.item (.item (.item .none (entry (x := (1, 1)) rfl) rfl) (entry (x := (2, 2)) rfl) rfl) (entry (x := (3, 3)) rfl) rfl)).2 (.inr ⟨by decide, by intro x hx; revert hx; exact fun hx => by cases hx⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wDe7_no : ¬DictExactLaw @wDe7 := fun h => absurd (congrArg ob ((h S (EV [] [some (89, 99)]) 1 (w1 4 1 0) s0).1 [some (89, 99)] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wDe4_no : ¬DictExactLaw @wDe4 := fun h => absurd (congrArg ob ((h S (EV [] [some (99, 1)]) 1 (w1 4 1 0) s0).1 [some (99, 1)] (by decide) (fun _ => rfl))) (by decide +kernel)
theorem wDe5_no : ¬DictExactLaw @wDe5 := fun h => absurd (congrArg ob ((h S (EV [] [some (1, 2)]) 1 (w1 4 1 0) s0).1 [some (1, 2)] (by decide) (fun _ => rfl))) (by decide +kernel)
def svD (E : Env S) (o : Nat) : Nat → Option (Nat × Nat) → Step S := pairOpt E o
theorem bdUse {f : BatchF} (h : BatchDictLaw @f) (ps : List (Option (Nat × Nat))) (p : Nat) (hl : ps.length < 5) :
    let E := EV [] ps
    (p = 0 → f E 5 1 1 (w1 p 1 0) s0 = seq (iterPlan0 (E.nextPair 1) (pairOpt E 1) [0x73] 0 ps) (w1 p 1 0) s0) ∧ (p ≠ 0 → f E 5 1 1 (w1 p 1 0) s0 = seq (iterPlan (E.nextPair 1) pairChk (pairOpt E 1) [0x73] [0x75] 0 ps) (w1 p 1 0) s0) :=
  h S (EV [] ps) 5 1 1 (w1 p 1 0) s0 ps Prod.fst (feedsP _ _ _) (keeps _ _) rfl hl _ rfl _ _ (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl)
def wBd1 : BatchF := fun E => batchDict (noNote E)
/-- An item that is no pair is passed over. -/
def wBd2 : BatchF := fun E => batchDict { E with nextPair := fun it p s => match E.nextPair it p s with | (.ok (some none), p, s) => E.nextPair it p s | r => r }
def wBd3 : BatchF := fun E m it o w s => recode 0x75 0x65 (batchDict E m it o w s)
def wBd4 : BatchF := fun E m it o => lift (fun _ => 0) (batchDict E m it o)
def wBd5 : BatchF := fun E => batchDict { E with repr := safeRepr E.repr }
def wBd6 : BatchF := fun E => batchDict (reword E)
theorem wBd1_no : ¬BatchDictLaw @wBd1 := fun h => absurd (congrArg ob ((bdUse h [some (1, 99)] 4 (by decide)).2 (by decide))) (by decide +kernel)
theorem wBd2_no : ¬BatchDictLaw @wBd2 := fun h => absurd (congrArg ob ((bdUse h [none, some (1, 2)] 0 (by decide)).1 (by decide))) (by decide +kernel)
theorem wBd3_no : ¬BatchDictLaw @wBd3 := fun h => absurd (congrArg ob ((bdUse h [some (1, 2), some (3, 4)] 4 (by decide)).2 (by decide))) (by decide +kernel)
theorem wBd4_no : ¬BatchDictLaw @wBd4 := fun h => absurd (congrArg ob ((bdUse h [some (1, 2), some (3, 4)] 4 (by decide)).2 (by decide))) (by decide +kernel)
theorem wBd5_no : ¬BatchDictLaw @wBd5 := fun h => absurd (congrArg ob ((bdUse h [some (89, 99)] 4 (by decide)).2 (by decide))) (by decide +kernel)
theorem wBd6_no : ¬BatchDictLaw @wBd6 := fun h => absurd (congrArg ob ((bdUse h [some (1, 99)] 4 (by decide)).2 (by decide))) (by decide +kernel)

/-! ### Sets -/
def wSe1 : SV := fun E => saveSet (noNote E)
def wSe2 : SV := fun E => saveSet (noPut E)
def wSe3 : SV := fun E o w s => noSize (saveSet E o w s)
/-- Protocol 3 has EMPTY_SET. -/
def wSe4 : SV := fun E o => lift (· + 1) (saveSet E o)
/-- An exception while the list is made is taken for an empty list. -/
def noList {ω : Type} (E : Env ω) : Env ω := { E with toList := fun o p s => match E.toList o p s with | (.error _, r) => (.ok [], r) | r => r }
def wSe5 : SV := fun E => saveSet (noList E)
/-- Another number of items is noticed only if there are fewer. -/
def wSe6 : SV := fun E o w s => let r := saveSet E o w s; grown (count (E.set o s)) (count (E.set o r.2.2)) r
def wSe7 : SV := fun E => saveSet (reword E)
theorem wSe1_no : ¬SaveSetLaw @wSe1 := fun h => absurd (congrArg ob (((h S (EV [99] []) 1 (w1 4 1 0) s0).2 (by decide)).1 [some 99] (fun _ => rfl))) (by decide +kernel)
theorem wSe2_no : ¬SaveSetLaw @wSe2 := fun h => absurd (congrArg ob (((h S (EV [1] []) 1 (w1 4 1 0) s0).2 (by decide)).1 [some 1] (fun _ => rfl))) (by decide +kernel)
theorem wSe3_no : ¬SaveSetLaw @wSe3 := fun h => by
  have a := (((((h S (Echange []) 1 (w1 4 1 0) s0).2 (by decide)).2.2 _ _ rfl).2 (by decide +kernel) 0 0 _ _ .start).2 (.inl rfl) 1 1 _ _ (.item .none (entry (x := 2) rfl) rfl)).2 (.inr ⟨by decide, by intro x hx; revert hx; exact fun hx => by cases hx⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wSe6_no : ¬SaveSetLaw @wSe6 := fun h => by
  have a := (((((h S (Echange [2, 3]) 1 (w1 4 1 0) s0).2 (by decide)).2.2 _ _ rfl).2 (by decide +kernel) 0 0 _ _ .start).2 (.inl rfl) 2 2 _ _ (.item (.item .none (entry (x := 2) rfl) rfl) (entry (x := 3) rfl) rfl)).2 (.inr ⟨by decide, by intro x hx; revert hx; exact fun hx => by cases hx⟩)
  exact absurd (congrArg ob (a.1 (by decide +kernel))) (by decide +kernel)
theorem wSe7_no : ¬SaveSetLaw @wSe7 := fun h => absurd (congrArg ob (((h S (EV [99] []) 1 (w1 4 1 0) s0).2 (by decide)).1 [some 99] (fun _ => rfl))) (by decide +kernel)
theorem wSe4_no : ¬SaveSetLaw @wSe4 := fun h => absurd (congrArg ob (((h S (EV [1] []) 1 (w1 3 1 0) s0).1 (by decide)).2 _ _ _ rfl)) (by decide +kernel)
theorem wSe5_no : ¬SaveSetLaw @wSe5 := fun h => absurd (congrArg ob (((h S (EV [1] []) 96 (w1 3 1 0) s0).1 (by decide)).1 _ _ _ rfl)) (by decide +kernel)
def wFi1 : FrozenImpl := fun E => frozenImpl (noNote E)
def wFi2 : FrozenImpl := fun E => frozenImpl { E with seen := fun _ _ => false }
def wFi3 : FrozenImpl := fun E m o w s => recode 0x91 0x90 (frozenImpl E m o w s)
def wFi4 : FrozenImpl := fun E => frozenImpl (noList E)
def wFi5 : FrozenImpl := fun E => frozenImpl (reword E)
def wFi6 : FrozenImpl := fun E => frozenImpl (noName E)
theorem fzUse {f : FrozenImpl} (h : FrozenImplLaw @f) (xs : List Nat) (o : Nat) (ho : o ≠ 96) (hl : xs.length < 5) : ∀ r, r = seq (xs.flatMap (fun x => [pullS ((EV xs []).next 5), noted (EV xs []) ("when serializing " ++ (EV xs []).fullName o ++ " element") ((EV xs []).save x)]) ++ [pullS ((EV xs []).next 5)]) (wr [0x28] (w1 4 1 0)) (0, [4000]) →
    (∀ e w2 s2, r = (.error e, w2, s2) → f (EV xs []) 5 o (w1 4 1 0) s0 = (.error e, w2, s2)) ∧
    ∀ w2 s2, r = (.ok (), w2, s2) → ((EV xs []).seen w2 o = true → f (EV xs []) 5 o (w1 4 1 0) s0 = seq [put [0x31], (EV xs []).memoGet o] w2 s2) ∧
      ((EV xs []).seen w2 o = false → f (EV xs []) 5 o (w1 4 1 0) s0 = seq [put [0x91], (EV xs []).memoPut o] w2 s2) :=
  ((h S (EV xs []) 5 o (w1 4 1 0) s0).2 (by decide) _ rfl).2 5 (wr [0x28] (w1 4 1 0)).pub (0, [4000]) (by simp [EV, lgP, ho, s0]) xs Prod.fst (feeds _ _ _) (keeps _ _) rfl hl
theorem wFi1_no : ¬FrozenImplLaw @wFi1 := fun h => absurd (congrArg ob ((fzUse h [99] 1 (by decide) (by decide) _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wFi5_no : ¬FrozenImplLaw @wFi5 := fun h => absurd (congrArg ob ((fzUse h [99] 1 (by decide) (by decide) _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wFi6_no : ¬FrozenImplLaw @wFi6 := fun h => absurd (congrArg ob ((fzUse h [99] 1 (by decide) (by decide) _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wFi2_no : ¬FrozenImplLaw @wFi2 := fun h => absurd (congrArg ob (((fzUse h [1] 7 (by decide) (by decide) _ rfl).2 _ _ rfl).1 (by decide))) (by decide +kernel)
theorem wFi3_no : ¬FrozenImplLaw @wFi3 := fun h => absurd (congrArg ob (((fzUse h [1] 1 (by decide) (by decide) _ rfl).2 _ _ rfl).2 (by decide))) (by decide +kernel)
theorem wFi4_no : ¬FrozenImplLaw @wFi4 := fun h => absurd (congrArg ob (((h S (EV [1] []) 5 96 (w1 3 1 0) s0).1 (by decide)).1 _ _ _ rfl)) (by decide +kernel)
def wFz1 : SaveFrozen := fun E => saveFrozen (noLeave E)
/-- After an exception of the check the level is left, as for lists. -/
def wFz2 : SaveFrozen := fun E impl o => around E o impl
/-- After an exception of the body it is not left. -/
def wFz3 : SaveFrozen := fun E impl o w s => match impl w s with | (.error e, r) => (.error e, r) | _ => saveFrozen E impl o w s
/-- An exception while the level is left is dropped. -/
def wFz4 : SaveFrozen := fun E => saveFrozen { E with fastOut := fun o => soft (E.fastOut o) }
theorem wFz1_no : ¬SaveFrozenLaw @wFz1 := fun h => absurd (congrArg ob ((((h S (EV [] []) ex 1 (w1 4 1 1) s0).2 (by decide)).2 _ _ rfl).2 (by decide +kernel) |>.2 _ _ rfl)) (by decide +kernel)
theorem wFz2_no : ¬SaveFrozenLaw @wFz2 := fun h => absurd (congrArg ob (((h S (EV [] []) ex 98 (w1 4 1 1) s0).2 (by decide)).1 _ _ _ rfl)) (by decide +kernel)
theorem wFz3_no : ¬SaveFrozenLaw @wFz3 := fun h => absurd (congrArg ob ((((h S (EV [] []) (fail (.user 1)) 1 (w1 4 1 1) s0).2 (by decide)).2 _ _ rfl).2 (by decide +kernel) |>.2 _ _ rfl)) (by decide +kernel)
theorem wFz4_no : ¬SaveFrozenLaw @wFz4 := fun h => absurd (congrArg ob ((((h S (EV [] []) ex 97 (w1 4 1 1) s0).2 (by decide)).2 _ _ rfl).2 (by decide +kernel) |>.1 _ _ _ rfl)) (by decide +kernel)

/-! ### Persistent ids, classes, text -/
/-- None is an id. -/
def wPe1 : SavePers := fun E => savePersId { E with pid := fun h o p s => match E.pid h o p s with | (.ok none, r) => (.ok (some 0), r) | r => r }
/-- Other characters are dropped. -/
def wPe2 : SavePers := fun E => savePersId { E with str := fun o p s => let r := E.str o p s; (r.1.map fun t => t.filter (· < 128), r.2) }
/-- The id is asked for its own persistent id. -/
def wPe3 : SavePers := fun E => savePersId { E with savePers := E.save }
def wPe4 : SavePers := fun E h o w s => let r := savePersId E h o w s; (r.1, { r.2.1 with out := r.2.1.out.map fun l => l.map fun x => if x = 0x51 then 0x50 else x }, r.2.2)
theorem wPe1_no : ¬SavePersLaw @wPe1 := fun h => absurd (congrArg ob ((h S (EV [] []) 8 90 (w1 4 1 0) s0).2.1 _ _ rfl)) (by decide +kernel)
theorem wPe2_no : ¬SavePersLaw @wPe2 := fun h => absurd (congrArg ob ((((h S (EV [200] []) 8 1 (w1 0 0 0) s0).2.2 _ _ _ rfl _ rfl).2 rfl).2 _ _ _ rfl |>.1 ⟨200, by decide, by decide⟩)) (by decide +kernel)
theorem wPe3_no : ¬SavePersLaw @wPe3 := fun h => by
  obtain ⟨u, a, -⟩ := (((h S (EV [] []) 8 1 (w1 4 1 0) s0).2.2 _ _ _ rfl _ rfl).1 (by decide)).2 _ _ rfl
  have c : (wPe3 (EV [] []) 8 1 (w1 4 1 0) s0).2.2 = (0, [4400, 3011]) := by rw [a]; rfl
  exact absurd c (by decide +kernel)
theorem wPe4_no : ¬SavePersLaw @wPe4 := fun h => by
  obtain ⟨u, a, b⟩ := (((h S (EV [] []) 8 1 (w1 4 1 0) s0).2.2 _ _ _ rfl _ rfl).1 (by decide)).2 _ _ rfl
  have c := adds0 b rfl rfl
  rw [show u = (wPe4 (EV [] []) 8 1 (w1 4 1 0) s0).2.1 by rw [a]] at c
  exact absurd c (by decide +kernel)
def wGc1 : GetClass := fun _ type o s => (.ok (type o), s)
def wGc2 : GetClass := fun look type o s => match look o s with | (.error _, s) => (.ok (type o), s) | _ => getClass look type o s
def wGc3 : GetClass := fun look _ o s => getClass look id o s
theorem wGc1_no : ¬GetClassLaw @wGc1 := fun h => absurd ((h Nat (fun _ s => (.ok (some 5), s + 1)) (fun _ => 3) 1 0).2.1 _ _ rfl) (by decide)
theorem wGc2_no : ¬GetClassLaw @wGc2 := fun h => absurd ((h Nat (fun _ s => (.error (.user 5), s + 1)) (fun _ => 3) 1 0).1 _ _ rfl) (by decide)
theorem wGc3_no : ¬GetClassLaw @wGc3 := fun h => absurd ((h Nat (fun _ s => (.ok none, s + 1)) (fun _ => 3) 1 0).2.2 _ rfl) (by decide)
/-- The backslash as it is -/
def wRe1 : List Nat → Bytes := fun l => l.flatMap fun c => if c = 0x5c then [0x5c] else rawEscape [c]
/-- 0x100 is not escaped. -/
def wRe2 : List Nat → Bytes := fun l => l.flatMap fun c => if c = 256 then [0] else rawEscape [c]
/-- Upper-case digits -/
def wRe3 : List Nat → Bytes := fun l => l.flatMap fun c => if c = 10 then [0x5c, 0x75, 0x30, 0x30, 0x30, 0x41] else rawEscape [c]
/-- Everything above 0xffff is cut to four digits. -/
def wRe4 : List Nat → Bytes := fun l => l.flatMap fun c => rawEscape [c % 65536]
theorem wRe1_no : ¬RawEscapeLaw wRe1 := fun h => by
  obtain ⟨ds, a, -, b⟩ := (h.2.2 0x5c (by decide)).2.1 (by decide) (by decide)
  exact absurd (congrArg List.length b) (by rw [List.length_append, a]; decide +kernel)
theorem wRe2_no : ¬RawEscapeLaw wRe2 := fun h => by
  obtain ⟨ds, a, -, b⟩ := (h.2.2 256 (by decide)).2.1 (by decide) (by decide)
  exact absurd (congrArg List.length b) (by rw [List.length_append, a]; decide +kernel)
theorem wRe3_no : ¬RawEscapeLaw wRe3 := fun h => by
  obtain ⟨ds, a, c, b⟩ := (h.2.2 10 (by decide)).2.1 (by decide) (by decide)
  have : ds = [0x30, 0x30, 0x30, 0x41] := (List.cons.inj (List.cons.inj b).2).2.symm
  subst this; exact absurd (c.1 0x41 (by decide)) (by decide)
theorem wRe4_no : ¬RawEscapeLaw wRe4 := fun h => by
  obtain ⟨ds, a, -, b⟩ := (h.2.2 65600 (by decide)).1 (by decide)
  exact absurd (congrArg List.length b) (by rw [List.length_append, a]; decide +kernel)

/-! ### The choice by type -/
def PV (k : Kind) (v : Shape) : Parts S where
  boundary := lg 10
  pers _ o := fun w s => (if o = 90 then .ok false else .ok true, w, (s.1, s.2 ++ [11]))
  kind _ := k
  saveAs _ o := lg (100 + o)
  seen _ o := decide (o = 7)
  memoGet o := lg (2000 + o)
  deeper := lg 12
  call f a := lgP (match a with | [.obj n] => 13000 + n | [.int n] => 14000 + n.toNat | _ => 15000) (.ok (if f = 6 then 590 else 40))
  notImplemented := 590
  typeOf _ := 3
  registered _ := lgP 16 (.ok none)
  lookup _ _ := lgP 17 (.ok (some 41))
  attr o n := lgP 18 (.ok (if n = "__reduce_ex__" ∧ o ≠ 5 then some 42 else none))
  shape _ := v
  saveType _ := lg 19
  saveGlobal _ _ := lg 20
  saveReduce _ _ := fail (.user 1)
  note e t := match e with | .user n => .py (.named (toString n) t) | e => e
  fullName o := "m.C" ++ toString o
/-- The persistent id is asked for its own. -/
def wSo1 : SaveObj := fun P o _ => saveObj P o false
/-- The memo is looked at first. -/
def wSo2 : SaveObj := fun P o b w s => if P.seen w o then P.memoGet o w s else saveObj P o b w s
/-- NotImplemented is an answer like others. -/
def wSo3 : SaveObj := fun P => saveObj { P with notImplemented := P.notImplemented + 1 }
/-- `__reduce_ex__` gets 0 in place of the protocol. -/
def wSo4 : SaveObj := fun P => saveObj { P with call := fun f a => P.call f (a.map fun x => match x with | .int _ => .int 0 | x => x) }
def wSo5 : SaveObj := fun P => saveObj { P with deeper := drp }
def wSo6 : SaveObj := fun P => saveObj { P with note := fun e _ => e }
def wSo8 : SaveObj := fun P => saveObj { P with note := fun e t => P.note e (String.ofList (t.toList.take (t.length - 7))) }
/-- The own `dispatch_table` is not used. -/
def wSo7 : SaveObj := fun P => saveObj { P with lookup := fun _ => P.registered }
theorem body0 {f : SaveObj} (h : SaveObjLaw @f) (k v o) (w : W) (hp : w.persId = none) : Body (PV k v) o w (0, [10]) (f (PV k v) o false w s0) := ((h S (PV k v) o false w s0).2 _ _ rfl).1 (.inr hp)
/-- An object without a known type and without a hook -/
theorem plain0 {f : SaveObj} (h : SaveObjLaw @f) (v o) (w : W) (ho : (PV .other v).seen w o = false) (hp : w.persId = none) (hr : w.redOv = none) : ByReduce (PV .other v) o w (0, [10, 12]) (f (PV .other v) o false w s0) :=
  (((((body0 h .other v o w hp).2 (by simp [PV])).2 ho).2 (by simp [PV]) (by simp [PV])).2 _ _ rfl |>.2 (by simp [PV]) |>.1 hr).2.2 (by simp [PV]) (by simp [PV])
theorem wSo1_no : ¬SaveObjLaw @wSo1 := fun h => absurd (congrArg ob ((((h S (PV .float .str) 1 true { w1 4 1 0 with persId := some 8 } s0).2 _ _ rfl).1 (.inl rfl)).1 (by decide))) (by decide +kernel)
theorem wSo2_no : ¬SaveObjLaw @wSo2 := fun h => absurd (congrArg ob ((body0 h .float .str 7 (w1 4 1 0) rfl).1 (by decide))) (by decide +kernel)
theorem wSo3_no : ¬SaveObjLaw @wSo3 := fun h => by
  have a := (((body0 h .type .str 1 { w1 4 1 0 with redOv := some 6 } rfl).2 (by decide)).2 (by decide)).2 (by decide) (by decide)
  have b := ((a.2 _ _ rfl).2 (by decide)).2 6 rfl
  exact absurd (congrArg ob (((b.2 590 _ _ rfl).1 rfl).1 rfl)) (by decide +kernel)
theorem wSo4_no : ¬SaveObjLaw @wSo4 := fun h => absurd (congrArg ob ((((((plain0 h .str 1 (w1 4 1 0) (by decide) rfl rfl) _ (fun _ => rfl) (by intro t ht; cases ht)).2 none _ _ rfl).2 rfl).2 (by decide)).2 (some 42) _ _ rfl |>.1 42 rfl |>.2 40 _ _ rfl |>.1 rfl)) (by decide +kernel)
theorem wSo5_no : ¬SaveObjLaw @wSo5 := fun h => absurd (congrArg ob (((((body0 h .list .str 1 (w1 4 1 0) rfl).2 (by decide)).2 (by decide)).2 (by decide) (by decide)).2 _ _ rfl |>.1 (by decide))) (by decide +kernel)
theorem wSo6_no : ¬SaveObjLaw @wSo6 := fun h => absurd (congrArg ob ((((((plain0 h .tuple 1 (w1 4 1 0) (by decide) rfl rfl) _ (fun _ => rfl) (by intro t ht; cases ht)).2 none _ _ rfl).2 rfl).2 (by decide)).2 (some 42) _ _ rfl |>.1 42 rfl |>.2 40 _ _ rfl |>.2.2 rfl)) (by decide +kernel)
theorem wSo8_no : ¬SaveObjLaw @wSo8 := fun h => absurd (congrArg ob ((((((plain0 h .tuple 1 (w1 4 1 0) (by decide) rfl rfl) _ (fun _ => rfl) (by intro t ht; cases ht)).2 none _ _ rfl).2 rfl).2 (by decide)).2 (some 42) _ _ rfl |>.1 42 rfl |>.2 40 _ _ rfl |>.2.2 rfl)) (by decide +kernel)
def wd : W := { w1 4 1 0 with pub := { (w1 4 1 0).pub with dispatch := some 9 } }
theorem wSo7_no : ¬SaveObjLaw @wSo7 := fun h => absurd (congrArg ob (((plain0 h .str 1 wd (by decide) rfl rfl) _ (fun ht => by cases ht) (by intro t ht; cases ht; rfl)).2 (some 41) _ _ rfl |>.1 41 rfl |>.2 40 _ _ rfl |>.1 rfl)) (by decide +kernel)
def rd (o : Nat) (r : Red) : Step S := lg (match r with | .typeOf x => 100 * o + x | _ => 0)
def gl (o : Nat) (n : Option Nat) : Step S := lg (100 * o + n.getD 99)
def wTy1 : SaveType := fun r g a b c d _ _ => saveType r g a b c d 0 0
def wTy2 : SaveType := fun _ g _ _ _ _ _ _ o => g o none
def wTy3 : SaveType := fun r g a b c d e i => saveType r g a d c b e i
theorem wTy1_no : ¬SaveTypeLaw @wTy1 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S rd gl 1 2 3 4 5 6 (by decide)).2.2.1) (by decide +kernel)
theorem wTy2_no : ¬SaveTypeLaw @wTy2 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S rd gl 1 2 3 4 5 6 (by decide)).1) (by decide +kernel)
theorem wTy3_no : ¬SaveTypeLaw @wTy3 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S rd gl 1 2 3 4 5 6 (by decide)).1) (by decide +kernel)
def wSn1 : SaveSingleton := fun r o _ => r o (.typeOf o)
def wSn2 : SaveSingleton := fun r _ x => r x (.typeOf x)
def wSn3 : SaveSingleton := fun r o x => soft (r o (.typeOf x))
theorem wSn1_no : ¬SaveSingletonLaw @wSn1 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S rd 1 2)) (by decide +kernel)
theorem wSn2_no : ¬SaveSingletonLaw @wSn2 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S rd 1 2)) (by decide +kernel)
theorem wSn3_no : ¬SaveSingletonLaw @wSn3 := fun h => absurd (congrArg (fun f => ob (f (w1 4 1 0) s0)) (h S (fun _ _ => fail (.user 1)) 1 2)) (by decide +kernel)
end PyLean.Pickle.CW
