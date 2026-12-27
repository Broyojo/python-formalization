import PyLean.TextLibs.Em.AddrRun
import PyLean.TextLibs.PathProps
import PyLean.UnicodeObj.TextTable

/-! `_parsedate_tz` on a text: the body computes `dateT`, a function of the text. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### The text -/

def dayT : List PStr → List PStr
  | [] => []
  | x :: r => if [44].isSuffixOf x = true ∨ Email.lower x ∈ dayNames then r
    else if 0 ≤ Path.rfind 44 x then pySlice x (Path.rfind 44 x + 1) x.length :: r else x :: r
theorem dayT_cons (x : PStr) (r : List PStr) : dayT (x :: r) = if [44].isSuffixOf x = true ∨ Email.lower x ∈ dayNames then r
    else if 0 ≤ Path.rfind 44 x then pySlice x (Path.rfind 44 x + 1) x.length :: r else x :: r := rfl
def dashT (w : List PStr) : List PStr :=
  if w.length = 3 then
    let p := splitCh 45 (w.getD 0 [])
    if p.length = 3 then p ++ w.drop 1 else w
  else w
def findI (c : Nat) (t : PStr) : Int := match findT [c] t with | some i => i | none => -1
def zonePlace (t : PStr) : Int := if findI 43 t = -1 then findI 45 t else findI 43 t
def cutZone (w : List PStr) : List PStr :=
  if w.length = 4 then
    let t := w.getD 3 []
    if zonePlace t > 0 then w.take 3 ++ [pySlice t 0 (zonePlace t), pySlice t (zonePlace t) t.length] else w ++ [[]]
  else w
def monthT (dd mm : PStr) : Option (PStr × PStr) :=
  if Email.lower mm ∈ monthNames then some (dd, Email.lower mm) else if Email.lower dd ∈ monthNames then some (Email.lower mm, Email.lower dd) else none
def monthN (mm : PStr) : Int := let i : Int := monthNames.idxOf mm + 1; if i > 12 then i - 12 else i
def commaT (t : PStr) : PStr := if t.getLast? = some 44 then pySlice t 0 (-1) else t
def yearT (yy tm tz : PStr) : Option (PStr × PStr × PStr) :=
  let p := if findI 58 yy > 0 then (tm, yy) else (yy, tm)
  let yy := commaT p.1
  if yy = [] then none else if Email.isdigitStr [yy.headD 0] = true then some (yy, commaT p.2, tz) else some (tz, commaT p.2, yy)
def partsT (l : List PStr) (tss : V) (other : Option (PStr × PStr × V)) : Option (PStr × PStr × V) :=
  if l.length = 2 then some (l.getD 0 [], l.getD 1 [], tss) else if l.length = 3 then some (l.getD 0 [], l.getD 1 [], .str (l.getD 2 [])) else other
def timeT (tm : PStr) : Option (PStr × PStr × V) :=
  let l := splitCh 58 tm
  partsT l (.str (cs "0")) (if l.length = 1 ∧ 46 ∈ l.getD 0 [] then partsT (splitCh 46 (l.getD 0 [])) (.int 0) none else none)
def intV : V → Option Int
  | .str t => intT t
  | .int i => some i
  | _ => none
def centuryT (y : Int) : Int := if y < 100 then (if y > 68 then y + 1900 else y + 2000) else y
def upperT (t : PStr) : PStr := (PyLean.UnicodeObj.doUpper t).res
def zoneT (tz : PStr) : Option Int :=
  let tz := upperT tz
  match zones.find? fun p => p.1 = tz with
  | some p => some p.2
  | none => match intT tz with
    | some i => if i = 0 ∧ [45].isPrefixOf tz = true then none else some i
    | none => none
def secondsT (i : Int) : Int := if i < 0 then -((-i).fdiv 100 * 3600 + (-i).fmod 100 * 60) else i.fdiv 100 * 3600 + i.fmod 100 * 60

/-- `yy, mm, dd, thh, tmm, tss` and the offset in seconds. -/
abbrev Date := Int × Int × Int × Int × Int × Int × Option Int

def bodyT (dd mm yy tm tz : PStr) : Option Date := do
  if dd = [] ∨ mm = [] ∨ yy = [] then none else
  let (dd, mm) ← monthT dd mm
  let (yy, tm, tz) ← yearT yy tm tz
  let (thh, tmm, tss) ← timeT tm
  let yy ← intT yy
  let dd ← intT (commaT dd)
  let thh ← intT thh
  let tmm ← intT tmm
  let tss ← intV tss
  some (centuryT yy, monthN mm, dd, thh, tmm, tss, (zoneT tz).map secondsT)

def dateT (t : PStr) : Option Date :=
  if wordsT t = [] then none else
  let w := cutZone (dashT (dayT (wordsT t)))
  if w.length < 5 then none else bodyT (w.getD 0 []) (w.getD 1 []) (w.getD 2 []) (w.getD 3 []) (w.getD 4 [])

def offV : Option Int → V
  | none => .none
  | some i => .int i
/-- `[yy, mm, dd, thh, tmm, tss, 0, 1, -1, tzoffset]` -/
def dateV (d : Date) : List V := [.int d.1, .int d.2.1, .int d.2.2.1, .int d.2.2.2.1, .int d.2.2.2.2.1, .int d.2.2.2.2.2.1, .int 0, .int 1, .int (-1), offV d.2.2.2.2.2.2]
def dateR : Option Date → V
  | none => .none
  | some d => .list (.chain (dateV d))

/-! ### Steps -/

abbrev D := dtQ0
theorem b_ok {α β : Type} {m : JM St V α} {s s' : St} {a : α} (f : α → JM St V β) (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
abbrev texts (l : List PStr) : List V := l.map .str
/-- The list `it k` has the items `l`. -/
def Cell (k : Nat) (l : List V) (s : St) : Prop := s.its[k]? = some l
theorem Cell.get {k : Nat} {l : List V} {s : St} (h : Cell k l s) : s.its.getD k [] = l := by rw [List.getD_eq_getElem?_getD, h]; rfl

theorem d_new (l : List V) (s : St) : ∃ k s', newIter l s = (.ok (.it k), s') ∧ Cell k l s' :=
  ⟨s.its.length, _, rfl, by simp [Cell]⟩
theorem d_cell {k : Nat} {l : List V} {s : St} (h : Cell k l s) : cell k s = (.ok l, s) := by unfold cell; rw [h.get]
theorem d_put {k : Nat} {l : List V} {s : St} (h : Cell k l s) (l' : List V) : ∃ s', putCell k l' s = (.ok .none, s') ∧ Cell k l' s' := by
  refine ⟨_, rfl, ?_⟩
  have := (List.getElem?_eq_some_iff.1 h).1
  simp [Cell, this]

theorem d_item {k : Nat} {l : List PStr} {s : St} (h : Cell k (texts l) s) (i : Nat) (hi : i < l.length) (hs : (i : Int) ≤ ssizeMax) :
    D.op .item [.it k, .int i] s = (.ok (.str (l.getD i [])), s) := by
  show (cell k >>= fun l => itemAt l i "list") s = _
  rw [bind_run, d_cell h]
  show itemAt (texts l) i "list" s = _
  rw [itemAt_ok _ i (by simpa using hi) hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp

theorem d_len {k : Nat} {l : List V} {s : St} (h : Cell k l s) : g D "len" [.it k] s = (.ok (.int l.length), s) := by
  show ((.ok (.int (V.chain (s.its.getD k [])).items.length), s) : Out St V V) = _
  rw [items_chain, h.get]
theorem d_lenIs {k : Nat} {l : List V} {s : St} (h : Cell k l s) (n : Int) : lenIs D (.it k) n s = (.ok (decide ((l.length : Int) = n)), s) := by
  unfold lenIs; rw [bind_run, d_len h]; rfl
theorem d_eq (a b : PStr) (s : St) : eqX D (.str a) (.str b) s = (.ok (decide (a = b)), s) := by
  show ((.ok (decide (V.str a = V.str b)), s) : Out St V Bool) = _
  simp [V.str.injEq]
theorem d_last (x : PStr) (hx : x ≠ []) (s : St) : D.op .item [.str x, .int (-1)] s = (.ok (.str [x.getLast hx]), s) := by
  show itemAt (x.map fun c => .str [c]) (-1) "string" s = _
  have hb : tooBig (-1) = false := by decide
  have hp : 0 < x.length := List.length_pos_iff.2 hx
  have e : (if (-1 : Int) < 0 then -1 + ((x.map fun c => V.str [c]).length : Int) else -1) = (x.length : Int) - 1 := by
    rw [if_pos (by decide), List.length_map]; omega
  simp only [itemAt, hb, Bool.false_eq_true, ite_false, e]
  rw [if_neg (by omega), show ((x.length : Int) - 1).toNat = x.length - 1 by omega, List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]
  rfl
theorem d_ends (x : PStr) (hx : x ≠ []) (s : St) : endsComma D (.str x) s = (.ok (decide (x.getLast? = some 44)), s) := by
  unfold endsComma
  refine (b_ok _ (d_last x hx s)).trans ((d_eq _ _ s).trans ?_)
  rw [List.getLast?_eq_some_getLast hx]
  have : cs "," = [44] := by decide
  simp [this]
theorem d_comma (x : PStr) (hx : x ≠ []) (s : St) : cutComma D (.str x) s = (.ok (.str (commaT x)), s) := by
  unfold cutComma commaT
  refine (b_ok _ (d_ends x hx s)).trans ?_
  by_cases h : x.getLast? = some 44
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rfl
theorem d_split (x : PStr) (c : Nat) (s : St) : ∃ k s', D.op (.meth "split") [.str x, .str [c]] s = (.ok (.it k), s') ∧ Cell k (texts (splitCh c x)) s' := by
  obtain ⟨k, s', e, h⟩ := d_new (texts (splitCh c x)) s
  refine ⟨k, s', ?_, h⟩
  show newIter (V.chain (texts (splitCh c x))).items s = _
  rw [items_chain, e]

theorem b_is {α β : Type} {m : JM St V α} {s : St} (a : α) (f : α → JM St V β) (h : m s = (.ok a, s)) : (m >>= f) s = f a s := b_ok f h

/-! ### Its parts -/

theorem r_day {k : Nat} {x : PStr} {r : List PStr} {s : St} (h : Cell k (texts (x :: r)) s) : Runs (dropDay D (.it k)) s fun _ s' => Cell k (texts (dayT (x :: r))) s' := by
  unfold dropDay
  rw [dayT_cons]
  have it (s : St) (h : Cell k (texts (x :: r)) s) : D.op .item [.it k, .int 0] s = (.ok (.str x), s) := d_item h 0 (by simp) (by decide)
  refine Runs.test (P := [44].isSuffixOf x = true ∨ Email.lower x ∈ dayNames) ?_ (fun c => ?_) fun c => ?_
  · unfold hasDay
    refine (b_ok _ (it s h)).trans ?_
    show ((D.truth (.bool ([44].isSuffixOf x))) >>= fun c => if c = true then pure true else D.op .item [.it k, .int 0] >>= fun a => D.op (.meth "lower") [a] >>= fun a => inB D a (.glob "_daynames")) s = _
    show (if ([44].isSuffixOf x) = true then pure true else D.op .item [.it k, .int 0] >>= fun a => D.op (.meth "lower") [a] >>= fun a => inB D a (.glob "_daynames")) s = _
    by_cases e : [44].isSuffixOf x = true
    · simp only [e, ite_true, true_or, decide_true]; rfl
    · rw [if_neg e]
      refine (b_ok _ (it s h)).trans ?_
      show ((.ok (dayNames.contains (Email.lower x)), s) : Out St V Bool) = _
      simp [e]
  · rw [if_pos c]
    obtain ⟨s', e, h'⟩ := d_put h (texts r)
    have : D.prim "delitem" [.it k, .int 0] s = (.ok .none, s') := by
      show (cell k >>= fun l => match l with
        | [] => raise (.py (.indexError "list assignment index out of range"))
        | _ :: l => putCell k l) s = _
      rw [bind_run, d_cell h]; exact e
    exact Runs.step this (Runs.pure h')
  · rw [if_neg c]
    refine Runs.step (it s h) ?_
    refine Runs.step (a := .int (Path.rfind 44 x)) (s' := s) rfl ?_
    refine Runs.test (P := Path.rfind 44 x ≥ 0) rfl (fun c => ?_) fun c => ?_
    · rw [if_pos (by exact c)]
      refine Runs.step (it s h) ?_
      refine Runs.step (a := .int (Path.rfind 44 x + 1)) (s' := s) rfl ?_
      refine Runs.step (a := .str (pySlice x (Path.rfind 44 x + 1) x.length)) (s' := s) rfl ?_
      obtain ⟨s', e, h'⟩ := d_put h (texts (pySlice x (Path.rfind 44 x + 1) x.length :: r))
      have : D.prim "setitem" [.it k, .int 0, .str (pySlice x (Path.rfind 44 x + 1) x.length)] s = (.ok .none, s') := by
        show (cell k >>= fun l => if 0 ≤ (0 : Int) ∧ (0 : Int) < l.length then putCell k (l.set (0 : Int).toNat _) else raise (.py (.indexError "list assignment index out of range"))) s = _
        rw [bind_run, d_cell h]
        show (if 0 ≤ (0 : Int) ∧ (0 : Int) < (texts (x :: r)).length then _ else _ : JM St V V) s = _
        rw [if_pos (by simp)]; exact e
      exact Runs.step this (Runs.pure h')
    · rw [if_neg (by exact c)]; exact Runs.pure h

theorem r_dash {k : Nat} {w : List PStr} {s : St} (h : Cell k (texts w) s) : Runs (split850 D (.it k)) s fun v s' => ∃ k', v = .it k' ∧ Cell k' (texts (dashT w)) s' := by
  unfold split850 dashT
  refine Runs.test (P := ((texts w).length : Int) = 3) (d_lenIs h 3) (fun c => ?_) fun c => ?_
  · rw [List.length_map] at c
    rw [if_pos (by omega)]
    refine Runs.step (d_item h 0 (by omega) (by decide)) ?_
    obtain ⟨j, s1, e, h1⟩ := d_split (w.getD 0 []) 45 s
    have h0 : Cell k (texts w) s1 := by
      have : s1 = { s with its := s.its ++ [texts (splitCh 45 (w.getD 0 []))] } := by
        have e' : D.op (.meth "split") [.str (w.getD 0 []), .str [45]] s = newIter (V.chain (texts (splitCh 45 (w.getD 0 [])))).items s := rfl
        rw [items_chain] at e'
        have := e.symm.trans e'
        exact (Prod.mk.inj this).2
      subst this
      have := (List.getElem?_eq_some_iff.1 h).1
      show (s.its ++ _)[k]? = _
      rw [List.getElem?_append_left this]; exact h
    refine Runs.step e ?_
    refine Runs.test (P := ((texts (splitCh 45 (w.getD 0 []))).length : Int) = 3) (d_lenIs h1 3) (fun c1 => ?_) fun c1 => ?_
    · rw [List.length_map] at c1
      simp only [show (splitCh 45 (w.getD 0 [])).length = 3 by omega, ite_true]
      have sl : D.op .slice [.it k, .int 1, .none] s1 = newIter (texts (w.drop 1)) s1 := by
        show (cell k >>= fun l => boundOf 0 (.int 1) >>= fun i => boundOf l.length .none >>= fun j => newIter (cut l i j)) s1 = _
        rw [bind_run, d_cell h0]
        show newIter (cut (texts w) 1 (texts w).length) s1 = _
        congr 1
        obtain ⟨a, b, c, rfl⟩ : ∃ a b c, w = [a, b, c] := by
          match w, c with
          | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
          | [], c => simp at c
          | [_], c => simp at c
          | [_, _], c => simp at c
          | _ :: _ :: _ :: _ :: _, c => simp at c; omega
        rfl
      have h1' : ∀ l, Cell j (texts (splitCh 45 (w.getD 0 []))) { s1 with its := s1.its ++ [l] } := fun l => by
        have := (List.getElem?_eq_some_iff.1 h1).1
        show (s1.its ++ _)[j]? = _
        rw [List.getElem?_append_left this]; exact h1
      refine Runs.step (sl.trans rfl) ?_
      have h2 : Cell s1.its.length (texts (w.drop 1)) { s1 with its := s1.its ++ [texts (w.drop 1)] } := by simp [Cell]
      obtain ⟨m, s3, e3, h3⟩ := d_new (texts (splitCh 45 (w.getD 0 []) ++ w.drop 1)) { s1 with its := s1.its ++ [texts (w.drop 1)] }
      refine Runs.of (s' := s3) (a := .it m) ?_ ⟨m, rfl, h3⟩
      show (cell j >>= fun a => cell s1.its.length >>= fun b => newIter (a ++ b)) _ = _
      rw [bind_run, d_cell (h1' _)]
      show (cell s1.its.length >>= fun b => newIter (texts (splitCh 45 (w.getD 0 [])) ++ b)) _ = _
      rw [bind_run, d_cell h2, ← e3, texts, texts, texts, List.map_append]
    · rw [List.length_map] at c1
      simp only [show ¬(splitCh 45 (w.getD 0 [])).length = 3 by omega, ite_false]
      exact Runs.pure ⟨k, rfl, h0⟩
  · rw [List.length_map] at c
    rw [if_neg (by omega)]
    exact Runs.pure ⟨k, rfl, h⟩

theorem r_cut {k : Nat} {w : List PStr} {s : St} (h : Cell k (texts w) s) : Runs (splitZone D (.it k)) s fun _ s' => Cell k (texts (cutZone w)) s' := by
  unfold splitZone cutZone
  refine Runs.test (P := ((texts w).length : Int) = 4) (d_lenIs h 4) (fun c => ?_) fun c => ?_
  · rw [List.length_map] at c
    simp only [show w.length = 4 by omega, ite_true]
    refine Runs.step (d_item h 3 (by omega) (by decide)) ?_
    generalize ht : w.getD 3 [] = t
    refine Runs.step (a := .int (findI 43 t)) (s' := s) rfl ?_
    have tail : Runs (cmpB D ">" (.int (zonePlace t)) (.int 0) >>= fun c => if c = true then
          D.op .slice [.str t, .none, .int (zonePlace t)] >>= fun a => D.op .slice [.str t, .int (zonePlace t), .none] >>= fun b =>
          D.prim "setslice" [.it k, .int 3, .none, .list (.chain [a, b])] >>= fun _ => pure ()
        else D.op (.meth "append") [.it k, .str []] >>= fun _ => pure ()) s fun _ s' =>
        Cell k (texts (if zonePlace t > 0 then w.take 3 ++ [pySlice t 0 (zonePlace t), pySlice t (zonePlace t) t.length] else w ++ [[]])) s' := by
      refine Runs.test (P := zonePlace t > 0) rfl (fun c => ?_) fun c => ?_
      · rw [if_pos c]
        refine Runs.step (a := .str (pySlice t 0 (zonePlace t))) (s' := s) rfl ?_
        refine Runs.step (a := .str (pySlice t (zonePlace t) t.length)) (s' := s) rfl ?_
        obtain ⟨s', e, h'⟩ := d_put h (texts (w.take 3 ++ [pySlice t 0 (zonePlace t), pySlice t (zonePlace t) t.length]))
        refine Runs.step (a := .none) (s' := s') ?_ (Runs.pure h')
        show (cell k >>= fun l => putCell k (l.take (sliceBound l.length 3) ++ _)) s = _
        rw [bind_run, d_cell h, ← e]
        have : sliceBound (texts w).length 3 = 3 := by rw [List.length_map, show w.length = 4 by omega]; rfl
        show putCell k ((texts w).take (sliceBound (texts w).length 3) ++ _) s = _
        rw [this]; simp [texts, V.chain, V.items]
      · rw [if_neg c]
        obtain ⟨s', e, h'⟩ := d_put h (texts (w ++ [[]]))
        refine Runs.step (a := .none) (s' := s') ?_ (Runs.pure h')
        show (cell k >>= fun l => putCell k (l ++ [.str []])) s = _
        rw [bind_run, d_cell h, ← e]
        simp [texts]
    refine Runs.test (P := findI 43 t = -1) rfl (fun c => ?_) fun c => ?_
    · refine Runs.step (a := .int (findI 45 t)) (s' := s) rfl ?_
      have : zonePlace t = findI 45 t := by unfold zonePlace; rw [if_pos c]
      rw [this] at tail; rw [this]; exact tail
    · refine Runs.step (a := .int (findI 43 t)) (s' := s) rfl ?_
      have : zonePlace t = findI 43 t := by unfold zonePlace; rw [if_neg c]
      rw [this] at tail; rw [this]; exact tail
  · rw [List.length_map] at c
    rw [if_neg (by omega)]
    exact Runs.pure h

/-! ### From the five fields on -/

theorem r_month (dd mm : PStr) (s : St) : monthOf D (.str dd) (.str mm) s = (.ok ((monthT dd mm).map fun p => (.str p.1, .str p.2)), s) := by
  have inM (x : PStr) (s : St) : inB D (.str x) (.glob "_monthnames") s = (.ok (decide (x ∈ monthNames)), s) := by
    show ((.ok (monthNames.contains x), s) : Out St V Bool) = _
    simp
  unfold monthOf monthT
  refine (b_is (V.str (Email.lower mm)) _ (by rfl)).trans ((b_ok _ (inM _ s)).trans ?_)
  by_cases a : Email.lower mm ∈ monthNames
  · simp only [a, decide_true, ite_true]; rfl
  · simp only [a, decide_false, Bool.false_eq_true, ite_false]
    refine (b_is (V.str (Email.lower dd)) _ (by rfl)).trans ((b_ok _ (inM _ s)).trans ?_)
    by_cases b : Email.lower dd ∈ monthNames
    · simp only [b, decide_true, ite_true]; rfl
    · simp only [b, decide_false, Bool.false_eq_true, ite_false]; rfl

theorem r_monthNo (mm : PStr) (s : St) : monthNo D (.str mm) s = (.ok (.int (monthN mm)), s) := by
  unfold monthNo monthN
  refine (b_is (V.int (monthNames.idxOf mm)) _ (by rfl)).trans ((b_is (V.int ((monthNames.idxOf mm : Int) + 1)) _ (by rfl)).trans ?_)
  refine (b_is (decide ((monthNames.idxOf mm : Int) + 1 > 12)) _ (by rfl)).trans ?_
  by_cases a : (monthNames.idxOf mm : Int) + 1 > 12
  · simp only [a, decide_true, ite_true]; rfl
  · simp only [a, decide_false, Bool.false_eq_true, ite_false]; rfl

theorem r_year (yy tm tz : PStr) (hy : yy ≠ []) (ht : tm ≠ []) (s : St) :
    yearOf D (.str yy) (.str tm) (.str tz) s = (.ok ((yearT yy tm tz).map fun p => (.str p.1, .str p.2.1, .str p.2.2)), s) := by
  unfold yearOf yearT
  refine (b_is (V.int (findI 58 yy)) _ (by rfl)).trans ((b_is (decide (findI 58 yy > 0)) _ (by rfl)).trans ?_)
  have main (yy tm : PStr) (hy : yy ≠ []) (ht : tm ≠ []) :
      let last (y : V) (there : Bool) : JM St V (Option (V × V × V)) :=
        if there = true then D.op .item [y, D.int 0] >>= fun a => D.op (.meth "isdigit") [a] >>= fun a => D.truth a >>= fun dig =>
          cutComma D (.str tm) >>= fun tm => pure (some ((if dig = true then (y, V.str tz) else (.str tz, y)).1, tm, (if dig = true then (y, V.str tz) else (.str tz, y)).2))
        else pure none
      let mid (comma : Bool) (y : V) : JM St V (Option (V × V × V)) := if comma = true then D.truth y >>= last y else pure true >>= last y
      (endsComma D (.str yy) >>= fun comma => if comma = true then D.op .slice [.str yy, D.none, D.int (-1)] >>= mid comma else pure (.str yy) >>= mid comma) s =
      (.ok ((if commaT yy = [] then none else if Email.isdigitStr [(commaT yy).headD 0] = true then some (commaT yy, commaT tm, tz)
        else some (tz, commaT tm, commaT yy)).map fun p => (.str p.1, .str p.2.1, .str p.2.2)), s) := by
    intro last mid
    have rest (y : PStr) (hy : y ≠ []) : (D.op .item [.str y, D.int 0] >>= fun a => D.op (.meth "isdigit") [a] >>= fun a => D.truth a >>= fun dig =>
        cutComma D (.str tm) >>= fun tm => pure (some ((if dig = true then (V.str y, V.str tz) else (.str tz, .str y)).1, tm, (if dig = true then (V.str y, V.str tz) else (.str tz, .str y)).2))) s =
        (.ok ((if Email.isdigitStr [y.headD 0] = true then some (y, commaT tm, tz) else some (tz, commaT tm, y)).map fun p => (.str p.1, .str p.2.1, .str p.2.2)), s) := by
      obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hy
      have i0 : D.op .item [.str (c :: r), .int 0] s = (.ok (.str [c]), s) := by
        show itemAt ((c :: r).map fun c => .str [c]) ((0 : Nat) : Int) "string" s = _
        rw [itemAt_ok _ 0 (by simp) (by decide)]; rfl
      refine (b_ok _ i0).trans ((b_is (V.bool (Email.isdigitStr [c])) _ (by rfl)).trans ((b_is (Email.isdigitStr [c]) _ (by rfl)).trans ((b_ok _ (d_comma tm ht s)).trans ?_)))
      show _ = ((Except.ok ((if Email.isdigitStr [c] = true then some (c :: r, commaT tm, tz) else some (tz, commaT tm, c :: r)).map fun p : PStr × PStr × PStr => (V.str p.1, V.str p.2.1, V.str p.2.2)), s) : Out St V _)
      generalize Email.isdigitStr [c] = dg
      cases dg <;> rfl
    refine (b_ok _ (d_ends yy hy s)).trans ?_
    by_cases c : yy.getLast? = some 44
    · have e : commaT yy = pySlice yy 0 (-1) := by unfold commaT; rw [if_pos c]
      simp only [c, decide_true, ite_true, e]
      refine (b_is (V.str (pySlice yy 0 (-1))) _ (by rfl)).trans ((b_is (decide (pySlice yy 0 (-1) ≠ [])) _ (by rfl)).trans ?_)
      by_cases n : pySlice yy 0 (-1) = []
      · simp only [last, n, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true]; rfl
      · simp only [last, n, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false]; exact rest _ n
    · have e : commaT yy = yy := by unfold commaT; rw [if_neg c]
      simp only [c, decide_false, Bool.false_eq_true, ite_false, e, hy]
      refine (b_is (V.str yy) _ (by rfl)).trans ((b_is true _ (by rfl)).trans ?_)
      simp only [last, ite_true]; exact rest _ hy
  by_cases a : findI 58 yy > 0
  · simp only [a, decide_true, ite_true]; exact main tm yy ht hy
  · simp only [a, decide_false, Bool.false_eq_true, ite_false]; exact main yy tm hy ht

def tupV (p : PStr × PStr × V) : V × V × V := (.str p.1, .str p.2.1, p.2.2)

theorem r_parts {k : Nat} {l : List PStr} {s : St} (h : Cell k (texts l) s) (tss : V) (o : Option (PStr × PStr × V)) (m : JM St V (Option (V × V × V)))
    (hm : Runs m s fun r _ => r = o.map tupV) : Runs (lenIs D (.it k) 2 >>= fun c => if c = true then two D (.it k) tss else lenIs D (.it k) 3 >>= fun c =>
      if c = true then three D (.it k) else m) s fun r _ => r = (partsT l tss o).map tupV := by
  have un (n : Nat) (hn : l.length = n) : D.unpack n (.it k) s = (.ok (fun i => (texts l).getD i .none), s) := by
    show (cell k >>= fun l => ckUnpackSeq n l) s = _
    refine (b_ok _ (d_cell h)).trans ?_
    unfold ckUnpackSeq; rw [if_pos (by simpa using hn)]; rfl
  unfold partsT
  refine Runs.test (P := ((texts l).length : Int) = 2) (d_lenIs h 2) (fun c => ?_) fun c => ?_
  · rw [List.length_map] at c
    have c : l.length = 2 := by omega
    rw [if_pos c]
    refine Runs.step (un 2 c) (Runs.pure ?_)
    match l, c with
    | [a, b], _ => rfl
  rw [List.length_map] at c
  rw [if_neg (by omega)]
  refine Runs.test (P := ((texts l).length : Int) = 3) (d_lenIs h 3) (fun c => ?_) fun c => ?_
  · rw [List.length_map] at c
    have c : l.length = 3 := by omega
    rw [if_pos c]
    refine Runs.step (un 3 c) (Runs.pure ?_)
    match l, c with
    | [a, b, d], _ => rfl
  · rw [List.length_map] at c
    rw [if_neg (by omega)]; exact hm

theorem r_time (tm : PStr) (s : St) : Runs (timeOf D (.str tm)) s fun r _ => r = (timeT tm).map tupV := by
  unfold timeOf timeT
  obtain ⟨k, s1, e, h⟩ := d_split tm 58 s
  refine Runs.step e ?_
  generalize splitCh 58 tm = l at h ⊢
  refine r_parts h (.str (cs "0")) _ _ ?_
  have dot : oneDot D (.it k) s1 = (.ok (decide (l.length = 1 ∧ 46 ∈ l.getD 0 [])), s1) := by
    unfold oneDot
    refine (b_ok _ (d_lenIs h 1)).trans ?_
    rw [List.length_map]
    by_cases c : l.length = 1
    · simp only [show (l.length : Int) = 1 by omega, c, decide_true, ite_true, true_and]
      refine (b_ok _ (d_item h 0 (by omega) (by decide))).trans ?_
      show ((.ok (findT [46] (l.getD 0 [])).isSome, s1) : Out St V Bool) = _
      rw [find1P]; simp
    · simp only [show ¬(l.length : Int) = 1 by omega, c, decide_false, Bool.false_eq_true, ite_false, false_and]; rfl
  refine Runs.test dot (fun c => ?_) fun c => ?_
  · rw [if_pos c]
    refine Runs.step (d_item h 0 (by omega) (by decide)) ?_
    obtain ⟨j, s2, e, h2⟩ := d_split (l.getD 0 []) 46 s1
    refine Runs.step e ?_
    exact r_parts h2 (.int 0) none _ (Runs.pure rfl)
  · rw [if_neg c]; exact Runs.pure rfl

theorem d_int (t : PStr) (s : St) : g D "int" [.str t] s = match intT t with
    | some i => (.ok (.int i), s)
    | none => (.error (.py (.valueError "invalid literal for int() with base 10")), s) := by
  have : g D "int" [.str t] s = ((match intT t with
    | some i => pure (.int i)
    | none => raise (.py (.valueError "invalid literal for int() with base 10")) : JM St V V) >>= own) s := by
    show (dtCall (fun _ _ => outside) (.glob "int") [.str t] >>= own) s = _
    match t with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  rw [this]
  cases intT t <;> rfl
theorem d_intV (v : V) (h : (∃ t, v = .str t) ∨ v = .int 0) (s : St) : g D "int" [v] s = match intV v with
    | some i => (.ok (.int i), s)
    | none => (.error (.py (.valueError "invalid literal for int() with base 10")), s) := by
  rcases h with ⟨t, rfl⟩ | rfl
  · exact d_int t s
  · rfl

def intsT (yy dd thh tmm : PStr) (tss : V) : Option (Int × Int × Int × Int × Int) := do
  let yy ← intT yy
  let dd ← intT dd
  let thh ← intT thh
  let tmm ← intT tmm
  let tss ← intV tss
  some (yy, dd, thh, tmm, tss)

theorem r_ints (yy dd thh tmm : PStr) (tss : V) (h : (∃ t, tss = .str t) ∨ tss = .int 0) (s : St) :
    intsOf D (.str yy) (.str dd) (.str thh) (.str tmm) tss s =
      (.ok ((intsT yy dd thh tmm tss).map fun p => (.int p.1, .int p.2.1, .int p.2.2.1, .int p.2.2.2.1, .int p.2.2.2.2)), s) := by
  unfold intsOf intsT tryX
  simp only [bind_run, d_int, d_intV tss h]
  cases intT yy with
  | none => rfl
  | some a => cases intT dd with
    | none => rfl
    | some b => cases intT thh with
      | none => rfl
      | some c => cases intT tmm with
        | none => rfl
        | some d => cases intV tss <;> rfl

theorem r_century (y : Int) (s : St) : century D (.int y) s = (.ok (.int (centuryT y)), s) := by
  unfold century centuryT
  refine (b_is (decide (y < 100)) _ (by rfl)).trans ?_
  by_cases a : y < 100
  · simp only [a, decide_true, ite_true]
    refine (b_is (decide (y > 68)) _ (by rfl)).trans ?_
    by_cases b : y > 68
    · simp only [b, decide_true, ite_true]; rfl
    · simp only [b, decide_false, Bool.false_eq_true, ite_false]; rfl
  · simp only [a, decide_false, Bool.false_eq_true, ite_false]; rfl

theorem r_zone (tz : PStr) (s : St) : zoneOf D (.str tz) s = (.ok (offV (zoneT tz)), s) := by
  unfold zoneOf zoneT
  refine (b_is (V.str (upperT tz)) _ (by rfl)).trans ?_
  show _ = ((Except.ok (offV (match zones.find? fun p => p.1 = upperT tz with
    | some p => some p.2
    | none => match intT (upperT tz) with
      | some i => if i = 0 ∧ [45].isPrefixOf (upperT tz) = true then none else some i
      | none => none)), s) : Out St V V)
  generalize upperT tz = u
  have h1 : inB D (.str u) (.glob "_timezones") s = (.ok (zones.any fun p => p.1 = u), s) := rfl
  refine (b_ok _ h1).trans ?_
  have h2 : (zones.any fun p => p.1 = u) = (zones.find? fun p => p.1 = u).isSome := by
    induction zones with
    | nil => rfl
    | cons a l ih => by_cases h : a.1 = u <;> simp [h, ih]
  rw [h2]
  have h3 : D.op .item [.glob "_timezones", .str u] s = (match zones.find? fun p => p.1 = u with
    | some p => pure (.int p.2)
    | none => outside : JM St V V) s := rfl
  generalize (zones.find? fun p => p.1 = u) = z at h3 ⊢
  cases z with
  | some p =>
    simp only [Option.isSome_some, ite_true]; exact h3
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have h4 : tryX (g D "int" [.str u]) (D.excIs "ValueError") (fun _ => pure D.none) s = (.ok (offV (intT u)), s) := by
      unfold tryX; rw [d_int]; cases intT u <;> rfl
    refine (b_ok _ h4).trans ?_
    cases intT u with
    | none =>
      refine (b_is false _ (by rfl)).trans ?_
      rfl
    | some i =>
      have h5 : minusZero D (.int i) (.str u) s = (.ok (decide (i = 0 ∧ [45].isPrefixOf u = true)), s) := by
        unfold minusZero
        refine (b_is (decide (i = 0)) _ (by rfl)).trans ?_
        by_cases c : i = 0
        · simp only [c, decide_true, ite_true, true_and, Bool.decide_eq_true]; rfl
        · simp only [c, decide_false, Bool.false_eq_true, ite_false, false_and]; rfl
      refine (b_ok _ h5).trans ?_
      by_cases c : i = 0 ∧ [45].isPrefixOf u = true
      · simp only [c, and_self, decide_true, ite_true]; rfl
      · simp only [c, decide_false, Bool.false_eq_true, ite_false]; rfl

theorem r_seconds (o : Option Int) (s : St) : seconds D (offV o) s = (.ok (offV (o.map secondsT)), s) := by
  unfold seconds
  cases o with
  | none => rfl
  | some i =>
    refine (b_is (decide (i ≠ 0)) _ (by rfl)).trans ?_
    by_cases z : i = 0
    · subst z; rfl
    · simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
      refine (b_is (decide (i < 0)) _ (by rfl)).trans ?_
      by_cases c : i < 0
      · simp only [c, decide_true, ite_true]
        show ((.ok (.int (-1 * ((-i).fdiv 100 * 3600 + (-i).fmod 100 * 60))), s) : Out St V V) = _
        simp [offV, secondsT, c]
      · simp only [c, decide_false, Bool.false_eq_true, ite_false]
        show ((.ok (.int (1 * (i.fdiv 100 * 3600 + i.fmod 100 * 60))), s) : Out St V V) = _
        simp [offV, secondsT, c]

/-! ### No field is empty where a character of it is read -/

theorem words_eq (x : Nat) (t : PStr) : wordsT (x :: t) = if UnicodeObj.isSpace x then wordsT t else match t with
    | [] => [[x]]
    | y :: _ => if UnicodeObj.isSpace y then [x] :: wordsT t else match wordsT t with
      | [] => [[x]]
      | l :: r => (x :: l) :: r := by rw [wordsT.eq_def]; rfl
theorem words_ne : ∀ (t : PStr), ∀ w ∈ wordsT t, w ≠ []
  | [], _, h => nomatch h
  | x :: t, w, h => by
    have ih := words_ne t
    rw [words_eq] at h
    split at h
    · exact ih w h
    · split at h
      · rw [List.mem_singleton.1 h]; simp
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · simp
          · exact ih w h
        · split at h
          · rw [List.mem_singleton.1 h]; simp
          · rename_i e
            rcases List.mem_cons.1 h with rfl | h
            · simp
            · exact ih w (e ▸ List.mem_cons_of_mem _ h)

theorem slice_ne {t : PStr} {i : Int} (h0 : 0 ≤ i) (h1 : i < t.length) : pySlice t i t.length ≠ [] := by
  intro e
  have := congrArg List.length e
  have a : sliceBound t.length i = i.toNat := by unfold sliceBound; rw [if_neg (by omega)]; omega
  have b : sliceBound t.length (t.length : Int) = t.length := by unfold sliceBound; rw [if_neg (by omega)]; omega
  simp only [pySlice, a, b, List.length_take, List.length_drop, List.length_nil] at this
  omega
theorem slice0_ne {t : PStr} {i : Int} (h0 : 0 < i) (h1 : i < t.length) : pySlice t 0 i ≠ [] := by
  intro e
  have := congrArg List.length e
  have a : sliceBound t.length i = i.toNat := by unfold sliceBound; rw [if_neg (by omega)]; omega
  have b : sliceBound t.length 0 = 0 := by unfold sliceBound; rw [if_neg (by omega)]; omega
  simp only [pySlice, a, b, List.length_take, List.length_drop, List.length_nil] at this
  omega

theorem find_lt (c : Nat) : ∀ (t : PStr) (i : Nat), findT [c] t = some i → i < t.length
  | [], i, h => by simp [findT] at h
  | x :: t, i, h => by
    rw [findT] at h
    split at h
    · cases h; simp
    · cases e : findT [c] t with
      | none => rw [e] at h; cases h
      | some j => rw [e] at h; cases h; have := find_lt c t j e; simp; omega
theorem findI_lt (c : Nat) (t : PStr) (h : 0 < findI c t) : findI c t < t.length := by
  unfold findI at h ⊢
  cases e : findT [c] t with
  | none => rw [e] at h; exact absurd h (by decide)
  | some i => have := find_lt c t i e; simp only; omega
theorem place_lt (t : PStr) (h : 0 < zonePlace t) : zonePlace t < t.length := by
  unfold zonePlace at h ⊢; split at h <;> rename_i c
  · rw [if_pos c]; exact findI_lt _ _ h
  · rw [if_neg c]; exact findI_lt _ _ h

theorem day_ne {w : List PStr} (h : ∀ x ∈ w, x ≠ []) : ∀ x ∈ dayT w, x ≠ [] := by
  cases w with
  | nil => exact fun _ x => nomatch x
  | cons x r =>
    rw [dayT_cons]
    split
    · exact fun y hy => h y (List.mem_cons_of_mem _ hy)
    · rename_i c
      split
      · rename_i i
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · refine slice_ne (by omega) ?_
          have lt := Path.rfind_lt 44 x
          have get := Path.rfind_get 44 x i
          refine Decidable.byContradiction fun n => c (.inl ?_)
          have e : Path.rfind 44 x = x.length - 1 := by omega
          have hx : x ≠ [] := h x (List.mem_cons_self ..)
          have hp : 0 < x.length := List.length_pos_iff.2 hx
          rw [e, show ((x.length : Int) - 1).toNat = x.length - 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at get
          have g : x.getLast hx = 44 := by rw [List.getLast_eq_getElem]; exact get
          rw [List.isSuffixOf_iff_suffix]
          exact ⟨x.dropLast, by rw [← g]; exact List.dropLast_concat_getLast hx⟩
        · exact h y (List.mem_cons_of_mem _ hy)
      · exact h

/-- The time, the fourth field, is not empty. -/
theorem time_ne {w : List PStr} (h : ∀ x ∈ w, x ≠ []) (hl : ¬ (cutZone (dashT w)).length < 5) : (cutZone (dashT w)).getD 3 [] ≠ [] := by
  have at3 {l : List PStr} (h : ∀ x ∈ l, x ≠ []) (hl : 3 < l.length) : l.getD 3 [] ≠ [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact h _ (List.getElem_mem hl)
  unfold dashT at hl ⊢
  by_cases c : w.length = 3
  · match w, c with
    | [a, b, d], _ =>
      simp only [List.length_cons, List.length_nil, ite_true] at hl ⊢
      by_cases c : (splitCh 45 ([a, b, d].getD 0 [])).length = 3
      · match hs : splitCh 45 ([a, b, d].getD 0 []), c with
        | [p, q, r], _ =>
          simp only [hs, List.length_cons, List.length_nil, ite_true]
          exact h b (by simp)
      · simp only [c, ite_false] at hl ⊢
        exact absurd (by decide : 3 < 5) (by simpa [cutZone] using hl)
  · rw [if_neg c] at hl ⊢
    unfold cutZone at hl ⊢
    by_cases c4 : w.length = 4
    · rw [if_pos c4] at hl ⊢
      have ht := at3 h (by omega)
      match w, c4 with
      | [a, b, d, t], _ =>
        simp only
        split
        · rename_i z; exact slice0_ne z (place_lt _ z)
        · exact ht
    · rw [if_neg c4] at hl ⊢
      exact at3 h (by omega)

/-! ### Every lower case form has a character -/

theorem fold_ne (f : List Nat → Nat → List Nat → List Nat) (hf : ∀ b c a, f b c a ≠ []) : ∀ (s b : List Nat) (o : UnicodeObj.CaseOut),
    (s ≠ [] ∨ o.res ≠ []) → (UnicodeObj.mapLoop f b s o).res ≠ []
  | [], _, _, h => h.resolve_left fun x => x rfl
  | c :: cs, b, o, _ => by
    rw [UnicodeObj.mapLoop]
    refine fold_ne f hf cs _ _ (.inr ?_)
    simp only [UnicodeObj.emit]
    exact fun e => hf b c cs (List.append_eq_nil_iff.1 e).2

theorem low_ne (c : Nat) : UnicodeObj.toLowerFull c ≠ [] := by
  by_cases h : c ≤ UnicodeObj.maxUnicode
  · intro e
    have := (UnicodeObj.charFact_case h).1
    rw [e] at this
    exact absurd this (by decide)
  · have hm : UnicodeObj.maxUnicode = 0x10FFFF := rfl
    have r : UnicodeObj.gettyperecord c = UnicodeObj.recordAt 0 := by
      unfold UnicodeObj.gettyperecord; simp only [show c ≥ 0x110000 by omega, ite_true]
    rw [UnicodeObj.toLowerFull_eq, r, UnicodeObj.fullOf, if_neg (by decide)]
    simp
theorem lower_ne {t : PStr} (h : t ≠ []) : Email.lower t ≠ [] := by
  refine fold_ne _ (fun b c a => ?_) t [] _ (.inl h)
  simp only [ite_true, UnicodeObj.lowerUcs4]
  split
  · simp
  · exact low_ne c

/-! ### The body -/

theorem month_ne {dd mm : PStr} (hd : dd ≠ []) (hm : mm ≠ []) {p : PStr × PStr} (h : monthT dd mm = some p) : p.1 ≠ [] := by
  unfold monthT at h
  split at h
  · cases h; exact hd
  · split at h
    · cases h; exact lower_ne hm
    · cases h
theorem comma_or {t : PStr} : commaT t = t ∨ t.getLast? = some 44 := by
  unfold commaT; split
  · rename_i h; exact .inr h
  · exact .inl rfl
theorem partsT_tss {l : List PStr} {v : V} {o : Option (PStr × PStr × V)} (hv : (∃ t, v = .str t) ∨ v = .int 0)
    (ho : ∀ p, o = some p → (∃ t, p.2.2 = .str t) ∨ p.2.2 = .int 0) {p : PStr × PStr × V} (h : partsT l v o = some p) : (∃ t, p.2.2 = .str t) ∨ p.2.2 = .int 0 := by
  unfold partsT at h
  split at h
  · cases h; exact hv
  · split at h
    · cases h; exact .inl ⟨_, rfl⟩
    · exact ho p h
theorem timeT_tss {tm : PStr} {p : PStr × PStr × V} (h : timeT tm = some p) : (∃ t, p.2.2 = .str t) ∨ p.2.2 = .int 0 := by
  refine partsT_tss (.inl ⟨_, rfl⟩) (fun q hq => ?_) h
  split at hq
  · exact partsT_tss (.inr rfl) (fun _ e => by cases e) hq
  · cases hq

theorem r_body (dd mm yy tm tz : PStr) (ht : tm ≠ []) (s : St) :
    Runs (dateBody D (.str dd) (.str mm) (.str yy) (.str tm) (.str tz)) s fun v _ => v = dateR (bodyT dd mm yy tm tz) := by
  unfold dateBody
  have all : allTrue D (.str dd) (.str mm) (.str yy) s = (.ok (decide (¬ (dd = [] ∨ mm = [] ∨ yy = []))), s) := by
    unfold allTrue
    refine (b_is (decide (dd ≠ [])) _ (by rfl)).trans ?_
    by_cases a : dd = []
    · simp only [a, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, true_or]; rfl
    simp only [a, ne_eq, not_false_eq_true, decide_true, ite_true, false_or]
    refine (b_is (decide (mm ≠ [])) _ (by rfl)).trans ?_
    by_cases b : mm = []
    · simp only [b, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, true_or]; rfl
    simp only [b, ne_eq, not_false_eq_true, decide_true, ite_true, false_or]; rfl
  refine Runs.test all (fun c => ?_) fun c => ?_
  · have hd : dd ≠ [] := fun e => c (.inl e)
    have hm : mm ≠ [] := fun e => c (.inr (.inl e))
    have hy : yy ≠ [] := fun e => c (.inr (.inr e))
    have eB : bodyT dd mm yy tm tz = (monthT dd mm).bind fun p => (yearT yy tm tz).bind fun q => (timeT q.2.1).bind fun r =>
        (intsT q.1 (commaT p.1) r.1 r.2.1 r.2.2).map fun i => (centuryT i.1, monthN p.2, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2, (zoneT q.2.2).map secondsT) := by
      unfold bodyT intsT; rw [if_neg c]
      cases monthT dd mm with
      | none => rfl
      | some p => cases yearT yy tm tz with
        | none => rfl
        | some q => simp only [Option.bind_eq_bind, Option.bind_some]; cases timeT q.2.1 with
          | none => rfl
          | some r => simp only [Option.bind_some]; cases intT q.1 with
            | none => rfl
            | some a => cases intT (commaT p.1) with
              | none => rfl
              | some b => cases intT r.1 with
                | none => rfl
                | some c => cases intT r.2.1 with
                  | none => rfl
                  | some d => cases intV r.2.2 <;> rfl
    rw [eB]
    refine Runs.step (r_month dd mm s) ?_
    cases hM : monthT dd mm with
    | none => exact Runs.pure rfl
    | some p =>
      have hp := month_ne hd hm hM
      refine Runs.step (r_monthNo p.2 s) ?_
      refine Runs.step (d_comma p.1 hp s) ?_
      refine Runs.step (r_year yy tm tz hy ht s) ?_
      cases yearT yy tm tz with
      | none => exact Runs.pure rfl
      | some q =>
        refine (r_time q.2.1 s).bind fun r s1 e => ?_
        subst e
        cases hT : timeT q.2.1 with
        | none => exact Runs.pure (by simp only [Option.bind_some, hT]; rfl)
        | some r =>
          refine Runs.step (r_ints q.1 (commaT p.1) r.1 r.2.1 r.2.2 (timeT_tss hT) s1) ?_
          simp only [Option.bind_some, hT]
          cases intsT q.1 (commaT p.1) r.1 r.2.1 r.2.2 with
          | none => exact Runs.pure rfl
          | some i =>
            refine Runs.step (r_century i.1 s1) ?_
            refine Runs.step (r_zone q.2.2 s1) ?_
            refine Runs.step (r_seconds (zoneT q.2.2) s1) ?_
            exact Runs.pure rfl
  · have c : dd = [] ∨ mm = [] ∨ yy = [] := Decidable.not_not.1 c
    unfold bodyT; rw [if_pos c]; exact Runs.pure rfl

/-- `_parsedate_tz(t)` for a text. -/
theorem r_date (t : PStr) (s : St) : Runs (parsedateTzP D (.str t)) s fun v _ => v = dateR (dateT t) := by
  unfold parsedateTzP
  refine Runs.test (P := t ≠ []) rfl (fun _ => ?_) fun e => ?_
  · obtain ⟨k, s1, e, h⟩ := d_new (texts (wordsT t)) s
    have e : D.op (.meth "split") [.str t] s = (.ok (.it k), s1) := by
      show newIter (V.chain (texts (wordsT t))).items s = _
      rw [items_chain, e]
    refine Runs.step e ?_
    have tr : D.truth (.it k) s1 = (.ok (decide (wordsT t ≠ [])), s1) := by
      show (cell k >>= fun l => pure (decide (l ≠ []))) s1 = _
      refine (b_ok _ (d_cell h)).trans ?_
      cases wordsT t <;> rfl
    unfold dateT
    refine Runs.test tr (fun c => ?_) fun c => ?_
    · rw [if_neg c]
      obtain ⟨x, r, hw⟩ := List.exists_cons_of_ne_nil c
      have ne := words_ne t
      rw [hw] at h ne
      refine (r_day h).bind fun _ s2 h2 => ?_
      refine (r_dash h2).bind fun v s3 ⟨j, hv, h3⟩ => ?_
      subst hv
      refine (r_cut h3).bind fun _ s4 h4 => ?_
      rw [hw]
      have nt := time_ne (day_ne ne)
      generalize cutZone (dashT (dayT (x :: r))) = w at h4 nt
      refine Runs.step (d_len h4) ?_
      rw [List.length_map]
      refine Runs.test (P := (w.length : Int) < 5) rfl (fun c => ?_) fun c => ?_
      · simp only [show w.length < 5 by omega, ite_true]; exact Runs.pure rfl
      · have c : ¬ w.length < 5 := by omega
        simp only [c, ite_false]
        obtain ⟨m, s5, e5, h5⟩ := d_new (texts (w.take 5)) s4
        have sl : D.op .slice [.it j, .none, .int 5] s4 = (.ok (.it m), s5) := by
          show (cell j >>= fun l => newIter (cut l 0 5)) s4 = _
          refine (b_ok _ (d_cell h4)).trans ?_
          rw [← e5]; congr 1
          have a : sliceBound (texts w).length 5 = 5 := by unfold sliceBound; rw [if_neg (by decide), List.length_map]; omega
          have b : sliceBound (texts w).length 0 = 0 := by unfold sliceBound; rw [if_neg (by decide)]; simp
          unfold cut; rw [a, b]; simp [texts]
        refine Runs.step sl ?_
        have un : D.unpack 5 (.it m) s5 = (.ok (fun i => (texts (w.take 5)).getD i .none), s5) := by
          show (cell m >>= fun l => ckUnpackSeq 5 l) s5 = _
          refine (b_ok _ (d_cell h5)).trans ?_
          unfold ckUnpackSeq; rw [if_pos (by simp; omega)]; rfl
        refine Runs.step un ?_
        match w, c, nt with
        | a :: b :: d :: e :: f :: rest, c, nt => exact r_body a b d e f (nt c) s5
        | [], c, _ => exact absurd (by simp) c
        | [_], c, _ => exact absurd (by simp) c
        | [_, _], c, _ => exact absurd (by simp) c
        | [_, _, _], c, _ => exact absurd (by simp) c
        | [_, _, _, _], c, _ => exact absurd (by simp) c
    · rw [if_pos (Decidable.not_not.1 c)]; exact Runs.pure rfl
  · have : t = [] := Decidable.not_not.1 e
    subst this; exact Runs.pure rfl

/-! ### `parsedate_tz` and `parsedate` -/

/-- The nine items and the offset, 0 for None. -/
def tupleT : Option Date → V
  | none => .none
  | some d => .tup (.chain (dateV (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, some (d.2.2.2.2.2.2.getD 0))))
def tuple9 : Option Date → V
  | none => .none
  | some d => .tup (.chain ((dateV d).take 9))

theorem r_date1 (t : PStr) (s : St) : Runs (parsedateTz1P dtQ1 (.str t)) s fun v _ => v = tupleT (dateT t) := by
  obtain ⟨v, s1, e, hv⟩ := r_date t s
  subst hv
  unfold parsedateTz1P
  have c : g dtQ1 "_parsedate_tz" [.str t] s = own (snapL s1 (dateR (dateT t))) s1 := by
    show ((fun s => match parsedateTzP dtQ0 (.str t) s with | (.ok v, s) => (.ok (snapL s v), s) | r => r) >>= own) s = _
    exact b_ok (s' := s1) (a := snapL s1 (dateR (dateT t))) own (by show (match parsedateTzP dtQ0 (.str t) s with | (.ok v, s) => ((Except.ok (snapL s v), s) : Out St V V) | r => r) = _; rw [e])
  clear e
  generalize dateT t = o at c ⊢
  cases o with
  | none => exact Runs.step (a := .none) (s' := s1) (c.trans rfl) ⟨_, _, rfl, rfl⟩
  | some d =>
    obtain ⟨k, s2, e2, h2⟩ := d_new (dateV d) s1
    refine Runs.step (a := .it k) (s' := s2) (c.trans ?_) ?_
    · show newIter (V.chain (dateV d)).items s1 = _
      rw [items_chain, e2]
    have cl := d_cell h2
    refine Runs.test (P := True) ?_ (fun _ => ?_) fun x => absurd trivial x
    · show (cell k >>= fun l => pure (decide (l ≠ []))) s2 = _
      exact (b_ok _ cl).trans rfl
    have i9 : dtQ1.op .item [.it k, .int 9] s2 = (.ok (offV d.2.2.2.2.2.2), s2) := by
      show (cell k >>= fun l => itemAt l 9 "list") s2 = _
      refine (b_ok _ cl).trans ?_
      exact itemAt_ok (dateV d) 9 (by simp [dateV]) (by decide) "list" s2
    refine Runs.step i9 ?_
    have tup (l : List V) (s : St) (h : Cell k l s) : g dtQ1 "tuple" [.it k] s = (.ok (.tup (.chain l)), s) := by
      show ((.ok (.tup (.chain (s.its.getD k []))), s) : Out St V V) = _
      rw [h.get]
    obtain ⟨a1, a2, a3, a4, a5, a6, o⟩ := d
    cases o with
    | some i => exact Runs.of (tup _ s2 h2) rfl
    | none =>
      obtain ⟨s3, e3, h3⟩ := d_put h2 (dateV (a1, a2, a3, a4, a5, a6, some 0))
      refine Runs.step (a := .none) (s' := s3) ?_ (Runs.of (tup _ s3 h3) rfl)
      show (cell k >>= fun l => if 0 ≤ (9 : Int) ∧ (9 : Int) < l.length then putCell k (l.set (9 : Int).toNat (.int 0)) else raise (.py (.indexError "list assignment index out of range"))) s2 = _
      refine (b_ok _ cl).trans ?_
      exact e3

theorem r_date9 (t : PStr) (s : St) : Runs (parsedateP dtQ (.str t)) s fun v _ => v = tuple9 (dateT t) := by
  obtain ⟨v, s1, e, hv⟩ := r_date1 t s
  subst hv
  unfold parsedateP
  have c : g dtQ "parsedate_tz" [.str t] s = own (tupleT (dateT t)) s1 := b_ok (m := parsedateTz1P dtQ1 (.str t)) own e
  clear e
  generalize dateT t = o at c ⊢
  cases o with
  | none => exact Runs.step (a := .none) (s' := s1) (c.trans rfl) ⟨_, _, rfl, rfl⟩
  | some d =>
    refine Runs.step (a := tupleT (some d)) (s' := s1) (c.trans rfl) ?_
    exact ⟨_, _, rfl, rfl⟩

end PyLean.TextLibs.Em
