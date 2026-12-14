import PyLean.TextLibs.DifflibHtml

/-!
`HtmlDiff._convert_flags` (`Lib/difflib.py:1948-1993`): the whole body, declaratively, for every flag
list and every int or float `numlines`.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

/-- `if flag:` for a flag of `_collect_lines` (`True`, `False` or `None`). -/
def fTrue (f : Option Bool) : Bool := f == some true

/-- Where the changes start: the indices of a true flag whose predecessor is not true. -/
def chgStarts (fl : List (Option Bool)) : List Nat :=
  (List.range fl.length).filter fun j => fTrue (fl.getD j none) && !(j > 0 && fTrue (fl.getD (j - 1) none))

/-- The index `max([0, s - numlines])` lands on in a list of length `len`, or what refuses it: for an int,
`max(0, s - numlines)`, refused past `sys.maxsize` (`cannot fit`) and past the end; for a float, refused
when the float `s - numlines` is `> 0`, else `0`. -/
def anchorOf (numlines : NumL) (len s : Nat) : Py Nat :=
  match numlines with
  | .int n =>
    let j := max 0 ((s : Int) - n)
    if j > 9223372036854775807 then .error (.indexError "cannot fit 'int' into an index-sized integer")
    else if j.toNat < len then .ok j.toNat
    else .error (.indexError "list assignment index out of range")
  | .float x =>
    if F64.lt (F64.ofInt 0) (F64.sub (F64.ofInt s) x) then
      .error (.typeError "list indices must be integers or slices, not float")
    else .ok 0

/-- The last position of `j` in `as`. -/
def lastPos : List Nat → Nat → Option Nat
  | [], _ => none
  | a :: as, j =>
    match lastPos as j with
    | some k => some (k + 1)
    | none => if a = j then some 0 else none

def idText (tp : Str) (k : Nat) : Str := toStr " id=\"difflib_chg_" ++ tp ++ [95] ++ num k ++ toStr "\""
def nText (tp : Str) (k : Nat) : Str := toStr "<a href=\"#difflib_chg_" ++ tp ++ [95] ++ num k ++ toStr "\">n</a>"
def fText (tp : Str) : Str := toStr "<a href=\"#difflib_chg_" ++ tp ++ toStr "_0\">f</a>"
def tText (tp : Str) : Str := toStr "<a href=\"#difflib_chg_" ++ tp ++ toStr "_top\">t</a>"

/-- `_convert_flags(fromlist, tolist, flaglist, context, numlines)` for every `HtmlDiff` state, every list,
every `context` truth value and every int or float `numlines`:
* without `_prefix`, the `AttributeError`;
* an empty `flaglist` gives one `False` flag, no anchor, the `top` link, and the one-cell lists
  `No Differences Found` (with `context`) or `Empty File`;
* else, with `s_0 < s_1 < ...` the change starts (a true flag after a flag that is not true, or first),
  the first `s_k` whose anchor index `max([0, s_k - numlines])` is refused raises that; otherwise
  the lists come back unchanged with `next_id` of the same length holding at each index `j` the anchor
  `difflib_chg_<to>_<k>` of the last change `k` whose anchor index is `j` (later changes overwrite) and
  `''` elsewhere, and `next_href` holding the `top` link at the last change start (at `0` with no
  change), else the `first` link at `0` when the first flag is not true, else at `s_k` the link to
  change `k + 1`, else `''`. -/
def ConvertFlagsBody : Prop :=
  ∀ (h : HD) (fromlist tolist : List (Option Str)) (fl : List (Option Bool)) (context : Bool) (numlines : NumL),
    convertFlags h fromlist tolist fl context numlines =
      match h.pfx with
      | none => .error (.named "AttributeError" "'HtmlDiff' object has no attribute '_prefix'")
      | some (_, tp) =>
        if fl = [] then
          let l : List (Option Str) :=
            [some (toStr (if context then "<td></td><td>&nbsp;No Differences Found&nbsp;</td>"
              else "<td></td><td>&nbsp;Empty File&nbsp;</td>"))]
          .ok (l, l, [some false], [tText tp], [[]])
        else
          match (chgStarts fl).mapM (anchorOf numlines fl.length) with
          | .error e => .error e
          | .ok as =>
            .ok (fromlist, tolist, fl,
              (List.range fl.length).map (fun j =>
                if j = ((chgStarts fl).getLast?).getD 0 then tText tp
                else if j = 0 ∧ fTrue (fl.getD 0 none) = false then fText tp
                else match (chgStarts fl).idxOf? j with
                  | some k => nText tp (k + 1)
                  | none => []),
              (List.range fl.length).map (fun j =>
                match lastPos as j with
                | some k => idText tp k
                | none => []))

/-! ### Proof -/

/-- The starts the loop meets from index `i`, `in_change` being `inch`. -/
def startsFrom : Bool → List (Option Bool) → Nat → List Nat
  | _, [], _ => []
  | inch, f :: r, i =>
    if f = some true then
      if !inch then i :: startsFrom true r (i + 1) else startsFrom true r (i + 1)
    else startsFrom false r (i + 1)

/-- The writes the loop makes at those starts. -/
def writes (tp : Str) (nl : NumL) : List Nat → List Str → List Str → Nat → Nat → Py (List Str × List Str × Nat)
  | [], nid, nh, _, last => .ok (nid, nh, last)
  | s :: ss, nid, nh, nc, _ =>
    match anchorSet nl nid s (idText tp nc) with
    | .error e => .error e
    | .ok nid => writes tp nl ss nid (nh.set s (nText tp (nc + 1))) (nc + 1) s

def proj3 : Py (List Str × List Str × Nat × Bool × Nat) → Py (List Str × List Str × Nat)
  | .error e => .error e
  | .ok (a, b, _, _, l) => .ok (a, b, l)

theorem flagsLoop_writes (tp : Str) (nl : NumL) : ∀ (l : List (Option Bool)) (i : Nat) nid nh nc inch last,
    proj3 (flagsLoop tp nl l i (nid, nh, nc, inch, last)) = writes tp nl (startsFrom inch l i) nid nh nc last
  | [], i, nid, nh, nc, inch, last => rfl
  | f :: r, i, nid, nh, nc, inch, last => by
    by_cases hf : f = some true
    · cases inch with
      | false =>
        simp only [flagsLoop, startsFrom, hf, if_true, Bool.not_false]
        simp only [writes]
        unfold idText nText
        cases anchorSet nl nid i _ with
        | error e => rfl
        | ok nid' => exact flagsLoop_writes tp nl r (i + 1) _ _ _ _ _
      | true =>
        simp only [flagsLoop, startsFrom, hf, if_true, Bool.not_true]
        exact flagsLoop_writes tp nl r (i + 1) _ _ _ _ _
    · simp only [flagsLoop, startsFrom, hf, if_false]
      exact flagsLoop_writes tp nl r (i + 1) _ _ _ _ _

theorem startsFrom_eq : ∀ (l : List (Option Bool)) (inch : Bool) (i : Nat),
    startsFrom inch l i = ((List.range l.length).filter fun j =>
      fTrue (l.getD j none) && !(if j = 0 then inch else fTrue (l.getD (j - 1) none))).map (· + i)
  | [], _, _ => rfl
  | f :: r, inch, i => by
    have ih := startsFrom_eq r (fTrue f) (i + 1)
    have hfun : ((fun j => fTrue ((f :: r).getD j none) && !(if j = 0 then inch else fTrue ((f :: r).getD (j - 1) none))) ∘ Nat.succ)
        = fun j => fTrue (r.getD j none) && !(if j = 0 then fTrue f else fTrue (r.getD (j - 1) none)) := by
      funext j
      cases j with
      | zero => simp
      | succ j => simp
    have hmm : ∀ X : List Nat, List.map (· + i) (List.map Nat.succ X) = List.map (· + (i + 1)) X := by
      intro X; simp only [List.map_map]; congr 1; funext x; simp; omega
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, hfun]
    have h0 : (fTrue ((f :: r).getD 0 none) && !(if 0 = 0 then inch else fTrue ((f :: r).getD (0 - 1) none))) =
        (fTrue f && !inch) := by simp
    rw [h0]
    by_cases hf : f = some true
    · have ht : fTrue f = true := by simp [fTrue, hf]
      cases inch with
      | false =>
        rw [ht, if_pos (by rfl), List.map_cons, hmm, ← ht, ← ih]
        simp [startsFrom, hf, fTrue]
      | true =>
        rw [ht, if_neg (by simp), hmm, ← ht, ← ih]
        simp [startsFrom, hf, fTrue]
    · have ht : fTrue f = false := by simp [fTrue, hf]
      rw [ht, if_neg (by simp), hmm, ← ht, ← ih]
      simp only [startsFrom, hf, if_false, ht]

theorem chgStarts_eq (fl : List (Option Bool)) : startsFrom false fl 0 = chgStarts fl := by
  rw [startsFrom_eq, chgStarts]
  simp only [Nat.add_zero, List.map_id']
  congr 1
  funext j
  cases j <;> simp

theorem anchorSet_eq (nl : NumL) (l : List Str) (s : Nat) (v : Str) (hl : 0 < l.length) :
    anchorSet nl l s v = match anchorOf nl l.length s with
      | .error e => .error e
      | .ok j => .ok (l.set j v) := by
  cases nl with
  | int n =>
    simp only [anchorSet, anchorOf, setIdx]
    split
    · rfl
    · split <;> rfl
  | float x =>
    simp only [anchorSet, anchorOf, setIdx]
    split
    · rfl
    · simp [hl]

/-- The anchors set by `writes`. -/
def setIds (tp : Str) : List Str → List Nat → Nat → List Str
  | nid, [], _ => nid
  | nid, a :: as, nc => setIds tp (nid.set a (idText tp nc)) as (nc + 1)

def setNs (tp : Str) : List Str → List Nat → Nat → List Str
  | nh, [], _ => nh
  | nh, s :: ss, nc => setNs tp (nh.set s (nText tp (nc + 1))) ss (nc + 1)

theorem writes_eq (tp : Str) (nl : NumL) (n : Nat) (hn : 0 < n) : ∀ (ss : List Nat) (nid nh : List Str) (nc last : Nat),
    nid.length = n →
    writes tp nl ss nid nh nc last = match ss.mapM (anchorOf nl n) with
      | .error e => .error e
      | .ok as => .ok (setIds tp nid as nc, setNs tp nh ss nc, ss.getLast?.getD last)
  | [], nid, nh, nc, last, _ => rfl
  | s :: ss, nid, nh, nc, last, hl => by
    simp only [writes, anchorSet_eq nl nid s _ (by omega), hl, List.mapM_cons, bind, Except.bind]
    cases anchorOf nl n s with
    | error e => rfl
    | ok j =>
      dsimp only
      rw [writes_eq tp nl n hn ss _ _ (nc + 1) s (by simp [hl])]
      cases ss.mapM (anchorOf nl n) with
      | error e => rfl
      | ok as =>
        cases ss with
        | nil => rfl
        | cons s' ss' => rfl

theorem setIds_get (tp : Str) : ∀ (as : List Nat) (nid : List Str) (nc j : Nat), (∀ a ∈ as, a < nid.length) →
    (setIds tp nid as nc)[j]? = match lastPos as j with
      | some k => if j < nid.length then some (idText tp (nc + k)) else none
      | none => nid[j]?
  | [], nid, nc, j, _ => rfl
  | a :: as, nid, nc, j, h => by
    have ha : a < nid.length := h a (by simp)
    have h' : ∀ x ∈ as, x < (nid.set a (idText tp nc)).length := fun x hx => by simpa using h x (by simp [hx])
    simp only [setIds]
    rw [setIds_get tp as _ (nc + 1) j h']
    simp only [lastPos, List.length_set]
    cases lastPos as j with
    | some k =>
      show (if _ then _ else _) = (if _ then _ else _)
      rw [show nc + 1 + k = nc + (k + 1) by omega]
    | none =>
      simp only [List.getElem?_set]
      by_cases hj : a = j
      · subst hj; simp [ha]
      · simp [hj]

theorem setNs_get (tp : Str) : ∀ (ss : List Nat) (nh : List Str) (nc j : Nat), ss.Nodup →
    (setNs tp nh ss nc)[j]? = match ss.idxOf? j with
      | some k => if j < nh.length then some (nText tp (nc + k + 1)) else none
      | none => nh[j]?
  | [], nh, nc, j, _ => rfl
  | s :: ss, nh, nc, j, hnd => by
    have hnd' := (List.nodup_cons.1 hnd)
    simp only [setNs]
    rw [setNs_get tp ss _ (nc + 1) j hnd'.2]
    simp only [List.idxOf?_cons, List.length_set]
    by_cases hj : s = j
    · subst hj
      have : ss.idxOf? s = none := by simpa using hnd'.1
      simp [this, List.getElem?_set]
    · have hj' : (s == j) = false := by simpa using hj
      simp only [hj', Bool.false_eq_true, if_false]
      cases ss.idxOf? j with
      | some k =>
        show (if _ then _ else _) = (if _ then _ else _)
        rw [show nc + 1 + k + 1 = nc + (k + 1) + 1 by omega]
      | none => simp [List.getElem?_set, hj]

theorem chgStarts_lt (fl : List (Option Bool)) : ∀ s ∈ chgStarts fl, s < fl.length := by
  intro s hs
  simp [chgStarts] at hs
  exact hs.1

theorem chgStarts_nodup (fl : List (Option Bool)) : (chgStarts fl).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem mapM_lt (nl : NumL) (n : Nat) (hn : 0 < n) : ∀ (ss : List Nat) (as : List Nat),
    ss.mapM (anchorOf nl n) = .ok as → ∀ a ∈ as, a < n
  | [], as, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | s :: ss, as, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases ha : anchorOf nl n s with
    | error e => rw [ha] at h; cases h
    | ok j =>
      rw [ha] at h
      dsimp only at h
      cases hr : ss.mapM (anchorOf nl n) with
      | error e => rw [hr] at h; cases h
      | ok bs =>
        rw [hr] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro a hmem
        rcases List.mem_cons.1 hmem with h1 | h1
        · subst h1
          cases nl with
          | int m =>
            simp only [anchorOf] at ha
            split at ha
            · cases ha
            · split at ha
              · cases ha; assumption
              · cases ha
          | float x =>
            simp only [anchorOf] at ha
            split at ha
            · cases ha
            · cases ha; exact hn
        · exact mapM_lt nl n hn ss bs hr a h1

theorem lastPos_lt : ∀ (as : List Nat) (j k : Nat), lastPos as j = some k → k < as.length
  | [], _, _, h => by simp [lastPos] at h
  | a :: as, j, k, h => by
    simp only [lastPos] at h
    cases hl : lastPos as j with
    | some k' =>
      rw [hl] at h
      cases h
      have := lastPos_lt as j k' hl
      simp; omega
    | none =>
      rw [hl] at h
      by_cases haj : a = j
      · simp [haj] at h; subst h; simp
      · simp [haj] at h

theorem map_range_get {β : Type} (f : Nat → β) (n j : Nat) (hj : j < n) : ((List.range n).map f)[j]? = some (f j) := by
  simp [hj]

theorem map_range_none {β : Type} (f : Nat → β) (n j : Nat) (hj : ¬ j < n) : ((List.range n).map f)[j]? = none := by
  simp; omega

theorem setNs_length (tp : Str) : ∀ (ss : List Nat) (nh : List Str) (nc : Nat), (setNs tp nh ss nc).length = nh.length
  | [], _, _ => rfl
  | s :: ss, nh, nc => by simp only [setNs]; rw [setNs_length tp ss]; simp

theorem setIds_length (tp : Str) : ∀ (as : List Nat) (nid : List Str) (nc : Nat), (setIds tp nid as nc).length = nid.length
  | [], _, _ => rfl
  | a :: as, nid, nc => by simp only [setIds]; rw [setIds_length tp as]; simp

theorem convertFlagsBody_proven : ConvertFlagsBody := by
  intro h fromlist tolist fl context numlines
  unfold convertFlags
  cases hp : h.pfx with
  | none => rfl
  | some p =>
    obtain ⟨fp, tp⟩ := p
    dsimp only
    by_cases he : fl = []
    · subst he
      cases context <;> rfl
    · have hn : 0 < fl.length := List.length_pos_iff.2 he
      have hloop := flagsLoop_writes tp numlines fl 0 (List.replicate fl.length []) (List.replicate fl.length [])
        0 false 0
      rw [chgStarts_eq, writes_eq tp numlines fl.length hn _ _ _ 0 0 (by simp)] at hloop
      simp only [he, if_false]
      have hemp : fl.isEmpty = false := by simpa using he
      cases hm : (chgStarts fl).mapM (anchorOf numlines fl.length) with
      | error e =>
        rw [hm] at hloop
        cases hf : flagsLoop tp numlines fl 0 (List.replicate fl.length [], List.replicate fl.length [], 0, false, 0) with
        | error e' => rw [hf] at hloop; simp only [proj3] at hloop; cases hloop; rfl
        | ok st => rw [hf] at hloop; simp only [proj3] at hloop; cases hloop
      | ok as =>
        rw [hm] at hloop
        cases hf : flagsLoop tp numlines fl 0 (List.replicate fl.length [], List.replicate fl.length [], 0, false, 0) with
        | error e' => rw [hf] at hloop; simp only [proj3] at hloop; cases hloop
        | ok st =>
          obtain ⟨nid, nh, nc, inch, last⟩ := st
          rw [hf] at hloop
          simp only [proj3, Except.ok.injEq, Prod.mk.injEq] at hloop
          obtain ⟨h1, h2, h3⟩ := hloop
          subst h1 h2 h3
          simp only [hemp, Bool.false_eq_true, if_false]
          have hlt := mapM_lt numlines fl.length hn _ as hm
          have hst := chgStarts_lt fl
          have hlast : ((chgStarts fl).getLast?).getD 0 < fl.length := by
            cases hg : (chgStarts fl).getLast? with
            | none => simpa using hn
            | some s => exact hst s (List.mem_of_getLast? hg)
          have hhead : (fl.headD none = some true) = (fTrue (fl.getD 0 none) = true) := by
            cases fl with
            | nil => exact absurd rfl he
            | cons f r => simp [fTrue]
          have hNl : (setNs tp (List.replicate fl.length []) (chgStarts fl) 0).length = fl.length := by
            rw [setNs_length]; simp
          have hIl : (setIds tp (List.replicate fl.length []) as 0).length = fl.length := by
            rw [setIds_length]; simp
          have hN := fun j => setNs_get tp (chgStarts fl) (List.replicate fl.length []) 0 j (chgStarts_nodup fl)
          have hI := fun j => setIds_get tp as (List.replicate fl.length []) 0 j (by simpa using hlt)
          generalize setNs tp (List.replicate fl.length []) (chgStarts fl) 0 = N at hNl hN
          generalize setIds tp (List.replicate fl.length []) as 0 = I at hIl hI
          generalize hL : (chgStarts fl).getLast?.getD 0 = L at hlast
          congr 1
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
          · apply List.ext_getElem?
            intro j
            by_cases hj : j < fl.length
            · rw [map_range_get _ _ _ hj]
              by_cases hjl : L = j
              · subst hjl
                split <;> rw [List.getElem?_set] <;> simp [hNl, hlast, tText]
              · have hjl' : ¬ j = L := fun h => hjl h.symm
                simp only [hjl', if_false]
                by_cases hc : fl.headD none = some true
                · have hf0 : fTrue (fl.getD 0 none) = true := hhead ▸ hc
                  rw [if_pos hc, List.getElem?_set, if_neg hjl, hN j]
                  simp only [hf0, and_false, if_false, Bool.true_eq_false]
                  cases (chgStarts fl).idxOf? j with
                  | some k => simp [hj]
                  | none => simp [hj]
                · have hf0 : fTrue (fl.getD 0 none) = false := by
                    cases h0 : fTrue (fl.getD 0 none)
                    · rfl
                    · exact absurd (hhead ▸ h0) hc
                  rw [if_neg hc, List.getElem?_set, if_neg hjl, List.getElem?_set]
                  by_cases hj0 : j = 0
                  · subst hj0; rw [if_pos rfl, if_pos (by rw [hNl]; exact hj), if_pos ⟨rfl, hf0⟩]; rfl
                  · have : ¬ (0 = j) := fun h => hj0 h.symm
                    rw [if_neg this, hN j]
                    simp only [hj0, false_and, if_false]
                    cases (chgStarts fl).idxOf? j with
                    | some k => simp [hj]
                    | none => simp [hj]
            · rw [map_range_none _ _ _ hj]
              have hj' : fl.length ≤ j := Nat.le_of_not_lt hj
              apply List.getElem?_eq_none
              split <;> simp [hNl] <;> omega
          · apply List.ext_getElem?
            intro j
            rw [hI j]
            by_cases hj : j < fl.length
            · rw [map_range_get _ _ _ hj]
              cases lastPos as j with
              | some k => simp [hj]
              | none => simp [hj]
            · rw [map_range_none _ _ _ hj]
              cases lastPos as j with
              | some k => simp [hj]
              | none => exact List.getElem?_eq_none (by simp; omega)

/-! ### Witnesses against wrong functions, each run on CPython 3.15.2 -/

/-- An `HtmlDiff` whose `_prefix` is `['from0_', 'to0_']`. -/
def cfH : HD := ⟨.int 8, none, none, none, some (toStr "from0_", toStr "to0_")⟩

def cfRun (fl : List (Option Bool)) (nl : NumL) : Py (List Str × List Str) :=
  match convertFlags cfH (fl.map fun _ => some [97]) (fl.map fun _ => some [98]) fl false nl with
  | .ok (_, _, _, nh, nid) => .ok (nh, nid)
  | .error e => .error e

/-- Two changes, `numlines = 1`: `in_change` is reset by a false flag (a loop that never resets it sees one
change), the `n` link of change `k` points at `k + 1` (formatting before the increment would not), and the
`f` link is set because the first flag is false. -/
theorem cfW_two : cfRun [some false, some true, some true, some false, some true] (.int 1) =
    .ok ([toStr "<a href=\"#difflib_chg_to0__0\">f</a>", toStr "<a href=\"#difflib_chg_to0__1\">n</a>", [], [],
          toStr "<a href=\"#difflib_chg_to0__top\">t</a>"],
         [toStr " id=\"difflib_chg_to0__0\"", [], [], toStr " id=\"difflib_chg_to0__1\"", []]) := by
  decide +kernel

/-- Two anchors landing on index 0: the later one stays (keeping the first would not). -/
theorem cfW_overlap : cfRun [some true, some false, some true] (.int 5) =
    .ok ([toStr "<a href=\"#difflib_chg_to0__1\">n</a>", [], toStr "<a href=\"#difflib_chg_to0__top\">t</a>"],
         [toStr " id=\"difflib_chg_to0__1\"", [], []]) := by
  decide +kernel

/-- A float `numlines` leaving `i - numlines > 0` makes a float index (an `int(numlines)` would not). -/
theorem cfW_float : cfRun [some false, some false, some false, some true] (.float (F64.ofRat (5 / 2))) =
    .error (.typeError "list indices must be integers or slices, not float") := by
  decide +kernel

/-- A negative `numlines` can push the anchor past the end (clamping it would not raise). -/
theorem cfW_neg : cfRun [some false, some true, some true, some false, some true] (.int (-1)) =
    .error (.indexError "list assignment index out of range") := by
  decide +kernel

/-- A `None` separator ends a change too. -/
theorem cfW_none : cfRun [some true, none, some true] (.int 0) =
    .ok ([toStr "<a href=\"#difflib_chg_to0__1\">n</a>", [], toStr "<a href=\"#difflib_chg_to0__top\">t</a>"],
         [toStr " id=\"difflib_chg_to0__0\"", [], toStr " id=\"difflib_chg_to0__1\""]) := by
  decide +kernel

end PyLean.TextLibs.Difflib
