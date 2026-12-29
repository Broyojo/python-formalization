import PyLean.TextLibs.EtC.ParserLaw
import PyLean.TextLibs.EtC.ExpatWrong
import PyLean.TextLibs.EtC.Lift

/-! Wrong functions that do not have the laws of `ParserLaw.lean`, in a small world -/

namespace PyLean.TextLibs.EtC
open PyLean

abbrev PM := M (PW W)
def logged (n : Nat) (l : List Nat) : PM Unit := lift (say (code n l) ())
/-- `XW` with parsers. 1 is a target without methods, 2 one with all of them, 3 one whose lookup raises an exception, 80 the builder. 30 is a str `ab`, 31 a str of a subclass, 32 is '', 33 bytes, 34 empty bytes. `read` is 94: it gives 30, then 32; 95 gives 33 and then None; 96 raises.
XML_Parse is in the log with the size of its data and the first byte; it has an error if 5 is in the log, and raises if 4 is there. -/
def PWo : PIO W := { liftX { XW with
      isStr := fun x => x = 30 || x = 31 || x = 32 || x = 35 || x = 36 || x = 37 || x = 38
      isStrExact := fun x => x = 30 || x = 32
      isBytes := fun x => x = 33 || x = 34
      isBytesExact := fun x => x = 33 || x = 34
      chars := fun x => if x = 30 ∨ x = 31 then [97, 98] else if x = 33 then [99] else []
      fast := fun x _ => if x = 50 then pure [35, 36] else if x = 51 then pure [35, 37] else if x = 52 then pure [38] else err (.user 52)
      newStr := fun t => fresh (code 79 (t.toList.map Char.toNat))
      call := fun f l s => if f = 94 ∨ f = 95 then
          let n := (s.w.filter (· = f)).length
          (.ok (if f = 94 then (if n = 0 then 30 else if n = 1 then 33 else 32) else if n = 0 then 33 else 0), { s with w := s.w ++ [code 0 l, f] })
        else if f = 96 then (.error (.user 96), s) else XW.call f l s
      getAttr := fun x n => if n = "read" then (if x = 94 ∨ x = 95 ∨ x = 96 then pure x else err (.user 97)) else if n = "append" then (if x = 0 then err (.user 98) else pure 90)
        else if x = 1 then err (.user 1) else if x = 3 then err (.user 3) else say (code 91 [x, n.length]) 90 } with
  create := fun e => lift (say (code 60 (e.getD [])) 7)
  tell := fun x t s => (logged 61 [x, match t with | .salt => 0 | .userData => 1 | .namespaceHandler => 2 | .elementHandler => 3 | .defaultHandler => 4 | .dataHandler => 5 | .commentHandler => 6 | .piHandler => 7 | .doctypeHandler => 8 | .unknownEncoding => 9 | .utf8 => 10 | .deferral b => if b then 11 else 12] s).2
  parse := fun x d f s => (if 4 ∈ s.w.w then .error (.user 4) else .ok (decide (5 ∉ s.w.w)), (logged 62 [x, d.length, if f then 1 else 0, d.headD 0] s).2)
  errorCode := fun _ _ => 9
  place := fun _ _ => (1, 7)
  isAttributeError := fun e _ => e = .user 1
  utf8 := fun x => if x = 35 then pure (ascii "end") else if x = 36 then pure [112, 105, 0, 5] else if x = 37 then pure (ascii "foo") else if x = 38 then err (.user 38) else pure [97, 98]
  encodePass := fun _ => pure [97, 98, 98]
  buffer := fun x => if x = 33 then pure 1 else err (.user 33)
  memory := fun x _ => if x = 33 then [99] else []
  release := fun x s => (logged 63 [x] s).2
  hasDeferral := true
  version := (2, 9, 0) }
def p0 : XP := { noXP with parser := some 5, target := some 1 }
def sP (p : XP) (w : W := []) : SP W := { el := fun _ => none, it := fun _ => none, tb := fun x => if x = 80 then some b0 else none, next := 100, reprs := [], w := ⟨fun x => if x = 70 then some p else none, w⟩ }
def obP {α : Type} (z : Except Exc α × SP W) : Except Exc α × Builder × Nat × List (Option XP) × W := (z.1, z.2.bld 80, z.2.next, [70, 100, 101].map z.2.w.ps, z.2.w.w)
macro "np " h:term : term => `(absurd (congrArg obP $h) (by decide +kernel))
theorem at_ {α : Type} {z y : Except Exc α × SP W} (h : z = y) : obP z = obP y := congrArg obP h

/-- The dicts are made at once; the target is None; the parser keeps its type as the target. -/
def wPn1 : Option Obj → Option Obj → PM Obj := fun a k => do let x ← parserNew a k; setP x fun p => { p with entity := some 85, names := some [] }; return x
def wPn2 : Option Obj → Option Obj → PM Obj := fun a k => do let x ← parserNew a k; setP x fun p => { p with target := some 0 }; return x
def wPn3 : Option Obj → Option Obj → PM Obj := fun a k => do let x ← parserNew a k; setP x fun p => { p with target := a }; return x
theorem wPn1_no : ¬ParserNewLaw wPn1 := fun h => np (h none none (sP p0))
theorem wPn2_no : ¬ParserNewLaw wPn2 := fun h => np (h none none (sP p0))
theorem wPn3_no : ¬ParserNewLaw wPn3 := fun h => np (h (some 2) none (sP p0))

abbrev Pg := PIO W → Except Exc Obj → PM Unit
/-- Each exception is ignored; none is; an AttributeError alone goes on. -/
def wPg1 : Pg := fun _ _ => pure ()
def wPg2 : Pg := fun _ v => give (v.map fun _ => ())
def wPg3 : Pg := fun E v => match v with
  | .error e => do if (← now fun s => E.isAttributeError e s) = true then err e
  | .ok _ => pure ()
theorem wPg1_no : ¬IgnoreLaw wPg1 := fun h => np (((h PWo (sP p0)).2 (.user 2)).2 rfl)
theorem wPg2_no : ¬IgnoreLaw wPg2 := fun h => np (((h PWo (sP p0)).2 (.user 1)).1 rfl)
theorem wPg3_no : ¬IgnoreLaw wPg3 := fun h => np (((h PWo (sP p0)).2 (.user 2)).2 rfl)

/-- A TypeError; no check; the parser of expat is looked at. -/
def wPc1 : Obj → PM Unit := fun a => do if (← now fun s => getXP s a).target = none then err (typeError "XMLParser.__init__() wasn't called")
def wPc2 : Obj → PM Unit := fun _ => pure ()
def wPc3 : Obj → PM Unit := fun a => do if (← now fun s => getXP s a).parser = none then err noInit
theorem wPc1_no : ¬CheckLaw wPc1 := fun h => np ((h 70 (sP noXP)).1 rfl)
theorem wPc2_no : ¬CheckLaw wPc2 := fun h => np ((h 70 (sP noXP)).1 rfl)
theorem wPc3_no : ¬CheckLaw wPc3 := fun h => np ((h 70 (sP { noXP with parser := some 5 })).1 rfl)

abbrev Pp := PIO W → Obj → List Nat → Bool → PM Obj
/-- An error of expat is not looked at; the data is always the last; the ParseError has the code 0; an error of expat hides the exception of a handler. -/
def wPp1 : Pp := fun E a d f => do let _ ← E.parse (← now fun s => exp s a) d f; return E.none
def wPp2 : Pp := fun E a d _ => expatParse E a d true
def wPp3 : Pp := fun E => expatParse { E with errorCode := fun _ _ => 0 }
def wPp4 : Pp := fun E => expatParse { E with parse := fun x d f => do match ← trying (E.parse x d f) with | .ok b => return b | .error _ => return false }
theorem parse_at {f : Pp} (h : ParseLaw f) (w : W) (hw : w = [] ∨ w = [4]) : obP (f PWo 70 [97] false (sP p0 w)) = obP (expatParse PWo 70 [97] false (sP p0 w)) := by
  rcases hw with rfl | rfl
  · exact (at_ ((h PWo 70 [97] false (sP p0)).1 rfl)).trans (by decide +kernel)
  · exact (at_ (h PWo 70 [97] false (sP p0 [4]))).trans (by decide +kernel)
theorem parse_err {f : Pp} (h : ParseLaw f) : obP (f PWo 70 [97] false (sP p0 [5])) = obP (expatParse PWo 70 [97] false (sP p0 [5])) := (at_ ((h PWo 70 [97] false (sP p0 [5])).2 rfl)).trans (by decide +kernel)
theorem wPp1_no : ¬ParseLaw wPp1 := fun h => nob (parse_err h)
theorem wPp2_no : ¬ParseLaw wPp2 := fun h => nob (parse_at h [] (.inl rfl))
theorem wPp3_no : ¬ParseLaw wPp3 := fun h => nob (parse_err h)
theorem wPp4_no : ¬ParseLaw wPp4 := fun h => nob (parse_at h [4] (.inr rfl))

abbrev Pl := PIO W → Obj → (SP W → List Nat) → Nat → Bool → PM Obj
/-- The end is said without a look at `final`; all data at once; a piece of one byte is dropped; pieces of 2**16 bytes; the data is copied before the first piece; the first piece again and again -/
def wPl1 : Pl := fun E a d n _ => parseLarge E a d n true
def wPl2 : Pl := fun E a d n f => do expatParse E a (← part d 0 n) f
def wPl3 : Pl := fun E a d n f => if n < 2 then pure E.none else parseLarge E a d n f
def wPl4 : Pl := fun E a d n f => parsePieces E (2 ^ 16) a d f n 0 n
def wPl5 : Pl := fun E a d n f s => parseLarge E a (fun _ => d s) n f s
def wPl6 : Pl := fun E a d n f => if 1048576 < n then do let _ ← expatParse E a (← part d 0 1048576) false; expatParse E a (← part d 0 (n - 1048576)) f else parseLarge E a d n f
theorem wPl1_no : ¬ParseLargeLaw wPl1 := fun h => np (h PWo 70 (fun _ => [97]) 1 false (sP p0) 0 1 rfl (by decide) (by simp))
theorem wPl3_no : ¬ParseLargeLaw wPl3 := fun h => np (h PWo 70 (fun _ => [97]) 1 false (sP p0) 0 1 rfl (by decide) (by simp))
theorem parse_log (d : List Nat) (f : Bool) (w : W) (h4 : 4 ∉ w) (h5 : 5 ∉ w) : expatParse PWo 70 d f (sP p0 w) = (.ok 0, sP p0 (w ++ [code 62 [5, d.length, if f then 1 else 0, d.headD 0]])) := by
  have h : PWo.parse 5 d f (sP p0 w) = (.ok true, sP p0 (w ++ [code 62 [5, d.length, if f then 1 else 0, d.headD 0]])) := by
    simp only [PWo, sP, h4, h5, if_false, not_false_eq_true, decide_true]; rfl
  simp only [expatParse, bind_run, now_run]
  rw [show exp (sP p0 w) 70 = 5 from rfl, h]; rfl
theorem long (n : Nat) (h : n ≠ 0) : ∃ c : List Nat, c.length = n ∧ ∀ l, (c ++ l).headD 0 = 0 := by
  refine ⟨List.replicate n 0, List.length_replicate, fun l => ?_⟩
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl
/-- The log after a first piece of 2**20 zeros -/
def log1 : W := [code 62 [5, 1048576, 0, 0]]
/-- A memory of 2**20 zeros and one more byte `y`, which was 97 before the first piece went to expat -/
def mem2 (c : List Nat) (y : Nat) (s : SP W) : List Nat := c ++ [if s.w.w = [] then 97 else y]
theorem large_at {f : Pl} (h : ParseLargeLaw f) (c : List Nat) (y : Nat) (hc : c.length = 1048576) (h0 : ∀ l, (c ++ l).headD 0 = 0) : (f PWo 70 (mem2 c y) 1048577 false (sP p0)).2.w.w = log1 ++ [code 62 [5, 1, 0, y]] := by
  have h := h PWo 70 (mem2 c y) 1048577 false (sP p0) 1 1 rfl (by decide) (fun _ => by decide)
  have e1 : ((mem2 c y (sP p0)).drop 0).take 1048576 = c := by simp only [mem2, List.drop_zero]; rw [← hc]; exact List.take_left
  have e2 : ((mem2 c y (sP p0 log1)).drop (0 + 1048576)).take 1 = [y] := by simp only [mem2, Nat.zero_add]; rw [← hc, List.drop_left]; rfl
  have h1 : c.headD 0 = 0 := by simpa using h0 []
  have e3 : ([] : W) ++ [code 62 [5, 1048576, if false = true then 1 else 0, 0]] = log1 := rfl
  simp only [Pieces, Then, e1, parse_log c false [] (by simp) (by simp), hc, h1, e3, e2] at h
  rw [h, parse_log _ _ _ (by decide +kernel) (by decide +kernel)]; rfl
theorem wPl2_no : ¬ParseLargeLaw wPl2 := fun h => by
  obtain ⟨c, hc, h0⟩ := long 1048576 (by decide)
  have h := large_at h c 97 hc h0
  simp only [wPl2, part, bind_run, now_run, parse_log _ _ [] (by simp) (by simp)] at h
  exact absurd (congrArg List.length h) (by simp [sP, log1])
theorem wPl5_no : ¬ParseLargeLaw wPl5 := fun h => by
  obtain ⟨c, hc, h0⟩ := long 1048576 (by decide)
  have h := large_at h c 98 hc h0
  have e : (parseLarge PWo 70 (fun _ => mem2 c 97 (sP p0)) 1048577 false (sP p0)) = (parseLarge PWo 70 (mem2 c 97) 1048577 false (sP p0)) := by
    congr 1; funext s; simp only [mem2]; split <;> split <;> rfl
  have k := large_at parseLarge_law c 97 hc h0
  rw [← e] at k
  have h : (parseLarge PWo 70 (fun _ => mem2 c 97 (sP p0)) 1048577 false (sP p0)).2.w.w = log1 ++ [code 62 [5, 1, 0, 98]] := h
  rw [k] at h
  exact absurd h (by decide +kernel)
theorem wPl6_no : ¬ParseLargeLaw wPl6 := fun h => by
  obtain ⟨c, hc, h0⟩ := long 1048576 (by decide)
  have h := large_at h c 97 hc h0
  have e1 : ((mem2 c 97 (sP p0)).drop 0).take 1048576 = c := by simp only [mem2, List.drop_zero]; rw [← hc]; exact List.take_left
  have h1 : c.headD 0 = 0 := by simpa using h0 []
  have e3 : ([] : W) ++ [code 62 [5, 1048576, if false = true then 1 else 0, 0]] = log1 := rfl
  have e2 : (((mem2 c 97 (sP p0 log1)).drop 0).take 1) = [0] := by
    have := h0 [if (sP p0 log1).w.w = [] then 97 else 97]
    simp only [mem2, List.drop_zero]
    revert this
    rcases hm : c ++ [if (sP p0 log1).w.w = [] then 97 else 97] with _ | ⟨a, l⟩
    · simp at hm
    · intro h; simp only [List.headD_cons] at h; subst h; rfl
  simp only [wPl6, if_pos (show 1048576 < 1048577 by decide), part, bind_run, now_run, e1, parse_log c false [] (by simp) (by simp), hc, h1, e3, show 1048577 - 1048576 = 1 from rfl, e2] at h
  rw [parse_log _ _ _ (by decide +kernel) (by decide +kernel)] at h
  exact absurd h (by decide +kernel)
theorem wPl4_no : ¬ParseLargeLaw wPl4 := fun h => by
  obtain ⟨c, hc, h0⟩ := long 65537 (by decide)
  have h := h PWo 70 (fun _ => c) 65537 false (sP p0) 0 65537 rfl (by decide) (by simp)
  have k : ∀ n, parsePieces PWo 65536 70 (fun _ => c) false (n + 1) 0 65537 (sP p0) = (do let _ ← expatParse PWo 70 (c.take 65536) false; parsePieces PWo 65536 70 (fun _ => c) false n 65536 1 : PM Obj) (sP p0) := fun n => by
    rw [parsePieces, if_pos (by decide)]; rfl
  have g : ∀ n s, parsePieces PWo 65536 70 (fun _ => c) false n 65536 1 s = expatParse PWo 70 ((c.drop 65536).take 1) false s := fun n s => by
    cases n with
    | zero => rfl
    | succ n => rw [parsePieces, if_neg (by decide)]; rfl
  simp only [Pieces] at h
  rw [show wPl4 PWo 70 (fun _ => c) 65537 false (sP p0) = parsePieces PWo 65536 70 (fun _ => c) false (65536 + 1) 0 65537 (sP p0) from rfl, k, bind_run, parse_log _ _ [] (by simp) (by simp), parse_log _ _ [] (by simp) (by simp)] at h
  simp only [g] at h
  have c1 : (c.take 65536).length = 65536 := by rw [List.length_take, hc]; rfl
  have c2 : (c.take 65536).headD 0 = 0 := by have := h0 []; cases c with | nil => rfl | cons a l => simpa using this
  rw [c1, c2, parse_log _ _ _ (by decide +kernel) (by decide +kernel)] at h
  exact absurd (congrArg (fun z => z.2.w.w.length) h) (by simp [sP])

abbrev Pi_ := PIO W → Obj → Obj → Option (List Nat) → PM Unit
/-- The encoding is dropped. -/
def wPi1 : Pi_ := fun E a t _ => parserInit E a t none
/-- None is the target itself. -/
def wPi2 : Pi_ := fun E a t e => if t = E.none then (do
  let d ← E.newDict
  setP a fun p => { p with entity := some d, names := some [], parser := some (5 + 2) }
  let _ ← E.create e
  tell E a .salt
  initTarget E a t) else parserInit E a t e
/-- Each exception of a lookup is ignored. -/
def wPi3 : Pi_ := fun E a t e => parserInit { E with isAttributeError := fun _ _ => true } a t e
/-- Expat is told of comments also without a method for them. -/
def wPi4 : Pi_ := fun E a t e => do parserInit E a t e; tell E a .commentHandler
/-- `doctype` is not looked up. -/
def wPi5 : Pi_ := fun E a t e => do parserInit E a t e; setP a fun p => { p with doctype := none }
theorem initP_at {f : Pi_} (h : ParserInitLaw f) : obP (f PWo 70 2 (some [97]) (sP noXP)) = obP (parserInit PWo 70 2 (some [97]) (sP noXP)) := by
  have h := (h PWo 70 2 (some [97]) (sP noXP)).1 (by decide)
  have h := h.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl
  exact (at_ (h [.namespaceHandler] [.commentHandler] [.piHandler] (fun _ => rfl) ((fun h => nomatch h)) (fun _ => rfl) ((fun h => nomatch h)) (fun _ => rfl) ((fun h => nomatch h)))).trans (by decide +kernel)
theorem init_none {f : Pi_} (h : ParserInitLaw f) : obP (f PWo 70 1 none (sP noXP)) = obP (parserInit PWo 70 1 none (sP noXP)) := by
  have h := (h PWo 70 1 none (sP noXP)).1 (by decide)
  have h := h.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl |>.2 _ _ rfl |>.1 rfl
  exact (at_ (h [] [] [] (fun h => by rcases h with h | h <;> exact absurd rfl h) (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl))).trans (by decide +kernel)
theorem wPi1_no : ¬ParserInitLaw wPi1 := fun h => nob (initP_at h)
theorem wPi2_no : ¬ParserInitLaw wPi2 := fun h => by
  have h := (h PWo 70 0 none (sP noXP)).2 rfl
  have h := h.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl |>.1 _ _ rfl
  exact np (h [.namespaceHandler] [.commentHandler] [.piHandler] (fun _ => rfl) ((fun h => nomatch h)) (fun _ => rfl) ((fun h => nomatch h)) (fun _ => rfl) ((fun h => nomatch h)))
theorem wPi3_no : ¬ParserInitLaw wPi3 := fun h => np (((h PWo 70 3 none (sP noXP)).1 (by decide)).2 _ _ rfl |>.2 rfl)
theorem wPi4_no : ¬ParserInitLaw wPi4 := fun h => nob (init_none h)
theorem wPi5_no : ¬ParserInitLaw wPi5 := fun h => nob (initP_at h)

abbrev Pq := PIO W → Obj → PM Obj
/-- `close` without the end of the data; for a TreeBuilder None; without a check; the parser itself in place of the answer of the target -/
def wPq1 : Pq := fun E a => do checkParser a; let _ ← expatParse E a [] false; match (← now fun s => getXP s a).close with | some g => E.call g [] | none => return E.none
def wPq2 : Pq := fun E a => do checkParser a; let _ ← expatParse E a [] true; match (← now fun s => getXP s a).close with | some g => E.call g [] | none => return E.none
def wPq3 : Pq := fun E a => do let _ ← parserClose E a; return a
theorem wPq1_no : ¬ParserCloseLaw wPq1 := fun h => np (((h PWo 70 (sP { p0 with close := some 90 })).2 1 rfl 1 rfl).2 rfl |>.1 90 rfl)
theorem wPq2_no : ¬ParserCloseLaw wPq2 := fun h => np (((h PWo 70 (sP { p0 with target := some 80 })).2 80 rfl 80 rfl).1 rfl)
theorem wPq3_no : ¬ParserCloseLaw wPq3 := fun h => np (((h PWo 70 (sP p0)).2 1 rfl 1 rfl).2 rfl |>.2 rfl)

/-- `flush` that says it is the end; that leaves the switch off after an exception; that does not use the switch -/
def wPf1 : Pq := fun E a => do checkParser a; tell E a (.deferral false); let r ← trying (expatParse E a [] true); tell E a (.deferral true); give r
def wPf2 : Pq := fun E a => do checkParser a; tell E a (.deferral false); let r ← expatParse E a [] false; tell E a (.deferral true); return r
def wPf3 : Pq := fun E a => do checkParser a; expatParse E a [] false
theorem wPf1_no : ¬ParserFlushLaw wPf1 := fun h => np (((h PWo 70 (sP p0)).2 1 rfl).2 rfl _ _ rfl)
theorem wPf2_no : ¬ParserFlushLaw wPf2 := fun h => np (((h PWo 70 (sP p0 [4])).2 1 rfl).2 rfl _ _ rfl)
theorem wPf3_no : ¬ParserFlushLaw wPf3 := fun h => np (((h PWo 70 (sP p0)).2 1 rfl).2 rfl _ _ rfl)

abbrev Pd := PIO W → Obj → Obj → PM Obj
/-- The rest of `feed` for an object with a buffer -/
def viaView (E : PIO W) (a x : Obj) (final : Bool := false) : PM Obj := do let n ← E.buffer x; let r ← trying (parseLarge E a (E.memory x) n final); modify (E.release x); give r
/-- `feed` that does not tell the encoding of a str; that says it is the end; that asks a str for a buffer; without the check; that copies the bytes first; that keeps the view after an exception; that gives it back before the bytes are read -/
def wPd1 : Pd := fun E a x => do checkParser a; if E.isStr x = true then parseFixed E a (← E.utf8 x) false else viaView E a x
def wPd2 : Pd := fun E a x => do checkParser a; if E.isStr x = true then (do let b ← E.utf8 x; tell E a .utf8; parseFixed E a b true) else viaView E a x true
def wPd3 : Pd := fun E a x => do checkParser a; viaView E a x
def wPd4 : Pd := fun E a x => do if E.isStr x = true then (do let b ← E.utf8 x; tell E a .utf8; parseFixed E a b false) else viaView E a x
def wPd5 : Pd := fun E a x => do
  checkParser a
  if E.isStr x = true then (do let b ← E.utf8 x; tell E a .utf8; parseFixed E a b false)
  else do let n ← E.buffer x; let b ← part (E.memory x) 0 n; let r ← trying (parseFixed E a b false); modify (E.release x); give r
def wPd6 : Pd := fun E a x => do
  checkParser a
  if E.isStr x = true then (do let b ← E.utf8 x; tell E a .utf8; parseFixed E a b false)
  else do let n ← E.buffer x; let r ← parseLarge E a (E.memory x) n false; modify (E.release x); return r
def wPd7 : Pd := fun E a x => do
  checkParser a
  if E.isStr x = true then (do let b ← E.utf8 x; tell E a .utf8; parseFixed E a b false)
  else do let n ← E.buffer x; modify (E.release x); parseLarge E a (E.memory x) n false
theorem wPd1_no : ¬ParserFeedLaw wPd1 := fun h => np (((h PWo 70 30 (sP p0)).2 1 rfl).1 rfl)
theorem wPd2_no : ¬ParserFeedLaw wPd2 := fun h => np (((h PWo 70 33 (sP p0)).2 1 rfl).2 rfl _ _ rfl)
theorem wPd3_no : ¬ParserFeedLaw wPd3 := fun h => np (((h PWo 70 31 (sP p0)).2 1 rfl).1 rfl)
theorem wPd4_no : ¬ParserFeedLaw wPd4 := fun h => np ((h PWo 70 30 (sP noXP)).1 rfl)
theorem wPd6_no : ¬ParserFeedLaw wPd6 := fun h => np (((h PWo 70 33 (sP p0 [4])).2 1 rfl).2 rfl _ _ rfl)
theorem wPd7_no : ¬ParserFeedLaw wPd7 := fun h => np (((h PWo 70 33 (sP p0)).2 1 rfl).2 rfl _ _ rfl)
/-- `PWo` with a bytearray 33 of 2**20 zeros and one byte more, which changes when the first piece is read -/
def PWb (c : List Nat) (y : Nat) : PIO W := { PWo with buffer := fun _ => pure 1048577, memory := fun _ => mem2 c y }
theorem expat_b (c : List Nat) (y : Nat) : expatParse (PWb c y) = expatParse PWo := rfl
theorem pieces_b (c : List Nat) (y k : Nat) (a : Obj) (d : SP W → List Nat) (f : Bool) : ∀ n i l, parsePieces (PWb c y) k a d f n i l = parsePieces PWo k a d f n i l
  | 0, _, _ => by simp only [parsePieces, expat_b]
  | n + 1, i, l => by simp only [parsePieces, expat_b, pieces_b c y k a d f n]
theorem parse_b (c : List Nat) (y : Nat) (a : Obj) (d : SP W → List Nat) (n : Nat) (f : Bool) : parseLarge (PWb c y) a d n f = parseLarge PWo a d n f := pieces_b ..
theorem wPd5_no : ¬ParserFeedLaw wPd5 := fun h => by
  obtain ⟨c, hc, h0⟩ := long 1048576 (by decide)
  have h := ((h (PWb c 98) 70 33 (sP p0)).2 1 rfl).2 rfl
  have h : ∀ r s', parseLarge PWo 70 (mem2 c 98) 1048577 false (sP p0) = (r, s') → wPd5 (PWb c 98) 70 33 (sP p0) = (r, PWo.release 33 s') := fun r s' e => h r s' ((congrFun (parse_b c 98 70 (mem2 c 98) 1048577 false) _).trans e)
  have a := large_at parseLarge_law c 98 hc h0
  have b := large_at parseLarge_law c 97 hc h0
  rcases e1 : parseLarge PWo 70 (mem2 c 98) 1048577 false (sP p0) with ⟨r1, s1⟩
  rcases e2 : parseLarge PWo 70 (mem2 c 97) 1048577 false (sP p0) with ⟨r2, s2⟩
  have h := h _ _ e1
  have m : ((mem2 c 98 (sP p0)).drop 0).take 1048577 = mem2 c 97 (sP p0) := by
    have : (mem2 c 98 (sP p0)).length = 1048577 := by simp [mem2, hc]
    rw [List.drop_zero, ← this, List.take_length]; rfl
  have l : (mem2 c 97 (sP p0)).length = 1048577 := by simp [mem2, hc]
  have e : (fun _ : SP W => mem2 c 97 (sP p0)) = mem2 c 97 := by funext s; simp only [mem2]; split <;> split <;> rfl
  have k : wPd5 (PWb c 98) 70 33 (sP p0) = (do let r ← trying (parseFixed (PWb c 98) 70 (((mem2 c 98 (sP p0)).drop 0).take 1048577) false); modify (PWo.release 33); give r : PM Obj) (sP p0) := rfl
  rw [k, m] at h
  simp only [parseFixed, parse_b, l, e, bind_run, trying, e2, modify_run] at h
  rw [e1] at a; rw [e2] at b
  have q := congrArg (fun z => z.2.w.w) h
  have w1 : ∀ s : SP W, (PWo.release 33 s).w.w = s.w.w ++ [code 63 [33]] := fun _ => rfl
  cases r2 <;> (simp only [give, err_run, pure_run, w1] at q; rw [a, b] at q; exact absurd q (by decide +kernel))

abbrev Pw := PIO W → Nat → Obj → Obj → SP W → Option (Except Exc Obj × SP W)
/-- `_parse_whole` that calls `close` of the target; that does not read a str; that reads 2**16 - 1 bytes; that drops an exception of `read` -/
def wPw1 : Pw := fun E n a f s => match parseWhole E n a f s with
  | some (.ok r, s) => some ((do match (← now fun s => getXP s a).close with | some g => E.call g [] | none => return r : PM Obj) s)
  | r => r
def wPw2 : Pw := fun E => parseWhole { E with chars := fun x => if E.isStrExact x = true then [] else E.chars x }
def wPw3 : Pw := fun E => parseWhole { E with newInt := fun n => E.newInt (n - 1) }
def wPw4 : Pw := fun E n a f s => match parseWhole E n a f s with | some (.error (.user 96), s) => some (.ok E.none, s) | r => r
def obW (z : Option (Except Exc Obj × SP W)) := obP (z.getD (.error (.user 999), sP noXP))
theorem whole_no {f : Pw} {E' : PIO W} {file : Obj} {s : SP W} {g : Option (Except Exc Obj × SP W) → Option (Except Exc Obj × SP W)} (hf : ∀ n, f PWo n 70 file s = g (parseWhole E' n 70 file s))
    (h1 : (parseWhole E' 5 70 file s).isSome = true) (h2 : (parseWhole PWo 5 70 file s).isSome = true) (hd : obW (g (parseWhole E' 5 70 file s)) ≠ obW (parseWhole PWo 5 70 file s)) : ¬ParseWholeLaw f := fun h => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨m, hm⟩ := whole_at parseWhole_law hy
  obtain ⟨k, hk⟩ := whole_at h hz
  have a := hf (m + k)
  rw [hk _ (by omega), hm _ (by omega)] at a
  rw [hy, hz, a] at hd; exact hd rfl
theorem wPw1_no : ¬ParseWholeLaw wPw1 := whole_no (E' := PWo) (file := 95) (s := sP { p0 with close := some 90 })
  (g := fun | some (.ok r, s) => some ((do match (← now fun s => getXP s 70).close with | some g => PWo.call g [] | none => return r : PM Obj) s) | r => r) (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wPw2_no : ¬ParseWholeLaw wPw2 := whole_no (file := 94) (s := sP p0) (g := id) (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wPw3_no : ¬ParseWholeLaw wPw3 := whole_no (file := 94) (s := sP p0) (g := id) (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wPw4_no : ¬ParseWholeLaw wPw4 := whole_no (E' := PWo) (file := 96) (s := sP p0) (g := fun | some (.error (.user 96), s) => some (.ok PWo.none, s) | r => r) (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)

abbrev Pe := PIO W → Obj → Obj → Option Obj → PM Obj
/-- `_setevents` for any target; that keeps the old events; without events all of them; an unknown name is ignored -/
def wPe1 : Pe := fun E => setEvents { E with isBuilder := fun _ => true }
def wPe2 : Pe := fun E a q e => do let b ← now fun s => (s.bld 80).startEvent; let r ← setEvents E a q e; updB 80 fun x => { x with startEvent := b }; return r
def wPe3 : Pe := fun E a q e => do let r ← setEvents E a q e; (if e = none then updB 80 fun x => { x with startEvent := x.endEvent } else pure ()); return r
def wPe4 : Pe := fun E a q e s => match setEvents E a q e s with | (.error (.py (.valueError _)), s) => (.ok E.none, s) | r => r
theorem wPe1_no : ¬SetEventsLaw wPe1 := fun h => np (((h PWo 70 1 none (sP p0)).2 1 rfl).1 rfl)
theorem setev_at {f : Pe} (h : SetEventsLaw f) (b : Builder) (hb : b = { b0 with startEvent := some 8 }) : obP (f PWo 70 1 none { sP { p0 with target := some 80 } with tb := fun x => if x = 80 then some b else none }) = obP (setEvents PWo 70 1 none { sP { p0 with target := some 80 } with tb := fun x => if x = 80 then some b else none }) := by
  subst hb; exact (at_ ((((h PWo 70 1 none _).2 80 rfl).2 rfl).1 (.inl rfl))).trans (by decide +kernel)
theorem wPe2_no : ¬SetEventsLaw wPe2 := fun h => nob (setev_at h _ rfl)
theorem wPe3_no : ¬SetEventsLaw wPe3 := fun h => nob (setev_at h _ rfl)
theorem wPe4_no : ¬SetEventsLaw wPe4 := fun h => np ((((h PWo 70 1 (some 52) (sP { p0 with target := some 80 })).2 80 rfl).2 rfl).2 52 rfl (by decide) |>.1 rfl |>.2 _ _ rfl)

/-- Without the word; without the last number; with the numbers turned round -/
def wPv1 : Pq := fun E _ => E.newStr (toString E.version.1 ++ "." ++ toString E.version.2.1 ++ "." ++ toString E.version.2.2)
def wPv2 : Pq := fun E _ => E.newStr ("Expat " ++ toString E.version.1 ++ "." ++ toString E.version.2.1)
def wPv3 : Pq := fun E _ => E.newStr ("expat_" ++ toString E.version.1 ++ "." ++ toString E.version.2.1 ++ "." ++ toString E.version.2.2)
theorem wPv1_no : ¬VersionLaw wPv1 := fun h => np (h PWo 70 (sP p0) 2 9 0 rfl)
theorem wPv2_no : ¬VersionLaw wPv2 := fun h => np (h PWo 70 (sP p0) 2 9 0 rfl)
theorem wPv3_no : ¬VersionLaw wPv3 := fun h => np (h PWo 70 (sP p0) 2 9 0 rfl)
end PyLean.TextLibs.EtC
