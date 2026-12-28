import PyLean.TextLibs.Em.Heads

/-! `FeedParser._parsegen` (Lib/email/feedparser.py:218-470) on the lines of a text, with the stack of matchers of `BufferedSubFile` (:60-99), and the tree of parts -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Pg

open PyLean PyLean.TextLibs.Em.Hd

abbrev Str := List Nat

/-! ### The body -/
/-- What the parser asks of the headers of a message: `get_content_type()` is message/delivery-status; else its main type is message, or multipart, or another -/
inductive Kind | delivery | message | multi | other
  deriving DecidableEq, Repr
/-- `digest`: the type is multipart/digest; `boundary`: get_boundary(); `badCte`: a Content-Transfer-Encoding other than 7bit, 8bit and binary -/
structure Info where
  kind : Kind
  digest : Bool := false
  boundary : Option Str := none
  badCte : Bool := false
inductive Defect | missingSeparator | noBoundary | badCte | noStart | noClose
  deriving DecidableEq, Repr
/-- A message: what _parse_headers does to it, if its default type is message/rfc822, its kind, the defects of this function, the payload (a text, or the parts if there are any, or None), preamble and epilogue -/
inductive Msg | mk (evs : List Ev) (dig : Bool) (kind : Kind) (defects : List Defect) (text : Option Str) (parts : List Msg) (pre epi : Option Str)
/-- `headerRE.match(line)` -/
def isHead (l : Str) : Bool := (PyLean.CoreLibs.Cli.cs "From ").isPrefixOf l || l.head? == some 32 || l.head? == some 9 || (l.dropWhile fun c => 33 ≤ c && c ≤ 126 && c != 58).head? == some 58
/-- `NLCRE.match(line)` -/
def isNlLine (l : Str) : Bool := l.head? == some 13 || l.head? == some 10
/-- `boundarymatch`: a delimiter, or the end, with whether there is a line separator behind it -/
inductive Mark | delim | close (sep : Bool)
  deriving DecidableEq, Repr
def markOf (sep l : Str) : Option Mark :=
  if sep.isPrefixOf l then
    let t := l.drop sep.length
    let e := [45, 45].isPrefixOf t
    let u := (if e then t.drop 2 else t).dropWhile fun c => c == 32 || c == 9
    if u = [] ∨ u = [10] ∨ u = [13] ∨ u = [13, 10] then some (if e then .close (u != []) else .delim) else none
  else none
/-- A matcher on the stack: NLCRE.match or boundarymatch -/
inductive Matcher | nl | bound (sep : Str)
def Matcher.hits (l : Str) : Matcher → Bool | .nl => isNlLine l | .bound s => (markOf s l).isSome
def stops (st : List Matcher) (l : Str) : Bool := st.any (·.hits l)
/-- `readline()` of a closed input: the line, and the lines that are left -/
def readline (st : List Matcher) : List Str → Str × List Str
  | [] => ([], [])
  | l :: r => if stops st l then ([], l :: r) else (l, r)
/-- `for line in self._input: lines.append(line)` -/
def readAll (st : List Matcher) : List Str → List Str × List Str
  | [] => ([], [])
  | l :: r => if stops st l then ([], l :: r) else if l = [] then ([], r) else let x := readAll st r; (l :: x.1, x.2)
/-- The loop over the headers (:223-238): the headers, the line that is none, and the rest -/
def readHeads (st : List Matcher) : List Str → List Str × Option Str × List Str
  | [] => ([], none, [])
  | l :: r => if stops st l then ([], none, l :: r) else if l = [] then ([], none, r) else
    if isHead l then let x := readHeads st r; (l :: x.1, x.2) else ([], some l, r)
/-- The line that _parse_headers gives back -/
def pushed (evs : List Ev) : List Str := match evs.getLast? with | some (.unread l) => [l] | _ => []
/-- `NLCRE_eol` cut off -/
def dropEol (t : Str) : Str := chop t
/-- What is done to `self._last` after a part (:352-368). `_last` is the message made last, but a multipart that had parts is `_last` again: so in a message of the main type message it is that of its last part. -/
def trim : Nat → Msg → Msg
  | 0, m => m
  | n + 1, .mk e d k f t ps p q => match k with
    | .multi => .mk e d k f t ps p (if q = some [] then none else q.map dropEol)
    | .other => .mk e d k f (t.map dropEol) ps p q
    | _ => match ps.getLast? with
      | some x => .mk e d k f t (ps.dropLast ++ [trim n x]) p q
      | none => .mk e d k f t ps p q
def Msg.depth : Msg → Nat
  | .mk _ _ _ _ _ ps _ _ => 1 + go ps
where go : List Msg → Nat | [] => 0 | m :: r => max m.depth (go r)
def trimLast (m : Msg) : Msg := trim m.depth m
abbrev Rec := Bool → List Matcher → List Str → Option (Msg × List Str)
/-- The blocks of message/delivery-status (:267-306); None if the passes n do not do -/
def blocksF (rec : Rec) (st : List Matcher) : Nat → List Str → Option (List Msg × List Str)
  | 0, _ => none
  | n + 1, rest => match rec false (.nl :: st) rest with
    | none => none
    | some (m, r) =>
      let r := (readline st r).2
      let (l, r) := readline st r
      if l = [] then some ([m], r) else (blocksF rec st n (l :: r)).map fun x => (m :: x.1, x.2)
/-- The lines before the first boundary (:341-374), how it ends, and the rest; a delimiter is given back -/
def readPre (st : List Matcher) (sep : Str) : List Str → List Str × Option Mark × List Str
  | [] => ([], none, [])
  | l :: r => if stops st l then ([], none, l :: r) else if l = [] then ([], none, r) else
    match markOf sep l with
    | some .delim => ([], some .delim, l :: r)
    | some (.close s) => ([], some (.close s), r)
    | none => let x := readPre st sep r; (l :: x.1, x.2)
/-- `Consume any multiple boundary lines that may be following` (:379-387); an empty line, the end, is given back too -/
def skipMarks (st : List Matcher) (sep : Str) : List Str → List Str
  | [] => [[]]
  | l :: r => if stops st l then [] :: l :: r else if (markOf sep l).isSome then skipMarks st sep r else l :: r
/-- The loop from the first delimiter on, which is the next line: the parts, and how it ends. None if the passes do not do or the assertion fails. -/
def partsF (rec : Rec) (dig : Bool) (st : List Matcher) (sep : Str) : Nat → List Str → Option (List Msg × Option Bool × List Str)
  | 0, _ => none
  | n + 1, rest =>
    let (l, r) := readline st rest
    if l = [] then some ([], none, r) else
    match markOf sep l with
    | some (.close s) => some ([], some s, r)
    | none => none
    | some .delim => match rec dig (.bound sep :: st) (skipMarks st sep r) with
      | none => none
      | some (m, r) => (partsF rec dig st sep n r).map fun x => (trimLast m :: x.1, x.2)
/-- `self._cur.epilogue` (:436-452) -/
def epilogueOf (s : Bool) (ls : List Str) : Str := if s then ls.flatten else match ls with
  | [] => []
  | l :: r => (match l with | 13 :: 10 :: t => t | 13 :: t => t | 10 :: t => t | t => t) ++ r.flatten
/-- `self._cur.preamble` (:365-374), None if no line is before the delimiter -/
def preambleOf (ls : List Str) : Option Str := if ls = [] then none else some (ls.dropLast.flatten ++ dropEol (ls.getLast?.getD []))
def step (I : Bool → List Ev → Info) (rec : Rec) : Rec := fun dig st rest =>
  let (hs, o, r) := readHeads st rest
  let (miss, r) := match o with
    | none => ([], r)
    | some l => if isNlLine l then ([], r) else ([Defect.missingSeparator], l :: r)
  let evs := (parseHeaders false hs).1
  let r := pushed evs ++ r
  let i := I dig evs
  let mk := fun d t ps p q => Msg.mk evs dig i.kind (miss ++ d) t ps p q
  match i.kind with
  | .delivery => (blocksF rec st (r.length + 1) r).map fun x => (mk [] none x.1 none none, x.2)
  | .message => (rec false st r).map fun x => (mk [] none [x.1] none none, x.2)
  | .other => let x := readAll st r; some (mk [] (some x.1.flatten) [] none none, x.2)
  | .multi => match i.boundary with
    | none => let x := readAll st r; some (mk [.noBoundary] (some x.1.flatten) [] none none, x.2)
    | some b =>
      let sep := 45 :: 45 :: b
      let c := if i.badCte then [Defect.badCte] else []
      let (ls, e, r) := readPre st sep r
      match e with
      | some .delim => match partsF rec i.digest st sep (r.length + 1) r with
        | none => none
        | some (ps, none, r) => some (mk (c ++ [.noClose]) none ps (preambleOf ls) none, r)
        | some (ps, some s, r) => let x := readAll st r; some (mk c none ps (preambleOf ls) (some (epilogueOf s x.1)), x.2)
      | _ => some (mk (c ++ [.noStart]) (some ls.flatten) [] none (some []), (readAll st r).2)
def parseF (I : Bool → List Ev → Info) : Nat → Rec
  | 0 => fun _ _ _ => none
  | n + 1 => step I (parseF I n)
/-- The message of the lines of a whole text -/
def parsegen (I : Bool → List Ev → Info) (lines : List Str) : Option Msg := (parseF I (2 * lines.length + 1) false [] lines).map (·.1)

/-! ### What it says: a grammar of the lines -/
/-- The blocks of a delivery status: a blank line ends each, and is left out; the lines behind the last blank line are a block only if there are any -/
inductive Blocks (P : Bool → List Str → Msg → Prop) : List Str → List Msg → Prop
  | last (L m) : (∀ l ∈ L, isNlLine l = false) → P false L m → Blocks P L [m]
  | end_ (L b m) : (∀ l ∈ L, isNlLine l = false) → isNlLine b = true → P false L m → Blocks P (L ++ [b]) [m]
  | more (L b m R ms) : (∀ l ∈ L, isNlLine l = false) → isNlLine b = true → P false L m → R ≠ [] → Blocks P R ms → Blocks P (L ++ b :: R) (m :: ms)
set_option inductive.autoPromoteIndices false in
/-- From a delimiter on: boundary lines in a row count as one; then the lines of the part, up to the next boundary line. The end is a closing line, with the lines of the epilogue, or the end of the lines. -/
inductive Parts (P : Bool → List Str → Msg → Prop) : Bool → Str → List Str → List Msg → Option (Bool × List Str) → Prop
  | open_ (dig sep d ds L m) : markOf sep d = some .delim → (∀ l ∈ ds, (markOf sep l).isSome = true) → (∀ l ∈ L, markOf sep l = none) → P dig L m → Parts P dig sep (d :: (ds ++ L)) [trimLast m] none
  | close (dig sep d ds L m c s E) : markOf sep d = some .delim → (∀ l ∈ ds, (markOf sep l).isSome = true) → L ≠ [] → (∀ l ∈ L, markOf sep l = none) → P dig L m → markOf sep c = some (.close s) →
      Parts P dig sep (d :: (ds ++ (L ++ c :: E))) [trimLast m] (some (s, E))
  | more (dig sep d ds L m d' R ms e) : markOf sep d = some .delim → (∀ l ∈ ds, (markOf sep l).isSome = true) → L ≠ [] → (∀ l ∈ L, markOf sep l = none) → P dig L m → markOf sep d' = some .delim →
      Parts P dig sep (d' :: R) ms e → Parts P dig sep (d :: (ds ++ (L ++ d' :: R))) (trimLast m :: ms) e
/-- The header lines and the body: the headers are the lines up to the first that is no header; a blank line there is left out, for another one a defect is noted; a From line at the end of the headers goes to the body -/
inductive Cut : List Str → List Str → List Str → List Defect → Prop
  | all (hs) : (∀ l ∈ hs, isHead l = true) → Cut hs hs (pushed (parseHeaders false hs).1) []
  | blank (hs b B) : (∀ l ∈ hs, isHead l = true) → isHead b = false → isNlLine b = true → Cut (hs ++ b :: B) hs (pushed (parseHeaders false hs).1 ++ B) []
  | body (hs b B) : (∀ l ∈ hs, isHead l = true) → isHead b = false → isNlLine b = false → Cut (hs ++ b :: B) hs (pushed (parseHeaders false hs).1 ++ b :: B) [.missingSeparator]
/-- The message of the lines L, for each type that the headers have; dig: it is a part of a multipart/digest -/
inductive Is (I : Bool → List Ev → Info) : Bool → List Str → Msg → Prop
  | leaf dig L hs B d : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .other → Is I dig L (.mk (parseHeaders false hs).1 dig .other (d ++ []) (some B.flatten) [] none none)
  | nested dig L hs B d m : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .message → Is I false B m → Is I dig L (.mk (parseHeaders false hs).1 dig .message (d ++ []) none [m] none none)
  | delivery dig L hs B d ms : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .delivery → Blocks (Is I) B ms → Is I dig L (.mk (parseHeaders false hs).1 dig .delivery (d ++ []) none ms none none)
  | noBoundary dig L hs B d : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .multi → (I dig (parseHeaders false hs).1).boundary = none → Is I dig L (.mk (parseHeaders false hs).1 dig .multi (d ++ [.noBoundary]) (some B.flatten) [] none none)
  | noStart dig L hs B d b E pre : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .multi → (I dig (parseHeaders false hs).1).boundary = some b → B = pre ++ E → (∀ l ∈ pre, markOf (45 :: 45 :: b) l = none) →
      (E = [] ∨ ∃ c s E', E = c :: E' ∧ markOf (45 :: 45 :: b) c = some (.close s)) →
      Is I dig L (.mk (parseHeaders false hs).1 dig .multi (d ++ ((if (I dig (parseHeaders false hs).1).badCte then [.badCte] else []) ++ [.noStart])) (some pre.flatten) [] none (some []))
  | multi dig L hs B d b pre R ps e : Cut L hs B d → (I dig (parseHeaders false hs).1).kind = .multi → (I dig (parseHeaders false hs).1).boundary = some b → B = pre ++ R → (∀ l ∈ pre, markOf (45 :: 45 :: b) l = none) →
      Parts (Is I) (I dig (parseHeaders false hs).1).digest (45 :: 45 :: b) R ps e →
      Is I dig L (.mk (parseHeaders false hs).1 dig .multi (d ++ ((if (I dig (parseHeaders false hs).1).badCte then [.badCte] else []) ++ if e.isSome then [] else [.noClose])) none ps (preambleOf pre) (e.map fun x => epilogueOf x.1 x.2))
/-- A message without headers has its default type: text/plain, or message/rfc822 in a digest. -/
def Default (I : Bool → List Ev → Info) : Prop := (I false []).kind = .other ∧ (I true []).kind = .message
abbrev Fn := (Bool → List Ev → Info) → List Str → Option Msg
/-- The lines of a text, none of them empty, have one reading, and it is what f gives -/
def ParseLaw (f : Fn) : Prop := ∀ I, Default I → ∀ L : List Str, [] ∉ L → (∃ m, Is I false L m) ∧ ∀ m, Is I false L m → f I L = some m
/-! ### Proof -/
def Clean (st : List Matcher) (L : List Str) : Prop := ∀ l ∈ L, stops st l = false ∧ l ≠ []
def Tail (st : List Matcher) (T : List Str) : Prop := T = [] ∨ ∃ l r, T = l :: r ∧ stops st l = true
theorem Clean.tail {st l L} (h : Clean st (l :: L)) : Clean st L := fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem Clean.left {st A B} (h : Clean st (A ++ B)) : Clean st A := fun x hx => h x (List.mem_append_left _ hx)
theorem Clean.right {st A B} (h : Clean st (A ++ B)) : Clean st B := fun x hx => h x (List.mem_append_right _ hx)
theorem Clean.app {st A B} (h : Clean st A) (g : Clean st B) : Clean st (A ++ B) := fun x hx => (List.mem_append.1 hx).elim (h x) (g x)
theorem readAll_tail {st T} (h : Tail st T) : readAll st T = ([], T) := by
  rcases h with rfl | ⟨l, r, rfl, h⟩
  · rfl
  · simp [readAll, h]
theorem readAll_ok {st T} (h : Tail st T) : ∀ {L}, Clean st L → readAll st (L ++ T) = (L, T)
  | [], _ => readAll_tail h
  | l :: L, c => by
    have := c l (List.mem_cons_self ..)
    simp [readAll, this.1, this.2, readAll_ok h c.tail]
theorem readline_tail {st T} (h : Tail st T) : readline st T = ([], T) := by
  rcases h with rfl | ⟨l, r, rfl, h⟩
  · rfl
  · simp [readline, h]
theorem readline_ok {st l r} (h : stops st l = false) : readline st (l :: r) = (l, r) := by simp [readline, h]
theorem readHeads_tail {st T} (h : Tail st T) : readHeads st T = ([], none, T) := by
  rcases h with rfl | ⟨l, r, rfl, h⟩
  · rfl
  · simp [readHeads, h]
theorem readHeads_all {st T} (h : Tail st T) : ∀ {L}, Clean st L → (∀ l ∈ L, isHead l = true) → readHeads st (L ++ T) = (L, none, T)
  | [], _, _ => readHeads_tail h
  | l :: L, c, g => by
    have := c l (List.mem_cons_self ..)
    simp [readHeads, this.1, this.2, g l (List.mem_cons_self ..), readHeads_all h c.tail fun x hx => g x (List.mem_cons_of_mem _ hx)]
theorem readHeads_some {st b R} (hb : isHead b = false) (cb : stops st b = false ∧ b ≠ []) : ∀ {L}, Clean st L → (∀ l ∈ L, isHead l = true) → readHeads st (L ++ b :: R) = (L, some b, R)
  | [], _, _ => by simp [readHeads, cb.1, cb.2, hb]
  | l :: L, c, g => by
    have := c l (List.mem_cons_self ..)
    simp [readHeads, this.1, this.2, g l (List.mem_cons_self ..), readHeads_some hb cb c.tail fun x hx => g x (List.mem_cons_of_mem _ hx)]
theorem readPre_ok {st sep R} : ∀ {L}, Clean st L → (∀ l ∈ L, markOf sep l = none) → readPre st sep (L ++ R) = (L ++ (readPre st sep R).1, (readPre st sep R).2)
  | [], _, _ => rfl
  | l :: L, c, g => by
    have := c l (List.mem_cons_self ..)
    simp [readPre, this.1, this.2, g l (List.mem_cons_self ..), readPre_ok (R := R) c.tail fun x hx => g x (List.mem_cons_of_mem _ hx)]
theorem readPre_tail {st sep T} (h : Tail st T) : readPre st sep T = ([], none, T) := by
  rcases h with rfl | ⟨l, r, rfl, h⟩
  · rfl
  · simp [readPre, h]
theorem skipMarks_ok {st sep R} : ∀ {ds}, Clean st ds → (∀ l ∈ ds, (markOf sep l).isSome = true) → skipMarks st sep (ds ++ R) = skipMarks st sep R
  | [], _, _ => rfl
  | l :: L, c, g => by
    have := c l (List.mem_cons_self ..)
    simp [skipMarks, this.1, g l (List.mem_cons_self ..), skipMarks_ok (R := R) c.tail fun x hx => g x (List.mem_cons_of_mem _ hx)]
theorem skipMarks_tail {st sep T} (h : Tail st T) : skipMarks st sep T = [] :: T := by
  rcases h with rfl | ⟨l, r, rfl, h⟩
  · rfl
  · simp [skipMarks, h]
theorem skipMarks_none {st sep l R} (h : stops st l = false) (g : markOf sep l = none) : skipMarks st sep (l :: R) = l :: R := by simp [skipMarks, h, g]
theorem pushed_mem {hs l} (h : l ∈ pushed (parseHeaders false hs).1) : l ∈ hs := by
  have key : ∀ (n : Nat) (ls : List Str) (i : Nat) (last : Option (Str × List Str)), Ev.unread l ∈ (loop false n i ls last).1 → l ∈ ls := by
    intro n ls
    have fl : ∀ o, Ev.unread l ∉ flush o := by intro o; cases o <;> simp [flush, source]
    induction ls with
    | nil => intro i last h; exact absurd h (fl _)
    | cons a r ih =>
      intro i last h
      unfold loop at h
      cases a with
      | nil => simp at h
      | cons c t =>
        simp only [Bool.false_eq_true, if_false] at h
        repeat' split at h
        all_goals try simp only [List.mem_append, List.mem_singleton, reduceCtorEq, List.nil_append, fl, false_or, or_false, Ev.unread.injEq] at h
        all_goals first
          | exact List.mem_cons_of_mem _ (ih _ _ h)
          | (rw [h]; exact List.mem_cons_self ..)
  unfold pushed at h
  split at h
  · next e => rw [List.mem_singleton] at h; subst h; exact key _ _ _ _ (List.mem_of_getLast? e)
  · simp at h
/-- A From line that goes back is not the only header -/
theorem pushed_len (hs : List Str) : (pushed (parseHeaders false hs).1).length ≤ hs.length ∧ (hs ≠ [] → (pushed (parseHeaders false hs).1).length ≤ 1) := by
  constructor
  · cases hs with
    | nil => decide
    | cons a r => unfold pushed; split <;> simp
  · intro _; unfold pushed; split <;> simp
theorem pushed_one (a : Str) : pushed (parseHeaders false [a]).1 = [] := by
  unfold parseHeaders loop
  cases a with
  | nil => rfl
  | cons c t =>
    simp only [Bool.false_eq_true, if_false, List.length_singleton]
    repeat' split
    all_goals first
      | rfl
      | (simp [loop, flush, pushed, source])
theorem cut_len {L hs B d} (h : Cut L hs B d) : B.length ≤ L.length ∧ (hs ≠ [] → B.length < L.length) := by
  have p : (pushed (parseHeaders false hs).1).length ≤ hs.length ∧ (hs ≠ [] → (pushed (parseHeaders false hs).1).length < hs.length) := by
    match hs with
    | [] => decide
    | [a] => rw [pushed_one]; simp
    | a :: b :: r => have := (pushed_len (a :: b :: r)).2 (by simp); simp only [List.length_cons] at *; omega
  cases h <;> (try simp only [List.length_append, List.length_cons]) <;> refine ⟨by omega, fun g => ?_⟩ <;> have := p.2 g <;> omega
theorem cut_clean {st L hs B d} (h : Cut L hs B d) (c : Clean st L) : Clean st B := by
  cases h with
  | all => exact fun l hl => c l (pushed_mem hl)
  | blank _ b B => exact Clean.app (fun l hl => c.left l (pushed_mem hl)) c.right.tail
  | body _ b B => exact Clean.app (fun l hl => c.left l (pushed_mem hl)) c.right
/-- After the headers: what the step does for each kind -/
def rest (I : Bool → List Ev → Info) (rec : Rec) (dig : Bool) (st : List Matcher) (miss : List Defect) (evs : List Ev) (r : List Str) : Option (Msg × List Str) :=
  let i := I dig evs
  let mk := fun d t ps p q => Msg.mk evs dig i.kind (miss ++ d) t ps p q
  match i.kind with
  | .delivery => (blocksF rec st (r.length + 1) r).map fun x => (mk [] none x.1 none none, x.2)
  | .message => (rec false st r).map fun x => (mk [] none [x.1] none none, x.2)
  | .other => let x := readAll st r; some (mk [] (some x.1.flatten) [] none none, x.2)
  | .multi => match i.boundary with
    | none => let x := readAll st r; some (mk [.noBoundary] (some x.1.flatten) [] none none, x.2)
    | some b =>
      let sep := 45 :: 45 :: b
      let c := if i.badCte then [Defect.badCte] else []
      let (ls, e, r) := readPre st sep r
      match e with
      | some .delim => match partsF rec i.digest st sep (r.length + 1) r with
        | none => none
        | some (ps, none, r) => some (mk (c ++ [.noClose]) none ps (preambleOf ls) none, r)
        | some (ps, some s, r) => let x := readAll st r; some (mk c none ps (preambleOf ls) (some (epilogueOf s x.1)), x.2)
      | _ => some (mk (c ++ [.noStart]) (some ls.flatten) [] none (some []), (readAll st r).2)
theorem step_cut {I rec dig st L hs B d T} (h : Cut L hs B d) (c : Clean st L) (t : Tail st T) :
    step I rec dig st (L ++ T) = rest I rec dig st d (parseHeaders false hs).1 (B ++ T) := by
  cases h with
  | all _ g => unfold step; rw [readHeads_all t c g]; rfl
  | blank _ b B g h1 h2 =>
    unfold step; rw [List.append_assoc, List.cons_append, readHeads_some h1 (c.right b (List.mem_cons_self ..)) c.left g]; dsimp only; rw [if_pos h2, List.append_assoc]; rfl
  | body _ b B g h1 h2 =>
    unfold step; rw [List.append_assoc, List.cons_append, readHeads_some h1 (c.right b (List.mem_cons_self ..)) c.left g]; dsimp only; rw [if_neg (by simp [h2]), List.append_assoc]; rfl
theorem step_empty {I rec dig st T} (s : stops st [] = false) (t : Tail st T) : step I rec dig st ([] :: T) = step I rec dig st T := by
  unfold step; rw [readHeads_tail t]; simp [readHeads, s]
/-- What the recursion gives for the parts of a body with at most n lines -/
def Good (I : Bool → List Ev → Info) (rec : Rec) (dig : Bool) (n : Nat) : Prop := ∀ st L T m, stops st [] = false → Clean st L → Tail st T → L.length ≤ n → Is I dig L m → rec dig st (L ++ T) = some (m, T) ∧ (rec dig st ([] :: T) = rec dig st T)
theorem Good.mono {I rec dig n n'} (h : Good I rec dig n) (l : n' ≤ n) : Good I rec dig n' := fun st L T m a b c d e => h st L T m a b c (Nat.le_trans d l) e
theorem stops_cons (m : Matcher) (st l) : stops (m :: st) l = (m.hits l || stops st l) := rfl
theorem tail_cons {m st T} (t : Tail st T) : Tail (m :: st) T := by
  rcases t with rfl | ⟨l, r, rfl, h⟩
  · exact .inl rfl
  · exact .inr ⟨l, r, rfl, by rw [stops_cons, h, Bool.or_true]⟩
theorem blocks_ok {I rec} {st : List Matcher} {T} (s : stops st [] = false) (t : Tail st T) {B ms} (h : Blocks (Is I) B ms) :
    Clean st B → Good I rec false B.length → ∀ n, B.length < n → blocksF rec st n (B ++ T) = some (ms, T) := by
  have s' : stops (.nl :: st) [] = false := by rw [stops_cons, s]; rfl
  have cl : ∀ {L}, Clean st L → (∀ l ∈ L, isNlLine l = false) → Clean (.nl :: st) L := fun c g l hl => ⟨by rw [stops_cons, (c l hl).1]; simp [Matcher.hits, g l hl], (c l hl).2⟩
  induction h with
  | last L m g p =>
    intro c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold blocksF; rw [(G _ L T m s' (cl c g) (tail_cons t) (Nat.le_refl _) p).1]; dsimp only; rw [readline_tail t]; dsimp only; rw [readline_tail t]; rfl
  | end_ L b m g hb p =>
    intro c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have tb : Tail (.nl :: st) (b :: T) := .inr ⟨b, T, rfl, by rw [stops_cons]; simp [Matcher.hits, hb]⟩
    unfold blocksF; rw [List.append_assoc, List.singleton_append, (G _ L (b :: T) m s' (cl c.left g) tb (by simp) p).1]; dsimp only
    rw [readline_ok (c.right b (List.mem_cons_self ..)).1]; dsimp only; rw [readline_tail t]; rfl
  | more L b m R ms g hb p hR _ ih =>
    intro c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have tb : Tail (.nl :: st) (b :: (R ++ T)) := .inr ⟨b, _, rfl, by rw [stops_cons]; simp [Matcher.hits, hb]⟩
    have cR := c.right.tail
    have e := ih cR (G.mono (by simp; omega)) n (by simp at hn; omega)
    unfold blocksF; rw [List.append_assoc, List.cons_append, (G _ L _ m s' (cl c.left g) tb (by simp) p).1]; dsimp only
    rw [readline_ok (c.right b (List.mem_cons_self ..)).1]; dsimp only
    cases R with
    | nil => exact absurd rfl hR
    | cons a R =>
      have ha := cR a (List.mem_cons_self ..)
      rw [List.cons_append, readline_ok ha.1]; dsimp only; rw [if_neg ha.2, ← List.cons_append, e]; rfl
/-- The lines behind the closing line -/
def epi : Option (Bool × List Str) → List Str | none => [] | some x => x.2
theorem parts_ok {I rec} {st : List Matcher} {T} (s : stops st [] = false) (t : Tail st T) {dig sep R ps e} (h : Parts (Is I) dig sep R ps e) :
    (markOf sep [] = none) → Clean st R → Good I rec dig (R.length - 1) → ∀ n, R.length < n → partsF rec dig st sep n (R ++ T) = some (ps, e.map (·.1), epi e ++ T) := by
  have cl : ∀ {sep L}, Clean st L → (∀ l ∈ L, markOf sep l = none) → Clean (.bound sep :: st) L := fun c g l hl => ⟨by rw [stops_cons, (c l hl).1]; simp [Matcher.hits, g l hl], (c l hl).2⟩
  have sk : ∀ {sep ds L X}, Clean st ds → (∀ l ∈ ds, (markOf sep l).isSome = true) → L ≠ [] → Clean st L → (∀ l ∈ L, markOf sep l = none) → skipMarks st sep (ds ++ (L ++ X)) = L ++ X := by
    intro sep ds L X c g hL cL gL
    rw [skipMarks_ok c g]
    cases L with
    | nil => exact absurd rfl hL
    | cons a L => exact skipMarks_none (cL a (List.mem_cons_self ..)).1 (gL a (List.mem_cons_self ..))
  induction h with
  | open_ dig sep d ds L m hd hds hL p =>
    intro h0 c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have s' : stops (.bound sep :: st) [] = false := by rw [stops_cons, s]; simp [Matcher.hits, h0]
    have cd := c d (List.mem_cons_self ..)
    have cL := c.tail.right
    have q := G _ L T m s' (cl cL hL) (tail_cons t) (by simp) p
    have : rec dig (.bound sep :: st) (skipMarks st sep (ds ++ (L ++ T))) = some (m, T) := by
      cases L with
      | nil => rw [skipMarks_ok c.tail.left hds, List.nil_append, skipMarks_tail t, q.2]; exact q.1
      | cons a L => rw [sk c.tail.left hds (by simp) cL hL]; exact q.1
    unfold partsF; rw [List.cons_append, readline_ok cd.1]; dsimp only; rw [if_neg cd.2, hd]; dsimp only; rw [List.append_assoc, this]; dsimp only
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold partsF; rw [readline_tail t]; rfl
  | close dig sep d ds L m b s1 E hd hds hn0 hL p hb =>
    intro h0 c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have s' : stops (.bound sep :: st) [] = false := by rw [stops_cons, s]; simp [Matcher.hits, h0]
    have cd := c d (List.mem_cons_self ..)
    have cL := c.tail.right.left
    have cb := c.tail.right.right b (List.mem_cons_self ..)
    have q := G _ L (b :: (E ++ T)) m s' (cl cL hL) (.inr ⟨b, _, rfl, by rw [stops_cons]; simp [Matcher.hits, hb]⟩) (by simp; omega) p
    unfold partsF; rw [List.cons_append, readline_ok cd.1]; dsimp only; rw [if_neg cd.2, hd]; dsimp only
    rw [List.append_assoc, List.append_assoc, List.cons_append, sk c.tail.left hds hn0 cL hL, q.1]; dsimp only
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold partsF; rw [readline_ok cb.1]; dsimp only; rw [if_neg cb.2, hb]; rfl
  | more dig sep d ds L m d' R ms e hd hds hn0 hL p hd' _ ih =>
    intro h0 c G n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have s' : stops (.bound sep :: st) [] = false := by rw [stops_cons, s]; simp [Matcher.hits, h0]
    have cd := c d (List.mem_cons_self ..)
    have cL := c.tail.right.left
    have q := G _ L (d' :: (R ++ T)) m s' (cl cL hL) (.inr ⟨d', _, rfl, by rw [stops_cons]; simp [Matcher.hits, hd']⟩) (by simp; omega) p
    have e1 := ih h0 c.tail.right.right (G.mono (by simp; omega)) n (by simp at hn ⊢; omega)
    unfold partsF; rw [List.cons_append, readline_ok cd.1]; dsimp only; rw [if_neg cd.2, hd]; dsimp only
    rw [List.append_assoc, List.append_assoc, List.cons_append, sk c.tail.left hds hn0 cL hL, q.1]; dsimp only
    rw [← List.cons_append, e1]; rfl
theorem mark_nil (b : Str) : markOf (45 :: 45 :: b) [] = none := rfl
theorem evs_nil : (parseHeaders false []).1 = [] := rfl
/-- Two passes for each line, and one more for a message of a digest -/
theorem parse_ok (I) (D : Default I) : ∀ n dig, Good I (parseF I n) dig ((n - (if dig then 2 else 1)) / 2) ∨ n < (if dig then 2 else 1) := by
  intro n
  induction n with
  | zero => intro dig; right; cases dig <;> decide
  | succ n ih =>
    intro dig
    by_cases hn : n + 1 < (if dig then 2 else 1)
    · exact .inr hn
    left
    intro st L T m s c t len h
    refine ⟨?_, step_empty s t⟩
    show step I (parseF I n) dig st (L ++ T) = _
    have use : ∀ {hs B d} (dg : Bool) (k : Nat), Cut L hs B d → (I dig (parseHeaders false hs).1).kind ≠ .other → k ≤ B.length → (dg = false ∨ (hs ≠ [] ∧ k + 1 ≤ B.length)) → Good I (parseF I n) dg k := by
      intro hs B d dg k ct kd hk hh
      have l := cut_len ct
      have h0 : hs = [] → dig = true := by rintro rfl; cases dig; exact absurd D.1 kd; rfl
      rcases ih dg with g | g
      · refine g.mono ?_
        by_cases e : hs = []
        · have := h0 e; subst this
          rcases hh with rfl | hh
          · simp only [if_true, Bool.false_eq_true, if_false] at *; omega
          · exact absurd e hh.1
        · have := l.2 e
          rcases hh with rfl | hh <;> cases dig <;> (try cases dg) <;> simp only [if_true, Bool.false_eq_true, if_false] at * <;> omega
      · exfalso
        by_cases e : hs = []
        · have := h0 e; subst this
          rcases hh with rfl | hh
          · simp only [if_true, Bool.false_eq_true, if_false] at *; omega
          · exact absurd e hh.1
        · have := l.2 e
          rcases hh with rfl | hh <;> cases dig <;> (try cases dg) <;> simp only [if_true, Bool.false_eq_true, if_false] at * <;> omega
    cases h with
    | leaf _ _ hs B d ct k => rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only; rw [readAll_ok t (cut_clean ct c)]
    | nested _ _ hs B d m ct k p =>
      rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only
      rw [(use false B.length ct (by simp [k]) (Nat.le_refl _) (.inl rfl) st B T m s (cut_clean ct c) t (Nat.le_refl _) p).1]; rfl
    | delivery _ _ hs B d ms ct k p =>
      rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only
      rw [blocks_ok s t p (cut_clean ct c) (use false B.length ct (by simp [k]) (Nat.le_refl _) (.inl rfl)) _ (by simp; omega)]; rfl
    | noBoundary _ _ hs B d ct k b => rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only; rw [b]; dsimp only; rw [readAll_ok t (cut_clean ct c)]
    | noStart _ _ hs B d b E pre ct k hb e hp hE =>
      have cB := cut_clean ct c; subst e
      rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only; rw [hb]; dsimp only
      rw [List.append_assoc, readPre_ok cB.left hp]
      rcases hE with rfl | ⟨x, s1, E', rfl, hx⟩
      · rw [List.nil_append, readPre_tail t]; dsimp only; rw [readAll_tail t, List.append_nil]
      · have cx := cB.right x (List.mem_cons_self ..)
        have : readPre st (45 :: 45 :: b) (x :: E' ++ T) = ([], some (.close s1), E' ++ T) := by simp [readPre, cx.1, cx.2, hx]
        rw [this]; dsimp only; rw [readAll_ok t cB.right.tail, List.append_nil]
    | multi _ _ hs B d b pre R ps e ct k hb he hp p =>
      have cB := cut_clean ct c; subst he
      have hsne : (I dig (parseHeaders false hs).1).digest = false ∨ hs ≠ [] := by
        by_cases e0 : hs = []
        · subst e0; rw [evs_nil] at k; cases dig
          · rw [D.1] at k; cases k
          · rw [D.2] at k; cases k
        · exact .inr e0
      obtain ⟨x, R', rfl, hx⟩ : ∃ x R', R = x :: R' ∧ markOf (45 :: 45 :: b) x = some .delim := by cases p <;> exact ⟨_, _, rfl, by assumption⟩
      have cx := cB.right x (List.mem_cons_self ..)
      have rp : readPre st (45 :: 45 :: b) (x :: R' ++ T) = ([], some .delim, x :: R' ++ T) := by simp [readPre, cx.1, cx.2, hx]
      have po := parts_ok (rec := parseF I n) s t p (mark_nil b) cB.right (use _ _ ct (by simp [k]) (by simp; omega) (hsne.imp id fun h => ⟨h, by simp⟩)) ((x :: R' ++ T).length + 1) (by simp; omega)
      rw [step_cut ct c t]; unfold rest; dsimp only; rw [k]; dsimp only; rw [hb]; dsimp only
      rw [List.append_assoc, readPre_ok cB.left hp, rp]; dsimp only; rw [po]
      cases e with
      | none => simp [epi]
      | some e => obtain ⟨s1, E⟩ := e; dsimp only [Option.map, epi]; rw [readAll_ok t (by
          have : ∀ {dg sep R ps e}, Parts (Is I) dg sep R ps e → ∀ l ∈ epi e, l ∈ R := by
            intro dg sep R ps e h
            induction h with
            | open_ => intro l hl; cases hl
            | close => intro l hl; have hl' : l ∈ _ := hl; simp only [epi] at hl; simp [hl]
            | more _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => intro l hl; have := ih l hl; simp only [List.mem_cons] at this; simp only [List.mem_cons, List.mem_append]; rcases this with h | h <;> simp [h]
          exact fun l hl => cB.right l (this p l hl))]; simp
/-! Every text has a reading. -/
theorem split_at (P : Str → Bool) : ∀ L : List Str, (∀ l ∈ L, P l = false) ∨ ∃ A b B, L = A ++ b :: B ∧ (∀ l ∈ A, P l = false) ∧ P b = true
  | [] => .inl (by simp)
  | l :: L => by
    cases h : P l with
    | true => exact .inr ⟨[], l, L, rfl, by simp, h⟩
    | false =>
      rcases split_at P L with g | ⟨A, b, B, rfl, g, hb⟩
      · exact .inl (by simpa [h] using g)
      · exact .inr ⟨l :: A, b, B, rfl, by simpa [h] using g, hb⟩
theorem cut_exists (L : List Str) : ∃ hs B d, Cut L hs B d := by
  rcases split_at (fun l => !isHead l) L with g | ⟨A, b, B, rfl, g, hb⟩
  · exact ⟨_, _, _, .all L (by simpa using g)⟩
  · cases h : isNlLine b with
    | true => exact ⟨_, _, _, .blank A b B (by simpa using g) (by simpa using hb) h⟩
    | false => exact ⟨_, _, _, .body A b B (by simpa using g) (by simpa using hb) h⟩
theorem blocks_exists {P : Bool → List Str → Msg → Prop} : ∀ n B, B.length ≤ n → (∀ L, L.length ≤ n → ∃ m, P false L m) → ∃ ms, Blocks P B ms := by
  intro n B
  induction h : B.length using Nat.strongRecOn generalizing B with
  | ind k ih =>
    intro hn H; subst h
    rcases split_at isNlLine B with g | ⟨A, b, R, rfl, g, hb⟩
    · obtain ⟨m, hm⟩ := H B hn; exact ⟨_, .last _ _ g hm⟩
    · simp only [List.length_append, List.length_cons] at hn
      obtain ⟨m, hm⟩ := H A (by omega)
      by_cases hR : R = []
      · subst hR; exact ⟨_, .end_ _ _ _ g hb hm⟩
      · obtain ⟨ms, h⟩ := ih R.length (by simp; omega) R rfl (by omega) H
        exact ⟨_, .more _ _ _ _ _ g hb hm hR h⟩
theorem parts_exists {P : Bool → List Str → Msg → Prop} {dig sep} : ∀ n d R, markOf sep d = some .delim → R.length ≤ n → (∀ L, L.length ≤ n → ∃ m, P dig L m) → ∃ ps e, Parts P dig sep (d :: R) ps e := by
  intro n d R
  induction h : R.length using Nat.strongRecOn generalizing d R with
  | ind k ih =>
    intro hd hn H; subst h
    rcases split_at (fun l => (markOf sep l).isNone) R with g | ⟨ds, a, B, rfl, g, ha⟩
    · obtain ⟨m, hm⟩ := H [] (Nat.zero_le _)
      have := Parts.open_ dig sep d R [] m hd (by simpa [Option.isSome_iff_ne_none] using g) (by simp) hm
      exact ⟨_, _, by simpa using this⟩
    · have g' : ∀ l ∈ ds, (markOf sep l).isSome = true := by simpa [Option.isSome_iff_ne_none] using g
      have ha' : markOf sep a = none := by simpa using ha
      simp only [List.length_append, List.length_cons] at hn
      rcases split_at (fun l => (markOf sep l).isSome) (a :: B) with q | ⟨L, c, E, e, q, hc⟩
      · obtain ⟨m, hm⟩ := H (a :: B) (by simp; omega)
        exact ⟨_, _, .open_ dig sep d ds _ m hd g' (by simpa using q) hm⟩
      · have hL : L ≠ [] := by rintro rfl; simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1, ha'] at hc; cases hc
        have el := congrArg List.length e; simp only [List.length_append, List.length_cons] at el
        obtain ⟨m, hm⟩ := H L (by omega)
        rw [e]
        cases mc : markOf sep c with
        | none => rw [mc] at hc; cases hc
        | some x => cases x with
          | close s => exact ⟨_, _, .close dig sep d ds L m c s E hd g' hL (by simpa using q) hm mc⟩
          | delim =>
            obtain ⟨ms, e', h⟩ := ih E.length (by simp; omega) c E rfl mc (by omega) H
            exact ⟨_, _, .more dig sep d ds L m c E ms e' hd g' hL (by simpa using q) hm mc h⟩
theorem is_exists (I) (D : Default I) : ∀ n dig L, 2 * L.length + (if dig then 1 else 0) ≤ n → ∃ m, Is I dig L m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro dig L hn
    obtain ⟨hs, B, d, ct⟩ := cut_exists L
    have l := cut_len ct
    have h0 : (I dig (parseHeaders false hs).1).kind ≠ .other → hs = [] → dig = true ∧ (I dig (parseHeaders false hs).1).kind = .message := by
      rintro kd rfl; cases dig; exact absurd D.1 kd; exact ⟨rfl, D.2⟩
    have sub : (I dig (parseHeaders false hs).1).kind ≠ .other → ∀ L', L'.length ≤ B.length → ∃ m, Is I false L' m := by
      intro kd L' hl
      by_cases e : hs = []
      · have := (h0 kd e).1; subst this; exact ih (2 * L'.length) (by simp at hn; omega) false L' (by simp)
      · have := l.2 e; exact ih (2 * L'.length) (by cases dig <;> simp at hn <;> omega) false L' (by simp)
    cases k : (I dig (parseHeaders false hs).1).kind with
    | other => exact ⟨_, .leaf _ _ _ _ _ ct k⟩
    | message => obtain ⟨m, hm⟩ := sub (by simp [k]) B (Nat.le_refl _); exact ⟨_, .nested _ _ _ _ _ _ ct k hm⟩
    | delivery => obtain ⟨ms, hm⟩ := blocks_exists B.length B (Nat.le_refl _) (sub (by simp [k])); exact ⟨_, .delivery _ _ _ _ _ _ ct k hm⟩
    | multi =>
      have hne : hs ≠ [] := fun e => by have := (h0 (by simp [k]) e).2; rw [k] at this; cases this
      cases hb : (I dig (parseHeaders false hs).1).boundary with
      | none => exact ⟨_, .noBoundary _ _ _ _ _ ct k hb⟩
      | some b =>
        rcases split_at (fun l => (markOf (45 :: 45 :: b) l).isSome) B with q | ⟨pre, x, E, e, q, hx⟩
        · exact ⟨_, .noStart _ _ _ _ _ b [] B ct k hb (by simp) (by simpa using q) (.inl rfl)⟩
        · have el := congrArg List.length e; simp only [List.length_append, List.length_cons] at el
          have := l.2 hne
          cases mx : markOf (45 :: 45 :: b) x with
          | none => rw [mx] at hx; cases hx
          | some y => cases y with
            | close s => exact ⟨_, .noStart _ _ _ _ _ b (x :: E) pre ct k hb e (by simpa using q) (.inr ⟨x, s, E, rfl, mx⟩)⟩
            | delim =>
              obtain ⟨ps, e', h⟩ := parts_exists (P := Is I) (dig := (I dig (parseHeaders false hs).1).digest) E.length x E mx (Nat.le_refl _) fun L' hl =>
                ih (2 * L'.length + 1) (by cases dig <;> simp at hn <;> omega) _ L' (by split <;> omega)
              exact ⟨_, .multi _ _ _ _ _ b pre (x :: E) ps e' ct k hb e (by simpa using q) h⟩
theorem parseLaw_proven : ParseLaw parsegen := by
  intro I D L hL
  refine ⟨is_exists I D _ false L (Nat.le_refl _), fun m h => ?_⟩
  have c : Clean [] L := fun l hl => ⟨rfl, fun e => hL (e ▸ hl)⟩
  rcases parse_ok I D (2 * L.length + 1) false with g | g
  · have := (g [] L [] m rfl c (.inl rfl) (by simp) h).1
    rw [List.append_nil] at this
    unfold parsegen; rw [this]; rfl
  · simp at g
end PyLean.TextLibs.Em.Pg
