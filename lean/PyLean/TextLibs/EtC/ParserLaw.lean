import PyLean.TextLibs.EtC.Parser
import PyLean.TextLibs.EtC.ExpatLaw

/-! The laws of `Parser.lean`. `self` is an XMLParser. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω α β : Type}

/-- A new parser with NULL in each field, whatever the arguments are -/
def ParserNewLaw (f : Option Obj → Option Obj → M (PW ω) Obj) : Prop := ∀ args kwds s, f args kwds s =
  (.ok s.next, { s with next := s.next + 1, w := { s.w with ps := fun x => if x = s.next then some ⟨none, none, none, none, none, none, none, none, none, none, none, none, none⟩ else s.w.ps x } })
def IgnoreLaw (f : PIO ω → Except Exc Obj → M (PW ω) Unit) : Prop := ∀ E s, (∀ x, f E (.ok x) s = (.ok (), s)) ∧
  ∀ e, (E.isAttributeError e s = true → f E (.error e) s = (.ok (), s)) ∧ (E.isAttributeError e s = false → f E (.error e) s = (.error e, s))
/-- The methods of the target, asked for in this order. A method that is not there (AttributeError) is NULL; another exception ends it, and the field is NULL then. -/
def Getting (E : PIO ω) (self target : Obj) (z : Except Exc Unit × SP ω) (k : SP ω → Prop) : List (String × (XP → Option Obj → XP)) → SP ω → Prop
  | [], s => k s
  | (name, put) :: l, s =>
    (∀ x s', E.getAttr target name s = (.ok x, s') → Getting E self target z k l (putXP s' self (put (getXP s' self) (some x)))) ∧
    ∀ e s', E.getAttr target name s = (.error e, s') → let s1 := putXP s' self (put (getXP s' self) none)
      (E.isAttributeError e s1 = true → Getting E self target z k l s1) ∧ (E.isAttributeError e s1 = false → z = (.error e, s1))
/-- The parser of expat gets these settings, one after the other. -/
def told (E : PIO ω) (self : Obj) (l : List Tell) (s : SP ω) : SP ω := l.foldl (fun s t => E.tell (exp s self) t s) s
/-- `__init__(*, target=None, encoding=None)`: a new empty dict `entity`, no names, a new parser of expat with this encoding. None for the target is a new TreeBuilder. Expat is told to report namespaces only if there is `start_ns` or `end_ns`, comments and pis only if there is a method for them. After an exception all that was set stays. -/
def ParserInitLaw (f : PIO ω → Obj → Obj → Option (List Nat) → M (PW ω) Unit) : Prop := ∀ E self target encoding s, let z := f E self target encoding s
  Then E.newDict s z fun d s => let s := putXP s self { getXP s self with entity := some d, names := some [] }
    Then (E.create encoding) s z fun x s => let s := told E self [.salt] (putXP s self { getXP s self with parser := some x })
      let Rest (t : Obj) (s : SP ω) := Getting E self t z (fun s => let p := getXP s self
          ∀ a b c, (p.startNs ≠ none ∨ p.endNs ≠ none → a = [Tell.namespaceHandler]) → (p.startNs = none → p.endNs = none → a = []) → (p.comment ≠ none → b = [Tell.commentHandler]) → (p.comment = none → b = []) → (p.pi ≠ none → c = [Tell.piHandler]) → (p.pi = none → c = []) →
            z = (.ok (), told E self ([.userData] ++ a ++ [.elementHandler, .defaultHandler, .dataHandler] ++ b ++ c ++ [.doctypeHandler, .unknownEncoding]) s))
        [("start_ns", fun p v => { p with startNs := v }), ("end_ns", fun p v => { p with endNs := v }), ("start", fun p v => { p with start := v }), ("data", fun p v => { p with data := v }), ("end", fun p v => { p with end_ := v }),
          ("comment", fun p v => { p with comment := v }), ("pi", fun p v => { p with pi := v }), ("close", fun p v => { p with close := v }), ("doctype", fun p v => { p with doctype := v })] (putXP s self { getXP s self with target := some t })
      (target ≠ E.none → Rest target s) ∧ (target = E.none → Then (builderNew E.toBIO) s z Rest)
def noInit : Exc := .py (.valueError "XMLParser.__init__() wasn't called")
def CheckLaw (f : Obj → M (PW ω) Unit) : Prop := ∀ self s, ((getXP s self).target = none → f self s = (.error noInit, s)) ∧ ((getXP s self).target ≠ none → f self s = (.ok (), s))
/-- An exception of a handler goes on, also if expat has an error; else an error of expat is a ParseError with its code, its place and its text; else None. -/
def ParseLaw (f : PIO ω → Obj → List Nat → Bool → M (PW ω) Obj) : Prop := ∀ E self data final s, let z := f E self data final s
  Then (E.parse (exp s self) data final) s z fun ok s => (ok = true → z = (.ok E.none, s)) ∧
    (ok = false → Then (setError E.toXIO (E.errorCode (exp s self) s) (E.place (exp s self) s).1 (E.place (exp s self) s).2 none) s z fun _ _ => False)
/-- `n` more pieces of 2**20 bytes go to expat one after the other, none of them as the last; then the rest. Each is what the memory `data` holds when its turn comes. -/
def Pieces (E : PIO ω) (self : Obj) (data : SP ω → List Nat) (rest : Nat) (final : Bool) (z : Except Exc Obj × SP ω) : Nat → Nat → SP ω → Prop
  | 0, at_, s => z = expatParse E self (((data s).drop at_).take rest) final s
  | n + 1, at_, s => Then (expatParse E self (((data s).drop at_).take 1048576) false) s z fun _ s => Pieces E self data rest final z n (at_ + 1048576) s
/-- `len` bytes are pieces of 2**20 bytes, and a rest of at most as many, which is empty only if there is no data. -/
def ParseLargeLaw (f : PIO ω → Obj → (SP ω → List Nat) → Nat → Bool → M (PW ω) Obj) : Prop := ∀ E self data len final s, ∀ n rest, len = n * 1048576 + rest → rest ≤ 1048576 → (n ≠ 0 → rest ≠ 0) →
  Pieces E self data rest final (f E self data len final s) n 0 s
/-- What a method does for a parser that has a target -/
def Checked (s : SP ω) (self : Obj) (z : Except Exc β × SP ω) (p : Obj → Prop) : Prop := ((getXP s self).target = none → z = (.error noInit, s)) ∧ ∀ t, (getXP s self).target = some t → p t
/-- `close()`: the end of the data; then the root of a TreeBuilder, or the answer of `close()` of the target, without arguments, or None -/
def ParserCloseLaw (f : PIO ω → Obj → M (PW ω) Obj) : Prop := ∀ E self s, let z := f E self s
  Checked s self z fun _ => Then (expatParse E self [] true) s z fun res s => ∀ t, (getXP s self).target.getD 0 = t →
    (E.isBuilder t = true → z = builderDone E.toBIO t s) ∧
    (E.isBuilder t = false → (∀ g, (getXP s self).close = some g → z = E.call g [] s) ∧ ((getXP s self).close = none → z = (.ok res, s)))
/-- `flush()`: no data, not the end, while expat does not put off what it has; after it, also after an exception, it does so again. None if expat has no such switch. -/
def ParserFlushLaw (f : PIO ω → Obj → M (PW ω) Obj) : Prop := ∀ E self s, let z := f E self s
  Checked s self z fun _ => (E.hasDeferral = false → z = (.ok E.none, s)) ∧
    (E.hasDeferral = true → ∀ r s', expatParse E self [] false (told E self [.deferral false] s) = (r, s') → z = (r, told E self [.deferral true] s'))
/-- `feed(data)`: a str, also of a subclass, is UTF-8, and expat is told so; else the memory of any object with a buffer, whose size is taken once and whose bytes are read piece by piece; the view is given back after the last piece, and also after an exception. It is not the end of the data. -/
def ParserFeedLaw (f : PIO ω → Obj → Obj → M (PW ω) Obj) : Prop := ∀ E self data s, let z := f E self data s
  Checked s self z fun _ => (E.isStr data = true → Then (E.utf8 data) s z fun b s => z = parseLarge E self (fun _ => b) b.length false (told E self [.utf8] s)) ∧
    (E.isStr data = false → Then (E.buffer data) s z fun len s => ∀ r s', parseLarge E self (E.memory data) len false s = (r, s') → z = (r, E.release data s'))
/-- One turn: `read(65536)`. An empty answer, or one that is neither an exact str nor exact bytes, is the end. A str is encoded with surrogates as they are, and before the first piece of data, if it is a str, expat is told that it is UTF-8. `true` says that there is another turn. -/
def ReadTurn (E : PIO ω) (self reader : Obj) (first : Bool) (s : SP ω) (z : Except Exc Bool × SP ω) : Prop :=
  Then (E.newInt 65536) s z fun n s => Then (E.call reader [n]) s z fun b s =>
    (E.isStrExact b = true → (E.chars b = [] → z = (.ok false, s)) ∧
      (E.chars b ≠ [] → ∀ s1, (first = true → s1 = told E self [.utf8] s) → (first = false → s1 = s) → Then (E.encodePass b) s1 z fun t s => Then (parseLarge E self (fun _ => t) t.length false) s z fun _ s => z = (.ok true, s))) ∧
    (E.isStrExact b = false → (E.isBytesExact b = false ∨ E.chars b = [] → z = (.ok false, s)) ∧
      (E.isBytesExact b = true → E.chars b ≠ [] → Then (parseLarge E self (fun _ => E.chars b) (E.chars b).length false) s z fun _ s => z = (.ok true, s)))
/-- The turns until the end or an exception -/
inductive Reads (E : PIO ω) (self reader : Obj) : Bool → SP ω → Except Exc Unit × SP ω → Prop
  | next {first s s' r} : ReadTurn E self reader first s (.ok true, s') → Reads E self reader false s' r → Reads E self reader first s r
  | last {first s s'} : ReadTurn E self reader first s (.ok false, s') → Reads E self reader first s (.ok (), s')
  | failed {first s s' e} : ReadTurn E self reader first s (.error e, s') → Reads E self reader first s (.error e, s')
/-- `_parse_whole(file)`, for each finite run: `file.read` is looked up once. At the end the root of a TreeBuilder; the method `close` of another target is not called, and the answer is None. -/
def ParseWholeLaw (f : PIO ω → Nat → Obj → Obj → SP ω → Option (Except Exc Obj × SP ω)) : Prop := ∀ E self file s, let Gives (z : Except Exc Obj × SP ω) := ∃ m, ∀ n, m ≤ n → f E n self file s = some z
  ((getXP s self).target = none → Gives (.error noInit, s)) ∧ ((getXP s self).target ≠ none →
    (∀ e s', E.getAttr file "read" s = (.error e, s') → Gives (.error e, s')) ∧
    ∀ reader s', E.getAttr file "read" s = (.ok reader, s') → ∀ r, Reads E self reader true s' r →
      (∀ e, r.1 = .error e → Gives (.error e, r.2)) ∧
      (r.1 = .ok () → ∀ z, (Then (expatParse E self [] true) r.2 z fun res s => ∀ t, (getXP s self).target.getD 0 = t → (E.isBuilder t = true → z = builderDone E.toBIO t s) ∧ (E.isBuilder t = false → z = (.ok res, s))) → Gives z))
/-- The names of the events one after the other. A name is a str or bytes, also of a subclass, and counts up to its first NUL; it is kept as the object itself. ValueError for all else, and what was set before it stays. For namespaces, comments and pis expat is told to report them. -/
def Naming (E : PIO ω) (self target : Obj) (z : Except Exc Obj × SP ω) : List Obj → SP ω → Prop
  | [], s => z = (.ok E.none, s)
  | e :: l, s =>
    let Name (b : List Nat) (s : SP ω) := ∀ n, (0 ∉ b → n = b) → (∀ t, b = n ++ 0 :: t → 0 ∉ n) → (0 ∈ b → ∃ t, b = n ++ 0 :: t) →
      let Set (put : Builder → Builder) (t : List Tell) := Naming E self target z l (told E self t (s.putB target (put (s.bld target))))
      (n = [115, 116, 97, 114, 116] → Set (fun b => { b with startEvent := some e }) []) ∧ (n = [101, 110, 100] → Set (fun b => { b with endEvent := some e }) []) ∧
      (n = [115, 116, 97, 114, 116, 45, 110, 115] → Set (fun b => { b with startNsEvent := some e }) [.namespaceHandler]) ∧ (n = [101, 110, 100, 45, 110, 115] → Set (fun b => { b with endNsEvent := some e }) [.namespaceHandler]) ∧
      (n = [99, 111, 109, 109, 101, 110, 116] → Set (fun b => { b with commentEvent := some e }) [.commentHandler]) ∧ (n = [112, 105] → Set (fun b => { b with piEvent := some e }) [.piHandler]) ∧
      (n ∉ [[115, 116, 97, 114, 116], [101, 110, 100], [115, 116, 97, 114, 116, 45, 110, 115], [101, 110, 100, 45, 110, 115], [99, 111, 109, 109, 101, 110, 116], [112, 105]] → z = (.error (.py (.valueError ("unknown event '" ++ E.shown n ++ "'"))), s))
    let Bad (s : SP ω) := z = (.error (.py (.valueError "invalid events sequence")), s)
    (E.isStr e = true → (∀ b s', E.utf8 e s = (.ok b, s') → Name b s') ∧ ∀ x s', E.utf8 e s = (.error x, s') → Bad s') ∧
    (E.isStr e = false → (E.isBytes e = true → Name (E.chars e) s) ∧ (E.isBytes e = false → Bad s))
/-- `_setevents(queue, events=None)`: only for a TreeBuilder. Its append function is `queue.append`, looked up once; the old events are gone, then None is a new str 'end' alone, else the names of the sequence. -/
def SetEventsLaw (f : PIO ω → Obj → Obj → Option Obj → M (PW ω) Obj) : Prop := ∀ E self queue events s, let z := f E self queue events s
  Checked s self z fun t => (E.isBuilder t = false → z = (.error (typeError "event handling only supported for ElementTree.TreeBuilder targets"), s)) ∧
    (E.isBuilder t = true → Then (E.getAttr queue "append") s z fun g s =>
      let s := s.putB t { s.bld t with eventsAppend := some g, startEvent := none, endEvent := none, startNsEvent := none, endNsEvent := none, commentEvent := none, piEvent := none }
      (events = none ∨ events = some E.none → Then (E.newStr "end") s z fun e s => z = (.ok E.none, s.putB t { s.bld t with endEvent := some e })) ∧
      ∀ x, events = some x → x ≠ E.none → Then (E.fast x "events must be a sequence") s z fun l s => Naming E self t z l s)
/-- `version`: a new str with the version of the header of expat, for each parser the same text -/
def VersionLaw (f : PIO ω → Obj → M (PW ω) Obj) : Prop := ∀ E self s a b c, E.version = (a, b, c) → f E self s = E.newStr ("Expat " ++ toString a ++ "." ++ toString b ++ "." ++ toString c) s

/-! Proofs -/
@[simp] theorem getXP_put (s : SP ω) (a p) : getXP (putXP s a p) a = p := by simp [getXP, putXP]
@[simp] theorem putXP_put (s : SP ω) (a p q) : putXP (putXP s a p) a q = putXP s a q := by simp only [putXP]; congr 2; funext x; split <;> rfl
theorem then_elim {m : M ω α} {k : α → M ω β} {s : S ω} {z : Except Exc β × S ω} {P : α → S ω → Prop} (h : Then m s z P) (H : ∀ a s', P a s' → z = k a s') : z = (m >>= k) s := by
  simp only [Then] at h; rw [bind_run]
  revert h; rcases m s with ⟨_ | a, s'⟩
  · exact id
  · exact H a s'
theorem parserNew_law : ParserNewLaw (ω := ω) parserNew := fun _ _ _ => rfl
theorem ignore_law : IgnoreLaw (ω := ω) ignoreAttributeError := fun E s => ⟨fun _ => rfl, fun e => ⟨fun h => by simp [ignoreAttributeError, h], fun h => by simp [ignoreAttributeError, h]⟩⟩
theorem getting_run {E : PIO ω} {self t : Obj} {k : Unit → M (PW ω) Unit} {z : Except Exc Unit × SP ω} {P : SP ω → Prop} (H : ∀ s, z = k () s → P s) :
    ∀ (l : List (String × (XP → Option Obj → XP))) (s : SP ω), z = (getHandlers E self t l >>= k) s → Getting E self t z P l s
  | [], s, h => H s h
  | (name, put) :: l, s, h => by
    refine ⟨fun x s' g => ?_, fun e s' g => ⟨fun a => ?_, fun a => ?_⟩⟩
    · refine getting_run H l _ ?_
      rw [h]; simp only [getHandlers, bind_run, trying, g, setP, modify_run, ignoreAttributeError, pure_run]; rfl
    · refine getting_run H l _ ?_
      have a : E.isAttributeError e (putXP s' self (put (getXP s' self) none)) = true := a
      rw [h]; simp only [getHandlers, bind_run, trying, g, setP, modify_run, ignoreAttributeError, now_run, Except.toOption, ite_run, a, Bool.true_eq_false, if_false, pure_run]
    · have a : E.isAttributeError e (putXP s' self (put (getXP s' self) none)) = false := a
      rw [h]; simp only [getHandlers, bind_run, trying, g, setP, modify_run, ignoreAttributeError, now_run, Except.toOption, ite_run, a, if_true, err_run]
/-- What expat is told when the methods are known -/
def Configured (E : PIO ω) (self : Obj) (z : Except Exc Unit × SP ω) (s : SP ω) : Prop := let p := getXP s self
  ∀ a b c, (p.startNs ≠ none ∨ p.endNs ≠ none → a = [Tell.namespaceHandler]) → (p.startNs = none → p.endNs = none → a = []) → (p.comment ≠ none → b = [Tell.commentHandler]) → (p.comment = none → b = []) → (p.pi ≠ none → c = [Tell.piHandler]) → (p.pi = none → c = []) →
    z = (.ok (), told E self ([.userData] ++ a ++ [.elementHandler, .defaultHandler, .dataHandler] ++ b ++ c ++ [.doctypeHandler, .unknownEncoding]) s)
theorem pick1 {x : Option Obj} {a t : List Tell} (h1 : x ≠ none → a = t) (h2 : x = none → a = []) : a = if x.isSome = true then t else [] := by
  cases x
  · exact h2 rfl
  · exact h1 nofun
theorem pick2 {x y : Option Obj} {a t : List Tell} (h1 : x ≠ none ∨ y ≠ none → a = t) (h2 : x = none → y = none → a = []) : a = if x.isSome = true ∨ y.isSome = true then t else [] := by
  cases x <;> cases y
  · exact h2 rfl rfl
  · exact h1 (.inr nofun)
  · exact h1 (.inl nofun)
  · exact h1 (.inl nofun)
theorem configure_run {E : PIO ω} {self : Obj} {z : Except Exc Unit × SP ω} (s : SP ω) (h : z = configure E self s) : Configured E self z s := by
  intro a b c h1 h2 h3 h4 h5 h6
  rw [h]
  rw [pick2 h1 h2, pick1 h3 h4, pick1 h5 h6]
  simp only [configure, bind_run, now_run, tell, modify_run, ite_run, pure_run]
  by_cases x1 : (getXP s self).startNs.isSome = true ∨ (getXP s self).endNs.isSome = true <;> by_cases x2 : (getXP s self).comment.isSome = true <;> by_cases x3 : (getXP s self).pi.isSome = true <;>
    simp only [x1, x2, x3, if_true, if_false, Bool.false_eq_true] <;> rfl
theorem parserInit_law : ParserInitLaw (ω := ω) parserInit := by
  intro E self target encoding s
  generalize hz : parserInit E self target encoding s = z
  refine then_of hz.symm fun d s h => ?_
  simp only [setP, bind_run, modify_run, getXP_put, putXP_put] at h
  refine then_of (m := E.create encoding) (k := fun x => do
    setP self fun p => { p with parser := some x }
    tell E self .salt
    if target ≠ E.none then initTarget E self target
    else do initTarget E self (← builderNew E.toBIO)) h fun x s h => ?_
  have rest : ∀ t s, z = initTarget E self t s → Getting E self t z (Configured E self z) methods (putXP s self { getXP s self with target := some t }) :=
    fun t s h => getting_run (k := fun _ => configure E self) configure_run methods _ h
  simp only [setP, tell, bind_run, modify_run, ite_run] at h
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [if_pos g] at h; exact rest target _ h
  · rw [if_neg (by simp [g])] at h; exact then_of (m := builderNew E.toBIO) (k := initTarget E self) h fun t s h => rest t s h
theorem check_law : CheckLaw (ω := ω) checkParser := fun self s => ⟨fun h => by simp only [checkParser, bind_run, now_run, ite_run, h, if_true]; rfl, fun h => by simp only [checkParser, bind_run, now_run, ite_run, h, if_false]; rfl⟩
theorem setError_raises (E : XIO ω) (c : Nat) (l k : Int) (m : Option (List Nat)) (s : S ω) : ∀ u s', setError E c l k m s ≠ (.ok u, s') := by
  intro u s' h
  simp only [setError, bind_run, err_run] at h
  repeat (split at h <;> try (first | contradiction | (cases h; done)))
  all_goals simp_all
theorem parse_law : ParseLaw (ω := ω) expatParse := by
  intro E self data final s z
  refine then_of (m := E.parse (exp s self) data final) (k := fun ok => do
    if ok = false then do
      let code ← now fun s => E.errorCode (exp s self) s
      let at_ ← now fun s => E.place (exp s self) s
      setError E.toXIO code at_.1 at_.2 none
    return E.none) rfl fun ok s h => ⟨fun g => ?_, fun g => ?_⟩
  · subst g; exact h
  · subst g
    have h : z = (setError E.toXIO (E.errorCode (exp s self) s) (E.place (exp s self) s).1 (E.place (exp s self) s).2 none >>= fun _ => pure E.none) s := h
    simp only [Then]; rw [bind_run] at h
    split at h
    · exact absurd ‹_› (setError_raises _ _ _ _ _ _ _ _)
    · exact h
theorem pieces_run {E : PIO ω} {self : Obj} {data : SP ω → List Nat} {final : Bool} {rest : Nat} (h2 : rest ≤ 1048576) : ∀ (n k at_ : Nat) (s : SP ω), (n ≠ 0 → rest ≠ 0) → n ≤ k →
    Pieces E self data rest final (parsePieces E 1048576 self data final k at_ (n * 1048576 + rest) s) n at_ s
  | 0, 0, at_, s, _, _ => by simp only [Pieces, parsePieces, part, bind_run, now_run, Nat.zero_mul, Nat.zero_add]
  | 0, k + 1, at_, s, _, _ => by simp only [Pieces, parsePieces, part, bind_run, now_run, Nat.zero_mul, Nat.zero_add, if_neg (Nat.not_lt.2 h2)]
  | n + 1, 0, _, _, _, h => absurd h (by simp)
  | n + 1, k + 1, at_, s, h3, h4 => by
    have hr := h3 (by simp)
    have hl : 1048576 < (n + 1) * 1048576 + rest := by omega
    have he : (n + 1) * 1048576 + rest - 1048576 = n * 1048576 + rest := by omega
    generalize hz : parsePieces E 1048576 self data final (k + 1) at_ ((n + 1) * 1048576 + rest) s = z
    rw [parsePieces, if_pos hl, he] at hz
    simp only [part, bind_run, now_run] at hz
    refine then_of (m := expatParse E self (((data s).drop at_).take 1048576) false) (k := fun _ => parsePieces E 1048576 self data final k (at_ + 1048576) (n * 1048576 + rest)) hz.symm fun _ s h => ?_
    rw [h]; exact pieces_run h2 n k _ s (fun _ => hr) (by omega)
theorem parseLarge_law : ParseLargeLaw (ω := ω) parseLarge := by
  intro E self data len final s n rest h h2 h3
  subst h
  exact pieces_run h2 n _ 0 s h3 (by omega)
theorem checked_run {self : Obj} {m : M (PW ω) β} {s : SP ω} {P : Obj → Prop} {z : Except Exc β × SP ω} (hz : z = (checkParser self >>= fun _ => m) s) (H : z = m s → ∀ t, (getXP s self).target = some t → P t) : Checked s self z P := by
  rw [bind_run] at hz
  refine ⟨fun h => ?_, fun t h => ?_⟩
  · rw [(check_law self s).1 h] at hz; exact hz
  · rw [(check_law self s).2 (by simp [h])] at hz; exact H hz t h
theorem parserClose_law : ParserCloseLaw (ω := ω) parserClose := by
  intro E self s
  refine checked_run rfl fun h _ _ => then_of h fun res s h t e => ?_
  subst e
  refine ⟨fun g => ?_, fun g => ⟨fun x e => ?_, fun e => ?_⟩⟩ <;> rw [h] <;> simp only [bind_run, now_run, ite_run, g, if_true, if_false, Bool.false_eq_true, *] <;> rfl
theorem parserFlush_law : ParserFlushLaw (ω := ω) parserFlush := by
  intro E self s
  refine checked_run rfl fun h _ _ => ⟨fun g => ?_, fun g r s' e => ?_⟩
  · rw [h]; simp only [ite_run, g, if_true]; rfl
  · have e : expatParse E self [] false (E.tell (exp s self) (.deferral false) s) = (r, s') := e
    rw [h]; simp only [ite_run, g, Bool.true_eq_false, if_false, bind_run, tell, modify_run, trying, e]; cases r <;> rfl
theorem parserFeed_law : ParserFeedLaw (ω := ω) parserFeed := by
  intro E self data s
  refine checked_run rfl fun h _ _ => ⟨fun g => ?_, fun g => ?_⟩
  · rw [if_pos g] at h; exact then_of h fun _ _ h => h
  · rw [if_neg (by simp [g])] at h
    refine then_of h fun len s h r s' e => ?_
    rw [h]; simp only [bind_run, trying, modify_run, e]; cases r <;> rfl
theorem readTurn_run {E : PIO ω} {self reader : Obj} {first : Bool} {s : SP ω} {z : Except Exc Bool × SP ω} (h : ReadTurn E self reader first s z) : z = readOnce E self reader first s := by
  refine then_elim h fun n s h => then_elim h fun b s h => ?_
  by_cases c : E.isStrExact b = true
  · by_cases d : E.chars b = []
    · rw [(h.1 c).1 d]; simp only [ite_run, c, d, if_true]; rfl
    · simp only [ite_run, c, d, if_true, if_false]
      have h := (h.1 c).2 d (if first = true then told E self [.utf8] s else s) (fun e => by simp [e]) (fun e => by simp [e])
      have := then_elim (k := fun t => parseFixed E self t false >>= fun _ => pure true) h fun t s h => then_elim h fun _ _ h => h
      rw [this]; cases first <;> rfl
  · have c' : E.isStrExact b = false := by simpa using c
    by_cases d : E.isBytesExact b = false ∨ E.chars b = []
    · rw [(h.2 c').1 d]; simp only [ite_run, c, d, if_true, if_false]; rfl
    · simp only [ite_run, c, d, if_false]
      exact then_elim ((h.2 c').2 (by simpa using fun e => d (.inl e)) fun e => d (.inr e)) fun _ _ h => h
theorem reads_run {E : PIO ω} {self reader : Obj} {first : Bool} {s : SP ω} {r} (h : Reads E self reader first s r) : ∃ m, ∀ n, m ≤ n → readLoop E self reader n first s = some r := by
  induction h with
  | next t _ ih => obtain ⟨m, h⟩ := ih; exact ⟨m + 1, fun n hn => by obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp only [readLoop, ← readTurn_run t]; exact h n (by omega)⟩
  | last t => exact ⟨1, fun n hn => by obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp only [readLoop, ← readTurn_run t]⟩
  | failed t => exact ⟨1, fun n hn => by obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp only [readLoop, ← readTurn_run t]⟩
theorem parseWhole_law : ParseWholeLaw (ω := ω) parseWhole := by
  intro E self file s Gives
  have start : (getXP s self).target ≠ none → (do checkParser self; E.getAttr file "read" : M (PW ω) Obj) s = E.getAttr file "read" s := fun h => by rw [bind_run, (check_law self s).2 h]
  refine ⟨fun h => ⟨0, fun n _ => by simp only [parseWhole, bind_run, (check_law self s).1 h]⟩, fun h => ⟨fun e s' g => ⟨0, fun n _ => by simp only [parseWhole, start h, g]⟩, fun reader s' g r hr => ?_⟩⟩
  obtain ⟨m, hm⟩ := reads_run hr
  obtain ⟨r, s2⟩ := r
  refine ⟨fun e he => ⟨m, fun n hn => ?_⟩, fun he z hz => ⟨m, fun n hn => ?_⟩⟩
  · subst he; simp only [parseWhole, start h, g, hm n hn]
  · subst he; simp only [parseWhole, start h, g, hm n hn]
    refine congrArg some (Eq.symm (then_elim hz fun res s h => ?_))
    by_cases b : E.isBuilder ((getXP s self).target.getD 0) = true
    · rw [(h _ rfl).1 b]; simp only [bind_run, now_run, ite_run, b, if_true]
    · rw [(h _ rfl).2 (by simpa using b)]; simp only [bind_run, now_run, ite_run, b, if_false]; rfl
theorem readTurn_of {E : PIO ω} {self reader : Obj} {first : Bool} {s : SP ω} {z : Except Exc Bool × SP ω} (h : z = readOnce E self reader first s) : ReadTurn E self reader first s z := by
  refine then_of h fun n s h => then_of h fun b s h => ?_
  refine ⟨fun c => ⟨fun d => ?_, fun d s1 e1 e2 => ?_⟩, fun c => ⟨fun d => ?_, fun d e => ?_⟩⟩
  · rw [h]; simp only [ite_run, c, d, if_true]; rfl
  · rw [if_pos c, if_neg d] at h
    have h : z = (E.encodePass b >>= fun t => parseFixed E self t false >>= fun _ => pure true) s1 := by
      rw [h]; cases first
      · rw [e2 rfl]; rfl
      · rw [e1 rfl]; rfl
    exact then_of h fun _ _ h => then_of h fun _ _ h => h
  · rw [h]; simp only [ite_run, c, d, Bool.false_eq_true, if_true, if_false]; rfl
  · rw [if_neg (by simp [c]), if_neg (by simp [d, e])] at h
    exact then_of h fun _ _ h => h
theorem reads_of {E : PIO ω} {self reader : Obj} : ∀ (n : Nat) (first : Bool) (s : SP ω) (r), readLoop E self reader n first s = some r → Reads E self reader first s r
  | 0, _, _, _, h => nomatch h
  | n + 1, first, s, r, h => by
    simp only [readLoop] at h
    split at h
    · exact .next (readTurn_of (Eq.symm ‹_›)) (reads_of n false _ r h)
    · cases h; exact .last (readTurn_of (Eq.symm ‹_›))
    · cases h; exact .failed (readTurn_of (Eq.symm ‹_›))
/-- The law says what comes out of each run that ends. -/
theorem whole_at {f : PIO ω → Nat → Obj → Obj → SP ω → Option (Except Exc Obj × SP ω)} (h : ParseWholeLaw f) {E : PIO ω} {k : Nat} {self file : Obj} {s : SP ω} {z} (hz : parseWhole E k self file s = some z) :
    ∃ m, ∀ n, m ≤ n → f E n self file s = some z := by
  have h := h E self file s
  by_cases t : (getXP s self).target = none
  · simp only [parseWhole, bind_run, (check_law self s).1 t, Option.some.injEq] at hz
    exact hz ▸ h.1 t
  · simp only [parseWhole, bind_run, (check_law self s).2 t] at hz
    rcases g : E.getAttr file "read" s with ⟨e | reader, s'⟩
    · simp only [g, Option.some.injEq] at hz; exact hz ▸ (h.2 t).1 e s' g
    · simp only [g] at hz
      rcases l : readLoop E self reader k true s' with _ | ⟨e | u, s2⟩
      · simp [l] at hz
      · simp only [l, Option.some.injEq] at hz; exact hz ▸ ((h.2 t).2 reader s' g _ (reads_of k true s' _ l)).1 e rfl
      · simp only [l, Option.some.injEq] at hz
        refine ((h.2 t).2 reader s' g _ (reads_of k true s' _ l)).2 rfl z (then_of hz.symm fun res s h t e => ?_)
        subst e
        refine ⟨fun b => ?_, fun b => ?_⟩ <;> rw [h] <;> simp only [bind_run, now_run, ite_run, b, if_true, if_false, Bool.false_eq_true] <;> rfl
theorem cstr_eq {b n : List Nat} (h1 : 0 ∉ b → n = b) (h2 : ∀ t, b = n ++ 0 :: t → 0 ∉ n) (h3 : 0 ∈ b → ∃ t, b = n ++ 0 :: t) : cstr b = n := by
  by_cases h : 0 ∈ b
  · obtain ⟨t, ht⟩ := h3 h
    have := h2 t ht
    subst ht
    rw [cstr, List.takeWhile_append_of_pos fun x hx => by simpa using fun e : x = 0 => this (e ▸ hx)]; simp
  · have := List.takeWhile_append_of_pos (p := fun x : Nat => decide (x ≠ 0)) (l₁ := b) (l₂ := []) fun x hx => by simpa using fun e : x = 0 => h (e ▸ hx)
    rw [h1 h, cstr]; simpa using this
theorem naming_run {E : PIO ω} {self target : Obj} {z : Except Exc Obj × SP ω} : ∀ (l : List Obj) (s : SP ω), z = (setNames E self target l >>= fun _ => pure E.none) s → Naming E self target z l s
  | [], _, h => h
  | e :: l, s, h => by
    have name : ∀ (b : List Nat) (s : SP ω), z = ((do
        let n := cstr b
        if n = ascii "start" then updB target fun b => { b with startEvent := some e }
        else if n = ascii "end" then updB target fun b => { b with endEvent := some e }
        else if n = ascii "start-ns" then do updB target fun b => { b with startNsEvent := some e }; tell E self .namespaceHandler
        else if n = ascii "end-ns" then do updB target fun b => { b with endNsEvent := some e }; tell E self .namespaceHandler
        else if n = ascii "comment" then do updB target fun b => { b with commentEvent := some e }; tell E self .commentHandler
        else if n = ascii "pi" then do updB target fun b => { b with piEvent := some e }; tell E self .piHandler
        else err (.py (.valueError ("unknown event '" ++ E.shown n ++ "'")))
        setNames E self target l : M (PW ω) Unit) >>= fun _ => pure E.none) s → ∀ n, (0 ∉ b → n = b) → (∀ t, b = n ++ 0 :: t → 0 ∉ n) → (0 ∈ b → ∃ t, b = n ++ 0 :: t) →
      let Set (put : Builder → Builder) (t : List Tell) := Naming E self target z l (told E self t (s.putB target (put (s.bld target))))
      (n = [115, 116, 97, 114, 116] → Set (fun b => { b with startEvent := some e }) []) ∧ (n = [101, 110, 100] → Set (fun b => { b with endEvent := some e }) []) ∧
      (n = [115, 116, 97, 114, 116, 45, 110, 115] → Set (fun b => { b with startNsEvent := some e }) [.namespaceHandler]) ∧ (n = [101, 110, 100, 45, 110, 115] → Set (fun b => { b with endNsEvent := some e }) [.namespaceHandler]) ∧
      (n = [99, 111, 109, 109, 101, 110, 116] → Set (fun b => { b with commentEvent := some e }) [.commentHandler]) ∧ (n = [112, 105] → Set (fun b => { b with piEvent := some e }) [.piHandler]) ∧
      (n ∉ [[115, 116, 97, 114, 116], [101, 110, 100], [115, 116, 97, 114, 116, 45, 110, 115], [101, 110, 100, 45, 110, 115], [99, 111, 109, 109, 101, 110, 116], [112, 105]] → z = (.error (.py (.valueError ("unknown event '" ++ E.shown n ++ "'"))), s)) := fun b s h n h1 h2 h3 => by
      have hn : cstr b = n := cstr_eq h1 h2 h3
      simp only [hn] at h
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
      iterate 6 (subst x; exact naming_run l _ (h.trans rfl))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
      rw [h]
      simp only [bind_run, ite_run, if_neg (show ¬n = ascii "start" from x1), if_neg (show ¬n = ascii "end" from x2), if_neg (show ¬n = ascii "start-ns" from x3), if_neg (show ¬n = ascii "end-ns" from x4), if_neg (show ¬n = ascii "comment" from x5), if_neg (show ¬n = ascii "pi" from x6), err_run]
    refine ⟨fun i => ⟨fun b s' g => name b s' ?_, fun x s' g => ?_⟩, fun i => ⟨fun j => name _ s ?_, fun j => ?_⟩⟩
    · rw [h]; simp only [setNames, bind_run, ite_run, i, if_true, trying, g, pure_run]
    · rw [h]; simp only [setNames, bind_run, ite_run, i, if_true, trying, g, pure_run, err_run]
    · rw [h]; simp only [setNames, bind_run, ite_run, i, j, Bool.false_eq_true, if_true, if_false, pure_run]
    · rw [h]; simp only [setNames, bind_run, ite_run, i, j, Bool.false_eq_true, if_false, pure_run, err_run]
theorem setEvents_law : SetEventsLaw (ω := ω) setEvents := by
  intro E self queue events s
  refine checked_run rfl fun h t ht => ?_
  simp only [bind_run, now_run, ht, Option.getD_some] at h
  refine ⟨fun g => by rw [h]; simp only [ite_run, g, if_true, err_run], fun g => ?_⟩
  rw [if_neg (by simp [g])] at h
  refine then_of h fun q s h => ?_
  simp only [bind_run, updB_run, bld_put, putB_putB] at h
  refine ⟨fun e => ?_, fun x e n => ?_⟩
  · have e : events.getD E.none = E.none := by rcases e with e | e <;> simp [e]
    rw [if_pos e] at h; exact then_of h fun _ _ h => h
  · subst e
    rw [if_neg (show ¬(some x).getD E.none = E.none from n)] at h; exact then_of h fun l s h => naming_run l s h
theorem version_law : VersionLaw (ω := ω) versionGetter := fun E self s a b c h => by simp [versionGetter, h]
end PyLean.TextLibs.EtC
