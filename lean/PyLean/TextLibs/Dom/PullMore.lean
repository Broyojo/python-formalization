import PyLean.TextLibs.Dom.PullLaw

/-! The small methods of PullDOM, SAX2DOM, ErrorHandler, and DOMEventStream (Lib/xml/dom/pulldom.py) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Pull

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Bld

/-! ### The small methods -/
structure Small where
  init : V → PD
  pop : M PD V
  locator : V → M PD V
  startMap : Option T → Option T → M PD V
  endMap : Option T → M PD V
  clear : M PD V
  warning : World → V → M Unit V
  error : Option E → Except E V
  fatal : Option E → Except E V
def small : Small := ⟨pdInit, popC, setLocator, startPrefixMapping, endPrefixMapping, clear, ehWarning, ehError, ehFatal⟩
/-- `startPrefixMapping(prefix, uri)` puts the mapping in the context and `(prefix or 'xmlns', uri)` in the list of declarations, and keeps the context as it was; `endPrefixMapping` takes back the one that was kept last. When the context is the oldest dict itself, that one changes too. -/
def SmallLaw (f : Small) : Prop :=
  (∀ v, f.init v = { factory := v, document := .none, locator := .none, q := [], last := some 0, lastEv := none, stack := [], ctxs := [fun u => if u = some xmlNS then some (some (cs "xml")) else none], cur := fun u => if u = some xmlNS then some (some (cs "xml")) else none, shared := true, xmlns := none, pending := some [], given := [] }) ∧
  (∀ (p : PD) l, (∀ s v, p.stack = s ++ [v] → f.pop p l = (.ok v, { p with stack := s }, l)) ∧ (p.stack = [] → f.pop p l = (.error (err "IndexError" "list index out of range"), p, l))) ∧
  (∀ (p : PD) v l, f.locator v p l = (.ok .none, { p with locator := v }, l)) ∧ (∀ (p : PD) l, f.clear p l = (.ok .none, { p with document := .none }, l)) ∧
  (∀ (p : PD) pre uri l, ∃ p', f.startMap pre uri p l = (.ok .none, p', l) ∧ (∀ x, x ≠ uri → p'.cur x = p.cur x) ∧ p'.cur uri = some (if pre = some [] then none else pre) ∧
    p'.xmlns = some (p.xmlns.getD [] ++ [(match pre with | some (c :: r) => c :: r | _ => cs "xmlns", match uri with | some u => .str u | none => .none)]) ∧ p' = { p with cur := p'.cur, xmlns := p'.xmlns, ctxs := p'.ctxs } ∧
    (p.shared = false → p'.ctxs = p.cur :: p.ctxs) ∧ (∀ r b, p.shared = true → p.ctxs = r ++ [b] → p'.ctxs = p.cur :: r ++ [p'.cur])) ∧
  (∀ (p : PD) pre l, (∀ c r, p.ctxs = c :: r → f.endMap pre p l = (.ok .none, { p with cur := c, ctxs := r, shared := false }, l)) ∧ (p.ctxs = [] → f.endMap pre p l = (.error (err "IndexError" "pop from empty list"), p, l))) ∧
  (∀ w x r, Follows w (f.warning w x) () [(.fn "print" [x], r, ())] (.ok .none) ()) ∧
  (∀ e, f.error (some e) = .error e ∧ f.fatal (some e) = .error e) ∧ f.error none = .error (err "TypeError" "exceptions must derive from BaseException") ∧ f.fatal none = .error (err "TypeError" "exceptions must derive from BaseException")
theorem smallLaw_proven : SmallLaw small := by
  refine ⟨fun _ => rfl, fun p l => ⟨fun s v h => ?_, fun h => ?_⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun p pre uri l => ?_, fun p pre l => ⟨fun c r h => ?_, fun h => ?_⟩, fun w x r => f_call (f_pure w _ _), fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  · show popC p l = _; unfold popC; rw [h]; simp
  · show popC p l = _; unfold popC; rw [h]; rfl
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := p
    have hd : (orNone pre).getD (cs "xmlns") = (match pre with | some (c :: r) => c :: r | _ => cs "xmlns") := by rcases pre with _ | _ | ⟨c, r⟩ <;> first | rfl | (rw [orNone_some]; rfl)
    refine ⟨_, rfl, ?_⟩
    rw [← hd, show (match uri with | some u => V.str u | none => V.none) = vo uri from by cases uri <;> rfl]
    refine ⟨fun x h => ?_, ?_, ?_, ?_, fun h => ?_, fun r b h e => ?_⟩
    · cases a11 <;> exact if_neg h
    · cases a11 <;> exact if_pos rfl
    · cases a11 <;> rfl
    · cases a11 <;> rfl
    · dsimp only at h; subst h; cases a11 <;> rfl
    · dsimp only at h e; subst h; subst e
      cases a11 <;> (show (a9 :: (r ++ [b])).dropLast ++ _ = _; rw [← List.cons_append, List.dropLast_concat])
  · show endPrefixMapping pre p l = _; unfold endPrefixMapping; rw [h]
  · show endPrefixMapping pre p l = _; unfold endPrefixMapping; rw [h]

/-! ### SAX2DOM -/
structure Tree where
  start : World → T → List (T × V) → M PD V
  startNS : World → Option T → T → Option T → M PD V
  pi : World → V → V → M PD V
  chars : World → V → M PD V
  white : World → V → M PD V
def sax2dom : Tree := ⟨sStartElement, sStartElementNS, sProcInst, sCharacters, sIgnorable⟩
/-- g does what f does; if that raises, its exception, else what `tail` says for the attributes after it. -/
def Then (w : World) (f g : M PD V) (tail : PD → Script → Except E V → Prop) : Prop := ∀ (p p' : PD) (S : Script), (∀ e, Follows w f p S (.error e) p' → Follows w g p S (.error e) p') ∧
  ∀ v, Follows w f p S (.ok v) p' → ∀ T r, tail p' T r → Follows w g p (S ++ T) r p'
/-- The new element is given to appendChild of the one below it on the stack. -/
inductive TopTail (p : PD) : Script → Except E V → Prop
  | ok (s : List V) (par cur r : V) (h : p.stack = s ++ [par, cur]) : TopTail p [(.meth par "appendChild" [cur], r, p)] (.ok .none)
  | few (h : p.stack.length < 2) : TopTail p [] (.error (err "IndexError" "list index out of range"))
/-- The node of the event at lastEvent is given to appendChild of the element on top of the stack. -/
inductive LastTail (p : PD) : Script → Except E V → Prop
  | ok (s : List V) (par n r : V) (t : String) (a : List V) (h : p.lastEv = some (t, n :: a)) (hs : p.stack = s ++ [par]) : LastTail p [(.meth par "appendChild" [n], r, p)] (.ok .none)
  | noEvent (h : p.lastEv = none) : LastTail p [] (.error (err "TypeError" "'NoneType' object is not subscriptable"))
  | noParent (n : V) (t : String) (a : List V) (h : p.lastEv = some (t, n :: a)) (hs : p.stack = []) : LastTail p [] (.error (err "IndexError" "list index out of range"))
def TreeLaw (f : Tree) : Prop := ∀ w,
  (∀ n as, Then w (startElement w n as) (f.start w n as) TopTail) ∧ (∀ u n t, Then w (startElementNS w u n t) (f.startNS w u n t) TopTail) ∧
  (∀ t d, Then w (procInst w t d) (f.pi w t d) LastTail) ∧ (∀ s, Then w (characters w s) (f.chars w s) LastTail) ∧ ∀ s, Then w (ignorableWhitespace w s) (f.white w s) LastTail
theorem addTop_ok (w : World) (p : PD) (T : Script) (r : Except E V) (h : TopTail p T r) : Follows w (addTop w) p T r p := by
  unfold addTop; refine f_self ?_
  cases h with
  | ok s par cur r h => rw [h]; simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; exact f_call (f_pure w _ _)
  | few h =>
    rcases hs : p.stack.reverse with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact f_fail (f_raise w _ _)
    · exact f_seq (S := []) (f_pure w a p) (f_fail (f_raise w _ _))
    · have := congrArg List.length hs; simp at this; omega
theorem addLast_ok (w : World) (p : PD) (T : Script) (r : Except E V) (h : LastTail p T r) : Follows w (addLast w) p T r p := by
  unfold addLast; refine f_self ?_
  cases h with
  | ok s par n r t a h hs => rw [h, hs]; simp only [List.head?_cons, List.getLast?_append, List.getLast?_singleton, Option.some_or]; exact f_call (f_pure w _ _)
  | noEvent h => rw [h]; exact f_raise w _ _
  | noParent n t a h hs => rw [h, hs]; exact f_seq (S := []) (f_pure w n p) (f_fail (f_raise w _ _))
theorem then_of {w : World} {f h : M PD V} {tail : PD → Script → Except E V → Prop} (H : ∀ p T r, tail p T r → Follows w h p T r p) : Then w f (do let _ ← f; h) tail :=
  fun p p' S => ⟨fun e F => f_fail F, fun v F T r t => f_seq (g := fun _ => h) F (H p' T r t)⟩
theorem treeLaw_proven : TreeLaw sax2dom := fun w =>
  ⟨fun _ _ => then_of (addTop_ok w), fun _ _ _ => then_of (addTop_ok w), fun _ _ => then_of (addLast_ok w), fun _ => then_of (addLast_ok w), fun _ => then_of (addLast_ok w)⟩

/-! ### DOMEventStream -/
/-- The attributes of a DOMEventStream: `pull` is none after `clear()`, and `dropped` the PullDOM that it had then; `mode` says which method `getEvent` is: 0 the one of the class, 1 `_slurp`, 2 `_emit` -/
structure DS where
  stream : V := .none
  parser : V := .none
  bufsize : V := .none
  pull : Option PD := none
  dropped : Option PD := none
  mode : Nat := 0
/-- The answer of a call, and what it does to the PullDOM, whose handlers the parser calls -/
abbrev FWorld := Log → Call → Except E V × (PD → PD)
def callF (w : FWorld) (c : Call) : M DS V := fun p l => ((w l c).1, { p with pull := p.pull.map (w l c).2 }, l ++ [c])
def noPull : E := err "AttributeError" "'DOMEventStream' object has no attribute 'pulldom'"
def pullOf : M DS PD := fun p l => match p.pull with | some d => (.ok d, p, l) | none => (.error noPull, p, l)
def setPull (h : PD → PD) : M DS Unit := upd fun p => { p with pull := p.pull.map h }
/-- The place of lastEvent when the first event is taken -/
def back : Option Nat → Option Nat | some 0 => some 0 | some 1 => none | some (k + 1) => some k | none => none
/-- `rc = firstEvent[1][0]; firstEvent[1] = firstEvent[1][1]` -/
def take : M DS (Option Ev) := do
  let d ← pullOf
  match d.q with
  | [] => raise (tyErr "'NoneType' object is not subscriptable")
  | e :: r => do setPull fun d => { d with q := r, last := back d.last }; return some e
/-- `while not self.pulldom.firstEvent[1]` -/
def readLoop (w : FWorld) : Nat → M DS (Option Ev)
  | 0 => raise ⟨"model fuel", []⟩
  | n + 1 => do
    let d ← pullOf
    if d.q = [] then do
      let p ← self
      let buf ← callF w (.meth p.stream "read" [p.bufsize])
      let p ← self
      if truth buf = false then do
        let _ ← callF w (.meth p.parser "close" [])
        return none
      else do
        let _ ← callF w (.meth p.parser "feed" [buf])
        readLoop w n
    else take
def getEvent (w : FWorld) (n : Nat) : M DS (Option Ev) := do
  let d ← pullOf
  if d.q = [] then do
    setPull fun d => { d with last := some 0, lastEv := none }
    readLoop w n
  else readLoop w n
def emitF : M DS (Option Ev) := take
def slurp (w : FWorld) : M DS (Option Ev) := do
  let p ← self
  let _ ← callF w (.meth p.parser "parse" [p.stream])
  upd fun p => { p with mode := 2 }
  emitF
def streamClear : M DS V := do
  let _ ← pullOf
  upd fun p => { p with dropped := p.pull.map fun d => { d with document := .none }, pull := none }
  upd fun p => { p with parser := .none, stream := .none }
  return .none
/-- Rounds of read and feed, from the PullDOM d and the calls l; the outcome, the PullDOM and the calls after it. In each round but the last the text is not empty and the queue is still empty after it. -/
inductive Rounds (w : FWorld) (p : DS) : Nat → PD → Log → Except E (Option Ev) → PD → Log → Prop
  | readErr (d : PD) (l : Log) (e : E) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .error e) : Rounds w p 0 d l (.error e) ((w l (.meth p.stream "read" [p.bufsize])).2 d) (l ++ [.meth p.stream "read" [p.bufsize]])
  | eof (d : PD) (l : Log) (b : V) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .ok b) (hb : truth b = false) :
      Rounds w p 0 d l ((w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "close" [])).1.map fun _ => none) ((w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "close" [])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d))
        (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "close" []])
  | feedErr (d : PD) (l : Log) (b : V) (e : E) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .ok b) (hb : truth b = true)
      (hf : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 = .error e) :
      Rounds w p 0 d l (.error e) ((w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d)) (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "feed" [b]])
  | got (d d' : PD) (l : Log) (b v : V) (e : Ev) (r : List Ev) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .ok b) (hb : truth b = true)
      (hf : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 = .ok v)
      (hd : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d) = d') (hq : d'.q = e :: r) :
      Rounds w p 0 d l (.ok (some e)) { d' with q := r, last := back d'.last } (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "feed" [b]])
  | more (k : Nat) (d d' d'' : PD) (l l' : Log) (b v : V) (z : Except E (Option Ev)) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .ok b) (hb : truth b = true)
      (hf : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 = .ok v)
      (hd : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d) = d') (hq : d'.q = [])
      (H : Rounds w p k d' (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "feed" [b]]) z d'' l') : Rounds w p (k + 1) d l z d'' l'
/-- n rounds that each give a text, and leave the queue empty -/
inductive Empty (w : FWorld) (p : DS) : Nat → PD → Log → Prop
  | zero (d : PD) (l : Log) : Empty w p 0 d l
  | more (n : Nat) (d d' : PD) (l : Log) (b v : V) (h : (w l (.meth p.stream "read" [p.bufsize])).1 = .ok b) (hb : truth b = true)
      (hf : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 = .ok v)
      (hd : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d) = d') (hq : d'.q = [])
      (H : Empty w p n d' (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "feed" [b]])) : Empty w p (n + 1) d l
structure Stream where
  get : FWorld → Nat → M DS (Option Ev)
  slurp : FWorld → M DS (Option Ev)
  emit : M DS (Option Ev)
  clear : M DS V
def stream : Stream := ⟨getEvent, slurp, emitF, streamClear⟩
def StreamLaw (f : Stream) : Prop :=
  (∀ w n p d l, p.pull = some d →
    (∀ e r, d.q = e :: r → f.get w (n + 1) p l = (.ok (some e), { p with pull := some { d with q := r, last := back d.last } }, l) ∧ f.emit p l = (.ok (some e), { p with pull := some { d with q := r, last := back d.last } }, l)) ∧
    (d.q = [] → (∃ k z d' l', Rounds w p k { d with last := some 0, lastEv := none } l z d' l') ∨ ∀ k, Empty w p k { d with last := some 0, lastEv := none } l) ∧
    (d.q = [] → ∀ k z d' l', Rounds w p k { d with last := some 0, lastEv := none } l z d' l' → k + 1 < n → f.get w n p l = (z, { p with pull := some d' }, l')) ∧
    (d.q = [] → f.emit p l = (.error (err "TypeError" "'NoneType' object is not subscriptable"), p, l))) ∧
  (∀ w n p l, p.pull = none → f.get w n p l = (.error noPull, p, l) ∧ f.emit p l = (.error noPull, p, l) ∧ f.clear p l = (.error noPull, p, l)) ∧
  (∀ w p l, let c := Call.meth p.parser "parse" [p.stream]
    (∀ e, (w l c).1 = .error e → f.slurp w p l = (.error e, { p with pull := p.pull.map (w l c).2 }, l ++ [c])) ∧
    ∀ v, (w l c).1 = .ok v → f.slurp w p l = f.emit { p with pull := p.pull.map (w l c).2, mode := 2 } (l ++ [c])) ∧
  ∀ p d l, p.pull = some d → f.clear p l = (.ok .none, { p with pull := none, dropped := some { d with document := .none }, parser := .none, stream := .none }, l)

theorem take_ok (p : DS) (d : PD) (e : Ev) (r : List Ev) (l : Log) (h : p.pull = some d) (hq : d.q = e :: r) : take p l = (.ok (some e), { p with pull := some { d with q := r, last := back d.last } }, l) := by
  have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
  show bndM pullOf _ p l = _; unfold bndM; rw [this]; dsimp only; rw [hq]
  show (_, { p with pull := p.pull.map _ }, l) = _; rw [h]; rfl
theorem take_no (p : DS) (l : Log) (h : p.pull = none) : take p l = (.error noPull, p, l) := by
  have : pullOf p l = (.error noPull, p, l) := by unfold pullOf; rw [h]
  show bndM pullOf _ p l = _; unfold bndM; rw [this]
theorem loop_take (w : FWorld) (n : Nat) (p : DS) (d : PD) (e : Ev) (r : List Ev) (l : Log) (h : p.pull = some d) (hq : d.q = e :: r) : readLoop w (n + 1) p l = (.ok (some e), { p with pull := some { d with q := r, last := back d.last } }, l) := by
  have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
  unfold readLoop
  show bndM pullOf _ p l = _; unfold bndM; rw [this]; dsimp only; rw [if_neg (by rw [hq]; simp)]
  exact take_ok p d e r l h hq
/-- One round, for an empty queue -/
theorem loop_step (w : FWorld) (n : Nat) (p : DS) (d : PD) (l : Log) (h : p.pull = some d) (hq : d.q = []) : readLoop w (n + 1) p l =
    (let c := Call.meth p.stream "read" [p.bufsize]; let d1 := (w l c).2 d; let l1 := l ++ [c]
    match (w l c).1 with
    | .error e => (.error e, { p with pull := some d1 }, l1)
    | .ok b => if truth b = false then ((w l1 (.meth p.parser "close" [])).1.map fun _ => none, { p with pull := some ((w l1 (.meth p.parser "close" [])).2 d1) }, l1 ++ [.meth p.parser "close" []])
      else match (w l1 (.meth p.parser "feed" [b])).1 with
        | .error e => (.error e, { p with pull := some ((w l1 (.meth p.parser "feed" [b])).2 d1) }, l1 ++ [.meth p.parser "feed" [b]])
        | .ok _ => readLoop w n { p with pull := some ((w l1 (.meth p.parser "feed" [b])).2 d1) } (l1 ++ [.meth p.parser "feed" [b]])) := by
  have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
  rw [readLoop]
  show bndM pullOf _ p l = _; unfold bndM; rw [this]; dsimp only; rw [if_pos hq]
  show bndM (callF w (.meth p.stream "read" [p.bufsize])) _ p l = _
  unfold bndM callF; rw [h]; dsimp only
  cases hr : (w l (.meth p.stream "read" [p.bufsize])).1 with
  | error e => rfl
  | ok b =>
    dsimp only
    by_cases hb : truth b = false
    · rw [if_pos hb]
      show bndM self _ _ _ = _; unfold bndM self; dsimp only; rw [if_pos hb]
      show bndM (callF w (.meth p.parser "close" [])) _ _ _ = _; unfold bndM callF; dsimp only
      cases (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "close" [])).1 <;> rfl
    · rw [if_neg hb]
      show bndM self _ _ _ = _; unfold bndM self; dsimp only; rw [if_neg hb]
      show bndM (callF w (.meth p.parser "feed" [b])) _ _ _ = _; unfold bndM callF; dsimp only
      cases (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 <;> rfl
theorem rounds_run {w : FWorld} {p : DS} {k : Nat} {d d' : PD} {l l' : Log} {z : Except E (Option Ev)} (h : Rounds w p k d l z d' l') : ∀ n, k + 1 < n → d.q = [] → readLoop w n { p with pull := some d } l = (z, { p with pull := some d' }, l') := by
  induction h with
  | readErr d l e h => intro n hn hq; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [loop_step w n _ d l rfl hq]; dsimp only; rw [h]
  | eof d l b h hb => intro n hn hq; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [loop_step w n _ d l rfl hq]; dsimp only; rw [h]; dsimp only; rw [if_pos hb]
  | feedErr d l b e h hb hf => intro n hn hq; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [loop_step w n _ d l rfl hq]; dsimp only; rw [h]; dsimp only; rw [if_neg (by rw [hb]; decide), hf]
  | got d d' l b v e r h hb hf hd hq' =>
    intro n hn hq; obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [loop_step w (n + 1) _ d l rfl hq]; dsimp only; rw [h]; dsimp only; rw [if_neg (by rw [hb]; decide), hf]; dsimp only; rw [hd]
    exact loop_take w n _ d' e r _ rfl hq'
  | more k d d' d'' l l' b v z h hb hf hd hq' H ih =>
    intro n hn hq; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [loop_step w n _ d l rfl hq]; dsimp only; rw [h]; dsimp only; rw [if_neg (by rw [hb]; decide), hf]; dsimp only; rw [hd]
    exact ih n (by omega) hq'
theorem rounds_or (w : FWorld) (p : DS) : ∀ n d l, (∃ k z d' l', Rounds w p k d l z d' l') ∨ Empty w p n d l := by
  intro n; induction n with
  | zero => intro d l; exact .inr (.zero d l)
  | succ n ih =>
    intro d l
    cases h : (w l (.meth p.stream "read" [p.bufsize])).1 with
    | error e => exact .inl ⟨_, _, _, _, .readErr d l e h⟩
    | ok b =>
      cases hb : truth b with
      | false => exact .inl ⟨_, _, _, _, .eof d l b h hb⟩
      | true =>
        cases hf : (w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).1 with
        | error e => exact .inl ⟨_, _, _, _, .feedErr d l b e h hb hf⟩
        | ok v =>
          cases hq : ((w (l ++ [.meth p.stream "read" [p.bufsize]]) (.meth p.parser "feed" [b])).2 ((w l (.meth p.stream "read" [p.bufsize])).2 d)).q with
          | cons e r => exact .inl ⟨_, _, _, _, .got d _ l b v e r h hb hf rfl hq⟩
          | nil =>
            rcases ih _ (l ++ [.meth p.stream "read" [p.bufsize]] ++ [.meth p.parser "feed" [b]]) with ⟨k, z, d', l', H⟩ | H
            · exact .inl ⟨_, _, _, _, .more k d _ d' l l' b v z h hb hf rfl hq H⟩
            · exact .inr (.more n d _ l b v h hb hf rfl hq H)
theorem streamLaw_proven : StreamLaw stream := by
  have ge : ∀ w n p d l, p.pull = some d → getEvent w n p l = (if d.q = [] then readLoop w n { p with pull := some { d with last := some 0, lastEv := none } } l else readLoop w n p l) := by
    intro w n p d l h
    have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
    unfold getEvent; show bndM pullOf _ p l = _; unfold bndM; rw [this]; dsimp only
    by_cases hq : d.q = []
    · rw [if_pos hq, if_pos hq]; show readLoop w n { p with pull := p.pull.map _ } l = _; rw [h]; rfl
    · rw [if_neg hq, if_neg hq]
  refine ⟨fun w n p d l h => ⟨fun e r hq => ⟨?_, take_ok p d e r l h hq⟩, fun hq => ?_, fun hq k z d' l' H hk => ?_, fun hq => ?_⟩, fun w n p l h => ⟨?_, take_no p l h, ?_⟩, fun w p l => ⟨fun e h => ?_, fun v h => ?_⟩, fun p d l h => ?_⟩
  · show getEvent w (n + 1) p l = _; rw [ge w _ p d l h, if_neg (by rw [hq]; simp)]; exact loop_take w n p d e r l h hq
  · by_cases H : ∃ k z d' l', Rounds w p k { d with last := some 0, lastEv := none } l z d' l'
    · exact .inl H
    · exact .inr fun k => (rounds_or w p k _ l).resolve_left H
  · show getEvent w n p l = _; rw [ge w n p d l h, if_pos hq]; exact rounds_run H n hk hq
  · have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
    show bndM pullOf _ p l = _; unfold bndM; rw [this]; dsimp only; rw [hq]; rfl
  · have : pullOf p l = (.error noPull, p, l) := by unfold pullOf; rw [h]
    show bndM pullOf _ p l = _; unfold bndM; rw [this]
  · have : pullOf p l = (.error noPull, p, l) := by unfold pullOf; rw [h]
    show bndM pullOf _ p l = _; unfold bndM; rw [this]
  · show bndM (callF w (.meth p.parser "parse" [p.stream])) _ p l = _; unfold bndM callF; rw [h]
  · show bndM (callF w (.meth p.parser "parse" [p.stream])) _ p l = _; unfold bndM callF; rw [h]; rfl
  · have : pullOf p l = (.ok d, p, l) := by unfold pullOf; rw [h]
    show bndM pullOf _ p l = _; unfold bndM; rw [this]
    show (_, ({ p with dropped := p.pull.map _, pull := none, parser := .none, stream := .none } : DS), l) = _; rw [h]; rfl
end PyLean.TextLibs.Dom.Pull
