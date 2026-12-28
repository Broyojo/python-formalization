import PyLean.TextLibs.Dom.PullMore

/-! `__next__`, `expandNode`, the constructor of DOMEventStream, `parse` and `parseString` (Lib/xml/dom/pulldom.py), and wrong functions for all laws of PullLaw.lean and PullMore.lean -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Pull

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Bld

/-- `__next__()` of the stream me -/
def next (w : World) (me : V) : M Unit V := do
  let rc ← call w (.meth me "getEvent" [])
  if truth rc = true then return rc else raise ⟨"StopIteration", []⟩
def iter (me : V) : V := me
/-- `expandNode(node)` from the loop on: `pair` gives the two items of an event; `ps` is `parents` with its last first -/
def expandLoop (w : World) (pair : V → String × V) (me node : V) : Nat → List V → M Unit V
  | 0, _ => raise ⟨"model fuel", []⟩
  | n + 1, ps => do
    let event ← call w (.meth me "getEvent" [])
    if truth event = false then return .none
    else if (pair event).2 = node then return .none
    else if (pair event).1 = "END_ELEMENT" then
      match ps with
      | [] => raise (err "IndexError" "list assignment index out of range")
      | _ :: r => expandLoop w pair me node n r
    else match ps with
      | [] => raise (err "IndexError" "list index out of range")
      | p :: r => do
        let _ ← call w (.meth p "appendChild" [(pair event).2])
        expandLoop w pair me node n (if (pair event).1 = "START_ELEMENT" then (pair event).2 :: p :: r else p :: r)
def expandNode (w : World) (pair : V → String × V) (me node : V) (n : Nat) : M Unit V := expandLoop w pair me node n [node]

/-- Whole subtrees as the events that make them, each event with the answer of appendChild: `leaf` for every token but the two of an element, `elem` for a START_ELEMENT, what is inside it, and the END_ELEMENT -/
inductive Fo | nil | leaf (e a : V) (rest : Fo) | elem (e a : V) (kids : Fo) (stop : V) (rest : Fo)
def Fo.sound (pair : V → String × V) (node : V) : Fo → Prop
  | .nil => True
  | .leaf e _ r => truth e = true ∧ (pair e).2 ≠ node ∧ (pair e).1 ≠ "START_ELEMENT" ∧ (pair e).1 ≠ "END_ELEMENT" ∧ r.sound pair node
  | .elem e _ k s r => truth e = true ∧ (pair e).2 ≠ node ∧ (pair e).1 = "START_ELEMENT" ∧ k.sound pair node ∧ truth s = true ∧ (pair s).2 ≠ node ∧ (pair s).1 = "END_ELEMENT" ∧ r.sound pair node
/-- The calls for subtrees below par: each node is given to appendChild of its own parent, when its event has come. -/
def Fo.script (pair : V → String × V) (me par : V) : Fo → List (Call × V × Unit)
  | .nil => []
  | .leaf e a r => (.meth me "getEvent" [], e, ()) :: (.meth par "appendChild" [(pair e).2], a, ()) :: r.script pair me par
  | .elem e a k s r => (.meth me "getEvent" [], e, ()) :: (.meth par "appendChild" [(pair e).2], a, ()) :: (k.script pair me (pair e).2 ++ (.meth me "getEvent" [], s, ()) :: r.script pair me par)
def Fo.size : Fo → Nat | .nil => 0 | .leaf _ _ r => r.size + 1 | .elem _ _ k _ r => k.size + r.size + 2
/-- Subtrees, and then elements that are still open when the events end, each with subtrees -/
inductive Cut | done (f : Fo) (z : V) | open_ (f : Fo) (e a : V) (c : Cut)
def Cut.sound (pair : V → String × V) (node : V) : Cut → Prop
  | .done f z => f.sound pair node ∧ (truth z = false ∨ (pair z).2 = node)
  | .open_ f e _ c => f.sound pair node ∧ truth e = true ∧ (pair e).2 ≠ node ∧ (pair e).1 = "START_ELEMENT" ∧ c.sound pair node
def Cut.script (pair : V → String × V) (me par : V) : Cut → List (Call × V × Unit)
  | .done f z => f.script pair me par ++ [(.meth me "getEvent" [], z, ())]
  | .open_ f e a c => f.script pair me par ++ (.meth me "getEvent" [], e, ()) :: (.meth par "appendChild" [(pair e).2], a, ()) :: c.script pair me (pair e).2
def Cut.size : Cut → Nat | .done f _ => f.size + 1 | .open_ f _ _ c => f.size + 1 + c.size

/-! ### Constructors -/
/-- `reset()`; the new PullDOM is the object 0 in the calls -/
def reset (w : World) : M DS V := do
  upd fun p => { p with pull := some (pdInit .none) }
  let p ← self
  let _ ← call w (.meth p.parser "setFeature" [.str (cs "http://xml.org/sax/features/namespaces"), .int 1])
  let p ← self
  let _ ← call w (.meth p.parser "setContentHandler" [.obj 0 true])
  return .none
def streamInit (w : World) (stream parser bufsize : V) : M DS V := do
  upd fun p => { p with stream := stream }
  upd fun p => { p with parser := parser }
  upd fun p => { p with bufsize := bufsize }
  let has ← call w (.fn "hasattr" [parser, .str (cs "feed")])
  if truth has = false then do upd fun p => { p with mode := 1 }; reset w
  else reset w
def parse (w : World) (arg parser bufsize : V) : M Unit V := do
  let bufsize := if bufsize = .none then V.int 16364 else bufsize
  let stream ← (match arg with | .str t => call w (.fn "open" [.str t, .str (cs "rb")]) | v => pure v : M Unit V)
  let parser ← (if truth parser = false then call w (.fn "make_parser" []) else pure parser : M Unit V)
  call w (.fn "DOMEventStream" [stream, parser, bufsize])
def parseString (w : World) (string parser : V) : M Unit V := do
  let bufsize ← call w (.fn "len" [string])
  let buf ← call w (.fn "StringIO" [string])
  let parser ← (if truth parser = false then call w (.fn "make_parser" []) else pure parser : M Unit V)
  call w (.fn "DOMEventStream" [buf, parser, bufsize])

structure Ends where
  next : World → V → M Unit V
  iter : V → V
  expand : World → (V → String × V) → V → V → Nat → M Unit V
  init : World → V → V → V → M DS V
  reset : World → M DS V
  parse : World → V → V → V → M Unit V
  parseString : World → V → V → M Unit V
def ends : Ends := ⟨next, iter, expandNode, streamInit, reset, parse, parseString⟩
def EndsLaw (f : Ends) : Prop := ∀ w : World,
  (∀ me v, Follows w (f.next w me) () [(.meth me "getEvent" [], v, ())] (if truth v = true then .ok v else .error ⟨"StopIteration", []⟩) ()) ∧ (∀ me, f.iter me = me) ∧
  (∀ pair me node (c : Cut), c.sound pair node → ∀ n, c.size ≤ n → Follows w (f.expand w pair me node n) () (c.script pair me node) (.ok .none) ()) ∧
  (∀ (p : DS) a b, let q := { p with pull := some (pdInit .none) }
    Follows w (f.reset w) p [(.meth p.parser "setFeature" [.str (cs "http://xml.org/sax/features/namespaces"), .int 1], a, q), (.meth p.parser "setContentHandler" [.obj 0 true], b, q)] (.ok .none) q) ∧
  (∀ (p : DS) s x z h a b, let p1 := { p with stream := s, parser := x, bufsize := z }; let q := { p1 with pull := some (pdInit .none), mode := if truth h = true then p.mode else 1 }
    Follows w (f.init w s x z) p [(.fn "hasattr" [x, .str (cs "feed")], h, p1), (.meth x "setFeature" [.str (cs "http://xml.org/sax/features/namespaces"), .int 1], a, q), (.meth x "setContentHandler" [.obj 0 true], b, q)] (.ok .none) q) ∧
  (∀ arg x z o m r, Follows w (f.parse w arg x z) () ((match arg with | .str t => [(.fn "open" [.str t, .str (cs "rb")], o, ())] | _ => []) ++ (if truth x = true then [] else [(.fn "make_parser" [], m, ())]) ++
    [(.fn "DOMEventStream" [match arg with | .str _ => o | v => v, if truth x = true then x else m, if z = .none then .int 16364 else z], r, ())]) (.ok r) ()) ∧
  (∀ s x k b m r, Follows w (f.parseString w s x) () ((.fn "len" [s], k, ()) :: (.fn "StringIO" [s], b, ()) :: ((if truth x = true then [] else [(.fn "make_parser" [], m, ())]) ++
    [(.fn "DOMEventStream" [b, if truth x = true then x else m, k], r, ())])) (.ok r) ())

theorem fo_follows (w : World) (pair : V → String × V) (me node : V) : ∀ (f : Fo) (par : V) (ps : List V) (T : List (Call × V × Unit)) (r : Except E V) (k : Nat), f.sound pair node →
    (∀ n, k ≤ n → Follows w (expandLoop w pair me node n (par :: ps)) () T r ()) → ∀ n, f.size + k ≤ n → Follows w (expandLoop w pair me node n (par :: ps)) () (f.script pair me par ++ T) r () := by
  intro f; induction f with
  | nil => intro par ps T r k _ H n hn; exact H n (by simp only [Fo.size] at hn; omega)
  | leaf e a rest ih =>
    intro par ps T r k hs H n hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [Fo.size] at hn; omega⟩
    unfold expandLoop; refine f_call ?_
    rw [if_neg (by rw [h1]; decide), if_neg h2, if_neg h4]; dsimp only
    refine f_call ?_
    rw [if_neg h3]; exact ih par ps T r k h5 H n (by simp only [Fo.size] at hn; omega)
  | elem e a kids s rest ihk ihr =>
    intro par ps T r k hs H n hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [Fo.size] at hn; omega⟩
    unfold expandLoop; refine f_call ?_
    rw [if_neg (by rw [h1]; decide), if_neg h2, if_neg (by rw [h3]; decide)]; dsimp only
    refine f_call ?_
    rw [if_pos h3]
    show Follows w _ () ((kids.script pair me (pair e).2 ++ (Call.meth me "getEvent" [], s, ()) :: rest.script pair me par) ++ T) r ()
    rw [List.append_assoc]
    refine ihk (pair e).2 (par :: ps) _ r (rest.size + k + 1) h4 (fun m hm => ?_) n (by simp only [Fo.size] at hn; omega)
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold expandLoop; refine f_call ?_
    rw [if_neg (by rw [h5]; decide), if_neg h6, if_pos h7]; dsimp only
    exact ihr par ps T r k h8 H m (by omega)
theorem cut_follows (w : World) (pair : V → String × V) (me node : V) : ∀ (c : Cut) (par : V) (ps : List V), c.sound pair node → ∀ n, c.size ≤ n →
    Follows w (expandLoop w pair me node n (par :: ps)) () (c.script pair me par) (.ok .none) () := by
  intro c; induction c with
  | done f z =>
    intro par ps hs n hn
    refine fo_follows w pair me node f par ps _ _ 1 hs.1 (fun m hm => ?_) n (by simpa [Cut.size] using hn)
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold expandLoop; refine f_call ?_
    by_cases h : truth z = false
    · rw [if_pos h]; exact f_pure w _ _
    · rw [if_neg h, if_pos (hs.2.resolve_left h)]; exact f_pure w _ _
  | open_ f e a c ih =>
    intro par ps hs n hn
    obtain ⟨h0, h1, h2, h3, h4⟩ := hs
    refine fo_follows w pair me node f par ps _ _ (1 + c.size) h0 (fun m hm => ?_) n (by simp only [Cut.size] at hn; omega)
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold expandLoop; refine f_call ?_
    rw [if_neg (by rw [h1]; decide), if_neg h2, if_neg (by rw [h3]; decide)]; dsimp only
    refine f_call ?_
    rw [if_pos h3]; exact ih (pair e).2 (par :: ps) h4 m (by omega)
theorem reset_follows (w : World) (p : DS) (a b : V) : Follows w (reset w) p [(.meth p.parser "setFeature" [.str (cs "http://xml.org/sax/features/namespaces"), .int 1], a, { p with pull := some (pdInit .none) }),
    (.meth p.parser "setContentHandler" [.obj 0 true], b, { p with pull := some (pdInit .none) })] (.ok .none) { p with pull := some (pdInit .none) } := by
  unfold reset; exact f_upd (f_self (f_call (f_self (f_call (f_pure w _ _)))))
theorem endsLaw_proven : EndsLaw ends := by
  intro w
  have maker : ∀ (x m : V) {S : List (Call × V × Unit)} {r : Except E V} {g : V → M Unit V}, Follows w (g (if truth x = true then x else m)) () S r () →
      Follows w ((if truth x = false then call w (.fn "make_parser" []) else pure x : M Unit V) >>= g) () ((if truth x = true then [] else [(.fn "make_parser" [], m, ())]) ++ S) r () := by
    intro x m S r g H
    cases h : truth x with
    | true => rw [h, if_pos rfl] at H; rw [if_neg (by decide), if_pos rfl]; exact H
    | false => rw [h, if_neg (by decide)] at H; rw [if_pos rfl, if_neg (by decide)]; exact f_call H
  refine ⟨fun me v => ?_, fun _ => rfl, fun pair me node c h n hn => cut_follows w pair me node c node [] h n hn, fun p a b => reset_follows w p a b, fun p s x z h a b => ?_, fun arg x z o m r => ?_, fun s x k b m r => ?_⟩
  · show Follows w (next w me) _ _ _ _; unfold next; refine f_call ?_
    by_cases h : truth v = true
    · rw [if_pos h, if_pos h]; exact f_pure w _ _
    · rw [if_neg h, if_neg h]; exact f_raise w _ _
  · show Follows w (streamInit w s x z) _ _ _ _; unfold streamInit
    refine f_upd (f_upd (f_upd (f_call ?_)))
    cases h : truth h with
    | true => rw [if_neg (by decide)]; exact reset_follows w _ a b
    | false => rw [if_pos rfl]; exact f_upd (reset_follows w _ a b)
  · show Follows w (parse w arg x z) _ _ _ _; unfold parse; dsimp only
    cases arg with
    | str t => exact f_call (maker x m f_last)
    | none => exact maker x m f_last
    | bool _ => exact maker x m f_last
    | int _ => exact maker x m f_last
    | obj _ _ => exact maker x m f_last
  · show Follows w (parseString w s x) _ _ _ _; unfold parseString
    exact f_call (f_call (maker x m f_last))

/-! ### Wrong functions -/
/-- Every call gives v. -/
def one (v : V) : World := fun _ _ => .ok v
theorem play_one {σ : Type} (v : V) : ∀ (S : List (Call × V × σ)) (z : Except E α × σ) (l : Log), (∀ c ∈ S, c.2.1 = v) → play (one v) S z l = some (z.1, z.2, l ++ S.map (·.1)) := by
  intro S; induction S with
  | nil => intro z l _; simp [play]
  | cons c S ih =>
    obtain ⟨c, u, s⟩ := c; intro z l h
    have : u = v := h _ (.head _)
    subst this
    unfold play one; dsimp only; rw [if_pos rfl]
    have := ih z (l ++ [c]) fun x hx => h x (.tail _ hx)
    unfold one at this; rw [this]; simp
theorem run_one {σ : Type} {v : V} {f : M σ α} {p p' : σ} {S : List (Call × V × σ)} {r : Except E α} (F : Follows (one v) f p S r p') (h : ∀ c ∈ S, c.2.1 = v) : f p [] = (r, p', S.map (·.1)) := by
  have := F [] _ (play_one v S (r, p') [] h); simpa using this
def o1 : V := .obj 1 true
def pd1 : PD := { pdInit .none with document := .obj 5 true, stack := [.obj 5 true, .obj 6 true] }
def names (r : Except E V × PD × Log) : List String := r.2.2.map fun | .meth _ n _ => n | .get _ n => n | .put _ n _ => n | .fn n _ => n
def qOf (r : Except E V × PD × Log) : List Ev := r.2.1.q
def errOf (r : Except E V × PD × Log) : Option E := match r.1 with | .error e => some e | .ok _ => none
/-- the value of an attribute is not set -/
theorem start_wrong1 : ¬ StartLaw { pullDOM with start := fun w n as => startElement w n (as.map fun a => (a.1, V.none)) } := fun H => by
  have := congrArg (fun r => r.2.2) (run_one ((H (one o1) pd1).1 (cs "a") [⟨cs "b", .int 3, o1, o1, o1⟩] _ _ _ (.old o1 rfl)) (by simp [At.script])); revert this; decide +kernel
/-- the pending events are lost -/
theorem start_wrong2 : ¬ StartLaw { pullDOM with build := fun w u t => do upd fun p => { p with pending := p.pending.map fun _ => [] }; buildDocument w u t } := fun H => by
  let p : PD := { pdInit .none with pending := some [("COMMENT", [.int 3])] }
  have := congrArg names (run_one ((H (one o1) p).2.1 none (some (cs "a")) (.fn "" []) _ _ _ (.new o1 o1 [.com (.int 3) o1] rfl rfl) rfl) (by simp [pendScript, Pend.step])); revert this; decide +kernel
/-- the start tag is not put on the stack -/
theorem start_wrong3 : ¬ StartLaw { pullDOM with start := fun w n as => do let v ← startElement w n as; upd fun p => { p with stack := p.stack.dropLast }; return v } := fun H => by
  have := congrArg (fun r => r.2.1.stack) (run_one ((H (one o1) pd1).1 (cs "a") [] _ _ _ (.old o1 rfl)) (by simp)); revert this; decide +kernel
def nsAttr : PD := { pd1 with given := [((some xmlnsNS, cs "p"), .str (cs "u"))] }
theorem ns_run {f : Sax} (H : StartNSLaw f) : f.startNS (one o1) none (cs "a") none nsAttr [] = (.ok .none, opened nsAttr o1,
    [.meth (.obj 5 true) "createElement" [.str (cs "a")], .meth (.obj 5 true) "createAttributeNS" [.str xmlnsNS, .str (cs "xmlns:p")], .meth o1 "setAttributeNodeNS" [o1], .put o1 "value" (.str (cs "u"))]) := by
  obtain ⟨c, r, e⟩ : ∃ c r, xmlnsNS = c :: r := ⟨_, _, rfl⟩
  have F := ((H (one o1) nsAttr none (cs "a") none).2.2 _ _ _ _ _ _ (.plain (.inl rfl)) (.old o1 rfl) [⟨some xmlnsNS, cs "p", .str (cs "u"), cs "xmlns:p", o1, o1, o1⟩]
    (by intro a ha; rw [List.mem_singleton] at ha; subst ha; exact .inr ⟨c, r, by rw [e], by rw [← e]; exact .decl (cs "p") (by decide)⟩)).1 rfl
  exact run_one F (by
    intro x hx; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · have : (AtN.script nsAttr o1 ⟨some xmlnsNS, cs "p", .str (cs "u"), cs "xmlns:p", o1, o1, o1⟩).all (fun x => decide (x.2.1 = o1)) = true := by decide +kernel
      rw [List.all_eq_true] at this; exact of_decide_eq_true (this x hx))
/-- the element and the attributes are made without their namespaces -/
theorem startNS_wrong1 : ¬ StartNSLaw { pullDOM with startNS := fun w u n t => do
    let p ← self
    startElement w n (p.given.map fun a => (a.1.2, a.2)) } := fun H => by
  have := congrArg names (ns_run H); revert this; decide +kernel
/-- a declaration is no attribute -/
theorem startNS_wrong2 : ¬ StartNSLaw { pullDOM with startNS := fun w u n t => do upd fun p => { p with given := p.given.filter fun a => a.1.1 ≠ some xmlnsNS }; startElementNS w u n t } := fun H => by
  have := congrArg names (ns_run H); revert this; decide +kernel
/-- a uri that is not in the context gives a name without prefix -/
theorem startNS_wrong3 : ¬ StartNSLaw { pullDOM with startNS := fun w u n t => do upd fun p => { p with cur := fun x => some ((p.cur x).getD none) }; startElementNS w u n t } := fun H => by
  have := congrArg errOf (run_one ((H (one o1) pd1 (some (cs "u")) (cs "a") none).1 117 [] rfl rfl (by decide)) (by simp)); revert this; decide +kernel
/-- endDocument moves lastEvent to its event -/
theorem event_wrong1 : ¬ EventLaw { pullDOM with endDoc := do let p ← self; upd fun p => p.emit ("END_DOCUMENT", [p.document]); let _ ← popM; return .none } := fun H => by
  have := congrArg (fun r => r.2.1.last) (run_one ((H (one o1) pd1).2.2.2.2.2.2.2.1 [.obj 5 true] (.obj 6 true) rfl) (by simp)); revert this; decide +kernel
/-- a comment before the root is dropped -/
theorem event_wrong2 : ¬ EventLaw { pullDOM with comment := fun w s => do let p ← self; if truth p.document = true then comment w s else return .none } := fun H => by
  have := congrArg (fun r => r.2.1.pending) (run_one (((H (one o1) (pdInit .none)).2.2.2.1 rfl).1 [] rfl |>.1 (.int 3)) (by simp)); revert this; decide +kernel
/-- white space gives CHARACTERS -/
theorem event_wrong3 : ¬ EventLaw { pullDOM with white := characters } := fun H => by
  have := congrArg qOf (run_one ((H (one o1) pd1).2.2.2.2.1 (.int 3) o1).2 (by simp)); revert this; decide +kernel
/-- endElementNS leaves the node on the stack -/
theorem event_wrong4 : ¬ EventLaw { pullDOM with endNS := do let p ← self; let _ ← endElementNS; upd fun q => { q with stack := p.stack }; return .none } := fun H => by
  have := congrArg (fun r => r.2.1.stack) (run_one ((H (one o1) pd1).1 [.obj 5 true] (.obj 6 true) rfl).2 (by simp)); revert this; decide +kernel
/-- without pending events a new document is made as usual -/
theorem startNS_wrong4 : ¬ StartNSLaw { pullDOM with startNS := fun w u n t => do upd fun p => { p with pending := some (p.pending.getD []) }; startElementNS w u n t } := fun H => by
  have := congrArg errOf (run_one ((H (one o1) { pdInit .none with pending := none } none (cs "a") none).2.1 _ _ _ o1 (.plain (.inl rfl)) rfl rfl) (by simp)); revert this; decide +kernel
/-- the uri None is taken for an empty text -/
theorem small_wrong4 : ¬ SmallLaw { small with startMap := fun p u => startPrefixMapping p (some (u.getD [])) } := fun H => by
  obtain ⟨p', e, _, _, h, _⟩ := H.2.2.2.2.1 (pdInit .none) none none []
  have := congrArg (fun r => r.2.1.xmlns) e; dsimp only at this; rw [h] at this; revert this; decide +kernel
/-- endPrefixMapping takes the oldest context -/
theorem small_wrong1 : ¬ SmallLaw { small with endMap := fun _ => do upd fun p => { p with cur := (p.ctxs.getLast?).getD p.cur, ctxs := p.ctxs.tail, shared := false }; return .none } := fun H => by
  have := congrArg (fun r => r.2.1.cur none) ((H.2.2.2.2.2.1 { pdInit .none with ctxs := [fun _ => some none, fun _ => none] } none []).1 _ _ rfl); revert this; decide +kernel
/-- the empty prefix is kept as it is -/
theorem small_wrong2 : ¬ SmallLaw { small with startMap := fun p u => do let v ← startPrefixMapping p u; upd fun d => { d with cur := d.cur.set u p }; return v } := fun H => by
  obtain ⟨p', e, _, h, _⟩ := H.2.2.2.2.1 (pdInit .none) (some []) (some (cs "u")) []
  have := congrArg (fun r => r.2.1.cur (some (cs "u"))) e; dsimp only at this; rw [h] at this; revert this; decide +kernel
/-- error prints and passes -/
theorem small_wrong3 : ¬ SmallLaw { small with error := fun _ => .ok .none } := fun H => by have := (H.2.2.2.2.2.2.2.1 (err "a" "b")).1; cases this
/-- the new element is given to the document -/
theorem tree_wrong1 : ¬ TreeLaw { sax2dom with start := fun w n as => do
    let _ ← startElement w n as
    let p ← self
    let cur ← idx outOfRange p.stack.getLast?
    let _ ← call w (.meth p.document "appendChild" [cur])
    return .none } := fun H => by
  have F := (((H (one o1)).1 (cs "a") [] pd1 _ _).2 _ ((startLaw_proven (one o1) pd1).1 (cs "a") [] _ _ _ (.old o1 rfl))) _ _ (.ok [.obj 5 true] (.obj 6 true) o1 o1 (by decide +kernel))
  have := congrArg (fun r => r.2.2) (run_one F (by simp)); revert this; decide +kernel
/-- text is not added -/
theorem tree_wrong2 : ¬ TreeLaw { sax2dom with chars := characters } := fun H => by
  have F := (((H (one o1)).2.2.2.1 (.int 3) pd1 _ _).2 _ ((eventLaw_proven (one o1) pd1).2.2.2.2.1 (.int 3) o1).1) _ _ (.ok [.obj 5 true] (.obj 6 true) o1 o1 "CHARACTERS" [] (by decide +kernel) (by decide +kernel))
  have := congrArg names (run_one F (by simp)); revert this; decide +kernel
/-- a processing instruction before the root is passed over -/
theorem tree_wrong3 : ¬ TreeLaw { sax2dom with pi := fun w t d => do let _ ← procInst w t d; let p ← self; if p.lastEv.isNone then return .none else addLast w } := fun H => by
  have F := (((H (one o1)).2.2.1 (.int 3) (.int 4) (pdInit .none) _ _).2 _ ((((eventLaw_proven (one o1) (pdInit .none)).2.2.2.1 rfl).1 [] rfl).2 (.int 3) (.int 4))) _ _ (.noEvent rfl)
  have := congrArg errOf (run_one F (by simp)); revert this; decide +kernel
def ds1 : DS := { pull := some { pdInit .none with q := [("A", []), ("B", [])], last := some 2 } }
/-- the last event is given -/
theorem stream_wrong1 : ¬ StreamLaw { stream with get := fun w n => do setPull fun d => { d with q := d.q.reverse }; getEvent w n } := fun H => by
  have := congrArg (fun r => r.1.toOption) ((H.1 (fun _ _ => (.ok .none, id)) 1 ds1 _ [] rfl).1 _ _ rfl).1; revert this; decide +kernel
/-- lastEvent is not put back when the queue is empty: what the parser brings is lost -/
theorem stream_wrong2 : ¬ StreamLaw { stream with get := readLoop } := fun H => by
  let w : FWorld := fun _ c => (.ok (.int 1), match c with | .meth _ "feed" _ => fun d => if d.last = none then d else { d with q := [("A", [])] } | _ => id)
  let p : DS := { pull := some { pdInit .none with last := none } }
  have := congrArg (fun r => r.1.toOption) ((H.1 w 4 p _ [] rfl).2.2.1 rfl 0 _ _ _ (.got _ _ _ (.int 1) (.int 1) ("A", []) [] rfl (by decide) rfl rfl rfl) (by decide))
  revert this; decide +kernel
/-- the parser is not closed at the end -/
theorem stream_wrong3 : ¬ StreamLaw { stream with get := fun w n => getEvent (fun l c => match c with | .meth _ "close" _ => (.ok .none, id) | c => w l c) n } := fun H => by
  let w : FWorld := fun _ c => match c with | .meth _ "close" _ => (.error ⟨"E", []⟩, id) | _ => (.ok .none, id)
  let p : DS := { pull := some (pdInit .none) }
  have := congrArg (fun r => match r.1 with | .error e => some e.cls | .ok _ => none) ((H.1 w 4 p _ [] rfl).2.2.1 rfl 0 _ _ _ (.eof _ _ .none rfl rfl) (by decide))
  revert this; decide +kernel
/-- the pair of an event: odd numbers a START_ELEMENT of the next one, 4 and 6 others -/
def pairT : V → String × V | .obj 1 _ => ("START_ELEMENT", .obj 2 true) | .obj 3 _ => ("CHARACTERS", .obj 4 true) | .obj 5 _ => ("END_ELEMENT", .obj 2 true) | v => ("END_ELEMENT", v)
def seqW : World := fun l c => .ok (if c = .meth .none "getEvent" [] then (if l.length = 0 then .obj 1 true else if l.length = 2 then .obj 3 true else if l.length = 4 then .obj 5 true else .none) else .none)
/-- every node is added to the node that is expanded -/
theorem ends_wrong1 : ¬ EndsLaw { ends with expand := fun w pair me node n => expandNode w (fun v => if (pair v).1 = "START_ELEMENT" then ("CHARACTERS", (pair v).2) else pair v) me node n } := fun H => by
  have F := (H seqW).2.2.1 pairT .none (.obj 9 true) (.done (.elem (.obj 1 true) .none (.leaf (.obj 3 true) .none .nil) (.obj 5 true) .nil) .none) (by simp [Cut.sound, Fo.sound, pairT, truth]) 9 (by decide)
  cases h : play (α := V) seqW (Cut.script pairT .none (.obj 9 true) (.done (.elem (.obj 1 true) .none (.leaf (.obj 3 true) .none .nil) (.obj 5 true) .nil) .none)) (.ok .none, ()) [] with
  | none => have : (play (α := V) seqW (Cut.script pairT .none (.obj 9 true) (.done (.elem (.obj 1 true) .none (.leaf (.obj 3 true) .none .nil) (.obj 5 true) .nil) .none)) (.ok .none, ()) []).isSome = true := by decide +kernel
            rw [h] at this; cases this
  | some x =>
    have a := congrArg (fun r => some r.2.2) (F [] x h)
    have b := congrArg (Option.map fun r => r.2.2) h
    have := a.trans b.symm; revert this; decide +kernel
/-- `__next__` gives None at the end -/
theorem ends_wrong2 : ¬ EndsLaw { ends with next := fun w me => call w (.meth me "getEvent" []) } := fun H => by
  have := congrArg (fun r => r.1.toOption) (run_one ((H (one .none)).1 .none .none) (by simp)); revert this; decide +kernel
/-- a file name is opened as text -/
theorem ends_wrong3 : ¬ EndsLaw { ends with parse := fun w a x z => match a with | .str t => do let s ← call w (.fn "open" [.str t]); parse w s x z | a => parse w a x z } := fun H => by
  have := congrArg (fun r => r.2.2) (run_one ((H (one o1)).2.2.2.2.2.1 (.str []) o1 o1 o1 o1 o1) (by simp [truth, o1])); revert this; decide +kernel
end PyLean.TextLibs.Dom.Pull
