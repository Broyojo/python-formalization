import PyLean.TextLibs.Dom.Builder

/-! `xml.dom.xmlbuilder`: the bodies that call other objects (Lib/xml/dom/xmlbuilder.py:180-205, 215-255, 361-366). A call may raise or give any value, and its answer may depend on all calls before it. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Bld

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.UnicodeObj

/-- A DOMInputSource, by its attributes -/
structure Source where
  byteStream : V := .none
  characterStream : V := .none
  stringData : V := .none
  encoding : V := .none
  publicId : V := .none
  systemId : V := .none
  baseURI : V := .none
  deriving DecidableEq
/-- What the bodies do outside of themselves -/
inductive Call
  | attr (o : V) (n : String)            -- `o.n`
  | assign (n : String) (v : V)          -- `self.n = v`
  | own (n : String)                     -- `self.n`
  | newResolver                          -- `DOMEntityResolver()`
  | resolve (r pub sys : V)              -- `r.resolveEntity(pub, sys)`
  | urlopen (u : V)                      -- `urllib.request.urlopen(u)`
  | maker (options : Ob)                 -- `expatbuilder.makeBuilder(options)`
  | parseFile (b stream : V)             -- `b.parseFile(stream)`
  | buildOpener                          -- `urllib.request.build_opener()`
  | getOpener                            -- `self._get_opener()`
  | createOpener                         -- `self._create_opener()`
  | open_ (o sys : V)                    -- `o.open(sys)`
  | guess (source : Source)              -- `self._guess_media_encoding(source)`
  | info (b : V)                         -- `b.info()`
  | getParam (i : V) (n : String)        -- `i.get_param(n)`
  | lower (v : V)                        -- `v.lower()`
abbrev Log := List Call
structure World where
  /-- The answer to a call, given the calls before it -/
  ans : Log → Call → Except E V
  /-- `urlparse(systemId)`: the path, and `urlunparse` of the parts with another path -/
  parse : V → Except E (T × (T → V))
abbrev P (α : Type) := Log → Except E α × Log
def bndP (f : P α) (g : α → P β) : P β := fun l => match f l with | (.ok a, l) => g a l | (.error e, l) => (.error e, l)
def pureP (a : α) : P α := fun l => (.ok a, l)
def raise (e : E) : P α := fun l => (.error e, l)
def call (w : World) (c : Call) : P V := fun l => (w.ans l c, l ++ [c])
instance : Monad P where
  pure := pureP
  bind := bndP

/-! ### The bodies -/
/-- `_parse_bytestream(stream, options)` -/
def parseBytes (w : World) (stream : V) (options : Ob) : P V := do
  let b ← call w (.maker options)
  call w (.parseFile b stream)
/-- `copy.copy(self._options)` with the filter and the errorHandler of the builder -/
def ownOptions (b : Builder) : Ob := (b.options.set (cs "filter") b.filter).set (cs "errorHandler") b.errorHandler
/-- `parse(input)` -/
def parse (w : World) (b : Builder) (input : V) : P V := do
  let options := ownOptions b
  let fp ← call w (.attr input "byteStream")
  if fp = .none then do
    let s ← call w (.attr input "systemId")
    if truth s = true then do
      let s ← call w (.attr input "systemId")
      let fp ← call w (.urlopen s)
      parseBytes w fp options
    else parseBytes w fp options
  else parseBytes w fp options
/-- `parseURI(uri)` -/
def parseURI (w : World) (b : Builder) (uri : V) : P V := do
  if truth b.entityResolver = true then do
    let input ← call w (.resolve b.entityResolver .none uri)
    parse w b input
  else do
    let r ← call w .newResolver
    let input ← call w (.resolve r .none uri)
    parse w b input
/-- `_get_opener()` -/
def getOpener (w : World) : P V := fun l => match call w (.own "_opener") l with
  | (.error e, l) => if e.cls = "AttributeError" then (do
      let o ← call w .createOpener
      let _ ← call w (.assign "_opener" o)
      call w (.own "_opener") : P V) l else (.error e, l)
  | r => r
def createOpener (w : World) : P V := call w .buildOpener
/-- `_guess_media_encoding(source)` -/
def guess (w : World) (source : V) : P V := do
  let b ← call w (.attr source "byteStream")
  let i ← call w (.info b)
  let c ← call w (.getParam i "charset")
  if c ≠ .none then call w (.lower c) else return .none
/-- `posixpath.dirname(path) + "/"` (Lib/posixpath.py:176-185) -/
def dirSlash (p : T) : T :=
  let head := (p.reverse.dropWhile (· ≠ 47)).reverse
  let head := if head ≠ [] ∧ ¬ (∀ c ∈ head, c = 47) then (head.reverse.dropWhile (· = 47)).reverse else head
  head ++ [47]
/-- `resolveEntity(publicId, systemId)` -/
def resolveEntity (w : World) (pub sys : V) : P Source := do
  if sys = .none then raise ⟨"AssertionError", []⟩ else do
  let s : Source := { publicId := pub, systemId := sys }
  let o ← call w .getOpener
  let b ← call w (.open_ o sys)
  let s := { s with byteStream := b }
  let c ← call w (.guess s)
  let s := { s with encoding := c }
  match w.parse sys with
  | .error e => raise e
  | .ok (path, again) =>
    if path ≠ [] ∧ path.getLast? ≠ some 47 then return { s with baseURI := again (dirSlash path) } else return s

/-! ### What pins them -/
/-- The calls S with their answers, one after the other: if each gives this answer, these are all calls and the outcome is r. If one of them raises instead, after the answers of those before it, its exception comes out and no other call is made. -/
def Follows (w : World) (f : P α) (S : List (Call × V)) (r : Except E α) : Prop := ∀ l,
  ((∀ a c v b, S = a ++ (c, v) :: b → w.ans (l ++ a.map (·.1)) c = .ok v) → f l = (r, l ++ S.map (·.1))) ∧
  ∀ a c v b e, S = a ++ (c, v) :: b → (∀ a' c' v' b', a = a' ++ (c', v') :: b' → w.ans (l ++ a'.map (·.1)) c' = .ok v') → w.ans (l ++ a.map (·.1)) c = .error e → f l = (.error e, l ++ a.map (·.1) ++ [c])
theorem follows_nil (w : World) (r : Except E α) : Follows w (fun l => (r, l)) [] r := fun l => ⟨fun _ => by simp, fun a c v b e h => by simp at h⟩
theorem follows_call {w : World} {c : Call} {v : V} {g : V → P α} {S : List (Call × V)} {r : Except E α} (h : Follows w (g v) S r) : Follows w (call w c >>= g) ((c, v) :: S) r := by
  intro l
  constructor
  · intro H
    have h0 := H [] c v S rfl
    simp only [List.map_nil, List.append_nil] at h0
    show bndP (call w c) g l = _
    unfold bndP call; rw [h0]; dsimp only
    rw [(h (l ++ [c])).1 fun a c' v' b e => ?_]
    · simp
    · have := H ((c, v) :: a) c' v' b (by rw [e]; rfl)
      simpa using this
  · intro a c' v' b e hs ha he
    show bndP (call w c) g l = _
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      simp only [List.map_nil, List.append_nil] at he ⊢
      unfold bndP call; rw [he]
    | cons x a =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      have h0 := ha [] c v a rfl
      simp only [List.map_nil, List.append_nil] at h0
      unfold bndP call; rw [h0]; dsimp only
      have h1 : ∀ a' c'' v'' b', a = a' ++ (c'', v'') :: b' → w.ans (l ++ [c] ++ a'.map (·.1)) c'' = .ok v'' := by
        intro a' c'' v'' b' q
        have := ha ((c, v) :: a') c'' v'' b' (by rw [q]; rfl); simpa using this
      rw [(h (l ++ [c])).2 a c' v' b e hs h1 (by simpa using he)]
      simp
theorem follows_last (w : World) (c : Call) (v : V) : Follows w (call w c) [(c, v)] (.ok v) := by
  have := follows_call (c := c) (v := v) (g := fun v => (fun l => (.ok v, l) : P V)) (follows_nil w (.ok v))
  have e : (call w c >>= fun v => (fun l => (.ok v, l) : P V)) = call w c := by
    funext l; show bndP _ _ l = _; unfold bndP call; cases w.ans l c <;> rfl
  rwa [e] at this

/-- The calls of `parse(input)`: `byteStream` is b; if it is None, `systemId` is s, and if that is true it is read again as s' and `urlopen(s')` gives u; then `makeBuilder` with the options o gives m, and `m.parseFile` of the stream gives r -/
def parseSteps (o : Ob) (input b s s' u m r : V) : List (Call × V) :=
  (.attr input "byteStream", b) :: (if b = .none then (.attr input "systemId", s) :: (if truth s = true then [(.attr input "systemId", s'), (.urlopen s', u)] else []) else []) ++
    [(.maker o, m), (.parseFile m (if b = .none ∧ truth s = true then u else b), r)]
/-- The options of the builder, with its filter and its errorHandler in the place of those two -/
def With (b : Builder) (o : Ob) : Prop := o (cs "filter") = some b.filter ∧ o (cs "errorHandler") = some b.errorHandler ∧ ∀ n, n ≠ cs "filter" → n ≠ cs "errorHandler" → o n = b.options n
structure Bodies where
  bytes : World → V → Ob → P V
  parse : World → Builder → V → P V
  uri : World → Builder → V → P V
  getOpener : World → P V
  create : World → P V
  guess : World → V → P V
  resolve : World → V → V → P Source
def bodies : Bodies := ⟨parseBytes, parse, parseURI, getOpener, createOpener, guess, resolveEntity⟩
def ParseLaw (f : Bodies) : Prop :=
  (∀ w stream o m r, Follows w (f.bytes w stream o) [(.maker o, m), (.parseFile m stream, r)] (.ok r)) ∧
  (∀ w b input, ∃ o, With b o ∧ ∀ y s s' u m r, Follows w (f.parse w b input) (parseSteps o input y s s' u m r) (.ok r)) ∧
  (∀ w b uri, ∃ o, With b o ∧ ∀ n input y s s' u m r,
    (truth b.entityResolver = true → Follows w (f.uri w b uri) ((.resolve b.entityResolver .none uri, input) :: parseSteps o input y s s' u m r) (.ok r)) ∧
    (truth b.entityResolver = false → Follows w (f.uri w b uri) ((.newResolver, n) :: (.resolve n .none uri, input) :: parseSteps o input y s s' u m r) (.ok r)))
/-- `q` is the path p up to its last slash, with one slash at the end: `/` for a p without a slash; if only slashes stand before the last part, one more than those; else the text up to the last character that is no slash before the last part, and one slash. -/
def Dir (p q : T) : Prop := (47 ∉ p → q = [47]) ∧
  (∀ k t, 47 ∉ t → p = List.replicate (k + 1) 47 ++ t → q = List.replicate (k + 2) 47) ∧
  ∀ h c k t, 47 ∉ t → c ≠ 47 → p = h ++ [c] ++ List.replicate (k + 1) 47 ++ t → q = h ++ [c, 47]
def OpenLaw (f : Bodies) : Prop :=
  (∀ w v, Follows w (f.create w) [(.buildOpener, v)] (.ok v)) ∧
  (∀ w l, (∀ v, w.ans l (.own "_opener") = .ok v → f.getOpener w l = (.ok v, l ++ [.own "_opener"])) ∧
    (∀ e, w.ans l (.own "_opener") = .error e → (e.cls ≠ "AttributeError" → f.getOpener w l = (.error e, l ++ [.own "_opener"])) ∧
      (e.cls = "AttributeError" → ∃ g : P V, f.getOpener w l = g (l ++ [.own "_opener"]) ∧ ∀ o x v, Follows w g [(.createOpener, o), (.assign "_opener" o, x), (.own "_opener", v)] (.ok v)))) ∧
  (∀ w s b i c x, Follows w (f.guess w s) ((.attr s "byteStream", b) :: (.info b, i) :: (.getParam i "charset", c) :: (if c = .none then [] else [(.lower c, x)])) (.ok (if c = .none then .none else x))) ∧
  (∀ w pub l, f.resolve w pub .none l = (.error ⟨"AssertionError", []⟩, l)) ∧
  (∀ w pub sys, sys ≠ .none → ∀ o b c, let S : List (Call × V) := [(.getOpener, o), (.open_ o sys, b), (.guess { byteStream := b, publicId := pub, systemId := sys }, c)]
    let s : Source := { byteStream := b, encoding := c, publicId := pub, systemId := sys }
    (∀ e, w.parse sys = .error e → Follows w (f.resolve w pub sys) S (.error e)) ∧
    (∀ path again, w.parse sys = .ok (path, again) → (path = [] ∨ (∃ h, path = h ++ [47]) → Follows w (f.resolve w pub sys) S (.ok s)) ∧
      (∀ h x, path = h ++ [x] → x ≠ 47 → ∃ q, Dir path q ∧ Follows w (f.resolve w pub sys) S (.ok { s with baseURI := again q }))))

theorem with_own (b : Builder) : With b (ownOptions b) := by
  unfold ownOptions Ob.set
  exact ⟨(if_neg (by decide)).trans (if_pos rfl), if_pos rfl, fun n h1 h2 => (if_neg h2).trans (if_neg h1)⟩
theorem bytes_follows (w : World) (stream : V) (o : Ob) (m r : V) : Follows w (parseBytes w stream o) [(.maker o, m), (.parseFile m stream, r)] (.ok r) :=
  follows_call (follows_last w _ _)
theorem parse_follows (w : World) (b : Builder) (input y s s' u m r : V) : Follows w (parse w b input) (parseSteps (ownOptions b) input y s s' u m r) (.ok r) := by
  unfold parse parseSteps; dsimp only
  refine follows_call ?_
  by_cases h : y = .none
  · rw [if_pos h, if_pos h]
    by_cases t : truth s = true
    · rw [if_pos t, if_pos ⟨h, t⟩]
      refine follows_call ?_
      rw [if_pos t]
      exact follows_call (follows_call (bytes_follows w u _ m r))
    · rw [if_neg t, if_neg (fun x => t x.2)]
      refine follows_call ?_
      rw [if_neg t]
      exact bytes_follows w y _ m r
  · rw [if_neg h, if_neg h, if_neg (fun x => h x.1)]
    exact bytes_follows w y _ m r
theorem parseLaw_proven : ParseLaw bodies := by
  refine ⟨bytes_follows, fun w b input => ⟨_, with_own b, parse_follows w b input⟩, fun w b uri => ⟨_, with_own b, fun n input y s s' u m r => ⟨fun t => ?_, fun t => ?_⟩⟩⟩
  · show Follows w (parseURI w b uri) _ _; unfold parseURI; rw [if_pos t]
    exact follows_call (parse_follows w b input y s s' u m r)
  · show Follows w (parseURI w b uri) _ _; unfold parseURI; rw [if_neg (by rw [t]; decide)]
    exact follows_call (follows_call (parse_follows w b input y s s' u m r))

theorem drop_none {t : T} (h : 47 ∉ t) (r : T) : (t ++ r).dropWhile (· ≠ 47) = r.dropWhile (· ≠ 47) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, List.dropWhile_cons, if_pos (by simpa using fun e => h.1 e.symm)]; exact ih h.2
theorem drop_slashes (k : Nat) (r : T) : (List.replicate k 47 ++ r).dropWhile (· = 47) = r.dropWhile (· = 47) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons, if_pos (by simp)]; exact ih
theorem dir_ok (p : T) : Dir p (dirSlash p) := by
  refine ⟨fun h => ?_, fun k t ht e => ?_, fun h c k t ht hc e => ?_⟩
  · have := drop_none (t := p.reverse) (by simpa using h) []
    simp only [List.append_nil, List.dropWhile_nil] at this
    unfold dirSlash; dsimp only; rw [this]; rfl
  · have := drop_none (t := t.reverse) (by simpa using ht) (List.replicate (k + 1) 47)
    have q : p.reverse.dropWhile (· ≠ 47) = List.replicate (k + 1) 47 := by
      rw [e, List.reverse_append, List.reverse_replicate, this, List.replicate_succ, List.dropWhile_cons, if_neg (by simp)]
    unfold dirSlash; dsimp only; rw [q, List.reverse_replicate, if_neg (fun x => x.2 fun c hc => (List.mem_replicate.1 hc).2)]
    rw [show k + 2 = (k + 1) + 1 from rfl, List.replicate_succ' (n := k + 1)]
  · have := drop_none (t := t.reverse) (by simpa using ht) (List.replicate (k + 1) 47 ++ (c :: h.reverse))
    have q : p.reverse.dropWhile (· ≠ 47) = List.replicate (k + 1) 47 ++ (c :: h.reverse) := by
      rw [e]; simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      rw [this, List.replicate_succ, List.cons_append, List.dropWhile_cons, if_neg (by simp)]
    unfold dirSlash; dsimp only; rw [q, if_pos ⟨by simp, fun x => hc (x c (by simp))⟩, List.reverse_reverse, drop_slashes, List.dropWhile_cons, if_neg (by simpa using hc)]
    simp
theorem openLaw_proven : OpenLaw bodies := by
  refine ⟨fun w v => follows_last w _ v, fun w l => ⟨fun v h => ?_, fun e h => ⟨fun n => ?_, fun n => ⟨_, ?_, fun o x v => follows_call (follows_call (follows_last w _ v))⟩⟩⟩, fun w s b i c x => ?_, fun w pub l => ?_, fun w pub sys hs o b c => ⟨fun e h => ?_, fun path again h => ⟨fun q => ?_, fun p x e hx => ⟨_, dir_ok path, ?_⟩⟩⟩⟩
  · show getOpener w l = _; unfold getOpener call; rw [h]
  · show getOpener w l = _; unfold getOpener call; rw [h]; dsimp only; rw [if_neg n]
  · show getOpener w l = _; unfold getOpener; rw [show call w (.own "_opener") l = (.error e, l ++ [.own "_opener"]) from by unfold call; rw [h]]; dsimp only; rw [if_pos n]
  · refine follows_call (follows_call (follows_call ?_))
    by_cases n : c = .none
    · rw [if_neg (by simpa using n), if_pos n, if_pos n]; exact follows_nil w _
    · rw [if_pos (by simpa using n), if_neg n, if_neg n]; exact follows_last w _ x
  · show resolveEntity w pub .none l = _; unfold resolveEntity; rw [if_pos rfl]; rfl
  · show Follows w (resolveEntity w pub sys) _ _; unfold resolveEntity; rw [if_neg hs]
    refine follows_call (follows_call (follows_call ?_)); rw [h]; exact follows_nil w _
  · show Follows w (resolveEntity w pub sys) _ _; unfold resolveEntity; rw [if_neg hs]
    refine follows_call (follows_call (follows_call ?_)); rw [h]; dsimp only
    rw [if_neg (by rcases q with rfl | ⟨a, rfl⟩ <;> simp)]; exact follows_nil w _
  · show Follows w (resolveEntity w pub sys) _ _; unfold resolveEntity; rw [if_neg hs]
    refine follows_call (follows_call (follows_call ?_)); rw [h]; dsimp only
    rw [if_pos (by rw [e]; simp [hx])]; exact follows_nil w _

/-! ### Wrong functions -/
/-- Every call gives the same answer v. -/
def same (v : V) : World := ⟨fun _ _ => .ok v, fun _ => .ok (cs "/a/b", fun p => .str p)⟩
theorem run_of {w : World} {f : P α} {S : List (Call × V)} {r : Except E α} (F : Follows w f S r) (h : ∀ p ∈ S, ∀ l, w.ans l p.1 = .ok p.2) : f [] = (r, S.map (·.1)) := by
  have := (F []).1 fun a c v b e => h (c, v) (by rw [e]; simp) _
  simpa using this
def b0 : Builder := ⟨look defaults, .int 5, .int 6, .none⟩
def names : Log → List Nat := fun l => l.map fun | .attr _ _ => 0 | .assign _ _ => 1 | .own _ => 2 | .newResolver => 3 | .resolve .. => 4 | .urlopen _ => 5 | .maker _ => 6 | .parseFile .. => 7 | _ => 8
def optsAt (n : T) : Log → List (Option V) := fun l => l.filterMap fun | .maker o => some (o n) | _ => none
theorem parse_run {f : Bodies} (H : ParseLaw f) (v : V) (hv : v ≠ .none) : ∃ o, With b0 o ∧ f.parse (same v) b0 .none [] = (.ok v, [.attr .none "byteStream", .maker o, .parseFile v v]) := by
  obtain ⟨o, W, F⟩ := H.2.1 (same v) b0 .none
  refine ⟨o, W, ?_⟩
  have := run_of (F v v v v v v) (by unfold parseSteps; rw [if_neg hv, if_neg (fun x => hv x.1)]; simp [same])
  rw [this]; unfold parseSteps; rw [if_neg hv, if_neg (fun x => hv x.1)]; rfl
/-- the filter of the builder is not handed on -/
theorem parse_wrong1 : ¬ ParseLaw { bodies with parse := fun w b i => parse w { b with filter := .none } i } := fun H => by
  obtain ⟨o, W, e⟩ := parse_run H (.int 1) (by decide)
  have := congrArg (fun x => optsAt (cs "filter") x.2) e
  simp only [optsAt, List.filterMap_cons, List.filterMap_nil, W.1] at this
  revert this; decide +kernel
/-- the stream is opened from the systemId also when there is a byteStream -/
theorem parse_wrong2 : ¬ ParseLaw { bodies with parse := fun w b i => do
    let s ← call w (.attr i "systemId")
    let fp ← call w (.urlopen s)
    parseBytes w fp (ownOptions b) } := fun H => by
  obtain ⟨o, W, e⟩ := parse_run H (.int 1) (by decide)
  have : names (_ : Except E V × Log).2 = [0, 6, 7] := congrArg (fun x => names x.2) e; revert this; decide +kernel
/-- parseURI does not ask the entityResolver of the builder -/
theorem parse_wrong3 : ¬ ParseLaw { bodies with uri := fun w b u => parseURI w { b with entityResolver := .none } u } := fun H => by
  obtain ⟨o, W, F⟩ := H.2.2 (same (.int 1)) { b0 with entityResolver := .obj 7 true } .none
  have := run_of ((F (.int 1) (.int 1) (.int 1) (.int 1) (.int 1) (.int 1) (.int 1) (.int 1)).1 (by decide)) (by simp [parseSteps, same])
  have : names (_ : Except E V × Log).2 = [4, 0, 6, 7] := congrArg (fun x => names x.2) this; revert this; decide +kernel
/-- the first answer of a call that raises is passed over: with no opener yet, None -/
theorem open_wrong1 : ¬ OpenLaw { bodies with getOpener := fun w l => match call w (.own "_opener") l with | (.error _, l) => (.ok .none, l) | r => r } := fun H => by
  have h := (H.2.1 ⟨fun _ _ => .error ⟨"KeyError", []⟩, fun _ => .error ⟨"", []⟩⟩ []).2 _ rfl
  have := congrArg (fun x : Except E V × Log => x.1.toOption) (h.1 (by decide)); revert this; decide
/-- the new opener is not kept -/
theorem open_wrong2 : ¬ OpenLaw { bodies with getOpener := fun w l => match call w (.own "_opener") l with | (.error e, l) => if e.cls = "AttributeError" then call w .createOpener l else (.error e, l) | r => r } := fun H => by
  let w : World := ⟨fun l _ => if l.length = 0 then .error ⟨"AttributeError", []⟩ else .ok (.int 1), fun _ => .error ⟨"", []⟩⟩
  obtain ⟨g, e, F⟩ := ((H.2.1 w []).2 ⟨"AttributeError", []⟩ rfl).2 rfl
  have q := (F (.int 1) (.int 1) (.int 1) ([] ++ [.own "_opener"])).1 (fun a c v b h => by
    have hv : v = .int 1 := by
      have : (c, v) ∈ [(Call.createOpener, V.int 1), (.assign "_opener" (.int 1), .int 1), (.own "_opener", .int 1)] := by rw [h]; simp
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with x | x | x <;> exact x.2
    subst hv; dsimp only [w]; rw [if_neg (by simp)])
  rw [← e] at q
  have := congrArg (fun x : Except E V × Log => x.2.length) q
  revert this; decide +kernel
/-- the encoding is not in lower case -/
theorem open_wrong3 : ¬ OpenLaw { bodies with guess := fun w s => do let b ← call w (.attr s "byteStream"); let i ← call w (.info b); call w (.getParam i "charset") } := fun H => by
  have := run_of (H.2.2.1 (same (.int 1)) .none (.int 1) (.int 1) (.int 1) (.int 1)) (by simp [same])
  have := congrArg (fun x => names x.2) this; revert this; decide +kernel
/-- the baseURI is the whole systemId -/
theorem open_wrong4 : ¬ OpenLaw { bodies with resolve := fun w pub sys => do let s ← resolveEntity w pub sys; return { s with baseURI := sys } } := fun H => by
  obtain ⟨q, D, F⟩ := ((H.2.2.2.2 (same (.int 1)) .none (.int 2) (by decide) (.int 1) (.int 1) (.int 1)).2 (cs "/a/b") _ rfl).2 (cs "/a/") 98 (by decide) (by decide)
  have := run_of F (by simp [same])
  have := congrArg (fun x : Except E Source × Log => x.1.toOption.map (·.baseURI)) this
  have q0 : (V.int 2) = .str q := Option.some.inj this
  cases q0

/-! ### `DocumentLS.saveXML` on the heap of minidom -/
def noCode : T → Option (T → T) := fun _ => none
/-- `d.saveXML(snode)` for a Document d of the heap h -/
def saveXML (n d : Nat) (snode : Option Nat) (h : H) : R T :=
  match snode with
  | none => toxml noCode n d none none h
  | some s => if (h.nd s).doc ≠ some d then (.error ⟨"WrongDocumentErr", []⟩, h) else toxml noCode n s none none h
/-- A node of another document, or of none (each Document, d too): WrongDocumentErr without arguments, and nothing changes. For None what `d.toxml()` gives, else what `snode.toxml()` gives; for sound trees that is the text of the tree, behind the declaration for None. -/
def SaveLaw (f : Nat → Nat → Option Nat → H → R T) : Prop := ∀ (h : H) (d : Nat),
  (∀ n s, (h.nd s).doc ≠ some d → f n d (some s) h = (.error ⟨"WrongDocumentErr", []⟩, h)) ∧
  (∀ n s, (h.nd s).doc = some d → f n d (some s) h = toxml noCode n s none none h) ∧ (∀ n, f n d none h = toxml noCode n d none none h) ∧
  (∀ s t, t.sound → (h.nd s).doc = some d → (h.nd s).ty ≠ 9 → Rep h [s] t → ∃ n0, ∀ n, n0 ≤ n → ∃ h', Ens h h' ∧ f n d (some s) h = (.ok (render [] [] [] (lines 0 t)), h')) ∧
  (∀ t, t.sound → (h.nd d).ty = 9 → Rep h (h.nd d).kids t → ∃ n0, ∀ n, n0 ≤ n → ∃ h', Ens h h' ∧ f n d none h = (.ok (cs "<?xml version=\"1.0\" ?>" ++ render [] [] [] (lines 0 t)), h'))
theorem saveLaw_proven : SaveLaw saveXML := by
  intro h d
  have some_eq : ∀ n s, (h.nd s).doc = some d → saveXML n d (some s) h = toxml noCode n s none none h := fun n s e => if_neg fun x => x e
  refine ⟨fun n s e => if_pos e, some_eq, fun _ => rfl, fun s t so e ty r => ?_, fun t so ty r => ?_⟩
  · obtain ⟨n0, H⟩ := toXmlLaw_proven noCode h s t none none [] [] so (by simp [Blank]) (by simp [Blank]) (.inr ⟨ty, r⟩)
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h', E, a, b⟩ := H n hn
    refine ⟨h', E, ?_⟩
    rw [some_eq n s e, b, a]; simp [ty]
  · obtain ⟨n0, H⟩ := toXmlLaw_proven noCode h d t none none [] [] so (by simp [Blank]) (by simp [Blank]) (.inl ⟨ty, r⟩)
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨h', E, a, b⟩ := H n hn
    refine ⟨h', E, ?_⟩
    show toxml noCode n d none none h = _
    rw [b, a]; simp [ty, decl]
def noTree : H := ⟨fun i => if i = 0 then { ty := 9, name := cs "#document" } else if i = 1 then { ty := 8, data := cs "c", doc := some 0 } else { ty := 8, data := cs "z" }, 3⟩
def textOf (r : R T) : Option T := r.1.toOption
/-- a node of no document is written -/
theorem save_wrong1 : ¬ SaveLaw fun n d s h => toxml noCode n (s.getD d) none none h := fun H => by
  have := congrArg textOf ((H noTree 0).1 5 2 (by decide)); revert this; decide +kernel
/-- the whole document is written for a node of it -/
theorem save_wrong2 : ¬ SaveLaw fun n d s h => match saveXML n d s h with | (.ok _, _) => toxml noCode n d none none h | r => r := fun H => by
  have := congrArg textOf ((H noTree 0).2.1 5 1 (by decide)); revert this; decide +kernel
/-- the Document given for itself is written -/
theorem save_wrong3 : ¬ SaveLaw fun n d s h => if s = some d then toxml noCode n d none none h else saveXML n d s h := fun H => by
  have := congrArg textOf ((H noTree 0).1 5 0 (by decide)); revert this; decide +kernel

/-- For a systemId whose path is one name behind the root, the baseURI has the path `/`. -/
def RootBase : Prop := ∀ (w : World) (pub sys : V) (t : T) (again : T → V) (l l' : Log) (s : Source), sys ≠ .none → w.parse sys = .ok (47 :: t, again) → t ≠ [] → 47 ∉ t → resolveEntity w pub sys l = (.ok s, l') → s.baseURI = again [47]
/-- Refuted: it is `//`, as `posixpath.dirname` leaves the root as `/` and a slash is added. -/
theorem rootBase_refuted : ¬ RootBase := fun H => by
  have := H ⟨fun _ _ => .ok .none, fun _ => .ok (cs "/x", .str)⟩ .none (.int 1) (cs "x") .str [] _ _ (by decide) rfl (by decide) (by decide) rfl
  revert this; decide +kernel
end PyLean.TextLibs.Dom.Bld
