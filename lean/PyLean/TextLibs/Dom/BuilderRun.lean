import PyLean.TextLibs.Dom.Builder
import PyLean.TextLibs.UrlSpecUnsplit
import PyLean.TextLibs.UrlSpecSplit

/-! `xml.dom.xmlbuilder`: the bodies that call other objects (Lib/xml/dom/xmlbuilder.py:180-205, 215-255, 361-366). A call may raise or give any value and leave the object in any state; its answer may depend on all calls before it and on the state. -/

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
/-- σ: the state of the object whose method runs -/
structure World (σ : Type) where
  /-- The answer to a call and the state after it, given the state and the calls before it -/
  ans : σ → Log → Call → Except E V × σ
  /-- `unicodedata.normalize('NFKC', _)`, and what `ipaddress.ip_address(_)` says, for urlparse -/
  nfkc : List Nat → List Nat := id
  ipk : List Nat → Option Bool := fun _ => none
abbrev P (σ α : Type) := σ → Log → Except E α × σ × Log
def bndP (f : P σ α) (g : α → P σ β) : P σ β := fun b l => match f b l with | (.ok a, b, l) => g a b l | (.error e, b, l) => (.error e, b, l)
def pureP (a : α) : P σ α := fun b l => (.ok a, b, l)
def raise (e : E) : P σ α := fun b l => (.error e, b, l)
def state : P σ σ := fun b l => (.ok b, b, l)
def put_ (s : σ) : P σ Unit := fun _ l => (.ok (), s, l)
def call (w : World σ) (c : Call) : P σ V := fun b l => let (v, b') := w.ans b l c; (v, b', l ++ [c])
instance : Monad (P σ) where
  pure := pureP
  bind := bndP

/-! ### The bodies -/
/-- `_parse_bytestream(stream, options)` -/
def parseBytes (w : World Builder) (stream : V) (options : Ob) : P Builder V := do
  let b ← call w (.maker options)
  call w (.parseFile b stream)
/-- `copy.copy(self._options)` with the filter and the errorHandler of the builder -/
def ownOptions (b : Builder) : Ob := (b.options.set (cs "filter") b.filter).set (cs "errorHandler") b.errorHandler
/-- `parse(input)` -/
def parse (w : World Builder) (input : V) : P Builder V := do
  let b ← state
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
def parseURI (w : World Builder) (uri : V) : P Builder V := do
  let b ← state
  if truth b.entityResolver = true then do
    let input ← call w (.resolve b.entityResolver .none uri)
    parse w input
  else do
    let r ← call w .newResolver
    let input ← call w (.resolve r .none uri)
    parse w input
/-- `_get_opener()` -/
def getOpener (w : World σ) : P σ V := fun b l => match call w (.own "_opener") b l with
  | (.error e, b, l) => if e.cls = "AttributeError" then (do
      let o ← call w .createOpener
      let _ ← call w (.assign "_opener" o)
      call w (.own "_opener") : P σ V) b l else (.error e, b, l)
  | r => r
def createOpener (w : World σ) : P σ V := call w .buildOpener
/-- `_guess_media_encoding(source)` -/
def guess (w : World σ) (source : V) : P σ V := do
  let b ← call w (.attr source "byteStream")
  let i ← call w (.info b)
  let c ← call w (.getParam i "charset")
  if c ≠ .none then call w (.lower c) else return .none
/-- `posixpath.dirname(path) + "/"` (Lib/posixpath.py:176-185) -/
def dirSlash (p : T) : T :=
  let head := (p.reverse.dropWhile (· ≠ 47)).reverse
  let head := if head ≠ [] ∧ ¬ (∀ c ∈ head, c = 47) then (head.reverse.dropWhile (· = 47)).reverse else head
  head ++ [47]
/-- An exception of urllib.parse; a text that begins with ~ stands for one with a repr in it, see UrlModel.lean -/
def ofPy (e : PyExc) : E := ⟨e.className, [.s (cs e.message)]⟩
/-- `resolveEntity(publicId, systemId)`; a systemId that is no text goes to urlparse as well, which is not said here -/
def resolveEntity (w : World σ) (pub sys : V) : P σ Source := do
  if sys = .none then raise ⟨"AssertionError", []⟩ else do
  let s : Source := { publicId := pub, systemId := sys }
  let o ← call w .getOpener
  let b ← call w (.open_ o sys)
  let s := { s with byteStream := b }
  let c ← call w (.guess s)
  let s := { s with encoding := c }
  match sys with
  | .str t => match Url.urlparse w.nfkc w.ipk (.str t) (.str []) true false with
    | .error e => raise (ofPy e)
    | .ok r => match r.toComp.parts with
      | [scheme, netloc, .str path, params, query, fragment] =>
        if path ≠ [] ∧ path.getLast? ≠ some 47 then
          match Url.urlunparse ⟨[scheme, netloc, .str (dirSlash path), params, query, fragment], none⟩ none with
          | .ok (.str u) => return { s with baseURI := .str u }
          | .ok _ => raise ⟨"not a text", []⟩
          | .error e => raise (ofPy e)
        else return s
      | _ => raise ⟨"not six parts", []⟩
  | _ => raise ⟨"not a text", []⟩

/-! ### What pins them -/
/-- The state after the calls a, begun in b -/
def endS (b : σ) : List (Call × V × σ) → σ | [] => b | x :: a => endS x.2.2 a
/-- The calls S, each with its answer and the state that it leaves, one after the other, begun in the state b: if each gives this, these are all calls, the outcome is r, and the state is the one that the last call left (b if there is none). If one of them raises instead, after the answers of those before it, its exception comes out, no other call is made, and the state is the one it left. So the body itself changes nothing. -/
def Follows (w : World σ) (f : P σ α) (b : σ) (S : List (Call × V × σ)) (r : Except E α) : Prop := ∀ l,
  ((∀ a c v s t, S = a ++ (c, v, s) :: t → w.ans (endS b a) (l ++ a.map (·.1)) c = (.ok v, s)) → f b l = (r, endS b S, l ++ S.map (·.1))) ∧
  ∀ a c v s t e x, S = a ++ (c, v, s) :: t → (∀ a' c' v' s' t', a = a' ++ (c', v', s') :: t' → w.ans (endS b a') (l ++ a'.map (·.1)) c' = (.ok v', s')) →
    w.ans (endS b a) (l ++ a.map (·.1)) c = (.error e, x) → f b l = (.error e, x, l ++ a.map (·.1) ++ [c])
theorem follows_nil (w : World σ) (r : Except E α) (b : σ) : Follows w (fun b l => (r, b, l)) b [] r := fun l => ⟨fun _ => by simp [endS], fun a c v s t e x h => by simp at h⟩
theorem follows_state {w : World σ} {g : σ → P σ α} {b : σ} {S : List (Call × V × σ)} {r : Except E α} (h : Follows w (g b) b S r) : Follows w (state >>= g) b S r := h
theorem follows_call {w : World σ} {c : Call} {v : V} {b s : σ} {g : V → P σ α} {S : List (Call × V × σ)} {r : Except E α} (h : Follows w (g v) s S r) : Follows w (call w c >>= g) b ((c, v, s) :: S) r := by
  intro l
  constructor
  · intro H
    have h0 := H [] c v s S rfl
    simp only [List.map_nil, List.append_nil, endS] at h0
    show bndP (call w c) g b l = _
    unfold bndP call; rw [h0]; dsimp only
    rw [(h (l ++ [c])).1 fun a c' v' s' t e => ?_]
    · simp [endS]
    · have := H ((c, v, s) :: a) c' v' s' t (by rw [e]; rfl)
      simpa [endS] using this
  · intro a c' v' s' t e x hs ha he
    show bndP (call w c) g b l = _
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
      simp only [List.map_nil, List.append_nil, endS] at he ⊢
      unfold bndP call; rw [he]
    | cons y a =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      have h0 := ha [] c v s a rfl
      simp only [List.map_nil, List.append_nil, endS] at h0
      unfold bndP call; rw [h0]; dsimp only
      have h1 : ∀ a' c'' v'' s'' t', a = a' ++ (c'', v'', s'') :: t' → w.ans (endS s a') (l ++ [c] ++ a'.map (·.1)) c'' = (.ok v'', s'') := by
        intro a' c'' v'' s'' t' q
        have := ha ((c, v, s) :: a') c'' v'' s'' t' (by rw [q]; rfl); simpa [endS] using this
      rw [(h (l ++ [c])).2 a c' v' s' t e x hs h1 (by simpa [endS] using he)]
      simp
theorem follows_last (w : World σ) (c : Call) (v : V) (b s : σ) : Follows w (call w c) b [(c, v, s)] (.ok v) := by
  have := follows_call (b := b) (c := c) (v := v) (g := fun v => (fun b l => (.ok v, b, l) : P σ V)) (follows_nil w (.ok v) s)
  have e : (call w c >>= fun v => (fun b l => (.ok v, b, l) : P σ V)) = call w c := by
    funext b l; show bndP _ _ b l = _; unfold bndP call; rcases w.ans b l c with ⟨_ | _, _⟩ <;> rfl
  rwa [e] at this

/-- The calls of `parse(input)`: `byteStream` is y; if it is None, `systemId` is s, and if that is true it is read again as s' and `urlopen(s')` gives u; then `makeBuilder` with the options o gives m, and `m.parseFile` of the stream gives r. The i-th of the six calls leaves the builder t i. -/
def parseSteps (o : Ob) (input y s s' u m r : V) (t : Nat → Builder) : List (Call × V × Builder) :=
  (.attr input "byteStream", y, t 0) :: (if y = .none then (.attr input "systemId", s, t 1) :: (if truth s = true then [(.attr input "systemId", s', t 2), (.urlopen s', u, t 3)] else []) else []) ++
    [(.maker o, m, t 4), (.parseFile m (if y = .none ∧ truth s = true then u else y), r, t 5)]
/-- The options of the builder, with its filter and its errorHandler in the place of those two -/
def With (b : Builder) (o : Ob) : Prop := o (cs "filter") = some b.filter ∧ o (cs "errorHandler") = some b.errorHandler ∧ ∀ n, n ≠ cs "filter" → n ≠ cs "errorHandler" → o n = b.options n
structure Bodies where
  bytes : World Builder → V → Ob → P Builder V
  parse : World Builder → V → P Builder V
  uri : World Builder → V → P Builder V
def bodies : Bodies := ⟨parseBytes, parse, parseURI⟩
/-- For a builder b. `parseURI`: the options are those that the builder has after the call of the resolver. -/
def ParseLaw (f : Bodies) : Prop :=
  (∀ w b stream o m r t t', Follows w (f.bytes w stream o) b [(.maker o, m, t), (.parseFile m stream, r, t')] (.ok r)) ∧
  (∀ w b input, ∃ o, With b o ∧ ∀ y s s' u m r t, Follows w (f.parse w input) b (parseSteps o input y s s' u m r t) (.ok r)) ∧
  (∀ w b uri n input a b', ∃ o, With b' o ∧ ∀ y s s' u m r t,
    (truth b.entityResolver = true → Follows w (f.uri w uri) b ((.resolve b.entityResolver .none uri, input, b') :: parseSteps o input y s s' u m r t) (.ok r)) ∧
    (truth b.entityResolver = false → Follows w (f.uri w uri) b ((.newResolver, n, a) :: (.resolve n .none uri, input, b') :: parseSteps o input y s s' u m r t) (.ok r)))
/-- `q` is the path p up to its last slash, with one slash at the end: `/` for a p without a slash; if only slashes stand before the last part, one more than those; else the text up to the last character that is no slash before the last part, and one slash. -/
def Dir (p q : T) : Prop := (47 ∉ p → q = [47]) ∧
  (∀ k t, 47 ∉ t → p = List.replicate (k + 1) 47 ++ t → q = List.replicate (k + 2) 47) ∧
  ∀ h c k t, 47 ∉ t → c ≠ 47 → p = h ++ [c] ++ List.replicate (k + 1) 47 ++ t → q = h ++ [c, 47]
structure Opens where
  getOpener : World σ → P σ V
  create : World σ → P σ V
  guess : World σ → V → P σ V
  resolve : World σ → V → V → P σ Source
def opens : Opens := ⟨getOpener, createOpener, guess, resolveEntity⟩
/-- The text of six parts of a URI: an empty scheme, params, query or fragment is left out with its mark; an empty netloc is left out unless the scheme is one of `uses_netloc` and the path is empty or begins with a slash. -/
def uri (s n : Option T) (p : T) (a q f : Option T) : T :=
  Url.unsplitPure (Url.dropE s) (Url.fixN s n p) (p ++ Url.opt 59 (Url.dropE a)) (Url.dropE q) (Url.dropE f)
/-- For any state, which the bodies change only by their calls. `resolveEntity` for a text t: urlsplit divides it into scheme, netloc, path with params, query and fragment, and the params are what follows the first `;` behind the last slash if the scheme can have them; if the netloc is one that urlsplit refuses its ValueError comes out behind the calls; the baseURI is None for an empty path or one that ends with a slash, else the text of the same six parts with `Dir` of the path for the path. -/
def OpenLaw (f : Opens) : Prop := ∀ (σ : Type) (w : World σ) (z : σ),
  (∀ v z', Follows w (f.create w) z [(.buildOpener, v, z')] (.ok v)) ∧
  (∀ l, (∀ v z', w.ans z l (.own "_opener") = (.ok v, z') → f.getOpener w z l = (.ok v, z', l ++ [.own "_opener"])) ∧
    (∀ e z', w.ans z l (.own "_opener") = (.error e, z') → (e.cls ≠ "AttributeError" → f.getOpener w z l = (.error e, z', l ++ [.own "_opener"])) ∧
      (e.cls = "AttributeError" → ∃ g : P σ V, f.getOpener w z l = g z' (l ++ [.own "_opener"]) ∧ ∀ o x v z1 z2 z3, Follows w g z' [(.createOpener, o, z1), (.assign "_opener" o, x, z2), (.own "_opener", v, z3)] (.ok v)))) ∧
  (∀ s b i c x z1 z2 z3 z4, Follows w (f.guess w s) z ((.attr s "byteStream", b, z1) :: (.info b, i, z2) :: (.getParam i "charset", c, z3) :: (if c = .none then [] else [(.lower c, x, z4)])) (.ok (if c = .none then .none else x))) ∧
  (∀ pub l, f.resolve w pub .none z l = (.error ⟨"AssertionError", []⟩, z, l)) ∧
  (∀ pub t o b c z1 z2 z3, let S : List (Call × V × σ) := [(.getOpener, o, z1), (.open_ o (.str t), b, z2), (.guess { byteStream := b, publicId := pub, systemId := .str t }, c, z3)]
    let s : Source := { byteStream := b, encoding := c, publicId := pub, systemId := .str t }
    let (scheme, netloc, whole, query, fragment) := Url.splitPure t true
    let (path, params) := Url.pathParams scheme whole
    (∀ e, Url.netlocChk w.nfkc w.ipk netloc = .error e → Follows w (f.resolve w pub (.str t)) z S (.error (ofPy e))) ∧
    (Url.NetlocOk w.nfkc w.ipk netloc → (path = [] ∨ (∃ h, path = h ++ [47]) → Follows w (f.resolve w pub (.str t)) z S (.ok s)) ∧
      (∀ h x, path = h ++ [x] → x ≠ 47 → ∃ d, Dir path d ∧ Follows w (f.resolve w pub (.str t)) z S (.ok { s with baseURI := .str (uri scheme netloc d params query fragment) }))))

theorem with_own (b : Builder) : With b (ownOptions b) := by
  unfold ownOptions Ob.set
  exact ⟨(if_neg (by decide)).trans (if_pos rfl), if_pos rfl, fun n h1 h2 => (if_neg h2).trans (if_neg h1)⟩
theorem bytes_follows (w : World Builder) (b : Builder) (stream : V) (o : Ob) (m r : V) (t t' : Builder) : Follows w (parseBytes w stream o) b [(.maker o, m, t), (.parseFile m stream, r, t')] (.ok r) :=
  follows_call (follows_last w _ _ _ _)
theorem parse_follows (w : World Builder) (b : Builder) (input y s s' u m r : V) (t : Nat → Builder) : Follows w (parse w input) b (parseSteps (ownOptions b) input y s s' u m r t) (.ok r) := by
  unfold parse parseSteps; refine follows_state ?_; dsimp only
  refine follows_call ?_
  by_cases h : y = .none
  · rw [if_pos h, if_pos h]
    by_cases q : truth s = true
    · rw [if_pos q, if_pos ⟨h, q⟩]
      refine follows_call ?_
      rw [if_pos q]
      exact follows_call (follows_call (bytes_follows w _ u _ m r _ _))
    · rw [if_neg q, if_neg (fun x => q x.2)]
      refine follows_call ?_
      rw [if_neg q]
      exact bytes_follows w _ y _ m r _ _
  · rw [if_neg h, if_neg h, if_neg (fun x => h x.1)]
    exact bytes_follows w _ y _ m r _ _
theorem parseLaw_proven : ParseLaw bodies := by
  refine ⟨bytes_follows, fun w b input => ⟨_, with_own b, parse_follows w b input⟩, fun w b uri n input a b' => ⟨_, with_own b', fun y s s' u m r t => ⟨fun q => ?_, fun q => ?_⟩⟩⟩
  · show Follows w (parseURI w uri) _ _ _; unfold parseURI; refine follows_state ?_; rw [if_pos q]
    exact follows_call (parse_follows w b' input y s s' u m r t)
  · show Follows w (parseURI w uri) _ _ _; unfold parseURI; refine follows_state ?_; rw [if_neg (by rw [q]; decide)]
    exact follows_call (follows_call (parse_follows w b' input y s s' u m r t))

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
theorem comp_parts (s n p a q f : Option T) : (Url.Res.toComp ⟨[s, n, p, a, q, f], false, some false⟩).parts = [s, n, p, a, q, f].map Url.toArgStr := by
  simp only [Url.Res.toComp, List.map_cons, List.map_nil]
  cases s <;> cases n <;> cases p <;> cases a <;> cases q <;> cases f <;> rfl
theorem dropE_fill (x : Option T) : Url.dropE (some (x.getD [])) = Url.dropE x := by rcases x with _ | _ | _ <;> rfl
theorem fixN_fill (s n : Option T) (p : T) : Url.fixN (some (s.getD [])) (some (n.getD [])) p = Url.fixN s n p := by
  rcases s with _ | _ | _ <;> rcases n with _ | _ | _ <;> rfl
/-- What resolveEntity does behind its three calls -/
theorem resolve_eq (w : World σ) (pub : V) (t : T) : resolveEntity w pub (.str t) = (do
    let o ← call w .getOpener
    let b ← call w (.open_ o (.str t))
    let c ← call w (.guess { byteStream := b, publicId := pub, systemId := .str t })
    (fun z l => ((match Url.netlocChk w.nfkc w.ipk (Url.splitPure t true).2.1 with
      | .error e => .error (ofPy e)
      | .ok _ =>
        let s : Source := { byteStream := b, encoding := c, publicId := pub, systemId := .str t }
        let x := Url.splitPure t true
        let y := Url.pathParams x.1 x.2.2.1
        .ok (if y.1 ≠ [] ∧ y.1.getLast? ≠ some 47 then { s with baseURI := .str (uri x.1 x.2.1 (dirSlash y.1) y.2 x.2.2.2.1 x.2.2.2.2) } else s)), z, l) : P σ Source)) := by
  unfold resolveEntity; rw [if_neg (by simp)]
  have P := Url.urlparse_eq w.nfkc w.ipk t (some []) true false
  simp only [Url.toArgStr] at P
  dsimp only; rw [P]
  generalize hx : Url.splitPure t true = x
  obtain ⟨s, n, p, q, f⟩ := x
  have hs : Url.schemeWith s (some []) = some (s.getD []) := by cases s <;> rfl
  cases hc : Url.netlocChk w.nfkc w.ipk n with
  | error e => simp only [hc, Except.map]; rfl
  | ok u =>
    simp only [hc, Except.map, Url.parseRes, hx, hs, Url.fillMissing, Bool.false_eq_true, if_false, comp_parts, List.map_cons, List.map_nil, Url.toArgStr]
    have hp : Url.pathParams (some (s.getD [])) p = Url.pathParams s p := by unfold Url.pathParams; cases s <;> rfl
    rw [hp]
    generalize Url.pathParams s p = y
    obtain ⟨y, a⟩ := y
    dsimp only
    have U := Url.unparse_body ⟨[.str (s.getD []), .str (n.getD []), .str (dirSlash y), .str (a.getD []), .str (q.getD []), .str (f.getD [])], none⟩ none (some (s.getD [])) (some (n.getD [])) (dirSlash y) (some (a.getD [])) (some (q.getD [])) (some (f.getD [])) rfl
    simp only [Url.keepOf, Except.bind, Option.getD_none, Bool.not_false, if_true, dropE_fill, fixN_fill] at U
    by_cases h : y ≠ [] ∧ y.getLast? ≠ some 47
    · simp only [if_pos h, Option.getD_some, U]; rfl
    · simp only [if_neg h, Option.getD_some]; rfl
theorem openLaw_proven : OpenLaw opens := by
  intro σ w z
  refine ⟨fun v z' => follows_last w _ v _ _, fun l => ⟨fun v z' h => ?_, fun e z' h => ⟨fun n => ?_, fun n => ⟨_, ?_, fun o x v z1 z2 z3 => follows_call (follows_call (follows_last w _ v _ _))⟩⟩⟩, fun s b i c x z1 z2 z3 z4 => ?_, fun pub l => ?_, fun pub t o b c z1 z2 z3 => ?_⟩
  · show getOpener w z l = _; unfold getOpener call; rw [h]
  · show getOpener w z l = _; unfold getOpener call; rw [h]; dsimp only; rw [if_neg n]
  · show getOpener w z l = _; unfold getOpener; rw [show call w (.own "_opener") z l = (.error e, z', l ++ [.own "_opener"]) from by unfold call; rw [h]]; dsimp only; rw [if_pos n]
  · refine follows_call (follows_call (follows_call ?_))
    by_cases n : c = .none
    · rw [if_neg (by simpa using n), if_pos n, if_pos n]; exact follows_nil w _ _
    · rw [if_pos (by simpa using n), if_neg n, if_neg n]; exact follows_last w _ x _ _
  · show resolveEntity w pub .none z l = _; unfold resolveEntity; rw [if_pos rfl]; rfl
  · have K := resolve_eq w pub t
    generalize Url.splitPure t true = x at K ⊢
    obtain ⟨s, n, p, q, f⟩ := x
    dsimp only at K ⊢
    generalize Url.pathParams s p = y at K ⊢
    obtain ⟨y, a⟩ := y
    dsimp only at K ⊢
    refine ⟨fun e h => ?_, fun h => ⟨fun r => ?_, fun g x hg hx => ⟨_, dir_ok y, ?_⟩⟩⟩
    · show Follows w (resolveEntity w pub (.str t)) _ _ _; rw [K, h]
      exact follows_call (follows_call (follows_call (follows_nil w _ _)))
    · show Follows w (resolveEntity w pub (.str t)) _ _ _; rw [K, (Url.netlocChk_iff _ _ _).2 h]
      refine follows_call (follows_call (follows_call ?_)); dsimp only
      rw [if_neg (by rcases r with rfl | ⟨u, rfl⟩ <;> simp)]
      exact follows_nil w _ _
    · show Follows w (resolveEntity w pub (.str t)) _ _ _; rw [K, (Url.netlocChk_iff _ _ _).2 h]
      refine follows_call (follows_call (follows_call ?_)); dsimp only
      rw [if_pos (by rw [hg]; simp [hx])]
      exact follows_nil w _ _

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
end PyLean.TextLibs.Dom.Bld
