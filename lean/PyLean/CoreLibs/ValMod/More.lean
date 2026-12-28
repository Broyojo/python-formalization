import PyLean.CoreLibs.ValMod.Web2Laws
import PyLean.CoreLibs.ValMod.SmallLaws
import PyLean.CoreLibs.ThreadMod.Threads
import PyLean.TextLibs.UrlSpecUnquote

/-! `repr(thread)`, `AddressHeader.addresses` and `Request._parse` on actual values -/

namespace PyLean.CoreLibs.ValMod.More

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.EmailRest (getAddresses)
open PyLean.CoreLibs.ThreadMod (threadRepr)
open PyLean.CoreLibs.NetMod (rqParse)
open Sm (Law law_of law_no ofE)
open Web (optT)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### repr(thread) -/

structure Thr where
  cls : T
  init : Bool
  started : Bool
  done : Bool
  daemon : Bool
  ident : Option Int
  name : T
def intO : Option Int → V | some n => .int n | none => .none
def Thr.v (t : Thr) : V := .obj "Thread" [("__class__", .obj "type" [("__name__", .str t.cls)]), ("_initialized", .bool t.init), ("_started", .obj "Event" [("flag", .bool t.started)]), ("_os_thread_handle", .obj "handle" [("done", .bool t.done)]), ("_daemonic", .bool t.daemon), ("_ident", intO t.ident), ("_name", .str t.name)]
def numT (n : Int) : T := cs (toString n)
def thT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.is_set()", [e] => some (attrV "flag" e)
  | "_.is_done()", [h] => some (attrV "done" h)
  | "_ % _", [.str f, .int n] => some (if f = cs " %s" then pure (.str (32 :: numT n)) else unmodelled)
  | _, _ => none
table thT
abbrev Wth : World St V := vX (also thT txt) cmps [] { tx := fun v => match v with | .str t => pure t | _ => unmodelled }
/-- The state (`stopped` before `started`), `daemon` for a daemon and the number, if it has one -/
def thrText (t : Thr) : T := cs "<" ++ t.cls ++ cs "(" ++ t.name ++ cs ", " ++ (if t.done = true then cs "stopped" else if t.started = true then cs "started" else cs "initial") ++ (if t.daemon = true then cs " daemon" else []) ++ (match t.ident with | some n => 32 :: numT n | none => []) ++ cs ")>"
def thrOut (t : Thr) : Except V V := if t.init = true then .ok (.str (thrText t)) else .error (.exc "AssertionError" [.str (cs "Thread.__init__() was not called")])
theorem thread_v (s : St) (t : Thr) : threadRepr Wth t.v s = (thrOut t, s) := by
  obtain ⟨c, i, st, d, dm, id, nm⟩ := t
  unfold threadRepr Thr.v thrOut
  cases i
  · rfl
  · unfold thrText
    cases st <;> cases d <;> cases dm <;> cases id <;> run2 [intO] <;> simp [pure_run]

/-! ### The addresses of a header -/

abbrev Wad : World St V := vX txt cmps
def hdSt (a : V) (g : List Sm.Grp) (P : Cells) : St := ⟨[("_addresses", a), ("_groups", .tup (g.map Sm.Grp.v))], P⟩
def allOf (g : List Sm.Grp) : V := .tup ((g.flatMap (·.addrs)).map Sm.Addr.v)
theorem inner (n : Nat) (g : Sm.Grp) (hn : g.addrs.length < n) (l : List V) (s : St) : over Wad n (.tup (g.addrs.map Sm.Addr.v)) l (fun l a => return l ++ [a]) s = (.ok (l ++ g.addrs.map Sm.Addr.v), { s with cells := s.cells ++ [[]] }) := by
  rw [over_x (step := fun l a => l ++ [a]) n _ _ rfl (by simpa using hn) l (fun l a => return l ++ [a]) (by intro b x _ s; rfl), ← Sm.fold_app Sm.Addr.v g.addrs l, List.foldl_map]
def addrsOf : V → List V | .obj _ [_, (_, .tup l)] => l | _ => []
theorem run_all (P : Cells) (g : List Sm.Grp) : ∀ b : List V, runP (γ := List V) (fun b Q x => (.inl (b ++ addrsOf x), Q)) id (g.map Sm.Grp.v) b P = (b ++ (g.flatMap (·.addrs)).map Sm.Addr.v, P) := by
  induction g with
  | nil => intro b; simp [runP]
  | cons a g ih => intro b; simp only [List.map_cons, runP]; rw [ih]; simp [addrsOf, Sm.Grp.v]
theorem addresses_v (n : Nat) (g : List Sm.Grp) (P : Cells) (h1 : g.length < n) (h2 : ∀ a ∈ g, a.addrs.length < n) :
    ∃ s', getAddresses Wad n (.name "self") (hdSt .none g P) = (.ok (allOf g), s') ∧ look "_addresses" s'.attrs = some (allOf g) := by
  unfold getAddresses hdSt
  obtain ⟨c, hc⟩ := over_big (l := txt) (t := cmps) (g := []) (e := {}) n (.tup (g.map Sm.Grp.v)) (g.map Sm.Grp.v) [("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))] P rfl (by simpa using h1) ([] : List V)
    (fun b x => do return .inl (← (do over Wad n (← Wad.attr "addresses" x) b fun l a => return l ++ [a]))) id (fun b Q x => (.inl (b ++ addrsOf x), Q)) (fun b x hx Q hQ => ⟨hQ, fun r c => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      refine ⟨c ++ [[]], ?_⟩
      have h3 : Wad.attr "addresses" a.v = pure (.tup (a.addrs.map Sm.Addr.v)) := rfl
      rw [h3]
      simp only [bind_run, pure_run, inner n a (h2 a ha)]
      simp [addrsOf, Sm.Grp.v]⟩)
  rw [run_all] at hc
  have hc' : over Wad n (.tup (g.map Sm.Grp.v)) [] (fun l group => do over Wad n (← Wad.attr "addresses" group) l fun l a => return l ++ [a]) ⟨[("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P⟩ = _ := hc
  refine ⟨⟨("_addresses", allOf g) :: [("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P ++ c⟩, ?_, rfl⟩
  rw [bind_run, show Wad.attr "_addresses" (.name "self") ⟨[("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P⟩ = (.ok .none, ⟨[("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P⟩) from rfl]
  dsimp only
  rw [ite_eq_left (show Wad.isNone .none = true from rfl)]
  rw [bind_run, show Wad.attr "_groups" (.name "self") ⟨[("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P⟩ = (.ok (.tup (g.map Sm.Grp.v)), ⟨[("_addresses", .none), ("_groups", .tup (g.map Sm.Grp.v))], P⟩) from rfl]
  dsimp only
  rw [bind_run, hc']
  rfl
/-- The second time they are only read. -/
theorem addresses_again (n : Nat) (l : List V) (g : List Sm.Grp) (P : Cells) : getAddresses Wad n (.name "self") (hdSt (.tup l) g P) = (.ok (.tup l), hdSt (.tup l) g P) := rfl

/-! ### The parts of a URL -/

/-- `_splittype` and `_splithost`: `([^/:]+):(.*)` and `//([^/#?]*)(.*)` from the start -/
def typeOf (u : T) : Option T × T :=
  let run := u.takeWhile fun c => c != 47 && c != 58
  if run ≠ [] ∧ (u.drop run.length).head? = some 58 then (some (lower run), u.drop (run.length + 1)) else (none, u)
def hostSplit (r : T) : Option T × T :=
  let h := r.takeWhile fun c => c != 47 && c != 35 && c != 63
  let p := r.drop h.length
  (some h, if p = [] ∨ p.head? = some 47 then p else 47 :: p)
def hostPart : T → Option T × T
  | 47 :: 47 :: r => hostSplit r
  | r => (none, r)
/-- `unquote(t)`: the project's model of urllib.parse (TextLibs/UrlModel.lean) -/
def unq (t : T) : Except V V := match TextLibs.Url.unquote (.str t) (some .utf8) (some .replace) with | .ok t => .ok (.str t) | .error e => .error (excOf e)
section
variable (rp : T → T)
def paT (n : String) (a : List V) : Option M1 := match n, a with
  | "_splittype(_)", [.str u] => some (pure (.tup [optT (typeOf u).1, .str (typeOf u).2]))
  | "_splithost(_)", [.str u] => some (pure (.tup [optT (hostPart u).1, .str (hostPart u).2]))
  | "unquote(_)", [.str t] => some (ofE (unq t))
  | "'unknown url type: %r' % _", [.str t] => some (pure (.str (cs "unknown url type: " ++ rp t)))
  | _, _ => none
table paT
abbrev Wpa : World St V := vX (also (paT rp) txt) cmps
def urlSt (u full : T) : St := ⟨[("_full_url", .str u), ("full_url", .str full)], []⟩
/-- The exception, or what the attributes `type`, `host` and `selector` become. `rp` is repr(), used in the message only. -/
def parsed (u full : T) : Except V (V × V × V) := match typeOf u with
  | (none, _) => .error (.exc "ValueError" [.str (cs "unknown url type: " ++ rp full)])
  | (some t, r) => match hostPart r with
    | (none, _) => .ok (.str t, .none, .str r)
    | (some h, p) => match unq h with | .ok v => .ok (.str t, v, .str p) | .error e => .error e
def parts (s : List (String × V)) : Option (V × V × V) := do return (← look "type" s, ← look "host" s, ← look "selector" s)
def ParseLaw (f : T × T → M1) : Prop := ∀ a, match parsed rp a.1 a.2 with
    | .error e => ∃ s', f a (urlSt a.1 a.2) = (.error e, s')
    | .ok p => ∃ s', f a (urlSt a.1 a.2) = (.ok .none, s') ∧ parts s'.attrs = some p
theorem unq_nil : unq [] = .ok (.str []) := rfl
theorem hostPart_none (r : T) (p : T) (h : hostPart r = (none, p)) : p = r := by
  unfold hostPart at h; split at h
  · unfold hostSplit at h; injection h with h _; cases h
  · injection h with _ h; exact h.symm
theorem parse_v : ParseLaw rp fun _ => rqParse (Wpa rp) (.name "self") := by
  rintro ⟨u, full⟩
  dsimp only
  unfold parsed rqParse urlSt
  cases h1 : typeOf u with
  | mk t r =>
    cases t with
    | none => exact ⟨_, by run2 [h1, optT, isNoneV]; rfl⟩
    | some t =>
      dsimp only
      cases h2 : hostPart r with
      | mk h p =>
        cases h with
        | none =>
          dsimp only
          have := hostPart_none r p h2
          subst this
          refine ⟨⟨("selector", .str p) :: ("host", .none) :: ("type", .str t) :: [("_full_url", .str u), ("full_url", .str full)], []⟩, ?_, rfl⟩
          run2 [h1, h2, optT, isNoneV]
        | some h =>
          dsimp only
          by_cases h3 : h = []
          · subst h3
            rw [unq_nil]
            refine ⟨⟨("selector", .str p) :: ("host", .str []) :: ("type", .str t) :: [("_full_url", .str u), ("full_url", .str full)], []⟩, ?_, rfl⟩
            run2 [h1, h2, optT, isNoneV, List.isEmpty_nil, Bool.not_true]
          · have h4 : h.isEmpty = false := by simp [h3]
            cases h5 : unq h with
            | ok v =>
              dsimp only
              refine ⟨⟨("host", v) :: ("selector", .str p) :: ("host", .str h) :: ("type", .str t) :: [("_full_url", .str u), ("full_url", .str full)], []⟩, ?_, rfl⟩
              run2 [h1, h2, h4, h5, optT, isNoneV, ofE]
            | error e =>
              dsimp only
              refine ⟨⟨("selector", .str p) :: ("host", .str h) :: ("type", .str t) :: [("_full_url", .str u), ("full_url", .str full)], []⟩, ?_⟩
              run2 [h1, h2, h4, h5, optT, isNoneV, ofE]
end
theorem take_drop (p : Nat → Bool) (s r : T) (hs : ∀ c ∈ s, p c = true) (hr : r = [] ∨ ∃ c q, r = c :: q ∧ p c = false) : (s ++ r).takeWhile p = s := by
  induction s with
  | nil => rcases hr with rfl | ⟨c, q, rfl, h⟩ <;> simp [*]
  | cons a s ih => simp only [List.cons_append, List.takeWhile_cons, hs a (by simp), ite_true, ih fun c hc => hs c (by simp [hc])]
theorem tw_mem (p : Nat → Bool) (c : Nat) (l : T) (h : c ∈ l.takeWhile p) : p c = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact ih h
    · cases h
/-- The scheme is what stands before the first colon, in lower case, if it is not empty and has no slash; without one the text has no type. -/
theorem typeOf_is (u : T) : (∀ s r, u = s ++ 58 :: r → s ≠ [] → (∀ c ∈ s, c ≠ 47 ∧ c ≠ 58) → typeOf u = (some (lower s), r)) ∧
    ((¬∃ s r, u = s ++ 58 :: r ∧ s ≠ [] ∧ ∀ c ∈ s, c ≠ 47 ∧ c ≠ 58) → typeOf u = (none, u)) := by
  constructor
  · rintro s r rfl hs hc
    have := take_drop (fun c => c != 47 && c != 58) s (58 :: r) (fun c h => by simp [hc c h]) (.inr ⟨58, r, rfl, rfl⟩)
    unfold typeOf
    dsimp only
    rw [this]
    simp [hs, ← List.drop_drop]
  · intro h
    unfold typeOf
    dsimp only
    generalize hr : u.takeWhile (fun c => c != 47 && c != 58) = run
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    obtain ⟨q, hq⟩ : ∃ q, u.drop run.length = 58 :: q := by
      cases h3 : u.drop run.length with
      | nil => rw [h3] at h2; cases h2
      | cons c q => rw [h3] at h2; injection h2 with h2; exact ⟨q, by rw [h2]⟩
    refine h ⟨run, q, ?_, h1, fun c hc => ?_⟩
    · have h3 := List.takeWhile_append_dropWhile (p := fun c => c != 47 && c != 58) (l := u)
      rw [hr] at h3
      generalize List.dropWhile _ u = d at h3
      rw [← h3, List.drop_left] at hq
      rw [← h3, hq]
    · rw [← hr] at hc; have := tw_mem _ _ _ hc; simpa using this
/-- The host is what stands between `//` and the next slash, question mark or number sign; the selector is the rest, with a slash at its start; without `//` there is no host. -/
theorem hostPart_is : (∀ h p : T, (∀ c ∈ h, c ≠ 47 ∧ c ≠ 35 ∧ c ≠ 63) → (p = [] ∨ ∃ q, p = 47 :: q) → hostPart (47 :: 47 :: h ++ p) = (some h, p)) ∧
    (∀ h q c, (∀ c ∈ h, c ≠ 47 ∧ c ≠ 35 ∧ c ≠ 63) → (c = 35 ∨ c = 63) → hostPart (47 :: 47 :: h ++ c :: q) = (some h, 47 :: c :: q)) ∧ ∀ r, ¬[47, 47] <+: r → hostPart r = (none, r) := by
  refine ⟨fun h p hh hp => ?_, fun h q c hh hc => ?_, fun r hr => ?_⟩
  · have := take_drop (fun c => c != 47 && c != 35 && c != 63) h p (fun c hc => by simp [hh c hc]) (hp.imp id fun ⟨q, h⟩ => ⟨47, q, h, rfl⟩)
    show hostSplit (h ++ p) = _
    unfold hostSplit
    dsimp only
    rw [this, List.drop_left]
    rcases hp with rfl | ⟨q, rfl⟩ <;> simp
  · have := take_drop (fun c => c != 47 && c != 35 && c != 63) h (c :: q) (fun c hc => by simp [hh c hc]) (.inr ⟨c, q, rfl, by rcases hc with rfl | rfl <;> rfl⟩)
    show hostSplit (h ++ c :: q) = _
    unfold hostSplit
    dsimp only
    rw [this, List.drop_left]
    rcases hc with rfl | rfl <;> simp
  · unfold hostPart; split
    · exact absurd ⟨_, rfl⟩ hr
    · rfl

/-! ### The statements and wrong functions -/

abbrev ThreadLaw := Law thrOut
/-- The first time: the tuple, which is kept -/
def AddressesLaw (f : List Sm.Grp → M1) : Prop := ∀ g P, ∃ s', f g (hdSt .none g P) = (.ok (allOf g), s') ∧ look "_addresses" s'.attrs = some (allOf g)
def big (g : List Sm.Grp) : Nat := g.length + (g.map (·.addrs.length)).sum + 1
def MoreValues : Prop :=
  ThreadLaw (fun t => threadRepr Wth t.v) ∧
  AddressesLaw (fun g => getAddresses Wad (big g) (.name "self")) ∧ (∀ n l g P, getAddresses Wad n (.name "self") (hdSt (.tup l) g P) = (.ok (.tup l), hdSt (.tup l) g P)) ∧
  (∀ rp, ParseLaw rp fun _ => rqParse (Wpa rp) (.name "self")) ∧
  (∀ u : T, (∀ s r, u = s ++ 58 :: r → s ≠ [] → (∀ c ∈ s, c ≠ 47 ∧ c ≠ 58) → typeOf u = (some (lower s), r)) ∧ ((¬∃ s r, u = s ++ 58 :: r ∧ s ≠ [] ∧ ∀ c ∈ s, c ≠ 47 ∧ c ≠ 58) → typeOf u = (none, u))) ∧
  (∀ h p : T, (∀ c ∈ h, c ≠ 47 ∧ c ≠ 35 ∧ c ≠ 63) → (p = [] ∨ ∃ q, p = 47 :: q) → hostPart (47 :: 47 :: h ++ p) = (some h, p)) ∧
  (∀ h q c, (∀ c ∈ h, c ≠ 47 ∧ c ≠ 35 ∧ c ≠ 63) → (c = 35 ∨ c = 63) → hostPart (47 :: 47 :: h ++ c :: q) = (some h, 47 :: c :: q)) ∧ ∀ r, ¬[47, 47] <+: r → hostPart r = (none, r)
theorem moreValues_proven : MoreValues :=
  ⟨law_of fun t s => thread_v s t, fun g P => addresses_v _ g P (by unfold big; omega) fun a ha => by
      have := Web.le_sum (g.map (·.addrs.length)) _ (List.mem_map.2 ⟨a, ha, rfl⟩); unfold big; omega,
   addresses_again, parse_v, typeOf_is, hostPart_is⟩
def th1 : Thr := ⟨cs "Thread", true, true, true, true, some 5, cs "T-1"⟩
/-- `started` before `stopped`; without `daemon`; without the number; None is written -/
theorem thread_w1 : ¬ThreadLaw fun t => ofE (.ok (.str (thrText { t with done := t.done && !t.started }))) := law_no _ th1 (by decide)
theorem thread_w2 : ¬ThreadLaw fun t => ofE (.ok (.str (thrText { t with daemon := false }))) := law_no _ th1 (by decide)
theorem thread_w3 : ¬ThreadLaw fun t => ofE (.ok (.str (thrText { t with ident := none }))) := law_no _ th1 (by decide)
def size' : V → List Nat | .tup l => l.length :: l.map (fun v => match v with | .obj _ ((_, .str t) :: _) => t.length | _ => 0) | _ => []
theorem addresses_no (g : List Sm.Grp → V) (a : List Sm.Grp) (h : size' (g a) ≠ size' (allOf a)) : ¬AddressesLaw fun x => pure (g x) := by
  intro hl
  obtain ⟨s', h1, _⟩ := hl a []
  have : (Except.ok (g a) : Except V V) = .ok (allOf a) := congrArg Prod.fst h1
  injection this with this
  exact h (by rw [this])
def two : List Sm.Grp := [⟨none, [Sm.ad "" "a" "b"]⟩, ⟨none, [Sm.ad "x" "a" "b", Sm.ad "yy" "a" "b"]⟩]
/-- The first of each group; those of the first group; the last group first -/
theorem addresses_w1 : ¬AddressesLaw fun g => pure (.tup ((g.flatMap (·.addrs.take 1)).map Sm.Addr.v)) := addresses_no (fun g => .tup ((g.flatMap (·.addrs.take 1)).map Sm.Addr.v)) two (by decide)
theorem addresses_w2 : ¬AddressesLaw fun g => pure (allOf (g.take 1)) := addresses_no (fun g => allOf (g.take 1)) two (by decide)
theorem addresses_w3 : ¬AddressesLaw fun g => pure (allOf g.reverse) := addresses_no (fun g => allOf g.reverse) two (by decide)
/-- A `_parse` that leaves the attributes `g` -/
def setting (g : T → V × V × V) : T × T → M1 := fun a s => (.ok .none, { s with attrs := ("type", (g a.1).1) :: ("host", (g a.1).2.1) :: ("selector", (g a.1).2.2) :: s.attrs })
def codes (p : V × V × V) : List Nat := Sm.code1 p.1 ++ Sm.code1 p.2.1 ++ Sm.code1 p.2.2
theorem parse_no (g : T → V × V × V) (u : T) (p : V × V × V) (hp : parsed id u [] = .ok p) (h : codes (g u) ≠ codes p) : ¬∀ rp, ParseLaw rp (setting g) := by
  intro hl
  have h1 := hl id (u, [])
  rw [hp] at h1
  obtain ⟨s', h2, h3⟩ := h1
  have h4 := congrArg Prod.snd h2
  dsimp only [setting] at h4
  rw [← h4] at h3
  have : g u = p := by injection h3
  exact h (by rw [this])
def tx (s : String) : V := .str (cs s)
def base (u : T) : V × V × V := match parsed id u [] with | .ok p => p | .error _ => (.none, .none, .none)
/-- The scheme as it is written; a selector without a slash before `?`; an empty host as None -/
theorem parse_w1 : ¬∀ rp, ParseLaw rp (setting fun u => (.str (u.takeWhile (· ≠ 58)), (base u).2)) := parse_no _ (cs "HTTP://h/p") (tx "http", tx "h", tx "/p") rfl (by decide)
theorem parse_w2 : ¬∀ rp, ParseLaw rp (setting fun u => ((base u).1, (base u).2.1, match (base u).2.2 with | .str (47 :: 63 :: q) => .str (63 :: q) | v => v)) := parse_no _ (cs "http://h?q") (tx "http", tx "h", tx "/?q") rfl (by decide)
theorem parse_w3 : ¬∀ rp, ParseLaw rp (setting fun u => ((base u).1, if truthV (base u).2.1 = true then (base u).2.1 else .none, (base u).2.2)) := parse_no _ (cs "file:///p") (tx "file", tx "", tx "/p") rfl (by decide)
end PyLean.CoreLibs.ValMod.More
