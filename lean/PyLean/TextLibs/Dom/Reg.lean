import PyLean.TextLibs.Dom.Misc

/-! The registry of DOM implementations (domreg.py), `defproperty` (minicompat.py), and `parse` and `parseString` of minidom, which hand over to expatbuilder or pulldom -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Reg

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### domreg.py -/
/-- An implementation: which one it is, and its method hasFeature, which may raise -/
structure Impl where
  id : Nat
  hasF : T → Option T → Except E Bool
/-- `registered`: a dict from names to factories; of a factory we have what a call gives. -/
abbrev Table := List (T × Except E Impl)
/-- `registerDOMImplementation` (domreg.py:21-30): `registered[name] = factory` -/
def register (n : T) (f : Except E Impl) : Table → Table
  | [] => [(n, f)]
  | (m, g) :: r => if m = n then (m, f) :: r else (m, g) :: register n f r
def look (n : T) (t : Table) : Option (Except E Impl) := (t.find? fun p => p.1 = n).map (·.2)
/-- `well_known_implementations` (:11-14), with what `__import__(mod).getDOMImplementation()` gives: there is no module for 4DOM. -/
def known (mini : Impl) (n : T) : Option (Except E Impl) :=
  if n = cs "minidom" then some (.ok mini) else if n = cs "4DOM" then some (.error (err "ModuleNotFoundError" "No module named 'xml.dom.DOMImplementation'")) else none
/-- `for creator in registered.values()` (:69-72) -/
def tryAll (fs : List (T × Option T)) : Table → Except E (Option Impl)
  | [] => .ok none
  | (_, c) :: r => match c with
    | .error e => .error e
    | .ok d => match goodEnough d.hasF fs with | .error e => .error e | .ok 0 => tryAll fs r | .ok _ => .ok (some d)
/-- `for creator in well_known_implementations.keys()` (:74-80): what the lookup raises is passed over. -/
def tryKnown (mini : Impl) (fs : List (T × Option T)) : List T → Except E Impl
  | [] => .error (err "ImportError" "no suitable DOM implementation found")
  | n :: r => match known mini n with
    | some (.ok d) => (match goodEnough d.hasF fs with | .error e => .error e | .ok 0 => tryKnown mini fs r | .ok _ => .ok d)
    | _ => tryKnown mini fs r
/-- `getDOMImplementation` (:39-80). `env` is the variable PYTHON_DOM, None if it is not set or the environment is ignored. The number bounds the calls of itself. -/
def getDom (quote : T → T) (mini : Impl) (t : Table) (env : Option T) : Nat → Option T → Feat → Except E Impl
  | 0, _, _ => .error outOfFuel
  | n + 1, name, features =>
    match name.bind (known mini) with
    | some r => r
    | none =>
    if full name = true then (match look (name.getD []) t with | some r => r | none => .error (keyErr (name.getD []))) else
    match env with
    | some v => getDom quote mini t env n (some v) (.pairs [])
    | none =>
    let go (fs : List (T × Option T)) : Except E Impl := match tryAll fs t with | .error e => .error e | .ok (some d) => .ok d | .ok none => tryKnown mini fs [cs "minidom", cs "4DOM"]
    match features with
    | .none => .error (err "TypeError" "'NoneType' object is not iterable")
    | .text ws => (match parseFeatures quote ws with | .error e => .error e | .ok fs => go fs)
    | .pairs fs => go fs
/-- d is the first of the factories' results that has every feature: each before it gave an implementation that has not. -/
def First (fs : List (T × Option T)) (t : Table) (d : Impl) : Prop := ∃ a n b, t = a ++ (n, .ok d) :: b ∧ (∀ p ∈ a, ∃ x, p.2 = .ok x ∧ goodEnough x.hasF fs = .ok 0) ∧ ∀ p ∈ fs, d.hasF p.1 p.2 = .ok true
/-- With the name minidom the implementation of minidom, with 4DOM ModuleNotFoundError, whatever is registered; with another name what its factory gives, or KeyError(name). Without a name (None or empty) and with PYTHON_DOM, the same for its value, and the features are not looked at; an empty value never comes to an end. Without both: the first registered implementation, in the order of registration, that has every feature; if each gives one that has not, that of minidom if it has them (nothing said if its hasFeature raises), else ImportError. A factory that raises before one was found ends the search with its exception. -/
def GetDomLaw : Prop := ∀ (quote : T → T) (mini : Impl) (t : Table) (env : Option T) (n : Nat) (fs : List (T × Option T)) (a : Feat),
  getDom quote mini t env (n + 1) (some (cs "minidom")) a = .ok mini ∧
  getDom quote mini t env (n + 1) (some (cs "4DOM")) a = .error (err "ModuleNotFoundError" "No module named 'xml.dom.DOMImplementation'") ∧
  (∀ m, m ≠ [] → m ≠ cs "minidom" → m ≠ cs "4DOM" → (∀ l f r, t = l ++ (m, f) :: r → (∀ p ∈ l, p.1 ≠ m) → getDom quote mini t env (n + 1) (some m) a = f) ∧
    ((∀ p ∈ t, p.1 ≠ m) → getDom quote mini t env (n + 1) (some m) a = .error (keyErr m))) ∧
  ∀ name, name = none ∨ name = some [] →
    (∀ v, v ≠ [] → env = some v → getDom quote mini t env (n + 2) name a = getDom quote mini t env (n + 1) (some v) (.pairs [])) ∧
    (env = some [] → getDom quote mini t env n name a = .error outOfFuel) ∧
    (env = none →
      (∀ d, First fs t d → getDom quote mini t env (n + 1) name (.pairs fs) = .ok d) ∧
      (∀ l m e r, t = l ++ (m, .error e) :: r → (∀ p ∈ l, ∃ x, p.2 = .ok x ∧ goodEnough x.hasF fs = .ok 0) → getDom quote mini t env (n + 1) name (.pairs fs) = .error e) ∧
      ((∀ p ∈ t, ∃ x, p.2 = .ok x ∧ goodEnough x.hasF fs = .ok 0) →
        ((∀ p ∈ fs, mini.hasF p.1 p.2 = .ok true) → getDom quote mini t env (n + 1) name (.pairs fs) = .ok mini) ∧
        (goodEnough mini.hasF fs = .ok 0 → getDom quote mini t env (n + 1) name (.pairs fs) = .error (err "ImportError" "no suitable DOM implementation found"))) ∧
      (∀ ws, (∀ l, parseFeatures quote ws = .ok l → getDom quote mini t env (n + 1) name (.text ws) = getDom quote mini t env (n + 1) name (.pairs l)) ∧
        ∀ e, parseFeatures quote ws = .error e → getDom quote mini t env (n + 1) name (.text ws) = .error e))
theorem look_at (l : Table) (m : T) (f : Except E Impl) (r : Table) (h : ∀ p ∈ l, p.1 ≠ m) : look m (l ++ (m, f) :: r) = some f := by
  unfold look
  rw [List.find?_append, List.find?_eq_none.2 (fun p hp => by simpa using h p hp)]; simp
theorem tryAll_skip (fs : List (T × Option T)) : ∀ (l r : Table), (∀ p ∈ l, ∃ x, p.2 = .ok x ∧ goodEnough x.hasF fs = .ok 0) → tryAll fs (l ++ r) = tryAll fs r
  | [], _, _ => rfl
  | (n, c) :: l, r, h => by
    obtain ⟨x, h1, h2⟩ := h _ (.head _)
    simp only at h1; subst h1
    simp only [List.cons_append, tryAll, h2]; exact tryAll_skip fs l r fun p hp => h p (.tail _ hp)
theorem getDomLaw_proven : GetDomLaw := by
  intro quote mini t env n fs a
  refine ⟨rfl, rfl, fun m m0 m1 m2 => ?_, fun name hn => ?_⟩
  · have k : (some m).bind (known mini) = none := by simp [known, m1, m2]
    have f : full (some m) = true := by cases m with | nil => exact absurd rfl m0 | cons _ _ => rfl
    constructor
    · intro l g r e h
      unfold getDom; rw [k]; simp only [f, if_true, Option.getD_some]; rw [e, look_at l m g r h]
    · intro h
      unfold getDom; rw [k]; simp only [f, if_true, Option.getD_some]
      have : look m t = none := by unfold look; rw [List.find?_eq_none.2 (fun p hp => by simpa using h p hp)]; rfl
      rw [this]
  · have k : name.bind (known mini) = none := by rcases hn with rfl | rfl <;> rfl
    have f : ¬ full name = true := by rcases hn with rfl | rfl <;> decide
    have base : env = none → ∀ gs, getDom quote mini t env (n + 1) name (.pairs gs) = (match tryAll gs t with | .error e => .error e | .ok (some d) => .ok d | .ok none => tryKnown mini gs [cs "minidom", cs "4DOM"]) := fun he gs => by
      subst he; unfold getDom; rw [k]; simp only [if_neg f]
    have k1 : known mini (cs "minidom") = some (.ok mini) := rfl
    have k2 : known mini (cs "4DOM") = some (.error (err "ModuleNotFoundError" "No module named 'xml.dom.DOMImplementation'")) := rfl
    refine ⟨fun v hv he => ?_, fun he => ?_, fun he => ⟨fun d hd => ?_, fun l m e r ht h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun ws => ⟨fun l hl => ?_, fun e hl => ?_⟩⟩⟩
    · subst he; rw [getDom, k]; simp only [if_neg f]
    · subst he; clear base
      have : ∀ n name a, name = none ∨ name = some [] → getDom quote mini t (some []) n name a = .error outOfFuel := by
        intro n; induction n with
        | zero => intros; rfl
        | succ n ih =>
          intro name a hn
          have k : name.bind (known mini) = none := by rcases hn with rfl | rfl <;> rfl
          have f : ¬ full name = true := by rcases hn with rfl | rfl <;> decide
          unfold getDom; rw [k]; simp only [if_neg f]; exact ih _ _ (.inr rfl)
      exact this n name a hn
    · obtain ⟨l, m, r, ht, h, g⟩ := hd
      rw [base he, ht, tryAll_skip fs l _ h]; simp only [tryAll, (goodLaw_proven d.hasF fs).1.2 g]
    · rw [base he, ht, tryAll_skip fs l _ h]; simp only [tryAll]
    · have := tryAll_skip fs t [] h; rw [List.append_nil] at this
      rw [base he, this]; simp only [tryAll, tryKnown, k1, (goodLaw_proven mini.hasF fs).1.2 h1]
    · have := tryAll_skip fs t [] h; rw [List.append_nil] at this
      rw [base he, this]; simp only [tryAll, tryKnown, k1, k2, h1]
    · subst he; unfold getDom; rw [k]; simp only [if_neg f, hl]
    · subst he; unfold getDom; rw [k]; simp only [if_neg f, hl]
/-- After `registerDOMImplementation(n, f)` the name n has f, every other name what it had, and the names are in the order in which they came first. -/
def RegisterLaw : Prop := ∀ (n : T) (f : Except E Impl) (t : Table),
  look n (register n f t) = some f ∧ (∀ m, m ≠ n → look m (register n f t) = look m t) ∧ (register n f t).map (·.1) = if n ∈ t.map (·.1) then t.map (·.1) else t.map (·.1) ++ [n]
theorem registerLaw_proven : RegisterLaw := by
  intro n f t
  induction t with
  | nil => exact ⟨by simp [register, look], fun m hm => by simp [register, look, Ne.symm hm], by simp [register]⟩
  | cons p r ih =>
    obtain ⟨m, g⟩ := p
    unfold register
    by_cases e : m = n
    · subst e; rw [if_pos rfl]
      exact ⟨by simp [look], fun k hk => by simp [look, Ne.symm hk], by simp⟩
    · rw [if_neg e]
      refine ⟨by have := ih.1; unfold look at this ⊢; simp only [List.find?_cons, e, decide_false]; exact this, fun k hk => ?_, ?_⟩
      · have := ih.2.1 k hk; unfold look at this ⊢
        by_cases e2 : m = k <;> simp only [List.find?_cons, e2, decide_true, decide_false]; exact this
      · simp only [List.map_cons, ih.2.2, List.mem_cons, Ne.symm e, false_or]; split <;> rfl
/-- `getDOMImplementation()` comes to an end. -/
def GetDomEnds : Prop := ∀ (quote : T → T) (mini : Impl) (t : Table) (env : Option T), ∃ n, getDom quote mini t env n none (.pairs []) ≠ .error outOfFuel
theorem getDomEnds_refuted : ¬ GetDomEnds := by
  intro H
  obtain ⟨n, h⟩ := H id ⟨0, fun _ _ => .ok true⟩ [] (some [])
  exact h (((getDomLaw_proven id ⟨0, fun _ _ => .ok true⟩ [] (some []) n [] (.pairs [])).2.2.2 none (.inl rfl)).2.1 rfl)

/-! ### defproperty (minicompat.py:101-109) -/
/-- What stands in a class under a name: a function of the object, or a property with its getter and the name in its message -/
inductive Mem | fn (f : Nat → Except E Nat) | prop (get : Nat → Except E Nat) (name : T)
/-- The attributes of the class `cls` (its bases included), by name -/
abbrev Cls := T → Option Mem
def defproperty (quote : T → T) (cls : T) (k : Cls) (name : T) : Except E Unit × Cls := match k (cs "_get_" ++ name) with
  | some (.fn get) =>
    if (k (cs "_set_" ++ name)).isSome then (.error ⟨"AssertionError", [.s (cs "expected not to find _set_" ++ name)]⟩, k)
    else (.ok (), fun n => if n = name then some (.prop get name) else k n)
  | _ => (.error ⟨"AttributeError", [.s (cs "type object '" ++ cls ++ cs "' has no attribute '_get_" ++ name ++ cs "'")]⟩, k)
/-- `o.name` and `o.name = v` for an attribute that is a property of the class -/
def readProp (k : Cls) (o : Nat) (n : T) : Option (Except E Nat) := match k n with | some (.prop g _) => some (g o) | _ => none
def writeProp (quote : T → T) (k : Cls) (_o _v : Nat) (n : T) : Option (Except E Unit) := match k n with | some (.prop _ m) => some (.error ⟨"NoModificationAllowedErr", [.s (cs "attempt to modify read-only attribute " ++ quote m)]⟩) | _ => none
/-- `defproperty(cls, name, doc)`: without a function _get_<name> AttributeError, with a _set_<name> AssertionError, and the class stays as it is. Else reading the attribute of any object calls _get_<name>, whose exceptions come out; assigning any value raises NoModificationAllowedErr("attempt to modify read-only attribute '<name>'"); and no other name of the class changes. -/
def DefPropLaw : Prop := ∀ (quote : T → T) (cls : T) (k : Cls) (name : T),
  (k (cs "_get_" ++ name) = none → defproperty quote cls k name = (.error ⟨"AttributeError", [.s (cs "type object '" ++ cls ++ cs "' has no attribute '_get_" ++ name ++ cs "'")]⟩, k)) ∧
  ∀ g, k (cs "_get_" ++ name) = some (.fn g) →
    (k (cs "_set_" ++ name) ≠ none → defproperty quote cls k name = (.error ⟨"AssertionError", [.s (cs "expected not to find _set_" ++ name)]⟩, k)) ∧
    (k (cs "_set_" ++ name) = none → ∃ k', defproperty quote cls k name = (.ok (), k') ∧ (∀ o, readProp k' o name = some (g o)) ∧
      (∀ o v, writeProp quote k' o v name = some (.error ⟨"NoModificationAllowedErr", [.s (cs "attempt to modify read-only attribute " ++ quote name)]⟩)) ∧ ∀ n, n ≠ name → k' n = k n)
theorem defPropLaw_proven : DefPropLaw := by
  intro quote cls k name
  refine ⟨fun h => by unfold defproperty; rw [h], fun g h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · unfold defproperty; rw [h]; simp only []; rw [if_pos (by cases hh : k (cs "_set_" ++ name) with | none => exact absurd hh h1 | some _ => rfl)]
  · refine ⟨fun n => if n = name then some (.prop g name) else k n, by unfold defproperty; rw [h]; simp [h1], fun o => by simp [readProp], fun o v => by simp [writeProp], fun n hn => by simp [hn]⟩

/-! ### parse, parseString, _do_pulldom_parse (minidom.py:1993-2018) -/
/-- A call that the three functions make: into expatbuilder, into pulldom (with the keyword arguments), and the three methods of the event stream -/
inductive Ev
  | expat (f : String) (arg : Nat)
  | pull (f : String) (arg : Nat) (kw : List (String × Option Nat))
  | getEvent (s : Nat) | expandNode (s x : Nat) | clear (s : Nat)
  deriving DecidableEq, Repr
/-- What a call gives: an object, a pair, or None -/
inductive Got | obj (n : Nat) | pair (a b : Nat) | none
/-- The world: what each call gives, by the calls before it. The functions give their outcome and the calls they made. -/
abbrev World := List Ev → Ev → Except E Got
def doPulldom (w : World) (f : String) (arg : Nat) (kw : List (String × Option Nat)) : Except E Got × List Ev :=
  match w [] (.pull f arg kw) with
  | .error e => (.error e, [.pull f arg kw])
  | .ok r =>
  let s := match r with | .obj s => s | _ => 0
  match w [.pull f arg kw] (.getEvent s) with
  | .error e => (.error e, [.pull f arg kw, .getEvent s])
  | .ok (.pair _ x) =>
    (match w [.pull f arg kw, .getEvent s] (.expandNode s x) with
    | .error e => (.error e, [.pull f arg kw, .getEvent s, .expandNode s x])
    | .ok _ => match w [.pull f arg kw, .getEvent s, .expandNode s x] (.clear s) with
      | .error e => (.error e, [.pull f arg kw, .getEvent s, .expandNode s x, .clear s])
      | .ok _ => (.ok (.obj x), [.pull f arg kw, .getEvent s, .expandNode s x, .clear s]))
  | .ok _ => (.error (err "TypeError" "cannot unpack non-iterable NoneType object"), [.pull f arg kw, .getEvent s])
def expat (w : World) (f : String) (arg : Nat) : Except E Got × List Ev := (w [] (.expat f arg), [.expat f arg])
def parse (w : World) (file : Nat) (parser bufsize : Option Nat) : Except E Got × List Ev :=
  if parser = none ∧ (bufsize = none ∨ bufsize = some 0) then expat w "parse" file else doPulldom w "parse" file [("parser", parser), ("bufsize", bufsize)]
def parseString (w : World) (string : Nat) (parser : Option Nat) : Except E Got × List Ev :=
  if parser = none then expat w "parseString" string else doPulldom w "parseString" string [("parser", parser)]
/-- The run through pulldom, by the place where it stops: a call that raises is the last one, and its exception comes out. -/
def PullSpec (w : World) (c : Ev) (r : Except E Got × List Ev) : Prop :=
  (∀ e, w [] c = .error e → r = (.error e, [c])) ∧
  ∀ s, w [] c = .ok (.obj s) →
    (∀ e, w [c] (.getEvent s) = .error e → r = (.error e, [c, .getEvent s])) ∧
    (w [c] (.getEvent s) = .ok .none → r = (.error (err "TypeError" "cannot unpack non-iterable NoneType object"), [c, .getEvent s])) ∧
    ∀ t x, w [c] (.getEvent s) = .ok (.pair t x) →
      (∀ e, w [c, .getEvent s] (.expandNode s x) = .error e → r = (.error e, [c, .getEvent s, .expandNode s x])) ∧
      ∀ g, w [c, .getEvent s] (.expandNode s x) = .ok g →
        (∀ e, w [c, .getEvent s, .expandNode s x] (.clear s) = .error e → r = (.error e, [c, .getEvent s, .expandNode s x, .clear s])) ∧
        ∀ g, w [c, .getEvent s, .expandNode s x] (.clear s) = .ok g → r = (.ok (.obj x), [c, .getEvent s, .expandNode s x, .clear s])
/-- `parse(file, parser, bufsize)` without a parser and with bufsize None or 0, and `parseString(s)` without a parser, make one call, expatbuilder.parse(file) or parseString(s), and give what it gives. Else pulldom.parse(file, parser=parser, bufsize=bufsize) or pulldom.parseString(s, parser=parser) gives the events; then come getEvent, whose node is the result, expandNode of that node, and clear, in this order. -/
def ParseLaw : Prop := ∀ (w : World) (x : Nat) (parser bufsize : Option Nat),
  (parser = none → (bufsize = none ∨ bufsize = some 0) → parse w x parser bufsize = (w [] (.expat "parse" x), [.expat "parse" x])) ∧
  (parser ≠ none ∨ (∃ b, bufsize = some b ∧ b ≠ 0) → PullSpec w (.pull "parse" x [("parser", parser), ("bufsize", bufsize)]) (parse w x parser bufsize)) ∧
  (parser = none → parseString w x parser = (w [] (.expat "parseString" x), [.expat "parseString" x])) ∧
  (parser ≠ none → PullSpec w (.pull "parseString" x [("parser", parser)]) (parseString w x parser))
theorem pull_spec (w : World) (f : String) (x : Nat) (kw : List (String × Option Nat)) : PullSpec w (.pull f x kw) (doPulldom w f x kw) := by
  unfold PullSpec doPulldom
  refine ⟨fun e h => by rw [h], fun s h => ⟨fun e h1 => ?_, fun h1 => ?_, fun t y h1 => ⟨fun e h2 => ?_, fun g h2 => ⟨fun e h3 => ?_, fun g h3 => ?_⟩⟩⟩⟩ <;> simp only [*]
theorem parseLaw_proven : ParseLaw := by
  intro w x parser bufsize
  refine ⟨fun h1 h2 => by unfold parse; rw [if_pos ⟨h1, h2⟩]; rfl, fun h => ?_, fun h => by unfold parseString; rw [if_pos h]; rfl, fun h => by unfold parseString; rw [if_neg h]; exact pull_spec ..⟩
  unfold parse; rw [if_neg]
  · exact pull_spec ..
  · rintro ⟨h1, h2⟩
    rcases h with h | ⟨b, h, h0⟩
    · exact h h1
    · rcases h2 with h2 | h2 <;> rw [h] at h2
      · cases h2
      · exact h0 (Option.some.inj h2)
end PyLean.TextLibs.Dom.Reg
