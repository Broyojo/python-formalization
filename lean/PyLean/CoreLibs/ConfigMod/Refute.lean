import PyLean.CoreLibs.ConfigMod.SetRows

/-! What does not hold: six laws with a parser that breaks each. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

/-- An outside with nothing in it but one file to write to; `optionxform` is that of the class. -/
def W0 : World PStr Empty Unit Unit where
  repr u := nomatch u
  str u := nomatch u
  fmt2 u := nomatch u
  dec u := nomatch u
  truth u := nomatch u
  typeName u := nomatch u
  typeText u := nomatch u
  contains u := nomatch u
  join u := nomatch u
  xform o s := match o with
    | .str t => (.ok (lower t), s.ext)
    | _ => (.error (.py (.named "AttributeError" "lower")), s.ext)
  line _ s := (.ok none, s.ext)
  fileName _ s := (.ok (.str []), s.ext)
  write _ t s := (.ok (), s.ext ++ t)
  open_ _ _ s := (.ok (), s.ext)
  exit _ s := (.ok (), s.ext)
  textEncoding o s := (.ok o, s.ext)
  fspath u := nomatch u
  isBytes u := nomatch u
  isPath u := nomatch u
  iter _ s := (.ok (), s.ext)
  items _ s := (.ok (), s.ext)
  next _ s := (.ok none, s.ext)
  nextPair _ s := (.ok none, s.ext)
  beforeGet _ _ v _ s := (.ok v, s.ext)
  beforeSet _ _ v s := (.ok v, s.ext)
  beforeRead _ _ v s := (.ok v, s.ext)
  beforeWrite _ _ v s := (.ok v, s.ext)
  className := "ConfigParser"
  call _ o s := (.ok o, s.ext)
  int o s := (.ok o, s.ext)
  float o s := (.ok o, s.ext)
  classAttr _ := none
  dir s := (.ok [], s.ext)
  callable _ s := (.ok true, s.ext)
  isPy _ _ := false
  fuel_isPy _ := rfl
theorem pure0 : Pure W0 lower := fun _ _ => rfl
def sec0 : PStr := cs "s"
def st0 (i : Interp) (d : Dict Empty) : St PStr Empty := { sections := [(.str sec0, d)], interp := i, ext := [] }

/-- A value that `ConfigParser.set` takes for an option of a parser without any other option has no syntax error in `get`. -/
def AcceptedReadable : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (f : PStr → PStr), Pure W f → ∀ (a : Args U) (n : Nat) (sec o v : PStr) (s s1 s2 : St ω U) (e : Err U),
  s.interp = .basic → s.sections = [(.str sec, [])] → s.defaults = [] → cpSet W a.conf (.str sec) (.str o) (.str v) s = (.ok (), s1) →
  get W a.conf n (.str sec) (.str o) false .none none s1 = (.error (.cfg e), s2) → e.cls ≠ .syntax
def out1 := get W0 ({} : Args Empty).conf 1 (.str sec0) (.str (cs "o")) false .none none (st0 .basic [(cs "o", .str (cs "%(a)%%s"))])
theorem acceptedReadable_refuted : ¬ AcceptedReadable := by
  intro h
  have := h PStr Empty Unit Unit W0 lower pure0 {} 1 sec0 (cs "o") (cs "%(a)%%s") (st0 .basic []) (st0 .basic [(cs "o", .str (cs "%(a)%%s"))]) out1.2
    { cls := .syntax, message := .str (cs "bad interpolation variable reference '%(a)%%s'"), args := [.str (cs "o"), .str sec0, .str (cs "bad interpolation variable reference '%(a)%%s'")],
      attrs := [("option", .str (cs "o")), ("section", .str sec0)] } rfl rfl rfl (by decide +kernel) (by decide +kernel)
  exact this rfl

/-- `get` with BasicInterpolation, for a parser whose values are str or None, does not end in a TypeError. -/
def NoTypeError : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (f : PStr → PStr), Pure W f → ∀ (a : Args U) (n : Nat) (sec o : PStr) (s s1 : St ω U) (m : String),
  a.allowNoValue = true → s.interp = .basic → (∀ p ∈ s.sections, ∀ q ∈ p.2, q.2 = .none ∨ ∃ t, q.2 = .str t) → s.defaults = [] →
  get W a.conf n (.str sec) (.str o) false .none none s ≠ (.error (.py (.typeError m)), s1)
theorem noTypeError_refuted : ¬ NoTypeError := by
  intro h
  refine h PStr Empty Unit Unit W0 lower pure0 { allowNoValue := true } 1 sec0 (cs "y") (st0 .basic [(cs "x", .none), (cs "y", .str (cs "%(x)s"))]) (st0 .basic [(cs "x", .none), (cs "y", .str (cs "%(x)s"))])
    "argument of type 'NoneType' is not a container or iterable" rfl rfl ?_ rfl (by decide +kernel)
  intro p hp q hq
  simp [st0] at hp; subst hp; simp at hq
  rcases hq with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- With ExtendedInterpolation, `vars` has the last word for a name in a value too, as with BasicInterpolation: the two give the same for `x = REF(y)`, `y = REF(z)`. -/
def VarsReach : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (f : PStr → PStr), Pure W f → ∀ (a : Args U) (n : Nat) (sec : PStr) (vars : Obj U) (s : St ω U) (r : Obj U),
  s.interp = .extended → s.sections = [(.str sec, [(cs "x", .str (cs "${y}")), (cs "y", .str (cs "${z}"))])] → s.defaults = [] →
  get W a.conf n (.str sec) (.str (cs "x")) false vars none { s with interp := .basic, sections := [(.str sec, [(cs "x", .str (cs "%(y)s")), (cs "y", .str (cs "%(z)s"))])] } =
    (.ok r, { s with interp := .basic, sections := [(.str sec, [(cs "x", .str (cs "%(y)s")), (cs "y", .str (cs "%(z)s"))])] }) →
  get W a.conf n (.str sec) (.str (cs "x")) false vars none s = (.ok r, s)
/-- The same outside with a dict `{'z': '1'}`: an iterator counts in `ext` how far it is. -/
def W1 : World PStr Unit Unit Unit where
  repr _ s := (.ok [], s.ext)
  str _ s := (.ok [], s.ext)
  fmt2 _ s := (.ok [], s.ext)
  dec _ s := (.ok [], s.ext)
  truth _ s := (.ok true, s.ext)
  typeName _ := "dict"
  typeText _ := "<class 'dict'>"
  contains _ _ s := (.ok false, s.ext)
  join _ := none
  xform o s := match o with
    | .str t => (.ok (lower t), s.ext)
    | _ => (.error (.py (.named "AttributeError" "lower")), s.ext)
  line _ s := (.ok none, s.ext)
  fileName _ s := (.ok (.str []), s.ext)
  write _ t s := (.ok (), s.ext ++ t)
  open_ _ _ s := (.ok (), s.ext)
  exit _ s := (.ok (), s.ext)
  textEncoding o s := (.ok o, s.ext)
  fspath _ s := (.ok .none, s.ext)
  isBytes _ := false
  isPath _ := false
  iter _ s := (.ok (), [])
  items _ s := (.ok (), [])
  next _ s := (.ok none, s.ext)
  nextPair _ s := if s.ext = [] then (.ok (some (.str (cs "z"), .str (cs "1"))), [1]) else (.ok none, [])
  beforeGet _ _ v _ s := (.ok v, s.ext)
  beforeSet _ _ v s := (.ok v, s.ext)
  beforeRead _ _ v s := (.ok v, s.ext)
  beforeWrite _ _ v s := (.ok v, s.ext)
  className := "ConfigParser"
  call _ o s := (.ok o, s.ext)
  int o s := (.ok o, s.ext)
  float o s := (.ok o, s.ext)
  classAttr _ := none
  dir s := (.ok [], s.ext)
  callable _ s := (.ok true, s.ext)
  isPy _ _ := false
  fuel_isPy _ := rfl
theorem varsReach_refuted : ¬ VarsReach := by
  intro h
  have := h PStr Unit Unit Unit W1 lower (fun _ _ => rfl) {} 2 sec0 (.other ()) { sections := [(.str sec0, [(cs "x", .str (cs "${y}")), (cs "y", .str (cs "${z}"))])], interp := .extended, ext := [] }
    (.str (cs "1")) rfl rfl rfl (by decide +kernel)
  revert this; decide +kernel

/-- `items` gives each option the value that `get` gives. -/
def ItemsAsGet : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (f : PStr → PStr), Pure W f → (∀ o, f (f o) = f o) → ∀ (a : Args U) (n : Nat) (sec o : PStr) (s s1 : St ω U) (l : Dict U) (v : Obj U),
  items W a.conf n (some (.str sec)) false .none s = (.ok (.list l), s1) → (o, v) ∈ l → f o = o → get W a.conf n (.str sec) (.str o) false .none none s = (.ok v, s1)
/-- `optionxform` replaced by one that gives the name itself, as the docs show. -/
def W2 : World PStr Empty Unit Unit := { W0 with xform := fun o s => match o with | .str t => (.ok t, s.ext) | _ => (.error (.py (.named "AttributeError" "lower")), s.ext) }
theorem itemsAsGet_refuted : ¬ ItemsAsGet := by
  intro h
  have := h PStr Empty Unit Unit W2 id (fun _ _ => rfl) (fun _ => rfl) { allowNoValue := true } 2 sec0 (cs "x") (st0 .basic [(cs "x", .none)]) (st0 .basic [(cs "x", .none)]) [(cs "x", .str [])] (.str [])
    (by decide +kernel) (by simp) rfl
  revert this; decide +kernel
/-- Reading another text leaves the values that a parser has. -/
def ReadLeaves : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (a : Args U) (s s1 : St ω U), s.interp ≠ .user →
  readString W a.conf [] (.str (cs "<string>")) s = (.ok (), s1) → s1.sections = s.sections
theorem readLeaves_refuted : ¬ ReadLeaves := by
  intro h
  have := h PStr Empty Unit Unit W0 {} (st0 .plain [(cs "k", .list [cs "a", cs "b"])]) (st0 .plain [(cs "k", .str (cs "a\nb"))]) (by decide) (by decide +kernel)
  revert this; decide +kernel

/-- A parser with one section and one option whose name and value are str: what `write` writes without an exception is read back by a parser with the same
arguments as the same section, option and value. -/
def WriteReadBack : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (a : Args U) (fp : F) (space : Bool) (out : St ω U → PStr) (sec o v : PStr) (s s1 : St ω U),
  s.interp = .basic → s.sections = [(.str sec, [(o, .str v)])] → s.defaults = [] →
  (∀ t s, run (W.write fp t) s = (.ok (), { s with ext := (run (W.write fp t) s).2.ext }) ∧ out (run (W.write fp t) s).2 = out s ++ t) → out s = [] →
  write W a.conf fp space s = (.ok (), s1) → ∀ s0 : St ω U, s0.sections = [] → s0.defaults = [] → s0.interp = .basic →
  ∃ s2, readString W a.conf (out s1) (.str (cs "<string>")) s0 = (.ok (), s2) ∧ s2.sections = [(.str sec, [(o, .str v)])]
def out3 := write W0 ({} : Args Empty).conf () true (st0 .basic [(cs "#k", .str (cs "1"))])
def back3 := readString W0 ({} : Args Empty).conf (cs "[s]\n#k = 1\n\n") (.str (cs "<string>")) { interp := .basic, ext := [] }
theorem writeReadBack_refuted : ¬ WriteReadBack := by
  intro h
  obtain ⟨s2, h1, h2⟩ := h PStr Empty Unit Unit W0 {} () true (fun s => s.ext) sec0 (cs "#k") (cs "1") (st0 .basic [(cs "#k", .str (cs "1"))])
    { st0 .basic [(cs "#k", .str (cs "1"))] with ext := cs "[s]\n#k = 1\n\n" } rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) rfl (by decide +kernel) { interp := .basic, ext := [] } rfl rfl rfl
  have e : back3.2 = s2 := congrArg Prod.snd h1
  rw [← e] at h2
  revert h2; decide +kernel
end PyLean.CoreLibs.ConfigMod
