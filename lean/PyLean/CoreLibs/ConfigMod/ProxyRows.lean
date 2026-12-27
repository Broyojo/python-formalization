import PyLean.CoreLibs.ConfigMod.AccessRows

/-! `ConverterMapping`, `SectionProxy`, `__init__` and the writer. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-! ### `ConverterMapping` -/

/-- Of the names of `dir(parser)` those that are `get`, one more character at least, and callable: the converter has the value None. -/
def FoundAre : List PStr → List (PStr × Obj U) → St ω U → Out (Exc U) (St ω U) β → (List (PStr × Obj U) → St ω U → Prop) → Prop
  | [], d, s, _, k => k d s
  | g :: gs, d, s, R, k => match getterMatch g with
    | none => FoundAre gs d s R k
    | some name => Then (run (W.callable g) s) R fun b s => FoundAre gs (if b then put name .none d else d) s R k
theorem found_iff : ∀ (gs : List PStr) (d : List (PStr × Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (PStr × Obj U) → St ω U → Prop),
    FoundAre W gs d s R k ↔ Then (findGetters W gs d s) R k
  | [], _, _, _, _ => by unfold FoundAre findGetters; steps
  | g :: gs, d, s, R, k => by
    unfold FoundAre findGetters
    cases getterMatch g with
    | none => exact found_iff gs d s R k
    | some name =>
      dsimp only; steps
      refine then_congr fun b s => ?_
      cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> exact found_iff gs _ s R k
def ConvInitIs (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  Then (run W.dir s) R fun names s => FoundAre W names [] s R fun d s => k { s with convs := d }
theorem convInit_iff (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : ConvInitIs W s R k ↔ Then (convInit W s) R fun _ s => k s := by
  unfold ConvInitIs convInit; steps; simp only [found_iff]
theorem convGet_eq (key : Obj U) (s : St ω U) : convGet key s = match (match key with | .str k => s.convs.lookup k | _ => none) with
    | some v => (.ok v, s)
    | none => (.error (.key key), s) := by
  symm; rw [← then_last]; unfold convGet
  cases key with
  | str k => dsimp only; steps; cases s.convs.lookup k <;> dsimp only <;> steps
  | _ => dsimp only; steps
/-- Each proxy of the parser is changed by `f`: that of the default section and those of the sections. -/
def EachIs (f : Proxy U → Proxy U) : List (Obj U) → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | key :: ks, s, R, k => GetItemIs C key s R fun p s => EachIs f ks { s with proxies := put key (f p) s.proxies } R k
theorem each_iff (f : Proxy U → Proxy U) : ∀ (l : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop),
    EachIs C f l s R k ↔ Then (eachProxy C f l s) R fun _ s => k s
  | [], _, _, _ => by unfold EachIs eachProxy; steps
  | key :: ks, s, R, k => by
    unfold EachIs eachProxy setProxy; steps; rw [getItem_iff]
    exact then_congr fun p s => each_iff f ks _ R k
/-- `converters[key] = value`: a key that is no str, or the empty one, is a ValueError; else the parser and every proxy get an attribute `get` + key, for the
same function, over one that is there. -/
def ConvSetIs (key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop := match key with
  | .str [] => R = (.error (excOf "ValueError" "Incompatible key: cannot use \"\" as a name"), s)
  | .str (c :: n) => EachIs C (fun p => { p with getters := put (cs "get" ++ c :: n) (.getter value) p.getters }) (C.dflt :: s.sections.map (·.1))
      { s with convs := put (c :: n) value s.convs, attrs := put (cs "get" ++ c :: n) (.getter value) s.attrs } R k
  | o => Then (strM W o s) R fun t s => R = (.error (excOf "ValueError" (ofStr (cs "Incompatible key: " ++ t ++ cs (" (type: " ++ typeText W o ++ ")")))), s)
theorem convSet_iff (key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    ConvSetIs W C key value s R k ↔ Then (convSet W C key value s) R fun _ s => k s := by
  unfold ConvSetIs convSet iterKeys
  cases key with
  | str n =>
    cases n with
    | nil => dsimp only; steps; simp only [ite_true]
    | cons c n => dsimp only; steps; simp only [reduceCtorEq, ite_false]; exact each_iff C _ _ _ R k
  | _ => dsimp only; steps
/-- `del converters[key]`: a KeyError for a key that is not there, also for None and the empty str; else the attribute goes from the parser and every proxy. -/
def ConvDelIs (key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop := match key with
  | .str (c :: n) => if (s.convs.lookup (c :: n)).isSome then
      EachIs C (fun p => { p with getters := del (cs "get" ++ c :: n) p.getters }) (C.dflt :: s.sections.map (·.1))
        { s with convs := del (c :: n) s.convs, attrs := del (cs "get" ++ c :: n) s.attrs } R k
    else R = (.error (.key key), s)
  | _ => R = (.error (.key key), s)
theorem convDel_iff (key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : ConvDelIs C key s R k ↔ Then (convDel C key s) R fun _ s => k s := by
  unfold ConvDelIs convDel iterKeys
  cases key with
  | str n =>
    cases n with
    | nil => dsimp only; steps
    | cons c n => dsimp only; steps; exact then_if (fun _ => each_iff C _ _ _ R k) fun _ => Iff.rfl
  | _ => dsimp only; steps

/-! ### `SectionProxy` -/

/-- `proxy[key]`: `has_option`, then `get` of the parser with no other argument. -/
def ProxyGetIs (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (name key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop :=
  HasOptionIs W C name key s R fun b s => if b then R = get name key false .none none s else R = (.error (.key key), s)
theorem proxyGet_iff (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (name key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) :
    ProxyGetIs W C get name key s R ↔ R = proxyGetItem W C get name key s := by
  unfold ProxyGetIs proxyGetItem; refine Iff.trans ?_ (then_last ..); rw [then_bind, hasOption_iff]
  refine then_congr fun b s => ?_
  cases b
  · simp only [ite_false, Bool.false_eq_true, not_false_eq_true, ite_true]; exact (then_key ..).symm
  · simp only [ite_true, not_true, ite_false]; exact (then_last ..).symm
/-- `proxy[key] = value`: the types of the key and the value, then `set` of the parser. -/
def ProxySetIs (set : Obj U → Obj U → Obj U → M ω U Unit) (name key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  TypesIs W C (.str []) key value s R fun s => R = set name key value s
theorem proxySet_iff (set : Obj U → Obj U → Obj U → M ω U Unit) (name key value : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    ProxySetIs W C set name key value s R ↔ R = proxySetItem W C set name key value s := by
  unfold ProxySetIs proxySetItem; refine Iff.trans ?_ (then_last ..); rw [then_bind, types_iff]
  exact then_congr fun _ s => (then_last ..).symm
/-- `del proxy[key]`: a KeyError if there is no such option, and also if it stands in the defaults alone. -/
def ProxyDelIs (name key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  HasOptionIs W C name key s R fun b s => if b then RemoveOptionIs W C name key s R fun b s => R = (if b then (.ok (), s) else (.error (.key key), s)) else R = (.error (.key key), s)
theorem proxyDel_iff (name key : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : ProxyDelIs W C name key s R ↔ R = proxyDelItem W C name key s := by
  unfold ProxyDelIs proxyDelItem; refine Iff.trans ?_ (then_last ..); rw [hasOption_iff]; steps
  refine then_congr fun b s => then_if (fun _ => ?_) fun _ => Iff.rfl
  rw [removeOption_iff]
  refine then_congr fun b s => ?_
  cases b <;> simp
/-- The names of the options of a proxy: `options` of its section, or those of the defaults. -/
def ProxyNamesAre (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : Prop :=
  if name = C.dflt then k (s.defaults.map (·.1)) s else OptionsAre W name s R k
theorem proxyIter_iff (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (List PStr)) : (ProxyNamesAre W C name s R fun l s => R = (.ok l, s)) ↔ R = proxyIter W C name s := by
  unfold ProxyNamesAre proxyIter proxyOptions; refine Iff.trans ?_ (then_last ..); steps; rw [options_iff]
  by_cases h : name = C.dflt
  · simp only [h, ite_true, ne_eq, not_true, ite_false]; exact Iff.rfl
  · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; exact Iff.rfl
theorem proxyLen_iff (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Nat) : (ProxyNamesAre W C name s R fun l s => R = (.ok l.length, s)) ↔ R = proxyLen W C name s := by
  unfold ProxyNamesAre proxyLen proxyOptions; refine Iff.trans ?_ (then_last ..); steps; rw [options_iff]
  by_cases h : name = C.dflt
  · simp only [h, ite_true, ne_eq, not_true, ite_false]; exact Iff.rfl
  · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; exact Iff.rfl
/-- `_options` itself. -/
theorem proxyOptions_iff (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Opts) :
    (if name = C.dflt then R = (.ok .defaults, s) else OptionsAre W name s R fun l s => R = (.ok (.list l), s)) ↔ R = proxyOptions W C name s := by
  unfold proxyOptions; refine Iff.trans ?_ (then_last ..); steps; rw [options_iff]
  by_cases h : name = C.dflt
  · simp only [h, ite_true, ne_eq, not_true, ite_false]
  · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]

/-! ### `__init__` -/

/-- The converters given to `__init__`, one by one. -/
def ConvsAre : List (Obj U × Obj U) → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | (key, v) :: l, s, R, k => ConvSetIs W C key v s R fun s => ConvsAre l s R k
theorem convs_iff : ∀ (l : List (Obj U × Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop), ConvsAre W C l s R k ↔ Then (convUpdate W C l s) R fun _ s => k s
  | [], _, _, _ => by unfold ConvsAre convUpdate; steps
  | (key, v) :: l, s, R, k => by
    unfold ConvsAre convUpdate; steps; rw [convSet_iff]
    exact then_congr fun _ s => convs_iff l s R k
/-- The interpolation of a new parser: that of the class if none is given, the dummy one for None. -/
def InterpArg.pick (dfltInterp : Interp) : InterpArg U → Option Interp
  | .unset => some dfltInterp | .none => some .plain | .inst i => some i | .other _ => Option.none
/-- A new parser: everything empty; the getters of the class; the proxy of the default section; an `interpolation` that is no Interpolation is a TypeError with
its type; the converters; then the defaults, if they are true, read by a parser that has no `_allow_unnamed_section` yet. -/
def InitIs (dfltInterp : Interp) (readDefaults : Conf U → Obj U → M ω U Unit) (a : Args U) (s : St ω U) (R : Out (Exc U) (St ω U) (Conf U)) : Prop :=
  ConvInitIs W { s with sections := [], defaults := [], proxies := [], convs := [], attrs := [] } R fun s => ProxyIs W a.dflt s R fun p s =>
    match a.interp.pick dfltInterp with
    | none => R = (.error (excOf "TypeError" ("interpolation= must be None or an instance of Interpolation; got an object of type " ++
        (match a.interp with | .other o => typeText W o | _ => ""))), { s with proxies := put a.dflt p s.proxies })
    | some i => ConvsAre W a.conf (a.converters.getD []) { s with proxies := put a.dflt p s.proxies, interp := i } R fun s =>
      Then (truth W a.defaults s) R fun b s => if b then Then (readDefaults { a.conf with ready := false } a.defaults s) R fun _ s => R = (.ok a.conf, s) else R = (.ok a.conf, s)
theorem init_iff (dfltInterp : Interp) (readDefaults : Conf U → Obj U → M ω U Unit) (a : Args U) (s : St ω U) (R : Out (Exc U) (St ω U) (Conf U)) :
    InitIs W dfltInterp readDefaults a s R ↔ R = init W dfltInterp readDefaults a s := by
  unfold InitIs init setProxy; refine Iff.trans ?_ (then_last ..); steps
  simp only [convInit_iff, proxy_iff, convs_iff]
  refine then_congr fun _ s => then_congr fun p s => ?_
  cases a.interp <;> simp only [InterpArg.pick] <;> steps <;> (cases a.converters <;> simp only [Option.getD_some, Option.getD_none] <;> unfold convUpdate <;> steps <;> exact Iff.rfl)

/-! ### Writing -/

/-- `_validate_key_contents`: a key that begins as a header does, then one with a delimiter in it; the first of the delimiters in their order. -/
def KeyIs (key : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  if (C.sect key).isSome then R = (.error (.cfg (invalidWriteError (.str (cs "Cannot write key " ++ key ++ cs "; begins with section pattern")))), s)
  else match C.delims.find? (isIn · key) with
    | some d => R = (.error (.cfg (invalidWriteError (.str (cs "Cannot write key " ++ key ++ cs "; contains delimiter " ++ d)))), s)
    | none => k s
theorem key_iff (key : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : KeyIs C key s R k ↔ Then (validateKey C key s) R fun _ s => k s := by
  unfold KeyIs validateKey; steps
  refine then_if (fun _ => Iff.rfl) fun _ => ?_
  cases C.delims.find? (isIn · key) <;> dsimp only <;> steps
theorem isIn_iff (d : PStr) : ∀ s, isIn d s = true ↔ ∃ a b, s = a ++ d ++ b
  | [] => by
    unfold isIn
    constructor
    · intro h; exact ⟨[], [], by simpa using h⟩
    · rintro ⟨a, b, h⟩; simp at h; simp [h]
  | c :: s => by
    unfold isIn; rw [Bool.or_eq_true, isIn_iff d s, List.isPrefixOf_iff_prefix]
    constructor
    · rintro (⟨t, h⟩ | ⟨a, b, h⟩)
      · exact ⟨[], t, by simpa using h.symm⟩
      · exact ⟨c :: a, b, by simp [h]⟩
    · rintro ⟨_ | ⟨x, a⟩, b, h⟩
      · left; exact ⟨b, by simpa using h.symm⟩
      · right; simp only [List.cons_append, List.cons.injEq] at h; exact ⟨a, b, h.2⟩
/-- One option: the key is checked, the value goes through `before_write`; None is written without a delimiter if `allow_no_value` is true, else as `None`;
any other value is its `str()`, each newline with a tab after it. The line is one write. -/
def WriteOptionsIs (fp : F) (sec : Obj U) (delim : PStr) : Dict U → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | (key, value) :: rest, s, R, k => KeyIs C key s R fun s => Then (beforeWrite W sec (.str key) value s) R fun v s =>
    let k1 : PStr → St ω U → Prop := fun t s => Then (run (W.write fp (key ++ t ++ [10])) s) R fun _ s => WriteOptionsIs fp sec delim rest s R k
    if v = .none ∧ C.allowNoValue then k1 [] s else Then (strM W v s) R fun t s => k1 (delim ++ indented t) s
theorem writeOptions_iff (fp : F) (sec : Obj U) (delim : PStr) : ∀ (d : Dict U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop),
    WriteOptionsIs W C fp sec delim d s R k ↔ Then (writeOptions W C fp sec delim d s) R fun _ s => k s
  | [], _, _, _ => by unfold WriteOptionsIs writeOptions; steps
  | (key, value) :: rest, s, R, k => by
    unfold WriteOptionsIs writeOptions; steps; rw [key_iff]
    refine then_congr fun _ s => then_congr fun v s => ?_
    by_cases h : v = .none ∧ C.allowNoValue = true
    · rw [if_pos h, if_neg (by rw [h.1, h.2]; simp)]; exact then_congr fun _ s => writeOptions_iff fp sec delim rest s R k
    · rw [if_neg h, if_pos (by by_cases g : v = .none <;> simp_all)]
      exact then_congr fun t s => then_congr fun _ s => writeOptions_iff fp sec delim rest s R k
/-- `_write_section`: the header unless it is the unnamed section, the options, and an empty line. -/
def WriteSectionIs (fp : F) (sec : Obj U) (items : Dict U) (delim : PStr) (unnamed : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let k1 : St ω U → Prop := fun s => WriteOptionsIs W C fp sec delim items s R fun s => Then (run (W.write fp [10]) s) R fun _ s => k s
  if unnamed then k1 s else Then (strM W sec s) R fun t s => Then (run (W.write fp (cs "[" ++ t ++ cs "]\n")) s) R fun _ s => k1 s
theorem writeSection_iff (fp : F) (sec : Obj U) (items : Dict U) (delim : PStr) (unnamed : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    WriteSectionIs W C fp sec items delim unnamed s R k ↔ Then (writeSection W C fp sec items delim unnamed s) R fun _ s => k s := by
  unfold WriteSectionIs writeSection; steps; simp only [writeOptions_iff]
  cases unnamed <;> simp only [Bool.false_eq_true, ite_true, ite_false, not_true, not_false_eq_true]
def WriteSectionsIs (fp : F) (delim : PStr) : List (Obj U × Dict U) → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | (n, d) :: rest, s, R, k => if n = .unnamed then WriteSectionsIs fp delim rest s R k else WriteSectionIs W C fp n d delim false s R fun s => WriteSectionsIs fp delim rest s R k
theorem writeSections_iff (fp : F) (delim : PStr) : ∀ (l : List (Obj U × Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop),
    WriteSectionsIs W C fp delim l s R k ↔ Then (writeSections W C fp delim l s) R fun _ s => k s
  | [], _, _, _ => by unfold WriteSectionsIs writeSections; steps
  | (n, d) :: rest, s, R, k => by
    unfold WriteSectionsIs writeSections; steps; rw [writeSection_iff]
    exact then_if (fun _ => writeSections_iff fp delim rest s R k) fun _ => then_congr fun _ s => writeSections_iff fp delim rest s R k
/-- `write`: the defaults if there are any, the unnamed section if it has options, without a header, then the other sections in their order; the first delimiter,
with a space at both sides or without. -/
def WriteIs (fp : F) (space : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop := match C.delims with
  | [] => R = (.error (excOf "IndexError" "tuple index out of range"), s)
  | d :: _ =>
    let d := if space then cs " " ++ d ++ cs " " else d
    let k2 : St ω U → Prop := fun s' => WriteSectionsIs W C fp d s.sections s' R fun s => R = (.ok (), s)
    let k1 : St ω U → Prop := fun s' => match s.sections.lookup .unnamed with
      | some (p :: ps) => WriteSectionIs W C fp .unnamed (p :: ps) d true s' R k2
      | _ => k2 s'
    if s.defaults = [] then k1 s else WriteSectionIs W C fp C.dflt s.defaults d false s R k1
theorem write_iff (fp : F) (space : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : WriteIs W C fp space s R ↔ R = write W C fp space s := by
  unfold WriteIs write; refine Iff.trans ?_ (then_last ..)
  rcases C.delims with _ | ⟨d, ds⟩
  · dsimp only; steps
  · dsimp only; steps
    simp only [writeSection_iff, writeSections_iff]
    generalize (if space = true then cs " " ++ d ++ cs " " else d) = d
    have hm : ∀ (o : Option (Dict U)) (s' : St ω U), (match o with
        | some (p :: ps) => Then (writeSection W C fp .unnamed (p :: ps) d true s') R fun _ s' => Then (writeSections W C fp d s.sections s') R fun _ s => R = (.ok (), s)
        | _ => Then (writeSections W C fp d s.sections s') R fun _ s => R = (.ok (), s)) ↔
        Then ((match o with
          | some (p :: ps) => writeSection W C fp .unnamed (p :: ps) d true
          | _ => return () : M ω U Unit) s') R fun _ s' => Then (writeSections W C fp d s.sections s') R fun a s => R = (.ok a, s) := by
      intro o s'
      rcases o with _ | (_ | ⟨p, ps⟩)
      · exact (then_pure () s' R fun _ s' => Then (writeSections W C fp d s.sections s') R fun a s => R = (.ok a, s)).symm
      · exact (then_pure () s' R fun _ s' => Then (writeSections W C fp d s.sections s') R fun a s => R = (.ok a, s)).symm
      · exact Iff.rfl
    by_cases h : s.defaults = []
    · simp only [h, ite_true, ne_eq, not_true, ite_false]
      exact hm _ _
    · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]
      refine then_congr fun _ s' => ?_
      exact hm _ _
end
end PyLean.CoreLibs.ConfigMod
