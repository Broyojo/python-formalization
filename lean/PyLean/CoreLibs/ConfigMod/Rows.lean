import PyLean.CoreLibs.ConfigMod.InterpRows

/-! The statements of the registry about single functions. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-- The statement holds of the outcome of `m` and of no other, from every state. -/
def Exact {ω U α : Type} (P : St ω U → Out (Exc U) (St ω U) α → Prop) (m : M ω U α) : Prop := ∀ s R, P s R ↔ R = m s
theorem exact_of {ω U α : Type} {P : St ω U → Out (Exc U) (St ω U) α → (α → St ω U → Prop) → Prop} {m : M ω U α}
    (h : ∀ s R k, P s R k ↔ Then (m s) R k) : Exact (fun s R => P s R fun a s => R = (.ok a, s)) m := fun s R => (h ..).trans (then_last ..)
theorem exact_unit {ω U : Type} {P : St ω U → Out (Exc U) (St ω U) Unit → (St ω U → Prop) → Prop} {m : M ω U Unit}
    (h : ∀ s R k, P s R k ↔ Then (m s) R fun _ s => k s) : Exact (fun s R => P s R fun s => R = (.ok (), s)) m := fun s R => (h ..).trans (then_last ..)

section
variable {ω U F I J : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

theorem isSome_mem {K A : Type} [BEq K] [LawfulBEq K] (k : K) : ∀ l : List (K × A), (l.lookup k).isSome = true ↔ k ∈ l.map (·.1)
  | [] => by simp
  | (a, b) :: l => by
    rw [List.lookup_cons, List.map_cons, List.mem_cons, ← isSome_mem k l]
    by_cases h : k = a
    · simp [h]
    · have e : (k == a) = false := by simpa using h
      rw [e]; simp only [h, false_or]
theorem put_keys {K A : Type} [DecidableEq K] (k : K) (v : A) : ∀ l : List (K × A), (put k v l).map (·.1) = if k ∈ l.map (·.1) then l.map (·.1) else l.map (·.1) ++ [k]
  | [] => by simp [put]
  | (a, b) :: l => by
    unfold put
    by_cases h : a = k
    · simp [h]
    · have := put_keys k v l
      simp only [h, ite_false, List.map_cons, this, List.mem_cons]
      by_cases g : k ∈ l.map (·.1)
      · simp [g]
      · have : ¬ k = a := fun e => h e.symm
        rw [if_neg g, if_neg (by simp only [this, false_or]; exact g)]; rfl
theorem del_keys {K A : Type} [DecidableEq K] (k : K) (l : List (K × A)) : (del k l).map (·.1) = (l.map (·.1)).filter fun x => decide (x ≠ k) := by
  unfold del; rw [List.filter_map]; rfl
end

/-! ### Reading -/

def LineRow : Prop := ∀ (ω U F I J : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ st line fpname, Exact (fun s R => ContIs W st line fpname s R fun a s => R = (.ok a, s)) (handleContinuation W st line fpname)) ∧
  (∀ st name fpname, Exact (fun s R => HeaderIs W C st name fpname s R fun a s => R = (.ok a, s)) (handleHeader W C st name fpname)) ∧
  (∀ st l line fpname, Exact (fun s R => OptionIs W C st l line fpname s R fun a s => R = (.ok a, s)) (handleOption W C st l line fpname)) ∧
  ∀ st line fpname, Exact (fun s R => RestIs W C st line fpname s R fun a s => R = (.ok a, s)) (handleRest W C st line fpname)
theorem lineRow_proven : LineRow := fun _ _ _ _ _ _ W C => ⟨fun st l f => exact_of (cont_iff W st l f), fun st n f => exact_of (header_iff W C st n f),
  fun st l x f => exact_of (option_iff W C st l x f), fun st x f => exact_of (rest_iff W C st x f)⟩
def ReadRow : Prop := ∀ (ω U F I J : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ (next : J → M ω U (Option (PStr × J))) fpname n it, Exact (fun s R => InnerIs W C next fpname n it {} s R fun a s => R = (.ok a, s)) (readInner W C next fpname n it {})) ∧
  Exact (fun s R => JoinIs W C s R fun s => R = (.ok (), s)) (joinMultiline W C) ∧
  ∀ (next : J → M ω U (Option (PStr × J))) fp fpname n, Exact (ReadIs W C next fp fpname n) (read W C next fp fpname n)
theorem readRow_proven : ReadRow := fun _ _ _ _ _ _ W C => ⟨fun next f n it => exact_of (inner_iff W C next f n it {}), exact_unit (join_iff W C), fun next fp f n => read_iff W C next fp f n⟩
def FilesRow : Prop := ∀ (ω U F I J : Type) [DecidableEq U] (W : World ω U F I),
  (∀ (rd : F → Obj U → M ω U Unit) n filenames encoding, Exact (FilesIs W rd n filenames encoding) (readFiles W rd n filenames encoding)) ∧
  ∀ (rd : J → Obj U → M ω U Unit) name f source, Exact (FileIs W rd name f source) (readFile W rd name f source)
theorem filesRow_proven : FilesRow := fun _ _ _ _ _ _ W => ⟨files_iff W, file_iff W⟩
/-- The lines are those of the text, in the only way to cut it so. -/
def StringRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U), (∀ m, W.isPy "AttributeError" (.named "AttributeError" m) = true) →
  ∀ string source, Exact (StringIs W C string source) (readString W C string source) ∧ AreLines string (linesOf string)
theorem stringRow_proven : StringRow := fun _ _ _ _ _ W C ha string source => ⟨string_iff W C ha string source, lines_are string⟩
def DictRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ addSection set n dictionary source, Exact (ReadDictIs W C addSection set n dictionary source) (readDict W C addSection set n dictionary source)) ∧
  (∀ n defaults, Exact (fun s R => Then (run (W.items defaults) s) R fun it s => DefaultsIs W it n s R) (readDefaults W n defaults)) ∧
  ∀ (readDict1 : Obj U → Obj U → M ω U Unit) defaults, Exact (fun s R => ∃ R1, R1 = readDict1 C.dflt defaults { s with interp := .plain } ∧ R = (R1.1, { R1.2 with interp := s.interp }))
    (cpReadDefaults C readDict1 defaults)
theorem dictRow_proven : DictRow := fun _ _ _ _ _ W C => ⟨readDict_iff W C, defaults_iff W, cpDefaults_iff C⟩

/-! ### Sections and options -/

def SectionRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ sec, Exact (fun s R => AddIs W C sec s R fun s => R = (.ok (), s)) (addSection W C sec)) ∧
  (∀ sec, Exact (fun s R => R = if sec ∈ s.sections.map (·.1) then (.ok true, drop sec s) else (.ok false, s)) (removeSection sec : M ω U Bool)) ∧
  (∀ key, Exact (fun s R => GetItemIs C key s R fun a s => R = (.ok a, s)) (getItem C key : M ω U (Proxy U))) ∧
  (∀ (rd : Obj U → Obj U → M ω U Unit) key value, Exact (SetItemIs C rd key value) (setItem C rd key value)) ∧
  (∀ key, Exact (fun s R => R = if key = C.dflt then (.error (excOf "ValueError" "Cannot remove the default section."), s)
    else if key ∈ s.sections.map (·.1) then (.ok (), drop key s) else (.error (.key key), s)) (delItem C key : M ω U Unit)) ∧
  Exact (PopIs C) (popItem C : M ω U (Obj U × Proxy U))
theorem sectionRow_proven : SectionRow := by
  intro ω U F I _ W C
  refine ⟨fun sec => exact_unit (add_iff W C sec), fun sec s R => ?_, fun key => exact_of (getItem_iff C key), setItem_iff C, fun key s R => ?_, pop_iff C⟩
  · rw [removeSection_eq]; simp only [isSome_mem]
  · rw [delItem_eq]; simp only [isSome_mem]
/-- The names of the sections, of the parser and what is said to be in it are one thing; a new section is the last. -/
def KeysLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (s : St ω U), ∃ names keys,
  sections s = (.ok names, s) ∧ iterKeys C s = (.ok keys, s) ∧ keys = C.dflt :: names ∧ length s = (.ok keys.length, s) ∧
  (∀ sec, hasSection sec s = (.ok (decide (sec ∈ names)), s)) ∧ (∀ key, containsKey C key s = (.ok (decide (key ∈ keys)), s)) ∧
  (∀ sec s', addSection W C sec s = (.ok (), s') → sec ∉ keys ∧ sections s' = (.ok (names ++ [sec]), s')) ∧
  ∀ sec s', removeSection sec s = (.ok true, s') → sec ∈ names ∧ sections s' = (.ok (names.filter fun x => decide (x ≠ sec)), s')
theorem getters_state {ω U F I : Type} [DecidableEq U] (W : World ω U F I) : ∀ (l : List PStr) (s s' : St ω U) (g : List (PStr × Obj U)), getters W l s = (.ok g, s') → s' = s := by
  intro l
  induction l with
  | nil => intro s s' g h; cases h; rfl
  | cons c l ih =>
    intro s s' g h
    have := (getters_iff W (c :: l) s (.ok g, s') fun a t => (Except.ok g, s') = (.ok a, t)).2 ((then_last ..).2 h.symm)
    unfold GettersIs at this
    split at this
    · cases this
    · next f _ =>
      rw [getters_iff] at this
      rcases hg : getters W l s with ⟨e | a, t⟩
      · rw [hg, then_error] at this; cases this
      · rw [hg, then_ok] at this; cases this; exact ih _ _ _ hg
theorem proxy_state {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (name : Obj U) (s s' : St ω U) (p : Proxy U) (h : newProxy W name s = (.ok p, s')) :
    s' = { s with count := s.count + 1 } ∧ p.id = s.count ∧ p.name = name := by
  have := (proxy_iff W name s (.ok p, s') fun a t => (Except.ok p, s') = (.ok a, t)).2 ((then_last ..).2 h.symm)
  unfold ProxyIs at this; rw [getters_iff] at this
  rcases hg : getters W (s.convs.map (·.1)) s with ⟨e | a, t⟩
  · rw [hg, then_error] at this; cases this
  · rw [hg, then_ok] at this; have := getters_state W _ _ _ _ hg; subst this; rename_i this; cases this; exact ⟨rfl, rfl, rfl⟩
theorem keysLaw_proven : KeysLaw := by
  intro ω U F I _ W C s
  refine ⟨s.sections.map (·.1), C.dflt :: s.sections.map (·.1), rfl, rfl, rfl, by simp [length]; rfl, fun sec => ?_, fun key => ?_, fun sec s' h => ?_, fun sec s' h => ?_⟩
  · have : (s.sections.lookup sec).isSome = decide (sec ∈ s.sections.map (·.1)) := by rw [Bool.eq_iff_iff, isSome_mem, decide_eq_true_iff]
    rw [← this]; rfl
  · have : (s.sections.lookup key).isSome = decide (key ∈ s.sections.map (·.1)) := by rw [Bool.eq_iff_iff, isSome_mem, decide_eq_true_iff]
    rw [contains_eq, this]; simp only [List.mem_cons, Bool.decide_or]
  · have := (add_iff W C sec s (.ok (), s') fun t => (Except.ok (), s') = (.ok (), t)).2 ((then_last ..).2 h.symm)
    unfold AddIs at this
    split at this
    · rcases hr : reprM W sec s with ⟨e | r, t⟩
      · rw [hr, then_error] at this; cases this
      · rw [hr, then_ok] at this; cases this
    · next h1 =>
      split at this
      · cases this
      · split at this
        · rcases hr : dupSectionError W sec .none .none s with ⟨e | r, t⟩
          · rw [hr, then_error] at this; cases this
          · rw [hr, then_ok] at this; cases this
        · next h3 =>
          rw [proxy_iff] at this
          have hn : sec ∉ s.sections.map (·.1) := by rw [← isSome_mem]; exact h3
          rcases hp : newProxy W sec { s with sections := put sec [] s.sections } with ⟨e | p, t⟩
          · rw [hp, then_error] at this; cases this
          · rw [hp, then_ok] at this
            have ht := (proxy_state W _ _ _ _ hp).1
            cases this; subst ht
            refine ⟨by simp only [List.mem_cons, not_or]; exact ⟨h1, hn⟩, ?_⟩
            show (Except.ok ((put sec [] s.sections).map (·.1)), _) = _
            rw [put_keys, if_neg hn]
  · rw [removeSection_eq] at h
    split at h
    · next g =>
      cases h
      refine ⟨(isSome_mem ..).1 g, ?_⟩
      show (Except.ok ((del sec s.sections).map (·.1)), _) = _
      rw [del_keys]
    · cases h
def OptionRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ sec, Exact (fun s R => OptionsAre W sec s R fun a s => R = (.ok a, s)) (options W sec)) ∧
  (∀ sec opt value, Exact (fun s R => SetIs W C sec opt value s R fun s => R = (.ok (), s)) (set W C sec opt value)) ∧
  (∀ sec opt, Exact (fun s R => RemoveOptionIs W C sec opt s R fun a s => R = (.ok a, s)) (removeOption W C sec opt)) ∧
  (∀ sec opt, Exact (fun s R => HasOptionIs W C sec opt s R fun a s => R = (.ok a, s)) (hasOption W C sec opt)) ∧
  ∀ o, Exact (fun s R => match o with | .str t => R = (.ok (.str (lower t)), s) | o => R = (.error (attrExc W o "lower"), s)) (optionxform W o)
theorem optionRow_proven : OptionRow := fun _ _ _ _ _ W C => ⟨fun sec => exact_of (options_iff W sec), fun a b c => exact_unit (set_iff W C a b c),
  fun a b => exact_of (removeOption_iff W C a b), fun a b => exact_of (hasOption_iff W C a b), fun o s R => by cases o <;> exact Iff.rfl⟩
def GetRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ n sec vars, Exact (fun s R => UnifyIs W C n sec vars s R fun a s => R = (.ok a, s)) (unifyValues W C n sec vars)) ∧
  (∀ before n sec opt raw vars fallback, Exact (GetIs W C before n sec opt raw vars fallback) (getWith W C before n sec opt raw vars fallback)) ∧
  ∀ before n sec raw vars, Exact (fun s R => ItemsAre W C before n sec raw vars s R fun a s => R = (.ok a, s)) (itemsWith W C before n sec raw vars)
theorem getRow_proven : GetRow := fun _ _ _ _ _ W C => ⟨fun n a b => exact_of (unify_iff W C n a b), get_iff W C, fun f n a b c => exact_of (items_iff W C f n a b c)⟩
def ConvertRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)),
  (∀ sec conv opt raw vars, Exact (fun s R => Then (get sec opt raw vars none s) R fun v s => R = conv v s) (getConverted get sec conv opt raw vars)) ∧
  (∀ sec opt conv raw vars fallback, Exact (ConvIs W get conv sec opt raw vars fallback) (getConv W get sec opt conv raw vars fallback)) ∧
  (∀ conv sec opt raw vars fallback, Exact (ConvIs W get (fun v => run (W.call conv v)) sec opt raw vars fallback) (getNumber W get conv sec opt raw vars fallback)) ∧
  (∀ v, Exact (BooleanIs W C v) (convertToBoolean W C v)) ∧
  ∀ sec opt raw vars fallback, Exact (ConvIs W get (convertToBoolean W C) sec opt raw vars fallback) (getBoolean W C get sec opt raw vars fallback)
theorem convertRow_proven : ConvertRow := fun _ _ _ _ _ W C get => ⟨fun sec conv opt raw vars s R => by
    unfold getConverted; refine Iff.trans ?_ (then_last ..); rw [then_bind]; exact then_congr fun v s => (then_last ..).symm,
  fun a b c d e f => conv_iff W get c a b d e f, fun a b c d e f => conv_iff W get _ b c d e f, boolean_iff W C, fun a b c d e => conv_iff W get _ a b c d e⟩
def TypesRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ sec opt value, Exact (fun s R => TypesIs W C sec opt value s R fun s => R = (.ok (), s)) (validateTypes W C sec opt value)) ∧
  (∀ sec opt value, Exact (fun s R => TypesIs W C (.str []) opt value s R fun s => SetIs W C sec opt value s R fun s => R = (.ok (), s)) (cpSet W C sec opt value)) ∧
  ∀ sec, Exact (fun s R => TypesIs W C sec (.str []) (.str []) s R fun s => AddIs W C sec s R fun s => R = (.ok (), s)) (cpAddSection W C sec)
theorem typesRow_proven : TypesRow := fun _ _ _ _ _ W C => ⟨fun a b c => exact_unit (types_iff W C a b c), cpSet_iff W C, cpAdd_iff W C⟩

/-! ### Converters, proxies, `__init__`, writing -/

def ConverterRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  Exact (fun s R => ConvInitIs W s R fun s => R = (.ok (), s)) (convInit W) ∧
  (∀ key value, Exact (fun s R => ConvSetIs W C key value s R fun s => R = (.ok (), s)) (convSet W C key value)) ∧
  (∀ key, Exact (fun s R => ConvDelIs C key s R fun s => R = (.ok (), s)) (convDel C key : M ω U Unit)) ∧
  ∀ s : St ω U, ∃ keys, convKeys s = (.ok keys, s) ∧ convLen s = (.ok keys.length, s) ∧
    ∀ key, (∀ k, key = .str k → k ∈ keys → ∃ v, (k, v) ∈ s.convs ∧ convGet key s = (.ok v, s)) ∧ ((∀ k ∈ keys, key ≠ .str k) → convGet key s = (.error (.key key), s))
theorem lookup_mem {K A : Type} [BEq K] [LawfulBEq K] (k : K) (v : A) : ∀ l : List (K × A), l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases g : k = a
    · simp [g] at h; simp [g, h]
    · have : (k == a) = false := by simpa using g
      rw [this] at h; exact List.mem_cons_of_mem _ (lookup_mem k v l h)
theorem converterRow_proven : ConverterRow := by
  intro ω U F I _ W C
  refine ⟨exact_unit (convInit_iff W), fun a b => exact_unit (convSet_iff W C a b), fun a => exact_unit (convDel_iff C a), fun s => ⟨s.convs.map (·.1), rfl, by simp [convLen]; rfl, fun key => ⟨?_, ?_⟩⟩⟩
  · rintro k rfl hk
    rw [← isSome_mem, Option.isSome_iff_exists] at hk
    obtain ⟨v, hv⟩ := hk
    exact ⟨v, lookup_mem k v _ hv, by rw [convGet_eq]; dsimp only; rw [hv]⟩
  · intro h
    rw [convGet_eq]
    cases key with
    | str k =>
      have : ¬ (s.convs.lookup k).isSome = true := by rw [isSome_mem]; intro m; exact h k m rfl
      cases e : s.convs.lookup k with
      | none => dsimp only; rw [e]
      | some v => rw [e] at this; exact absurd rfl this
    | _ => rfl
def ProxyRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (name : Obj U),
  Exact (fun s R => ProxyIs W name s R fun p s => R = (.ok p, s)) (newProxy W name) ∧
  Exact (fun s R => Then (strM W name s) R fun t s => R = (.ok (cs "<Section: " ++ t ++ cs ">"), s)) (proxyRepr W name) ∧
  (∀ get key, Exact (ProxyGetIs W C get name key) (proxyGetItem W C get name key)) ∧
  (∀ set key value, Exact (ProxySetIs W C set name key value) (proxySetItem W C set name key value)) ∧
  (∀ key, Exact (ProxyDelIs W C name key) (proxyDelItem W C name key)) ∧
  (∀ key, Exact (fun s R => HasOptionIs W C name key s R fun b s => R = (.ok b, s)) (proxyContains W C name key)) ∧
  Exact (fun s R => ProxyNamesAre W C name s R fun l s => R = (.ok l.length, s)) (proxyLen W C name) ∧
  Exact (fun s R => ProxyNamesAre W C name s R fun l s => R = (.ok l, s)) (proxyIter W C name) ∧
  Exact (fun s R => if name = C.dflt then R = (.ok .defaults, s) else OptionsAre W name s R fun l s => R = (.ok (.list l), s)) (proxyOptions W C name)
theorem proxyRow_proven : ProxyRow := fun _ _ _ _ _ W C name => ⟨exact_of (proxy_iff W name), fun s R => by
    unfold proxyRepr; refine Iff.trans ?_ (then_last ..); steps, fun g k => proxyGet_iff W C g name k, fun g k v => proxySet_iff W C g name k v, proxyDel_iff W C name,
  fun k => exact_of (hasOption_iff W C name k), proxyLen_iff W C name, proxyIter_iff W C name, proxyOptions_iff W C name⟩
/-- `proxy.get(option, fallback)`: the fallback is passed on in every case, so that an option that is not there gives None and no exception. -/
def ProxyGetRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat)
  (name opt fallback : Obj U) (raw : Bool) (vars : Obj U),
  Exact (GetIs W C before n name opt raw vars (some fallback)) (proxyGet (getWith W C before n) none name opt fallback raw vars) ∧
  ∀ (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (conv : Obj U → M ω U (Obj U)), Exact (ConvIs W get conv name opt raw vars (some fallback))
    (proxyGet get (some fun sec opt raw vars fb => getConv W get sec opt conv raw vars fb) name opt fallback raw vars)
theorem proxyGetRow_proven : ProxyGetRow := fun _ _ _ _ _ W C before n name opt fallback raw vars => ⟨get_iff W C before n name opt raw vars (some fallback),
  fun get conv => conv_iff W get conv name opt raw vars (some fallback)⟩
def InitRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) dfltInterp (readDefaults : Conf U → Obj U → M ω U Unit) (a : Args U),
  Exact (InitIs W dfltInterp readDefaults a) (init W dfltInterp readDefaults a)
theorem initRow_proven : InitRow := fun _ _ _ _ _ W => init_iff W
def WriteRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U),
  (∀ key, Exact (fun s R => KeyIs C key s R fun s => R = (.ok (), s)) (validateKey C key : M ω U Unit)) ∧
  (∀ fp sec items delim unnamed, Exact (fun s R => WriteSectionIs W C fp sec items delim unnamed s R fun s => R = (.ok (), s)) (writeSection W C fp sec items delim unnamed)) ∧
  ∀ fp space, Exact (WriteIs W C fp space) (write W C fp space)
theorem writeRow_proven : WriteRow := fun _ _ _ _ _ W C => ⟨fun k => exact_unit (key_iff C k), fun a b c d e => exact_unit (writeSection_iff W C a b c d e), write_iff W C⟩

/-! ### Interpolation -/

def BasicRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)),
  (∀ opt sec map j rest acc, Exact (fun s R => BasicIs W getRaw opt sec map j rest acc s R fun a s => R = (.ok a, s)) (basicSome W getRaw opt sec map j rest acc)) ∧
  (∀ sec opt v map, Exact (BasicGetIs W getRaw sec opt v map) (basicGet W getRaw sec opt v map)) ∧
  ∀ c s a r, cutAt c s = (a, r) ↔ s = a ++ r ∧ c ∉ a ∧ ∀ d ∈ r.head?, d = c
theorem basicRow_proven : BasicRow := fun _ _ _ _ _ W g => ⟨fun a b c d e f => exact_of (basic_iff W g a b c d e f), basicGet_iff W g, cut_law⟩
def ExtendedRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U))
  (itemsRaw : Obj U → M ω U (Dict U)),
  (∀ j opt sec map rest acc, Exact (fun s R => ExtIs W getRaw getRaw2 itemsRaw j opt sec map rest acc s R fun a s => R = (.ok a, s)) (extendedSome W getRaw getRaw2 itemsRaw j opt sec map rest acc)) ∧
  ∀ sec opt v map, Exact (ExtGetIs W getRaw getRaw2 itemsRaw sec opt v map) (extendedGet W getRaw getRaw2 itemsRaw sec opt v map)
theorem extendedRow_proven : ExtendedRow := fun _ _ _ _ _ W g h i => ⟨fun a b c d e f => exact_of (ext_iff W g h i a b c d e f), extGet_iff W g h i⟩
end PyLean.CoreLibs.ConfigMod
