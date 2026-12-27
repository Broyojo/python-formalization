import PyLean.TextLibs.Tb.Suggest

/-! What the bodies of Suggest.lean do, on every path. Each statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β : Type} (W : World U O)

/-- True for a module whose `__dict__` has a lazy import under this name. -/
def LazySteps (x : O × O) (s : U) (R : Res U Bool) : Prop :=
  Then (W.test "isinstance(_, ModuleType)" [x.1] s) R fun m s => if m = false then Ret R false s else
    Then (W.call "getattr(_, '__dict__', None)" [x.1] s) R fun d s => if W.isNone d = true then Ret R false s else
      Then (W.call "_.get(_)" [d, x.2] s) R fun v s => R = W.test "isinstance(_, LazyImportType)" [v] s
/-- The items of `o` for which `p` says so, in their order; `p` is asked for each before the next item is. -/
def Filter (n : Nat) (R : Res U α) (o : O) (p : O → U → (Bool → U → Prop) → Prop) (s : U) (k : List O → U → Prop) : Prop :=
  Each W n R o (fun l x s k => p x s fun b s => k (if b = true then l ++ [x] else l) s) [] s k
theorem filter_iff (n : Nat) (R : Res U α) (o : O) {p : O → U → (Bool → U → Prop) → Prop} {f : O → M U Bool} (h : ∀ x s k, p x s k ↔ Then (f x s) R k) (s : U) (k : List O → U → Prop) :
    Filter W n R o p s k ↔ Then (filterX W n o f s) R k := by
  unfold Filter filterX
  rw [each_iff W n R o (body := fun l x => do let b ← f x; return if b = true then l ++ [x] else l) (fun l x s k => by steps [h]), then_bind]
/-- A step whose exceptions, but for those that are no Exception, become None. -/
def Guarded (m : M U α) (R : Res U β) (s : U) (k : Option α → U → Prop) : Prop :=
  Tries (m s) (fun a s => k (some a) s) fun e s => if W.isExc "Exception" e = true then k none s else R = (.error e, s)
theorem guarded_iff (m : M U α) (R : Res U β) (s : U) (k : Option α → U → Prop) : Guarded W m R s k ↔ Then (tryExc W m s) R k := by
  unfold Guarded tryExc; rw [then_try, tries_bind]
  refine tries_congr (fun a s => (tries_ok _ _ _ _).symm) fun e s => ?_
  split <;> steps []

/-- An attribute of the class with a `__get__` is passed over, so is a lazy import. Else, if the attribute `name` of `obj` has an attribute `wrong`, seen without
running any code, and that is no lazy import, `name.wrong`. -/
def NestedPassSteps (x : O × O × O) (s : U) (R : Res U (Option O)) : Prop :=
  let (obj, wrong, name) := x
  let on (s : U) : Prop := Then (W.call "_is_lazy_import(_, _)" [obj, name] s) R fun l s => Then (W.truth l s) R fun l s => if l = true then Ret R none s else
    Then (W.call "getattr(_, _)" [obj, name] s) R fun a s => Then (W.call "_is_lazy_import(_, _)" [a, wrong] s) R fun l s => Then (W.truth l s) R fun l s => if l = true then Ret R none s else
      Then (W.call "getattr_static(_, _, _)" [a, wrong, W.sentinel] s) R fun v s => if W.same v W.sentinel = true then Ret R none s else
        Then (W.text name s) R fun a s => Then (W.text wrong s) R fun b s => Ret R (some (W.str (a ++ cs "." ++ b))) s
  Then (W.call "getattr_static(_, _, _)" [W.typ obj, name, W.sentinel] s) R fun c s => if W.same c W.sentinel = true then on s else
    Then (W.test "hasattr(_, '__get__')" [c] s) R fun d s => if d = true then Ret R none s else on s
/-- The first text that a pass gives; a pass that raises an Exception gives nothing. -/
def FirstNested (obj wrong : O) (R : Res U O) : List O → U → Prop
  | [], s => Ret R W.none s
  | x :: r, s => Guarded W (nestedPass W obj wrong x) R s fun t s => match t with
    | some (some t) => Ret R t s
    | _ => FirstNested obj wrong R r s
/-- The first 20 names without an underscore at the start. -/
def CheckNestedSteps (n : Nat) (x : O × O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "from inspect import getattr_static" [] s) R fun _ s =>
    Filter W n R x.2.2 (fun x s k => Then (W.call "_.startswith(_)" [x, W.str (cs "_")] s) R fun b s => Then (W.truth b s) R fun b s => k (!b) s) s fun l s =>
      FirstNested W x.1 x.2.1 R (l.take 20) s
/-- The hint for the first type of which `obj` is an instance. -/
def FirstHint (obj : O) (R : Res U O) : List (String × String × Bool) → U → Prop
  | [], s => Ret R W.none s
  | (t, h) :: r, s => Then (W.test s!"isinstance(_, {t})" [obj] s) R fun b s => if b = true then Ret R (W.str (hintText h)) s else FirstHint obj R r s
def CrossHintSteps (x : O × T) (s : U) (R : Res U O) : Prop :=
  match hints.find? fun p => cs p.1 = x.2 with
  | none => Ret R W.none s
  | some p => FirstHint W x.1 R p.2 s
/-- `obj.__dir__()`, or `type(obj).__dir__(obj)` if that raises TypeError; the strs of it that are no lazy imports, sorted. -/
def SafeDirSteps (n : Nat) (obj : O) (s : U) (R : Res U O) : Prop :=
  let on (d : O) (s : U) : Prop := Filter W n R d (fun x s k => Then (W.test "isinstance(_, str)" [x] s) R fun t s => if t = true then
      Then (W.call "_is_lazy_import(_, _)" [obj, x] s) R fun l s => Then (W.truth l s) R fun l s => k (!l) s
    else k false s) s fun l s => R = W.call "sorted(_)" [W.lst l] s
  Tries (W.call "_.__dir__()" [obj] s) on fun e s => if W.isExc "TypeError" e = true then Then (W.call "_.__dir__(_)" [W.typ obj, obj] s) R on else Err R e s

/-! ### `_compute_suggestion_error` -/

/-- Does `x` begin with something else than an underscore? -/
def Public (R : Res U α) (x : O) (s : U) (k : Bool → U → Prop) : Prop := Then (W.call "_[:_]" [x, W.int 1] s) R fun a s => Then (W.test "_ != _" [a, W.str (cs "_")] s) R k
/-- The names of `d` that are public. -/
def PublicOnly (n : Nat) (R : Res U α) (d : O) (s : U) (k : O → U → Prop) : Prop := Filter W n R d (Public W R) s fun l s => k (W.lst l) s
/-- The frame of the last entry of the chain. -/
def LastFrame (n : Nat) (R : Res U α) (tb : O) (s : U) (k : O → U → Prop) : Prop :=
  WhileThen R (fun tb s k => Then (W.attr "tb_next" tb s) R fun x s => if W.isNone x = true then k (.inr tb) s else Then (W.attr "tb_next" tb s) R fun x s => k (.inl x) s)
    (fun tb s => Then (W.attr "tb_frame" tb s) R k) n tb s
/-- What the local variable `self` of the frame is, if there is one. -/
def SelfOf (R : Res U α) (frame : O) (s : U) (k : Option O → U → Prop) : Prop :=
  Then (W.attr "f_locals" frame s) R fun l s => Then (W.test "_ in _" [W.str (cs "self"), l] s) R fun b s => if b = true then
    Then (W.attr "f_locals" frame s) R fun l s => Then (W.call "_[_]" [l, W.str (cs "self")] s) R fun v s => k (some v) s
  else k none s
/-- The names of `obj`. Without those that begin with an underscore, unless the wrong name does, or the last frame has `obj` as its `self`. -/
def AttrNamesSteps (n : Nat) (x : O × O × O) (s : U) (R : Res U O) : Prop :=
  let (obj, tb, wrong) := x
  Then (W.call "_get_safe___dir__(_)" [obj] s) R fun d s => Public W R wrong s fun p s =>
    if p = false then Ret R d s
    else if W.isNone tb = true then PublicOnly W n R d s (Ret R)
    else LastFrame W n R tb s fun f s => SelfOf W R f s fun me s => match me with
      | some me => if W.same me obj = true then Ret R d s else PublicOnly W n R d s (Ret R)
      | none => PublicOnly W n R d s (Ret R)
/-- The names of the specs that each finder of `sys.meta_path` with a `discover` finds in the parent package. -/
def ModuleNamesSteps (n : Nat) (wrong : O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "_.rpartition(_)" [wrong, W.str (cs ".")] s) R fun p s => Then (W.call "_[_]" [p, W.int 0] s) R fun name s => Then (W.truth name s) R fun t s =>
    let go (parent : O) (s : U) : Prop := Then (W.call "sys.meta_path" [] s) R fun m s =>
      Each W n R m (fun l f s k => Then (W.call "getattr(_, 'discover', None)" [f] s) R fun d s => Then (W.truth d s) R fun t s => if t = true then
          Then (W.call "_(_)" [d, parent] s) R fun i s => Each W n R i (fun l x s k => Then (W.attr "name" x s) R fun v s => k (l ++ [v]) s) l s k
        else k l s) [] s fun l s => Ret R (W.lst l) s
    if t = true then Then (W.call "importlib.util.find_spec(_)" [name] s) R go else go W.none s
/-- The names of the module `exc.name`, without those with an underscore unless the wrong name has one. -/
def ImportNamesSteps (n : Nat) (x : O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.attr "name" x.1 s) R fun m s => Then (W.call "__import__(_)" [m] s) R fun m s => Then (W.call "_get_safe___dir__(_)" [m] s) R fun d s =>
    Public W R x.2 s fun p s => if p = true then PublicOnly W n R d s (Ret R) else Ret R d s
/-- The strs among the names of the last frame: local, global, builtin. At once: None without a traceback; the wrong name if normalizing it gave a name that is
there; `self.name` if `self` has it as an attribute, where an Exception of `hasattr` is a no. -/
def NameNamesSteps (n : Nat) (x : O × O × Bool) (s : U) (R : Res U (O ⊕ O)) : Prop :=
  let (tb, wrong, changed) := x
  if W.isNone tb = true then Ret R (.inl W.none) s else
    LastFrame W n R tb s fun f s =>
      let names (a : String) (s : U) (k : O → U → Prop) : Prop := Then (W.attr a f s) R fun x s => Then (W.call "list(_)" [x] s) R k
      names "f_locals" s fun a s => names "f_globals" s fun b s => Then (W.call "_ + _" [a, b] s) R fun ab s => names "f_builtins" s fun c s =>
        Then (W.call "_ + _" [ab, c] s) R fun all s => Filter W n R all (fun x s k => Then (W.test "isinstance(_, str)" [x] s) R k) s fun l s =>
          let on (s : U) : Prop := SelfOf W R f s fun me s => match me with
            | none => Ret R (.inr (W.lst l)) s
            | some me =>
              let no (s : U) : Prop := Ret R (.inr (W.lst l)) s
              Tries (W.test "hasattr(_, _)" [me, wrong] s) (fun h s => if h = true then Then (W.text wrong s) R fun t s => Ret R (.inl (W.str (cs "self." ++ t))) s else no s)
                fun e s => if W.isExc "Exception" e = true then no s else Err R e s
          if changed = true then Then (W.test "_ in _" [wrong, W.lst l] s) R fun b s => if b = true then Ret R (.inl wrong) s else on s else on s
/-- A name that is not equal to the wrong one is taken if its distance is at most a third of the characters of both and 3 more, and under the best so far. -/
def BestThen (wrong : O) (len : Int) (b : Int × O) (x : O) (s : U) (R : Res U α) (k : Int × O → U → Prop) : Prop :=
  Then (W.test "_ == _" [x, wrong] s) R fun e s => if e = true then k b s else
    Then (W.num "len(_)" [x] s) R fun m s =>
      let most := min (Int.fdiv ((m + len + 3) * 2) 6) (b.1 - 1)
      Then (W.num "_levenshtein_distance(_, _, _)" [wrong, x, W.int most] s) R fun d s => if d > most then k b s else
        Then (W.truth b.2 s) R fun t s => k (if t = false ∨ d < b.1 then (d, x) else b) s
/-- The wrong name itself, if it was normalized and is there; what `_suggestions` finds, if there is such a module; None for more than 750 names or a name
of more than 40 characters; the best name; if there is none, and it is an AttributeError, a nested attribute. -/
def ChooseSteps (n : Nat) (x : O × O × O × Bool) (s : U) (R : Res U O) : Prop :=
  let (exc, wrong, d, changed) := x
  let own (s : U) : Prop :=
    Then (W.num "len(_)" [d] s) R fun k s => if k > 750 then Ret R W.none s else Then (W.num "len(_)" [wrong] s) R fun len s => if len > 40 then Ret R W.none s else
      Each W n R d (fun b x s k => BestThen W wrong len b x s R k) (len, W.none) s fun b s => Then (W.truth b.2 s) R fun t s => if t = true then Ret R b.2 s else
        Then (W.test "isinstance(_, AttributeError)" [exc] s) R fun a s => if a = true then
          Guarded W (do let x ← W.call "_check_for_nested_attribute(_, _, _)" [← W.attr "obj" exc, wrong, d]; return if (← W.truth x) = true then some x else none) R s fun r s =>
            Ret R (match r with | some (some x) => x | _ => b.2) s
        else Ret R b.2 s
  let on (s : U) : Prop := Tries (W.call "import _suggestions" [] s)
    (fun _ s => Then (W.call "_suggestions._generate_suggestions(_, _)" [d, wrong] s) R fun r s => Then (W.truth r s) R fun t s => if t = true then Ret R r s else own s)
    fun e s => if W.isExc "ImportError" e = true then own s else Err R e s
  if changed = true then Then (W.test "_ in _" [wrong, d] s) R fun b s => if b = true then Ret R wrong s else on s else on s
/-- The names by the kind of the exception, where an Exception that comes on the way means None, and the choice among them. -/
def KindsSteps (n : Nat) (exc tb wrong : O) (changed : Bool) (s : U) (R : Res U O) : Prop :=
  let go (m : M U (O ⊕ O)) (s : U) : Prop := Guarded W m R s fun d s => match d with
    | none => Ret R W.none s
    | some (.inl r) => Ret R r s
    | some (.inr d) => ChooseSteps W n (exc, wrong, d, changed) s R
  Then (W.test "isinstance(_, AttributeError)" [exc] s) R fun a s => if a = true then Then (W.attr "obj" exc s) R fun obj s => go (do return .inr (← attrNames W n obj tb wrong)) s else
    Then (W.test "isinstance(_, ModuleNotFoundError)" [exc] s) R fun m s => if m = true then go (do return .inr (← moduleNames W n wrong)) s else
      Then (W.test "isinstance(_, ImportError)" [exc] s) R fun i s => if i = true then go (do return .inr (← importNames W n exc wrong)) s else
        Then (W.test "isinstance(_, NameError)" [exc] s) R fun e s => if e = false then Err R (.assertionError "") s else go (nameNames W n tb wrong changed) s
/-- None if the name is no str. The name in NFKC, if it is not ASCII and that is another name. -/
def ComputeSteps (n : Nat) (x : O × O × O) (s : U) (R : Res U O) : Prop :=
  let (exc, tb, wrong) := x
  if W.isNone wrong = true then Ret R W.none s else Then (W.test "isinstance(_, str)" [wrong] s) R fun t s => if t = false then Ret R W.none s else
    Then (W.call "_.isascii()" [wrong] s) R fun a s => Then (W.truth a s) R fun a s => if a = true then KindsSteps W n exc tb wrong false s R else
      Then (W.call "from unicodedata import normalize" [] s) R fun _ s => Then (W.call "normalize(_, _)" [W.str (cs "NFKC"), wrong] s) R fun x s =>
        Then (W.test "_ != _" [x, wrong] s) R fun c s => if c = true then KindsSteps W n exc tb x true s R else KindsSteps W n exc tb wrong false s R

/-- The first entry whose name begins with the child and a dot and ends with the suffix. -/
def FindThen (child suffix it : O) (R : Res U O) : Nat → U → Prop
  | 0, s => Err R .modelFuel s
  | n + 1, s => Then (W.next it s) R fun e s => match e with
    | none => Ret R W.none s
    | some e => Then (W.attr "name" e s) R fun nm s => Then (W.call "_ + _" [child, W.str (cs ".")] s) R fun c s => Then (W.call "_.startswith(_)" [nm, c] s) R fun a s =>
        Then (W.truth a s) R fun a s => if a = true then
          Then (W.attr "name" e s) R fun nm s => Then (W.call "_.endswith(_)" [nm, suffix] s) R fun b s => Then (W.truth b s) R fun b s =>
            if b = true then R = W.attr "name" e s else FindThen child suffix it R n s
        else FindThen child suffix it R n s
/-- None for an empty name or without extension suffixes. The last suffix, without `_d` on Windows; the entries of the parent package, or of the directories of `sys.path`. -/
def FindSteps (n : Nat) (name : O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "import importlib.machinery" [] s) R fun _ s => Then (W.call "import importlib.resources.readers" [] s) R fun _ s => Then (W.truth name s) R fun t s =>
    if t = false then Ret R W.none s else Then (W.call "importlib.machinery.EXTENSION_SUFFIXES" [] s) R fun l s => Then (W.truth l s) R fun t s => if t = false then Ret R W.none s else
      Then (W.call "importlib.machinery.EXTENSION_SUFFIXES" [] s) R fun l s => Then (W.call "_[_]" [l, W.int (-1)] s) R fun suffix s => Then (W.test "os.name == 'nt'" [] s) R fun nt s =>
        let on (suffix : O) (s : U) : Prop := Then (W.call "_.rpartition(_)" [name, W.str (cs ".")] s) R fun p s => Then (W.triple p s) R fun p s => Then (W.truth p.1 s) R fun t s =>
          let look (tr : O) (s : U) : Prop := Then (W.call "_.iterdir()" [tr] s) R fun i s => Then (W.call "iter(_)" [i] s) R fun it s => FindThen W p.2.2 suffix it R n s
          if t = true then Then (W.call "importlib.resources.files(_)" [p.1] s) R look else
            Then (W.call "sys.path" [] s) R fun l s => Then (W.call "filter(os.path.isdir, _)" [l] s) R fun l s => Then (W.call "map(pathlib.Path, _)" [l] s) R fun l s =>
              Then (W.call "importlib.resources.readers.MultiplexedPath(*_)" [l] s) R look
        if nt = true then Then (W.call "_.removeprefix(_)" [suffix, W.str (cs "_d")] s) R on else on suffix s

/-! ### The bodies do that -/

theorem lazy_only : Only (LazySteps W) fun x => isLazy W x.1 x.2 := by
  intro x s R; rw [then_run]; unfold LazySteps isLazy; steps [← then_run]
theorem nestedPass_only : Only (NestedPassSteps W) fun x => nestedPass W x.1 x.2.1 x.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [then_run]; unfold NestedPassSteps nestedPass; steps []
  refine then_congr fun c s => ite_iff ?_ Iff.rfl
  simp only [Bool.false_eq_true, if_false]
theorem firstNested_iff (a b : O) (R : Res U O) : ∀ l s, FirstNested W a b R l s ↔ R = nestedLoop W a b l s
  | [], s => Iff.rfl
  | x :: r, s => by
    rw [then_run]; unfold FirstNested nestedLoop; rw [guarded_iff, then_bind]
    refine then_congr fun t s => ?_
    rcases t with _ | _ | t
    · exact (firstNested_iff a b R r s).trans then_run
    · exact (firstNested_iff a b R r s).trans then_run
    · steps []
theorem checkNested_only (n : Nat) : Only (CheckNestedSteps W n) fun x => checkNested W n x.1 x.2.1 x.2.2 := by
  intro x s R; rw [then_run]; unfold CheckNestedSteps checkNested; steps []
  refine then_congr fun _ s => ?_
  rw [filter_iff W n R x.2.2 (f := fun x => do return !(← W.truth (← W.call "_.startswith(_)" [x, W.str (cs "_")]))) (fun x s k => by steps [])]
  exact then_congr fun l s => (firstNested_iff W _ _ R _ s).trans then_run
theorem firstHint_iff (o : O) (R : Res U O) : ∀ l s, FirstHint W o R l s ↔ R = hintLoop W o l s
  | [], s => Iff.rfl
  | (t, h) :: r, s => by
    rw [then_run]; unfold FirstHint hintLoop; steps []
    exact then_congr fun b s => ite_iff Iff.rfl ((firstHint_iff o R r s).trans then_run)
theorem crossHint_only : Only (CrossHintSteps W) fun x => crossHint W x.1 x.2 := by
  intro x s R; show CrossHintSteps W x s R ↔ R = crossHint W x.1 x.2 s
  unfold CrossHintSteps crossHint
  cases hints.find? fun p => cs p.1 = x.2 with
  | none => exact Iff.rfl
  | some p => exact firstHint_iff W _ R _ s
theorem safeDir_only (n : Nat) : Only (SafeDirSteps W n) (safeDir W n) := by
  intro x s R; rw [then_run]; unfold SafeDirSteps safeDir; dsimp only
  have h := fun d s k => filter_iff W n R d (f := fun y => do let s ← W.test "isinstance(_, str)" [y]; if s = true then return !(← W.truth (← W.call "_is_lazy_import(_, _)" [x, y])) else return false)
    (p := fun y s k => Then (W.test "isinstance(_, str)" [y] s) R fun t s => if t = true then
      Then (W.call "_is_lazy_import(_, _)" [x, y] s) R fun l s => Then (W.truth l s) R fun l s => k (!l) s else k false s) (fun y s k => by steps []) s k
  simp only [h]
  rw [then_bind, then_try]
  refine tries_congr (fun d s => by steps [← then_run]) fun e s => ?_
  split <;> steps [← then_run]

theorem public_iff (R : Res U α) (x : O) (s : U) (k : Bool → U → Prop) : Public W R x s k ↔ Then (public_ W x s) R k := by unfold Public public_; steps []
theorem publicOnly_iff (n : Nat) (R : Res U α) (d : O) (s : U) (k : O → U → Prop) : PublicOnly W n R d s k ↔ Then (filterX W n d (public_ W) s) R fun l s => k (W.lst l) s :=
  filter_iff W n R d (fun x s k => public_iff W R x s k) s _
theorem lastFrame_iff (n : Nat) (R : Res U α) (tb : O) (s : U) (k : O → U → Prop) : LastFrame W n R tb s k ↔ Then (lastTb W n tb s) R fun tb s => Then (W.attr "tb_frame" tb s) R k := by
  unfold LastFrame lastTb; rw [while_iff]; intro tb s k; steps []
theorem attrNames_only (n : Nat) : Only (AttrNamesSteps W n) fun x => attrNames W n x.1 x.2.1 x.2.2 := by
  intro ⟨a, tb, w⟩ s R; rw [then_run]; unfold AttrNamesSteps attrNames SelfOf hasSelf getSelf; dsimp only
  simp only [public_iff, publicOnly_iff, lastFrame_iff]
  steps []
  refine then_congr fun d s => then_congr fun p s => ?_
  cases p <;> cases W.isNone tb <;> simp only [Bool.false_eq_true, if_false, if_true, and_true, and_false, false_and, reduceCtorEq]
  refine then_congr fun t s => then_congr fun f s => then_congr fun l s => then_congr fun b s => ite_iff ?_ Iff.rfl
  refine then_congr fun l s => then_congr fun v s => ?_
  cases W.same v a <;> simp only [Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false]
theorem moduleNames_only (n : Nat) : Only (ModuleNamesSteps W n) (moduleNames W n) := by
  intro x s R; rw [then_run]; unfold ModuleNamesSteps moduleNames item; dsimp only
  have h1 := fun i l s k => each_iff W n R i (body := fun l spec => do return l ++ [← W.attr "name" spec]) (step := fun l x s k => Then (W.attr "name" x s) R fun v s => k (l ++ [v]) s)
    (fun l x s k => by steps []) l s k
  simp only [h1]
  have h2 := fun parent m s k => each_iff W n R m (body := fun l finder => do
    let disc ← W.call "getattr(_, 'discover', None)" [finder]
    let t ← W.truth disc
    if t = true then
      let it ← W.call "iter(_)" [← W.call "_(_)" [disc, parent]]
      forX W (fun l spec => do return l ++ [← W.attr "name" spec]) it n l
    else return l) (step := fun l f s k => Then (W.call "getattr(_, 'discover', None)" [f] s) R fun d s => Then (W.truth d s) R fun t s => if t = true then
          Then (W.call "_(_)" [d, parent] s) R fun i s => Then (W.call "iter(_)" [i] s) R fun it s => Then (forX W (fun l spec => do return l ++ [← W.attr "name" spec]) it n l s) R k
        else k l s) (fun l f s k => by steps []) [] s k
  simp only [h2]
  steps []
theorem importNames_only (n : Nat) : Only (ImportNamesSteps W n) fun x => importNames W n x.1 x.2 := by
  intro x s R; rw [then_run]; unfold ImportNamesSteps importNames
  simp only [public_iff, publicOnly_iff]; steps []
theorem nameNames_only (n : Nat) : Only (NameNamesSteps W n) fun x => nameNames W n x.1 x.2.1 x.2.2 := by
  intro ⟨tb, w, c⟩ s R; rw [then_run]; unfold NameNamesSteps nameNames SelfOf hasSelf getSelf add; dsimp only
  have h := fun d s k => filter_iff W n R d (f := fun x => W.test "isinstance(_, str)" [x]) (p := fun x s k => Then (W.test "isinstance(_, str)" [x] s) R k) (fun x s k => Iff.rfl) s k
  simp only [h, lastFrame_iff]
  steps []
  refine ite_iff Iff.rfl ?_
  refine then_congr fun t s => then_congr fun f s => then_congr fun a s => then_congr fun a s => then_congr fun b s => then_congr fun b s => then_congr fun ab s => ?_
  refine then_congr fun c' s => then_congr fun c' s => then_congr fun al s => then_congr fun l s => ?_
  have key : ∀ s, (Then (W.attr "f_locals" f s) R fun l' s => Then (W.test "_ in _" [W.str (cs "self"), l'] s) R fun b s => if b = true then
        Then (W.attr "f_locals" f s) R fun l'' s => Then (W.call "_[_]" [l'', W.str (cs "self")] s) R fun me s =>
          Tries (W.test "hasattr(_, _)" [me, w] s) (fun h s => if h = true then Then (W.text w s) R fun t s => R = (.ok (.inl (W.str (cs "self." ++ t))), s) else R = (.ok (.inr (W.lst l)), s))
            fun e s => if W.isExc "Exception" e = true then R = (.ok (.inr (W.lst l)), s) else R = (.error e, s)
      else R = (.ok (.inr (W.lst l)), s)) ↔ (Then (W.attr "f_locals" f s) R fun l' s => Then (W.test "_ in _" [W.str (cs "self"), l'] s) R fun b s => if b = true then
        Then (W.attr "f_locals" f s) R fun l'' s => Then (W.call "_[_]" [l'', W.str (cs "self")] s) R fun me s =>
          Then (tryX (W.test "hasattr(_, _)" [me, w]) (fun e => if W.isExc "Exception" e = true then some (pure false) else none) s) R fun h s =>
            if h = true then Then (W.text w s) R fun t s => R = (.ok (.inl (W.str (cs "self." ++ t))), s) else R = (.ok (.inr (W.lst l)), s)
      else R = (.ok (.inr (W.lst l)), s)) := fun s => by
    refine then_congr fun _ s => then_congr fun _ s => ite_iff (then_congr fun _ s => then_congr fun me s => ?_) Iff.rfl
    rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    split <;> steps [Bool.false_eq_true, if_false]
  cases c <;> simp only [Bool.false_eq_true, if_false, if_true, key]
theorem bestPass_iff (w : O) (len : Int) (b : Int × O) (x : O) (s : U) (R : Res U α) (k : Int × O → U → Prop) : BestThen W w len b x s R k ↔ Then (bestPass W w len b x s) R k := by
  unfold BestThen bestPass moveCost; steps []; rfl
/-- The search of the names, after what the interpreter finds. -/
def ownBody (n : Nat) (exc w d : O) : M U O := do
  let k ← W.num "len(_)" [d]
  if k > 750 then return W.none
  else
    let len ← W.num "len(_)" [w]
    if len > 40 then return W.none
    else
      let it ← W.call "iter(_)" [d]
      let b ← forX W (bestPass W w len) it n (len, W.none)
      let t ← W.truth b.2
      let a ← if t = true then pure false else W.test "isinstance(_, AttributeError)" [exc]
      let r ← if a = true then tryExc W (do
          let x ← W.call "_check_for_nested_attribute(_, _, _)" [← W.attr "obj" exc, w, d]
          return if (← W.truth x) = true then some x else none)
        else pure none
      match r with
      | some (some x) => return x
      | _ => return b.2
def onBody (n : Nat) (exc w d : O) : M U O := do
  let c ← tryX (do let _ ← W.call "import _suggestions" []; return true) fun e => if W.isExc "ImportError" e = true then some (pure false) else none
  let s ← if c = true then W.call "_suggestions._generate_suggestions(_, _)" [d, w] else pure W.none
  let t ← if c = true then W.truth s else pure false
  if t = true then return s else ownBody W n exc w d
theorem choose_only (n : Nat) : Only (ChooseSteps W n) fun x => choose W n x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  intro ⟨exc, w, d, c⟩ s R; rw [then_run]; unfold ChooseSteps choose maxString; dsimp only
  have h := fun len s k => each_iff W n R d (body := bestPass W w len) (step := fun b x s k => BestThen W w len b x s R k) (fun b x s k => bestPass_iff W w len b x s R k) (len, W.none) s k
  simp only [h, guarded_iff]
  have own : ∀ s, (Then (W.num "len(_)" [d] s) R fun k s => if k > 750 then Ret R W.none s else Then (W.num "len(_)" [w] s) R fun len s => if len > 40 then Ret R W.none s else
      Then (W.call "iter(_)" [d] s) R fun it s => Then (forX W (bestPass W w len) it n (len, W.none) s) R fun b s => Then (W.truth b.2 s) R fun t s => if t = true then Ret R b.2 s else
        Then (W.test "isinstance(_, AttributeError)" [exc] s) R fun a s => if a = true then
          Then (tryExc W (do let x ← W.call "_check_for_nested_attribute(_, _, _)" [← W.attr "obj" exc, w, d]; return if (← W.truth x) = true then some x else none) s) R fun r s =>
            Ret R (match r with | some (some x) => x | _ => b.2) s
        else Ret R b.2 s) ↔ R = ownBody W n exc w d s := fun s => by
    rw [then_run (m := ownBody W n exc w d)]; unfold ownBody
    steps []
    refine then_congr fun k s => ite_iff Iff.rfl (then_congr fun len s => ite_iff Iff.rfl (then_congr fun it s => then_congr fun b s => then_congr fun t s => ?_))
    have last : ∀ (r : Option (Option O)) s, Ret R (match r with | some (some x) => x | _ => b.2) s ↔
        Then ((match r with | some (some x) => pure x | _ => pure b.2 : M U O) s) R fun a s => R = (.ok a, s) := fun r s => by
      rcases r with _ | _ | x <;> steps []
    cases t <;> simp only [Bool.false_eq_true, if_false, if_true]
    · refine then_congr fun a s => ?_
      cases a <;> simp only [Bool.false_eq_true, if_false, if_true]
      exact then_congr fun r s => last r s
  simp only [own]
  have on : ∀ s, (Tries (W.call "import _suggestions" [] s)
    (fun _ s => Then (W.call "_suggestions._generate_suggestions(_, _)" [d, w] s) R fun r s => Then (W.truth r s) R fun t s => if t = true then Ret R r s else R = ownBody W n exc w d s)
    fun e s => if W.isExc "ImportError" e = true then R = ownBody W n exc w d s else Err R e s) ↔ R = onBody W n exc w d s := fun s => by
    rw [then_run (m := onBody W n exc w d)]; unfold onBody; steps [then_try]
    rw [tries_map (g := fun _ => true)]
    refine tries_congr (fun _ s => ?_) fun e s => ?_
    · steps [if_true, ← then_run]
    · split <;> steps [Bool.false_eq_true, if_false, ← then_run]
  simp only [on]
  show _ ↔ Then ((do
    let known ← if c = true then W.test "_ in _" [w, d] else pure false
    if known = true then return w else onBody W n exc w d : M U O) s) R fun a s => R = (.ok a, s)
  cases c <;> steps [Bool.false_eq_true, if_false, if_true, ← then_run]
/-- The part after the name is known. -/
def kindsBody (n : Nat) (exc tb wrong : O) (changed : Bool) : M U O := do
  let go (d : Option (O ⊕ O)) : M U O := match d with
    | none => return W.none
    | some (.inl r) => return r
    | some (.inr d) => choose W n exc wrong d changed
  let a ← W.test "isinstance(_, AttributeError)" [exc]
  if a = true then
    let obj ← W.attr "obj" exc
    go (← tryExc W (do return .inr (← attrNames W n obj tb wrong)))
  else
    let m ← W.test "isinstance(_, ModuleNotFoundError)" [exc]
    if m = true then go (← tryExc W (do return .inr (← moduleNames W n wrong)))
    else
      let i ← W.test "isinstance(_, ImportError)" [exc]
      if i = true then go (← tryExc W (do return .inr (← importNames W n exc wrong)))
      else
        let ne ← W.test "isinstance(_, NameError)" [exc]
        if ne = false then raise (.assertionError "")
        else go (← tryExc W (nameNames W n tb wrong changed))
theorem kinds_iff (n : Nat) (exc tb w : O) (c : Bool) (s : U) (R : Res U O) : KindsSteps W n exc tb w c s R ↔ R = kindsBody W n exc tb w c s := by
  rw [then_run (m := kindsBody W n exc tb w c)]; unfold KindsSteps kindsBody; dsimp only
  have go : ∀ (w : O) (c : Bool) (m : M U (O ⊕ O)) s, (Guarded W m R s fun d s => match d with
      | none => Ret R W.none s
      | some (.inl r) => Ret R r s
      | some (.inr d) => ChooseSteps W n (exc, w, d, c) s R) ↔ Then (tryExc W m s) R fun d s => Then ((match d with
      | none => pure W.none
      | some (.inl r) => pure r
      | some (.inr d) => choose W n exc w d c : M U O) s) R fun a s => R = (.ok a, s) := fun w c m s => by
    rw [guarded_iff]
    refine then_congr fun d s => ?_
    rcases d with _ | r | d
    · dsimp only; steps []
    · dsimp only; steps []
    · exact (choose_only W n (exc, w, d, c) s R).trans then_run
  simp only [go]
  steps []
theorem compute_only (n : Nat) : Only (ComputeSteps W n) fun x => computeSuggestion W n x.1 x.2.1 x.2.2 := by
  intro ⟨exc, tb, w⟩ s R; rw [then_run]; unfold ComputeSteps; dsimp only
  simp only [kinds_iff]
  show _ ↔ Then ((do
    let t ← if W.isNone w = true then pure false else W.test "isinstance(_, str)" [w]
    if t = false then return W.none
    else
      let ascii ← W.truth (← W.call "_.isascii()" [w])
      let p ← if ascii = true then pure (w, false) else (do
        let _ ← W.call "from unicodedata import normalize" []
        let x ← W.call "normalize(_, _)" [W.str (cs "NFKC"), w]
        let c ← W.test "_ != _" [x, w]
        return (if c = true then (x, true) else (w, false) : O × Bool) : M U (O × Bool))
      kindsBody W n exc tb p.1 p.2 : M U O) s) R fun a s => R = (.ok a, s)
  steps [← then_run, if_true]
  refine ite_iff Iff.rfl (then_congr fun t s => ite_iff Iff.rfl (then_congr fun a s => then_congr fun a s => ite_iff Iff.rfl (then_congr fun _ s => then_congr fun x s => then_congr fun c s => ?_)))
  cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
theorem find_iff (c x it : O) (R : Res U O) : ∀ n s, FindThen W c x it R n s ↔ R = findIncompatible.findPass W c x it n s
  | 0, s => Iff.rfl
  | n + 1, s => by
    rw [then_run]; unfold FindThen findIncompatible.findPass add; steps []
    refine then_congr fun e s => ?_
    cases e with
    | none => dsimp only; steps []
    | some e =>
      have ih := fun s => (find_iff c x it R n s).trans then_run
      dsimp only; steps [Bool.false_eq_true, if_false, ih]
      simp only [← then_run]
theorem find_only (n : Nat) : Only (FindSteps W n) (findIncompatible W n) := by
  intro x s R; rw [then_run]; unfold FindSteps findIncompatible item; dsimp only
  simp only [find_iff]
  steps [Bool.false_eq_true, if_false, if_true]
  simp only [← then_run]
  refine then_congr fun _ s => then_congr fun _ s => then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
end
end PyLean.TextLibs.Tb
