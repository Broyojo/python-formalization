import PyLean.TextLibs.Os.Exec

/-! Lib/os.py: the class _Environ (:716-792), getenv and getenvb (:844-869), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def me : V := .meth (cs "self")
def ea (n : String) : M V := getA (cs n) "_Environ"
def HasAttr {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s n "_Environ" y K
theorem hasAttr_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : HasAttr s n y K ↔ y = Then (ea n w s) k := get_iff h
/-- `self.n(v)`, for a function that is kept as an attribute -/
def through (n : String) (v : V) : M V := do let f ← ea n; call "call" [f, v]
def Through (n : String) (v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := HasAttr s n y fun f => On (w.ask "call" [f, v] s) y K
theorem through_iff {n v w s y K} {k : V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : Through n v w s y K ↔ y = Then (through n v w s) k := by
  unfold through; simp only [bind_run, then_then, ask_run]; exact hasAttr_iff fun _ => on_iff h
/-- The KeyError for a key: its text is the repr of a text, None, a bool or an int that can be written; for an object it has the number of the object. -/
def keyError (k : V) : X := builtinX "KeyError" ["LookupError"] (match k with | .obj n => cs "<obj " ++ (Bd.num n ++ cs ">") | k => keyText k)

def envInit (data encodekey decodekey encodevalue decodevalue : V) : M V := do
  puts [(cs "self.encodekey", encodekey), (cs "self.decodekey", decodekey), (cs "self.encodevalue", encodevalue), (cs "self.decodevalue", decodevalue), (cs "self._data", data)]
  return .none
def envGet (key : V) : M V := fun w s => Else ((do let d ← ea "self._data"; let k ← through "self.encodekey" key; call "getitem" [d, k] : M V) w s) ["KeyError"] (fun _ s => (.error (keyError key), s)) fun v s => through "self.decodevalue" v w s
def envSet (key value : V) : M V := do
  let k ← through "self.encodekey" key
  let v ← through "self.encodevalue" value
  let _ ← call "putenv" [k, v]
  let d ← ea "self._data"
  let _ ← call "setitem" [d, k, v]
  return .none
def envDel (key : V) : M V := do
  let k ← through "self.encodekey" key
  let _ ← call "unsetenv" [k]
  fun w s => Else ((do let d ← ea "self._data"; call "delitem" [d, k] : M V) w s) ["KeyError"] (fun _ s => (.error (keyError key), s)) fun _ s => (.ok .none, s)
/-- A generator: what it gives goes to the one who asks, who may do anything before the next one, or throw an exception into it. -/
def envKeys : M V := do
  let d ← ea "self._data"
  let l ← listM (← call "list" [d])
  eachP (fun k => do let v ← through "self.decodekey" k; call "yield" [v]) l
/-- What the body of a generator, or of a generator expression, does: a StopIteration that leaves it is another error. -/
def inGenerator (m : M V) : M V := fun w s => Else (m w s) ["StopIteration"] (fun _ s => (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => (.ok v, s)
def envIter : M V := inGenerator envKeys
def envLen : M V := do let d ← ea "self._data"; call "len" [d]
def reprItems : List V → List T → M V
  | [], acc => return .str (cs "environ({" ++ (List.intercalate (cs ", ") acc ++ cs "})"))
  | x :: l, acc => do
    let (k, v) ← pair x
    let k ← reprM (← through "self.decodekey" k)
    let v ← reprM (← through "self.decodevalue" v)
    reprItems l (acc ++ [k ++ (cs ": " ++ v)])
def envRepr : M V := do let d ← ea "self._data"; let l ← listM (← call "items" [d]); inGenerator (reprItems l [])
def envCopy : M V := call "dict" [me]
def envSetdefault (key value : V) : M V := do
  if (← call "in" [key, me]).truth = true then call "self.__getitem__" [key]
  else do let _ ← call "self.__setitem__" [key, value]; call "self.__getitem__" [key]
def envIor (other : V) : M V := do let _ ← call "self.update" [other]; return me
/-- `dict(a)`, and then b in it, if other is a Mapping -/
def merged (other a b : V) : M V := do
  if (← call "isinstance" [other, .meth (cs "Mapping")]).truth = true then do let n ← call "dict" [a]; let _ ← call "update" [n, b]; return n
  else return .meth (cs "NotImplemented")
def envOr (other : V) : M V := merged other me other
def envRor (other : V) : M V := merged other other me
def envClear : M V := do let _ ← call "_clearenv"; let d ← ea "self._data"; let _ ← call "clear" [d]; return .none
def getenv (key default : V) : M V := do let e ← nameM "environ"; call "get" [e, key, default]
def getenvb (key default : V) : M V := do let e ← nameM "environb"; call "get" [e, key, default]
def getenvA (key : V) (default : Option V) : M V := getenv key (dflt default .none)
def getenvbA (key : V) (default : Option V) : M V := getenvb key (dflt default .none)

/-- The five attributes are what is given, and nothing else changes. -/
def EnvInitAt (d ek dk ev dv : V) (s : S) (y : R V) : Prop := ∃ s', y = (.ok .none, s') ∧ s'.log = s.log ∧ s'.attrs (cs "self._data") = some d ∧ s'.attrs (cs "self.encodekey") = some ek ∧ s'.attrs (cs "self.decodekey") = some dk ∧ s'.attrs (cs "self.encodevalue") = some ev ∧ s'.attrs (cs "self.decodevalue") = some dv ∧
  ∀ n, n ∉ ["self._data", "self.encodekey", "self.decodekey", "self.encodevalue", "self.decodevalue"].map cs → s'.attrs n = s.attrs n
theorem envInit_law {d ek dk ev dv w s} : EnvInitAt d ek dk ev dv s (envInit d ek dk ev dv w s) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n h => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [S.put, h1, h2, h3, h4, h5]
/-- A KeyError of the table, and of encodekey too, is one for the key that was given. -/
def EnvGetAt (key : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x => HasAttr s "self._data" x fun d => Through "self.encodekey" key w s x fun k s => x = w.ask "getitem" [d, k] s) ["KeyError"] y (fun _ s => y = (.error (keyError key), s)) fun v s => HasAttr s "self.decodevalue" y fun f => y = w.ask "call" [f, v] s
theorem envGet_iff {k w s y} : EnvGetAt k w s y ↔ y = envGet k w s := by
  unfold envGet; simp only [bind_run]
  exact tried_iff (fun _ => hasAttr_iff fun _ => through_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun v s => by unfold through; rw [bind_run]; exact hasAttr_iff fun _ => Iff.rfl
/-- Key and value are encoded, then given to putenv, and only when this comes back to the table. -/
def EnvSetAt (key value : V) (w : World) (s : S) (y : R V) : Prop := Through "self.encodekey" key w s y fun k s => Through "self.encodevalue" value w s y fun v s => On (w.ask "putenv" [k, v] s) y fun _ s => HasAttr s "self._data" y fun d => On (w.ask "setitem" [d, k, v] s) y fun _ s => y = (.ok .none, s)
theorem envSet_iff {k v w s y} : EnvSetAt k v w s y ↔ y = envSet k v w s := by
  unfold envSet; simp only [bind_run, ask_run]
  exact through_iff fun _ _ => through_iff fun _ _ => on_iff fun _ _ => hasAttr_iff fun _ => on_iff fun _ _ => Iff.rfl
/-- unsetenv comes before the table; a KeyError of the table is one for the key that was given. -/
def EnvDelAt (key : V) (w : World) (s : S) (y : R V) : Prop := Through "self.encodekey" key w s y fun k s => On (w.ask "unsetenv" [k] s) y fun _ s => Tried (fun x => HasAttr s "self._data" x fun d => x = w.ask "delitem" [d, k] s) ["KeyError"] y (fun _ s => y = (.error (keyError key), s)) fun _ s => y = (.ok .none, s)
theorem envDel_iff {k w s y} : EnvDelAt k w s y ↔ y = envDel k w s := by
  unfold envDel; simp only [bind_run, ask_run]
  exact through_iff fun _ _ => on_iff fun _ _ => tried_iff (fun _ => hasAttr_iff fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- P says how the body of a generator ends; a StopIteration of it is a RuntimeError for the one who asks. -/
def Generated (P : R V → Prop) (y : R V) : Prop := Tried P ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => y = (.ok v, s)
theorem generated_iff {P : R V → Prop} {m : M V} {w s y} (h : ∀ x, P x ↔ x = m w s) : Generated P y ↔ y = inGenerator m w s := tried_iff h (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- The keys are those that the table has at the first question; each is decoded when its turn comes. -/
def EnvKeysAt (w : World) (s : S) (y : R V) : Prop := HasAttr s "self._data" y fun d => On (w.ask "list" [d] s) y fun l s => IsList l s y fun l => Every (fun k s x => Through "self.decodekey" k w s x fun v s => x = w.ask "yield" [v] s) y l s
def EnvIterAt (w : World) (s : S) (y : R V) : Prop := Generated (EnvKeysAt w s) y
theorem envIter_iff {w s y} : EnvIterAt w s y ↔ y = envIter w s := by
  refine generated_iff fun y => ?_
  unfold envKeys; simp only [bind_run, ask_run]
  exact hasAttr_iff fun _ => on_iff fun _ _ => isList_iff fun _ => every_iff (w := w) (f := fun k => do let v ← through "self.decodekey" k; call "yield" [v]) (fun _ _ _ => by simp only [bind_run, ask_run]; exact through_iff fun _ _ => Iff.rfl) _ _
def EnvLenAt (w : World) (s : S) (y : R V) : Prop := HasAttr s "self._data" y fun d => y = w.ask "len" [d] s
theorem envLen_iff {w s y} : EnvLenAt w s y ↔ y = envLen w s := hasAttr_iff fun _ => Iff.rfl
/-- acc has the texts of the items before: the repr of the decoded key, a colon and a blank, and the repr of the decoded value. -/
def ReprItems (w : World) (y : R V) : List V → List T → S → Prop
  | [], acc, s => y = (.ok (.str (cs "environ({" ++ (List.intercalate (cs ", ") acc ++ cs "})"))), s)
  | x :: l, acc, s => IsPair x s y fun k v => Through "self.decodekey" k w s y fun k s => Repr k w s y fun k s => Through "self.decodevalue" v w s y fun v s => Repr v w s y fun v s => ReprItems w y l (acc ++ [k ++ (cs ": " ++ v)]) s
theorem reprItems_iff {w y} : ∀ l acc s, ReprItems w y l acc s ↔ y = reprItems l acc w s
  | [], _, _ => Iff.rfl
  | x :: l, acc, s => by
    unfold ReprItems reprItems; simp only [bind_run]
    exact isPair_iff (k := fun p s => Then (through "self.decodekey" p.1 w s) fun a s => Then (reprM a w s) fun k s => Then (through "self.decodevalue" p.2 w s) fun a s => Then (reprM a w s) fun v s => reprItems l (acc ++ [k ++ (cs ": " ++ v)]) w s) fun _ _ =>
      through_iff fun _ _ => repr_iff fun _ _ => through_iff fun _ _ => repr_iff fun _ _ => reprItems_iff _ _ _
/-- The items are asked for outside of the generator expression, and all else of them is done in it. -/
def EnvReprAt (w : World) (s : S) (y : R V) : Prop := HasAttr s "self._data" y fun d => On (w.ask "items" [d] s) y fun l s => IsList l s y fun l => Generated (fun x => ReprItems w x l [] s) y
theorem envRepr_iff {w s y} : EnvReprAt w s y ↔ y = envRepr w s := by
  unfold envRepr; simp only [bind_run, ask_run]; exact hasAttr_iff fun _ => on_iff fun _ _ => isList_iff fun _ => generated_iff fun _ => reprItems_iff _ _ _
def EnvSetdefaultAt (key value : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "in" [key, me] s) y fun b s => (b.truth = true → y = w.ask "self.__getitem__" [key] s) ∧ (¬b.truth = true → On (w.ask "self.__setitem__" [key, value] s) y fun _ s => y = w.ask "self.__getitem__" [key] s)
theorem envSetdefault_iff {k v w s y} : EnvSetdefaultAt k v w s y ↔ y = envSetdefault k v w s := by
  unfold envSetdefault; simp only [bind_run, ask_run, ite_run]; exact on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)
def EnvIorAt (other : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.update" [other] s) y fun _ s => y = (.ok me, s)
theorem envIor_iff {o w s y} : EnvIorAt o w s y ↔ y = envIor o w s := by unfold envIor; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- A new dict of a, in which b is put: the values of b count where both have a key. -/
def Merged (other a b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [other, .meth (cs "Mapping")] s) y fun m s => (m.truth = true → On (w.ask "dict" [a] s) y fun n s => On (w.ask "update" [n, b] s) y fun _ s => y = (.ok n, s)) ∧ (¬m.truth = true → y = (.ok (.meth (cs "NotImplemented")), s))
theorem merged_iff {o a b w s y} : Merged o a b w s y ↔ y = merged o a b w s := by
  unfold merged; simp only [bind_run, ask_run, ite_run]; exact on_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
def EnvClearAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "_clearenv" [] s) y fun _ s => HasAttr s "self._data" y fun d => On (w.ask "clear" [d] s) y fun _ s => y = (.ok .none, s)
theorem envClear_iff {w s y} : EnvClearAt w s y ↔ y = envClear w s := by unfold envClear; simp only [bind_run, ask_run]; exact on_iff fun _ _ => hasAttr_iff fun _ => on_iff fun _ _ => Iff.rfl
def EnvAskAt (n : String) (key default : V) (w : World) (s : S) (y : R V) : Prop := OfName s n y fun e => y = w.ask "get" [e, key, default] s
theorem getenv_iff {k d w s y} : EnvAskAt "environ" k d w s y ↔ y = getenv k d w s := ofName_iff fun _ => Iff.rfl
theorem getenvb_iff {k d w s y} : EnvAskAt "environb" k d w s y ↔ y = getenvb k d w s := ofName_iff fun _ => Iff.rfl

/-! ### The laws for any function -/
def EnvInitLaw (p : V → V → V → V → V → M V) : Prop := ∀ d ek dk ev dv w s, EnvInitAt d ek dk ev dv s (p d ek dk ev dv w s)
def EnvGetLaw (p : V → M V) : Prop := ∀ k w s, EnvGetAt k w s (p k w s)
def EnvSetLaw (p : V → V → M V) : Prop := ∀ k v w s, EnvSetAt k v w s (p k v w s)
def EnvDelLaw (p : V → M V) : Prop := ∀ k w s, EnvDelAt k w s (p k w s)
def EnvIterLaw (p : M V) : Prop := ∀ w s, EnvIterAt w s (p w s)
def EnvLenLaw (p : M V) : Prop := ∀ w s, EnvLenAt w s (p w s)
def EnvReprLaw (p : M V) : Prop := ∀ w s, EnvReprAt w s (p w s)
def EnvCopyLaw (p : M V) : Prop := ∀ w s, p w s = w.ask "dict" [me] s
def EnvSetdefaultLaw (p : V → V → M V) : Prop := ∀ k v w s, EnvSetdefaultAt k v w s (p k v w s)
def EnvIorLaw (p : V → M V) : Prop := ∀ o w s, EnvIorAt o w s (p o w s)
def EnvOrLaw (p : V → M V) : Prop := ∀ o w s, Merged o me o w s (p o w s)
def EnvRorLaw (p : V → M V) : Prop := ∀ o w s, Merged o o me w s (p o w s)
def EnvClearLaw (p : M V) : Prop := ∀ w s, EnvClearAt w s (p w s)
def GetenvLaw (p : V → Option V → M V) : Prop := ∀ k x d, Arg x .none d → ∀ w s, EnvAskAt "environ" k d w s (p k x w s)
def GetenvbLaw (p : V → Option V → M V) : Prop := ∀ k x d, Arg x .none d → ∀ w s, EnvAskAt "environb" k d w s (p k x w s)
def EnvHere : Prop := EnvInitLaw envInit ∧ EnvGetLaw envGet ∧ EnvSetLaw envSet ∧ EnvDelLaw envDel ∧ EnvIterLaw envIter ∧ EnvLenLaw envLen ∧ EnvReprLaw envRepr ∧ EnvCopyLaw envCopy ∧ EnvSetdefaultLaw envSetdefault ∧ EnvIorLaw envIor ∧ EnvOrLaw envOr ∧ EnvRorLaw envRor ∧ EnvClearLaw envClear ∧ GetenvLaw getenvA ∧ GetenvbLaw getenvbA
theorem envHere : EnvHere := ⟨fun _ _ _ _ _ _ _ => envInit_law, fun _ _ _ => envGet_iff.2 rfl, fun _ _ _ _ => envSet_iff.2 rfl, fun _ _ _ => envDel_iff.2 rfl, fun _ _ => envIter_iff.2 rfl, fun _ _ => envLen_iff.2 rfl, fun _ _ => envRepr_iff.2 rfl, fun _ _ => rfl, fun _ _ _ _ => envSetdefault_iff.2 rfl,
  fun _ _ _ => envIor_iff.2 rfl, fun _ _ _ => merged_iff.2 rfl, fun _ _ _ => merged_iff.2 rfl, fun _ _ => envClear_iff.2 rfl, fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact getenv_iff.2 rfl, fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact getenvb_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
