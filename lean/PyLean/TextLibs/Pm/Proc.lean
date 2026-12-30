import PyLean.TextLibs.Pm.Names

/-! Lib/platform.py: _win32_ver's neighbours that ask for the machine and the processor (_get_machine_win32, _Processor), the class uname_result, _mac_ver_xml, mac_ver, ios_ver, android_ver, _platform, _parse_args and _main, in the frame of Pdb/Out.lean

A function of the module that another one calls is a call under its name, which may give or raise anything. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### What the functions share -/
/-- `v[n]` for a fixed n: a character of a text, a number of bytes or a bytearray, the value of a dict under n; the rest is as in itemOf. -/
def rangeOf (kind : String) : X := builtinX "IndexError" ["LookupError"] (cs (kind ++ "index out of range"))
def nthM (v : V) (n : Nat) : M V :=
  onSome (textOf v) (fun t => onSome t[n]? (fun c => return .str [c]) (raise (rangeOf "string "))) <|
  onSome (rawOf v) (fun t => onSome t[n]? (fun c => return .int c) (raise (if v = bytesV t then rangeOf "" else rangeOf "bytearray "))) <|
  onSome (pairsOf v) (fun l => match findBy (fun q => Dt.Ut.keyEq q (.int n)) l with | some x => return x | none => raise (keyX n)) (itemOf v (.int n))
def NthAt (v : V) (n : Nat) (w : World) (s : S) (y : R V) : Prop :=
  OnSome (textOf v) (fun t => OnSome t[n]? (fun c => y = (.ok (.str [c]), s)) (y = (.error (rangeOf "string "), s))) <|
  OnSome (rawOf v) (fun t => OnSome t[n]? (fun c => y = (.ok (.int c), s)) (y = (.error (if v = bytesV t then rangeOf "" else rangeOf "bytearray "), s))) <|
  OnSome (pairsOf v) (fun l => FindBy (fun q => Dt.Ut.KeyEq q (.int n)) l (fun x => y = (.ok x, s)) (y = (.error (keyX n), s))) (ItemOfAt v (.int n) w s y)
theorem nth_iff {v n w s y} : NthAt v n w s y ↔ y = nthM v n w s :=
  onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) <| onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) <| onSome_iff (fun l => by
    refine (findBy_iff (fun _ => Dt.Ut.keyEq_iff) (p := fun x => (.ok x, s)) (q := (.error (keyX n), s)) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findBy (fun q => Dt.Ut.keyEq q (.int n)) l <;> rfl) itemOf_iff
/-- os.environ of Windows has its names in capitals and puts the name that is asked for into capitals as well (`encodekey`, Lib/os.py:803-810). The state says whether it does. -/
def envFolds (s : S) : Prop := s.attrs (cs "os.environ folds names") = some (.bool true)
instance {s} : Decidable (envFolds s) := inferInstanceAs (Decidable (_ = _))
def capital (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
/-- The name under which os.environ looks for a name of the source, which is all ASCII -/
def envName (name : String) (s : S) : V := if envFolds s then .str ((cs name).map capital) else st name
def EnvName (name : String) (s : S) (k : V) : Prop := (envFolds s → k = .str ((cs name).map fun c => if 97 ≤ c ∧ c ≤ 122 then c - 32 else c)) ∧ (¬envFolds s → k = st name)
theorem envName_iff {n s k} : EnvName n s k ↔ k = envName n s := by
  unfold EnvName envName; by_cases h : envFolds s
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun n => absurd n h, fun _ => q⟩⟩
/-- `os.environ.get(name, default)`, for names and values that are texts -/
def envGet (name : String) (d : V) : M V := do let e ← glob "os.environ"; onSome (pairsOf e) (fun l => fun _ s => (.ok ((l.lookup (envName name s)).getD d), s)) (raise badShape)
def EnvGet (name : String) (d : V) (s : S) (y : R V) : Prop := Glob s "os.environ" y fun e => OnSome (pairsOf e) (fun l => ∀ k, EnvName name s k → FindBy (· = k) l (fun v => y = (.ok v, s)) (y = (.ok d, s))) (y = (.error badShape, s))
theorem lookup_find {k : V} : ∀ l : List (V × V), l.lookup k = findBy (fun x => decide (x = k)) l
  | [] => rfl
  | p :: l => by
    unfold findBy; rw [List.lookup_cons, List.find?_cons]
    by_cases h : p.1 = k
    · simp [h]
    · have : (k == p.1) = false := by simpa using fun e : k = p.1 => h e.symm
      rw [this]; simp only [h, decide_false]; exact lookup_find l
theorem envGet_iff {n d w s y} : EnvGet n d s y ↔ y = envGet n d w s := by
  unfold envGet; rw [bind_run]
  refine glob_iff fun _ => onSome_iff (fun l => ?_) Iff.rfl
  simp only [envName_iff, forall_eq]
  refine (findBy_iff (b := fun x => decide (x = envName n s)) (fun _ => decide_eq_true_iff.symm) (p := fun v => (.ok v, s)) (q := (.ok d, s)) (fun _ => Iff.rfl) Iff.rfl l).trans ?_
  show _ ↔ y = (.ok ((l.lookup (envName n s)).getD d), s)
  rw [lookup_find]; cases findBy (fun x => decide (x = envName n s)) l <;> exact Iff.rfl
/-- `[a, *_] = v`: one value and then all the others; the rest of an iterator is taken by list(), which asks for its iterator again. -/
def noneX : X := builtinX "ValueError" [] (cs "not enough values to unpack (expected at least 1, got 0)")
def starOne (n : Nat) (v : V) : M V := match seqOf v with
  | some [] => raise noneX
  | some (a :: _) => return a
  | none => if known v = true then raise (noUnpack v) else do
    let it ← call "iter" [v]
    let a ← (fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.error noneX, s)) fun a s => (.ok a, s) : M V)
    let it ← call "iter" [it]
    let _ ← forNext it (fun _ n => return n) n ()
    return a
def StarOne (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := (seqOf v = some [] → y = (.error noneX, s)) ∧ (∀ a l, seqOf v = some (a :: l) → y = (.ok a, s)) ∧ (seqOf v = none →
  (known v = true → y = (.error (noUnpack v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.error noneX, s)) fun a s =>
    On (w.ask "iter" [it] s) y fun it s => Got (ForNext it (fun _ _ s z => z = (.ok (), s)) w n () s) y fun _ s => y = (.ok a, s)))
theorem starOne_iff {n v w s y} : StarOne n v w s y ↔ y = starOne n v w s := by
  unfold StarOne starOne
  rcases seqOf v with _ | ⟨_ | ⟨a, l⟩⟩
  · refine Iff.trans ⟨fun q => q.2.2 rfl, fun q => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ => q⟩⟩ ?_
    dsimp only; rw [ite_run]
    refine if_iff Iff.rfl ?_
    simp only [bind_run]
    refine on_iff fun it s => ?_
    refine (or_iff (g := fun _ s => (.error noneX, s)) (fun _ _ => Iff.rfl) fun a s => on_iff fun it s => got_iff (r := forNext it (fun _ n => return n) n () w s) (fun _ => forNext_iff (w := w) (body := fun _ n => return n) (fun _ _ _ _ => Iff.rfl) _ _ _ _) (k := fun _ s => (.ok a, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    rcases w.ask "next" [it] s with ⟨e | a, s⟩
    · unfold Else; dsimp only; split <;> rfl
    · rfl
  · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ _ e => (by cases e), fun e => (by cases e)⟩⟩
  · exact ⟨fun q => q.2.1 a l rfl, fun q => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact q), fun e => (by cases e)⟩⟩
theorem starOne_le {n v} : Le (starOne n v) (starOne (n + 1) v) := by
  unfold starOne; rcases seqOf v with _ | ⟨_ | ⟨a, l⟩⟩
  · exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forNext_le _ _) fun _ => le_refl _)
  · exact le_refl _
  · exact le_refl _
/-- A new object of a class that namedtuple() has made: its class and its members. A wrong number of members is the TypeError of __new__. -/
def quoted (n : String) : T := 39 :: (cs n ++ [39])
def andAll : List String → T | [] => [] | [a] => quoted a | [a, b] => quoted a ++ (cs " and " ++ quoted b) | a :: l => quoted a ++ (cs ", " ++ andRest l)
where andRest : List String → T | [] => [] | [a] => cs "and " ++ quoted a | a :: l => quoted a ++ (cs ", " ++ andRest l)
def missingX (base : String) (l : List String) : X := typeX (cs (base ++ ".__new__() missing ") ++ (Bd.num l.length ++ (cs (if l.length = 1 then " required positional argument: " else " required positional arguments: ") ++ andAll l)))
def tooX (base : String) (n k : Nat) : X := typeX (cs (base ++ ".__new__() takes ") ++ (Bd.num ((n : Int) + 1) ++ (cs " positional arguments but " ++ (Bd.num ((k : Int) + 1) ++ cs " were given"))))
def record (base : String) (fields : List String) (l : List V) (made : V) : M V := if l.length < fields.length then raise (missingX base (fields.drop l.length)) else if fields.length < l.length then raise (tooX base fields.length l.length) else return made
def Record (base : String) (fields : List String) (l : List V) (made : V) (s : S) (y : R V) : Prop := (l.length < fields.length → y = (.error (missingX base (fields.drop l.length)), s)) ∧ (¬l.length < fields.length →
  (fields.length < l.length → y = (.error (tooX base fields.length l.length), s)) ∧ (¬fields.length < l.length → y = (.ok made, s)))
theorem record_iff {b f l m w s y} : Record b f l m s y ↔ y = record b f l m w s := by unfold record; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)

/-! ### _get_machine_win32 (:792-817) -/
def machines : List V := [st "x86", st "MIPS", st "Alpha", st "PowerPC", .none, st "ARM", st "ia64", .none, .none, st "AMD64", .none, .none, st "ARM64"]
def fromEnv : M V := do let a ← envGet "PROCESSOR_ARCHITEW6432" (st ""); ifV a (return a) (envGet "PROCESSOR_ARCHITECTURE" (st ""))
def FromEnv (w : World) (s : S) (y : R V) : Prop := Got (EnvGet "PROCESSOR_ARCHITEW6432" (st "") s) y fun a s => IfV a w s y (fun s => y = (.ok a, s)) fun s => EnvGet "PROCESSOR_ARCHITECTURE" (st "") s y
theorem fromEnv_iff {w s y} : FromEnv w s y ↔ y = fromEnv w s := by unfold fromEnv; rw [bind_run]; exact got_iff (fun _ => envGet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => envGet_iff
def wmiArch (n : Nat) : M V := do let g ← call "_wmi_query" [st "CPU", st "Architecture"]; starOne n g
def nameOfArch (a : V) : M V := do let i ← intE a; itemOf (V.list machines) i
def machine32 (n : Nat) : M V := fun w s => Else (wmiArch n w s) ["OSError"] (fun _ s => fromEnv w s) fun a s => Else (nameOfArch a w s) ["ValueError", "IndexError"] (fun _ s => fromEnv w s) fun a s => ifV a (return a) fromEnv w s
/-- The first value that _wmi_query('CPU', 'Architecture') gives, as an int and an index in the list of 13; a negative one counts from the end. An OSError of the query, a ValueError or an IndexError of what follows, and None or '' in the list, lead to the two variables of the environment. -/
def Machine32At (n : Nat) (w : World) (s : S) (y : R V) : Prop := Tried (fun x => On (w.ask "_wmi_query" [st "CPU", st "Architecture"] s) x fun g s => StarOne n g w s x) ["OSError"] y (fun _ s => FromEnv w s y) fun a s =>
  Tried (fun x => Got (IntE a w s) x fun i s => ItemOfAt (V.list machines) i w s x) ["ValueError", "IndexError"] y (fun _ s => FromEnv w s y) fun a s => IfV a w s y (fun s => y = (.ok a, s)) fun s => FromEnv w s y
theorem machine32_iff {n w s y} : Machine32At n w s y ↔ y = machine32 n w s := by
  refine tried_iff (fun _ => ?_) (fun _ _ => fromEnv_iff) fun _ _ => tried_iff (fun _ => ?_) (fun _ _ => fromEnv_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => fromEnv_iff
  · unfold wmiArch; rw [bind_run]; exact on_iff fun _ _ => starOne_iff
  · unfold nameOfArch; rw [bind_run]; exact got_iff (fun _ => intE_iff) fun _ _ => itemOf_iff
theorem le_else {α β : Type} {p p' : M α} {c} {g g' : X → M β} {k k' : α → M β} (hc : ¬c.any fuelX.is = true) (h1 : Le p p') (h2 : ∀ e, Le (g e) (g' e)) (h3 : ∀ a, Le (k a) (k' a)) :
    Le (fun w s => Else (p w s) c (fun e s => g e w s) fun a s => k a w s) (fun w s => Else (p' w s) c (fun e s => g' e w s) fun a s => k' a w s) := by
  intro w s q
  have hp : (p w s).1 ≠ .error fuelX := fun e => by
    apply q; rcases h : p w s with ⟨x | a, t⟩
    · rw [h] at e; cases e; show (Else (p w s) c _ _).1 = _; rw [h]; unfold Else; dsimp only; rw [if_neg hc]
    · rw [h] at e; cases e
  dsimp only at q ⊢; rw [h1 w s hp]
  rcases h : p w s with ⟨x | a, t⟩
  · rw [h] at q; dsimp only [Else] at q ⊢; split
    · rename_i hx; rw [if_pos hx] at q; exact h2 _ _ _ q
    · rfl
  · rw [h] at q; exact h3 _ _ _ q
theorem machine32_settled : Settled machine32 := settled fun _ => le_else (by decide) (le_bind (le_refl _) fun _ => starOne_le) (fun _ => le_refl _) fun _ => le_refl _

/-! ### _Processor (:820-867) -/
/-- `getattr(cls, f'get_{sys.platform}', cls.from_subprocess)`: the class has three such names. -/
def getProc : M V := do
  let p ← glob "sys.platform"
  let v ← call (if p = st "win32" then "_Processor.get_win32" else if p = st "OpenVMS" then "_Processor.get_OpenVMS" else if p = st "ios" then "_Processor.get_ios" else "_Processor.from_subprocess")
  ifV v (return v) (return st "")
def GetProcAt (w : World) (s : S) (y : R V) : Prop := Glob s "sys.platform" y fun p => ∀ f : String, (p = st "win32" → f = "_Processor.get_win32") → (p = st "OpenVMS" → f = "_Processor.get_OpenVMS") → (p = st "ios" → f = "_Processor.get_ios") →
  ((∀ n ∈ ["win32", "OpenVMS", "ios"], p ≠ st n) → f = "_Processor.from_subprocess") → On (w.ask f [] s) y fun v s => IfV v w s y (fun s => y = (.ok v, s)) fun s => y = (.ok (st ""), s)
theorem getProc_iff {w s y} : GetProcAt w s y ↔ y = getProc w s := by
  unfold getProc; rw [bind_run]
  refine glob_iff fun p => ?_
  have h : ∀ f : String, On (w.ask f [] s) y (fun v s => IfV v w s y (fun s => y = (.ok v, s)) fun s => y = (.ok (st ""), s)) ↔ y = (do let v ← call f; ifV v (return v) (return st "") : M V) w s := fun f => by
    rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
  simp only [h]
  have d1 : st "win32" ≠ st "OpenVMS" := by decide
  have d2 : st "win32" ≠ st "ios" := by decide
  have d3 : st "OpenVMS" ≠ st "ios" := by decide
  by_cases h1 : p = st "win32"
  · subst h1; simp [d1, d2]
  by_cases h2 : p = st "OpenVMS"
  · subst h2; simp [d1.symm, d3]
  by_cases h3 : p = st "ios"
  · subst h3; simp [d2.symm, d3.symm]
  · simp [h1, h2, h3]
def getWin32 : M V := fun w s => Else ((do let g ← call "_wmi_query" [st "CPU", st "Manufacturer", st "Caption"]; unpack2 g : M (V × V)) w s) ["OSError"]
  (fun _ s => (do let m ← call "_get_machine_win32"; envGet "PROCESSOR_IDENTIFIER" m : M V) w s) fun p s => (do let a ← fmt p.2; let b ← fmt p.1; return .str (a ++ (cs ", " ++ b)) : M V) w s
/-- The caption, a comma and the maker; for an OSError of the query, or of what it gives, the variable of the environment, for which the machine is asked first as the default. -/
def GetWin32At (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R (V × V) => On (w.ask "_wmi_query" [st "CPU", st "Manufacturer", st "Caption"] s) x fun g s => Unpack2 g w s x fun a b s => x = (.ok (a, b), s)) ["OSError"] y
  (fun _ s => On (w.ask "_get_machine_win32" [] s) y fun m s => EnvGet "PROCESSOR_IDENTIFIER" m s y) fun p s => Fmt p.2 w s y fun a s => Fmt p.1 w s y fun b s => y = (.ok (.str (a ++ (cs ", " ++ b))), s)
theorem getWin32_iff {w s y} : GetWin32At w s y ↔ y = getWin32 w s := by
  refine tried_iff (fun x => ?_) (fun _ _ => ?_) fun _ _ => ?_
  · rw [bind_run]; refine on_iff fun g s => (unpack2_iff (k := fun p s => (.ok p, s)) fun _ _ _ => Iff.rfl).trans (iff_of_eq (congrArg (x = ·) ?_)); rcases unpack2 g w s with ⟨_ | _, _⟩ <;> rfl
  · rw [bind_run]; exact on_iff fun _ _ => envGet_iff
  · simp only [bind_run]; exact fmt_iff fun _ _ => fmt_iff fun _ _ => Iff.rfl
def getVMS : M V := importing "vms_lib" (return .none) do
  let (_, n) ← unpack2 (← call "vms_lib.getsyi" [st "SYI$_CPU", .int 0])
  let b ← cmpM .ge n (.int 128)
  ifV b (return st "Alpha") (return st "VAX")
def GetVMSAt (w : World) (s : S) (y : R V) : Prop := Importing "vms_lib" w s y (fun s => y = (.ok .none, s)) fun s => On (w.ask "vms_lib.getsyi" [st "SYI$_CPU", .int 0] s) y fun p s => Unpack2 p w s y fun _ n s =>
  Got (CmpAt .ge n (.int 128) w s) y fun b s => IfV b w s y (fun s => y = (.ok (st "Alpha"), s)) fun s => y = (.ok (st "VAX"), s)
theorem getVMS_iff {w s y} : GetVMSAt w s y ↔ y = getVMS w s := importing_iff (fun _ => Iff.rfl) fun _ => by
  simp only [bind_run]; exact on_iff fun _ _ => unpack2_iff fun _ _ _ => by dsimp only; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def simulator : T := cs "simulator"
def getIos : M V := do
  let m ← glob "sys.implementation._multiarch"
  onSome (textOf m) (fun t => if simulator <:+ t then do let u ← call "os.uname"; method ".machine" u [] else return st "arm64") (raise badShape)
def GetIosAt (w : World) (s : S) (y : R V) : Prop := Glob s "sys.implementation._multiarch" y fun m => OnSome (textOf m) (fun t => ((∃ a, t = a ++ cs "simulator") → On (w.ask "os.uname" [] s) y fun u s => Method ".machine" u [] [] w s y) ∧
  (¬(∃ a, t = a ++ cs "simulator") → y = (.ok (st "arm64"), s))) (y = (.error badShape, s))
theorem getIos_iff {w s y} : GetIosAt w s y ↔ y = getIos w s := by
  unfold getIos; rw [bind_run]
  refine glob_iff fun _ => onSome_iff (fun t => ?_) Iff.rfl
  have e : (∃ a, t = a ++ cs "simulator") ↔ simulator <:+ t := ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  rw [e, ite_run]; exact if_iff (by rw [bind_run]; exact on_iff fun _ _ => method_iff) Iff.rfl
def unameArgs : List V := [V.list [st "uname", st "-p"]]
def unameKw : List (T × V) := [(cs "stderr", cls "subprocess.DEVNULL"), (cs "text", .bool true), (cs "encoding", st "utf8")]
def fromSub : M V := importing "subprocess" (return .none) (tryX (do let o ← call "subprocess.check_output" unameArgs unameKw; stripE o) ["OSError", "CalledProcessError"] fun _ => return .none)
def FromSubAt (w : World) (s : S) (y : R V) : Prop := Importing "subprocess" w s y (fun s => y = (.ok .none, s)) fun s => Tried (fun x => On (w.ask "subprocess.check_output" [V.list [st "uname", st "-p"]] s
  [(cs "stderr", cls "subprocess.DEVNULL"), (cs "text", .bool true), (cs "encoding", st "utf8")]) x fun o s => StripE o w s x) ["OSError", "CalledProcessError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem fromSub_iff {w s y} : FromSubAt w s y ↔ y = fromSub w s := importing_iff (fun _ => Iff.rfl) fun _ => by
  rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => stripE_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### uname_result (:876-917)

The state has the five members of the tuple under "self", and the processor under "self.processor" when it is in the __dict__ of self. -/
def fiveOf : M (List V) := do let v ← glob "self"; onSome (listOf v) (fun l => return l) (raise badShape)
def FiveOf {β : Type} (s : S) (y : R β) (K : List V → Prop) : Prop := Glob s "self" y fun v => OnSome (listOf v) K (y = (.error badShape, s))
theorem fiveOf_iff {β : Type} {w s} {y : R β} {K : List V → Prop} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : FiveOf s y K ↔ y = Then (fiveOf w s) k := by
  unfold fiveOf; rw [bind_run, then_then]; exact glob_iff fun _ => onSome_then h Iff.rfl
/-- The body of processor -/
def procBody : M V := do let v ← call "_Processor.get"; blankOf v
def ProcBodyAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "_Processor.get" [] s) y fun v s => BlankAt v w s y
theorem procBody_iff {w s y} : ProcBodyAt w s y ↔ y = procBody w s := by unfold procBody; rw [bind_run]; exact on_iff fun _ _ => blankOf_iff
/-- `self.processor`, a cached_property: what is in the __dict__, or what the body gives, which is then in the __dict__. An error is not kept. -/
def proc : M V := fun w s => match s.attrs (cs "self.processor") with | some v => (.ok v, s) | none => Then (procBody w s) fun v s => (.ok v, s.put [(cs "self.processor", v)])
def ProcAt (w : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs "self.processor")) (fun v => y = (.ok v, s)) (Got (ProcBodyAt w s) y fun v s => y = (.ok v, s.put [(cs "self.processor", v)]))
theorem proc_iff {w s y} : ProcAt w s y ↔ y = proc w s := by
  unfold ProcAt proc OnSome
  cases s.attrs (cs "self.processor") with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ (got_iff (fun _ => procBody_iff) fun _ _ => Iff.rfl)
/-- All that `self` gives when it is gone through: the five and the processor -/
def sixOf : M (List V) := do let l ← fiveOf; let p ← proc; return l ++ [p]
def SixOf (w : World) (s : S) (y : R V) (K : List V → S → Prop) : Prop := FiveOf s y fun l => Got (ProcAt w s) y fun p s => K (l ++ [p]) s
theorem sixOf_iff {w s y} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ l s, K l s ↔ y = k l s) : SixOf w s y K ↔ y = Then (sixOf w s) k := by
  unfold sixOf; simp only [bind_run, then_then]; exact fiveOf_iff fun _ => got_iff (fun _ => proc_iff) fun _ _ => h _ _
/-- An iterator that is new and gives the members of l in their order -/
def iterV (l : List V) : V := V.list [cls "iterator", V.list l]
def iterU : M V := do let l ← sixOf; return iterV l
def IterUAt (w : World) (s : S) (y : R V) : Prop := SixOf w s y fun l s => y = (.ok (iterV l), s)
theorem iterU_iff {w s y} : IterUAt w s y ↔ y = iterU w s := by unfold iterU; rw [bind_run]; exact sixOf_iff fun _ _ => Iff.rfl
def lenU : M V := do let l ← sixOf; return .int l.length
def LenUAt (w : World) (s : S) (y : R V) : Prop := SixOf w s y fun l s => y = (.ok (.int l.length), s)
theorem lenU_iff {w s y} : LenUAt w s y ↔ y = lenU w s := by unfold lenU; rw [bind_run]; exact sixOf_iff fun _ _ => Iff.rfl
def reduceU : M V := do let l ← sixOf; return Dt.tupleV [cls "uname_result", Dt.tupleV (l.take 5)]
def ReduceUAt (w : World) (s : S) (y : R V) : Prop := SixOf w s y fun l s => y = (.ok (Dt.tupleV [cls "uname_result", Dt.tupleV (l.take 5)]), s)
theorem reduceU_iff {w s y} : ReduceUAt w s y ↔ y = reduceU w s := by unfold reduceU; rw [bind_run]; exact sixOf_iff fun _ _ => Iff.rfl
/-- A slice object as a key: its class and its three attributes -/
def sliceParts (k : V) : Option (V × V × V) := match k.members with | some [c, a, b, d] => if c = cls "slice" then some (a, b, d) else none | _ => none
def badSliceX : X := typeX (cs "slice indices must be integers or have an __index__ method")
/-- One of the three: None, an int, or an object that is asked for its __index__ -/
def sliceInt (v : V) : M (Option Int) := if v = .none then return none else onSome (numOf v) (fun i => return some i) (if known v = true then raise badSliceX else do let i ← call "index" [v]; onSome (numOf i) (fun i => return some i) (raise badShape))
def SliceInt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Option Int → S → Prop) : Prop := (v = .none → K none s) ∧ (¬v = .none → OnSome (numOf v) (fun i => K (some i) s) ((known v = true → y = (.error badSliceX, s)) ∧
  (¬known v = true → On (w.ask "index" [v] s) y fun i s => OnSome (numOf i) (fun i => K (some i) s) (y = (.error badShape, s)))))
theorem sliceInt_iff {β : Type} {v w s} {y : R β} {K : Option Int → S → Prop} {k : Option Int → S → R β} (h : ∀ i s, K i s ↔ y = k i s) : SliceInt v w s y K ↔ y = Then (sliceInt v w s) k := by
  unfold sliceInt; rw [ite_run, then_ite]
  exact if_iff (h _ _) (onSome_then (fun _ => h _ _) (by rw [ite_run, then_ite]; exact if_iff Iff.rfl (by rw [bind_run, then_then]; exact on_iff fun _ _ => onSome_then (fun _ => h _ _) Iff.rfl)))
/-- `l[a:b:c]` for a step c that is not 0: the places between the two bounds, from the first one on in steps of c, or down from it. A negative bound counts from the end. -/
def cutSlice {α : Type} (l : List α) (a b : Option Int) (c : Int) : List α :=
  let n : Int := l.length
  let at_ (i : Int) : Int := if i < 0 then i + n else i
  if 0 < c then
    let lo := match a with | none => 0 | some i => max 0 (at_ i)
    let hi := match b with | none => n | some i => at_ i
    ((List.range l.length).filter fun i : Nat => decide (lo ≤ (i : Int) ∧ (i : Int) < hi ∧ ((i : Int) - lo) % c = 0)).filterMap (l[·]?)
  else
    let hi := match a with | none => n - 1 | some i => min (n - 1) (at_ i)
    let lo := match b with | none => -1 | some i => at_ i
    ((List.range l.length).reverse.filter fun i : Nat => decide ((i : Int) ≤ hi ∧ lo < (i : Int) ∧ (hi - (i : Int)) % (-c) = 0)).filterMap (l[·]?)
def zeroStepX : X := builtinX "ValueError" [] (cs "slice step cannot be zero")
/-- What an object as an index has given: a number beyond an index is an IndexError that names the type of the object. -/
def fitK (v : V) (s : S) : X := builtinX "IndexError" ["LookupError"] (cs "cannot fit '" ++ ((UnicodeObj.CodecsPy.cutUtf8 200 ((Im.nameOf v s).map Char.ofNat)).map Char.toNat ++ cs "' into an index-sized integer"))
def pickBy (key : V) (l : List V) (i : Int) : M V := fun _ s => if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then (.error (fitK key s), s) else (pick "tuple" l i, s)
def PickBy (key : V) (l : List V) (i : Int) (s : S) (y : R V) : Prop := ((i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) → y = (.error (fitK key s), s)) ∧ (¬(i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) → PickAt "tuple" l i s y)
theorem pickBy_iff {k l i w s y} : PickBy k l i s y ↔ y = pickBy k l i w s := if_iff Iff.rfl pick_iff
/-- `tuple(self)[key]`: an int, a slice, whose step is asked first, or an object that is asked for its __index__ -/
def keyed (l : List V) (key : V) : M V := onSome (numOf key) (fun i => fun _ s => (pick "tuple" l i, s)) <| onSome (sliceParts key) (fun p => do
    let c ← sliceInt p.2.2
    if c = some 0 then raise zeroStepX else do
      let a ← sliceInt p.1
      let b ← sliceInt p.2.1
      return Dt.tupleV (cutSlice l a b (c.getD 1))) (if known key = true then raise (noIndexX "tuple" key) else do let i ← call "index" [key]; onSome (numOf i) (pickBy key l) (raise badShape))
def Keyed (l : List V) (key : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf key) (fun i => PickAt "tuple" l i s y) <| OnSome (sliceParts key) (fun p => SliceInt p.2.2 w s y fun c s => (c = some 0 → y = (.error zeroStepX, s)) ∧
  (¬c = some 0 → SliceInt p.1 w s y fun a s => SliceInt p.2.1 w s y fun b s => ∀ d, Arg c 1 d → y = (.ok (Dt.tupleV (cutSlice l a b d)), s))) ((known key = true → y = (.error (noIndexX "tuple" key), s)) ∧
  (¬known key = true → On (w.ask "index" [key] s) y fun i s => OnSome (numOf i) (fun i => PickBy key l i s y) (y = (.error badShape, s))))
theorem keyed_iff {l k w s y} : Keyed l k w s y ↔ y = keyed l k w s := onSome_iff (fun _ => pick_iff) (onSome_iff (fun p => by
    rw [bind_run]; exact sliceInt_iff fun c s => by
      rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact sliceInt_iff fun _ _ => sliceInt_iff fun _ _ => arg_all.trans (by cases c <;> exact Iff.rfl)))
  (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => onSome_iff (fun _ => pickBy_iff) Iff.rfl)))
def itemU (key : V) : M V := do let l ← sixOf; keyed l key
def ItemUAt (key : V) (w : World) (s : S) (y : R V) : Prop := SixOf w s y fun l s => Keyed l key w s y
theorem itemU_iff {k w s y} : ItemUAt k w s y ↔ y = itemU k w s := by unfold itemU; rw [bind_run]; exact sixOf_iff fun _ _ => keyed_iff
def unameFields : List String := ["system", "node", "release", "version", "machine"]
/-- A new uname_result: its class, the five members, and the processor when it is in its __dict__ -/
def unameV (l : List V) (p : Option V) : V := V.list [cls "uname_result", V.list l, V.list p.toList]
def lengthX (n : Nat) : X := typeX (cs "Expected 5 arguments, got " ++ Bd.num n)
/-- _make(iterable) of uname_result itself: the new object is asked for its length, so that its processor is there. -/
def makeU (n : Nat) (iterable : V) : M V := do
  let l ← starred n iterable
  let _ ← record "uname_result_base" unameFields l .none
  let p ← procBody
  if (l ++ [p]).length ≠ 5 + 1 then raise (lengthX (l ++ [p]).length) else return unameV l (some p)
/-- The members are taken before the class makes the object, which has a TypeError for a number other than 5. The test of the length, 5 + 1, comes after it. -/
def MakeUAt (n : Nat) (iterable : V) (w : World) (s : S) (y : R V) : Prop := Got (Starred n iterable w s) y fun l s => Got (Record "uname_result_base" unameFields l .none s) y fun _ s => Got (ProcBodyAt w s) y fun p s =>
  ((l ++ [p]).length ≠ 5 + 1 → y = (.error (lengthX (l ++ [p]).length), s)) ∧ (¬(l ++ [p]).length ≠ 5 + 1 → y = (.ok (unameV l (some p)), s))
theorem makeU_iff {n i w s y} : MakeUAt n i w s y ↔ y = makeU n i w s := by
  unfold makeU; simp only [bind_run]
  exact got_iff (fun _ => starred_iff) fun l s => got_iff (fun _ => record_iff) fun _ _ => got_iff (fun _ => procBody_iff) fun p _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
theorem makeU_settled (i : V) : Settled fun n => makeU n i := settled fun _ => le_bind (by unfold starred; cases seqOf i; exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => forNext_le _ _); exact le_refl _) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
