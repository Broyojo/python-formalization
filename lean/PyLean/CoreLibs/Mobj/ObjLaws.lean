import PyLean.CoreLibs.Mobj.Obj

/-! The laws of modules as objects, and their proofs -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}

theorem make_iff {f : S → α × S} {k : α → L E S β} {K : α → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : K (f s).1 (f s).2 ↔ Gives (make f >>= k) s y := ask_iff (f := fun s => (.ok (f s).1, (f s).2)) (s := s) h
theorem make_last {f : S → α × S} {s : S} {y : Res E S α} : y = (.ok (f s).1, (f s).2) ↔ Gives (make f) s y := ask_last (f := fun s => (.ok (f s).1, (f s).2)) (s := s)

/-! ### Start, name, file, doc -/
/-- Five entries, in this order; then a name that is a str, and of no subclass, is kept in the module too. -/
def InitAt (N : OEnv O E S) (m d name doc : O) (s : S) (y : Res E S Unit) : Prop :=
  Ask (N.setItem d (N.id "__name__") name s) y fun _ s => Ask (N.setItem d (N.id "__doc__") doc s) y fun _ s => Ask (N.setItem d (N.id "__package__") N.none s) y fun _ s =>
  Ask (N.setItem d (N.id "__loader__") N.none s) y fun _ s => Ask (N.setItem d (N.id "__spec__") N.none s) y fun _ s =>
    (N.exactStr name = true → y = (.ok (), N.setName m name s)) ∧ (¬N.exactStr name = true → y = (.ok (), s))
theorem init_iff {N : OEnv O E S} {m d name doc s y} : InitAt N m d name (doc.getD N.none) s y ↔ Gives (initDict_ N m d name doc) s y :=
  ask_iff fun _ _ => ask_iff fun _ _ => ask_iff fun _ _ => ask_iff fun _ _ => ask_iff fun _ s => if_iff (make_last (f := fun s => ((), N.setName m name s))) gives_pure
def NewAt (N : OEnv O E S) (name : O) (s : S) (y : Res E S O) : Prop :=
  let r := N.alloc N.moduleType s
  Behind (InitAt N r.1 (N.dictOf r.1) name N.none r.2) y fun _ s => y = (.ok r.1, s)
theorem new_iff {N : OEnv O E S} {name s y} : NewAt N name s y ↔ Gives (newObject_ N name) s y :=
  make_iff (f := N.alloc N.moduleType) (K := fun m s => Behind (InitAt N m (N.dictOf m) name N.none s) y fun _ s => y = (.ok m, s)) fun _ _ => behind_iff (fun _ => init_iff (doc := none)) fun _ _ => gives_pure
def NameAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  let nameless := fun s => y = (.error (.new "SystemError" "nameless module"), s)
  (¬N.isModule m = true → y = (.error (.new "TypeError" "bad argument type for built-in operation"), s)) ∧ (¬¬N.isModule m = true →
    (¬N.isDict (N.dictOf m) = true → nameless s) ∧ (¬¬N.isDict (N.dictOf m) = true → Ask (N.getItem (N.dictOf m) (N.id "__name__") s) y fun v s => Opt v (nameless s) fun v =>
      (¬(N.chars v).isSome = true → nameless s) ∧ (¬¬(N.chars v).isSome = true → y = (.ok v, s))))
theorem name_iff {N : OEnv O E S} {m s y} : NameAt N m s y ↔ Gives (nameObject_ N m) s y :=
  if_iff gives_fail (if_iff gives_fail (ask_iff fun _ _ => opt_iff gives_fail fun _ => if_iff gives_fail gives_pure))
/-- None for a file that is missing or no str -/
def FileAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  (¬N.isModule m = true → y = (.error (.new "TypeError" "bad argument type for built-in operation"), s)) ∧ (¬¬N.isModule m = true →
    Ask (N.getItem (N.dictOf m) (N.id "__file__") s) y fun v s => Opt v (y = (.ok N.none, s)) fun v => (¬(N.chars v).isSome = true → y = (.ok N.none, s)) ∧ (¬¬(N.chars v).isSome = true → y = (.ok v, s)))
theorem file_iff {N : OEnv O E S} {m s y} : FileAt N m s y ↔ Gives (fileOrNone_ N m) s y :=
  if_iff gives_fail (ask_iff fun _ _ => opt_iff gives_pure fun _ => if_iff gives_pure gives_pure)
def FileObjAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  Behind (FileAt N m s) y fun f s => (f = N.none → y = (.error (.new "SystemError" "module filename missing"), s)) ∧ (¬f = N.none → y = (.ok f, s))
theorem fileObj_iff [DecidableEq O] {N : OEnv O E S} {m s y} : FileObjAt N m s y ↔ Gives (fileObject_ N m) s y := behind_iff (fun _ => file_iff) fun _ _ => if_iff gives_fail gives_pure
structure ObjFns where
  initDict : ∀ {O E S : Type}, OEnv O E S → O → O → O → Option O → L E S Unit
  init : ∀ {O E S : Type}, OEnv O E S → O → O → Option O → L E S Unit
  newObject : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  new : ∀ {O E S : Type}, OEnv O E S → List Nat → L E S O
  setDoc : ∀ {O E S : Type}, OEnv O E S → O → List Nat → L E S Unit
  getDict : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  nameObject : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  name : ∀ {O E S : Type}, OEnv O E S → O → L E S (List Nat)
  fileOrNone : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  fileObject : ∀ {O E S : Type}, OEnv O E S → [DecidableEq O] → O → L E S O
  file : ∀ {O E S : Type}, OEnv O E S → [DecidableEq O] → O → L E S (List Nat)
def objFns : ObjFns := ⟨initDict_, modInit_, newObject_, new_, setDoc_, getDict_, nameObject_, getName_, fileOrNone_, fileObject_, getFile_⟩
structure ObjAt (F : ObjFns) {O E S : Type} [DecidableEq O] (N : OEnv O E S) (s : S) (m d v : O) (t : List Nat) : Prop where
  initDict : ∀ doc y, InitAt N m d v doc s y ↔ Gives (F.initDict N m d v (some doc)) s y
  initDict0 : ∀ y, InitAt N m d v N.none s y ↔ Gives (F.initDict N m d v none) s y
  init : ∀ doc y, InitAt N m (N.dictOf m) v doc s y ↔ Gives (F.init N m v (some doc)) s y
  init0 : ∀ y, InitAt N m (N.dictOf m) v N.none s y ↔ Gives (F.init N m v none) s y
  newObject : ∀ y, NewAt N v s y ↔ Gives (F.newObject N v) s y
  new : ∀ y, Ask (N.fromC t s) y (fun v s => NewAt N v s y) ↔ Gives (F.new N t) s y
  setDoc : ∀ y, Ask (N.fromC t s) y (fun v s => Out (N.setAttr m (N.id "__doc__") v s) y id) ↔ Gives (F.setDoc N m t) s y
  getDict : ∀ y, ((¬N.isModule m = true → y = (.error (.new "SystemError" "Objects/moduleobject.c:833: bad argument to internal function"), s)) ∧ (¬¬N.isModule m = true → y = (.ok (N.dictOf m), s))) ↔ Gives (F.getDict N m) s y
  nameObject : ∀ y, NameAt N m s y ↔ Gives (F.nameObject N m) s y
  name : ∀ y, Behind (NameAt N m s) y (fun v s => Out (N.utf8 v s) y id) ↔ Gives (F.name N m) s y
  fileOrNone : ∀ y, FileAt N m s y ↔ Gives (F.fileOrNone N m) s y
  fileObject : ∀ y, FileObjAt N m s y ↔ Gives (F.fileObject N m) s y
  file : ∀ y, Behind (FileObjAt N m s) y (fun v s => Out (N.utf8 v s) y id) ↔ Gives (F.file N m) s y
def ObjLaw (F : ObjFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : OEnv O E S) s m d v t, ObjAt F N s m d v t
def ObjLaws : Prop := ObjLaw objFns
theorem objLaws : ObjLaws := fun O E S _ N s m d v t =>
  { initDict := fun doc _ => init_iff (doc := some doc)
    initDict0 := fun _ => init_iff (doc := none)
    init := fun doc _ => init_iff (doc := some doc)
    init0 := fun _ => init_iff (doc := some N.none)
    newObject := fun _ => new_iff
    new := fun _ => ask_iff fun _ _ => new_iff
    setDoc := fun _ => ask_iff fun _ _ => out_one
    getDict := fun _ => if_iff gives_fail gives_pure
    nameObject := fun _ => name_iff
    name := fun _ => behind_iff (fun _ => name_iff) fun _ _ => out_one
    fileOrNone := fun _ => file_iff
    fileObject := fun _ => fileObj_iff
    file := fun _ => behind_iff (fun _ => fileObj_iff) fun _ _ => out_one }

/-! ### repr(), dir() and annotations -/
/-- `m.__dict__`, which a subclass can replace, and which has to be a dict (a subclass too) -/
def LoadAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  Ask (N.getAttr m (N.id "__dict__") s) y fun d s => (¬N.isDict d = true → y = (.error (.new "TypeError" "<module>.__dict__ is not a dictionary"), s)) ∧ (¬¬N.isDict d = true → y = (.ok d, s))
theorem load_iff {N : OEnv O E S} {m s y} : LoadAt N m s y ↔ Gives (loadDict_ N m) s y := ask_iff fun _ _ => if_iff gives_fail gives_pure
/-- `__dir__` of the dictionary, or the list of its keys -/
def DirAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  let go := fun d s => (¬N.isDict d = true → y = (.error (.new "TypeError" "<module>.__dict__ is not a dictionary"), s)) ∧ (¬¬N.isDict d = true →
    Behind (ItemAt N.toMEnv d (N.id "__dir__") s) y fun f s => Opt f (Out (N.keys d s) y id) fun f => Out (N.call f [] s) y id)
  (N.exact m = true → go (N.dictOf m) s) ∧ (¬N.exact m = true → Ask (N.getAttr m (N.id "__dict__") s) y go)
theorem dir_iff {N : OEnv O E S} {m s y} : DirAt N m s y ↔ Gives (dir_ N m) s y := by
  unfold DirAt dir_; dsimp only; rw [ite_bind]
  refine if_iff ?_ (ask_iff fun d s => ?_)
  · rw [pure_bind_iff]; exact if_iff gives_fail (behind_iff (fun _ => item_iff) fun _ _ => opt_iff out_one fun _ => out_one)
  · exact if_iff gives_fail (behind_iff (fun _ => item_iff) fun _ _ => opt_iff out_one fun _ => out_one)
def GetAnnotateAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  Behind (LoadAt N m s) y fun d s => Ask (N.getItem d (N.id "__annotate__") s) y fun v s => Opt v (Out (N.setItem d (N.id "__annotate__") N.none s) y fun _ => N.none) fun v => y = (.ok v, s)
def SetAnnotateAt (N : OEnv O E S) (m : O) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  Opt value (y = (.error (.new "TypeError" "cannot delete __annotate__ attribute"), s)) fun v => Behind (LoadAt N m s) y fun d s =>
    (v ≠ N.none ∧ ¬N.callable v = true → y = (.error (.new "TypeError" "__annotate__ must be callable or None"), s)) ∧ (¬(v ≠ N.none ∧ ¬N.callable v = true) → Ask (N.setItem d (N.id "__annotate__") v s) y fun _ s =>
      (v ≠ N.none → Out (N.pop d (N.id "__annotations__") s) y fun _ => ()) ∧ (¬v ≠ N.none → y = (.ok (), s)))
/-- What `__annotate__(1)` gives, if there is one that can be called, and a new dict otherwise -/
def ComputeAt (N : OEnv O E S) (d : O) (s : S) (y : Res E S O) : Prop :=
  Ask (N.getItem d (N.id "__annotate__") s) y fun v s => Opt (v.filter N.callable) (y = (.ok (N.mkDict s).1, (N.mkDict s).2)) fun f => Ask (N.call f [N.one] s) y fun r s =>
    (¬N.isDict r = true → y = (.error (.new "TypeError" s!"__annotate__() must return a dict, not {N.fullName r s}"), s)) ∧ (¬¬N.isDict r = true → y = (.ok r, s))
theorem compute_iff {N : OEnv O E S} {d s y} : ComputeAt N d s y ↔ Gives (compute_ N d) s y :=
  ask_iff fun _ _ => opt_iff make_last fun _ => ask_iff fun r _ => if_iff (gives_failS (m := fun s => s!"__annotate__() must return a dict, not {N.fullName r s}")) gives_pure
/-- What is there is the answer; what is computed is stored, unless the module is being initialized. The spec is that of md_dict. -/
def GetAnnotationsAt (N : OEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop :=
  Behind (LoadAt N m s) y fun d s => Ask (N.getItem d (N.id "__annotations__") s) y fun v s =>
    (∀ a, v = some a → y = (.ok a, s)) ∧ (v = none → Ask (N.getItem (N.dictOf m) (N.id "__spec__") s) y fun spec s => Behind (FlagAt N.toMEnv "_initializing" N.isTrue spec s) y fun busy s =>
      Behind (ComputeAt N d s) y fun a s => (¬busy = true → Out (N.setItem d (N.id "__annotations__") a s) y fun _ => a) ∧ (¬¬busy = true → y = (.ok a, s)))
def SetAnnotationsAt (N : OEnv O E S) (m : O) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  Behind (LoadAt N m s) y fun d s =>
    let last := fun s => Out (N.pop d (N.id "__annotate__") s) y fun _ => ()
    (∀ v, value = some v → Ask (N.setItem d (N.id "__annotations__") v s) y fun _ s => last s) ∧
    (value = none → Ask (N.pop d (N.id "__annotations__") s) y fun there s => (¬there = true → y = (.error (.new "AttributeError" "__annotations__"), s)) ∧ (¬¬there = true → last s))
structure AnnFns where
  repr : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  dir : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  loadDict : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  getAnnotate : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  setAnnotate : ∀ {O E S : Type}, OEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  getAnnotations : ∀ {O E S : Type}, OEnv O E S → O → L E S O
  setAnnotations : ∀ {O E S : Type}, OEnv O E S → O → Option O → L E S Unit
def annFns : AnnFns := ⟨repr_, dir_, loadDict_, getAnnotate_, setAnnotate_, getAnnotations_, setAnnotations_⟩
structure AnnAt (F : AnnFns) {O E S : Type} [DecidableEq O] (N : OEnv O E S) (s : S) (m : O) (value : Option O) : Prop where
  repr : ∀ y, Out (N.moduleRepr m s) y id ↔ Gives (F.repr N m) s y
  dir : ∀ y, DirAt N m s y ↔ Gives (F.dir N m) s y
  loadDict : ∀ y, LoadAt N m s y ↔ Gives (F.loadDict N m) s y
  getAnnotate : ∀ y, GetAnnotateAt N m s y ↔ Gives (F.getAnnotate N m) s y
  setAnnotate : ∀ y, SetAnnotateAt N m value s y ↔ Gives (F.setAnnotate N m value) s y
  getAnnotations : ∀ y, GetAnnotationsAt N m s y ↔ Gives (F.getAnnotations N m) s y
  setAnnotations : ∀ y, SetAnnotationsAt N m value s y ↔ Gives (F.setAnnotations N m value) s y
def AnnLaw (F : AnnFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : OEnv O E S) s m value, AnnAt F N s m value
def AnnLaws : Prop := AnnLaw annFns
theorem annLaws : AnnLaws := fun O E S _ N s m value =>
  { repr := fun _ => out_one
    dir := fun _ => dir_iff
    loadDict := fun _ => load_iff
    getAnnotate := fun _ => behind_iff (fun _ => load_iff) fun _ _ => ask_iff fun _ _ => opt_iff out_bind fun _ => gives_pure
    setAnnotate := fun _ => opt_iff gives_fail fun _ => behind_iff (fun _ => load_iff) fun _ _ => if_iff gives_fail (ask_iff fun _ _ => if_iff out_bind gives_pure)
    getAnnotations := fun _ => behind_iff (fun _ => load_iff) fun _ _ => ask_iff fun _ _ => opt_out' (ask_iff fun _ _ => behind_iff (fun _ => flag_iff) fun _ _ => behind_iff (fun _ => compute_iff) fun _ _ => if_iff out_bind gives_pure) fun _ => gives_pure
    setAnnotations := fun _ => behind_iff (fun _ => load_iff) fun _ _ => opt_out' (ask_iff fun _ _ => if_iff gives_fail out_bind) fun _ => ask_iff fun _ _ => out_bind }
end PyLean.CoreLibs.Mobj
