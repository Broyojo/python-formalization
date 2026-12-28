import PyLean.TextLibs.Mb.KeepBad
import PyLean.TextLibs.Mb.SingleWrong

/-! `flush` of a mailbox in one file: whatever fails, the old file or the complete new one stands under the path. -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- From a world with `P`, a value ends in `Q` and an exception in `R`. -/
def Hoare {U α : Type} (P : U → Prop) (m : M U α) (Q : α → U → Prop) (R : PyExc → U → Prop) : Prop := ∀ u, P u → match m u with | (.ok a, v) => Q a v | (.error e, v) => R e v
/-- A step keeps `P`, also if it raises. -/
def Keeps {U α : Type} (P : U → Prop) (m : M U α) : Prop := Hoare P m (fun _ => P) fun _ => P
section
variable {U C α β : Type} {P : U → Prop} {Q : α → U → Prop} {S : β → U → Prop} {R : PyExc → U → Prop}
theorem Hoare.bind {m : M U α} {f : α → M U β} (h : Hoare P m Q R) (g : ∀ a, Hoare (Q a) (f a) S R) : Hoare P (m >>= f) S R := by
  intro u hu; have := h u hu; rw [bind_run]
  rcases hm : m u with ⟨e | a, v⟩ <;> rw [hm] at this
  · exact this
  · exact g a v this
theorem Hoare.mono {Q' : α → U → Prop} {R' : PyExc → U → Prop} {m : M U α} (h : Hoare P m Q R) (q : ∀ a u, Q a u → Q' a u) (r : ∀ e u, R e u → R' e u) : Hoare P m Q' R' := by
  intro u hu; have := h u hu; rcases hm : m u with ⟨e | a, v⟩ <;> rw [hm] at this; exact r _ _ this; exact q _ _ this
theorem Hoare.pure {a : α} (h : ∀ u, P u → Q a u) : Hoare P (Pure.pure a : M U α) Q R := fun u hu => h u hu
theorem Hoare.raise {e : PyExc} (h : ∀ u, P u → R e u) : Hoare P (raise e : M U α) Q R := fun u hu => h u hu
theorem Hoare.ite {c : Prop} [Decidable c] {a b : M U α} (h : c → Hoare P a Q R) (g : ¬c → Hoare P b Q R) : Hoare P (if c then a else b) Q R := by split; exact h ‹_›; exact g ‹_›
theorem Hoare.catch {c : PyExc → Bool} {m : M U α} {g : PyExc → M U α} {R' : PyExc → U → Prop} (h : Hoare P m Q R') (k : ∀ e, c e = true → Hoare (R' e) (g e) Q R) (l : ∀ e u, c e = false → R' e u → R e u) : Hoare P (catch_ c m g) Q R := by
  intro u hu; have := h u hu; unfold catch_ tryX
  rcases hm : m u with ⟨e | a, v⟩ <;> rw [hm] at this
  · dsimp only at this ⊢
    cases hc : c e with
    | true => rw [ite_eq_left rfl]; exact k e hc v this
    | false => rw [ite_eq_right (by decide)]; exact l e v hc this
  · exact this
theorem Hoare.low {F : C → Prop} {m : M U α} (h : Hoare P m Q R) : Hoare (fun s : C × U => F s.1 ∧ P s.2) (low m) (fun a s => F s.1 ∧ Q a s.2) fun e s => F s.1 ∧ R e s.2 := by
  intro s hs; have := h s.2 hs.2; unfold Wv.low
  rcases hm : m s.2 with ⟨e | a, v⟩ <;> rw [hm] at this <;> exact ⟨hs.1, this⟩
theorem Hoare.lift {x : Py α} (h : ∀ a u, P u → Q a u) (g : ∀ e u, P u → R e u) : Hoare P (Wv.lift x : M U α) Q R := by
  intro u hu; cases x with | ok a => exact h a u hu | error e => exact g e u hu
theorem Keeps.bind {m : M U α} {f : α → M U β} (h : Keeps P m) (g : ∀ a, Keeps P (f a)) : Keeps P (m >>= f) := Hoare.bind h g
theorem Keeps.ite {c : Prop} [Decidable c] {a b : M U α} (h : Keeps P a) (g : Keeps P b) : Keeps P (if c then a else b) := Hoare.ite (fun _ => h) fun _ => g
theorem Keeps.pure {a : α} : Keeps P (Pure.pure a : M U α) := Hoare.pure fun _ h => h
theorem Keeps.raise {e : PyExc} : Keeps P (PyLean.CoreLibs.Cli.raise e : M U α) := Hoare.raise fun _ h => h
theorem Keeps.lift {x : Py α} : Keeps P (Wv.lift x : M U α) := Hoare.lift (fun _ _ h => h) fun _ _ h => h
theorem Keeps.low {F : C → Prop} {m : M U α} (h : Keeps P m) : Keeps (fun s : C × U => F s.1 ∧ P s.2) (Wv.low m) := Hoare.low h
theorem Keeps.self {F : C → Prop} : Hoare (fun s : C × U => F s.1 ∧ P s.2) self_ (fun a s => F a ∧ F s.1 ∧ P s.2) (fun _ s => F s.1 ∧ P s.2) := fun _ h => ⟨h.1, h⟩
theorem Hoare.self {F : C → Prop} {f : C → M (C × U) α} {Q : α → C × U → Prop} {R : PyExc → C × U → Prop} (h : ∀ c, F c → Hoare (fun s : C × U => F s.1 ∧ P s.2) (f c) Q R) : Hoare (fun s : C × U => F s.1 ∧ P s.2) (self_ >>= f) Q R := by
  intro s hs; rw [bind_run]; exact h s.1 hs.1 s hs
theorem Keeps.set {F : C → Prop} {f : C → C} (h : ∀ c, F c → F (f c)) : Keeps (fun s : C × U => F s.1 ∧ P s.2) (set_ f) := fun s hs => ⟨h _ hs.1, hs.2⟩
theorem Keeps.catch {c : PyExc → Bool} {m : M U α} {g : PyExc → M U α} (h : Keeps P m) (k : ∀ e, Keeps P (g e)) : Keeps P (catch_ c m g) := Hoare.catch h (fun e _ => k e) fun _ _ _ h => h
end

/-- What is known of the outside. `Old` says that the old file stands under the path as it was, `New` that the new one does; `mine` are the files that open(..., 'xb+') has made. No step but a write to the old file, a removal or a renaming of the path touches it: reads, whatever is done to a file that is `mine`, and the clock keep `Old`. A renaming that raises has done nothing, and its exception is no FileExistsError; one that ends has put the new file there. -/
structure Outside {U F : Type} (W : SfW U F) (path : T) (Old New : U → Prop) (mine : F → Prop) : Prop where
  seek : ∀ f o w, Keeps Old (W.seek f o w)
  tell : ∀ f, Keeps Old (W.tell f)
  read : ∀ f n, Keeps Old (W.read f n)
  close : ∀ f, Keeps Old (W.close f)
  sync : ∀ f, Keeps Old (W.flush f) ∧ Keeps Old (W.fileno f)
  fsync : ∀ n, Keeps Old (W.fsync n)
  clock : Keeps Old W.time ∧ Keeps Old W.host ∧ Keeps Old W.pid
  make : ∀ p, Hoare Old (W.openF p (cs "xb+")) (fun g u => mine g ∧ Old u) fun _ => Old
  write : ∀ g b, mine g → Keeps Old (W.write g b)
  remove : ∀ g, mine g → Keeps Old (W.remove (W.nameOf g))
  mode : ∀ g m a b, mine g → Keeps Old (W.stat path) ∧ Keeps Old (W.chmod (W.nameOf g) m) ∧ Keeps Old (W.chown (W.nameOf g) a b)
  rename : ∀ g, mine g → Hoare Old (W.rename (W.nameOf g) path) (fun _ => New) fun e u => Old u ∧ W.isA "FileExistsError" e = false
  after : Keeps New (W.openF path (cs "rb+")) ∧ ∀ f b, Keeps New (W.lockf f b)
/-- The mailbox is for `path`, and `P` holds outside. -/
def At {U F : Type} (path : T) (P : U → Prop) (x : Sf F × U) : Prop := x.1.path = path ∧ P x.2
/-- The hooks of the class do to the new file only what keeps `Old`, and leave the path of the mailbox. -/
def HooksKeep {U F : Type} (H : Hooks U F) (path : T) (Old : U → Prop) (mine : F → Prop) : Prop := ∀ g, mine g → Keeps (At path Old) (H.pre g) ∧ Keeps (At path Old) (H.preMsg g) ∧ Keeps (At path Old) (H.postMsg g)
/-- After `flush` of a mailbox with something pending the new file stands under the path. If it raises, anywhere, it is the old one as it was or the new one. With nothing pending it is the old one. -/
def AtomLaw (f : ∀ {U F : Type}, SfW U F → Hooks U F → Nat → SM U F Unit) : Prop := ∀ (U F : Type) (W : SfW U F) (H : Hooks U F) (n : Nat) (path : T) (pending : Bool) (Old New : U → Prop) (mine : F → Prop),
  Outside W path Old New mine → HooksKeep H path Old mine →
  Hoare (fun x : Sf F × U => (x.1.path = path ∧ x.1.pending = pending) ∧ Old x.2) (f W H n) (fun _ x => if pending = true then New x.2 else Old x.2) fun _ x => Old x.2 ∨ New x.2
section
variable {U F : Type} {W : SfW U F} {H : Hooks U F} {n : Nat} {path : T} {Old New : U → Prop} {mine : F → Prop}
theorem At.low {α : Type} {P : U → Prop} {m : M U α} (h : Keeps P m) : Keeps (At (F := F) path P) (Wv.low m) := Hoare.low (F := fun c : Sf F => c.path = path) h
theorem At.set {P : U → Prop} {f : Sf F → Sf F} (h : ∀ c, (f c).path = c.path) : Keeps (At path P) (set_ f) := fun s hs => ⟨(h _).trans hs.1, hs.2⟩
theorem At.self {α : Type} {P : U → Prop} {f : Sf F → SM U F α} {Q : α → Sf F × U → Prop} {R : PyExc → Sf F × U → Prop} (h : ∀ c, c.path = path → Hoare (At path P) (f c) Q R) : Hoare (At path P) (self_ >>= f) Q R := Hoare.self (F := fun c : Sf F => c.path = path) h
theorem sync_keeps (o : Outside W path Old New mine) (f : F) : Keeps Old (syncFlush W.toLkW f) := by
  unfold syncFlush; exact (o.sync f).1.bind fun _ => .ite ((o.sync f).2.bind fun _ => o.fsync _) .pure
theorem copy_keeps (o : Outside W path Old New mine) {f g : F} (hg : mine g) (stop : Int) : ∀ n, Keeps Old (copyMsg W f g stop n)
  | 0 => .raise
  | n + 1 => by unfold copyMsg; exact (o.tell f).bind fun _ => (o.read f _).bind fun _ => .ite .pure ((o.write g _ hg).bind fun _ => copy_keeps o hg stop n)
theorem toc_keeps {e : PyExc} : Keeps (At path Old) (tocOr (U := U) (F := F) e) := by
  unfold tocOr; exact At.self fun c _ => by cases c.toc with | some l => exact Hoare.pure fun _ h => h | none => exact Hoare.raise fun _ h => h
theorem all_keeps (o : Outside W path Old New mine) (h : HooksKeep H path Old mine) {g : F} (hg : mine g) : ∀ (l : List Key) (new : Toc), Keeps (At path Old) (copyAll W H n g l new)
  | [], _ => .pure
  | k :: l, new => by
    unfold copyAll
    refine toc_keeps.bind fun old => Keeps.bind ?_ fun e => At.self fun c _ => ?_
    · cases lookK old k with | some e => exact .pure | none => exact Keeps.lift.bind fun _ => .raise
    · refine (At.low (o.seek _ _ _)).bind fun _ => (h g hg).2.1.bind fun _ => (At.low (o.tell g)).bind fun _ => At.self fun c _ => ?_
      exact (At.low (copy_keeps o hg _ _)).bind fun _ => (At.low (o.tell g)).bind fun _ => (h g hg).2.2.bind fun _ => all_keeps o h hg l _
theorem fill_keeps (o : Outside W path Old New mine) (h : HooksKeep H path Old mine) {g : F} (hg : mine g) : Keeps (At path Old) (fillNew W H n g) := by
  unfold fillNew
  refine (h g hg).1.bind fun _ => toc_keeps.bind fun _ => Keeps.lift.bind fun _ => (all_keeps o h hg _ _).bind fun _ => (At.low (o.tell g)).bind fun _ => ?_
  refine Keeps.bind (At.set ?_) fun _ => .pure
  exact fun _ => rfl
theorem swap_new (o : Outside W path Old New mine) {g : F} (hg : mine g) : Hoare Old (swapIn W g path) (fun _ => New) fun _ => Old := by
  unfold swapIn
  refine Hoare.bind (Q := fun _ => Old) (o.mode g 0 0 0 hg).1 fun i => Hoare.bind (Q := fun _ => Old) (o.mode g i.1 0 0 hg).2.1 fun _ => Hoare.bind (Q := fun _ => Old) (Keeps.catch (o.mode g 0 i.2.1 i.2.2 hg).2.2 fun _ => .pure) fun _ => ?_
  refine Hoare.catch (o.rename g hg) (fun e he u hu => ?_) fun e u _ h => h.1
  rw [hu.2] at he; exact absurd he (by decide)
theorem lock_new (o : Outside W path Old New mine) (f : F) : Keeps New (lockFile W.toLkW f false) := by
  have lf : Keeps New (lockF W.toLkW f) := by unfold lockF; exact .ite (Keeps.catch (o.after.2 _ _) fun e => .ite .raise .raise) .pure
  have b : Keeps (fun x : Bool × U => x.1 = false ∧ New x.2) (lockBody W.toLkW f false) := by
    unfold lockBody
    refine Keeps.catch ((Keeps.low (F := fun c => c = false) lf).bind fun _ => ?_) fun e => ?_
    · rw [ite_eq_right (by decide)]; exact Hoare.pure fun _ h => h
    · unfold giveUp
      dsimp only
      have fin : Keeps (fun x : Bool × U => x.1 = false ∧ New x.2) (self_ >>= fun c => if c = true then (do low (W.remove (lockName W.toLkW f)); raise e) else raise e : M (Bool × U) Unit) :=
        Hoare.self (F := fun c => c = false) fun c hc => by subst hc; rw [ite_eq_right (by decide)]; exact Hoare.raise fun _ h => h
      exact .ite ((Keeps.low (F := fun c => c = false) (o.after.2 _ _)).bind fun _ => fin) fin
  intro u hu; have := b (false, u) ⟨rfl, hu⟩
  unfold lockFile
  rcases hm : lockBody W.toLkW f false (false, u) with ⟨e | a, v⟩ <;> rw [hm] at this <;> exact this.2
end
theorem atom_law : AtomLaw sfFlush := by
  intro U F W H n path pending Old New mine o h
  unfold sfFlush
  refine Hoare.self (F := fun c : Sf F => c.path = path ∧ c.pending = pending) fun c hc => ?_
  refine Hoare.ite (fun hp => ?_) fun hp => ?_
  · have pf : pending = false := by rw [← hc.2]; exact hp
    subst pf
    refine Hoare.mono (Q := fun _ => At path Old) (R := fun _ => At path Old) ?_ (fun _ _ h => h.2) fun _ _ h => .inl h.2
    intro x hx; refine (show Keeps (At path Old) _ from ?_) x ⟨hx.1.1, hx.2⟩
    refine At.self fun c _ => Keeps.ite (At.self fun _ _ => (At.low (sync_keeps o _)).bind fun _ => At.set ?_) .pure
    exact fun _ => rfl
  · have pt : pending = true := by rw [← hc.2]; simpa using hp
    subst pt
    simp only [ite_true]
    -- from here on only the path of the mailbox matters
    suffices K : ∀ m : SM U F Unit, Hoare (At path Old) m (fun _ x => New x.2) (fun _ x => Old x.2 ∨ New x.2) → Hoare (fun x : Sf F × U => (x.1.path = path ∧ x.1.pending = true) ∧ Old x.2) m (fun _ x => New x.2) (fun _ x => Old x.2 ∨ New x.2) by
      refine K _ ?_
      have old : ∀ (e : PyExc) (x : Sf F × U), At path Old x → Old x.2 ∨ New x.2 := fun _ _ h => .inl h.2
      have st : ∀ {α β : Type} {m : SM U F α} {f : α → SM U F β} {Q : β → Sf F × U → Prop}, Keeps (At path Old) m → (∀ a, Hoare (At path Old) (f a) Q (fun _ x => Old x.2 ∨ New x.2)) → Hoare (At path Old) (m >>= f) Q (fun _ x => Old x.2 ∨ New x.2) :=
        fun h g => Hoare.bind (Hoare.mono h (fun _ _ h => h) old) g
      have sf : ∀ {β : Type} {f : Sf F → SM U F β} {Q : β → Sf F × U → Prop}, (∀ c, c.path = path → Hoare (At path Old) (f c) Q (fun _ x => Old x.2 ∨ New x.2)) → Hoare (At path Old) (self_ >>= f) Q (fun _ x => Old x.2 ∨ New x.2) :=
        fun h => Hoare.self (F := fun c : Sf F => c.path = path) h
      refine sf fun c _ => Hoare.ite (fun _ => Hoare.raise (fun _ h => .inl h.2)) fun _ => ?_
      refine sf fun c _ => st (At.low (o.seek _ _ _)) fun _ => sf fun c _ => st (At.low (o.tell _)) fun cur => sf fun c _ => Hoare.ite (fun _ => ?_) fun _ => ?_
      · refine sf fun c _ => ?_; cases c.length with | none => exact Hoare.raise (fun _ h => .inl h.2) | some l => exact Hoare.raise (fun _ h => .inl h.2)
      refine sf fun c hc => ?_; rw [hc]
      have mk : Hoare Old (createTemporary W.toLkW path) (fun g u => mine g ∧ Old u) fun _ => Old := by
        unfold createTemporary createCarefully
        exact Hoare.bind (Q := fun _ => Old) o.clock.1 fun _ => Hoare.bind (Q := fun _ => Old) o.clock.2.1 fun _ => Hoare.bind (Q := fun _ => Old) o.clock.2.2 fun _ => o.make _
      refine Hoare.bind (Hoare.mono (Hoare.low (F := fun c : Sf F => c.path = path) mk) (fun _ _ h => h) fun _ _ h => .inl h.2) fun g => ?_
      intro x hx; obtain ⟨hp, hg, ho⟩ := hx; revert x
      suffices K : Hoare (At path Old) _ (fun _ x => New x.2) (fun _ x => Old x.2 ∨ New x.2) from fun x hp ho => K x ⟨hp, ho⟩
      refine st (Keeps.catch (fill_keeps o h hg) fun e => (At.low (o.close g)).bind fun _ => (At.low (o.remove g hg)).bind fun _ => .raise) fun new => ?_
      refine st (At.low ((sync_keeps o g).bind fun _ => o.close g)) fun _ => sf fun c _ => st (At.low (o.close _)) fun _ => sf fun c hc => ?_
      rw [hc]
      refine Hoare.bind (Q := fun _ => At path New) (Hoare.mono (Hoare.low (F := fun c : Sf F => c.path = path) (swap_new o hg)) (fun _ _ h => h) fun _ _ h => .inl h.2) fun _ => ?_
      refine Hoare.mono (Q := fun _ => At path New) (R := fun _ => At path New) ?_ (fun _ _ h => h.2) fun _ _ h => .inr h.2
      refine At.self fun c hc => ?_
      rw [hc]
      exact Hoare.bind (Q := fun _ => At path New) (At.low o.after.1) fun f => Hoare.bind (Q := fun _ => At path New) (At.set fun _ => rfl) fun _ =>
        At.self fun c _ => Keeps.ite (At.low (lock_new o f)) .pure
    exact fun m h x hx => h x ⟨hx.1.1, hx.2⟩

/-! ### The hypotheses are those of a real file system, and wrong functions -/

/-- What stands under the path: the old file as it was, the new one, or neither -/
inductive There | old | new | none deriving DecidableEq
/-- A step with one answer, which raises if it is in the list -/
def stp {α : Type} (bad : List String) (n : String) (a : α) (f : There → There) : M There α := fun u => if n ∈ bad then (.error (.named "OSError" n), u) else (.ok a, f u)
theorem stp_hoare {α : Type} {bad : List String} {n : String} {a : α} {f : There → There} {A : There → Prop} {Q : α → There → Prop} {R : PyExc → There → Prop} (h : ∀ u, A u → Q a (f u)) (g : ∀ u, A u → R (.named "OSError" n) u) : Hoare A (stp bad n a f) Q R := by
  intro u hu; unfold stp; by_cases c : n ∈ bad
  · rw [ite_eq_left c]; exact g u hu
  · rw [ite_eq_right c]; exact h u hu
/-- File 0 is the old one under the path, 1 is the temporary one. A write to the old file spoils it, a removal of the path takes it away. The steps of the list raise. -/
def tw (bad : List String) : SfW There Nat :=
  { fcntl := true, hasFsync := true, isA := fun c e => e.className == c, errno := fun _ _ => false, nameOf := fun f => if f = 0 then P else cs "tmp", box := X0
    lockf := fun _ _ => stp bad "lockf" () id, openF := fun p m => stp bad "open" (if m = cs "xb+" then 1 else 0) id, time := stp bad "time" 0 id, host := stp bad "host" [] id, pid := stp bad "pid" 0 id
    link := fun _ _ => stp bad "link" () id, rename := fun a b => stp bad "rename" () fun _ => if a = P then .none else .new, unlink := fun a => stp bad "unlink" () fun u => if a = P then .none else u
    remove := fun a => stp bad "remove" () fun u => if a = P then .none else u, exists_ := fun _ => stp bad "exists" true id, flush := fun _ => stp bad "flush" () id, fileno := fun _ => stp bad "fileno" 3 id, fsync := fun _ => stp bad "fsync" () id, close := fun _ => stp bad "close" () id
    seek := fun _ _ _ => stp bad "seek" () id, tell := fun _ => stp bad "tell" 0 id, read := fun _ _ => stp bad "read" [] id, readline := fun _ => stp bad "readline" [] id
    write := fun f _ => stp bad "write" () fun u => if f = 0 then .none else u, truncate := fun f _ => stp bad "truncate" () fun u => if f = 0 then .none else u
    stat := fun _ => stp bad "stat" (0, 0, 0) id, chmod := fun _ _ => stp bad "chmod" () id, chown := fun _ _ _ => stp bad "chown" () id
    gmtime := stp bad "gmtime" 0 id, asctime := fun _ => stp bad "asctime" [] id, asStr := fun _ _ => stp bad "asstr" [] id, visible := fun _ => stp bad "visible" 0 id, tellIn := fun _ => stp bad "tellin" 0 id, seekIn := fun _ _ => stp bad "seekin" () id
    encodeObj := fun _ _ => stp bad "encode" [] id, order := id, linesep := [10] }
/-- Whatever steps raise, this world fulfils the hypotheses. -/
theorem tw_outside (bad : List String) : Outside (tw bad) P (· = .old) (· = .new) (· = 1) := by
  have k : ∀ {α : Type} {A : There → Prop} (n : String) (a : α), Keeps A (stp bad n a id) := fun _ _ => stp_hoare (fun _ h => h) fun _ h => h
  constructor
  · exact fun _ _ _ => k _ _
  · exact fun _ => k _ _
  · exact fun _ _ => k _ _
  · exact fun _ => k _ _
  · exact fun _ => ⟨k _ _, k _ _⟩
  · exact fun _ => k _ _
  · exact ⟨k _ _, k _ _, k _ _⟩
  · exact fun _ => stp_hoare (fun _ h => ⟨rfl, h⟩) fun _ h => h
  · intro g b hg; subst hg; exact stp_hoare (fun _ h => h) fun _ h => h
  · intro g hg; subst hg; exact stp_hoare (fun u h => by show (if cs "tmp" = P then There.none else u) = _; rw [ite_eq_right (by decide)]; exact h) fun _ h => h
  · exact fun _ _ _ _ _ => ⟨k _ _, k _ _, k _ _⟩
  · intro g hg; subst hg; exact stp_hoare (fun u h => by show (if cs "tmp" = P then There.none else There.new) = _; rw [ite_eq_right (by decide)]) fun _ h => ⟨h, rfl⟩
  · exact ⟨k _ _, fun _ _ => k _ _⟩
theorem hooks_keep (c : Fac) (bad : List String) (n : Nat) : HooksKeep (hooks c (tw bad) n) P (· = .old) (· = 1) := by
  intro g hg; have w := (tw_outside bad).write g; cases c
  · exact ⟨.pure, .pure, At.low (w _ hg)⟩
  · exact ⟨.pure, At.low (w _ hg), At.low (w _ hg)⟩
def m0 : Sf Nat := { path := P, factory := none, file := 0, toc := some [], next := 0, pending := true, sync := false, locked := false, length := some 0 }
def fine : Py Unit × Sf Nat × There → Bool | (.ok _, _, v) => v = .new | (.error _, _, v) => v = .old || v = .new
/-- What the law says of a mailbox without messages in this world -/
theorem atom_at {f : ∀ {U F : Type}, SfW U F → Hooks U F → Nat → SM U F Unit} (H : AtomLaw f) (bad : List String) : fine (f (tw bad) (hooks .mbox (tw bad) 5) 5 (m0, .old)) = true := by
  have := H There Nat (tw bad) (hooks .mbox (tw bad) 5) 5 P true (· = .old) (· = .new) (· = 1) (tw_outside bad) (hooks_keep _ _ _) (m0, .old) ⟨⟨rfl, rfl⟩, rfl⟩
  dsimp only at this
  rcases hm : f (tw bad) (hooks .mbox (tw bad) 5) 5 (m0, .old) with ⟨e | a, s, v⟩ <;> rw [hm] at this <;> simpa [fine] using this
/-- The old file is removed before the new one gets its name; the messages are written into the old file; nothing is written at all, and that is not said -/
theorem atomLaw_wrong :
    (¬AtomLaw fun W H n => sfFlush { W with rename := fun a b => do W.remove b; W.rename a b } H n) ∧
    (¬AtomLaw fun W H n => do low (W.write (← self_).file []); sfFlush W H n) ∧
    ¬AtomLaw fun W H n => catch_ (fun _ => true) (sfFlush W H n) fun _ => return () :=
  ⟨fun H => absurd (atom_at H ["rename"]) (by decide +kernel), fun H => absurd (atom_at H ["close"]) (by decide +kernel), fun H => absurd (atom_at H ["chmod"]) (by decide +kernel)⟩
end PyLean.TextLibs.Mb.Law
