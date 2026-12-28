import PyLean.TextLibs.Ta.ProcBack

/-!
The object of `TarFile` (Lib/tarfile.py:1788-3123, CPython 3.15.2) and everything outside of it, and the smallest methods: `_check`, `_dbg`, `close`, `__enter__`, `__exit__`.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-- A member is an object: `id` is its identity, `ti` its attributes. The attribute `_tarfile` is this archive (0) or another. -/
structure Mem where
  id : Nat
  ti : TI Nat
  deriving DecidableEq
/-- The attributes of a TarFile. `F` is a file. `made` is not an attribute: it is the identity of the next member that the archive makes. `first` is `firstmember`, which only mode 'r' sets: `none` is not set. `loaded` is `_loaded`, `rawMode` is `_mode`, `ext` is `_extfileobj`; `cls` is the name of the class.
`inodes`, `unames` and `gnames` are dictionaries, in the order of their keys. `fmt` is `format`. -/
structure TF (F : Type) where
  cls : T
  name : Option T
  mode : T
  rawMode : T
  fileobj : F
  ext : Bool
  stream : Bool
  fmt : Int
  dereference : Bool
  ignoreZeros : Bool
  encoding : T
  errors : T
  pax : List (T × T)
  debug : Int
  errorlevel : Int
  copybufsize : Option Int
  closed : Bool
  members : List Mem
  loaded : Bool
  offset : Int
  inodes : List ((Int × Int) × T)
  unames : List (Int × T)
  gnames : List (Int × T)
  first : Option (Option Mem)
  made : Nat
  deriving DecidableEq
/-- The methods of a file; `print(_, file=sys.stderr)`; the codecs and numbers; `except C` for a class `C` that is not of tarfile -/
structure FileW (U F : Type) where
  read : F → Int → M U B
  tell : F → M U Int
  seek : F → Int → M U Unit
  write : F → B → M U Unit
  close : F → M U Unit
  err : T → M U Unit
  txt : Txt
  intB : B → Py Int
  isA : String → PyExc → Bool

abbrev AM (U F α : Type) := M (TF F × U) α
def osErr (m : T) : PyExc := .named "OSError" (Zf.str m)
def noAttr (cls : T) (n : String) : PyExc := .named "AttributeError" (Zf.str (cs "'" ++ cls ++ cs "' object has no attribute '" ++ cs n ++ cs "'"))
/-- `a in b` for str -/
def inText (a b : T) : Bool := (List.range (b.length + 1)).any fun i => a.isPrefixOf (b.drop i)
/-- `a` is a part of `b`. -/
def Part (a b : T) : Prop := ∃ x y, b = x ++ (a ++ y)
theorem inText_iff {a b : T} : inText a b = true ↔ Part a b := by
  unfold inText Part; rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩; obtain ⟨y, hy⟩ := List.isPrefixOf_iff_prefix.1 h; exact ⟨b.take i, y, by rw [hy, List.take_append_drop]⟩
  · rintro ⟨x, y, rfl⟩; exact ⟨x.length, by simp; omega, by rw [List.drop_left]; exact List.isPrefixOf_iff_prefix.2 ⟨y, rfl⟩⟩
instance {a b : T} : Decidable (Part a b) := decidable_of_iff _ inText_iff

/-- `try: m except C as e: g e`, for the exceptions with `c` -/
def catch_ {U α : Type} (c : PyExc → Bool) (m : M U α) (g : PyExc → M U α) : M U α := tryX m fun e => if c e = true then some (g e) else none
theorem tries_catch {U α : Type} {c : PyExc → Bool} {m : M U α} {g : PyExc → M U α} {k : α → U → Prop} {h : PyExc → U → Prop} {s : U} : Tries (catch_ c m g s) k h ↔ Tries (m s) k fun e s => if c e = true then Tries (g e s) k h else h e s := by
  unfold catch_ tryX; rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; cases c e
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact tries_error _ _ _ _
    · rfl
  · rw [tries_ok, tries_ok]
section
variable {U F : Type} (W : FileW U F)
/-- `_check(mode)` (:3046-3053) -/
def check (mode : Option T) : AM U F Unit := do
  let s ← self_
  if s.closed = true then raise (osErr (s.cls ++ cs " is closed"))
  else match mode with
    | some m => if inText s.mode m = false then raise (osErr (cs "bad operation for mode " ++ UnicodeObj.unicodeRepr s.mode)) else pure ()
    | none => pure ()
/-- `_dbg(level, msg)` (:3105-3109) -/
def dbg (level : Int) (msg : T) : AM U F Unit := do
  if level ≤ (← self_).debug then low (W.err msg) else pure ()
/-- `NUL * n` -/
def zeros (n : Int) : B := List.replicate n.toNat 0
/-- `mode in ("a", "w", "x")` -/
def writes (m : T) : Bool := decide (m ∈ ([cs "a", cs "w", cs "x"] : List T))
/-- The `try` of `close` (:2194-2202) -/
def finishFile : AM U F Unit := do
  let s ← self_
  if writes s.mode = true then do
    low (W.write s.fileobj (zeros 1024))
    set_ fun s => { s with offset := s.offset + 1024 }
    let s ← self_
    if s.offset.fmod 10240 > 0 then low (W.write s.fileobj (zeros (10240 - s.offset.fmod 10240))) else pure ()
  else pure ()
/-- `if not self._extfileobj: self.fileobj.close()` -/
def closeOwn : AM U F Unit := do
  let s ← self_
  if s.ext = false then low (W.close s.fileobj) else pure ()
/-- `close()` (:2186-2205) -/
def close : AM U F Unit := do
  if (← self_).closed = true then return ()
  else do
    set_ fun s => { s with closed := true }
    finallyX (finishFile W) (closeOwn W)
/-- `__enter__()` (:3111-3113). `me` is the object itself by its identity, a number; 0 is None. -/
def enter (me : Nat) : AM U F Nat := do check none; return me
/-- `__exit__(type, value, traceback)` (:3115-3123); `none_` is `type is None`. -/
def exit (none_ : Bool) : AM U F Unit := do
  if none_ = true then close W
  else do
    closeOwn W
    set_ fun s => { s with closed := true }

/-! ### The statements: each step with what comes after it -/

variable {W} {h : PyExc → TF F × U → Prop} {s : TF F × U}
theorem ite_swap' {a b : Prop} [Decidable a] [Decidable b] {p q r t : Prop} (h : a ↔ ¬b) (h1 : p ↔ t) (h2 : q ↔ r) : (if a then p else q) ↔ if b then r else t := by
  by_cases c : b
  · rw [ite_eq_right fun x => h.1 x c, ite_eq_left c]; exact h2
  · rw [ite_eq_left (h.2 c), ite_eq_right c]; exact h1
/-- A closed archive is an OSError; then a mode that is no part of the text `mode`. Nothing changes. -/
def CheckIs (mode : Option T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.closed = true then h (.named "OSError" (Zf.str (s.1.cls ++ cs " is closed"))) s
  else match mode with
    | none => k () s
    | some m => if Part s.1.mode m then k () s else h (.named "OSError" (Zf.str (cs "bad operation for mode " ++ UnicodeObj.unicodeRepr s.1.mode))) s
theorem check_iff {mode : Option T} {k : Unit → TF F × U → Prop} : Tries (check mode s) k h ↔ CheckIs mode h s k := by
  unfold check CheckIs osErr; simp only [tries_bind, tries_self, tries_ite, tries_raise]
  split
  · rfl
  · cases mode with
    | none => simp only [tries_pure]
    | some m => simp only [tries_ite, tries_raise, tries_pure]; exact ite_swap' (by rw [← inText_iff]; simp) Iff.rfl Iff.rfl
theorem check_congr {mode : Option T} {k k' : Unit → TF F × U → Prop} (H : ∀ a s, k a s ↔ k' a s) : CheckIs mode h s k ↔ CheckIs mode h s k' := by
  have : k = k' := by funext a s; exact propext (H a s)
  rw [this]
/-- One line on sys.stderr if the level is at most `debug`, else nothing -/
def DbgIs (W : FileW U F) (level : Int) (msg : T) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if level ≤ s.1.debug then Out h (W.err msg) s k else k () s
theorem dbg_iff {level : Int} {msg : T} {k : Unit → TF F × U → Prop} : Tries (dbg W level msg s) k h ↔ DbgIs W level msg h s k := by
  unfold dbg DbgIs; pushO []
/-- The file is closed if the archive has opened it. -/
def OwnIs (W : FileW U F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.ext = true then k () s else Out h (W.close s.1.fileobj) s k
theorem own_iff {k : Unit → TF F × U → Prop} : Tries (closeOwn W s) k h ↔ OwnIs W h s k := by
  unfold closeOwn OwnIs; pushO []; cases s.1.ext <;> simp
/-- To write: 1024 bytes 0, the offset goes on by that, and bytes 0 up to the next multiple of 10240 -/
def EndIs (W : FileW U F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.mode = cs "a" ∨ s.1.mode = cs "w" ∨ s.1.mode = cs "x" then
    Out h (W.write s.1.fileobj (List.replicate 1024 0)) s fun _ s =>
      let s' : TF F × U := ({ s.1 with offset := s.1.offset + 1024 }, s.2)
      if s'.1.offset % 10240 = 0 then k () s' else Out h (W.write s'.1.fileobj (List.replicate (10240 - s'.1.offset % 10240).toNat 0)) s' k
  else k () s
theorem fmod_nat (a : Int) (n : Nat) : a.fmod n = a % n := Int.fmod_eq_emod_of_nonneg a (Int.natCast_nonneg n)
theorem end_iff {k : Unit → TF F × U → Prop} : Tries (finishFile W s) k h ↔ EndIs W h s k := by
  unfold finishFile EndIs writes zeros; pushO []
  refine ite_iff' (by simp) (tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl) Iff.rfl
  have e : (s.1.offset + 1024).fmod 10240 = (s.1.offset + 1024) % 10240 := fmod_nat _ 10240
  simp only [e]
  by_cases c : (s.1.offset + 1024) % 10240 = 0
  · rw [ite_eq_right (by omega), ite_eq_left c]
  · rw [ite_eq_left (by omega), ite_eq_right c]
/-- Nothing if it is closed. Else it is closed first; then the end of the archive is written; then, also after an exception, an own file is closed; an exception of that takes the place of the first. -/
def CloseIs (W : FileW U F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.closed = true then k () s
  else EndIs W (fun e s => OwnIs W h s fun _ s => h e s) ({ s.1 with closed := true }, s.2) fun _ s => OwnIs W h s k
theorem close_iff {k : Unit → TF F × U → Prop} : Tries (close W s) k h ↔ CloseIs W h s k := by
  unfold close CloseIs; pushO [own_iff, end_iff]
/-- Without an exception as close; else no end is written: an own file is closed, and then the archive is closed. -/
def ExitIs (W : FileW U F) (none_ : Bool) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if none_ = true then CloseIs W h s k else OwnIs W h s fun _ s => k () ({ s.1 with closed := true }, s.2)
theorem exit_iff {none_ : Bool} {k : Unit → TF F × U → Prop} : Tries (exit W none_ s) k h ↔ ExitIs W none_ h s k := by
  unfold exit ExitIs; pushO [own_iff, close_iff]
end
end PyLean.TextLibs.Taf
