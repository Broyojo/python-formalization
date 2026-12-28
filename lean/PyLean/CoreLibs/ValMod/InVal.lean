import PyLean.UnicodeObj.Ctype
/-!
# `inspect` on actual values: `_findclass`, `findsource`, `formatannotation`, `_signature_from_builtin`

Texts are lists of code points. What the four functions call of other objects (`getattr` of a class,
the repr, `linecache`) is any function that may raise; what they compute themselves is fixed.
-/

namespace PyLean.CoreLibs.ValMod.Ins

abbrev T := List Nat
def cs (s : String) : T := s.toList.map Char.toNat

/-- An exception: one that the function stops, with class and text, or `out e` of somebody else. -/
inductive Err (E : Type) where
  | new (cls : String) (text : T)
  | out (e : E)
  deriving DecidableEq, Repr

variable {E O : Type}

/-! ## `_findclass` (`Lib/inspect.py:707-715`) -/

/-- `s.split('.')`. -/
def splitDot : T → List T
  | [] => [[]]
  | c :: s =>
    if c = 46 then [] :: splitDot s
    else match splitDot s with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- What `func.__module__` and `func.__qualname__` give; a module name is a text or `None`. -/
structure FnO (E : Type) where
  modName : Except E (Option T)
  qual : Except E T

def follow (getattr : O → T → Except E O) : O → List T → Except E O
  | c, [] => .ok c
  | c, n :: ns => do let d ← getattr c n; follow getattr d ns

/-- `mods` is `sys.modules`, where `None` for a name counts as nothing. -/
def findClass (mods : T → Option O) (getattr : O → T → Except E O) (isclass : O → Bool) (f : FnO E) :
    Except E (Option O) := do
  match (← f.modName).bind mods with
  | none => return none
  | some c => do
    let c ← follow getattr c (splitDot (← f.qual)).dropLast
    if !isclass c then return none
    return some c

/-- `parts` joined with dots. -/
def joinDot : List T → T
  | [] => []
  | [p] => p
  | p :: ps => p ++ 46 :: joinDot ps

/-- `getattr` along the names, from `c`, up to the first that stops. -/
inductive Follows (getattr : O → T → Except E O) : O → List T → Except E O → Prop
  | done {c} : Follows getattr c [] (.ok c)
  | step {c n ns d r} : getattr c n = .ok d → Follows getattr d ns r → Follows getattr c (n :: ns) r
  | stops {c n ns e} : getattr c n = .error e → Follows getattr c (n :: ns) (.error e)

/-- **`_findclass`**: for a name `p1.p2. ... .pn.name` whose parts have no dot, the object that is
reached from the module `func.__module__` of `sys.modules` through the attributes `p1`, ..., `pn`
(not `name`), if it is a class, else `None`; `None` also if that module is not there, and then the
name is not asked for. The first exception goes on. Each text is such a name, in one way. -/
def FindClassSpec (F : (T → Option O) → (O → T → Except E O) → (O → Bool) → FnO E → Except E (Option O)) : Prop :=
  (∀ q : T, ∃ ps name, q = joinDot (ps ++ [name]) ∧ ∀ p ∈ ps ++ [name], 46 ∉ p) ∧
  ∀ mods getattr isclass (f : FnO E),
    (∀ e, f.modName = .error e → F mods getattr isclass f = .error e) ∧
    (∀ m, f.modName = .ok m → m.bind mods = none → F mods getattr isclass f = .ok none) ∧
    (∀ m c, f.modName = .ok m → m.bind mods = some c →
      (∀ e, f.qual = .error e → F mods getattr isclass f = .error e) ∧
      ∀ ps name r, (∀ p ∈ ps ++ [name], 46 ∉ p) → f.qual = .ok (joinDot (ps ++ [name])) → Follows getattr c ps r →
        (∀ e, r = .error e → F mods getattr isclass f = .error e) ∧
        (∀ d, r = .ok d → F mods getattr isclass f = .ok (if isclass d = true then some d else none)))

theorem splitDot_ne (s : T) : splitDot s ≠ [] := by
  cases s with
  | nil => simp [splitDot]
  | cons c s => unfold splitDot; split; simp; split <;> simp

theorem splitDot_join : ∀ s : T, joinDot (splitDot s) = s ∧ ∀ p ∈ splitDot s, 46 ∉ p
  | [] => by simp [splitDot, joinDot]
  | c :: s => by
    obtain ⟨h1, h2⟩ := splitDot_join s
    unfold splitDot
    by_cases hc : c = 46
    · subst hc
      rw [if_pos rfl]
      cases hs : splitDot s with
      | nil => exact absurd hs (splitDot_ne s)
      | cons p ps =>
        rw [hs] at h1 h2
        exact ⟨by simp [joinDot, h1], fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · simp
          · exact h2 q hq⟩
    · rw [if_neg hc]
      cases hs : splitDot s with
      | nil => exact absurd hs (splitDot_ne s)
      | cons p ps =>
        rw [hs] at h1 h2
        refine ⟨?_, fun q hq => ?_⟩
        · cases ps <;> simp only [joinDot] at h1 ⊢ <;> simp [h1]
        · rcases List.mem_cons.1 hq with rfl | hq
          · have := h2 p List.mem_cons_self
            simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, this⟩
          · exact h2 q (List.mem_cons_of_mem _ hq)

theorem splitDot_app (p : T) (hp : 46 ∉ p) (s : T) : splitDot (p ++ 46 :: s) = p :: splitDot s := by
  induction p with
  | nil => simp [splitDot]
  | cons c p ih =>
    have h1 : c ≠ 46 := fun e => hp (by simp [e])
    have h2 := ih fun h => hp (List.mem_cons_of_mem _ h)
    rw [List.cons_append, splitDot, if_neg h1, h2]

theorem splitDot_one (p : T) (hp : 46 ∉ p) : splitDot p = [p] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have h1 : c ≠ 46 := fun e => hp (by simp [e])
    rw [splitDot, if_neg h1, ih fun h => hp (List.mem_cons_of_mem _ h)]

theorem splitDot_joinDot : ∀ (l : List T), l ≠ [] → (∀ p ∈ l, 46 ∉ p) → splitDot (joinDot l) = l
  | [], h, _ => absurd rfl h
  | [p], _, h => splitDot_one p (h p (by simp))
  | p :: q :: l, _, h => by
    rw [joinDot, splitDot_app p (h p (by simp)) _, splitDot_joinDot (q :: l) (by simp) fun x hx =>
      h x (List.mem_cons_of_mem _ hx)]
    simp

theorem follow_of {getattr : O → T → Except E O} {c : O} {ns : List T} {r : Except E O} (h : Follows getattr c ns r) :
    follow getattr c ns = r := by
  induction h with
  | done => rfl
  | step h1 _ ih => simp only [follow, h1]; exact ih
  | stops h1 => simp only [follow, h1]; rfl

theorem findClass_spec : FindClassSpec (E := E) (O := O) findClass := by
  refine ⟨fun q => ?_, fun mods getattr isclass f => ⟨fun e h => ?_, fun m h h2 => ?_, fun m c h h2 =>
    ⟨fun e h3 => ?_, fun ps name r hd h3 hf => ⟨fun e hr => ?_, fun d hr => ?_⟩⟩⟩⟩
  · obtain ⟨h1, h2⟩ := splitDot_join q
    have := List.dropLast_concat_getLast (splitDot_ne q)
    exact ⟨_, _, by rw [this, h1], by rw [this]; exact h2⟩
  · simp only [findClass, h]; rfl
  · simp only [findClass, h, bind, Except.bind, h2]; rfl
  · simp only [findClass, h, bind, Except.bind, h2, h3]
  all_goals
    have hs : (splitDot (joinDot (ps ++ [name]))).dropLast = ps := by
      rw [splitDot_joinDot _ (by simp) hd]; simp
    simp only [findClass, h, bind, Except.bind, h2, h3, hs, follow_of hf, hr]
  cases isclass d <;> rfl

/-! ## `findsource` (`Lib/inspect.py:981-1038`) -/

/-- A code object: which one, and `co_firstlineno`. -/
structure Cd where
  id : Nat
  first : Int
  deriving DecidableEq, Repr

/-- `vars(cls)['__firstlineno__']`: an int, no such key, or an object from which 1 is not taken. -/
inductive First where
  | int (n : Int)
  | missing
  | odd
  deriving DecidableEq, Repr

/-- The argument. `dunder` is `object.__code__` where the kind of the object does not give it. -/
inductive Ob where
  | module (dunder : Option Cd)
  | cls (first : First) (dunder : Option Cd)
  | method (func : Ob)
  | func (c : Cd)
  | tb (c : Cd)
  | frame (c : Cd)
  | code (c : Cd)
  | other (dunder : Option Cd)
  deriving DecidableEq, Repr

/-- `object.__code__`; a method passes the question on to its function. -/
def Ob.dunder : Ob → Option Cd
  | .module d | .cls _ d | .other d => d
  | .method f => f.dunder
  | .func c => some c
  | _ => none

/-- `getsourcefile`, `getfile`, `getmodule` and `linecache` on this object: each is any function on
the state `S` of the outside and may raise. `Md` are the modules. -/
structure Src (S E Md : Type) where
  getsourcefile : S → S × Except E (Option T)
  getfile : S → S × Except E T
  checkcache : T → S → S × Except E Unit
  getmodule : T → S → S × Except E (Option Md)
  getlines : T → Option Md → S → S × Except E (List T)
  linesFromCode : Cd → S → S × Except E (List T)

section
variable {S Md : Type}

abbrev SM (S E α : Type) := S → S × Except (Err E) α
instance : Monad (SM S E) where
  pure a := fun s => (s, .ok a)
  bind m k := fun s => match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e)
def call {α : Type} (m : S → S × Except E α) : SM S E α := fun s =>
  match m s with
  | (s', .ok a) => (s', .ok a)
  | (s', .error e) => (s', .error (.out e))
def osErr {α : Type} (t : String) : SM S E α := fun s => (s, .error (.new "OSError" (cs t)))

def startsLt (t : T) : Bool := t.head? == some 60
def endsGt (t : T) : Bool := t.getLast? == some 62
def endsFwork (t : T) : Bool := (cs ".fwork").isSuffixOf t

/-- The part from `if ismethod(object)` on (`:1022-1038`): the objects one after the other. -/
def lineOfCode (ls : List T) (ob : Ob) : SM S E (List T × Int) := do
  let ob := match ob with | .method f => f | o => o
  let ob := match ob with | .func c => Ob.code c | o => o
  let ob := match ob with | .tb c => Ob.frame c | o => o
  let ob := match ob with | .frame c => Ob.code c | o => o
  match ob with
  | .code c =>
    let lnum := c.first - 1
    if lnum ≥ ls.length then osErr "lineno is out of bounds"
    return (ls, lnum)
  | _ => osErr "could not find code object"

/-- The body up to the name of the file (`:990-1001`). -/
def fileP (P : Src S E Md) : SM S E T := do
  let src ← call P.getsourcefile
  match src.filter (· ≠ []) with
  | some f => do call (P.checkcache f); pure f
  | none => do
    let f ← call P.getfile
    if !(startsLt f && endsGt f) || endsFwork f then osErr "source code not available"
    pure f

/-- The lines (`:1003-1011`). -/
def linesP (P : Src S E Md) (ob : Ob) (file : T) : SM S E (List T) := do
  match ← call (P.getmodule file) with
  | some m => do
    let ls ← call (P.getlines file (some m))
    if ls.isEmpty && startsLt file then
      match ob.dunder with
      | some c => call (P.linesFromCode c)
      | none => pure ls
    else pure ls
  | none => call (P.getlines file none)

/-- The index of the line (`:1013-1038`). -/
def endP (ob : Ob) (ls : List T) : SM S E (List T × Int) := do
  if ls.isEmpty then osErr "could not get source code"
  match ob with
  | .module _ => return (ls, 0)
  | .cls first _ => match first with
    | .int n =>
      let lnum := n - 1
      if lnum ≥ ls.length then osErr "lineno is out of bounds"
      return (ls, lnum)
    | _ => osErr "source code not available"
  | ob => lineOfCode ls ob

/-- **`findsource`** (`:981-1038`), cut in three. -/
def findSource (P : Src S E Md) (ob : Ob) : SM S E (List T × Int) := do
  let file ← fileP P
  let ls ← linesP P ob file
  endP ob ls

/-- The file name that is used, with the calls that find it. -/
inductive FileOf (P : Src S E Md) : S → S → Except (Err E) T → Prop
  | srcRaises {s s1 e} : P.getsourcefile s = (s1, .error e) → FileOf P s s1 (.error (.out e))
  | source {s s1 s2 f} : P.getsourcefile s = (s1, .ok (some f)) → f ≠ [] → P.checkcache f s1 = (s2, .ok ()) →
      FileOf P s s2 (.ok f)
  | cacheRaises {s s1 s2 f e} : P.getsourcefile s = (s1, .ok (some f)) → f ≠ [] →
      P.checkcache f s1 = (s2, .error e) → FileOf P s s2 (.error (.out e))
  | fileRaises {s s1 s2 r e} : P.getsourcefile s = (s1, .ok r) → (r = none ∨ r = some []) →
      P.getfile s1 = (s2, .error e) → FileOf P s s2 (.error (.out e))
  /-- `<...>`, but not `<....fwork` (which cannot end in `>`). -/
  | special {s s1 s2 r t} : P.getsourcefile s = (s1, .ok r) → (r = none ∨ r = some []) →
      P.getfile s1 = (s2, .ok (60 :: t ++ [62])) → FileOf P s s2 (.ok (60 :: t ++ [62]))
  | no {s s1 s2 r f} : P.getsourcefile s = (s1, .ok r) → (r = none ∨ r = some []) → P.getfile s1 = (s2, .ok f) →
      (∀ t, f ≠ 60 :: t ++ [62]) →
      FileOf P s s2 (.error (.new "OSError" (cs "source code not available")))

/-- The lines of the file `f`, with the calls that read them: from the module if there is one; for a
name with `<` whose module has none, those of the code of the object. -/
inductive LinesOf (P : Src S E Md) (ob : Ob) (f : T) : S → S → Except (Err E) (List T) → Prop
  | modRaises {s s1 e} : P.getmodule f s = (s1, .error e) → LinesOf P ob f s s1 (.error (.out e))
  | stops {s s1 s2 m e} : P.getmodule f s = (s1, .ok m) → P.getlines f m s1 = (s2, .error e) →
      LinesOf P ob f s s2 (.error (.out e))
  | got {s s1 s2 m ls} : P.getmodule f s = (s1, .ok m) → P.getlines f m s1 = (s2, .ok ls) →
      ¬ (ls = [] ∧ m.isSome ∧ f.head? = some 60 ∧ ob.dunder.isSome) → LinesOf P ob f s s2 (.ok ls)
  | code {s s1 s2 s3 m c ls} : P.getmodule f s = (s1, .ok (some m)) → P.getlines f (some m) s1 = (s2, .ok []) →
      f.head? = some 60 → ob.dunder = some c → P.linesFromCode c s2 = (s3, .ok ls) → LinesOf P ob f s s3 (.ok ls)
  | codeRaises {s s1 s2 s3 m c e} : P.getmodule f s = (s1, .ok (some m)) → P.getlines f (some m) s1 = (s2, .ok []) →
      f.head? = some 60 → ob.dunder = some c → P.linesFromCode c s2 = (s3, .error e) →
      LinesOf P ob f s s3 (.error (.out e))

/-- The code object of a function, traceback, frame or code object. -/
inductive CodeOf : Ob → Cd → Prop
  | func {c} : CodeOf (.func c) c
  | tb {c} : CodeOf (.tb c) c
  | frame {c} : CodeOf (.frame c) c
  | code {c} : CodeOf (.code c) c

/-- The object has the first line `n`, counted from 1: the `__firstlineno__` in the dict of the class
itself, or `co_firstlineno` of its code, of a method that of its function. -/
inductive FirstLine : Ob → Int → Prop
  | cls {n d} : FirstLine (.cls (.int n) d) n
  | code {ob c} : CodeOf ob c → FirstLine ob c.first
  | method {ob c} : CodeOf ob c → FirstLine (.method ob) c.first

/-- **`findsource`**: the lines, and the index of the first line of the object: 0 for a module, and
`n - 1` for an object whose first line is `n`; `OSError` for a number beyond the lines, for a class
without a number, and for any other object. -/
def FindSourceSpec (F : Src S E Md → Ob → S → S × Except (Err E) (List T × Int)) : Prop :=
  ∀ (P : Src S E Md) (ob : Ob) (s s1 : S),
    (∃ s' r, FileOf P s s' r) ∧
    (∀ e, FileOf P s s1 (.error e) → F P ob s = (s1, .error e)) ∧
    (∀ f, FileOf P s s1 (.ok f) →
      (∃ s' r, LinesOf P ob f s1 s' r) ∧
      (∀ s2 e, LinesOf P ob f s1 s2 (.error e) → F P ob s = (s2, .error e)) ∧
      (∀ s2, LinesOf P ob f s1 s2 (.ok []) →
        F P ob s = (s2, .error (.new "OSError" (cs "could not get source code")))) ∧
      (∀ s2 ls, LinesOf P ob f s1 s2 (.ok ls) → ls ≠ [] →
        (∀ d, ob = .module d → F P ob s = (s2, .ok (ls, 0))) ∧
        (∀ n, FirstLine ob n → n ≤ ls.length → F P ob s = (s2, .ok (ls, n - 1))) ∧
        (∀ n, FirstLine ob n → n > ls.length →
          F P ob s = (s2, .error (.new "OSError" (cs "lineno is out of bounds")))) ∧
        (∀ x d, ob = .cls x d → (∀ n, x ≠ .int n) →
          F P ob s = (s2, .error (.new "OSError" (cs "source code not available")))) ∧
        ((∀ n, ¬ FirstLine ob n) → (∀ d, ob ≠ .module d) → (∀ x d, ob ≠ .cls x d) →
          F P ob s = (s2, .error (.new "OSError" (cs "could not find code object"))))))

theorem smb {α β : Type} (m : SM S E α) (k : α → SM S E β) (s : S) : (m >>= k) s =
    match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e) := rfl
@[simp] theorem smp {α : Type} (a : α) (s : S) : (pure a : SM S E α) s = (s, .ok a) := rfl

def outE {α : Type} : Except E α → Except (Err E) α
  | .ok a => .ok a
  | .error e => .error (.out e)

theorem call_run {α : Type} (m : S → S × Except E α) (s s' : S) (r : Except E α) (h : m s = (s', r)) :
    (call m : SM S E α) s = (s', outE r) := by
  unfold call; rw [h]; cases r <;> rfl

/-- `startswith('<') and endswith('>')`. -/
theorem special_iff (f : T) : (startsLt f && endsGt f) = true ↔ ∃ t, f = 60 :: t ++ [62] := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, startsLt, endsGt, beq_iff_eq] at h
    cases f with
    | nil => simp at h
    | cons c f =>
      obtain ⟨h1, h2⟩ := h
      simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
      cases hf : f with
      | nil => subst hf; simp at h2
      | cons d g =>
        have hne : f ≠ [] := by rw [hf]; simp
        rw [List.getLast?_cons] at h2
        rw [List.getLast?_eq_some_getLast hne] at h2
        simp only [Option.getD_some, Option.some.injEq] at h2
        refine ⟨f.dropLast, ?_⟩
        rw [← hf, ← h2, List.cons_append, List.dropLast_concat_getLast hne]
  · rintro ⟨t, rfl⟩
    have : (60 :: t ++ [62]).getLast? = some 62 := List.getLast?_concat
    simp only [startsLt, endsGt, this]; rfl

theorem fwork_no (t : T) : endsFwork (60 :: t ++ [62]) = false := by
  unfold endsFwork
  rw [Bool.eq_false_iff]
  intro h
  rw [List.isSuffixOf_iff_suffix] at h
  obtain ⟨u, hu⟩ := h
  have h1 : (60 :: t ++ [62]).getLast? = some 62 := List.getLast?_concat
  have h2 := congrArg List.getLast? hu
  rw [h1] at h2
  simp [cs] at h2

theorem fileP_of {P : Src S E Md} {s s' : S} {r : Except (Err E) T} (h : FileOf P s s' r) : fileP P s = (s', r) := by
  have hf : ∀ r : Option T, (r = none ∨ r = some []) → r.filter (fun x => decide (x ≠ [])) = none := by
    rintro r (rfl | rfl) <;> simp
  have hg : ∀ f : T, f ≠ [] → (some f).filter (fun x => decide (x ≠ [])) = some f := by
    intro f hf; simp [Option.filter, hf]
  cases h with
  | srcRaises h => simp only [fileP, smb, outE, call_run _ _ _ _ h]
  | source h h2 h3 =>
    simp only [fileP, smb, call_run _ _ _ _ h, outE, hg _ h2, call_run _ _ _ _ h3, smp]
  | cacheRaises h h2 h3 =>
    simp only [fileP, smb, call_run _ _ _ _ h, outE, hg _ h2, call_run _ _ _ _ h3]
  | fileRaises h h2 h3 => simp only [fileP, smb, outE, call_run _ _ _ _ h, hf _ h2, call_run _ _ _ _ h3]
  | @special _ _ _ t h h2 h3 =>
    simp only [fileP, smb, outE, call_run _ _ _ _ h, hf _ h2, call_run _ _ _ _ h3, (special_iff _).2 ⟨t, rfl⟩, fwork_no,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, smp]
  | @no _ _ _ f h h2 h3 h4 =>
    have : (startsLt f && endsGt f) = false := by
      rw [Bool.eq_false_iff]; intro hx; obtain ⟨t, ht⟩ := (special_iff _).1 hx; exact h4 t ht
    simp only [fileP, smb, outE, call_run _ _ _ _ h, hf _ h2, call_run _ _ _ _ h3, this, Bool.not_false, Bool.true_or, ite_true,
      osErr]

theorem file_total (P : Src S E Md) (s : S) : ∃ s' r, FileOf P s s' r := by
  cases h : P.getsourcefile s with
  | mk s1 r =>
    have rest : ∀ r, (r = none ∨ r = some []) → P.getsourcefile s = (s1, .ok r) → ∃ s' r, FileOf P s s' r := by
      intro r hr h
      cases h2 : P.getfile s1 with
      | mk s2 q => cases q with
        | error e => exact ⟨_, _, .fileRaises h hr h2⟩
        | ok f =>
          by_cases hx : ∃ t, f = 60 :: t ++ [62]
          · obtain ⟨t, rfl⟩ := hx; exact ⟨_, _, .special h hr h2⟩
          · exact ⟨_, _, .no h hr h2 fun t ht => hx ⟨t, ht⟩⟩
    cases r with
    | error e => exact ⟨_, _, .srcRaises h⟩
    | ok r => cases r with
      | none => exact rest none (.inl rfl) h
      | some f =>
        by_cases hf : f = []
        · subst hf; exact rest _ (.inr rfl) h
        · cases h2 : P.checkcache f s1 with
          | mk s2 q => cases q with
            | error e => exact ⟨_, _, .cacheRaises h hf h2⟩
            | ok u => exact ⟨_, _, .source h hf h2⟩

theorem linesP_of {P : Src S E Md} {ob : Ob} {f : T} {s s' : S} {r : Except (Err E) (List T)}
    (h : LinesOf P ob f s s' r) : linesP P ob f s = (s', r) := by
  cases h with
  | modRaises h => simp only [linesP, smb, outE, call_run _ _ _ _ h]
  | @stops _ _ m e h h2 =>
    cases m <;> simp only [linesP, smb, outE, call_run _ _ _ _ h, call_run _ _ _ _ h2]
  | @got _ _ m ls h h2 h3 =>
    cases m with
    | none => simp only [linesP, smb, outE, call_run _ _ _ _ h, call_run _ _ _ _ h2]
    | some m =>
      simp only [linesP, smb, outE, call_run _ _ _ _ h, call_run _ _ _ _ h2]
      by_cases hc : (ls.isEmpty && startsLt f) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, List.isEmpty_iff, startsLt, beq_iff_eq] at hc
        have : ob.dunder = none := by
          cases hd : ob.dunder with
          | none => rfl
          | some c => exact absurd ⟨hc.1, rfl, hc.2, by rw [hd]; rfl⟩ h3
        rw [this]; rfl
      · rw [if_neg hc]; rfl
  | code h h2 h3 h4 h5 =>
    have : startsLt f = true := by simp [startsLt, h3]
    simp only [linesP, smb, outE, call_run _ _ _ _ h, call_run _ _ _ _ h2, List.isEmpty_nil, this, Bool.and_self, ite_true, h4,
      call_run _ _ _ _ h5]
  | codeRaises h h2 h3 h4 h5 =>
    have : startsLt f = true := by simp [startsLt, h3]
    simp only [linesP, smb, outE, call_run _ _ _ _ h, call_run _ _ _ _ h2, List.isEmpty_nil, this, Bool.and_self, ite_true, h4,
      call_run _ _ _ _ h5]

theorem lines_total (P : Src S E Md) (ob : Ob) (f : T) (s : S) : ∃ s' r, LinesOf P ob f s s' r := by
  cases h : P.getmodule f s with
  | mk s1 q => cases q with
    | error e => exact ⟨_, _, .modRaises h⟩
    | ok m => cases h2 : P.getlines f m s1 with
      | mk s2 q => cases q with
        | error e => exact ⟨_, _, .stops h h2⟩
        | ok ls =>
          by_cases hc : ls = [] ∧ m.isSome ∧ f.head? = some 60 ∧ ob.dunder.isSome
          · obtain ⟨rfl, h4, h5, h6⟩ := hc
            obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 h4
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h6
            cases h7 : P.linesFromCode c s2 with
            | mk s3 q => cases q with
              | error e => exact ⟨_, _, .codeRaises h h2 h5 hc h7⟩
              | ok ls => exact ⟨_, _, .code h h2 h5 hc h7⟩
          · exact ⟨_, _, .got h h2 hc⟩

theorem endP_code (ls : List T) (c : Cd) (s : S) :
    (if (c.first - 1) ≥ ls.length then osErr "lineno is out of bounds" else pure (ls, c.first - 1) : SM S E _) s =
      if c.first ≤ ls.length then (s, .ok (ls, c.first - 1))
      else (s, .error (.new "OSError" (cs "lineno is out of bounds"))) := by
  by_cases h : c.first ≤ ls.length
  · rw [if_pos h, if_neg (by omega)]; rfl
  · rw [if_neg h, if_pos (by omega)]; rfl

theorem endP_line (ob : Ob) (ls : List T) (hls : ls ≠ []) (n : Int) (h : FirstLine ob n) (s : S) :
    (endP ob ls : SM S E _) s = if n ≤ ls.length then (s, .ok (ls, n - 1))
      else (s, .error (.new "OSError" (cs "lineno is out of bounds"))) := by
  have he : ls.isEmpty = false := by simpa using hls
  have k := fun c => endP_code (E := E) ls c s
  cases h with
  | cls =>
    rw [← k ⟨0, n⟩]
    simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp]
    split <;> rfl
  | @code ob c h =>
    rw [← k c]
    cases h <;>
    · simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp, lineOfCode]
      split <;> rfl
  | @method ob c h =>
    rw [← k c]
    cases h <;>
    · simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp, lineOfCode]
      split <;> rfl

theorem endP_none (ob : Ob) (ls : List T) (hls : ls ≠ []) (h : ∀ n, ¬ FirstLine ob n) (hm : ∀ d, ob ≠ .module d)
    (hc : ∀ x d, ob ≠ .cls x d) (s : S) :
    (endP ob ls : SM S E _) s = (s, .error (.new "OSError" (cs "could not find code object"))) := by
  have he : ls.isEmpty = false := by simpa using hls
  cases ob with
  | module d => exact absurd rfl (hm d)
  | cls x d => exact absurd rfl (hc x d)
  | func c => exact absurd (.code .func) (h c.first)
  | tb c => exact absurd (.code .tb) (h c.first)
  | frame c => exact absurd (.code .frame) (h c.first)
  | code c => exact absurd (.code .code) (h c.first)
  | other d => simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp, lineOfCode]; rfl
  | method f =>
    cases f with
    | func c => exact absurd (.method .func) (h c.first)
    | tb c => exact absurd (.method .tb) (h c.first)
    | frame c => exact absurd (.method .frame) (h c.first)
    | code c => exact absurd (.method .code) (h c.first)
    | _ => simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp, lineOfCode]; rfl

theorem findSource_spec : FindSourceSpec (S := S) (E := E) (Md := Md) findSource := by
  intro P ob s s1
  refine ⟨file_total P s, fun e h => ?_, fun f h => ⟨lines_total P ob f s1, fun s2 e h2 => ?_, fun s2 h2 => ?_,
    fun s2 ls h2 hls => ?_⟩⟩
  · simp only [findSource, smb, fileP_of h]
  · simp only [findSource, smb, fileP_of h, linesP_of h2]
  · simp only [findSource, smb, fileP_of h, linesP_of h2]; rfl
  · have key : findSource P ob s = endP ob ls s2 := by simp only [findSource, smb, fileP_of h, linesP_of h2]
    rw [key]
    have he : ls.isEmpty = false := by simpa using hls
    refine ⟨fun d hd => ?_, fun n hn hle => ?_, fun n hn hle => ?_, fun x d hx hn => ?_, fun h1 h2 h3 => ?_⟩
    · subst hd; simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp]
    · rw [endP_line ob ls hls n hn, if_pos hle]
    · rw [endP_line ob ls hls n hn, if_neg (by omega)]
    · subst hx
      cases x with
      | int n => exact absurd rfl (hn n)
      | _ => simp only [endP, he, Bool.false_eq_true, ite_false, smb, smp]; rfl
    · exact endP_none ob ls hls h1 h2 h3 s2

end

/-! ## `formatannotation` (`Lib/inspect.py:1373-1389`) -/

/-- The value of `__module__`, or its absence. -/
inductive Mv where
  | missing
  | none
  | text (t : T)
  | int (n : Int)
  deriving DecidableEq, Repr

inductive Kind (E : Type) where
  | str (t : T)
  /-- `types.GenericAlias`, with its `str()`. -/
  | alias (s : Except E T)
  /-- A class, with `__qualname__`. -/
  | type (qual : T)
  /-- `ForwardRef`, with `__forward_arg__`. -/
  | fref (arg : T)
  | other

structure Ann (E : Type) where
  kind : Kind E
  mod : Mv
  repr : Except E T

/-- `[\\w.]` for a text. -/
def isRun (c : Nat) : Bool := (UnicodeObj.isAlnum c || c == 95) || c == 46

/-- `text.removeprefix('typing.')`. -/
def noTyping (t : T) : T := if (cs "typing.").isPrefixOf t then t.drop 7 else t

/-- `re.sub(r'[\\w\\.]+', repl, s)`: `cur` is the match so far. -/
def subRuns (cur : T) : T → T
  | [] => noTyping cur
  | c :: s => if isRun c then subRuns (cur ++ [c]) s else noTyping cur ++ c :: subRuns [] s

def typeErr (tn : String) : Err E := .new "TypeError" (cs ("unsupported operand type(s) for +: '" ++ tn ++ "' and 'str'"))

def fmtAnn (a : Ann E) (base : Mv) (quote : Bool) : Except (Err E) T := do
  if !quote then if let .str t := a.kind then return t
  if a.mod = .text (cs "typing") then
    match a.repr with
    | .ok r => return subRuns [] r
    | .error e => throw (.out e)
  match a.kind with
  | .alias s => match s with
    | .ok r => return r
    | .error e => throw (.out e)
  | .type qual =>
    if a.mod = .text (cs "builtins") ∨ a.mod = base then return qual
    match a.mod with
    | .text m => return m ++ cs "." ++ qual
    | .int _ => throw (typeErr "int")
    | _ => throw (typeErr "NoneType")
  | .fref arg => return arg
  | _ => match a.repr with
    | .ok r => return r
    | .error e => throw (.out e)

/-- `s` cut into pieces: the longest stretches of word characters and dots, and every other
character by itself. -/
inductive Pieces : T → List T → Prop
  | nil : Pieces [] []
  | other {c s ps} : isRun c = false → Pieces s ps → Pieces (c :: s) ([c] :: ps)
  | run {r s ps} : r ≠ [] → (∀ c ∈ r, isRun c = true) → (∀ c, s.head? = some c → isRun c = false) → Pieces s ps →
      Pieces (r ++ s) (r :: ps)

/-- `q` is `p` without `typing.` at its start, if that is there. -/
def Stripped (p q : T) : Prop := p = cs "typing." ++ q ∨ (q = p ∧ ∀ u, p ≠ cs "typing." ++ u)

/-- Each piece of `ps` stripped. -/
inductive AllStripped : List T → List T → Prop
  | nil : AllStripped [] []
  | cons {p q ps qs} : Stripped p q → AllStripped ps qs → AllStripped (p :: ps) (q :: qs)

/-- **`formatannotation(annotation, base_module, quote_annotation_strings=quote)`**. -/
def FmtSpec (F : Ann E → Mv → Bool → Except (Err E) T) : Prop :=
  (∀ s, ∃ ps qs, Pieces s ps ∧ AllStripped ps qs) ∧
  ∀ (a : Ann E) (base : Mv) (quote : Bool),
    (∀ t, a.kind = .str t → quote = false → F a base quote = .ok t) ∧
    ((quote = true ∨ ∀ t, a.kind ≠ .str t) →
      (a.mod = .text (cs "typing") →
        (∀ e, a.repr = .error e → F a base quote = .error (.out e)) ∧
        (∀ r ps qs, a.repr = .ok r → Pieces r ps → AllStripped ps qs →
          F a base quote = .ok qs.flatten)) ∧
      (a.mod ≠ .text (cs "typing") →
        (∀ s, a.kind = .alias s → F a base quote = s.mapError .out) ∧
        (∀ q, a.kind = .type q →
          ((a.mod = .text (cs "builtins") ∨ a.mod = base) → F a base quote = .ok q) ∧
          (a.mod ≠ .text (cs "builtins") → a.mod ≠ base →
            (∀ m, a.mod = .text m → F a base quote = .ok (joinDot [m, q])) ∧
            (∀ n, a.mod = .int n → F a base quote = .error (typeErr "int")) ∧
            (a.mod = .none → F a base quote = .error (typeErr "NoneType")))) ∧
        (∀ t, a.kind = .fref t → F a base quote = .ok t) ∧
        ((a.kind = .other ∨ ∃ t, a.kind = .str t) → F a base quote = a.repr.mapError .out)))

theorem noTyping_stripped {p q : T} (h : Stripped p q) : noTyping p = q := by
  unfold noTyping
  rcases h with rfl | ⟨rfl, h⟩
  · rw [if_pos (by rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append _ _)]
    exact List.drop_left' (by decide)
  · rw [if_neg]
    rw [List.isPrefixOf_iff_prefix]
    rintro ⟨u, hu⟩; exact h u hu.symm

theorem subRuns_run (r : T) (hr : ∀ c ∈ r, isRun c = true) : ∀ (cur s : T), subRuns cur (r ++ s) = subRuns (cur ++ r) s := by
  induction r with
  | nil => intro cur s; simp
  | cons c r ih =>
    intro cur s
    rw [List.cons_append, subRuns, if_pos (hr c (by simp)), ih (fun d hd => hr d (by simp [hd]))]
    simp

theorem subRuns_end (cur s : T) (h : ∀ c, s.head? = some c → isRun c = false) :
    subRuns cur s = noTyping cur ++ subRuns [] s := by
  have h0 : noTyping [] = [] := by decide
  cases s with
  | nil => simp [subRuns, h0]
  | cons c s =>
    have := h c rfl
    simp [subRuns, this, h0]

theorem subRuns_pieces {s : T} {ps : List T} (h : Pieces s ps) : ∀ qs, AllStripped ps qs →
    subRuns [] s = qs.flatten := by
  have h0 : noTyping [] = [] := by decide
  induction h with
  | nil => intro qs hq; cases hq; exact h0
  | @other c s ps hc _ ih =>
    intro qs hq
    cases hq with
    | cons h1 h2 =>
      rename_i q qs
      have h3 := noTyping_stripped h1
      have h4 : noTyping [c] = [c] := by
        unfold noTyping
        rw [if_neg]
        rw [List.isPrefixOf_iff_prefix]
        rintro ⟨u, hu⟩
        have := congrArg List.length hu
        simp [cs] at this
      rw [subRuns, if_neg (by simp [hc]), h0, ih qs h2, ← h3, h4]; simp
  | @run r s ps _ hr hs _ ih =>
    intro qs hq
    cases hq with
    | cons h1 h2 =>
      rw [subRuns_run r hr, List.nil_append, subRuns_end _ _ hs, ih _ h2, noTyping_stripped h1]; simp

theorem pieces_total : ∀ (n : Nat) (s : T), s.length ≤ n → ∃ ps, Pieces s ps
  | 0, s, h => by
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact ⟨[], .nil⟩
  | n + 1, [], _ => ⟨[], .nil⟩
  | n + 1, c :: s, h => by
    by_cases hc : isRun c = true
    · have e := List.takeWhile_append_dropWhile (p := isRun) (l := c :: s)
      have hl : ((c :: s).dropWhile isRun).length ≤ n := by
        simp only [List.dropWhile_cons, hc, ite_true]
        have := (List.dropWhile_sublist (p := isRun) (l := s)).length_le
        simp at h; omega
      obtain ⟨ps, hp⟩ := pieces_total n _ hl
      refine ⟨_, e ▸ Pieces.run (r := (c :: s).takeWhile isRun) (s := (c :: s).dropWhile isRun) ?_ ?_ ?_ hp⟩
      · simp [hc]
      · intro d hd; exact List.all_eq_true.1 (List.all_takeWhile (l := c :: s) (p := isRun)) d hd
      · intro d hd
        have := List.head?_dropWhile_not isRun (c :: s)
        rw [hd] at this; simpa using this
    · obtain ⟨ps, hp⟩ := pieces_total n s (by simp at h; omega)
      exact ⟨_, .other (by simpa using hc) hp⟩

theorem stripped_total (ps : List T) : ∃ qs, AllStripped ps qs := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨qs, h⟩ := ih
    by_cases hp : ∃ u, p = cs "typing." ++ u
    · obtain ⟨u, rfl⟩ := hp; exact ⟨u :: qs, .cons (.inl rfl) h⟩
    · exact ⟨p :: qs, .cons (.inr ⟨rfl, fun u hu => hp ⟨u, hu⟩⟩) h⟩

theorem fmtAnn_spec : FmtSpec (E := E) fmtAnn := by
  refine ⟨fun s => ?_, fun a base quote => ⟨fun t hk hq => ?_, fun hs => ⟨fun hm => ⟨fun e he => ?_, fun r ps qs hr hp hq => ?_⟩,
    fun hm => ⟨fun s hk => ?_, fun q hk => ⟨fun hb => ?_, fun h1 h2 => ⟨fun m hx => ?_, fun n hx => ?_, fun hx => ?_⟩⟩,
      fun t hk => ?_, fun hk => ?_⟩⟩⟩⟩
  · obtain ⟨ps, h⟩ := pieces_total _ s (Nat.le_refl _)
    obtain ⟨qs, h2⟩ := stripped_total ps
    exact ⟨ps, qs, h, h2⟩
  · subst hq; simp only [fmtAnn, hk]; rfl
  all_goals
    rcases a with ⟨k, m0, r0⟩
    simp only at *
  · have : fmtAnn ⟨k, m0, r0⟩ base quote = .error (.out e) := by
      subst hm he
      cases quote <;> cases k <;> first | rfl | (rcases hs with h | h <;> first | cases h | exact absurd rfl (h _))
    exact this
  · have : fmtAnn ⟨k, m0, r0⟩ base quote = .ok (subRuns [] r) := by
      subst hm hr
      cases quote <;> cases k <;> first | rfl | (rcases hs with h | h <;> first | cases h | exact absurd rfl (h _))
    rw [this, subRuns_pieces hp qs hq]
  · subst hk
    cases quote <;> cases s <;> simp [fmtAnn, hm, bind, Except.bind, pure, Except.pure, Except.mapError, throw, throwThe, MonadExceptOf.throw]
  · subst hk
    cases quote <;> simp [fmtAnn, hm, hb, bind, Except.bind, pure, Except.pure]
  · subst hk hx
    have h3 : ¬ (Mv.text m = Mv.text (cs "builtins") ∨ Mv.text m = base) := fun h => h.elim h1 h2
    have e : joinDot [m, q] = m ++ cs "." ++ q := by simp [joinDot, cs]
    rw [e]
    cases quote <;> simp only [fmtAnn, if_neg hm, if_neg h3, bind, Except.bind, pure, Except.pure, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false]
  · subst hk hx
    cases quote <;> simp [fmtAnn, h2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · subst hk hx
    cases quote <;> simp [fmtAnn, h2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · subst hk
    cases quote <;> simp [fmtAnn, hm, bind, Except.bind, pure, Except.pure]
  · rcases hk with rfl | ⟨t, rfl⟩
    · cases quote <;> cases r0 <;> simp [fmtAnn, hm, bind, Except.bind, pure, Except.pure, Except.mapError, throw, throwThe, MonadExceptOf.throw]
    · cases quote with
      | true => cases r0 <;> simp [fmtAnn, hm, bind, Except.bind, pure, Except.pure, Except.mapError, throw, throwThe, MonadExceptOf.throw]
      | false => rcases hs with h | h; cases h; exact absurd rfl (h t)

/-! ## `_signature_from_builtin` (`Lib/inspect.py:2307-2320`) -/

/-- What the function asks; `Sg` are the signatures. `sigText` is `getattr(func, '__text_signature__',
None)`: a text or `None`. -/
structure Bi (O Sg E : Type) where
  isBuiltin : O → Except E Bool
  sigText : O → Except E (Option T)
  repr : O → Except E T
  fromstr : O → O → T → Bool → Except E Sg

variable {Sg : Type}

def lift {α : Type} : Except E α → Except (Err E) α
  | .ok a => .ok a
  | .error e => .error (.out e)

def fromBuiltin (P : Bi O Sg E) (cls func : O) (skip : Bool) : Except (Err E) Sg := do
  if !(← lift (P.isBuiltin func)) then
    throw (.new "TypeError" ((← lift (P.repr func)) ++ cs " is not a Python builtin function"))
  let s ← lift (P.sigText func)
  match s.filter (· ≠ []) with
  | none => throw (.new "ValueError" (cs "no signature found for builtin " ++ (← lift (P.repr func))))
  | some s => lift (P.fromstr cls func s skip)

/-- **`_signature_from_builtin(cls, func, skip_bound_arg)`**: for a function that
`_signature_is_builtin` lets through and that has a text signature which is not empty, what
`_signature_fromstr(cls, func, text, skip_bound_arg)` gives or raises, for these four in this order;
else `TypeError`, or `ValueError`, with the repr of the function. -/
def FromBuiltinSpec (F : Bi O Sg E → O → O → Bool → Except (Err E) Sg) : Prop :=
  ∀ (P : Bi O Sg E) (cls func : O) (skip : Bool),
    let fails (r : Except (Err E) Sg) (c : String) (a b : T) : Prop :=
      (∀ t, P.repr func = .ok t → r = .error (.new c (a ++ t ++ b))) ∧
      (∀ e, P.repr func = .error e → r = .error (.out e))
    (∀ e, P.isBuiltin func = .error e → F P cls func skip = .error (.out e)) ∧
    (P.isBuiltin func = .ok false → fails (F P cls func skip) "TypeError" [] (cs " is not a Python builtin function")) ∧
    (P.isBuiltin func = .ok true →
      (∀ e, P.sigText func = .error e → F P cls func skip = .error (.out e)) ∧
      ((P.sigText func = .ok none ∨ P.sigText func = .ok (some [])) →
        fails (F P cls func skip) "ValueError" (cs "no signature found for builtin ") []) ∧
      (∀ t, P.sigText func = .ok (some t) → t ≠ [] →
        F P cls func skip = (P.fromstr cls func t skip).mapError .out))

theorem fromBuiltin_spec : FromBuiltinSpec (O := O) (Sg := Sg) (E := E) fromBuiltin := by
  intro P cls func skip
  refine ⟨fun e h => ?_, fun h => ⟨fun t ht => ?_, fun e he => ?_⟩, fun h => ⟨fun e h2 => ?_, fun h2 => ⟨fun t ht => ?_, fun e he => ?_⟩,
    fun t h2 h3 => ?_⟩⟩
  · simp [fromBuiltin, h, lift, bind, Except.bind]
  · simp [fromBuiltin, h, ht, lift, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [fromBuiltin, h, he, lift, bind, Except.bind]
  · simp [fromBuiltin, h, h2, lift, bind, Except.bind, pure, Except.pure]
  · rcases h2 with h2 | h2 <;>
      simp [fromBuiltin, h, h2, ht, lift, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Option.filter]
  · rcases h2 with h2 | h2 <;>
      simp [fromBuiltin, h, h2, he, lift, bind, Except.bind, pure, Except.pure, Option.filter]
  · cases hq : P.fromstr cls func t skip <;>
      simp [fromBuiltin, h, h2, h3, hq, lift, bind, Except.bind, pure, Except.pure, Option.filter, Except.mapError]

end PyLean.CoreLibs.ValMod.Ins
