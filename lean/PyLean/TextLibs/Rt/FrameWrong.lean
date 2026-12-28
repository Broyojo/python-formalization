import PyLean.TextLibs.Rt.Frame2

/-! Wrong functions for the laws of Frame.lean and Frame2.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Fr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt hiding unmodelled see

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def shows (r : Except PyExc V × Heap) : List Nat := match r.1 with | .ok v => 0 :: enc v | .error e => 1 :: cs e.className

def typed (m : V) (q : T) : St := stOf [(0, "_have_exc_type", .bool true), (0, "exc_type_module", m), (0, "exc_type_qualname", .str q)]
def typeOf (F : V → T → T) (k : V) : Mt V := do match ← attrT "exc_type_qualname" k with | .str q => return .str (F (← attrT "exc_type_module" k) q) | _ => lost
theorem type_at {f : V → Mt V} (h : TypeLaw f) (m q : T) : shows (see (f (.obj 0) (typed (.str m) q))) = 0 :: enc (.str (if m = cs "__main__" ∨ m = cs "builtins" then q else m ++ 46 :: q)) := by rw [((h _ 0 q rfl).2 rfl).1 m rfl]; rfl
theorem type_none {f : V → Mt V} (h : TypeLaw f) (q : T) : shows (see (f (.obj 0) (typed .none q))) = 0 :: enc (.str (cs "<unknown>." ++ q)) := by rw [((h _ 0 q rfl).2 rfl).2 (.inl rfl)]; rfl
/-- The module always; never; `__main__` is shown; `None` for a module that is no text -/
theorem type_wrong : ¬TypeLaw (typeOf fun m q => match m with | .str m => m ++ 46 :: q | _ => q) ∧ ¬TypeLaw (typeOf fun _ q => q) ∧ ¬TypeLaw (typeOf fun m q => match m with | .str m => if m = cs "builtins" then q else m ++ 46 :: q | _ => q) ∧
    ¬TypeLaw (typeOf fun m q => match m with | .str m => if m = cs "builtins" ∨ m = cs "__main__" then q else m ++ 46 :: q | _ => cs "None." ++ q) :=
  ⟨fun h => no type_at h (cs "builtins") (cs "E"), fun h => no type_at h (cs "m") (cs "E"), fun h => no type_at h (cs "__main__") (cs "E"), fun h => no type_none h (cs "E")⟩

def units : St := stOf [(0, "positions", .lst [.int 7, .int 8, .int 9])]
def posOf (F : Int → Int) (neg : V) : V → V → Mt V := fun k i => do match ← attrT "positions" k, i with | .lst l, .int i => if i < 0 then pure neg else (match l[(F i).toNat]? with | some v => pure v | none => raise .stopIteration) | _, _ => lost
def nones : V := .tup [.none, .none, .none, .none]
theorem pos_at {f : V → V → Mt V} (h : PositionLaw f) : shows (see (f (.obj 0) (.int 3) units)) = 0 :: enc (.int 8) := (congrArg shows (((h units 0 _ rfl).2 [.int 7] (.int 8) [.int 9] 3).1 rfl (.inr rfl))).trans rfl
theorem pos_neg {f : V → V → Mt V} (h : PositionLaw f) : shows (see (f (.obj 0) (.int (-1)) units)) = 0 :: enc nones := by rw [(h units 0 _ rfl).1 (-1) (by decide)]; rfl
theorem pos_out {f : V → V → Mt V} (h : PositionLaw f) : shows (see (f (.obj 0) (.int 6) units)) = 1 :: cs "StopIteration" := (congrArg shows (((h units 0 _ rfl).2 [] .none [] 6).2 (by decide))).trans rfl
/-- The index itself; rounded up; the last position for a negative index; the last one again behind the end -/
theorem pos_wrong : ¬PositionLaw (posOf id nones) ∧ ¬PositionLaw (posOf (fun i => (i + 1) / 2) nones) ∧ ¬PositionLaw (posOf (· / 2) (.int 9)) ∧ ¬PositionLaw (posOf (fun i => min (i / 2) 2) nones) :=
  ⟨fun h => no pos_at h, fun h => no pos_at h, fun h => no pos_neg h, fun h => no pos_out h⟩

def file (f : T) (i : Int) : T := if i = 1 then cs " a \n" else if i = 2 then cs "\n" else if i = 3 then cs "b\n" else []
def comp (c : V) (i : Int) : T := cs "z \n"
def summary (f : T) (c old : V) (a b : Int) : St := stOf [(0, "filename", .str f), (0, "_code", c), (0, "_lines", old), (0, "lineno", .int a), (0, "end_lineno", .int b)]
def linesAfter (r : Except PyExc Unit × Heap) : Option (List Nat) := (r.2 0 "_lines").map enc
theorem lines_at {g : (T → Int → T) → (V → Int → T) → Nat → V → Mt Unit} (h : LinesLaw g) (f : T) (c : V) (a b : Int) (hn : (b + 1 - a).toNat < 9) : linesAfter (see (g file comp 9 (.obj 0) (summary f c .none a b))) = some (enc (.str (linesOf file comp f c a b))) := by
  rw [(h file comp (summary f c .none a b) 9 0 f c _ _ _ rfl rfl rfl rfl rfl).2 a b rfl rfl rfl hn]; rfl
theorem lines_old {g : (T → Int → T) → (V → Int → T) → Nat → V → Mt Unit} (h : LinesLaw g) (t : T) : linesAfter (see (g file comp 9 (.obj 0) (summary [] .none (.str t) 1 3))) = some (enc (.str t)) := by
  rw [(h file comp (summary [] .none (.str t) 1 3) 9 0 [] .none _ _ _ rfl rfl rfl rfl rfl).1 (.inl (by simp))]; rfl
def setTo (F : (T → Int → T) → (V → Int → T) → T → V → Int → Int → T) : (T → Int → T) → (V → Int → T) → Nat → V → Mt Unit := fun src code _ k => do
  match ← attrT "_lines" k, ← attrT "filename" k, ← attrT "_code" k, ← attrT "lineno" k, ← attrT "end_lineno" k with
  | .none, .str f, c, .int a, .int b => setT "_lines" k (.str (F src code f c a b))
  | _, _, _, _, _ => pure ()
/-- Without the last line; the lines as they are; the code object for each file; the lines are read again though they are there -/
theorem lines_wrong : ¬LinesLaw (setTo fun src code f c a b => (upTo a b).flatMap fun i => shown src code f c i ++ [10]) ∧ ¬LinesLaw (setTo fun src code f c a b => (upTo a (b + 1)).flatMap fun i => src f i) ∧
    ¬LinesLaw (setTo fun src code f c a b => (upTo a (b + 1)).flatMap fun i => (if rstrip (src f i) = [] ∧ isNoneV c = false then rstrip (code c i) else rstrip (src f i)) ++ [10]) ∧ ¬LinesLaw (fun src code n k => do setT "_lines" k .none; setLines (w1 src code) n k) :=
  ⟨fun h => no lines_at h (cs "f") .none 1 3 (by decide), fun h => no lines_at h (cs "f") .none 1 3 (by decide), fun h => no lines_at h (cs "f") (.obj 5) 1 2 (by decide), fun h => no lines_old h (cs "x")⟩

theorem bare_nil : ∀ y, Bare [] y → y = [] := by rintro y ⟨⟨v, w, e, _⟩, _⟩; have := congrArg List.length e; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
/-- What is without white space at its ends has one form only. -/
theorem bare_one {t x y : T} (hx : Bare t x) (h : ∀ c ∈ t, UnicodeObj.isSpace c = true → False) : x = t := by
  obtain ⟨⟨v, w, e, h1, h2⟩, _⟩ := hx
  have hv : v = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => h c (by rw [e]; simp [hc]) (h1 c hc)
  have hw : w = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => h c (by rw [e]; simp [hc]) (h2 c hc)
  rw [e, hv, hw]; simp
theorem line_at {g : (T → Int → T) → (V → Int → T) → Nat → V → Mt V} (h : LineLaw g) (x r : T) (hx : 10 ∉ x) (hr : r = [] ∨ r.head? = some 10) (hs : ∀ c ∈ x, UnicodeObj.isSpace c = true → False) : shows (see (g file comp 9 (.obj 0) (summary [] .none (.str (x ++ r)) 1 3))) = 0 :: enc (.str x) := by
  obtain ⟨y, hy, e⟩ := (h file comp (summary [] .none (.str (x ++ r)) 1 3) 9 0 [] .none _ _ _ rfl rfl rfl rfl rfl).1 x r rfl hx hr
  rw [e, bare_one (y := x) hy hs]; rfl
theorem line_ends {g : (T → Int → T) → (V → Int → T) → Nat → V → Mt V} (h : LineLaw g) (t : T) (ht : 10 ∉ t) : ∃ y, Bare t y ∧ shows (see (g file comp 9 (.obj 0) (summary [] .none (.str t) 1 3))) = 0 :: enc (.str y) := by
  obtain ⟨y, hy, e⟩ := (h file comp (summary [] .none (.str t) 1 3) 9 0 [] .none _ _ _ rfl rfl rfl rfl rfl).1 t [] (by simp) ht (.inl rfl)
  exact ⟨y, hy, by rw [e]; rfl⟩
theorem line_gone {g : (T → Int → T) → (V → Int → T) → Nat → V → Mt V} (h : LineLaw g) : shows (see (g file comp 9 (.obj 0) (stOf [(0, "filename", .str []), (0, "_code", .none), (0, "_lines", .none), (0, "lineno", .none), (0, "end_lineno", .none)]))) = 0 :: enc .none := by
  rw [(h file comp _ 9 0 [] .none _ _ _ rfl rfl rfl rfl rfl).2.1 rfl (.inl rfl)]; rfl
def lineOf (F : T → T) (other : V) : (T → Int → T) → (V → Int → T) → Nat → V → Mt V := fun _ _ _ k => do match ← attrT "_lines" k with | .str t => return .str (F t) | _ => return other
/-- All lines; the last line; the white space at the beginning stays; `''` in the place of None -/
theorem line_wrong : ¬LineLaw (lineOf strip .none) ∧ ¬LineLaw (lineOf (fun t => strip (t.reverse.takeWhile (· != 10)).reverse) .none) ∧ ¬LineLaw (lineOf (fun t => rstrip (t.takeWhile (· != 10))) .none) ∧ ¬LineLaw (lineOf (fun t => strip (t.takeWhile (· != 10))) (.str [])) :=
  ⟨fun h => no line_at h (cs "a") (cs "\nb") (by decide) (by decide) (by decide), fun h => no line_at h (cs "a") (cs "\nb") (by decide) (by decide) (by decide),
    fun h => by
      obtain ⟨y, ⟨_, h1, _⟩, e⟩ := line_ends h (cs " a") (by decide)
      have e : 0 :: enc (.str (cs " a")) = 0 :: enc (.str y) := by rw [← e]; decide +kernel
      simp only [enc, List.cons.injEq, true_and] at e; rw [← e.2] at h1; exact absurd (h1 32 rfl) (by decide),
    fun h => no line_gone h⟩

def groups (d : Nat) : St := stOf [(0, "exception_group_depth", .int d), (1, "out", .lst [])]
def outs (r : Except PyExc Unit × Heap) : Option (List Nat) := (r.2 1 "out").map enc
theorem emit_at {g : Nat → Nat → V → V → Option V → Mt Unit} (h : EmitLaw g) (d : Nat) (x : Lines) (hx : x.plain) : outs (see (g 1 9 (.obj 0) (.str x.text) none (groups d))) = some (enc (.lst [.str (x.marked (edge d [124]))])) := by
  rw [(h (groups d) 9 0 1 d [] none [124] rfl rfl (.inl ⟨.inl rfl, rfl⟩)).1 x hx]; rfl
def emitOf (F : Nat → T → T) : Nat → Nat → V → V → Option V → Mt Unit := fun o _ k x _ => do match ← attrT "exception_group_depth" k, x with | .int d, .str t => putO o (.str (F d.toNat t)) | _, _ => lost
instance (x : Lines) : Decidable x.plain := inferInstanceAs (Decidable (_ ∧ _))
/-- The margin outside a group too; empty lines are left alone, as `textwrap.indent` does it by itself; the first line only; two spaces at each depth -/
theorem emit_wrong : ¬EmitLaw (emitOf fun d => indentAll (List.replicate (2 * d) 32 ++ [124, 32])) ∧ ¬EmitLaw (emitOf fun d t => (keep t).flatMap fun l => if strip l = [] then l else edge d [124] ++ l) ∧ ¬EmitLaw (emitOf fun d t => edge d [124] ++ t) ∧ ¬EmitLaw (emitOf fun d => indentAll (edge (min d 1) [124])) :=
  ⟨fun h => no emit_at h 0 ⟨[cs "a"], []⟩ (by decide), fun h => no emit_at h 1 ⟨[cs "a", []], []⟩ (by decide), fun h => no emit_at h 1 ⟨[cs "a", cs "b"], []⟩ (by decide), fun h => no emit_at h 2 ⟨[cs "a"], []⟩ (by decide)⟩
end PyLean.TextLibs.Rt.Fr
