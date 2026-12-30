import PyLean.CoreLibs.Blt.Env

/-! Python/bltinmodule.c, CPython 3.15.2: the laws of the functions of Env, and their proofs -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-- The step r is the whole function: its answer goes out as K gives it, its exception as it is. -/
def Out (r : Except E α × S) (y : Res E S β) (K : α → β) : Prop := Ask r y fun a s => y = (.ok (K a), s)

/-! ### One call -/
structure Ones where
  abs : ∀ {O E S : Type}, Env O E S → O → L E S O
  ascii : ∀ {O E S : Type}, Env O E S → O → L E S O
  repr : ∀ {O E S : Type}, Env O E S → O → L E S O
  bin : ∀ {O E S : Type}, Env O E S → O → L E S O
  oct : ∀ {O E S : Type}, Env O E S → O → L E S O
  hex : ∀ {O E S : Type}, Env O E S → O → L E S O
  format : ∀ {O E S : Type}, Env O E S → O → Option O → L E S O
  divmod : ∀ {O E S : Type}, Env O E S → O → O → L E S O
  pow : ∀ {O E S : Type}, Env O E S → O → O → Option O → L E S O
  hash : ∀ {O E S : Type}, Env O E S → O → L E S O
  len : ∀ {O E S : Type}, Env O E S → O → L E S O
  callable : ∀ {O E S : Type}, Env O E S → O → L E S O
  isinstance : ∀ {O E S : Type}, Env O E S → O → O → L E S O
  issubclass : ∀ {O E S : Type}, Env O E S → O → O → L E S O
  setattr : ∀ {O E S : Type}, Env O E S → O → O → O → L E S O
  delattr : ∀ {O E S : Type}, Env O E S → O → O → L E S O
def ones : Ones := ⟨abs_, ascii_, repr_, bin_, oct_, hex_, format_, divmod_, pow_, hash_, len_, callable_, isinstance_, issubclass_, setattr_, delattr_⟩
/-- One conjunct for each function, with the short calls of format() and pow() -/
structure OnesAt (F : Ones) {O E S : Type} (N : Env O E S) (s : S) (y : Res E S O) (a b c : O) : Prop where
  abs : Out (N.absolute a s) y id ↔ Gives (F.abs N a) s y
  ascii : Out (N.ascii a s) y id ↔ Gives (F.ascii N a) s y
  repr : Out (N.repr a s) y id ↔ Gives (F.repr N a) s y
  bin : Out (N.toBase a 2 s) y id ↔ Gives (F.bin N a) s y
  oct : Out (N.toBase a 8 s) y id ↔ Gives (F.oct N a) s y
  hex : Out (N.toBase a 16 s) y id ↔ Gives (F.hex N a) s y
  format : Out (N.format a none s) y id ↔ Gives (F.format N a none) s y
  format2 : Out (N.format a (some b) s) y id ↔ Gives (F.format N a (some b)) s y
  divmod : Out (N.divmod a b s) y id ↔ Gives (F.divmod N a b) s y
  pow : Out (N.power a b N.none s) y id ↔ Gives (F.pow N a b none) s y
  pow3 : Out (N.power a b c s) y id ↔ Gives (F.pow N a b (some c)) s y
  hash : Out (N.hash a s) y N.ofInt ↔ Gives (F.hash N a) s y
  len : Out (N.size a s) y N.ofInt ↔ Gives (F.len N a) s y
  callable : y = (.ok (N.ofBool (N.callable a)), s) ↔ Gives (F.callable N a) s y
  isinstance : Out (N.isInstance a b s) y N.ofBool ↔ Gives (F.isinstance N a b) s y
  issubclass : Out (N.isSubclass a b s) y N.ofBool ↔ Gives (F.issubclass N a b) s y
  setattr : Out (N.setAttr a b c s) y (fun _ => N.none) ↔ Gives (F.setattr N a b c) s y
  delattr : Out (N.delAttr a b s) y (fun _ => N.none) ↔ Gives (F.delattr N a b) s y
def OnesLaw (F : Ones) : Prop := ∀ (O E S : Type) (N : Env O E S) s y a b c, OnesAt F N s y a b c
theorem out_one {f : Op E S α} {s y} : Out (f s) y id ↔ Gives (op f) s y := ask_last
theorem out_bind {f : Op E S α} {K : α → β} {s y} : Out (f s) y K ↔ Gives (op f >>= fun a => pure (K a)) s y := ask_iff fun _ _ => gives_pure
theorem onesLaw : OnesLaw ones := fun _ _ _ _ _ _ _ _ _ =>
  ⟨out_one, out_one, out_one, out_one, out_one, out_one, out_one, out_one, out_one, out_one, out_one, out_bind, out_bind, gives_pure, out_bind, out_bind, out_bind, out_bind⟩

/-! ### Attributes, id, round, breakpoint -/
structure Attrs where
  getattr : ∀ {O E S : Type}, Env O E S → List O → L E S O
  hasattr : ∀ {O E S : Type}, Env O E S → O → O → L E S O
  ident : ∀ {O E S : Type}, Env O E S → O → L E S O
  round : ∀ {O E S : Type}, Env O E S → [DecidableEq O] → O → Option O → L E S O
  breakpoint : ∀ {O E S : Type}, Env O E S → List O → List (String × O) → L E S O
  dir : ∀ {O E S : Type}, Env O E S → List O → L E S O
  vars : ∀ {O E S : Type}, Env O E S → List O → L E S O
  globals : ∀ {O E S : Type}, Env O E S → L E S O
  locals : ∀ {O E S : Type}, Env O E S → L E S O
def attrs : Attrs := ⟨getattr_, hasattr_, id_, round_, breakpoint_, dir_, vars_, globals_, locals_⟩
def RoundAt (N : Env O E S) (x : O) (args : List O) (s : S) (y : Res E S O) : Prop :=
  Ask (N.special x "__round__" args s) y fun r s => (∀ v, r = some v → y = (.ok v, s)) ∧ (r = none → y = (.error (.new "TypeError" s!"type {String.ofList (cutUtf8 100 (N.tname x s).toList)} doesn't define __round__ method"), s))
/-- The dictionary of the frame, or the globals of `__main__` for C code without a frame, or else `last` -/
def ScopeAt (N : Env O E S) (f : Op E S O) (s : S) (y : Res E S O) (last : S → Prop) : Prop :=
  (N.frame s = true → Out (f s) y id) ∧ (N.frame s = false → Ask (N.mainGlobals s) y fun g s => (∀ v, g = some v → y = (.ok v, s)) ∧ (g = none → last s))
structure AttrsAt (F : Attrs) {O E S : Type} [DecidableEq O] (N : Env O E S) (s : S) (y : Res E S O) (a b c : O) : Prop where
  getattr2 : Out (N.getAttr a b s) y id ↔ Gives (F.getattr N [a, b]) s y
  getattr3 : Ask (N.optAttr a b s) y (fun r s => (∀ v, r = some v → y = (.ok v, s)) ∧ (r = none → y = (.ok c, s))) ↔ Gives (F.getattr N [a, b, c]) s y
  getattrN : ∀ l : List O, (l.length < 2 → (y = (.error (.new "TypeError" s!"getattr expected at least 2 arguments, got {l.length}"), s) ↔ Gives (F.getattr N l) s y)) ∧
    (3 < l.length → (y = (.error (.new "TypeError" s!"getattr expected at most 3 arguments, got {l.length}"), s) ↔ Gives (F.getattr N l) s y))
  hasattr : Out (N.optAttr a b s) y (fun r => N.ofBool r.isSome) ↔ Gives (F.hasattr N a b) s y
  ident : Out (N.audit "builtins.id" (N.ofInt (N.address a)) s) y (fun _ => N.ofInt (N.address a)) ↔ Gives (F.ident N a) s y
  round1 : RoundAt N a [] s y ↔ Gives (F.round N a none) s y
  round2 : ((b = N.none → RoundAt N a [] s y) ∧ (b ≠ N.none → RoundAt N a [b] s y)) ↔ Gives (F.round N a (some b)) s y
  breakpoint : ∀ args kw, Ask (N.sys "breakpointhook" s) y (fun h s => Ask (N.audit "builtins.breakpoint" h s) y fun _ s => Out (N.call h args kw s) y id) ↔ Gives (F.breakpoint N args kw) s y
  dir0 : Out (N.dir none s) y id ↔ Gives (F.dir N []) s y
  dir1 : Out (N.dir (some a) s) y id ↔ Gives (F.dir N [a]) s y
  dirN : ∀ l : List O, 1 < l.length → (y = (.error (.new "TypeError" s!"dir expected at most 1 argument, got {l.length}"), s) ↔ Gives (F.dir N l) s y)
  vars0 : ScopeAt N N.locals s y (fun s => Out (N.locals s) y id) ↔ Gives (F.vars N []) s y
  vars1 : Ask (N.optAttr a N.dictName s) y (fun r s => (∀ v, r = some v → y = (.ok v, s)) ∧ (r = none → y = (.error (.new "TypeError" "vars() argument must have __dict__ attribute"), s))) ↔ Gives (F.vars N [a]) s y
  varsN : ∀ l : List O, 1 < l.length → (y = (.error (.new "TypeError" s!"vars expected at most 1 argument, got {l.length}"), s) ↔ Gives (F.vars N l) s y)
  globals : ScopeAt N N.globals s y (fun s => y = (.ok N.none, s)) ↔ Gives (F.globals N) s y
  locals : ScopeAt N N.locals s y (fun s => y = (.ok N.none, s)) ↔ Gives (F.locals N) s y
def AttrsLaw (F : Attrs) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : Env O E S) s y a b c, AttrsAt F N s y a b c
theorem opt_out {v : Option α} {p : L E S β} {q : α → L E S β} {K0 : Prop} {K1 : α → Prop} {s y} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : ((∀ a, v = some a → K1 a) ∧ (v = none → K0)) ↔ Gives (match v with | none => p | some a => q a) s y :=
  (and_comm).trans (opt_iff h1 h2)
theorem opt_out' {v : Option α} {p : L E S β} {q : α → L E S β} {K0 : Prop} {K1 : α → Prop} {s y} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : ((∀ a, v = some a → K1 a) ∧ (v = none → K0)) ↔ Gives (match v with | some a => q a | none => p) s y :=
  (and_comm).trans (opt_two h1 h2)
theorem scope_iff {N : Env O E S} {f : Op E S O} {s y} {last : S → Prop} {p : L E S O} (h : ∀ s, last s ↔ Gives p s y) :
    ScopeAt N f s y last ↔ Gives (withS fun s => if N.frame s = true then op f else do match ← op N.mainGlobals with | none => p | some g => return g) s y := by
  rw [withS_iff]; unfold ScopeAt; rw [← Bool.not_eq_true]
  exact if_iff out_one (ask_iff fun _ _ => opt_out (h _) fun _ => gives_pure)
/-- An exception whose text looks at the state -/
theorem gives_failS {c : String} {m : S → String} {s y} : y = (.error (.new c (m s)), s) ↔ Gives (withS fun s => (fail c (m s) : L E S α)) s y := gives_fail
theorem round_iff {N : Env O E S} [DecidableEq O] {x : O} {nd : Option O} {s y} : ((nd.getD N.none = N.none → RoundAt N x [] s y) ∧ (¬nd.getD N.none = N.none → RoundAt N x [nd.getD N.none] s y)) ↔ Gives (round_ N x nd) s y := by
  unfold round_; dsimp only; rw [ite_bind]
  refine if_iff ?_ ?_ <;> exact ask_iff fun _ _ => opt_out' (gives_failS (m := fun s => _)) fun _ => gives_pure
theorem getText {n : Nat} : (n < 2 → argText "getattr" n 2 3 = s!"getattr expected at least 2 arguments, got {n}") ∧ (3 < n → argText "getattr" n 2 3 = s!"getattr expected at most 3 arguments, got {n}") := by
  have h2 : Nat.repr 2 = "2" := by decide
  have h3 : Nat.repr 3 = "3" := by decide
  have a : "getattr expected at least 2 arguments, got " = "getattr" ++ (" expected " ++ ("at least " ++ ("2" ++ (" argument" ++ ("s" ++ ", got "))))) := by decide
  have b : "getattr expected at most 3 arguments, got " = "getattr" ++ (" expected " ++ ("at most " ++ ("3" ++ (" argument" ++ ("s" ++ ", got "))))) := by decide
  constructor <;> intro h
  · simp [argText, toStr, a, h2, h, String.append_assoc]
  · have : ¬n < 2 := by omega
    simp [argText, toStr, b, h3, this, String.append_assoc]
theorem text01 {name : String} {n : Nat} : argText name n 0 1 = s!"{name} expected at most 1 argument, got {n}" := by
  have h : " expected at most 1 argument, got " = " expected " ++ ("at most " ++ ("1" ++ (" argument" ++ ("" ++ ", got ")))) := by decide
  have h2 : Nat.repr 1 = "1" := by decide
  simp [argText, toStr, h, h2, String.append_assoc]
theorem attrsLaw : AttrsLaw attrs := fun O E S _ N s y a b c => {
  getattr2 := by show _ ↔ Gives (getattr_ N _) s y; unfold getattr_; rw [check_ok (by simp)]; exact out_one
  getattr3 := by show _ ↔ Gives (getattr_ N _) s y; unfold getattr_; rw [check_ok (by simp)]; exact ask_iff fun _ _ => opt_out gives_pure fun _ => gives_pure
  getattrN := fun l => ⟨fun h => by show _ ↔ Gives (getattr_ N _) s y; unfold getattr_; rw [← check_bad (.inl h), getText.1 h], fun h => by show _ ↔ Gives (getattr_ N _) s y; unfold getattr_; rw [← check_bad (.inr h), getText.2 h]⟩
  hasattr := ask_iff fun r _ => by cases r <;> exact gives_pure
  ident := out_bind
  round1 := by refine Iff.trans ?_ round_iff; simp
  round2 := round_iff (nd := some b)
  breakpoint := fun _ _ => ask_iff fun _ _ => ask_iff fun _ _ => out_one
  dir0 := by show _ ↔ Gives (dir_ N _) s y; unfold dir_; rw [check_ok (by simp)]; exact out_one
  dir1 := by show _ ↔ Gives (dir_ N _) s y; unfold dir_; rw [check_ok (by simp)]; exact out_one
  dirN := fun l h => by show _ ↔ Gives (dir_ N _) s y; unfold dir_; rw [← check_bad (.inr h), text01]; exact Iff.rfl
  vars0 := by show _ ↔ Gives (vars_ N _) s y; unfold vars_; rw [check_ok (by simp)]; exact scope_iff fun _ => out_one
  vars1 := by show _ ↔ Gives (vars_ N _) s y; unfold vars_; rw [check_ok (by simp)]; exact ask_iff fun _ _ => opt_out gives_fail fun _ => gives_pure
  varsN := fun l h => by show _ ↔ Gives (vars_ N _) s y; unfold vars_; rw [← check_bad (.inr h), text01]; exact Iff.rfl
  globals := scope_iff fun _ => gives_pure
  locals := scope_iff fun _ => gives_pure }
/-- PyObject_GetOptionalAttr() is PyObject_GetAttr() with an AttributeError taken for a missing attribute. Then getattr(a, n, d) is `try: getattr(a, n)` with `except AttributeError: d`, and hasattr(a, n) tells whether getattr(a, n) gives an attribute, where another exception goes on. -/
def AttrTwins (F : Attrs) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : Env O E S) (isAttr : E → Bool),
  (∀ a n s, N.optAttr a n s = match N.getAttr a n s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e = true then (.ok none, s) else (.error e, s)) → ∀ a n d s z,
  Gives (F.getattr N [a, n]) s z → (∀ v s', z = (.ok v, s') → Gives (F.getattr N [a, n, d]) s z ∧ Gives (F.hasattr N a n) s (.ok (N.ofBool true), s')) ∧
    ∀ e s', z = (.error (.out e), s') → (isAttr e = true → Gives (F.getattr N [a, n, d]) s (.ok d, s') ∧ Gives (F.hasattr N a n) s (.ok (N.ofBool false), s')) ∧
      (isAttr e = false → Gives (F.getattr N [a, n, d]) s z ∧ Gives (F.hasattr N a n) s z)
theorem attrTwins : AttrTwins attrs := fun O E S _ N isAttr h a n d s z g => by
  have L := fun y => attrsLaw O E S N s y a n d
  have g := (L z).getattr2.2 g; unfold Out at g
  have h := h a n s
  rcases hr : N.getAttr a n s with ⟨e | v, s1⟩ <;> rw [hr] at g h <;> dsimp only at h
  · have g : z = _ := g; subst g
    refine ⟨nofun, fun e' s' q => ?_⟩; cases q
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [i, ite_true, Bool.false_eq_true, ite_false] at h
    · exact ⟨(L _).getattr3.1 (by rw [h]; exact ⟨nofun, fun _ => rfl⟩), (L _).hasattr.1 (by unfold Out; rw [h]; rfl)⟩
    · exact ⟨(L _).getattr3.1 (by rw [h]; rfl), by refine (attrsLaw O E S N s _ a n d).hasattr.1 ?_; unfold Out; rw [h]; rfl⟩
  · have g : z = _ := g; subst g
    refine ⟨fun v' s' q => ?_, nofun⟩; cases q
    exact ⟨(L _).getattr3.1 (by rw [h]; exact ⟨fun _ q => by cases q; rfl, nofun⟩), (L _).hasattr.1 (by unfold Out; rw [h]; rfl)⟩

/-! ### chr and ord -/
def ChrOrdLaw (chr ord : ∀ {O E S : Type}, Env O E S → O → L E S O) : Prop := ∀ (O E S : Type) (N : Env O E S) (x : O) (s : S) (y : Res E S O),
  (Ask (N.index x s) y (fun n s => (0 ≤ n ∧ n < 0x110000 → y = (.ok (N.ofStr [n.toNat]), s)) ∧ (¬(0 ≤ n ∧ n < 0x110000) → y = (.error (.new "ValueError" "chr() arg not in range(0x110000)"), s))) ↔ Gives (chr N x) s y) ∧
  (((∀ l, N.chars x = .str l ∨ N.chars x = .bytes l ∨ N.chars x = .bytearray l → (∀ c, l = [c] → y = (.ok (N.ofInt c), s)) ∧ (l.length ≠ 1 → y = (.error (.new "TypeError" s!"ord() expected a character, but string of length {l.length} found"), s))) ∧
    (N.chars x = .other → y = (.error (.new "TypeError" s!"ord() expected string of length 1, but {cut200 (N.tname x s)} found"), s))) ↔ Gives (ord N x) s y)
theorem ordOf_iff {N : Env O E S} {l s y} : ((∀ c, l = [c] → y = (.ok (N.ofInt c), s)) ∧ (l.length ≠ 1 → y = (.error (.new "TypeError" s!"ord() expected a character, but string of length {l.length} found"), s))) ↔ Gives (ordOf N l) s y := by
  unfold ordOf
  match l with
  | [c] => dsimp only; rw [← gives_pure]; simp
  | [] => dsimp only; rw [← gives_fail]; simp
  | _ :: _ :: _ => dsimp only; rw [← gives_fail]; simp
theorem chrOrdLaw : ChrOrdLaw @chr_ @ord_ := fun O E S N x s y => by
  constructor
  · refine ask_iff fun n s => ?_
    dsimp only; unfold fromOrdinal
    by_cases h : 0 ≤ n ∧ n < 0x110000
    · have e1 : ¬n < -2 ^ 63 := by omega
      have e2 : ¬(2 : Int) ^ 63 ≤ n := by omega
      have e3 : ¬n < -2 ^ 31 := by omega
      have e4 : ¬(2 : Int) ^ 31 - 1 < n := by omega
      have e5 : ¬(n < 0 ∨ 0x10ffff < n) := by omega
      simp only [e1, e2, ite_false, ite_true, ne_eq, not_true_eq_false, e3, e4, e5]; rw [← gives_pure]; simp [h]
    · have big : ∀ v : Int, (v < 0 ∨ 0x10ffff < v) → Gives (if v < 0 ∨ 0x10ffff < v then fail "ValueError" "chr() arg not in range(0x110000)" else return N.ofStr [v.toNat]) s y = Gives (fail "ValueError" "chr() arg not in range(0x110000)") s y := fun v hv => by rw [ite_eq_left hv]
      rw [big, ← gives_fail]
      · simp [h]
      · split <;> split <;> (try split) <;> (try split) <;> omega
  · show _ ↔ Gives (ord_ N x) s y; unfold ord_
    cases h : N.chars x with
    | bytes l => dsimp only; rw [← ordOf_iff]; simp
    | str l => dsimp only; rw [← ordOf_iff]; simp
    | bytearray l => dsimp only; rw [← ordOf_iff]; simp
    | other => dsimp only; rw [withS_iff, ← gives_fail]; simp
/-- ord() undoes chr(), and chr() undoes ord() of a str. -/
def ChrOrdTwins (chr ord : ∀ {O E S : Type}, Env O E S → O → L E S O) : Prop := ∀ (O E S : Type) (N : Env O E S), (∀ l, N.chars (N.ofStr l) = .str l) → (∀ (n : Int) s, N.index (N.ofInt n) s = (.ok n, s)) → ∀ (n : Nat) (s : S), n < 0x110000 →
  Gives (chr N (N.ofInt n)) s (.ok (N.ofStr [n]), s) ∧ Gives (ord N (N.ofStr [n])) s (.ok (N.ofInt n), s)
theorem chrOrdTwins : ChrOrdTwins @chr_ @ord_ := fun O E S N h1 h2 n s hn => by
  constructor
  · refine (chrOrdLaw O E S N _ s _).1.1 ?_; rw [h2]; exact ⟨fun _ => rfl, fun q => absurd ⟨by omega, by omega⟩ q⟩
  · refine (chrOrdLaw O E S N _ s _).2.1 ?_; rw [h1]; exact ⟨fun l q => by simp at q; subst q; exact ⟨fun c e => by cases e; rfl, fun q => absurd rfl q⟩, nofun⟩

/-! ### print -/
/-- A text between or behind the objects: `" "` or `"\\n"` for None, else the object, which is a str -/
def Sep (N : Env O E S) (dflt : String) (x : O) (file : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop :=
  (x = N.none → Ask (N.writeStr dflt file s) y fun _ s => K s) ∧ (x ≠ N.none → Ask (N.writeObj x file s) y fun _ s => K s)
/-- The objects behind the first one, each with the separator before it -/
def Rest (N : Env O E S) (sep file : O) (y : Res E S β) (K : S → Prop) : List O → S → Prop
  | [], s => K s
  | x :: l, s => Sep N " " sep file s y fun s => Ask (N.writeObj x file s) y fun _ s => Rest N sep file y K l s
def Printed (N : Env O E S) (objects : List O) (sep end_ file : O) (flush : Bool) (s : S) (y : Res E S O) : Prop :=
  let ending := fun s => Sep N "\n" end_ file s y fun s => (flush = true → Out (N.flush file s) y fun _ => N.none) ∧ (flush = false → y = (.ok N.none, s))
  (objects = [] → ending s) ∧ ∀ x l, objects = x :: l → Ask (N.writeObj x file s) y fun _ s => Rest N sep file y ending l s
/-- x is a str or None: a TypeError else -/
def TextArg (N : Env O E S) (what : String) (x : O) (s : S) (y : Res E S β) (K : Prop) : Prop :=
  (x = N.none ∨ (∃ l, N.chars x = .str l) → K) ∧ (x ≠ N.none → (∀ l, N.chars x ≠ .str l) → y = (.error (.new "TypeError" s!"{what} must be None or a string, not {cut200 (N.tname x s)}"), s))
def PrintAt (N : Env O E S) (objects : List O) (sep end_ file : O) (flush : Bool) (s : S) (y : Res E S O) : Prop :=
  let go := fun file s => TextArg N "sep" sep s y (TextArg N "end" end_ s y (Printed N objects sep end_ file flush s y))
  (file ≠ N.none → go file s) ∧ (file = N.none → Ask (N.sys "stdout" s) y fun f s => (f = N.none → y = (.ok N.none, s)) ∧ (f ≠ N.none → go f s))
/-- Every keyword that is left out is None, and flush is False. -/
def PrintLaw (f : ∀ {O E S : Type} [DecidableEq O], Env O E S → List O → Option O → Option O → Option O → Option Bool → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : Env O E S) objects sep end_ file flush (s : S) y,
  PrintAt N objects (sep.getD N.none) (end_.getD N.none) (file.getD N.none) (flush.getD false) s y ↔ Gives (f N objects sep end_ file flush) s y
theorem textArg_iff [DecidableEq O] {N : Env O E S} {what x s} {y : Res E S β} {k : Option O → L E S β} {K : Prop} (h : K ↔ Gives (k (if x = N.none then none else some x)) s y) : TextArg N what x s y K ↔ Gives (textArg N what x >>= k) s y := by
  unfold TextArg textArg; rw [ite_bind]
  by_cases e : x = N.none
  · rw [ite_eq_left e] at h ⊢; rw [pure_bind_iff, ← h]; simp [e]
  · rw [ite_eq_right e] at h ⊢
    cases hc : N.chars x with
    | str l => dsimp only; rw [pure_bind_iff, ← h]; simp
    | _ => dsimp only; exact Iff.trans (b := y = (.error (.new "TypeError" s!"{what} must be None or a string, not {cut200 (N.tname x s)}"), s)) (by simp [e]) (gives_of_run (m := withS _) (r := (.error (.new "TypeError" s!"{what} must be None or a string, not {cut200 (N.tname x s)}"), s)) fun _ => rfl).symm
theorem sep_iff [DecidableEq O] {N : Env O E S} {d x file s} {y : Res E S β} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : Sep N d x file s y K ↔ Gives (writeOr N d (if x = N.none then none else some x) file >>= k) s y := by
  unfold Sep writeOr
  by_cases e : x = N.none
  · rw [ite_eq_left e]; dsimp only; rw [← ask_iff fun _ s => h s]; simp [e]
  · rw [ite_eq_right e]; dsimp only; rw [← ask_iff fun _ s => h s]; simp [e]
theorem rest_iff [DecidableEq O] {N : Env O E S} {sep file} {y : Res E S β} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ {l i s}, 0 < i → (Rest N sep file y K l s ↔ Gives (printLoop N (if sep = N.none then none else some sep) file l i >>= k) s y)
  | [], _, _, _ => by unfold Rest printLoop; rw [pure_bind_iff]; exact h _
  | x :: l, i, s, hi => by
    unfold Rest printLoop; rw [ite_eq_left hi, bind_bind]; refine sep_iff fun s => ?_; rw [bind_bind]; exact ask_iff fun _ s => rest_iff h (by omega)
theorem printed_iff [DecidableEq O] {N : Env O E S} {objects sep end_ file flush s y} : Printed N objects sep end_ file flush s y ↔
    Gives (printLoop N (if sep = N.none then none else some sep) file objects 0 >>= fun _ => writeOr N "\n" (if end_ = N.none then none else some end_) file >>= fun _ => if flush = true then do let _ ← op (N.flush file); return N.none else return N.none) s y := by
  unfold Printed; dsimp only
  have en : ∀ s, _ ↔ _ := fun s => sep_iff (N := N) (d := "\n") (x := end_) (file := file) (s := s) (y := y) (k := fun _ => if flush = true then do let _ ← op (N.flush file); return N.none else return N.none)
    (K := fun s => (flush = true → Out (N.flush file s) y fun _ => N.none) ∧ (flush = false → y = (.ok N.none, s))) fun s => by rw [← Bool.not_eq_true]; exact if_iff out_bind gives_pure
  match objects with
  | [] => unfold printLoop; rw [pure_bind_iff, ← en]; simp
  | x :: l =>
    unfold printLoop; rw [ite_eq_right (by simp), bind_bind]
    refine Iff.trans ⟨fun h => h.2 x l rfl, fun h => ⟨nofun, fun _ _ e => by cases e; exact h⟩⟩ (ask_iff fun _ s => rest_iff en (by omega))
theorem printLaw : PrintLaw @print_ := fun O E S _ N objects sep end_ file flush s y => by
  show _ ↔ Gives (print_ N objects sep end_ file flush) s y
  unfold PrintAt print_; dsimp only
  generalize sep.getD N.none = sep; generalize end_.getD N.none = end_; generalize file.getD N.none = file; generalize flush.getD false = flush
  have go : ∀ f s, TextArg N "sep" sep s y (TextArg N "end" end_ s y (Printed N objects sep end_ f flush s y)) ↔ Gives (textArg N "sep" sep >>= fun a => textArg N "end" end_ >>= fun b => printLoop N a f objects 0 >>= fun _ => writeOr N "\n" b f >>= fun _ => if flush = true then do let _ ← op (N.flush f); return N.none else return N.none) s y := fun f s => by
    refine textArg_iff ?_; refine textArg_iff ?_; exact printed_iff
  rw [ite_bind]
  by_cases e : file = N.none
  · rw [ite_eq_left e]; refine Iff.trans ⟨fun h => h.2 e, fun h => ⟨fun q => absurd e q, fun _ => h⟩⟩ (ask_iff fun f s => ?_)
    simp only [e, true_and]; exact if_iff gives_pure (go f s)
  · rw [ite_eq_right e, pure_bind_iff]; simp only [e, false_and, ite_false]
    exact Iff.trans ⟨fun h => h.1 e, fun h => ⟨fun _ => h, nofun⟩⟩ (go file s)
/-- For a file whose write() adds the text of an object to what is there: print() adds the texts of the objects with sep between them, and end. -/
def PrintText (f : ∀ {O E S : Type} [DecidableEq O], Env O E S → List O → Option O → Option O → Option O → Option Bool → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : Env O E S) (str : O → String) (app : S → String → S) (file : O),
  (∀ s, app s "" = s) → (∀ s a b, app (app s a) b = app s (a ++ b)) → (∀ t s, N.writeStr t file s = (.ok (), app s t)) → (∀ x s, N.writeObj x file s = (.ok (), app s (str x))) → file ≠ N.none →
  ∀ (sep end_ : Option O) objects s, (∀ x, sep = some x → x = N.none ∨ ∃ l, N.chars x = .str l) → (∀ x, end_ = some x → x = N.none ∨ ∃ l, N.chars x = .str l) →
  let text := fun (x : Option O) (dflt : String) => match x with | none => dflt | some x => if x = N.none then dflt else str x
  Gives (f N objects sep end_ (some file) none) s (.ok N.none, app s (String.intercalate (text sep " ") (objects.map str) ++ text end_ "\n"))
theorem printText : PrintText @print_ := fun O E S _ N str app file h0 h1 w1 w2 hf sep end_ objects s hs he => by
  dsimp only
  have text : ∀ (x : Option O) (d : String) {β : Type} {y : Res E S β} {K : S → Prop} {s}, K (app s (match x with | none => d | some x => if x = N.none then d else str x)) → Sep N d (x.getD N.none) file s y K := fun x d _ _ _ s k => by
    unfold Sep; rw [w1, w2]
    cases x with
    | none => exact ⟨fun _ => k, fun q => absurd rfl q⟩
    | some x => dsimp only at k; by_cases e : x = N.none
                · rw [ite_eq_left e] at k; exact ⟨fun _ => k, fun q => absurd e q⟩
                · rw [ite_eq_right e] at k; exact ⟨fun q => absurd q e, fun _ => k⟩
  generalize ht : (match sep with | none => " " | some x => if x = N.none then " " else str x) = t
  generalize hu : (match end_ with | none => "\n" | some x => if x = N.none then "\n" else str x) = u
  have rest : ∀ {y : Res E S O} {K : S → Prop} l (a : String) s, K (app s (String.intercalate t (a :: l.map str))) → Rest N (sep.getD N.none) file y K l (app s a) := by
    intro y K l; induction l with
    | nil => intro a s k; simpa [Rest] using k
    | cons x l ih =>
      intro a s k; unfold Rest; refine text sep " " ?_; rw [ht, w2]; show Rest _ _ _ _ _ _ _; rw [h1, h1]
      refine ih _ _ ?_; simpa [String.intercalate_cons_cons, String.append_assoc] using k
  have good : ∀ x : Option O, (∀ z, x = some z → z = N.none ∨ ∃ l, N.chars z = .str l) → ∀ what s {y : Res E S O} {K : Prop}, K → TextArg N what (x.getD N.none) s y K := fun x hx what s y K k => by
    refine ⟨fun _ => k, fun q r => ?_⟩
    cases x with
    | none => exact absurd rfl q
    | some z => rcases hx z rfl with e | ⟨l, e⟩; exact absurd e q; exact absurd e (r l)
  refine (printLaw O E S N objects sep end_ (some file) none s _).1 ⟨fun _ => good sep hs _ _ (good end_ he _ _ ⟨fun e => ?_, fun x l e => ?_⟩), fun q => absurd q hf⟩
  · subst e; refine text end_ "\n" ?_; rw [hu]; exact ⟨nofun, fun _ => by simp⟩
  · subst e; show Ask (N.writeObj x file s) _ _; rw [w2]; refine rest l (str x) s ?_
    refine text end_ "\n" ?_; rw [hu, h1]; exact ⟨nofun, fun _ => rfl⟩

/-! ### What the entries state -/
def OnesLaws : Prop := OnesLaw ones
theorem onesLaws : OnesLaws := onesLaw
def AttrsLaws : Prop := AttrsLaw attrs ∧ AttrTwins attrs
theorem attrsLaws : AttrsLaws := ⟨attrsLaw, attrTwins⟩
def ChrOrdLaws : Prop := ChrOrdLaw @chr_ @ord_ ∧ ChrOrdTwins @chr_ @ord_
theorem chrOrdLaws : ChrOrdLaws := ⟨chrOrdLaw, chrOrdTwins⟩
def PrintLaws : Prop := PrintLaw @print_ ∧ PrintText @print_
theorem printLaws : PrintLaws := ⟨printLaw, printText⟩
end PyLean.CoreLibs.Blt
