import PyLean.CoreLibs.Blt.World

/-! Python/bltinmodule.c, CPython 3.15.2: all, any, filter, next, iter, aiter, anext: the functions as they are written, and their laws -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-! ### all (:386-421) and any (:435-470) -/
/-- The loop of both: `stop` is the truth of an item that ends it, with the answer `stop`; the end of the iterator gives the other one. The slot is called itself, and behind the loop a StopIteration is cleared. -/
def quantStep (W : World O E S) (stop : Bool) (it : O) (_ : Unit) : L E S (Unit ⊕ O) := do
  match ← try_ (W.next it) with
  | .error e => if W.isStop e = true then return .inr (W.ofBool (!stop)) else throwX (.out e)
  | .ok v => match v with
    | none => return .inr (W.ofBool (!stop))
    | some item => do let cmp ← op (W.truth item); if cmp = stop then return .inr (W.ofBool stop) else return .inl ()
def builtinAll (W : World O E S) (iterable : O) : L E S O := do let it ← op (W.iter iterable); loop (quantStep W false it) ()
def builtinAny (W : World O E S) (iterable : O) : L E S O := do let it ← op (W.iter iterable); loop (quantStep W true it) ()

/-- One turn of `for element in iterable: if [not] element: return stop` -/
def QuantTurn (W : World O E S) (stop : Bool) (it : O) (_ : Unit) (s : S) (r : Res E S (Unit ⊕ O)) : Prop :=
  NextOf W it s r (fun s => r = (.ok (.inr (W.ofBool (!stop))), s)) fun x s => Ask (W.truth x s) r fun b s => (b = stop → r = (.ok (.inr (W.ofBool stop)), s)) ∧ (¬b = stop → r = (.ok (.inl ()), s))
def AllAt (W : World O E S) (x : O) (s : S) (y : Res E S O) : Prop := Ask (W.iter x s) y fun it s => Runs (QuantTurn W false it) () s y
def AnyAt (W : World O E S) (x : O) (s : S) (y : Res E S O) : Prop := Ask (W.iter x s) y fun it s => Runs (QuantTurn W true it) () s y
theorem quant_iff {W : World O E S} {stop it a s r} : QuantTurn W stop it a s r ↔ Gives (quantStep W stop it a) s r := by unfold QuantTurn NextOf quantStep; bl
theorem all_iff {W : World O E S} {x s y} : AllAt W x s y ↔ Gives (builtinAll W x) s y := ask_iff fun _ _ => loop_iff fun _ _ _ => quant_iff
theorem any_iff {W : World O E S} {x s y} : AnyAt W x s y ↔ Gives (builtinAny W x) s y := ask_iff fun _ _ => loop_iff fun _ _ _ => quant_iff

/-! ### filter -/
/-- A filter object: lz->func and lz->it -/
structure FilterO (O : Type) where
  func : O
  it : O
  deriving DecidableEq
/-- filter_new (:569-598). own: type is a subclass with a tp_init of its own, the only case in which keywords are not looked at; kw is the dict of keywords or NULL. -/
def filterNew (W : World O E S) (own : Bool) (args : List O) (kw : Option (List (String × O))) : L E S (FilterO O) := do
  if own = false ∧ kw.getD [] ≠ [] then fail "TypeError" "filter() takes no keyword arguments" else do
    let _ ← checkArgs "filter" args.length 2 2
    match args with
    | [func, seq] => do let it ← op (W.iter seq); return ⟨func, it⟩
    | _ => fail "SystemError" "NOT REACHED"
/-- filter_vectorcall (:601-630) for the type filter itself; kwnames NULL is none -/
def filterVectorcall (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) : L E S (FilterO O) := do
  if kwnames.getD [] ≠ [] then fail "TypeError" "filter() takes no keyword arguments" else do
    let nargs := args.length
    let _ ← checkArgs "filter" nargs 2 2
    match args[0]?, args[1]? with
    | some a0, some a1 => do let it ← op (W.iter a1); return ⟨a0, it⟩
    | _, _ => fail "SystemError" "NOT REACHED"
def FilterNewAt (W : World O E S) (own : Bool) (args : List O) (kw : Option (List (String × O))) (s : S) (y : Res E S (FilterO O)) : Prop :=
  (own = false ∧ kw.getD [] ≠ [] → y = (.error (.new "TypeError" "filter() takes no keyword arguments"), s)) ∧ (¬(own = false ∧ kw.getD [] ≠ []) →
    (args.length ≠ 2 → y = (.error (.new "TypeError" s!"filter expected 2 arguments, got {args.length}"), s)) ∧ ∀ f x, args = [f, x] → Ask (W.iter x s) y fun it s => y = (.ok ⟨f, it⟩, s))
theorem filterNew_iff {W : World O E S} {own args kw s y} : FilterNewAt W own args kw s y ↔ Gives (filterNew W own args kw) s y := by
  unfold FilterNewAt filterNew; refine if_iff gives_fail ?_
  by_cases h : args.length = 2
  · obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by match args, h with | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [check_ok (by simp)]; refine Iff.trans ⟨fun l => l.2 a b rfl, fun l => ⟨fun q => absurd h q, fun _ _ e => by cases e; exact l⟩⟩ ?_
    bl
  · rw [← check_bad (by omega), text22]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun a b e => absurd (by rw [e]; rfl) h⟩⟩
theorem filterVectorcall_iff {W : World O E S} {args kw s y} : FilterNewAt W false args kw s y ↔ Gives (filterVectorcall W args kw) s y := by
  unfold FilterNewAt filterVectorcall; simp only [true_and]; refine if_iff gives_fail ?_
  by_cases h : args.length = 2
  · obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by match args, h with | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [check_ok (by simp)]; refine Iff.trans ⟨fun l => l.2 a b rfl, fun l => ⟨fun q => absurd h q, fun _ _ e => by cases e; exact l⟩⟩ ?_
    exact ask_iff fun _ _ => gives_pure
  · rw [← check_bad (by omega), text22]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun a b e => absurd (by rw [e]; rfl) h⟩⟩

/-- The truth of an item (:668-678); checktrue is the test for None and bool (:658). -/
def okOf [DecidableEq O] (W : World O E S) (func item : O) : L E S Bool := if func = W.none ∨ func = W.boolT then op (W.truth item) else do let good ← op (W.call func [item] []); op (W.truth good)
/-- filter_next (:652-685). The slot of the iterator is called itself, so an exception of it goes on as it is, a StopIteration too; `none` is NULL without an exception. -/
def filterStep [DecidableEq O] (W : World O E S) (lz : FilterO O) (_ : Unit) : L E S (Unit ⊕ Option O) := do
  match ← op (W.next lz.it) with
  | none => return .inr none
  | some item =>
    let ok ← okOf W lz.func item
    if ok = true then return .inr (some item) else return .inl ()
def filterNext [DecidableEq O] (W : World O E S) (lz : FilterO O) : L E S (Option O) := loop (filterStep W lz) ()
/-- Whether an item stays: its own truth when the function is None or bool, which is not called then; else the truth of what the function gives for it. -/
def Keep (W : World O E S) (f x : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop :=
  (f = W.none ∨ f = W.boolT → Ask (W.truth x s) y K) ∧ (¬(f = W.none ∨ f = W.boolT) → Ask (W.call f [x] [] s) y fun g s => Ask (W.truth g s) y K)
def FilterTurn (W : World O E S) (lz : FilterO O) (_ : Unit) (s : S) (r : Res E S (Unit ⊕ Option O)) : Prop :=
  Ask (W.next lz.it s) r fun v s => Opt v (r = (.ok (.inr none), s)) fun x => Keep W lz.func x s r fun b s => (b = true → r = (.ok (.inr (some x)), s)) ∧ (¬b = true → r = (.ok (.inl ()), s))
def FilterNextAt (W : World O E S) (lz : FilterO O) (s : S) (y : Res E S (Option O)) : Prop := Runs (FilterTurn W lz) () s y
theorem keep_iff [DecidableEq O] {W : World O E S} {f x} {s y} {K : Bool → S → Prop} {k : Bool → L E S β} (h : ∀ b s, K b s ↔ Gives (k b) s y) :
    Keep W f x s y K ↔ Gives (okOf W f x >>= k) s y := by
  unfold Keep okOf; rw [ite_bind]; refine if_iff (ask_iff h) ?_; rw [bind_bind]; exact ask_iff fun _ _ => ask_iff h
theorem filterNext_iff [DecidableEq O] {W : World O E S} {lz s y} : FilterNextAt W lz s y ↔ Gives (filterNext W lz) s y := by
  unfold FilterNextAt filterNext; refine loop_iff fun _ _ _ => ?_; unfold FilterTurn filterStep; refine ask_iff fun _ _ => ?_; refine opt_iff gives_pure fun _ => ?_; refine keep_iff (W := W) (f := lz.func) fun _ _ => ?_; bl
/-! ### next (:1761-1793), iter (:1898-1914), aiter (:1936-1940), anext (:1958-1985) -/
def builtinNext (W : World O E S) (args : List O) : L E S O := do
  let _ ← checkArgs "next" args.length 1 2
  match args with
  | [] => fail "SystemError" "NOT REACHED"
  | it :: rest =>
    if W.isIter it = false then withS fun s => fail "TypeError" s!"'{cut200 (W.tname it s)}' object is not an iterator" else do
      match ← try_ (W.next it) with
      | .ok v => match v with
        | some res => return res
        | none => match rest.head? with
          | some d => return d
          | none => fail "StopIteration" ""
      | .error e => match rest.head? with
        | some d => if W.isStop e = true then return d else throwX (.out e)
        | none => throwX (.out e)
/-- next(it) and next(it, d); d is `none` when it is left out. -/
def NextAt (W : World O E S) (it : O) (d : Option O) (s : S) (y : Res E S O) : Prop :=
  (W.isIter it = false → y = (.error (.new "TypeError" s!"'{cut200 (W.tname it s)}' object is not an iterator"), s)) ∧ (¬W.isIter it = false →
    Try (W.next it s) (fun e s => (∀ v, d = some v → W.isStop e = true → y = (.ok v, s)) ∧ (d = none ∨ W.isStop e = false → y = (.error (.out e), s)))
      fun v s => (∀ x, v = some x → y = (.ok x, s)) ∧ (v = none → (∀ v, d = some v → y = (.ok v, s)) ∧ (d = none → y = (.error (.new "StopIteration" ""), s))))
/-- The number of arguments that a function with `min` to `max` of them refuses, and the text -/
def Counted (name : String) (n : Nat) (s : S) (y : Res E S α) : Prop :=
  (n = 0 → y = (.error (.new "TypeError" s!"{name} expected at least 1 argument, got 0"), s)) ∧ (2 < n → y = (.error (.new "TypeError" s!"{name} expected at most 2 arguments, got {n}"), s))
def NextLaw (f : ∀ {O E S : Type}, World O E S → List O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (s : S) (y : Res E S O),
  (∀ it, NextAt W it none s y ↔ Gives (f W [it]) s y) ∧ (∀ it d, NextAt W it (some d) s y ↔ Gives (f W [it, d]) s y) ∧ ∀ l : List O, (l.length = 0 ∨ 2 < l.length) → (Counted "next" l.length s y ↔ Gives (f W l) s y)
theorem counted_iff {name : String} {n} {k : Unit → L E S β} {s y} (h : n = 0 ∨ 2 < n) : Counted name n s y ↔ Gives (checkArgs name n 1 2 >>= k) s y := by
  rw [← check_bad (by omega)]; unfold Counted
  rcases h with rfl | h
  · rw [text12]; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd q (by decide)⟩⟩
  · rw [text12' h]; exact ⟨fun l => l.2 h, fun l => ⟨fun q => by omega, fun _ => l⟩⟩
theorem next_one {W : World O E S} {it} {l : List O} (hl : l.length < 2) {s y} : NextAt W it l.head? s y ↔ Gives (builtinNext W (it :: l)) s y := by
  unfold NextAt builtinNext; rw [check_ok (by simp only [List.length_cons]; omega)]; dsimp only
  refine if_iff gives_fail (try_iff (fun e s => ?_) fun v s => ?_) <;> dsimp only
  · cases l.head? with
    | none => exact Iff.trans ⟨fun l => l.2 (.inl rfl), fun l => ⟨nofun, fun _ => l⟩⟩ gives_throw
    | some d =>
      refine Iff.trans ?_ (if_iff (A := y = (.ok d, s)) (B := y = (.error (.out e), s)) gives_pure gives_throw)
      constructor
      · exact fun l => ⟨fun h => l.1 d rfl h, fun h => l.2 (.inr (by simpa using h))⟩
      · exact fun l => ⟨fun _ q h => (by cases q; exact l.1 h), fun h => l.2 (by rcases h with h | h; cases h; simp [h])⟩
  · cases v with
    | some x => exact Iff.trans ⟨fun l => l.1 x rfl, fun l => ⟨fun _ q => (by cases q; exact l), nofun⟩⟩ gives_pure
    | none => cases l.head? with
      | none => exact Iff.trans ⟨fun l => (l.2 rfl).2 rfl, fun l => ⟨nofun, fun _ => ⟨nofun, fun _ => l⟩⟩⟩ gives_fail
      | some d => exact Iff.trans ⟨fun l => (l.2 rfl).1 d rfl, fun l => ⟨nofun, fun _ => ⟨fun _ q => (by cases q; exact l), nofun⟩⟩⟩ gives_pure
theorem nextLaw : NextLaw @builtinNext := fun _ _ _ W s y => ⟨fun _ => next_one (l := []) (by simp), fun _ d => next_one (l := [d]) (by simp), fun l h => by
  unfold builtinNext; exact counted_iff h⟩

/-- What iter() and anext() give: an object of the outside, or a new iterator or awaitable of the class that the C code makes -/
inductive Made (O : Type) | obj (o : O) | callIter (callable sentinel : O) | anextAwaitable (wrapped dflt : O)
  deriving DecidableEq
def builtinIter (W : World O E S) (args : List O) : L E S (Made O) := do
  let _ ← checkArgs "iter" args.length 1 2
  match args with
  | [] => fail "SystemError" "NOT REACHED"
  | [v] => do let it ← op (W.iter v); return .obj it
  | v :: sentinel :: _ => if W.callable v = false then fail "TypeError" "iter(v, w): v must be callable" else return .callIter v sentinel
def IterLaw (f : ∀ {O E S : Type}, World O E S → List O → L E S (Made O)) : Prop := ∀ (O E S : Type) (W : World O E S) (s : S) (y : Res E S (Made O)),
  (∀ v, Ask (W.iter v s) y (fun it s => y = (.ok (.obj it), s)) ↔ Gives (f W [v]) s y) ∧
  (∀ v w, ((W.callable v = false → y = (.error (.new "TypeError" "iter(v, w): v must be callable"), s)) ∧ (¬W.callable v = false → y = (.ok (.callIter v w), s))) ↔ Gives (f W [v, w]) s y) ∧
  ∀ l : List O, (l.length = 0 ∨ 2 < l.length) → (Counted "iter" l.length s y ↔ Gives (f W l) s y)
theorem iterLaw : IterLaw @builtinIter := fun _ _ _ W s y => ⟨fun v => by unfold builtinIter; rw [check_ok (by simp)]; bl, fun v w => by unfold builtinIter; rw [check_ok (by simp)]; bl, fun l h => by unfold builtinIter; exact counted_iff h⟩
def builtinAiter (W : World O E S) (x : O) : L E S O := op (W.aiter x)
/-- d is NULL when the default is left out. -/
def builtinAnext (W : World O E S) (aiterator : O) (d : Option O) : L E S (Made O) :=
  if W.hasAnext aiterator = false then withS fun s => fail "TypeError" s!"'{cut200 (W.tname aiterator s)}' object is not an async iterator" else do
    let awaitable ← op (W.anext aiterator)
    match d with
    | none => return .obj awaitable
    | some v => return .anextAwaitable awaitable v
def AnextAt (W : World O E S) (a : O) (d : Option O) (s : S) (y : Res E S (Made O)) : Prop :=
  (W.hasAnext a = false → y = (.error (.new "TypeError" s!"'{cut200 (W.tname a s)}' object is not an async iterator"), s)) ∧ (¬W.hasAnext a = false →
    Ask (W.anext a s) y fun w s => Opt d (y = (.ok (.obj w), s)) fun v => y = (.ok (.anextAwaitable w v), s))
theorem anext_iff {W : World O E S} {a d s y} : AnextAt W a d s y ↔ Gives (builtinAnext W a d) s y := by
  unfold AnextAt builtinAnext; refine if_iff gives_fail ?_; bl
end PyLean.CoreLibs.Blt
