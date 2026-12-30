import PyLean.TextLibs.Aio.Policy

/-! Lib/asyncio/events.py:34-201, CPython 3.15.2: Handle, _ThreadSafeHandle and TimerHandle, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### `<`, `>` and `==` of the values of a timer -/
def ltQ (a b : V) : Option Bool := match leV a b, leV b a with | some x, some z => some (x && !z) | _, _ => none
/-- `a < b` is r: a <= b, and not b <= a; so it is false when one is a nan. -/
def LtIs (a b : V) (r : Bool) : Prop := ∃ x z, LeIs a b x ∧ LeIs b a z ∧ r = (x && !z)
theorem ltIs_iff {a b r} : LtIs a b r ↔ ltQ a b = some r := by
  unfold LtIs ltQ; simp only [leIs_iff]; rcases leV a b with _ | x <;> rcases leV b a with _ | z <;> simp [eq_comm]
def ltZ (a b : V) : M V := ordM "<" ">" ltQ a b
def LtZ {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := OrdAt "<" ">" LtIs a b w s y K
theorem ltZ_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LtZ a b w s y K ↔ y = Then (ltZ a b w s) k := ordM_iff (fun _ => ltIs_iff) h
def gtZ (a b : V) : M V := ordM ">" "<" (fun a b => ltQ b a) a b
def GtZ {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := OrdAt ">" "<" (fun a b r => LtIs b a r) a b w s y K
theorem gtZ_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GtZ a b w s y K ↔ y = Then (gtZ a b w s) k := ordM_iff (fun _ => ltIs_iff) h

def isNan (v : V) : Bool := match fltOf v with | some x => x.isNaN | none => false
/-- `a == b` for values that are no objects and not two tuples, lists or dicts: numbers of one value, bytes and bytearrays with the same bytes, or the same text or None; a nan is not equal to itself. -/
def SameVal (a b : V) : Prop := (∃ t, rawIn a = some t ∧ rawIn b = some t) ∨ (a = b ∧ ¬isNan a = true) ∨ ∃ q, numQ a = some q ∧ numQ b = some q
def sameVal (a b : V) : Bool := ((rawIn a).isSome && decide (rawIn a = rawIn b)) || (decide (a = b) && !isNan a) || ((numQ a).isSome && decide (numQ a = numQ b))
theorem opt_same {α : Type} [DecidableEq α] {a b : Option α} : (∃ t, a = some t ∧ b = some t) ↔ (a.isSome && decide (a = b)) = true := by
  cases a <;> cases b <;> simp [eq_comm]
theorem sameVal_iff {a b} : SameVal a b ↔ sameVal a b = true := by
  unfold SameVal sameVal; rw [opt_same, opt_same]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, or_assoc]
/-- Two lists or two dicts: a list or dict among the arguments of a handle is an object, known by identity, that is asked for its ==. -/
def twoHeld (a b : V) : Bool := (kindName a = cs "list" || kindName a = cs "dict") && kindName a = kindName b && (fltOf a).isNone
def eqLeaf (a b : V) : M V := if isObj a = true then call "==" [a, b] else if isObj b = true then call "==" [b, a] else if twoHeld a b = true then raise badShape else return .bool (sameVal a b)
def EqLeaf {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask "==" [a, b] s) y K) ∧ (¬isObj a = true → (isObj b = true → On (w.ask "==" [b, a] s) y K) ∧ (¬isObj b = true →
  (twoHeld a b = true → y = (.error badShape, s)) ∧ (¬twoHeld a b = true → (SameVal a b → K (.bool true) s) ∧ (¬SameVal a b → K (.bool false) s))))
theorem eqLeaf_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EqLeaf a b w s y K ↔ y = Then (eqLeaf a b w s) k := by
  unfold EqLeaf eqLeaf; simp only [ite_run, then_ite]; refine if_iff (on_iff h) (if_iff (on_iff h) (if_iff Iff.rfl ?_))
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal a b with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)
/-- One object: an object is known by its identity, and a nan by its bits. -/
def oneObj (a b : V) : Bool := (isObj a || isNan a) && decide (a = b)
/-- `a == b`. Of two tuples each member is compared with the one at its place, until two differ: two that are one object are equal, else their == is asked and its truth taken. -/
def eqZ : V → V → M V
  | .cons a l, .cons b m => if oneObj a b = true then eqZ l m else do let r ← eqZ a b; let c ← truthM r; if c = true then eqZ l m else return .bool false
  | .nil, .nil => return .bool true
  | .nil, .cons _ _ => return .bool false
  | .cons _ _, .nil => return .bool false
  | a, b => eqLeaf a b
def EqZ {β : Type} (w : World) (y : R β) : V → V → S → (V → S → Prop) → Prop
  | .cons a l, .cons b m, s, K => (oneObj a b = true → EqZ w y l m s K) ∧ (¬oneObj a b = true → EqZ w y a b s fun r s => Truth r w s y fun c s => (c = true → EqZ w y l m s K) ∧ (¬c = true → K (.bool false) s))
  | .nil, .nil, s, K => K (.bool true) s
  | .nil, .cons _ _, s, K => K (.bool false) s
  | .cons _ _, .nil, s, K => K (.bool false) s
  | a, b, s, K => EqLeaf a b w s y K
theorem eqZ_iff {β : Type} {w : World} {y : R β} : ∀ {a b s K} {k : V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (EqZ w y a b s K ↔ y = Then (eqZ a b w s) k) := by
  intro a b; fun_induction eqZ a b <;> intro s K k h
  case case1 a l b m h1 ih => rw [EqZ]; exact Iff.trans ⟨fun g => g.1 h1, fun g => ⟨fun _ => g, fun n => absurd h1 n⟩⟩ (ih h)
  case case2 a l b m h1 ih1 ih2 =>
    rw [EqZ]; refine Iff.trans ⟨fun g => g.2 h1, fun g => ⟨fun n => absurd n h1, fun _ => g⟩⟩ ?_
    simp only [bind_run, then_then]; refine ih1 fun _ _ => truth_iff fun _ _ => ?_; rw [ite_run, then_ite]; exact if_iff (ih2 h) (h _ _)
  case case3 => exact h _ _
  case case4 => exact h _ _
  case case5 => exact h _ _
  case case6 a b h1 h2 h3 h4 => unfold EqZ; split <;> first | exact eqLeaf_iff h | (exfalso; first | exact h1 _ _ _ _ rfl rfl | exact h2 rfl rfl | exact h3 _ _ rfl rfl | exact h4 _ _ rfl rfl)
/-- `hash(v)`: a value without a hash is refused, and that of another one is asked of the outside. -/
def hashZ (v : V) : M V := match Cx.noHash v with | some t => raise (typeX (cs "unhashable type: '" ++ (t ++ cs "'"))) | none => call "hash" [v]
def HashZ {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ t, Cx.noHash v = some t → y = (.error (typeX (cs "unhashable type: '" ++ (t ++ cs "'"))), s)) ∧ (Cx.noHash v = none → On (w.ask "hash" [v] s) y K)
theorem hashZ_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HashZ v w s y K ↔ y = Then (hashZ v w s) k := by unfold HashZ hashZ; rw [opt_two]; cases Cx.noHash v with | some t => exact Iff.rfl | none => exact on_iff h
def endX (v : V) : X := builtinX "IndexError" ["LookupError"] ((if kindName v = cs "bytes" then [] else kindName v ++ cs " ") ++ cs "index out of range")
/-- `v[-1]`: the last member of a tuple, a list, bytes or a bytearray; an object is asked. -/
def lastAt (v : V) : M V := match seqIn v with | some l => (match l.getLast? with | some x => return x | none => raise (endX v)) | none => itemGet v (.int (-1))
def LastAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, seqIn v = some l → (∀ m x, l = m ++ [x] → K x s) ∧ (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] ((if kindName v = cs "bytes" then [] else kindName v ++ cs " ") ++ cs "index out of range")), s))) ∧
  (seqIn v = none → ItemGet v (.int (-1)) w s y K)
theorem lastAt_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LastAt v w s y K ↔ y = Then (lastAt v w s) k := by
  unfold LastAt lastAt; cases seqIn v with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (itemGet_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_
    rcases l.eq_nil_or_concat with rfl | ⟨m, x, rfl⟩
    · exact ⟨fun g => g.2 rfl, fun g => ⟨fun m x e => (by simp at e), fun _ => g⟩⟩
    · dsimp only; rw [List.concat_eq_append, List.getLast?_append]; refine Iff.trans ⟨fun g => g.1 m x rfl, fun g => ⟨fun m' x' e => ?_, fun e => by simp at e⟩⟩ (h _ _)
      obtain ⟨_, e⟩ := List.append_inj' e rfl; cases e; exact g
/-- `del v[-1]`: an object is asked; a list with members that is no object is outside of the law, and so are a dict and a bytearray. -/
def delLast (v : V) : M V := if isObj v = true then call "del []" [v, .int (-1)] else match listIn v with
  | some [] => raise (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range"))
  | some _ => raise badShape
  | none => if kindName v = cs "dict" ∨ kindName v = cs "bytearray" then raise badShape else raise (typeX (cs "'" ++ (kindName v ++ (if isTuple v = true ∨ kindName v = cs "str" ∨ kindName v = cs "bytes" then cs "' object doesn't support item deletion" else cs "' object does not support item deletion"))))
def DelLast {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "del []" [v, .int (-1)] s) y K) ∧ (¬isObj v = true →
  (listIn v = some [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)) ∧ (∀ a l, listIn v = some (a :: l) → y = (.error badShape, s)) ∧
  (listIn v = none → (kindName v = cs "dict" ∨ kindName v = cs "bytearray" → y = (.error badShape, s)) ∧ (¬(kindName v = cs "dict" ∨ kindName v = cs "bytearray") →
    y = (.error (typeX (cs "'" ++ (kindName v ++ (if isTuple v = true ∨ kindName v = cs "str" ∨ kindName v = cs "bytes" then cs "' object doesn't support item deletion" else cs "' object does not support item deletion")))), s))))
theorem delLast_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DelLast v w s y K ↔ y = Then (delLast v w s) k := by
  unfold DelLast delLast; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rcases listIn v with _ | _ | ⟨a, l⟩
  · dsimp only; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.2.2 rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => (by cases e), fun e => by cases e⟩⟩
  · exact ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun e => (by cases e), fun _ _ _ => g, fun e => by cases e⟩⟩
macro "hk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lastAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => delLast_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => argsM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => ltZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => texts_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (ltZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (gtZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (eqZ_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (hashZ_iff fun _ _ => Iff.rfl)
  | cp1)

/-! ### Handle (:41-111) -/
structure HandleArgs where
  self : V
  callback : V
  args : V
  loop : V
  context : Option V
/-- What is behind `context = contextvars.copy_context()`; c is the context. -/
def handleSet (a : HandleArgs) (c : V) : L V := do
  let _ ← sets a.self "_context" c; let _ ← sets a.self "_loop" a.loop; let _ ← sets a.self "_callback" a.callback; let _ ← sets a.self "_args" a.args; let _ ← sets a.self "_cancelled" (.bool false); let _ ← sets a.self "_repr" .none
  let l ← rd a.self "_loop"; let d ← me l "get_debug"
  if (← is d) = true then do let f ← fn "sys._getframe" [.int 1]; let t ← fn "format_helpers.extract_stack" [f]; let _ ← sets a.self "_source_traceback" t; return .none
  else do let _ ← sets a.self "_source_traceback" .none; return .none
def HandleSet (a : HandleArgs) (c : V) (w : World) (s : S) (y : R V) : Prop :=
  Put a.self "_context" c w s y fun s => Put a.self "_loop" a.loop w s y fun s => Put a.self "_callback" a.callback w s y fun s => Put a.self "_args" a.args w s y fun s => Put a.self "_cancelled" (.bool false) w s y fun s => Put a.self "_repr" .none w s y fun s =>
  ReadP a.self "_loop" w s y fun l s => MethK l "get_debug" [] [] w s y fun d s => Truth d w s y fun b s =>
  (b = true → On (w.ask "sys._getframe" [.int 1] s) y fun f s => On (w.ask "format_helpers.extract_stack" [f] s) y fun t s => Put a.self "_source_traceback" t w s y fun s => y = (.ok .none, s)) ∧
  (¬b = true → Put a.self "_source_traceback" .none w s y fun s => y = (.ok .none, s))
theorem handleSet_iff {a c w s y} : HandleSet a c w s y ↔ Gives (handleSet a c) w s y := by unfold HandleSet handleSet; hk
def handleInit (a : HandleArgs) : L V := do if dflt a.context .none = .none then do let c ← fn "contextvars.copy_context"; handleSet a c else handleSet a (dflt a.context .none)
def HandleInitAt (a : HandleArgs) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.context .none c → (c = .none → On (w.ask "contextvars.copy_context" [] s) y fun c s => HandleSet a c w s y) ∧ (¬c = .none → HandleSet a c w s y)
theorem handleInit_iff {a w s y} : HandleInitAt a w s y ↔ Gives (handleInit a) w s y := by unfold HandleInitAt handleInit; rw [one_iff fun _ => arg_iff]; hk <;> exact handleSet_iff
/-- `format_helpers._format_callback_source(self._callback, self._args, debug=self._loop.get_debug())`; h is the handled exception. -/
def shownCall (o : V) (h : Names) : L V := do let c ← rd o "_callback"; let a ← rd o "_args"; let l ← rd o "_loop"; let g ← rd l "get_debug"; let d ← app g [] h; let v ← fn "format_helpers._format_callback_source" [c, a] ((cs "debug", d) :: h); return v
def ShownCall {β : Type} (o : V) (h : Names) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o "_callback" w s y fun c s => ReadP o "_args" w s y fun a s => ReadP o "_loop" w s y fun l s => ReadP l "get_debug" w s y fun g s => Called g [] h w s y fun d s =>
  On (w.ask "format_helpers._format_callback_source" [c, a] s ((cs "debug", d) :: h)) y K
theorem shownCall_iff {β : Type} {o h w s} {y : R β} {K} {k : V → L β} (g : ∀ v s, K v s ↔ Gives (k v) w s y) : (ReadP o "_callback" w s y fun c s => ReadP o "_args" w s y fun a s => ReadP o "_loop" w s y fun l s => ReadP l "get_debug" w s y fun g s => Called g [] h w s y fun d s =>
    On (w.ask "format_helpers._format_callback_source" [c, a] s ((cs "debug", d) :: h)) y K) ↔ Gives (shownCall o h >>= k) w s y := by
  unfold shownCall
  rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  rw [bind_bind]; refine step_iff (fun _ h => called_iff h) fun _ _ => ?_
  exact step_iff (fun _ h => on_iff h) g
/-- The last part of the list of _repr_info(): `if self._source_traceback: ...` -/
def madeAt (o : V) (l : List V) : L (List V) := do
  if (← is (← rd o "_source_traceback")) = true then do
    let t ← rd o "_source_traceback"; let f ← lift (lastAt t); let a ← lift (itemAt f 0); let a ← lift (fmtA a); let b ← lift (itemAt f 1); let b ← lift (fmtA b); return l ++ [.str (cs "created at " ++ (a ++ (cs ":" ++ b)))]
  else return l
def MadeAt (o : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_source_traceback" w s y fun t s => Truth t w s y fun b s =>
  (b = true → ReadP o "_source_traceback" w s y fun t s => LastAt t w s y fun f s => ItemAt f 0 w s y fun a s => FmtA a w s y fun a s => ItemAt f 1 w s y fun b s => FmtA b w s y fun b s => y = (.ok (l ++ [.str (cs "created at " ++ (a ++ (cs ":" ++ b)))]), s)) ∧
  (¬b = true → y = (.ok l, s))
theorem madeAt_iff {o l w s y} : MadeAt o l w s y ↔ Gives (madeAt o l) w s y := by unfold MadeAt madeAt; hk
def calledAt (o : V) (l : List V) : L (List V) := do
  if (← rd o "_callback") = .none then madeAt o l else do let v ← shownCall o []; madeAt o (l ++ [v])
def CalledAt (o : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_callback" w s y fun c s => (c = .none → MadeAt o l w s y) ∧ (¬c = .none → ShownCall o [] w s y fun v s => MadeAt o (l ++ [v]) w s y)
theorem calledAt_iff {o l w s y} : CalledAt o l w s y ↔ Gives (calledAt o l) w s y := by unfold CalledAt calledAt; refine step_iff (fun _ h => readP_iff h) fun _ _ => gives_if madeAt_iff (shownCall_iff fun _ _ => madeAt_iff)
/-- The list of Handle._repr_info() -/
def infoL (o : V) : L (List V) := do
  let c ← rd o "__class__"; let n ← rd c "__name__"
  if (← is (← rd o "_cancelled")) = true then calledAt o [n, .str (cs "cancelled")] else calledAt o [n]
def InfoL (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => ReadP o "_cancelled" w s y fun d s => Truth d w s y fun b s =>
  (b = true → CalledAt o [n, .str (cs "cancelled")] w s y) ∧ (¬b = true → CalledAt o [n] w s y)
theorem infoL_iff {o w s y} : InfoL o w s y ↔ Gives (infoL o) w s y := by unfold InfoL infoL; hk <;> exact calledAt_iff
def handleInfo (o : V) : L V := do let l ← infoL o; let v ← lift (newOf l); return v
def HandleInfoAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (InfoL o w s) y fun l s => NewOf l s y fun v s => y = (.ok v, s)
theorem handleInfo_iff {o w s y} : HandleInfoAt o w s y ↔ Gives (handleInfo o) w s y := by unfold HandleInfoAt handleInfo; exact behind_iff (fun _ => infoL_iff) fun _ _ => last_iff (newOf_iff fun _ _ => Iff.rfl)
/-- The texts l with a blank between each two -/
def spaced (l : List T) : T := (l.intersperse (cs " ")).flatten
def handleRepr (o : V) : L V := do
  if (← rd o "_repr") = .none then do let i ← me o "_repr_info"; let l ← joinL i; let t ← lift (textsM 0 l); return .str (cs "<" ++ (spaced t ++ cs ">"))
  else do let v ← rd o "_repr"; return v
def HandleReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_repr" w s y fun r s =>
  (r = .none → MethK o "_repr_info" [] [] w s y fun i s => Behind (JoinL i w s) y fun l s => Texts s y 0 l fun t => y = (.ok (.str (cs "<" ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))), s)) ∧ (¬r = .none → ReadP o "_repr" w s y fun v s => y = (.ok v, s))
theorem handleRepr_iff {o w s y} : HandleReprAt o w s y ↔ Gives (handleRepr o) w s y := by
  unfold HandleReprAt handleRepr; refine step_iff (fun _ h => readP_iff h) fun _ _ => gives_if ?_ (last_iff (readP_iff fun _ _ => Iff.rfl))
  refine step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => joinL_iff) fun _ s => step_iff (K := fun t s => y = (.ok (.str (cs "<" ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))), s)) (fun _ h => texts_iff fun _ => h _ _) fun _ _ => gives_pure
/-- get_context() and when() read one attribute. -/
def readOf (n : String) (o : V) : L V := do let v ← rd o n; return v
def ReadOfAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok v, s)
theorem readOf_iff {n o w s y} : ReadOfAt n o w s y ↔ Gives (readOf n o) w s y := by unfold ReadOfAt readOf; hk
/-- What cancel() does last -/
def forget (o : V) : L V := do let _ ← sets o "_callback" .none; let _ ← sets o "_args" .none; return .none
def Forget (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_callback" .none w s y fun s => Put o "_args" .none w s y fun s => y = (.ok .none, s)
theorem forget_iff {o w s y} : Forget o w s y ↔ Gives (forget o) w s y := by unfold Forget forget; hk
def handleCancel (o : V) : L V := do
  if (← is (← rd o "_cancelled")) = true then return .none else do
    let _ ← sets o "_cancelled" (.bool true); let l ← rd o "_loop"; let d ← me l "get_debug"
    if (← is d) = true then do let t ← lift (repA o); let _ ← sets o "_repr" (.str t); forget o else forget o
def HandleCancelAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cancelled" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → Put o "_cancelled" (.bool true) w s y fun s => ReadP o "_loop" w s y fun l s => MethK l "get_debug" [] [] w s y fun d s => Truth d w s y fun b s =>
    (b = true → RepW w y .whole o s fun t s => Put o "_repr" (.str t) w s y fun s => Forget o w s y) ∧ (¬b = true → Forget o w s y))
theorem handleCancel_iff {o w s y} : HandleCancelAt o w s y ↔ Gives (handleCancel o) w s y := by
  unfold HandleCancelAt handleCancel; hk <;> exact forget_iff
/-- The members of v for `f(x, *v)`, one after the other -/
def starL (v : V) : L (List V) := do
  if isObj v = false ∧ itemsU v = none ∧ rawIn v = none then fail (typeX (cs "Value after * must be an iterable, not " ++ kindName v)) else do let q ← lift (srcM v); loop (forTurn fun l x => return l ++ [x]) (q, [])
def StarL (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (isObj v = false ∧ itemsU v = none ∧ rawIn v = none → y = (.error (typeX (cs "Value after * must be an iterable, not " ++ kindName v)), s)) ∧
  (¬(isObj v = false ∧ itemsU v = none ∧ rawIn v = none) → Source v w s y fun q s => Runs (ForTurn (fun l x s r => r = (.ok (l ++ [x]), s)) w) (q, []) s y)
theorem starL_iff {v w s y} : StarL v w s y ↔ Gives (starL v) w s y := by
  unfold StarL starL; exact gives_if gives_raise (step_iff (fun _ h => source_iff h) fun _ _ => gives_loop (forTurn_iff (b := fun l x => return l ++ [x]) fun _ _ _ _ => gives_pure))
/-- The dict for the handler of the loop; t is what self._source_traceback adds. -/
def failDict (m : T) (e : X) (o : V) (t : List V) : V := .dict (V.list ([V.list [.str (cs "message"), .str m], V.list [.str (cs "exception"), excObj e], V.list [.str (cs "handle"), o]] ++ t))
def tellLoop (o : V) (m : T) (e : X) (t : List V) : L V := do let l ← rd o "_loop"; let f ← rd l "call_exception_handler"; let d ← lift (newM 0 (failDict m e o t)); let _ ← app f [d] (handling e); return .none
def TellLoop (o : V) (m : T) (e : X) (t : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s =>
  Called f [newV s 0 (.dict (V.list ([V.list [.str (cs "message"), .str m], V.list [.str (cs "exception"), excObj e], V.list [.str (cs "handle"), o]] ++ t)))] (handling e) w s y fun _ s => y = (.ok .none, s)
theorem tellLoop_iff {o m e t w s y} : TellLoop o m e t w s y ↔ Gives (tellLoop o m e t) w s y := by
  unfold TellLoop tellLoop; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => newM_step ?_; hk
def runCall (o : V) : L V := do let c ← rd o "_context"; let r ← rd c "run"; let f ← rd o "_callback"; let a ← rd o "_args"; let l ← starL a; let _ ← app r (f :: l); return .none
def RunCall (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_context" w s y fun c s => ReadP c "run" w s y fun r s => ReadP o "_callback" w s y fun f s => ReadP o "_args" w s y fun a s => Behind (StarL a w s) y fun l s => Called r (f :: l) [] w s y fun _ s => y = (.ok .none, s)
theorem runCall_iff {o w s y} : RunCall o w s y ↔ Gives (runCall o) w s y := by unfold RunCall runCall; hk; refine behind_iff (fun _ => starL_iff) fun _ _ => ?_; hk
def handleRun (o : V) : L V := do
  match ← tryL (runCall o) ["BaseException"] with
  | .inr _ => return .none
  | .inl e => if e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true then fail e else do
    let v ← shownCall o (handling e); let t ← lift (fmtA v)
    if (← is (← rd o "_source_traceback")) = true then do let b ← rd o "_source_traceback"; tellLoop o (cs "Exception in callback " ++ t) e [V.list [.str (cs "source_traceback"), b]] else tellLoop o (cs "Exception in callback " ++ t) e []
def HandleRunAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (RunCall o w s) ["BaseException"] y
  (fun e s => (e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true → y = (.error e, s)) ∧ (¬(e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true) → ShownCall o (handling e) w s y fun v s => FmtA v w s y fun t s => ReadP o "_source_traceback" w s y fun b s => Truth b w s y fun b s =>
    (b = true → ReadP o "_source_traceback" w s y fun b s => TellLoop o (cs "Exception in callback " ++ t) e [V.list [.str (cs "source_traceback"), b]] w s y) ∧ (¬b = true → TellLoop o (cs "Exception in callback " ++ t) e [] w s y)))
  fun _ s => y = (.ok .none, s)
theorem handleRun_iff {o w s y} : HandleRunAt o w s y ↔ Gives (handleRun o) w s y := by
  unfold HandleRunAt handleRun; refine caught_iff (fun _ => runCall_iff) (fun _ _ => gives_if gives_raise (shownCall_iff fun _ _ => ?_)) fun _ _ => gives_pure
  hk <;> exact tellLoop_iff

/-! ### _ThreadSafeHandle (:118-139); super() is Handle. -/
def safeInitH (a : HandleArgs) : L V := do let _ ← handleInit a; let l ← fn "threading.RLock"; let _ ← sets a.self "_lock" l; return .none
def SafeInitHAt (a : HandleArgs) (w : World) (s : S) (y : R V) : Prop := Behind (HandleInitAt a w s) y fun _ s => On (w.ask "threading.RLock" [] s) y fun l s => Put a.self "_lock" l w s y fun s => y = (.ok .none, s)
theorem safeInitH_iff {a w s y} : SafeInitHAt a w s y ↔ Gives (safeInitH a) w s y := by unfold SafeInitHAt safeInitH; refine behind_iff (fun _ => handleInit_iff) fun _ _ => ?_; hk
/-- `with self._lock: return ...` -/
def lockedH (p : V → L V) (o : V) : L V := do let l ← rd o "_lock"; withL l (p o)
def LockedAt (At : V → World → S → R V → Prop) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => WithL l (At o w) w s y fun v s => y = (.ok v, s)
theorem locked_iff {At : V → World → S → R V → Prop} {p o w s y} (h : ∀ {s y}, At o w s y ↔ Gives (p o) w s y) : LockedAt At o w s y ↔ Gives (lockedH p o) w s y := by
  unfold LockedAt lockedH; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_; rw [← gives_ret]; exact withL_iff (fun _ _ => h) fun _ _ => gives_pure
def runLocked (o : V) : L V := do if (← is (← rd o "_cancelled")) = true then return .none else handleRun o
def RunLocked (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cancelled" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → HandleRunAt o w s y)
theorem runLocked_iff {o w s y} : RunLocked o w s y ↔ Gives (runLocked o) w s y := by unfold RunLocked runLocked; hk; exact handleRun_iff

/-! ### TimerHandle (:146-201) -/
/-- `self._when = when` and `self._scheduled = False` -/
def timerSet (o t : V) : L V := do let _ ← sets o "_when" t; let _ ← sets o "_scheduled" (.bool false); return .none
def TimerSet (o t : V) (w : World) (s : S) (y : R V) : Prop := Put o "_when" t w s y fun s => Put o "_scheduled" (.bool false) w s y fun s => y = (.ok .none, s)
theorem timerSet_iff {o t w s y} : TimerSet o t w s y ↔ Gives (timerSet o t) w s y := by unfold TimerSet timerSet; hk
/-- a is when and the arguments of Handle. -/
def timerInit (a : V × HandleArgs) : L V := do
  let _ ← handleInit a.2; let o := a.2.self
  if (← is (← rd o "_source_traceback")) = true then do let t ← rd o "_source_traceback"; let _ ← lift (delLast t); timerSet o a.1 else timerSet o a.1
def TimerInitAt (a : V × HandleArgs) (w : World) (s : S) (y : R V) : Prop := Behind (HandleInitAt a.2 w s) y fun _ s => ReadP a.2.self "_source_traceback" w s y fun t s => Truth t w s y fun b s =>
  (b = true → ReadP a.2.self "_source_traceback" w s y fun t s => DelLast t w s y fun _ s => TimerSet a.2.self a.1 w s y) ∧ (¬b = true → TimerSet a.2.self a.1 w s y)
theorem timerInit_iff {a w s y} : TimerInitAt a w s y ↔ Gives (timerInit a) w s y := by unfold TimerInitAt timerInit; refine behind_iff (fun _ => handleInit_iff) fun _ _ => ?_; hk <;> exact timerSet_iff
/-- `info.insert(pos, f'when={self._when}')`: at the end when the list is shorter -/
def whenAt (o : V) (l : List V) (n : Nat) : L V := do let t ← rd o "_when"; let t ← lift (fmtA t); let v ← lift (newOf (l.take n ++ .str (cs "when=" ++ t) :: l.drop n)); return v
def WhenAt (o : V) (l : List V) (n : Nat) (w : World) (s : S) (y : R V) : Prop := ReadP o "_when" w s y fun t s => FmtA t w s y fun t s => NewOf (l.take n ++ .str (cs "when=" ++ t) :: l.drop n) s y fun v s => y = (.ok v, s)
theorem whenAt_iff {o l n w s y} : WhenAt o l n w s y ↔ Gives (whenAt o l n) w s y := by unfold WhenAt whenAt; hk; exact last_iff (newOf_iff fun _ _ => Iff.rfl)
def timerInfo (o : V) : L V := do let l ← infoL o; if (← is (← rd o "_cancelled")) = true then whenAt o l 2 else whenAt o l 1
def TimerInfoAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (InfoL o w s) y fun l s => ReadP o "_cancelled" w s y fun c s => Truth c w s y fun b s => (b = true → WhenAt o l 2 w s y) ∧ (¬b = true → WhenAt o l 1 w s y)
theorem timerInfo_iff {o w s y} : TimerInfoAt o w s y ↔ Gives (timerInfo o) w s y := by unfold TimerInfoAt timerInfo; refine behind_iff (fun _ => infoL_iff) fun _ _ => ?_; hk <;> exact whenAt_iff
def timerHash (o : V) : L V := do let t ← rd o "_when"; let v ← lift (hashZ t); return v
def TimerHashAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_when" w s y fun t s => HashZ t w s y fun v s => y = (.ok v, s)
theorem timerHash_iff {o w s y} : TimerHashAt o w s y ↔ Gives (timerHash o) w s y := by unfold TimerHashAt timerHash; hk
/-- `if isinstance(other, TimerHandle): ...` and `return NotImplemented` -/
def ifTimer (b : V) (p : L V) : L V := do if (← is (← fn "isinstance" [b, cls "TimerHandle"])) = true then p else return cls "NotImplemented"
def IfTimer (b : V) (P : S → Prop) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [b, .meth (cs "TimerHandle")] s) y fun i s => Truth i w s y fun i s => (i = true → P s) ∧ (¬i = true → y = (.ok (.meth (cs "NotImplemented")), s))
theorem ifTimer_iff {b P p w s y} (h : ∀ s, P s ↔ Gives p w s y) : IfTimer b P w s y ↔ Gives (ifTimer b p) w s y := by
  unfold IfTimer ifTimer; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (h _) gives_pure
/-- `self._when < other._when` or, with gt, `>`; a is self and other. -/
def orderW (gt : Bool) (a : V × V) : L V := do let x ← rd a.1 "_when"; let z ← rd a.2 "_when"; if gt = true then lift (gtZ x z) else lift (ltZ x z)
def OrderW (gt : Bool) (a : V × V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ReadP a.1 "_when" w s y fun x s => ReadP a.2 "_when" w s y fun z s => (gt = true → GtZ x z w s y K) ∧ (¬gt = true → LtZ x z w s y K)
theorem orderW_step {gt a w s y K} {k : V → L V} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : OrderW gt a w s y K ↔ Gives (orderW gt a >>= k) w s y := by
  unfold OrderW orderW
  rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_; rw [bind_bind]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  rw [gives_ite]; exact gives_if (step_iff (fun _ h => gtZ_iff h) h) (step_iff (fun _ h => ltZ_iff h) h)
/-- `__lt__` and `__gt__` -/
def timerOrd (gt : Bool) (a : V × V) : L V := ifTimer a.2 (orderW gt a >>= fun v => pure v)
def TimerOrdAt (gt : Bool) (a : V × V) (w : World) (s : S) (y : R V) : Prop := IfTimer a.2 (fun s => OrderW gt a w s y fun v s => y = (.ok v, s)) w s y
theorem timerOrd_iff {gt a w s y} : TimerOrdAt gt a w s y ↔ Gives (timerOrd gt a) w s y := ifTimer_iff fun _ => orderW_step fun _ _ => gives_pure
/-- `__le__` and `__ge__`: `... or self.__eq__(other)` -/
def timerOrdEq (gt : Bool) (a : V × V) : L V := ifTimer a.2 (orderW gt a >>= fun v => do if (← is v) = true then return v else do let r ← me a.1 "__eq__" [a.2]; return r)
def TimerOrdEqAt (gt : Bool) (a : V × V) (w : World) (s : S) (y : R V) : Prop := IfTimer a.2 (fun s => OrderW gt a w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok v, s)) ∧ (¬b = true → MethK a.1 "__eq__" [a.2] [] w s y fun r s => y = (.ok r, s))) w s y
theorem timerOrdEq_iff {gt a w s y} : TimerOrdEqAt gt a w s y ↔ Gives (timerOrdEq gt a) w s y := ifTimer_iff fun _ => orderW_step fun _ _ => by hk
/-- `self.n == other.n and ...`: the first answer that is not true is given, and else that of the last. -/
def allSame (a : V × V) : List String → L V
  | [] => return .bool true
  | [n] => do let x ← rd a.1 n; let z ← rd a.2 n; let r ← lift (eqZ x z); return r
  | n :: l => do let x ← rd a.1 n; let z ← rd a.2 n; let r ← lift (eqZ x z); if (← is r) = true then allSame a l else return r
def timerEq (a : V × V) : L V := ifTimer a.2 (allSame a ["_when", "_callback", "_args", "_cancelled"])
def TimerEqAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := IfTimer a.2 (fun s =>
  ReadP a.1 "_when" w s y fun x s => ReadP a.2 "_when" w s y fun z s => EqZ w y x z s fun r s => Truth r w s y fun b s => (b = true →
  ReadP a.1 "_callback" w s y fun x s => ReadP a.2 "_callback" w s y fun z s => EqZ w y x z s fun r s => Truth r w s y fun b s => (b = true →
  ReadP a.1 "_args" w s y fun x s => ReadP a.2 "_args" w s y fun z s => EqZ w y x z s fun r s => Truth r w s y fun b s => (b = true →
  ReadP a.1 "_cancelled" w s y fun x s => ReadP a.2 "_cancelled" w s y fun z s => EqZ w y x z s fun r s => y = (.ok r, s)) ∧
  (¬b = true → y = (.ok r, s))) ∧ (¬b = true → y = (.ok r, s))) ∧ (¬b = true → y = (.ok r, s))) w s y
theorem timerEq_iff {a w s y} : TimerEqAt a w s y ↔ Gives (timerEq a) w s y := ifTimer_iff fun _ => by simp only [allSame]; hk
def timerCancel (o : V) : L V := do
  if (← is (← rd o "_cancelled")) = true then do let _ ← handleCancel o; return .none
  else do let l ← rd o "_loop"; let _ ← me l "_timer_handle_cancelled" [o]; let _ ← handleCancel o; return .none
def TimerCancelAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cancelled" w s y fun c s => Truth c w s y fun b s => (b = true → Behind (HandleCancelAt o w s) y fun _ s => y = (.ok .none, s)) ∧
  (¬b = true → ReadP o "_loop" w s y fun l s => MethK l "_timer_handle_cancelled" [o] [] w s y fun _ s => Behind (HandleCancelAt o w s) y fun _ s => y = (.ok .none, s))
theorem timerCancel_iff {o w s y} : TimerCancelAt o w s y ↔ Gives (timerCancel o) w s y := by
  unfold TimerCancelAt timerCancel; hk <;> exact behind_iff (fun _ => handleCancel_iff) fun _ _ => gives_pure
/-- _get_running_loop() in Python (:768-777) -/
def getRunning (_ : Unit) : L V := do
  let p ← rd (cls "_running_loop") "loop_pid"; let q ← lift (unpackZ 2 p); let l := q.getD 0 .none; let i := q.getD 1 .none
  if l = .none then return .none else do let g ← fn "os.getpid"; let e ← lift (eqZ i g); if (← is e) = true then return l else return .none
def GetRunningAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "_running_loop")) "loop_pid" w s y fun p s => UnpackZ 2 p w s y fun q s =>
  (q.getD 0 .none = .none → y = (.ok .none, s)) ∧ (¬q.getD 0 .none = .none → On (w.ask "os.getpid" [] s) y fun g s => EqZ w y (q.getD 1 .none) g s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (q.getD 0 .none), s)) ∧ (¬b = true → y = (.ok .none, s)))
theorem getRunning_iff {a w s y} : GetRunningAt a w s y ↔ Gives (getRunning a) w s y := by unfold GetRunningAt getRunning; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => unpackZ_iff h) fun _ _ => ?_; hk
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
