import PyLean.TextLibs.Wh.Rest

/-! Lib/wsgiref/headers.py, CPython 3.15.2, with its laws. The first argument of a method is self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Hs (latinM Latin latin_iff)

theorem methK_iff' {β : Type} {o n a kw w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MethK o n a kw w s y K ↔ y = Then (methK o n a kw w s) k := by unfold MethK methK; rw [bind_run, then_then]; exact readP_iff fun _ _ => called_iff h
theorem readP_end {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := Fi.readP_last
theorem ask_end {f a w s} {y : R V} : (On (World.ask w f a s) y fun v s => y = (.ok v, s)) ↔ y = call f a [] w s := call_end
theorem compared_iff' {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Compared a b w s y K ↔ y = Then (eqM a b w s) k := compared_iff h
/-- The steps of a law, one after the other -/
macro "steps" : tactic => `(tactic| (
  try simp only [bind_run, ite_run, pure_run, raise_run, call_run, newM_run, then_then, then_ite, then_ok, then_error]
  repeat' first
    | with_reducible exact Iff.rfl
    | with_reducible exact readP_end
    | with_reducible exact ask_end
    | with_reducible exact meth_last
    | with_reducible refine if_iff ?_ ?_
    | with_reducible refine methK_iff' fun _ _ => ?_
    | with_reducible refine meth_iff fun _ _ => ?_
    | with_reducible refine readP_iff fun _ _ => ?_
    | with_reducible refine called_iff fun _ _ => ?_
    | with_reducible refine on_iff fun _ _ => ?_
    | with_reducible refine put_iff fun _ _ => ?_
    | with_reducible refine truth_iff fun _ _ => ?_
    | with_reducible refine compared_iff' fun _ _ => ?_
    | with_reducible refine notSame_iff fun _ _ => ?_
    | with_reducible refine lower_iff fun _ _ => ?_
    | with_reducible refine upper_iff fun _ _ => ?_
    | with_reducible refine itemAt_iff fun _ _ => ?_
    | with_reducible refine itemGet_iff fun _ _ => ?_
    | with_reducible refine setAt_iff fun _ _ => ?_
    | with_reducible refine itemSet_iff fun _ _ => ?_
    | with_reducible refine in_iff fun _ _ => ?_
    | with_reducible refine isA_iff fun _ _ => ?_
    | with_reducible refine iter_iff fun _ _ => ?_
    | with_reducible refine unpackTwo_iff fun _ _ _ => ?_
    | with_reducible refine strB_iff fun _ _ => ?_
    | with_reducible refine reprB_iff fun _ _ => ?_
    | with_reducible refine str_iff fun _ _ => ?_
    | with_reducible refine repr_iff fun _ _ => ?_
    | with_reducible refine lenB_iff fun _ _ => ?_
    | with_reducible refine plusAt_iff fun _ _ => ?_
    | with_reducible refine isText_iff fun _ => ?_
    | with_reducible refine latin_iff fun _ => ?_))

/-! ### _formatparam (:18-30) -/
/-- `t.replace(c, n)` for one character c -/
def swapT (c : Nat) (n t : T) : T := t.flatMap fun d => if d = c then n else [d]
/-- u is t with n for each c. -/
inductive Swapped (c : Nat) (n : T) : T → T → Prop
  | nil : Swapped c n [] []
  | hit {t u} : Swapped c n t u → Swapped c n (c :: t) (n ++ u)
  | miss {d t u} : d ≠ c → Swapped c n t u → Swapped c n (d :: t) (d :: u)
theorem swapped_iff {c n} : ∀ {t u}, Swapped c n t u ↔ u = swapT c n t
  | [], u => ⟨fun h => (by cases h; rfl), fun h => h ▸ .nil⟩
  | d :: t, u => by
    constructor
    · intro h; cases h with
      | hit h => rw [swapped_iff.1 h]; simp [swapT]
      | miss e h => rw [swapped_iff.1 h]; simp [swapT, e]
    · intro h; subst h; by_cases e : d = c
      · subst e; rw [show swapT d n (d :: t) = n ++ swapT d n t by simp [swapT]]; exact .hit (swapped_iff.2 rfl)
      · rw [show swapT c n (d :: t) = d :: swapT c n t by simp [swapT, e]]; exact .miss e (swapped_iff.2 rfl)
/-- `v.replace(c, n)` -/
def swapV (v : V) (c : Nat) (n : T) : M V := textOr v (fun t => return .str (swapT c n t)) (meth v "replace" [.str [c], .str n])
def Swap {β : Type} (v : V) (c : Nat) (n : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => ∀ u, Swapped c n t u → K (.str u) s) (Meth v "replace" [.str [c], .str n] w s y K)
theorem swap_iff {β : Type} {v c n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Swap v c n w s y K ↔ y = Then (swapV v c n w s) k := textOr_then (fun _ => by rw [one_iff fun _ => swapped_iff]; exact h _ _) (meth_iff h)
def specials : T := cs " ()<>@,;:\\\"/[]?="
/-- `tspecials.search(v)`, true or false -/
def special (k : Kinds) (v : V) : M Bool := match k.see v with | .str t => return t.any fun c => decide (c ∈ specials) | _ => raise (noPatT k v)
def Special {β : Type} (k : Kinds) (v : V) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ t, k.see v = .str t → ((∃ c ∈ t, c ∈ cs " ()<>@,;:\\\"/[]?=") → K true s) ∧ (¬(∃ c ∈ t, c ∈ cs " ()<>@,;:\\\"/[]?=") → K false s)) ∧
  ((∀ t, k.see v ≠ .str t) → ((rawOf k v).isSome = true → y = (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)) ∧ (¬(rawOf k v).isSome = true → y = (.error (typeX (cs "expected string or bytes-like object, got '" ++ (cut200 (k.of v) ++ cs "'"))), s)))
theorem special_iff {β : Type} {q v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Special q v s y K ↔ y = Then (special q v w s) k := by
  unfold Special special
  refine (text_iff (a := fun t => k (t.any fun c => decide (c ∈ specials)) s) (b := fun _ => (.error (noPatT q v), s)) (fun t => ?_) ?_).trans (by cases q.see v <;> exact Iff.rfl)
  · have e : (∃ c ∈ t, c ∈ cs " ()<>@,;:\\\"/[]?=") ↔ (t.any fun c => decide (c ∈ specials)) = true := by simp only [List.any_eq_true, decide_eq_true_eq]; exact Iff.rfl
    rw [e]; cases t.any fun c => decide (c ∈ specials) <;> simp [h]
  · unfold noPatT; cases (rawOf q v).isSome <;> simp
structure ParamArgs where
  param : V
  value : Option V := none
  quote : Option V := none
def quotedParam (p v : V) : M V := do let v ← swapV v 92 [92, 92]; let v ← swapV v 34 [92, 34]; let p ← strB p; let v ← strB v; return .str (p ++ (cs "=\"" ++ (v ++ cs "\"")))
def formatM (a : Kinds × ParamArgs) : M V := do
  let v := dflt a.2.value .none
  if v = .none then return a.2.param
  else if 0 < (← lenB v) then do
    if (← truthM (dflt a.2.quote (.int 1))) = true then quotedParam a.2.param v
    else if (← special a.1 v) = true then quotedParam a.2.param v
    else do let p ← strB a.2.param; let v ← strB v; return .str (p ++ (cs "=" ++ v))
  else return a.2.param
def QuotedParam (p v : V) (w : World) (s : S) (y : R V) : Prop := Swap v 92 [92, 92] w s y fun v s => Swap v 34 [92, 34] w s y fun v s => StrB p w s y fun p s => StrB v w s y fun v s => y = (.ok (.str (p ++ (cs "=\"" ++ (v ++ cs "\"")))), s)
def FormatAt (a : Kinds × ParamArgs) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2.value .none v → ∀ q, Arg a.2.quote (.int 1) q →
  (v = .none → y = (.ok a.2.param, s)) ∧ (¬v = .none → LenB v w s y fun n s => (0 < n → Truth q w s y fun b s => (b = true → QuotedParam a.2.param v w s y) ∧
    (¬b = true → Special a.1 v s y fun b s => (b = true → QuotedParam a.2.param v w s y) ∧ (¬b = true → StrB a.2.param w s y fun p s => StrB v w s y fun v s => y = (.ok (.str (p ++ (cs "=" ++ v))), s)))) ∧ (¬0 < n → y = (.ok a.2.param, s)))
theorem quotedParam_iff {p v w s y} : QuotedParam p v w s y ↔ y = quotedParam p v w s := by unfold QuotedParam quotedParam; simp only [bind_run]; exact swap_iff fun _ _ => swap_iff fun _ _ => strB_iff fun _ _ => strB_iff fun _ _ => Iff.rfl
theorem format_iff {a w s y} : FormatAt a w s y ↔ y = formatM a w s := by
  unfold FormatAt formatM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  exact if_iff Iff.rfl (lenB_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff quotedParam_iff (special_iff fun _ _ => if_iff quotedParam_iff (strB_iff fun _ _ => strB_iff fun _ _ => Iff.rfl))) Iff.rfl)

/-! ### Headers.__init__, _convert_string_type (:36-54) -/
def named (b : Bool) : Names := [(cs "name", .bool b)]
def convN (o v : V) (b : Bool) : M V := methK o "_convert_string_type" [v] (named b)
def ConvN {β : Type} (o v : V) (b : Bool) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := MethK o "_convert_string_type" [v] [(cs "name", .bool b)] w s y K
theorem convN_iff {β : Type} {o v b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ConvN o v b w s y K ↔ y = Then (convN o v b w s) k := methK_iff' h
def noListX : X := typeX (cs "Headers must be a list of name/value tuples")
def checkPair (o x : V) : M Unit := do let (k, v) ← unpackTwo x; let _ ← convN o k true; let _ ← convN o v false; return ()
def headInit (a : V × Option V) : M V := do
  let h ← (if dflt a.2 .none = .none then newM 0 .nil else return dflt a.2 .none : M V)
  match listIn h with
  | none => raise noListX
  | some l => do let _ ← setV a.1 "_headers" h; let _ ← Tm.eachM (checkPair a.1) l; return .none
def HeadInitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2 .none d → ∀ h, (d = .none → h = newV s 0 .nil) → (¬d = .none → h = d) → (listIn h = none → y = (.error (typeX (cs "Headers must be a list of name/value tuples")), s)) ∧ ∀ l, listIn h = some l →
  Put a.1 "_headers" h w s y fun s => Tm.EachAt (fun x s K => UnpackTwo x w s y fun k v s => ConvN a.1 k true w s y fun _ s => ConvN a.1 v false w s y fun _ s => K () s) l s fun _ s => y = (.ok .none, s)
theorem two_cases {α : Type} {c : Prop} [Decidable c] {x p q : α} {P : Prop} : ((c → x = p) → (¬c → x = q) → P) ↔ (x = (if c then p else q) → P) := by by_cases h : c <;> simp [h]
theorem headInit_iff {a w s y} : HeadInitAt a w s y ↔ y = headInit a w s := by
  have go : ∀ h, ((listIn h = none → y = (.error (typeX (cs "Headers must be a list of name/value tuples")), s)) ∧ ∀ l, listIn h = some l → Put a.1 "_headers" h w s y fun s => Tm.EachAt (fun x s K => UnpackTwo x w s y fun k v s => ConvN a.1 k true w s y fun _ s => ConvN a.1 v false w s y fun _ s => K () s) l s fun _ s => y = (.ok .none, s)) ↔
      y = (match listIn h with | none => raise noListX | some l => do let _ ← setV a.1 "_headers" h; let _ ← Tm.eachM (checkPair a.1) l; return .none : M V) w s := fun h => by
    refine Iff.trans And.comm (opt_two.trans ?_); cases listIn h with
    | none => exact Iff.rfl
    | some l =>
      dsimp only; simp only [bind_run]
      refine put_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => Iff.rfl
      unfold checkPair; simp only [bind_run, then_then]; exact unpackTwo_iff fun _ _ _ => convN_iff fun _ _ => convN_iff fun _ _ => h _ _
  unfold HeadInitAt headInit; rw [one_iff fun _ => arg_iff]; simp only [two_cases, forall_eq, bind_run, ite_run, newM_run, pure_run, then_ite, then_ok]
  by_cases e : dflt a.2 .none = V.none
  · simp only [e, if_true]; exact go _
  · simp only [e, if_false]; exact go _
def ctrlH : X := valueX (cs "Control characters not allowed in headers")
def isCtrl (name : Bool) (c : Nat) : Bool := decide (c < 32 ∧ (name = true ∨ c ≠ 9) ∨ c = 127)
/-- The arguments are self, value and name; name is looked at only for a text. -/
def convertH (a : V × V × V) : M V := textOr a.2.1 (fun t => do if t.any (isCtrl (← truthM a.2.2)) = true then raise ctrlH else return a.2.1) do let r ← reprB a.2.1; raise (assertX (cs "Header names/values must be of type str (got " ++ (r ++ cs ")")))
def ConvertHAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := TextOr a.2.1 (fun t => Truth a.2.2 w s y fun b s =>
    ((∃ c ∈ t, c < 32 ∧ (b = true ∨ c ≠ 9) ∨ c = 127) → y = (.error (valueX (cs "Control characters not allowed in headers")), s)) ∧ (¬(∃ c ∈ t, c < 32 ∧ (b = true ∨ c ≠ 9) ∨ c = 127) → y = (.ok a.2.1, s)))
  (ReprB a.2.1 w s y fun r s => y = (.error (builtinX "AssertionError" [] (cs "Header names/values must be of type str (got " ++ (r ++ cs ")"))), s))
theorem convertH_iff {a w s y} : ConvertHAt a w s y ↔ y = convertH a w s := by
  refine textOr_iff (fun t => ?_) (by rw [bind_run]; exact reprB_iff fun _ _ => Iff.rfl)
  rw [bind_run]; refine truth_iff fun b s => ?_
  rw [ite_run, show (∃ c ∈ t, c < 32 ∧ (b = true ∨ c ≠ 9) ∨ c = 127) ↔ t.any (isCtrl b) = true by simp only [List.any_eq_true, isCtrl, decide_eq_true_eq]]
  exact if_iff Iff.rfl Iff.rfl

/-! ### The questions (:56-58, 74-142) -/
def hLen (o : V) : M V := do return .int (← lenB (← readP o "_headers"))
def HLenAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_headers" w s y fun h s => LenB h w s y fun n s => y = (.ok (.int n), s)
theorem hLen_iff {o w s y} : HLenAt o w s y ↔ y = hLen o w s := by unfold HLenAt hLen; steps
def hItem (a : V × V) : M V := meth a.1 "get" [a.2]
def HItemAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "get" [a.2] w s y fun v s => y = (.ok v, s)
theorem hItem_iff {a w s y} : HItemAt a w s y ↔ y = hItem a w s := meth_last
def hHas (a : V × V) : M V := do let v ← meth a.1 "get" [a.2]; return .bool (decide (v ≠ .none))
def HHasAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "get" [a.2] w s y fun v s => (v = .none → y = (.ok (.bool false), s)) ∧ (¬v = .none → y = (.ok (.bool true), s))
theorem hHas_iff {a w s y} : HHasAt a w s y ↔ y = hHas a w s := by unfold HHasAt hHas; simp only [bind_run]; exact meth_iff fun v s => by by_cases e : v = .none <;> simp [e, pure_run]
/-- `self._convert_string_type(name.lower(), name=True)`; the method is looked up before lower() is called. -/
def lowName (o n : V) : M V := do let f ← readP o "_convert_string_type"; callV f [← lowerM n] (named true)
def LowName {β : Type} (o n : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o "_convert_string_type" w s y fun f s => Lower n w s y fun n s => Called f [n] [(cs "name", .bool true)] w s y K
theorem lowName_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LowName o n w s y K ↔ y = Then (lowName o n w s) k := by unfold LowName lowName; simp only [bind_run, then_then]; exact readP_iff fun _ _ => lower_iff fun _ _ => called_iff h
/-- The second member of a header whose first one is equal to n, else nothing -/
def pickOne (n x : V) : M (Option V) := do if (← truthM (← eqM (← lowerM (← itemAt x 0)) n)) = true then return some (← itemAt x 1) else return none
def getAll (a : V × V) : M V := do let n ← lowName a.1 a.2; let r ← Tm.eachM (pickOne n) (← iterM (← readP a.1 "_headers")); newM 0 (V.list (r.filterMap id))
def GetAllAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := LowName a.1 a.2 w s y fun n s => ReadP a.1 "_headers" w s y fun h s => Iter h w s y fun l s =>
  Tm.EachAt (fun x s K => ItemAt x 0 w s y fun k s => Lower k w s y fun k s => Compared k n w s y fun b s => Truth b w s y fun b s => (b = true → ItemAt x 1 w s y fun v s => K (some v) s) ∧ (¬b = true → K none s)) l s
    fun r s => y = (.ok (newV s 0 (V.list (r.filterMap id))), s)
theorem getAll_iff {a w s y} : GetAllAt a w s y ↔ y = getAll a w s := by
  unfold GetAllAt getAll; simp only [bind_run]
  refine lowName_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => Iff.rfl
  unfold pickOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact itemAt_iff fun _ _ => lower_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff (itemAt_iff fun _ _ => h _ _) (h _ _)
/-- The search of get(), which ends at the first header that fits -/
def seekM (n d : V) : List V → M V | [] => return d | x :: l => do let (k, v) ← unpackTwo x; if (← truthM (← eqM (← lowerM k) n)) = true then return v else seekM n d l
def Seek (n d : V) (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok d, s) | x :: l, s => UnpackTwo x w s y fun k v s => Lower k w s y fun k s => Compared k n w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok v, s)) ∧ (¬b = true → Seek n d w y l s)
theorem seek_iff {n d w y} : ∀ {l s}, Seek n d w y l s ↔ y = seekM n d l w s
  | [], _ => Iff.rfl
  | _ :: _, _ => by unfold Seek seekM; simp only [bind_run, ite_run]; exact unpackTwo_iff fun _ _ _ => lower_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl seek_iff
def hGet (a : V × V × Option V) : M V := do let n ← lowName a.1 a.2.1; seekM n (dflt a.2.2 .none) (← iterM (← readP a.1 "_headers"))
def HGetAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 .none d → LowName a.1 a.2.1 w s y fun n s => ReadP a.1 "_headers" w s y fun h s => Iter h w s y fun l s => Seek n d w y l s
theorem hGet_iff {a w s y} : HGetAt a w s y ↔ y = hGet a w s := by unfold HGetAt hGet; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact lowName_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => seek_iff
/-- keys() and values(): each header has to be a pair. -/
def column (f : V × V → V) (o : V) : M V := do let r ← Tm.eachM (fun x => do return f (← unpackTwo x)) (← iterM (← readP o "_headers")); newM 0 (V.list r)
def KeysAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_headers" w s y fun h s => Iter h w s y fun l s => Tm.EachAt (fun x s K => UnpackTwo x w s y fun k _ s => K k s) l s fun r s => y = (.ok (newV s 0 (V.list r)), s)
def ValuesAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_headers" w s y fun h s => Iter h w s y fun l s => Tm.EachAt (fun x s K => UnpackTwo x w s y fun _ v s => K v s) l s fun r s => y = (.ok (newV s 0 (V.list r)), s)
theorem keys_iff {o w s y} : KeysAt o w s y ↔ y = column (·.1) o w s := by unfold KeysAt column; simp only [bind_run]; exact readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => by rw [bind_run, then_then]; exact unpackTwo_iff fun _ _ _ => h _ _) fun _ _ => Iff.rfl
theorem values_iff {o w s y} : ValuesAt o w s y ↔ y = column (·.2) o w s := by unfold ValuesAt column; simp only [bind_run]; exact readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => by rw [bind_run, then_then]; exact unpackTwo_iff fun _ _ _ => h _ _) fun _ _ => Iff.rfl
/-- `v[sl]` for a slice sl that gives f of the members: an object is asked. -/
def cutM (v : V) (sl : String) (f : ∀ α : Type, List α → List α) : M V := if isObj v = true then call "[]" [v, cls sl] else match kdOf v with
  | .str t => return .str (f _ t)
  | .raw t => return .dict (V.list [.meth (kindName v), .str (f _ t)])
  | .tup l => return V.list (f _ l)
  | .lst l => newM 0 (V.list (f _ l))
  | _ => if kindName v = cs "dict" then raise (builtinX "KeyError" ["LookupError"] (cs sl)) else raise (typeX (cs "'" ++ (kindName v ++ cs "' object is not subscriptable")))
def Cut {β : Type} (v : V) (sl : String) (f : ∀ α : Type, List α → List α) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "[]" [v, .meth (cs sl)] s) y K) ∧ (¬isObj v = true →
  (∀ t, kdOf v = .str t → K (.str (f _ t)) s) ∧ (∀ t, kdOf v = .raw t → K (.dict (V.list [.meth (kindName v), .str (f _ t)])) s) ∧ (∀ l, kdOf v = .tup l → K (V.list (f _ l)) s) ∧ (∀ l, kdOf v = .lst l → K (newV s 0 (V.list (f _ l))) s) ∧
  ((∀ t, kdOf v ≠ .str t) → (∀ t, kdOf v ≠ .raw t) → (∀ l, kdOf v ≠ .tup l) → (∀ l, kdOf v ≠ .lst l) → (kindName v = cs "dict" → y = (.error (builtinX "KeyError" ["LookupError"] (cs sl)), s)) ∧ (¬kindName v = cs "dict" → y = (.error (typeX (cs "'" ++ (kindName v ++ cs "' object is not subscriptable"))), s))))
theorem cut_iff {β : Type} {v sl f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Cut v sl f w s y K ↔ y = Then (cutM v sl f w s) k := by
  unfold Cut cutM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases kdOf v <;> simp [pure_run, then_ok, newM_run, h, ite_run, raise_run, then_ite, then_error] <;> exact if_iff Iff.rfl Iff.rfl
/-- `self._headers[:]`: a new list for a list; a tuple, a text or bytes is itself. -/
def itemsM (o : V) : M V := do cutM (← readP o "_headers") "slice(None, None, None)" fun _ l => l
def ItemsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_headers" w s y fun h s => Cut h "slice(None, None, None)" (fun _ l => l) w s y fun v s => y = (.ok v, s)
theorem items_iff {o w s y} : ItemsAt o w s y ↔ y = itemsM o w s := by
  unfold ItemsAt itemsM; simp only [bind_run]; refine readP_iff fun _ _ => (cut_iff fun _ _ => Iff.rfl).trans ?_
  rw [show ∀ r : R V, (Then r fun v s => (.ok v, s)) = r from fun r => by rcases r with ⟨r, s⟩; cases r <;> rfl]
/-- Each value has a class with a name, None and an int too: with such a self the first attribute that is missing is _headers. -/
def hRepr (o : V) : M V := do
  if plain o = true then readP o "_headers" else do
    let c ← readP o "__class__"; let n ← strB (← readP c "__name__"); let r ← reprB (← readP o "_headers"); return .str (n ++ (cs "(" ++ (r ++ cs ")")))
def HReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := (plain o = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ cs "' object has no attribute '_headers'"))), s)) ∧
  (¬plain o = true → ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrB n w s y fun n s => ReadP o "_headers" w s y fun h s => ReprB h w s y fun r s => y = (.ok (.str (n ++ (cs "(" ++ (r ++ cs ")")))), s))
theorem hRepr_iff {o w s y} : HReprAt o w s y ↔ y = hRepr o w s := by
  unfold HReprAt hRepr; rw [ite_run]; refine if_iff2 (fun h => ?_) fun _ => by steps
  unfold readP; rw [ite_run, if_pos h]; exact Iff.rfl

/-! ### __str__ and __bytes__ (:144-150) -/
def fewP (n : Nat) : X := typeX (cs "not enough arguments for format string (got " ++ (Bd.num n ++ cs ")"))
def manyP (n : Nat) : X := typeX (cs "not all arguments converted during string formatting (required 2, got " ++ (Bd.num n ++ cs ")"))
/-- `"%s: %s" % x`: the members of a tuple, also of a subclass, are the arguments, and x alone is one. -/
def lineM (k : Kinds) (x : V) : M T := match (k.see x).members with
  | none => do let _ ← strB x; raise (fewP 1)
  | some [] => raise (fewP 0)
  | some [a] => do let _ ← strB a; raise (fewP 1)
  | some (a :: b :: l) => do let a ← strB a; let b ← strB b; if l = [] then return a ++ (cs ": " ++ b) else raise (manyP (l.length + 2))
def LineAt {β : Type} (k : Kinds) (x : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  ((k.see x).members = none → StrB x w s y fun _ s => y = (.error (typeX (cs "not enough arguments for format string (got 1)")), s)) ∧
  ((k.see x).members = some [] → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
  (∀ a, (k.see x).members = some [a] → StrB a w s y fun _ s => y = (.error (typeX (cs "not enough arguments for format string (got 1)")), s)) ∧
  ∀ a b l, (k.see x).members = some (a :: b :: l) → StrB a w s y fun a s => StrB b w s y fun b s => (l = [] → K (a ++ (cs ": " ++ b)) s) ∧
    (¬l = [] → y = (.error (typeX (cs "not all arguments converted during string formatting (required 2, got " ++ (Bd.num (l.length + 2) ++ cs ")"))), s))
theorem line_iff {β : Type} {q x w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LineAt q x w s y K ↔ y = Then (lineM q x w s) k := by
  unfold LineAt lineM; rcases (q.see x).members with _ | _ | ⟨a, _ | ⟨b, l⟩⟩
  · refine Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => by cases e⟩⟩ ?_; dsimp only; rw [bind_run, then_then]; exact strB_iff fun _ _ => Iff.rfl
  · exact Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ e => (by cases e), fun _ _ _ e => by cases e⟩⟩ Iff.rfl
  · refine Iff.trans ⟨fun g => g.2.2.1 a rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ e => (by cases e; exact g), fun _ _ _ e => by cases e⟩⟩ ?_; dsimp only; rw [bind_run, then_then]; exact strB_iff fun _ _ => Iff.rfl
  · refine Iff.trans ⟨fun g => g.2.2.2 a b l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => by cases e; exact g⟩⟩ ?_
    dsimp only; simp only [bind_run, then_then]; exact strB_iff fun _ _ => strB_iff fun _ _ => by rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
def crlf : T := cs "\r\n"
def hStr (a : Kinds × V) : M V := do let r ← Tm.eachM (lineM a.1) (← iterM (← readP a.2 "_headers")); return .str (crlf.intercalate (r ++ [[], []]))
/-- Each header is a line with CR LF behind it, and one more CR LF ends the text. -/
def HStrAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "_headers" w s y fun h s => Iter h w s y fun l s => Tm.EachAt (fun x s K => LineAt a.1 x w s y K) l s fun r s => y = (.ok (.str (r.flatMap (· ++ cs "\r\n") ++ cs "\r\n")), s)
theorem lines_eq (z : T) : ∀ r : List T, z.intercalate (r ++ [[], []]) = r.flatMap (· ++ z) ++ z
  | [] => by simp [List.intercalate, List.intersperse]
  | a :: r => by
    have := lines_eq z r
    rcases r with _ | ⟨b, r⟩
    · simp [List.intercalate, List.intersperse]
    · simp only [List.intercalate, List.cons_append, List.intersperse, List.flatten_cons, List.flatMap_cons, List.append_assoc] at this ⊢; rw [this]
theorem hStr_iff {a w s y} : HStrAt a w s y ↔ y = hStr a w s := by
  unfold HStrAt hStr crlf; simp only [bind_run, lines_eq]; exact readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (f := lineM a.1) (fun _ _ _ _ h => line_iff h) fun _ _ => Iff.rfl
def hBytes (o : V) : M V := do let b ← latinM (← strM o); return bytesV b
def HBytesAt (o : V) (w : World) (s : S) (y : R V) : Prop := Str o w s y fun t s => Latin t s y fun b => y = (.ok (bytesV b), s)
theorem hBytes_iff {o w s y} : HBytesAt o w s y ↔ y = hBytes o w s := by unfold HBytesAt hBytes; steps

/-! ### The changes (:60-72, 152-192) -/
/-- `self._headers.append((name, value))`: append is looked up before the two are converted. -/
def hSet (a : V × V × V) : M V := do let _ ← delItem a.1 a.2.1; let f ← readP (← readP a.1 "_headers") "append"; let n ← convN a.1 a.2.1 true; let v ← convN a.1 a.2.2 false; let _ ← callV f [V.list [n, v]]; return .none
def HSetAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := DelItem a.1 a.2.1 w s y fun s => ReadP a.1 "_headers" w s y fun h s => ReadP h "append" w s y fun f s => ConvN a.1 a.2.1 true w s y fun n s => ConvN a.1 a.2.2 false w s y fun v s =>
  Called f [V.list [n, v]] [] w s y fun _ s => y = (.ok .none, s)
theorem hSet_iff {a w s y} : HSetAt a w s y ↔ y = hSet a w s := by unfold HSetAt hSet; simp only [bind_run]; exact delItem_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => convN_iff fun _ _ => convN_iff fun _ _ => called_iff fun _ _ => Iff.rfl
/-- `h[:] = l` for a new list l -/
def fillM (h l : V) : M V := if isTuple h = true then raise (typeX (cs "'tuple' object does not support item assignment")) else itemSet h (cls "slice(None, None, None)") l
def Fill {β : Type} (h l : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (isTuple h = true → y = (.error (typeX (cs "'tuple' object does not support item assignment")), s)) ∧ (¬isTuple h = true → ItemSet h (.meth (cs "slice(None, None, None)")) l w s y K)
theorem fill_iff {β : Type} {h l w s} {y : R β} {K} {k : V → S → R β} (g : ∀ v s, K s ↔ y = k v s) : Fill h l w s y K ↔ y = Then (fillM h l w s) k := by unfold Fill fillM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (itemSet_iff g)
def keepOne (n x : V) : M (Option V) := do if (← truthM (← neM (← lowerM (← itemAt x 0)) n)) = true then return some x else return none
/-- The list of the others is made first; then `self._headers` is read again, and the slice of it that has all is replaced. -/
def hDel (a : V × V) : M V := do
  let n ← lowName a.1 a.2; let r ← Tm.eachM (keepOne n) (← iterM (← readP a.1 "_headers")); let h ← readP a.1 "_headers"; let l ← newM 0 (V.list (r.filterMap id))
  let _ ← fillM h l; return .none
def HDelAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := LowName a.1 a.2 w s y fun n s => ReadP a.1 "_headers" w s y fun h s => Iter h w s y fun l s =>
  Tm.EachAt (fun x s K => ItemAt x 0 w s y fun k s => Lower k w s y fun k s => NotSame k n w s y fun b s => Truth b w s y fun b s => (b = true → K (some x) s) ∧ (¬b = true → K none s)) l s
    fun r s => ReadP a.1 "_headers" w s y fun h s => Fill h (newV s 0 (V.list (r.filterMap id))) w s y fun s => y = (.ok .none, s)
theorem hDel_iff {a w s y} : HDelAt a w s y ↔ y = hDel a w s := by
  unfold HDelAt hDel; simp only [bind_run, newM_run, then_ok]
  refine lowName_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => readP_iff fun _ _ => fill_iff fun _ _ => Iff.rfl
  unfold keepOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact itemAt_iff fun _ _ => lower_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (h _ _)
def hDefault (a : V × V × V) : M V := do
  let r ← meth a.1 "get" [a.2.1]
  if r = .none then do let f ← readP (← readP a.1 "_headers") "append"; let n ← convN a.1 a.2.1 true; let v ← convN a.1 a.2.2 false; let _ ← callV f [V.list [n, v]]; return a.2.2 else return r
def HDefaultAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "get" [a.2.1] w s y fun r s => (r = .none → ReadP a.1 "_headers" w s y fun h s => ReadP h "append" w s y fun f s => ConvN a.1 a.2.1 true w s y fun n s => ConvN a.1 a.2.2 false w s y fun v s =>
  Called f [V.list [n, v]] [] w s y fun _ s => y = (.ok a.2.2, s)) ∧ (¬r = .none → y = (.ok r, s))
theorem hDefault_iff {a w s y} : HDefaultAt a w s y ↔ y = hDefault a w s := by unfold HDefaultAt hDefault; simp only [bind_run, ite_run]; exact meth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => convN_iff fun _ _ => convN_iff fun _ _ => called_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The texts of the members of a list that join() is given; i is the place of the first. -/
def textsK (k : Kinds) : Nat → List V → M (List T) | _, [] => return [] | i, v :: l => match k.see v with | .str t => do let r ← textsK k (i + 1) l; return t :: r | _ => raise (notStrX i (k.of v))
def TextsK {β : Type} (k : Kinds) (s : S) (y : R β) : Nat → List V → (List T → Prop) → Prop | _, [], K => K [] | i, v :: l, K => (∀ t, k.see v = .str t → TextsK k s y (i + 1) l fun r => K (t :: r)) ∧
  ((∀ t, k.see v ≠ .str t) → y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 (k.of v) ++ cs " found"))))), s))
theorem textsK_iff {β : Type} {q w s} {y : R β} : ∀ {l i K} {k : List T → S → R β}, (∀ r, K r ↔ y = k r s) → (TextsK q s y i l K ↔ y = Then (textsK q i l w s) k)
  | [], _, _, _, h => h _
  | v :: l, i, _, k, h => by
    unfold TextsK textsK
    refine (text_iff (a := fun t => Then ((textsK q (i + 1) l) w s) fun r s => k (t :: r) s) (b := fun _ => (.error (notStrX i (q.of v)), s)) (fun t => textsK_iff fun _ => h _) Iff.rfl).trans ?_
    cases q.see v <;> first | exact Iff.rfl | (dsimp only; rw [bind_run, then_then]; exact Iff.rfl)
structure AddArgs where
  self : V
  name : V
  value : V
  params : Names := []
def paramOne (o : V) (p : T × V) : M V := do
  let k ← convN o (.str p.1) true
  if p.2 = .none then swapV k 95 [45] else do let v ← convN o p.2 false; call "_formatparam" [← swapV k 95 [45], v]
def paramsM (o : V) : Names → M (List V) | [] => return [] | p :: l => do let v ← paramOne o p; let r ← paramsM o l; return v :: r
def ParamsAt {β : Type} (o : V) (w : World) (y : R β) : Names → S → (List V → S → Prop) → Prop | [], s, K => K [] s | p :: l, s, K => ConvN o (.str p.1) true w s y fun k s =>
  (p.2 = .none → Swap k 95 [45] w s y fun v s => ParamsAt o w y l s fun r s => K (v :: r) s) ∧ (¬p.2 = .none → ConvN o p.2 false w s y fun v s => Swap k 95 [45] w s y fun k s => On (w.ask "_formatparam" [k, v] s) y fun v s => ParamsAt o w y l s fun r s => K (v :: r) s)
theorem params_iff {β : Type} {o w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ r s, K r s ↔ y = k r s) → (ParamsAt o w y l s K ↔ y = Then (paramsM o l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by
    unfold ParamsAt paramsM paramOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact convN_iff fun _ _ => if_iff (swap_iff fun _ _ => params_iff fun _ _ => h _ _) (convN_iff fun _ _ => swap_iff fun _ _ => on_iff fun _ _ => params_iff fun _ _ => h _ _)
def addMore (k : Kinds) (a : AddArgs) (first : List V) : M V := do
  let r ← paramsM a.self a.params; let f ← readP (← readP a.self "_headers") "append"; let n ← convN a.self a.name true; let l ← textsK k 0 (first ++ r)
  let _ ← callV f [V.list [n, .str ((cs "; ").intercalate l)]]; return .none
def hAdd (a : Kinds × AddArgs) : M V := if a.2.value = .none then addMore a.1 a.2 [] else do let v ← convN a.2.self a.2.value false; addMore a.1 a.2 [v]
def AddMore (k : Kinds) (a : AddArgs) (first : List V) (w : World) (s : S) (y : R V) : Prop := ParamsAt a.self w y a.params s fun r s => ReadP a.self "_headers" w s y fun h s => ReadP h "append" w s y fun f s => ConvN a.self a.name true w s y fun n s =>
  TextsK k s y 0 (first ++ r) fun l => Called f [V.list [n, .str ((cs "; ").intercalate l)]] [] w s y fun _ s => y = (.ok .none, s)
def HAddAt (a : Kinds × AddArgs) (w : World) (s : S) (y : R V) : Prop := (a.2.value = .none → AddMore a.1 a.2 [] w s y) ∧ (¬a.2.value = .none → ConvN a.2.self a.2.value false w s y fun v s => AddMore a.1 a.2 [v] w s y)
theorem addMore_iff {k a l w s y} : AddMore k a l w s y ↔ y = addMore k a l w s := by unfold AddMore addMore; simp only [bind_run]; exact params_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => convN_iff fun _ _ => textsK_iff fun _ => called_iff fun _ _ => Iff.rfl
theorem hAdd_iff {a w s y} : HAddAt a w s y ↔ y = hAdd a w s := by unfold HAddAt hAdd; simp only [bind_run, ite_run]; exact if_iff addMore_iff (convN_iff fun _ _ => addMore_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
