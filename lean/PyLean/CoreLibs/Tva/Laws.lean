import PyLean.CoreLibs.Tva.Model
import PyLean.CoreLibs.Gal.Proofs

/-! What each function of the first part of Objects/typevarobject.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Tva

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)

structure Fns where
  noDefaultRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  noDefaultReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  noDefaultNew : ∀ {O E S : Type}, World O E S → List O → List (O × O) → L E S O
  constRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  format : ∀ {O E S : Type}, World O E S → List O → L E S Int
  constCall : ∀ {O E S : Type}, World O E S → O → List O → List (O × O) → L E S O
  constAlloc : ∀ {O E S : Type}, World O E S → O → L E S O
  callTyping : ∀ {O E S : Type}, World O E S → String → List O → L E S O
  typeCheck : ∀ {O E S : Type} [DecidableEq O], World O E S → O → String → L E S O
  makeUnion : ∀ {O E S : Type}, World O E S → O → O → L E S O
  unpack : ∀ {O E S : Type}, World O E S → O → L E S O
  unpackIter : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarDealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
  typevarRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarBound : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarConstraints : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarEvBound : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarEvConstraints : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarEvDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarAlloc : ∀ {O E S : Type}, World O E S → O → Option O → Option O → Option O → Option O → Option O → Bool → Bool → Bool → Option O → L E S O
  typevarNewImpl : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → O → O → Bool → Bool → Bool → L E S O
  typevarNew : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → Option O → Option O → Option O → Option O → Option O → L E S O
  typevarSubst : ∀ {O E S : Type}, World O E S → O → O → L E S O
  typevarPrepare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → O → L E S O
  typevarReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  typevarHasDefault : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  typevarMro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  attrDealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
  attrCompare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  attrNew : ∀ {O E S : Type}, World O E S → O → O → L E S O
  argsRepr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  argsNew : ∀ {O E S : Type}, World O E S → O → O → L E S O
  argsMro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  kwargsRepr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  kwargsNew : ∀ {O E S : Type}, World O E S → O → O → L E S O
  kwargsMro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  paramspecDealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
  paramspecRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecArgs : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecKwargs : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecEvDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecAlloc : ∀ {O E S : Type}, World O E S → O → Option O → Option O → Bool → Bool → Bool → Option O → L E S O
  paramspecNewImpl : ∀ {O E S : Type}, World O E S → O → O → O → Bool → Bool → Bool → L E S O
  paramspecNew : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Option O → Option O → Option O → Option O → Option O → L E S O
  paramspecSubst : ∀ {O E S : Type}, World O E S → O → O → L E S O
  paramspecPrepare : ∀ {O E S : Type}, World O E S → O → O → O → L E S O
  paramspecReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  paramspecHasDefault : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  paramspecMro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  tvtDealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
  tvtRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  tvtAlloc : ∀ {O E S : Type}, World O E S → O → Option O → Option O → Bool → Bool → Bool → Option O → L E S O
  tvtImpl : ∀ {O E S : Type}, World O E S → O → O → Bool → Bool → Bool → O → L E S O
  tvtNew : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Option O → Option O → Option O → Option O → Option O → L E S O
  tvtSubst : ∀ {O E S : Type}, World O E S → O → O → L E S O
  tvtPrepare : ∀ {O E S : Type}, World O E S → O → O → O → L E S O
  tvtReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  tvtHasDefault : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  tvtMro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  tvtDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  tvtEvDefault : ∀ {O E S : Type}, World O E S → O → L E S O
  makeTypevar : ∀ {O E S : Type}, World O E S → O → Option O → Option O → L E S O
  makeParamspec : ∀ {O E S : Type}, World O E S → O → L E S O
  makeTvt : ∀ {O E S : Type}, World O E S → O → L E S O
  paramDefault : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  setDefault : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  caller : ∀ {O E S : Type}, World O E S → S → O
def fns : Fns where
  noDefaultRepr := noDefaultRepr_
  noDefaultReduce := noDefaultReduce_
  noDefaultNew := noDefaultNew_
  constRepr := constRepr_
  format := format_
  constCall := constCall_
  constAlloc := constAlloc_
  callTyping := callTyping_
  typeCheck := typeCheck_
  makeUnion := makeUnion_
  unpack := unpack_
  unpackIter := unpackIter_
  typevarDealloc := typevarDealloc_
  typevarRepr := typevarRepr_
  typevarBound := typevarBound_
  typevarDefault := typevarDefault_
  typevarConstraints := typevarConstraints_
  typevarEvBound := typevarEvBound_
  typevarEvConstraints := typevarEvConstraints_
  typevarEvDefault := typevarEvDefault_
  typevarAlloc := typevarAlloc_
  typevarNewImpl := typevarNewImpl_
  typevarNew := typevarNew_
  typevarSubst := typevarSubst_
  typevarPrepare := typevarPrepare_
  typevarReduce := typevarReduce_
  typevarHasDefault := typevarHasDefault_
  typevarMro := typevarMro_
  attrDealloc := attrDealloc_
  attrCompare := attrCompare_
  attrNew := attrNew_
  argsRepr := argsRepr_
  argsNew := argsNew_
  argsMro := argsMro_
  kwargsRepr := kwargsRepr_
  kwargsNew := kwargsNew_
  kwargsMro := kwargsMro_
  paramspecDealloc := paramspecDealloc_
  paramspecRepr := paramspecRepr_
  paramspecArgs := paramspecArgs_
  paramspecKwargs := paramspecKwargs_
  paramspecDefault := paramspecDefault_
  paramspecEvDefault := paramspecEvDefault_
  paramspecAlloc := paramspecAlloc_
  paramspecNewImpl := paramspecNewImpl_
  paramspecNew := paramspecNew_
  paramspecSubst := paramspecSubst_
  paramspecPrepare := paramspecPrepare_
  paramspecReduce := paramspecReduce_
  paramspecHasDefault := paramspecHasDefault_
  paramspecMro := paramspecMro_
  tvtDealloc := tvtDealloc_
  tvtRepr := tvtRepr_
  tvtAlloc := tvtAlloc_
  tvtImpl := tvtImpl_
  tvtNew := tvtNew_
  tvtSubst := tvtSubst_
  tvtPrepare := tvtPrepare_
  tvtReduce := tvtReduce_
  tvtHasDefault := tvtHasDefault_
  tvtMro := tvtMro_
  tvtDefault := tvtDefault_
  tvtEvDefault := tvtEvDefault_
  makeTypevar := makeTypevar_
  makeParamspec := makeParamspec_
  makeTvt := makeTvt_
  paramDefault := paramDefault_
  setDefault := setDefault_
  caller := caller_

section
variable {O E S α β : Type}
/-- typing.NAME is looked up and called with these arguments. -/
def TypingAt (W : World O E S) (name : String) (args : List O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := Ask (W.imp "typing" s) y fun m s => Ask (W.getAttrString m name s) y fun f s => Ask (W.call f args s) y K
/-- The class of None for None; else the answer of typing._type_check(x, msg) -/
def CheckAt (W : World O E S) (x : O) (msg : String) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := (x = W.none → K W.noneType s) ∧ (x ≠ W.none → Made (W.str msg s) fun m s => TypingAt W "_type_check" [x, m] s y K)
/-- typing.Unpack[x] -/
def UnpackAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := Ask (W.imp "typing" s) y fun m s => Ask (W.getAttrString m "Unpack" s) y fun u s => Ask (W.getItem u x s) y K
/-- One argument, an int or something with `__index__`, that fits in a C int -/
def FormatAt (W : World O E S) (args : List O) (s : S) (y : Res E S β) (K : Int → S → Prop) : Prop :=
  (args.length ≠ 1 → y = (.error (.new "TypeError" ("constevaluator.__call__() takes exactly 1 argument (" ++ toString args.length ++ " given)")), s)) ∧ ∀ x, args = [x] → Ask (W.index x s) y fun n s =>
    (n < -9223372036854775808 ∨ 9223372036854775807 < n → y = (.error (.new "OverflowError" "Python int too large to convert to C long"), s)) ∧ (2147483647 < n ∧ n ≤ 9223372036854775807 → y = (.error (.new "OverflowError" "signed integer is greater than maximum"), s)) ∧
    (-9223372036854775808 ≤ n ∧ n < -2147483648 → y = (.error (.new "OverflowError" "signed integer is less than minimum"), s)) ∧ (-2147483648 ≤ n ∧ n ≤ 2147483647 → K n s)
/-- The texts of the items in turn, by _Py_typing_type_repr(); the first exception comes out. -/
def TextsAt (W : World O E S) : List O → S → Res E S β → (List String → S → Prop) → Prop
  | [], s, _, K => K [] s
  | a :: l, s, y, K => Ask (W.typeRepr a s) y fun t s => TextsAt W l s y fun ts s => K (t :: ts) s
def commas : List String → String | [] => "" | [t] => t | t :: l => t ++ ", " ++ commas l
/-- The references that are given back, the first one first -/
def giveBack (W : World O E S) : List O → S → S | [], s => s | x :: l, s => giveBack W l (W.drop x s)
/-- With infer_variance the name itself, a str or an instance of a subclass; else a new str -/
def ReprAt (W : World O E S) (name : O) (co contra infer : Bool) (s : S) (y : Res E S O) : Prop := (infer = true → y = (.ok name, s)) ∧ (infer = false →
  (co = true → Made (W.str ("+" ++ W.text name s) s) fun r s => y = (.ok r, s)) ∧ (co = false → contra = true → Made (W.str ("-" ++ W.text name s) s) fun r s => y = (.ok r, s)) ∧ (co = false → contra = false → Made (W.str ("~" ++ W.text name s) s) fun r s => y = (.ok r, s)))
/-- A value that is there is given, else its evaluator is called without arguments and the answer kept, over one that came meanwhile. An exception comes out, and then no value is kept, not even one that came meanwhile. N is for no value and no evaluator. -/
def LazyAt (W : World O E S) (v ev : Option O) (keep : Option O → S → S) (s : S) (y : Res E S β) (N : Prop) (K : O → S → Prop) : Prop :=
  Opt v (Opt ev N fun e => Try (W.callNoArgs e s) (fun e s => y = (.error (.out e), keep none s)) fun v s => K v (keep (some v) s)) fun v => K v s
/-- The evaluator, else a new one for the value, else None -/
def EvaluatorAt (W : World O E S) (ev v : Option O) (s : S) (y : Res E S O) : Prop := Opt ev (Opt v (y = (.ok W.none, s)) fun v => Made (W.newConst v s) fun c s => y = (.ok c, s)) fun e => y = (.ok e, s)
/-- The module of the function that runs, or None when no frame runs, the frame has no function, or the function has no module -/
def CallerAt (W : World O E S) (s : S) (K : O → Prop) : Prop := (∀ f m, W.frame s = some (some f) → W.fnModule f s = some m → K m) ∧ ((∀ f, W.frame s = some (some f) → W.fnModule f s = none) → K W.none)
/-- The new object r, and `__module__` when one is given -/
def AllocAt (W : World O E S) (r : O × S) (m : Option O) (y : Res E S O) : Prop := Made r fun x s => Opt m (y = (.ok x, s)) fun m => Ask (W.setAttr x "__module__" m s) y fun _ s => y = (.ok x, s)
/-- The checks of the three flags -/
def VarianceAt (co contra infer : Bool) (s : S) (y : Res E S β) (K : Prop) : Prop := (co = true ∧ contra = true → y = (.error (.new "ValueError" "Bivariant types are not supported."), s)) ∧
  (¬(co = true ∧ contra = true) → (infer = true ∧ (co = true ∨ contra = true) → y = (.error (.new "ValueError" "Variance cannot be specified with infer_variance."), s)) ∧ (¬(infer = true ∧ (co = true ∨ contra = true)) → K))
/-- TypeVar(): the flags, then the bound, which typing checks, then the number of constraints, then the bound together with constraints. Constraints are not checked by typing. -/
def NewTvAt (W : World O E S) (name : O) (l : List O) (b d : O) (co contra infer : Bool) (s : S) (y : Res E S O) : Prop := VarianceAt co contra infer s y (
  let K (b : Option O) (s : S) : Prop := (l.length = 1 → y = (.error (.new "TypeError" "A single constraint is not allowed"), s)) ∧ (l = [] → CallerAt W s fun m => AllocAt W (W.newTv ⟨name, b, none, none, none, some d, none, co, contra, infer⟩ s) (some m) y) ∧
    (2 ≤ l.length → (b ≠ none → y = (.error (.new "TypeError" "Constraints cannot be combined with bound=..."), s)) ∧ (b = none → Made (W.newTuple l s) fun c s => CallerAt W s fun m => AllocAt W (W.newTv ⟨name, none, none, some c, none, some d, none, co, contra, infer⟩ s) (some m) y))
  (b = W.none → K none s) ∧ (b ≠ W.none → CheckAt W b "Bound must be a type." s y fun b s => K (some b) s))
/-- ParamSpec() and TypeVarTuple(): only the flags are checked. -/
def NewPsAt (W : World O E S) (type name b d : O) (co contra infer : Bool) (s : S) (y : Res E S O) : Prop := VarianceAt co contra infer s y (CallerAt W s fun m => AllocAt W (W.newPs type ⟨name, some b, some d, none, co, contra, infer⟩ s) (some m) y)
/-- The name is a str or an instance of a subclass. -/
def NameAt (W : World O E S) (fname : String) (x : O) (s : S) (y : Res E S β) (K : Prop) : Prop := (W.isStr x s = true → K) ∧ (W.isStr x s = false → (x = W.none → y = (.error (.new "TypeError" (fname ++ "() argument 'name' must be str, not None")), s)) ∧
  (x ≠ W.none → y = (.error (.new "TypeError" (fname ++ "() argument 'name' must be str, not " ++ cut 50 (W.tpName x s))), s)))
def FlagAt (W : World O E S) (x : Option O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop := Opt x (K false s) fun x => Ask (W.isTrue x s) y K
/-- str() of the alias is asked for the text, and can raise. -/
def FewAt (W : World O E S) (alias : O) (n i : Int) (s : S) (y : Res E S β) : Prop := Ask (W.strOf alias s) y fun t s => y = (.error (.new "TypeError" ("Too few arguments for " ++ t ++ "; actual " ++ toString n ++ ", expected at least " ++ toString (i + 1))), s)
/-- By the exact class: P for a TypeVar, Q for a ParamSpec and a TypeVarTuple, R for all others -/
def KindAt (W : World O E S) (x : O) (s : S) (tv : O) (P Q R : Prop) : Prop := (W.typeOf x s = tv → P) ∧ (W.typeOf x s ≠ tv → (W.typeOf x s = W.paramspecType ∨ W.typeOf x s = W.tvtType → Q) ∧ (¬(W.typeOf x s = W.paramspecType ∨ W.typeOf x s = W.tvtType) → R))
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  noDefaultRepr : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.str "typing.NoDefault" s) (fun r s => y = (.ok r, s)) ↔ Gives (F.noDefaultRepr W x) s y
  noDefaultReduce : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.str "NoDefault" s) (fun r s => y = (.ok r, s)) ↔ Gives (F.noDefaultReduce W x) s y
  noDefaultNew : ∀ {O E S : Type} (W : World O E S) args kw s y, ((args = [] ∧ kw = [] → y = (.ok W.noDefault, s)) ∧ (¬(args = [] ∧ kw = []) → y = (.error (.new "TypeError" "NoDefaultType takes no arguments"), s))) ↔ Gives (F.noDefaultNew W args kw) s y
  constRepr : ∀ {O E S : Type} (W : World O E S) c s y, Ask (W.repr (W.value c s) s) y (fun r s => Made (W.str ("<constevaluator " ++ r ++ ">") s) (fun r s => y = (.ok r, s))) ↔ Gives (F.constRepr W c) s y
  format : ∀ {O E S : Type} (W : World O E S) args s y, FormatAt W args s y (fun r s => y = (.ok r, s)) ↔ Gives (F.format W args) s y
  /-- Only the format STRING, 4, gives a text; any other int, also one that is no format, gives the value. -/
  constCall : ∀ {O E S : Type} (W : World O E S) c args kw s y, ((kw ≠ [] → y = (.error (.new "TypeError" "constevaluator.__call__() takes no keyword arguments"), s)) ∧ (kw = [] → FormatAt W args s y fun n s =>
    (n = 4 → (W.isTuple (W.value c s) s = true → TextsAt W (W.items (W.value c s) s) s y fun ts s => Made (W.str ("(" ++ commas ts ++ ")") s) (fun r s => y = (.ok r, s))) ∧
      (W.isTuple (W.value c s) s = false → Ask (W.typeRepr (W.value c s) s) y fun t s => Made (W.str t s) (fun r s => y = (.ok r, s)))) ∧ (n ≠ 4 → y = (.ok (W.value c s), s)))) ↔ Gives (F.constCall W c args kw) s y
  constAlloc : ∀ {O E S : Type} (W : World O E S) v s y, Made (W.newConst v s) (fun r s => y = (.ok r, s)) ↔ Gives (F.constAlloc W v) s y
  callTyping : ∀ {O E S : Type} (W : World O E S) n a s y, TypingAt W n a s y (fun r s => y = (.ok r, s)) ↔ Gives (F.callTyping W n a) s y
  typeCheck : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x m s y, CheckAt W x m s y (fun r s => y = (.ok r, s)) ↔ Gives (F.typeCheck W x m) s y
  makeUnion : ∀ {O E S : Type} (W : World O E S) a b s y, Made (W.newTuple [a, b] s) (fun t s => Ask (W.union t s) y (fun r s => y = (.ok r, s))) ↔ Gives (F.makeUnion W a b) s y
  unpack : ∀ {O E S : Type} (W : World O E S) x s y, UnpackAt W x s y (fun r s => y = (.ok r, s)) ↔ Gives (F.unpack W x) s y
  unpackIter : ∀ {O E S : Type} (W : World O E S) x s y, UnpackAt W x s y (fun u s => Made (W.newTuple [u] s) fun t s => Ask (W.iter t s) y (fun r s => y = (.ok r, s))) ↔ Gives (F.unpackIter W x) s y
  /-- The references are given back in this order, then the dict is cleared, and only then the weak references are: their callbacks see no attribute. -/
  typevarDealloc : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (), W.free x (W.clearWeak x (W.clearDict x (giveBack W ([(W.tv x s).name] ++ (W.tv x s).bound.toList ++ (W.tv x s).evBound.toList ++ (W.tv x s).cons.toList ++ (W.tv x s).evCons.toList ++ (W.tv x s).dflt.toList ++ (W.tv x s).evDflt.toList) s)))) ↔ Gives (F.typevarDealloc W x) s y
  typevarRepr : ∀ {O E S : Type} (W : World O E S) x s y, ReprAt W (W.tv x s).name (W.tv x s).co (W.tv x s).contra (W.tv x s).infer s y ↔ Gives (F.typevarRepr W x) s y
  typevarBound : ∀ {O E S : Type} (W : World O E S) x s y, LazyAt W (W.tv x s).bound (W.tv x s).evBound (fun v s => W.putTv x { W.tv x s with bound := v } s) s y (y = (.ok W.none, s)) (fun r s => y = (.ok r, s)) ↔ Gives (F.typevarBound W x) s y
  typevarDefault : ∀ {O E S : Type} (W : World O E S) x s y, LazyAt W (W.tv x s).dflt (W.tv x s).evDflt (fun v s => W.putTv x { W.tv x s with dflt := v } s) s y (y = (.ok W.noDefault, s)) (fun r s => y = (.ok r, s)) ↔ Gives (F.typevarDefault W x) s y
  typevarConstraints : ∀ {O E S : Type} (W : World O E S) x s y, LazyAt W (W.tv x s).cons (W.tv x s).evCons (fun v s => W.putTv x { W.tv x s with cons := v } s) s y (Made (W.newTuple [] s) (fun r s => y = (.ok r, s))) (fun r s => y = (.ok r, s)) ↔ Gives (F.typevarConstraints W x) s y
  typevarEvBound : ∀ {O E S : Type} (W : World O E S) x s y, EvaluatorAt W (W.tv x s).evBound (W.tv x s).bound s y ↔ Gives (F.typevarEvBound W x) s y
  typevarEvConstraints : ∀ {O E S : Type} (W : World O E S) x s y, EvaluatorAt W (W.tv x s).evCons (W.tv x s).cons s y ↔ Gives (F.typevarEvConstraints W x) s y
  typevarEvDefault : ∀ {O E S : Type} (W : World O E S) x s y, EvaluatorAt W (W.tv x s).evDflt (W.tv x s).dflt s y ↔ Gives (F.typevarEvDefault W x) s y
  /-- A failure to set `__module__` comes out, and the object is given up. -/
  typevarAlloc : ∀ {O E S : Type} (W : World O E S) name b eb c ec d co contra infer m s y, AllocAt W (W.newTv ⟨name, b, eb, c, ec, d, none, co, contra, infer⟩ s) m y ↔ Gives (F.typevarAlloc W name b eb c ec d co contra infer m) s y
  typevarNewImpl : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) name l b d co contra infer s y, NewTvAt W name l b d co contra infer s y ↔ Gives (F.typevarNewImpl W name l b d co contra infer) s y
  /-- The short call: no bound is None, no default is NoDefault, and a flag that is left out is False. The flags are asked for their truth in the order covariant, contravariant, infer_variance, all of them before anything is checked but the name. -/
  typevarNew : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) name l b d co contra infer s y, NameAt W "typevar" name s y (FlagAt W co s y fun co s => FlagAt W contra s y fun contra s => FlagAt W infer s y fun infer s =>
    ∀ b' d', (b = none → b' = W.none) → (∀ v, b = some v → b' = v) → (d = none → d' = W.noDefault) → (∀ v, d = some v → d' = v) → NewTvAt W name l b' d' co contra infer s y) ↔ Gives (F.typevarNew W name l b d co contra infer) s y
  typevarSubst : ∀ {O E S : Type} (W : World O E S) x a s y, TypingAt W "_typevar_subst" [x, a] s y (fun r s => y = (.ok r, s)) ↔ Gives (F.typevarSubst W x a) s y
  typevarPrepare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x al args s y, Ask (W.getAttrString al "__parameters__" s) y (fun ps s => Ask (W.seqIndex ps x s) y fun i s => Ask (W.seqLen args s) y fun n s => (i < n → y = (.ok args, s)) ∧ (n < i → FewAt W al n i s y) ∧
    (i = n → LazyAt W (W.tv x s).dflt (W.tv x s).evDflt (fun v s => W.putTv x { W.tv x s with dflt := v } s) s y (FewAt W al n i s y) fun d s =>
      (d = W.noDefault → FewAt W al n i s y) ∧ (d ≠ W.noDefault → Made (W.newTuple [d] s) fun t s => Ask (W.concat args t s) y (fun r s => y = (.ok r, s))))) ↔ Gives (F.typevarPrepare W x al args) s y
  typevarReduce : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (W.tv x s).name, s) ↔ Gives (F.typevarReduce W x) s y
  /-- The default is not computed. -/
  typevarHasDefault : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, (((W.tv x s).evDflt = none ∧ ((W.tv x s).dflt = none ∨ (W.tv x s).dflt = some W.noDefault) → y = (.ok (W.ofBool false), s)) ∧ (¬((W.tv x s).evDflt = none ∧ ((W.tv x s).dflt = none ∨ (W.tv x s).dflt = some W.noDefault)) → y = (.ok (W.ofBool true), s))) ↔ Gives (F.typevarHasDefault W x) s y
  typevarMro : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Cannot subclass an instance of TypeVar"), s) ↔ Gives (F.typevarMro W x a) s y
  attrDealloc : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (), W.free x (W.clearWeak x (W.drop (W.origin x s) s))) ↔ Gives (F.attrDealloc W x) s y
  /-- The answer of the comparison is given on as it is. -/
  attrCompare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b c s y, ((W.typeOf a s = W.typeOf b s ∧ (c = .eq ∨ c = .ne) → Ask (W.richCompare (W.origin a s) (W.origin b s) c s) y (fun r s => y = (.ok r, s))) ∧ (¬(W.typeOf a s = W.typeOf b s ∧ (c = .eq ∨ c = .ne)) → y = (.ok W.notImpl, s))) ↔ Gives (F.attrCompare W a b c) s y
  attrNew : ∀ {O E S : Type} (W : World O E S) tp o s y, Made (W.newAttr tp o s) (fun r s => y = (.ok r, s)) ↔ Gives (F.attrNew W tp o) s y
  /-- The name of a ParamSpec, without the sign of its variance; the repr of anything else. -/
  argsRepr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, ((W.typeOf (W.origin x s) s = W.paramspecType → Made (W.str (W.text (W.ps (W.origin x s) s).name s ++ ".args") s) (fun r s => y = (.ok r, s))) ∧ (W.typeOf (W.origin x s) s ≠ W.paramspecType → Ask (W.repr (W.origin x s) s) y fun r s => Made (W.str (r ++ ".args") s) (fun r s => y = (.ok r, s)))) ↔ Gives (F.argsRepr W x) s y
  argsNew : ∀ {O E S : Type} (W : World O E S) tp o s y, Made (W.newAttr tp o s) (fun r s => y = (.ok r, s)) ↔ Gives (F.argsNew W tp o) s y
  argsMro : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Cannot subclass an instance of ParamSpecArgs"), s) ↔ Gives (F.argsMro W x a) s y
  /-- The name of a ParamSpec, without the sign of its variance; the repr of anything else. -/
  kwargsRepr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, ((W.typeOf (W.origin x s) s = W.paramspecType → Made (W.str (W.text (W.ps (W.origin x s) s).name s ++ ".kwargs") s) (fun r s => y = (.ok r, s))) ∧ (W.typeOf (W.origin x s) s ≠ W.paramspecType → Ask (W.repr (W.origin x s) s) y fun r s => Made (W.str (r ++ ".kwargs") s) (fun r s => y = (.ok r, s)))) ↔ Gives (F.kwargsRepr W x) s y
  kwargsNew : ∀ {O E S : Type} (W : World O E S) tp o s y, Made (W.newAttr tp o s) (fun r s => y = (.ok r, s)) ↔ Gives (F.kwargsNew W tp o) s y
  kwargsMro : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Cannot subclass an instance of ParamSpecKwargs"), s) ↔ Gives (F.kwargsMro W x a) s y
  paramspecDealloc : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (), W.free x (W.clearWeak x (W.clearDict x (giveBack W ([(W.ps x s).name] ++ (W.ps x s).bound.toList ++ (W.ps x s).dflt.toList ++ (W.ps x s).evDflt.toList) s)))) ↔ Gives (F.paramspecDealloc W x) s y
  paramspecRepr : ∀ {O E S : Type} (W : World O E S) x s y, ReprAt W (W.ps x s).name (W.ps x s).co (W.ps x s).contra (W.ps x s).infer s y ↔ Gives (F.paramspecRepr W x) s y
  /-- A new object at each call -/
  paramspecArgs : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.newAttr W.argsType x s) (fun r s => y = (.ok r, s)) ↔ Gives (F.paramspecArgs W x) s y
  paramspecKwargs : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.newAttr W.kwargsType x s) (fun r s => y = (.ok r, s)) ↔ Gives (F.paramspecKwargs W x) s y
  paramspecDefault : ∀ {O E S : Type} (W : World O E S) x s y, LazyAt W (W.ps x s).dflt (W.ps x s).evDflt (fun v s => W.putPs x { W.ps x s with dflt := v } s) s y (y = (.ok W.noDefault, s)) (fun r s => y = (.ok r, s)) ↔ Gives (F.paramspecDefault W x) s y
  paramspecEvDefault : ∀ {O E S : Type} (W : World O E S) x s y, EvaluatorAt W (W.ps x s).evDflt (W.ps x s).dflt s y ↔ Gives (F.paramspecEvDefault W x) s y
  paramspecAlloc : ∀ {O E S : Type} (W : World O E S) name b d co contra infer m s y, AllocAt W (W.newPs W.paramspecType ⟨name, b, d, none, co, contra, infer⟩ s) m y ↔ Gives (F.paramspecAlloc W name b d co contra infer m) s y
  /-- The bound is not checked, and None stays None. -/
  paramspecNewImpl : ∀ {O E S : Type} (W : World O E S) name b d co contra infer s y, NewPsAt W W.paramspecType name b d co contra infer s y ↔ Gives (F.paramspecNewImpl W name b d co contra infer) s y
  paramspecNew : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) name b d co contra infer s y, NameAt W "paramspec" name s y (FlagAt W co s y fun co s => FlagAt W contra s y fun contra s => FlagAt W infer s y fun infer s =>
    ∀ b' d', (b = none → b' = W.none) → (∀ v, b = some v → b' = v) → (d = none → d' = W.noDefault) → (∀ v, d = some v → d' = v) → NewPsAt W W.paramspecType name b' d' co contra infer s y) ↔ Gives (F.paramspecNew W name b d co contra infer) s y
  paramspecSubst : ∀ {O E S : Type} (W : World O E S) x a s y, TypingAt W "_paramspec_subst" [x, a] s y (fun r s => y = (.ok r, s)) ↔ Gives (F.paramspecSubst W x a) s y
  paramspecPrepare : ∀ {O E S : Type} (W : World O E S) x al a s y, TypingAt W "_paramspec_prepare_subst" [x, al, a] s y (fun r s => y = (.ok r, s)) ↔ Gives (F.paramspecPrepare W x al a) s y
  paramspecReduce : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (W.ps x s).name, s) ↔ Gives (F.paramspecReduce W x) s y
  /-- The default is not computed. -/
  paramspecHasDefault : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, (((W.ps x s).evDflt = none ∧ ((W.ps x s).dflt = none ∨ (W.ps x s).dflt = some W.noDefault) → y = (.ok (W.ofBool false), s)) ∧ (¬((W.ps x s).evDflt = none ∧ ((W.ps x s).dflt = none ∨ (W.ps x s).dflt = some W.noDefault)) → y = (.ok (W.ofBool true), s))) ↔ Gives (F.paramspecHasDefault W x) s y
  paramspecMro : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Cannot subclass an instance of ParamSpec"), s) ↔ Gives (F.paramspecMro W x a) s y
  tvtDealloc : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (), W.free x (W.clearWeak x (W.clearDict x (giveBack W ([(W.ps x s).name] ++ (W.ps x s).bound.toList ++ (W.ps x s).dflt.toList ++ (W.ps x s).evDflt.toList) s)))) ↔ Gives (F.tvtDealloc W x) s y
  tvtRepr : ∀ {O E S : Type} (W : World O E S) x s y, ReprAt W (W.ps x s).name (W.ps x s).co (W.ps x s).contra (W.ps x s).infer s y ↔ Gives (F.tvtRepr W x) s y
  tvtAlloc : ∀ {O E S : Type} (W : World O E S) name b d co contra infer m s y, AllocAt W (W.newPs W.tvtType ⟨name, b, d, none, co, contra, infer⟩ s) m y ↔ Gives (F.tvtAlloc W name b d co contra infer m) s y
  tvtImpl : ∀ {O E S : Type} (W : World O E S) name b co contra infer d s y, NewPsAt W W.tvtType name b d co contra infer s y ↔ Gives (F.tvtImpl W name b co contra infer d) s y
  tvtNew : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) name b co contra infer d s y, NameAt W "typevartuple" name s y (FlagAt W co s y fun co s => FlagAt W contra s y fun contra s => FlagAt W infer s y fun infer s =>
    ∀ b' d', (b = none → b' = W.none) → (∀ v, b = some v → b' = v) → (d = none → d' = W.noDefault) → (∀ v, d = some v → d' = v) → NewPsAt W W.tvtType name b' d' co contra infer s y) ↔ Gives (F.tvtNew W name b co contra infer d) s y
  tvtSubst : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Substitution of bare TypeVarTuple is not supported"), s) ↔ Gives (F.tvtSubst W x a) s y
  tvtPrepare : ∀ {O E S : Type} (W : World O E S) x al a s y, TypingAt W "_typevartuple_prepare_subst" [x, al, a] s y (fun r s => y = (.ok r, s)) ↔ Gives (F.tvtPrepare W x al a) s y
  tvtReduce : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (W.ps x s).name, s) ↔ Gives (F.tvtReduce W x) s y
  /-- The default is not computed. -/
  tvtHasDefault : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, (((W.ps x s).evDflt = none ∧ ((W.ps x s).dflt = none ∨ (W.ps x s).dflt = some W.noDefault) → y = (.ok (W.ofBool false), s)) ∧ (¬((W.ps x s).evDflt = none ∧ ((W.ps x s).dflt = none ∨ (W.ps x s).dflt = some W.noDefault)) → y = (.ok (W.ofBool true), s))) ↔ Gives (F.tvtHasDefault W x) s y
  tvtMro : ∀ {O E S : Type} (W : World O E S) x a s y, y = (.error (.new "TypeError" "Cannot subclass an instance of TypeVarTuple"), s) ↔ Gives (F.tvtMro W x a) s y
  tvtDefault : ∀ {O E S : Type} (W : World O E S) x s y, LazyAt W (W.ps x s).dflt (W.ps x s).evDflt (fun v s => W.putPs x { W.ps x s with dflt := v } s) s y (y = (.ok W.noDefault, s)) (fun r s => y = (.ok r, s)) ↔ Gives (F.tvtDefault W x) s y
  tvtEvDefault : ∀ {O E S : Type} (W : World O E S) x s y, EvaluatorAt W (W.ps x s).evDflt (W.ps x s).dflt s y ↔ Gives (F.tvtEvDefault W x) s y
  /-- No module is set. -/
  makeTypevar : ∀ {O E S : Type} (W : World O E S) name eb ec s y, Made (W.newTv ⟨name, none, eb, none, ec, none, none, false, false, true⟩ s) (fun r s => y = (.ok r, s)) ↔ Gives (F.makeTypevar W name eb ec) s y
  makeParamspec : ∀ {O E S : Type} (W : World O E S) name s y, Made (W.newPs W.paramspecType ⟨name, none, none, none, false, false, true⟩ s) (fun r s => y = (.ok r, s)) ↔ Gives (F.makeParamspec W name) s y
  makeTvt : ∀ {O E S : Type} (W : World O E S) name s y, Made (W.newPs W.tvtType ⟨name, none, none, none, false, false, true⟩ s) (fun r s => y = (.ok r, s)) ↔ Gives (F.makeTvt W name) s y
  paramDefault : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, KindAt W x s W.typevarType (LazyAt W (W.tv x s).dflt (W.tv x s).evDflt (fun v s => W.putTv x { W.tv x s with dflt := v } s) s y (y = (.ok W.noDefault, s)) (fun r s => y = (.ok r, s)))
    (LazyAt W (W.ps x s).dflt (W.ps x s).evDflt (fun v s => W.putPs x { W.ps x s with dflt := v } s) s y (y = (.ok W.noDefault, s)) (fun r s => y = (.ok r, s))) (Ask (W.repr x s) y fun r s => y = (.error (.new "TypeError" ("Expected a type param, got " ++ r)), s)) ↔ Gives (F.paramDefault W x) s y
  /-- The object itself is the answer; a default that is known already stays. -/
  setDefault : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x e s y, KindAt W x s W.typevarType (y = (.ok x, W.putTv x { W.tv x s with evDflt := some e } s)) (y = (.ok x, W.putPs x { W.ps x s with evDflt := some e } s)) (Ask (W.repr x s) y fun r s => y = (.error (.new "TypeError" ("Expected a type param, got " ++ r)), s)) ↔ Gives (F.setDefault W x e) s y
  caller : ∀ {O E S : Type} (W : World O E S) s, CallerAt W s fun m => F.caller W s = m
end PyLean.CoreLibs.Tva
