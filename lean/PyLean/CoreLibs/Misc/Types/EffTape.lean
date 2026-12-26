import PyLean.CoreLibs.Misc.Types.EffLaws
import PyLean.CoreLibs.Functools.EffTape

/-!
A concrete world for the bodies of `Eff.lean`, in the manner of CoreLibs/Functools/EffTape.lean: every operation on a
scripted object writes a line to a log and takes its outcome from a tape. The misc area of difftest/corelibs_diff.py runs
the CPython functions on objects with the same scripts and compares the outcome and the log.

Labels: `o0` to `o5` are scripted objects (`o1` is not callable, `o5` is an iterator), `type:Tn` the class of `on`, whose
metaclass has a scripted `__subclasscheck__` and which has a scripted constructor and `__prepare__`; `fn:n`, `code:n`,
`gen:n` a real function, code object and generator with the flags `n`; `coro` a real coroutine; `abcgen` and `abcboth`
instances of subclasses of `Generator` and of both ABCs; `ntuple:` a tuple that the body made, which is another
object than a `tuple:` of the same items (the log does not tell them apart); `kbad` a mapping with a scripted `keys`.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff.TTape

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.CoreLibs.Functools.Eff.Tape

/-- `repr` of a `str` without characters that are not printable, other than `\n`. -/
def reprStr (s : String) : String :=
  let l := s.toList
  let q := if '\'' ∈ l ∧ '"' ∉ l then '"' else '\''
  let esc (c : Char) : List Char := if c = q ∨ c = '\\' then ['\\', c] else if c = '\n' then ['\\', 'n'] else [c]
  String.ofList (q :: (l.map esc).flatten ++ [q])

/-- The names of the scripted classes. -/
def className (s : String) : String :=
  if s = "type:T2" then "it's" else if s = "type:T3" then "a\"'\\\n" else if s = "type:T4" then "q\"" else after s "type:"

def isClass (s : String) : Bool := startsWith s "type:" || startsWith s "glob:"

def noteCall (f : String) (args : List Ref) (kw : List (String × Ref)) : EM TS Unit :=
  note ("call " ++ f ++ "(" ++ ",".intercalate (args.map lab) ++ ";" ++ ",".intercalate (kw.map (fun p => p.1 ++ "=" ++ lab p.2)) ++ ")")

/-- The parts of a label `kind:rest`. -/
def getT (o a : String) : EM TS String :=
  if startsWith o "type:" ∧ a = "__name__" then pure ("str:" ++ className o)
  else if startsWith o "type:" ∧ a = "__prepare__" then pure ("prep:" ++ after o "type:")
  else if startsWith o "glob:" ∧ a = "__name__" then pure ("str:" ++ after o "glob:")
  else if startsWith o "glob:" ∧ a = "__prepare__" then pure "prep:type"
  else if startsWith o "glob:" ∧ a = "__dict__" then pure "mp:"
  else if startsWith o "glob:" ∧ a = "__bases__" then pure "tuple:glob:object"
  else if o = "mp:" ∧ a = "get" then pure "mpget:"
  else if startsWith o "str:" ∧ a = "replace" then pure ("srep:" ++ after o "str:")
  else if o = "None" ∧ a = "__class__" then pure "glob:NoneType"
  else if o = "None" ∧ a = "__doc__" then pure "str:The type of the None singleton."
  else if startsWith o "fn:" then pure (if a = "__class__" then "glob:FunctionType" else if a = "__code__" then "code:" ++ after o "fn:" else "str:x")
  else if startsWith o "code:" ∧ a = "__class__" then pure "glob:CodeType"
  else if startsWith o "code:" ∧ a = "co_flags" then pure ("int:" ++ after o "code:")
  else if startsWith o "code:" ∧ a = "replace" then pure ("rep:" ++ after o "code:")
  else if startsWith o "gen:" ∧ a = "__class__" then pure "glob:GeneratorType"
  else if startsWith o "gen:" ∧ a = "gi_code" then pure ("code:" ++ after o "gen:")
  else if startsWith o "gen:" then pure "str:g"
  else if o = "coro" ∧ a = "__class__" then pure "glob:CoroutineType"
  else if (o = "abcgen" ∨ o = "abcboth") ∧ a = "__class__" then pure "glob:X"
  else if startsWith o "int:" ∧ a = "__class__" then pure "glob:int"
  else raise (.named "AttributeError" "~")

def getattrT (o : Ref) (a : String) : EM TS Ref :=
  let l := lab o
  if isObj l ∨ startsWith l "new:" then getA l a else objs (getT l a)

def callT (f : Ref) (args : List Ref) (kw : List (String × Ref)) : EM TS Ref :=
  let l := lab f
  if startsWith l "type:" then do noteCall l args kw; objs (pick ["call:type", "call"])
  else if l = "prep:type" then pure (label "dict:")
  else if startsWith l "prep:" then do noteCall l args kw; objs (pick ["prep"])
  else if l = "glob:type" then
    match args with
    | [_, bases, _] =>
      if ¬ (startsWith (lab bases) "tuple:" ∨ startsWith (lab bases) "ntuple:") then
        raise (.typeError ("type.__new__() argument 2 must be tuple, not " ++ className ("type:T" ++ after (lab bases) "o")))
      else if ¬ kw.isEmpty then raise (.typeError "N.__init_subclass__() takes no keyword arguments")
      else pure (label "new:class")
    | _ => unscripted "type"
  else if startsWith l "srep:" then pure (label ("str:" ++ String.ofList (genToCoro (after l "srep:").toList)))
  else if l = "mpget:" then pure (args.getD 1 0)
  else if startsWith l "rep:" then pure (label ("code:" ++ after (lab ((kw.lookup "co_flags").getD 0)) "int:"))
  else callA l args kw

/-- `check_class(x, msg)` of Objects/abstract.c. -/
def checkClass (x : String) (msg : String) : EM TS Unit :=
  if isObj x then do
    note ("get " ++ x ++ " __bases__")
    let _ ← tryE (pick ["__bases__", "get"]) (fun e => e.className = "AttributeError") (pure "")
    raise (.typeError msg)
  else pure ()

def subclassT (a b : Ref) : EM TS Bool :=
  let a := lab a
  let b := lab b
  if startsWith b "type:" then do
    note ("sub " ++ b ++ " " ++ a)
    pure (decide ((← pick ["sub"]) = "True"))
  else do
    checkClass a "issubclass() arg 1 must be a class"
    checkClass b "issubclass() arg 2 must be a class, a tuple of classes, or a union"
    pure (decide (a = b ∨ b = "glob:object"))

def isAbcT (o : Ref) (c : Abc) : EM TS Bool :=
  let l := lab o
  if isObj l then do
    note ("abc " ++ (if c = .generator then "Generator " else "Coroutine ") ++ l)
    pure (decide ((← pick ["abc"]) = "True"))
  else pure (match c with
    | .generator => startsWith l "gen:" || l = "abcgen" || l = "abcboth"
    | .coroutine => l = "coro" || l = "abcboth")

def tupleT (o : Ref) : Option (List Ref) :=
  let l := lab o
  if startsWith l "tuple:" then some ((items l).map ofLab)
  else if startsWith l "ntuple:" then some ((splitOn ',' (after l "ntuple:")).map ofLab) else none

def listT (o : Ref) : EM TS (List Ref) :=
  match tupleT o with
  | some l => pure l
  | none =>
    let l := lab o
    if isObj l then do
      let it ← iterA l
      if l ≠ "o5" then
        note ("len " ++ l)
        let _ ← tryE (pick ["len"]) (fun e => e.className = "TypeError") (pure "")
      let xs ← drain it 100
      pure (xs.map ofLab)
    else raise (.typeError "~not iterable")

def sliceT (o : Ref) : EM TS (List Ref) :=
  match tupleT o with
  | some l => pure l
  | none =>
    if isObj (lab o) then do
      let it ← iterA (lab o)
      let it ← iterA it
      let xs ← drain it 100
      pure (xs.map ofLab)
    else unscripted "slice"

def dictT (o : Ref) : EM TS (List (String × Ref)) := do
  let l := lab o
  let d ← if l = "kbad" then do note "dict kbad"; pick ["dict"] else pure l
  pure ((dictItems d).map fun p => (p.1, ofLab p.2))

def binopT (op : String) (a b : Ref) : EM TS Ref :=
  if a % 2 = 0 ∧ b % 2 = 0 then
    pure (ofInt (if op = "&" then ((toInt a).toNat &&& (toInt b).toNat : Nat) else ((toInt a).toNat ||| (toInt b).toNat : Nat)))
  else if isObj (lab a) then do
    note ("binop " ++ op ++ " " ++ lab a ++ " " ++ lab b)
    objs (pick ["binop"])
  else raise (.typeError "~unsupported operand")

def truthT (o : Ref) : EM TS Bool :=
  if o % 2 = 0 then pure (decide (toInt o ≠ 0))
  else if o = label "None" ∨ o = label "False" ∨ o = label "tuple:" ∨ o = label "ntuple:" ∨ o = label "str:" then pure false
  else if isObj (lab o) then do
    note ("bool " ++ lab o)
    pure (decide ((← pick ["truth"]) = "True"))
  else pure true

def isinstT (o : Ref) (k : Kind) : EM TS Bool :=
  match tupleT o with
  | some _ => pure (decide (k = .tuple))
  | none =>
    let l := lab o
    if isObj l then do
      note ("get " ++ l ++ " __class__")
      let c ← tryE (pick ["__class__"]) (fun e => e.className = "AttributeError") (pure "")
      pure (decide ((k = .cls ∧ c = "glob:type") ∨ (k = .tuple ∧ c = "glob:tuple")))
    else pure (decide (k = .cls) && isClass l)

def itemT (o k : Ref) : EM TS Ref :=
  match tupleT o with
  | some (x :: _) => pure x
  | _ => Tape.tape.item o k

def lenT (o : Ref) : EM TS Int :=
  match tupleT o with
  | some l => pure l.length
  | none => Tape.tape.len o

def typeT (o : Ref) (_ : TS) : Ref :=
  let l := lab o
  if isObj l then label ("type:T" ++ after l "o")
  else if isClass l then label "glob:type"
  else if startsWith l "int:" then label "glob:int"
  else if startsWith l "str:" then label "glob:str"
  else if l = "None" then label "glob:NoneType" else label "glob:X"

theorem toInt_nat (n : Nat) : toInt (ofInt n) = n := by
  show (if 4 * n % 4 = 0 then Int.ofNat (4 * n / 4) else Int.negSucc (4 * n / 4)) = _
  rw [ite_eq_left (by omega), Nat.mul_div_cancel_left n (by decide)]; rfl

theorem even_nat (n : Nat) : ofInt (n : Int) % 2 = 0 := by show 4 * n % 2 = 0; omega

def tape : TWorld TS where
  toEWorld := { Tape.tape with
    getattr := getattrT
    setattr := fun o a v =>
      if startsWith (lab o) "fn:" then note ("set " ++ lab o ++ " " ++ a ++ " " ++ lab v) else Tape.tape.setattr o a v
    call := callT
    isinst := isinstT
    truth := truthT
    item := itemT
    len := lenT
    binop := binopT
    typeOf := typeT
    new := fun m s => match m with
      | .tuple l => (label ("ntuple:" ++ ",".intercalate (l.map lab)), s)
      | m => Tape.tape.new m s
    setitem := fun o k v => if isObj (lab o) then Tape.tape.setitem o k v else pure ()
    callable := fun o _ => (isObj (lab o) && lab o != "o1") || startsWith (lab o) "fn:" || isClass (lab o)
    repr := fun o => if startsWith (lab o) "str:" then pure (reprStr (after (lab o) "str:")) else Tape.tape.repr o }
  subclass := subclassT
  isAbc := isAbcT
  listOf := listT
  sliceItems := sliceT
  dictOf := dictT
  newWrapped _ s := (label "new:wrapped", s)
  isTypeC o _ := isClass (lab o)
  isTupleC o _ := (tupleT o).isSome
  tupleItems := tupleT
  listOf_tuple o l s h := by simp only [listT, h]; rfl
  sliceItems_tuple o l s h := by simp only [sliceT, h]; rfl
  len_tuple o l s h := by simp only [lenT, h]; rfl
  isinst_tuple o l s h := by simp only [isinstT, h]; rfl
  truth_none s := by
    have h1 : label "None" % 2 ≠ 0 := by decide +kernel
    show truthT (label "None") s = _
    simp only [truthT, h1, ite_false, true_or, ite_true]; rfl
  truth_bool b s := by
    cases b
    · have h1 : label "False" % 2 ≠ 0 := by decide +kernel
      show truthT (label "False") s = _
      simp only [truthT, h1, ite_false, true_or, or_true, ite_true]; rfl
    · have h1 : label "True" % 2 ≠ 0 := by decide +kernel
      have h2 : ¬ (label "True" = label "None" ∨ label "True" = label "False" ∨ label "True" = label "tuple:" ∨
        label "True" = label "ntuple:" ∨ label "True" = label "str:") := by decide +kernel
      have h3 : isObj (lab (label "True")) = false := by decide +kernel
      show truthT (label "True") s = _
      simp only [truthT, h1, h2, h3, ite_false, Bool.false_eq_true]; rfl
  truth_int n s := by
    show truthT (ofInt n) s = _
    simp only [truthT, even_nat, ite_true, toInt_nat, pure_run]
    congr 3
    simp
  and_int a b s := by
    show binopT "&" (ofInt a) (ofInt b) s = _
    simp only [binopT, even_nat, and_self, ite_true, toInt_nat, pure_run, Int.toNat_natCast]; rfl
  or_int a b s := by
    show binopT "|" (ofInt a) (ofInt b) s = _
    simp only [binopT, even_nat, and_self, ite_true, toInt_nat, pure_run, Int.toNat_natCast]; rfl

/-! ### `resolve_bases` is not `update_bases` -/

/-- The difference: a base whose `__class__` says `type`. `isinstance(base, type)` believes it, `PyType_Check` does not
ask. So `resolve_bases` keeps the base, and the class statement calls its `__mro_entries__`. -/
def liar : TS := ⟨[("__class__", ["glob:type"]), ("get", ["o3"]), ("call", ["tuple:glob:int"])], [], []⟩

theorem resolveBasesTwin_refuted : ¬ResolveBasesTwin := by
  intro h
  have := h TS tape 5 (label "tuple:o2") [ofLab "o2"] liar (by decide +kernel) (by decide)
  exact absurd (congrArg (·.1) this) (by decide +kernel)

end PyLean.CoreLibs.Misc.Types.Eff.TTape
