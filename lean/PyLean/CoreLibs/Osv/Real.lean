import PyLean.CoreLibs.Osv.Deep

/-! The world of the difftest: None, bools, ints, str and bytes and subclasses of them, lists, tuples, and objects whose special methods log the call and give what the case says -/

namespace PyLean.CoreLibs.Osv.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Osv
open PyLean.CoreLibs.Cll (cut)

/-- `s` a str, `ss` an instance of a subclass, `by_` and `bs` the same for bytes, `e` the empty tuple, `l` and `t` a list and a tuple of the state, `o` an object of the case, `f` a new instance of the class of one, `m` a bound method of one, `mb` the bound `__bytes__` of a `bs`, `td` the dict of the thread -/
inductive V | none | b (v : Bool) | ell | ni | i (n : Int) | s (l : List Nat) | ss (l : List Nat) | by_ (l : List Nat) | bs (l : List Nat) | e | l (n : Nat) | t (n : Nat) | o (n : Nat) | f (n k : Nat) | m (n : Nat) (name : String) | mb (l : List Nat) | td
  deriving DecidableEq, Inhabited
structure X where
  cls : String
  msg : String
  deriving DecidableEq
inductive Act | exc (c : String) | val (v : V)
  deriving Inhabited
structure Ob where
  cls : String := "C"
  mod : String := "m"
  repr : Act := .val (.s [])
  str : Act := .val (.s [])
  bytes : Option Act := .none
  /-- none is `__hash__ = None` -/
  hash : Option Act := .none
  bool : Act := .val (.b true)
  ne : Act := .val (.b true)
  dir : Act := .val .e
  qual : Act := .exc "AttributeError"
  modu : Act := .exc "AttributeError"
  abs : Act := .exc "AttributeError"
  call : Bool := false
  /-- `__del__`: none, or whether it keeps the object -/
  del : Option Bool := .none
  gc : Bool := true
  deriving Inhabited
structure St where
  seqs : Array (List V) := #[]
  guard : Option V := .none
  fin : List V := []
  saved : List V := []
  exc : Option X := .none
  /-- what was written to file 1 and to stderr; the files with an error -/
  out : List Nat := []
  err : List Nat := []
  bad : List Nat := []
  locals : V := .none
  frame : Bool := true
  /-- counts of references that are not the usual 7, and what the garbage collector tracks -/
  refs : List (V × Int) := []
  gcs : List V := []
  log : Array String := #[]
abbrev M (α : Type) := St → Except X α × St
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def raise {α} (c m : String) : M α := fun s => (.error ⟨c, m⟩, s)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def say (t : String) : M Unit := fun s => (.ok (), { s with log := s.log.push t })
def act (a : Act) (w : String) : M V := match a with | .exc c => raise c w | .val v => ret v
def text (l : List Nat) : String := String.ofList (l.map Char.ofNat)
def itemsOf (v : V) (s : St) : List V := match v with | .l n => s.seqs.getD n [] | .t n => s.seqs.getD n [] | _ => []
def newSeq (c : Nat → V) (l : List V) (s : St) : V × St := (c s.seqs.size, { s with seqs := s.seqs.push l })

section
variable (C : Array Ob)
def ob (n : Nat) : Ob := C.getD n {}
def tpName : V → String
  | .none => "NoneType" | .b _ => "bool" | .ell => "ellipsis" | .ni => "NotImplementedType" | .i _ => "int" | .s _ => "str" | .ss _ => "SS" | .by_ _ => "bytes" | .bs _ => "BS" | .e => "tuple" | .l _ => "list" | .t _ => "tuple" | .o n => (ob C n).cls | .f n _ => (ob C n).cls | .m _ _ => "method" | .mb _ => "builtin_function_or_method" | .td => "dict"
def fullName (v : V) : String := match v with
  | .o n => if (ob C n).mod = "builtins" ∨ (ob C n).mod = "__main__" then (ob C n).cls else (ob C n).mod ++ "." ++ (ob C n).cls
  | v => tpName C v
def call (n : Nat) (name : String) (a : Act) : M V := thn (say s!"{name} o{n}") fun _ => act a name
/-- The answer of `__repr__` or `__str__` has to be a str. -/
def textual (v : V) (name : String) (r : V) : M V := match r with | .s _ => ret r | .ss _ => ret r | _ => raise "TypeError" s!"{fullName C v}.{name}() must return a str, not {fullName C r}"
def quote (l : List Nat) : List Nat := [39] ++ l.flatMap (fun c => if (55296 ≤ c ∧ c < 57344) ∨ c = 128 ∨ c = 65535 then escape_ c else [c]) ++ [39]
def reprOf : Option V → M V
  | .none => ret (.s (codes "<NULL>"))
  | some v => match v with
    | .none => ret (.s (codes "None")) | .b v => ret (.s (codes (if v then "True" else "False"))) | .ell => ret (.s (codes "Ellipsis")) | .ni => ret (.s (codes "NotImplemented")) | .i n => ret (.s (codes (toString n)))
    | .s l => ret (.s (quote l)) | .ss l => ret (.s (quote l)) | .by_ l => ret (.s (98 :: quote l)) | .bs l => ret (.s (98 :: quote l)) | .e => ret (.s (codes "()"))
    | .o n => thn (call n "__repr__" (ob C n).repr) (textual C v "__repr__")
    | _ => ret (.s (codes "?"))
def strOf (x : Option V) : M V := match x with
  | some (.s l) => ret (.s l)
  | some (.ss l) => ret (.s l)
  | some (.o n) => thn (call n "__str__" (ob C n).str) (textual C (.o n) "__str__")
  | x => reprOf C x
def truth : V → M Bool
  | .none => ret false | .b v => ret v | .i n => ret (decide (n ≠ 0)) | .s l => ret (!l.isEmpty) | .ss l => ret (!l.isEmpty) | .by_ l => ret (!l.isEmpty) | .bs l => ret (!l.isEmpty) | .e => ret false
  | .l n => fun s => (.ok (!(itemsOf (.l n) s).isEmpty), s) | .t n => fun s => (.ok (!(itemsOf (.t n) s).isEmpty), s)
  | .ni => raise "TypeError" "NotImplemented should not be used in a boolean context"
  | .o n => thn (call n "__bool__" (ob C n).bool) fun r => match r with | .b v => ret v | r => raise "TypeError" s!"{fullName C (.o n)}.__bool__() must return a bool, not {fullName C r}"
  | _ => ret true
def hashSlot (v : V) (_ : St) : Option (M Int) := match v with
  | .none => some (ret 0xFCA86420) | .b v => some (ret (if v then 1 else 0)) | .i n => some (ret (if n = -1 then -2 else n)) | .l _ => some (raise "TypeError" "unhashable type: 'list'")
  | .o n => some (match (ob C n).hash with
    | .none => raise "TypeError" s!"unhashable type: '{cut 200 (ob C n).cls}'"
    | some a => thn (call n "__hash__" a) fun r => match r with | .i n => ret (if n = -1 then -2 else n) | .b v => ret (if v then 1 else 0) | _ => raise "TypeError" "__hash__ method should return an integer")
  | _ => some (ret 0)
def special (v : V) (name : String) : M (Option V) := ret (match v, name with
  | .o n, "__bytes__" => (ob C n).bytes.map fun _ => .m n name
  | .bs l, "__bytes__" => some (.mb l)
  | .o n, "__dir__" => some (.m n name)
  | _, _ => .none)
def callNoArgs : V → M V
  | .m n "__bytes__" => call n "__bytes__" ((ob C n).bytes.getD default)
  | .m n name => call n name (ob C n).dir
  | .mb l => ret (.by_ l)
  | _ => raise "?" "call"
def byteList : List V → List Nat → M V
  | [], r => ret (.by_ r.reverse)
  | .i n :: l, r => if 0 ≤ n ∧ n < 256 then byteList l (n.toNat :: r) else raise "ValueError" "bytes must be in range(0, 256)"
  | .b v :: l, r => byteList l ((if v then 1 else 0) :: r)
  | v :: _, _ => raise "TypeError" s!"'{cut 200 (tpName C v)}' object cannot be interpreted as an integer"
def fromObject (v : V) : M V := match v with
  | .by_ l => ret (.by_ l) | .bs l => ret (.by_ l) | .e => ret (.by_ [])
  | .l _ => fun s => byteList C (itemsOf v s) [] s
  | .t _ => fun s => byteList C (itemsOf v s) [] s
  | v => raise "TypeError" s!"cannot convert '{cut 200 (tpName C v)}' object to bytes"
def optAttr (v : V) (name : String) : M (Option V) := match v with
  | .o n => fun s => match call n name (match name with | "__qualname__" => (ob C n).qual | "__module__" => (ob C n).modu | _ => (ob C n).abs) s with
    | (.ok r, s) => (.ok (some r), s)
    | (.error e, s) => if e.cls = "AttributeError" then (.ok .none, s) else (.error e, s)
  | _ => ret .none
def neBool (a b : V) : M Bool := match a, b with
  | .s a, .s b => ret (decide (a ≠ b)) | .ss a, .s b => ret (decide (a ≠ b))
  | .o n, _ => thn (call n "__ne__" (ob C n).ne) fun r => if r = .ni then ret true else truth C r
  | _, _ => ret true
def seqList (v : V) : M V := match v with
  | .l _ => fun s => let r := newSeq .l (itemsOf v s) s; (.ok r.1, r.2)
  | .t _ => fun s => let r := newSeq .l (itemsOf v s) s; (.ok r.1, r.2)
  | .e => fun s => let r := newSeq .l [] s; (.ok r.1, r.2)
  | .s l => fun s => let r := newSeq .l (l.map fun c => .s [c]) s; (.ok r.1, r.2)
  | .ss l => fun s => let r := newSeq .l (l.map fun c => .s [c]) s; (.ok r.1, r.2)
  | .by_ l => fun s => let r := newSeq .l (l.map fun c => .i (Int.ofNat c)) s; (.ok r.1, r.2)
  | v => raise "TypeError" s!"'{cut 200 (tpName C v)}' object is not iterable"
def le (a b : V) : Bool := match a, b with
  | .i a, .i b => decide (a ≤ b)
  | .s a, .s b | .s a, .ss b | .ss a, .s b | .ss a, .ss b => decide (a ≤ b)
  | _, _ => true
def insert (a : V) : List V → List V | [] => [a] | b :: l => if le a b then a :: b :: l else b :: insert a l
def ordered (a b : V) : Bool := match a, b with | .i _, .i _ | .s _, .s _ | .s _, .ss _ | .ss _, .s _ | .ss _, .ss _ => true | _, _ => false
def sort (v : V) : M Unit := fun s => match v, itemsOf v s with
  | .l n, a :: b :: r => if ordered a b then (.ok (), { s with seqs := s.seqs.setIfInBounds n ((a :: b :: r).foldr insert []) }) else raise "TypeError" s!"'<' not supported between instances of '{cut 100 (tpName C b)}' and '{cut 100 (tpName C a)}'" s
  | _, _ => (.ok (), s)
def keys (v : V) : M V := match v with
  | .o n => thn (call n "keys" (ob C n).dir) fun r => match r with
    | .l _ | .t _ | .e | .s _ | .by_ _ => seqList C r
    | r => raise "TypeError" s!"{fullName C v}.keys() must return an iterable, not {fullName C r}"
  | v => seqList C v
def surrogate (c : Nat) : Bool := decide (55296 ≤ c ∧ c < 57344)
def utf8 (v : V) : M (List Nat) :=
  let l := match v with | .s l => l | .ss l => l | _ => []
  match l.findIdx? surrogate with
  | .none => ret (u8 (text l))
  | some i =>
    let n := ((l.drop i).takeWhile surrogate).length
    raise "UnicodeEncodeError" (if n = 1 then s!"'utf-8' codec can't encode character '{text (escape_ (l.getD i 0))}' in position {i}: surrogates not allowed" else s!"'utf-8' codec can't encode characters in position {i}-{i + n - 1}: surrogates not allowed")
/-- File 3 is open for reading only. -/
def write (fp : Nat) (t : List Nat) (s : St) : Bool × St :=
  if fp = 3 then (if t = [] then (true, s) else (false, { s with bad := fp :: s.bad })) else if fp = 2 then (true, { s with err := s.err ++ t }) else (true, { s with out := s.out ++ t })
def world : World V X St where
  none := .none
  true_ := .b true
  false_ := .b false
  ellipsis := .ell
  notImpl := .ni
  zero := .i 0
  one := .i 1
  emptyStr := .s []
  emptyBytes := .by_ []
  emptyTuple := .e
  builtins := .s (codes "builtins")
  file := "Objects/object.c"
  tpName := fun v _ => tpName C v
  fullName := fun v _ => fullName C v
  isBytes := fun v _ => match v with | .by_ _ | .bs _ => true | _ => false
  bytesExact := fun v _ => match v with | .by_ _ => true | _ => false
  isList := fun v _ => match v with | .l _ => true | _ => false
  hasCall := fun v _ => match v with | .o n => (ob C n).call | .m _ _ | .mb _ => true | _ => false
  chars := fun v _ => match v with | .s l | .ss l => l | _ => []
  str := fun l s => (.s l, s)
  bytes := fun l s => (.by_ l, s)
  reprOf := reprOf C
  strOf := strOf C
  special := special C
  callNoArgs := callNoArgs C
  fromObject := fromObject C
  optAttr := optAttr C
  neBool := neBool C
  truth := truth C
  hashSlot := hashSlot C
  isReady := fun _ _ => true
  ready := fun _ => ret ()
  hasFrame := fun s => s.frame
  frameLocals := fun s => (.ok s.locals, s)
  mainGlobals := ret .none
  keys := keys C
  seqList := seqList C
  sort := sort C
  signals := ret ()
  enter := fun _ => ret ()
  leave := id
  stderr := 2
  clearErr := fun fp s => { s with bad := s.bad.filter (· ≠ fp) }
  write := write
  ferror := fun fp s => s.bad.contains fp
  flush := fun _ s => s
  osErr := fun s => (⟨"OSError", "[Errno 9] Bad file descriptor"⟩, s)
  utf8 := utf8
  addr := fun v _ => if v.isNone then "(nil)" else "ADDR"
  typeAddr := fun _ _ => "TADDR"
  refcnt := fun v s => match s.refs.find? (·.1 = v), v with | some p, _ => p.2 | .none, .f _ _ => 0 | _, _ => 7
  isStr := fun v _ => match v with | .s _ | .ss _ => true | _ => false
  tracked := fun v s => s.gcs.contains v
  untrack := fun v s => { s with gcs := s.gcs.filter (· ≠ v) }
  setRefcnt := fun v n s => { s with refs := (v, n) :: s.refs }
  className := fun v _ => v.map (tpName C)
  isFreed := fun v _ => v.isNone
  exc := St.exc
  setExc := fun e s => { s with exc := e }
  threadDict := fun _ => some .td
  dictGet := fun _ _ s => (.ok s.guard, s)
  newList := newSeq .l []
  dictSet := fun _ _ l s => (.ok (), { s with guard := some l })
  items := itemsOf
  append := fun l x s => (.ok (), match l with | .l n => { s with seqs := s.seqs.setIfInBounds n (itemsOf l s ++ [x]) } | _ => s)
  delAt := fun l i s => (.ok (), match l with | .l n => { s with seqs := s.seqs.setIfInBounds n ((itemsOf l s).eraseIdx i) } | _ => s)
  finalize := fun x _ => match x with
    | .o n | .f n _ => (ob C n).del.map fun keep s => { s with log := s.log.push s!"__del__ o{n}", saved := if keep then x :: s.saved else s.saved }
    | _ => .none
  isGc := fun x _ => match x with | .o n | .f n _ => (ob C n).gc | _ => false
  finalized := fun x s => s.fin.contains x
  setFinalized := fun x s => { s with fin := x :: s.fin }
  resurrectStart := fun _ s => { s with saved := [] }
  resurrectEnd := fun x s => (s.saved.contains x, s)
end

/-- The guard of the difftest is one that the law of Deep is about. -/
def Has (l : List V) (s : St) : Prop := ∃ n, s.guard = some (.l n) ∧ n < s.seqs.size ∧ s.seqs.getD n [] = l
theorem guard (C : Array Ob) : Guard (world C) Has where
  found l s := by
    rintro ⟨n, a, b, c⟩
    refine ⟨.td, .l n, rfl, by show (Except.ok s.guard, s) = _; rw [a], rfl, c, fun x => ⟨_, rfl, ⟨n, a, by simpa using b, ?_⟩, rfl⟩, fun i => ⟨n, a, ?_, ?_⟩⟩
    · show (s.seqs.setIfInBounds n (s.seqs.getD n [] ++ [x])).getD n [] = l ++ [x]; rw [c]; simp [Array.getD, b]
    · show n < (s.seqs.setIfInBounds n _).size; simpa using b
    · show (s.seqs.setIfInBounds n ((s.seqs.getD n []).eraseIdx i)).getD n [] = l.eraseIdx i; rw [c]; simp [Array.getD, b]
  excs e l s h := h
/-- ascii('é') is the str "'\\xe9'". -/
theorem ascii_e : Gives (fns.ascii (world #[]) (some (.s [233]))) {} (.ok (.s (codes "'\\xe9'")), {}) := ⟨9, rfl⟩
/-- An object whose class has `__hash__ = None` is one that the law unhashable of Deep is about. -/
theorem no_hash (C : Array Ob) (n : Nat) (h : (ob C n).hash = .none) (s : St) : ∃ f, (world C).hashSlot (.o n) s = some f ∧ ∀ c m t, Gives (fns.hashNot (world C) (.o n)) s (.error (.new c m), t) → ∃ e t', f s = (.error e, t') ∧ (fun c m (e : X) (_ : St) => e = ⟨c, m⟩) c m e t' := by
  refine ⟨raise "TypeError" s!"unhashable type: '{cut 200 (ob C n).cls}'", by show some _ = _; rw [h], fun c m t g => ?_⟩
  obtain ⟨_, g⟩ := g
  cases Option.some.inj g
  exact ⟨_, _, rfl, rfl⟩
/-- Counts and tracking are what the law immortal of Deep asks for. -/
theorem counts (C : Array Ob) (x : V) : (∀ n t, (world C).refcnt x ((world C).setRefcnt x n t) = n) ∧ ∀ t, (world C).refcnt x ((world C).untrack x t) = (world C).refcnt x t :=
  ⟨fun n t => by simp [world], fun _ => rfl⟩
end PyLean.CoreLibs.Osv.Real
