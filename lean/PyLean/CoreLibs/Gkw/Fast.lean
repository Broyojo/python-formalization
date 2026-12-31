import PyLean.CoreLibs.Gkw.Model

/-! Python/getargs.c, CPython 3.15.2, as it is written: a parser that is made once, and the functions that use it -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-- struct _PyArg_Parser. The first three fields and kwtuple are what the C source gives; `once` is the flag of parser_init(), `next` the parser behind this one in the list of the runtime. -/
structure Parser (O : Type) where
  format : Option T
  keywords : List T
  fname : Option T
  custom : Option T := none
  once : Bool := false
  owned : Bool := false
  pos : Nat := 0
  min : Nat := 0
  max : Nat := 0
  kwtuple : Option O := none
  next : Option Nat := none
  deriving DecidableEq
/-- The parsers by their addresses, and _PyRuntime.getargs.static_parsers -/
structure Reg (O : Type) where
  mem : List (Nat × Parser O)
  head : Option Nat
  deriving DecidableEq
def Reg.get (R : Reg O) (p : Nat) : Parser O := ((R.mem.find? (·.1 = p)).map (·.2)).getD ⟨none, [], none, none, false, false, 0, 0, 0, none, none⟩
def Reg.put (R : Reg O) (p : Nat) (x : Parser O) : Reg O := { R with mem := (p, x) :: R.mem }

/-- The loop of parse_format() (:2064-2107), from the parameter i on, of which n are left: the rest of the format, min and max -/
def formatLoop_ (total npos : Nat) : Nat → Nat → T → (min max : Option Nat) → St O S → Option (T × Option Nat × Option Nat) × St O S
  | 0, _, f, min, max, s => (some (f, min, max), s)
  | n + 1, i, f, min, max, s =>
    let bar := f.headD '\x00' = '|'
    if bar ∧ min.isSome = true then (none, sys "Invalid format string (| specified twice)" s)
    else if bar ∧ max.isSome = true then (none, sys "Invalid format string ($ before |)" s)
    else
    let min := if bar then some i else min
    let f := if bar then f.tail else f
    let dollar := f.headD '\x00' = '$'
    if dollar ∧ max.isSome = true then (none, sys "Invalid format string ($ specified twice)" s)
    else if dollar ∧ i < npos then (none, sys "Empty parameter name after $" s)
    else
    let max := if dollar then some i else max
    let f := if dollar then f.tail else f
    if isEnd f = true then (none, moreKeys_ total i s)
    else match skip_ (O := O) f [] with
      | .error m => (none, skipErr_ m f s)
      | .ok (f, _) => formatLoop_ total npos n (i + 1) f min max s
/-- parse_format() (:2046-2125): the name, the message, min and max -/
def parseFormat_ (format : T) (total npos : Nat) (s : St O S) : Option (Option T × Option T × Nat × Nat) × St O S :=
  let (fname, custom) := names_ format
  match formatLoop_ total npos total 0 format none none s with
  | (none, s) => (none, s)
  | (some (f, min, max), s) =>
    if isEnd f = false ∧ f.headD '\x00' ≠ '|' ∧ f.headD '\x00' ≠ '$' then (none, moreUnits_ f s)
    else (some (fname, custom, minOr total min, minOr total max), s)

section
variable (W : World O S)
/-- _parser_init() (:2149-2224) for the parser p -/
def parserInit1_ (p : Nat) (s : St O S) (R : Reg O) : Bool × St O S × Reg O :=
  let x := R.get p
  match scanKeywords_ x.keywords s with
  | (none, s) => (false, s, R)
  | (some (len, pos), s) =>
    let found : Option (Option T × Option T × Nat × Nat) × St O S := match x.format with
      | some f => parseFormat_ f len pos s
      | none => (some (x.fname, none, 0, 0), s)
    match found with
    | (none, s) => (false, s, R)
    | (some (fname, custom, min, max), s) =>
      let fin (t : O) (owned : Bool) (s : St O S) : Bool × St O S × Reg O :=
        (true, s, { R.put p { x with pos := pos, fname := fname, custom := custom, min := min, max := max, kwtuple := some t, owned := owned, next := R.head, once := true } with head := some p })
      match x.kwtuple with
      | some t => fin t false s
      | none =>
        if W.isMain s = true then match newKwtuple_ W x.keywords len pos s with
          | (none, s) => (false, s, R)
          | (some t, s) => fin t true s
        else if W.newThread s = false then (false, s, R)
        else
          -- The other thread state has an exception of its own, which goes with it.
          match newKwtuple_ W x.keywords len pos (W.swap true { s with cur := none }) with
          | (none, s') => (false, { W.swap false s' with cur := s.cur }, R)
          | (some t, s') => fin t true { W.swap false s' with cur := s.cur }
/-- parser_init() (:2226-2230): _PyOnceFlag_CallOnce(), which tries again after a failure -/
def parserInit_ (p : Nat) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := if (R.get p).once = true then (true, s, R) else parserInit1_ W p s R
/-- parser_clear() (:2232-2251) -/
def parserClear_ (p : Nat) (R : Reg O) : Reg O :=
  let x := R.get p
  R.put p { x with kwtuple := if x.owned = true then none else x.kwtuple, fname := if x.format.isSome = true then none else x.fname, custom := none, pos := 0, min := 0, max := 0, owned := false, once := false }
/-- _PyArg_Fini() (:2995-3006); n is a bound for the length of the list. -/
def finiLoop_ : Nat → Option Nat → Reg O → Reg O
  | n + 1, some s, R => finiLoop_ n (R.get s).next (parserClear_ s (R.put s { R.get s with next := none }))
  | _, _, R => { R with head := none }
def fini_ (R : Reg O) : Reg O := finiLoop_ R.mem.length R.head R

section
variable [DecidableEq O] (kwargs kwnames : Option O) (kwstack : List O)
/-- PyDict_GetItemRef() in the dict, or find_keyword() -/
def byKey_ (keyword : O) (s : St O S) : Except (Exc O) (Option O) × St O S := match kwargs with
  | some d => W.getItem d keyword s
  | none => (.ok (match kwnames with | some n => find_ W n kwstack keyword s | none => none), s)
/-- The names of the parameters that have a positional argument (:2461-2485, :2664-2688) -/
def bothKeys_ (fname : Option T) : Nat → List O → St O S → Except (St O S) (St O S)
  | _, [], s => .ok s
  | i, key :: keys, s => match byKey_ W kwargs kwnames kwstack key s with
    | (.error e, s) => .error { s with cur := some e }
    | (.ok (some _), s) => .error (twice_ fname (W.text key s) (i + 1) s)
    | (.ok none, s) => bothKeys_ fname (i + 1) keys s
def countKw (s : St O S) : Nat := (keysOf W kwargs kwnames s).length

/-- The loop of vgetargskeywordsfast_impl() (:2378-2457), from the parameter i on, of which n are left: what the function returns, or the place, the number of keywords that are left -/
def fastLoop_ (x : Parser O) (keys : List O) (nargs : Nat) (args : List O) : Nat → Nat → Cur O → Nat → St O S → (Bool × St O S) ⊕ (Cur O × Nat × St O S)
  | 0, _, k, nkw, s => .inr (k, nkw, s)
  | n + 1, i, k, nkw, s =>
    let k := if k.f.headD '\x00' = '|' then { k with f := k.f.tail } else k
    let k := if k.f.headD '\x00' = '$' then { k with f := k.f.tail } else k
    let conv (a : O) (nkw : Nat) (s : St O S) := match item_ W.toWorld 512 k.f.length a k s with
      | (.bad m fr, s) => .inl (cleanreturn_ W.toWorld false fr (seterror_ (i + 1) m.text m.levels x.fname x.custom s))
      | (.ok k, s) => fastLoop_ x keys nargs args n (i + 1) k nkw s
    let without (s : St O S) :=
      if i < x.min then
        if i < x.pos then .inl (cleanreturn_ W.toWorld false k.fr (positional_ x.fname (if Nat.min x.pos x.min < x.max then "at least" else "exactly") (Nat.min x.pos x.min) nargs s))
        else .inl (cleanreturn_ W.toWorld false k.fr (missing_ x.fname (W.text (keys.getD (i - x.pos) W.none) s) (i + 1) s))
      else if nkw = 0 then .inl (cleanreturn_ W.toWorld true k.fr s)
      else match skip_ k.f k.va with
        | .error _ => fastLoop_ x keys nargs args n (i + 1) k nkw s
        | .ok (f, va) => fastLoop_ x keys nargs args n (i + 1) { k with f := f, va := va } nkw s
    if i < nargs then conv (args.getD i W.none) nkw s
    else if nkw ≠ 0 ∧ x.pos ≤ i then match byKey_ W kwargs kwnames kwstack (keys.getD (i - x.pos) W.none) s with
      | (.error e, s) => .inl (cleanreturn_ W.toWorld false k.fr { s with cur := some e })
      | (.ok (some a), s) => conv a (nkw - 1) s
      | (.ok none, s) => without s
    else without s
end

/-- vgetargskeywordsfast_impl() (:2279-2492); stack has the arguments, and behind the first nargs the values of the keywords in kwnames. -/
def fastImpl_ [DecidableEq O] (stack : List O) (nargs : Nat) (kwargs kwnames : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O :=
  match parser with
  | none => (false, badCall W.toWorld 2307 s, R)
  | some p =>
    if kwnames.any (fun n => !W.isTuple n s) = true then (false, badCall W.toWorld 2312 s, R) else
    match parserInit_ W p s R with
    | (false, s, R) => (false, s, R)
    | (true, s, R) =>
      let x := R.get p
      let kwtuple := x.kwtuple.getD W.none
      let keys := W.items kwtuple s
      let len := x.pos + keys.length
      if 8 < len ∧ W.alloc (len * 16) s = false then (false, s.format "MemoryError" [], R) else
      let nkwargs := countKw W kwargs kwnames s
      let kwstack := stack.drop nargs
      if len < nargs + nkwargs then (false, atMost_ x.fname len nargs nkwargs s, R)
      else if x.max < nargs then (false, tooMany_ x.fname (if x.min < x.max then "at most" else "exactly") x.max nargs s, R)
      else match fastLoop_ W kwargs kwnames kwstack x keys nargs stack len 0 ⟨x.format.getD [], va, []⟩ nkwargs s with
        | .inl (b, s) => (b, s, R)
        | .inr (k, nkw, s) =>
          if 0 < nkw then match bothKeys_ W kwargs kwnames kwstack x.fname x.pos (keys.take (nargs - x.pos)) s with
            | .error s => (false, (cleanreturn_ W.toWorld false k.fr s).2, R)
            | .ok s => (false, (cleanreturn_ W.toWorld false k.fr (errorUnexpected_ W kwargs kwnames kwtuple x.fname s)).2, R)
          else (true, s, R)
/-- vgetargskeywordsfast() (:2494-2513) -/
def fast_ [DecidableEq O] (args keywords : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := match args with
  | none => (false, badCall W.toWorld 2505 s, R)
  | some a =>
    if W.isTuple a s = false ∨ keywords.any (fun d => !W.isDict d s) = true then (false, badCall W.toWorld 2505 s, R)
    else fastImpl_ W (W.items a s) (W.items a s).length keywords none parser va s R
/-- _PyArg_ParseTupleAndKeywordsFast(), _PyArg_ParseStackAndKeywords() and their _SizeT forms (:1521-1572) -/
def parseTupleAndKeywordsFast_ [DecidableEq O] (args keywords : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := fast_ W args keywords parser va s R
def parseTupleAndKeywordsFastSizeT_ [DecidableEq O] (args keywords : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := fast_ W args keywords parser va s R
def parseStackAndKeywords_ [DecidableEq O] (args : List O) (nargs : Nat) (kwnames : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := fastImpl_ W args nargs none kwnames parser va s R
def parseStackAndKeywordsSizeT_ [DecidableEq O] (args : List O) (nargs : Nat) (kwnames : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : Bool × St O S × Reg O := fastImpl_ W args nargs none kwnames parser va s R

/-! ### _PyArg_UnpackKeywords() -/

/-- What it returns: NULL, the array args, or the array buf -/
inductive Arr | null | args | buf
  deriving DecidableEq
section
variable [DecidableEq O] (kwargs kwnames : Option O) (kwstack : List O)
/-- `buf[i] = o`; what buf holds is a list of the places that are written, the last first. -/
abbrev Bufs (O : Type) := List (Nat × Option O)
/-- The loop over the parameters without a positional argument (:2625-2662), from i on, of which n are left -/
def unpackLoop_ (fname : Option T) (keys : List O) (posonly minpos maxpos reqlimit : Nat) : Nat → Nat → Nat → Bufs O → St O S → (Bufs O × St O S) ⊕ (Nat × Bufs O × St O S)
  | 0, _, nkw, b, s => .inr (nkw, b, s)
  | n + 1, i, nkw, b, s =>
    let key := keys.getD (i - posonly) W.none
    let next (o : Option O) (s : St O S) := match o with
      | some _ => unpackLoop_ fname keys posonly minpos maxpos reqlimit n (i + 1) (nkw - 1) ((i, o) :: b) s
      | none =>
        if i < minpos ∨ (maxpos ≤ i ∧ i < reqlimit) then .inl ((i, o) :: b, missing_ fname (W.text key s) (i + 1) s)
        else unpackLoop_ fname keys posonly minpos maxpos reqlimit n (i + 1) nkw ((i, o) :: b) s
    if nkw ≠ 0 then match byKey_ W kwargs kwnames kwstack key s with
      | (.error e, s) => .inl (b, { s with cur := some e })
      | (.ok o, s) => next o s
    else if reqlimit ≤ i then .inr (nkw, b, s)
    else next none s
end
/-- `buf[i] = args[i]` for i < nargs (:2620-2623) -/
def copy_ : Nat → List O → Bufs O → Bufs O
  | _, [], b => b
  | i, a :: l, b => copy_ (i + 1) l ((i, some a) :: b)
/-- _PyArg_UnpackKeywords() (:2518-2695); args is NULL or the arguments with the values of the keywords in kwnames behind the first nargs; b is what buf holds. The int parameters are never negative. -/
def unpackKeywords_ [DecidableEq O] (args : Option (List O)) (nargs : Nat) (kwargs kwnames : Option O) (parser : Option Nat) (minpos maxpos minkw : Nat) (varpos : Bool) (b : Bufs O) (s : St O S) (R : Reg O) : Arr × Bufs O × St O S × Reg O :=
  let reqlimit := if minkw ≠ 0 then maxpos + minkw else minpos
  match parser with
  | none => (.null, b, badCall W.toWorld 2536 s, R)
  | some p =>
    if kwnames.any (fun n => !W.isTuple n s) = true then (.null, b, badCall W.toWorld 2541 s, R) else
    let argsArr : Arr := if args.isNone = true ∧ nargs = 0 then .buf else .args
    let stack := args.getD []
    match parserInit_ W p s R with
    | (false, s, R) => (.null, b, s, R)
    | (true, s, R) =>
      let x := R.get p
      let kwtuple := x.kwtuple.getD W.none
      let keys := W.items kwtuple s
      let posonly := x.pos
      let minposonly := Nat.min posonly minpos
      let maxargs := posonly + keys.length
      let nkwargs := countKw W kwargs kwnames s
      let kwstack := stack.drop nargs
      if nkwargs = 0 ∧ minkw = 0 ∧ minpos ≤ nargs ∧ (varpos = true ∨ nargs ≤ maxpos) then (argsArr, b, s, R)
      else if varpos = false ∧ maxargs < nargs + nkwargs then (.null, b, atMost_ x.fname maxargs nargs nkwargs s, R)
      else if varpos = false ∧ maxpos < nargs then (.null, b, tooMany_ x.fname (if minpos < maxpos then "at most" else "exactly") maxpos nargs s, R)
      else if nargs < minposonly then (.null, b, positional_ x.fname (if varpos = true ∨ minposonly < maxpos then "at least" else "exactly") minposonly nargs s, R)
      else
      let nargs := if varpos = true then Nat.min maxpos nargs else nargs
      let b := copy_ 0 (stack.take nargs) b
      let i := Nat.max nargs posonly
      match unpackLoop_ W kwargs kwnames kwstack x.fname keys posonly minpos maxpos reqlimit (maxargs - i) i nkwargs b s with
      | .inl (b, s) => (.null, b, s, R)
      | .inr (nkw, b, s) =>
        if 0 < nkw then match bothKeys_ W kwargs kwnames kwstack x.fname posonly (keys.take (nargs - posonly)) s with
          | .error s => (.null, b, s, R)
          | .ok s => (.null, b, errorUnexpected_ W kwargs kwnames kwtuple x.fname s, R)
        else (.buf, b, s, R)
end
end PyLean.CoreLibs.Gkw
