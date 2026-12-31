import PyLean.CoreLibs.Gkw.Laws

/-! What the functions of Python/getargs.c that use a parser give (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-! ### The parser -/

section
variable (format : T) (total npos : Nat) (y : Option (Option T × Option T × Nat × Nat) × St O S)
/-- The format from the parameter i on, of which n are left; min and max are what '|' and '$' have told so far. -/
def FormatFrom : Nat → Nat → T → Option Nat → Option Nat → St O S → Prop
  | 0, _, f, min, max, s =>
    let left := Ended f = false ∧ f.head? ∉ [some '|', some '$']
    (left → y = (none, s.format "SystemError" (cs "more argument specifiers than keyword list entries (remaining format:'" ++ f ++ cs "')"))) ∧
    (¬left → y = (some (nameOf format, messageOf format, (min.map (Nat.min total)).getD total, (max.map (Nat.min total)).getD total), s))
  | n + 1, i, f, min, max, s =>
    let bad (t : String) := y = (none, s.setString "SystemError" (b8 t))
    let unit (f : T) (min max : Option Nat) : Prop :=
      (Ended f = true → y = (none, s.format "SystemError" (cs "More keyword list entries (" ++ nat total ++ cs ") than format specifiers (" ++ nat i ++ cs ")"))) ∧ (Ended f = false →
        (∀ m, fns.skip (O := O) f [] = .error m → y = (none, s.format "SystemError" (cs m ++ cs ": '" ++ f ++ cs "'"))) ∧ ∀ g va, fns.skip (O := O) f [] = .ok (g, va) → FormatFrom n (i + 1) g min max s)
    let dollar (f : T) (min : Option Nat) : Prop :=
      (f.head? = some '$' → (max ≠ none → bad "Invalid format string ($ specified twice)") ∧ (max = none → (i < npos → bad "Empty parameter name after $") ∧ (npos ≤ i → unit f.tail min (some i)))) ∧
      (f.head? ≠ some '$' → unit f min max)
    (f.head? = some '|' → (min ≠ none → bad "Invalid format string (| specified twice)") ∧ (min = none → (max ≠ none → bad "Invalid format string ($ before |)") ∧ (max = none → dollar f.tail (some i)))) ∧
    (f.head? ≠ some '|' → dollar f min)
end

structure FastFns where
  parseFormat : ∀ {O S : Type}, T → Nat → Nat → St O S → Option (Option T × Option T × Nat × Nat) × St O S
  init1 : ∀ {O S : Type}, World O S → Nat → St O S → Reg O → Bool × St O S × Reg O
  init : ∀ {O S : Type}, World O S → Nat → St O S → Reg O → Bool × St O S × Reg O
  clear : ∀ {O : Type}, Nat → Reg O → Reg O
  fini : ∀ {O : Type}, Reg O → Reg O
  find : ∀ {O S : Type} [DecidableEq O], World O S → O → List O → O → St O S → Option O
  impl : ∀ {O S : Type} [DecidableEq O], World O S → List O → Nat → Option O → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  fast : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  tuple : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  tupleSizeT : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  stack : ∀ {O S : Type} [DecidableEq O], World O S → List O → Nat → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  stackSizeT : ∀ {O S : Type} [DecidableEq O], World O S → List O → Nat → Option O → Option Nat → List (VA O) → St O S → Reg O → Bool × St O S × Reg O
  unpack : ∀ {O S : Type} [DecidableEq O], World O S → Option (List O) → Nat → Option O → Option O → Option Nat → Nat → Nat → Nat → Bool → Bufs O → St O S → Reg O → Arr × Bufs O × St O S × Reg O
def fast : FastFns where
  parseFormat := parseFormat_
  init1 := parserInit1_
  init := parserInit_
  clear := parserClear_
  fini := fini_
  find W := find_ W
  impl W := fastImpl_ W
  fast W := fast_ W
  tuple W := parseTupleAndKeywordsFast_ W
  tupleSizeT W := parseTupleAndKeywordsFastSizeT_ W
  stack W := parseStackAndKeywords_ W
  stackSizeT W := parseStackAndKeywordsSizeT_ W
  unpack W := unpackKeywords_ W

section
variable (W : World O S)
/-- The parser p is ready: what was found is in it, and it is the first one in the list of the runtime. -/
def Made (p : Nat) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) (pos : Nat) (m : Option T × Option T × Nat × Nat) (t : O) (owned : Bool) : Prop :=
  y = (true, s, { R.put p { R.get p with pos := pos, fname := m.1, custom := m.2.1, min := m.2.2.1, max := m.2.2.2, kwtuple := some t, owned := owned, next := R.head, once := true } with head := some p })
def InitAt (p : Nat) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : Prop :=
  let x := R.get p
  let named := x.keywords.dropWhile (· = [])
  let pos := x.keywords.length - named.length
  ([] ∈ named → y = (false, s.setString "SystemError" (b8 "Empty keyword parameter name"), R)) ∧ ([] ∉ named →
    ∀ m s', (match x.format with | some f => fast.parseFormat f x.keywords.length pos s | none => (some (x.fname, none, 0, 0), s)) = (m, s') → (m = none → y = (false, s', R)) ∧ ∀ m', m = some m' →
      (∀ t, x.kwtuple = some t → Made p s' R y pos m' t false) ∧ (x.kwtuple = none →
        (W.isMain s' = true → ∀ t s2, fns.kwtuple W x.keywords x.keywords.length pos s' = (t, s2) → (t = none → y = (false, s2, R)) ∧ ∀ t', t = some t' → Made p s2 R y pos m' t' true) ∧
        (W.isMain s' = false → (W.newThread s' = false → y = (false, s', R)) ∧ (W.newThread s' = true →
          ∀ t s2, fns.kwtuple W x.keywords x.keywords.length pos (W.swap true { s' with cur := none }) = (t, s2) →
            let s3 := { W.swap false s2 with cur := s'.cur }
            (t = none → y = (false, s3, R)) ∧ ∀ t', t = some t' → Made p s3 R y pos m' t' true))))
end
/-- What parser_clear() leaves: the format, the names, a tuple of names that is not its own, and the name of a function that did not come from a format -/
def cleared (x : Parser O) : Parser O := ⟨x.format, x.keywords, if x.format = none then x.fname else none, none, false, false, 0, 0, 0, if x.owned = true then none else x.kwtuple, x.next⟩
/-- The parsers of the list of the runtime, each once -/
def Linked (R : Reg O) : Option Nat → List Nat → Prop
  | h, [] => h = none
  | h, p :: l => h = some p ∧ p ∉ l ∧ p ∈ R.mem.map (·.1) ∧ Linked R (R.get p).next l

/-! ### Keywords by the objects of their names -/

section
variable [DecidableEq O] (W : World O S) (stack : List O) (nargs : Nat) (kwargs kwnames : Option O)
def NamedK (key : O) (E : St O S → Prop) (K : Option O → St O S → Prop) (s : St O S) : Prop :=
  (∀ d, kwargs = some d → Call (W.getItem d key s) E K) ∧ (kwargs = none → (kwnames = none → K none s) ∧ ∀ n, kwnames = some n → K (fast.find W n (stack.drop nargs) key s) s)
/-- Parameters from i on that have a positional argument: the first that is given by name too is told. -/
def TwiceK (fname : Option T) (E K : St O S → Prop) : Nat → List O → St O S → Prop
  | _, [], s => K s
  | i, key :: keys, s => NamedK W stack nargs kwargs kwnames key E (fun o s => (o ≠ none → E (s.format "TypeError" (twiceText fname (W.text key s) (i + 1)))) ∧ (o = none → TwiceK fname E K (i + 1) keys s)) s
/-- How many keywords there are -/
def given (s : St O S) : Nat := match kwargs, kwnames with | some d, _ => (W.keys d s).length | none, some n => (W.items n s).length | none, none => 0

section
variable (x : Parser O) (t : O) (keys : List O) (y : Bool × St O S)
/-- One '|' and then one '$' at the begin -/
def unmarked (f : T) : T := let f := if f.head? = some '|' then f.tail else f; if f.head? = some '$' then f.tail else f
/-- The parameters from i on, of which n are left; nkw keywords are left. -/
def FastParams : Nat → Nat → Cur O → Nat → St O S → Prop
  | 0, _, k, nkw, s => (nkw = 0 → y = (true, s)) ∧ (nkw ≠ 0 → TwiceK W stack nargs kwargs kwnames x.fname (Bad W k.fr y) (fun s => Bad W k.fr y (fns.strange W kwargs kwnames t x.fname s)) x.pos (keys.take (nargs - x.pos)) s)
  | n + 1, i, k, nkw, s =>
    let k : Cur O := ⟨unmarked k.f, k.va, k.fr⟩
    let key := keys.getD (i - x.pos) W.none
    let give (a : O) (nkw : Nat) (s : St O S) : Prop :=
      (∀ m fr s', Gta.fns.item W.toWorld 512 k.f.length a k s = (.bad m fr, s') → Bad W fr y (Gta.fns.seterror (i + 1) m.text m.levels x.fname x.custom s')) ∧
      ∀ k' s', Gta.fns.item W.toWorld 512 k.f.length a k s = (.ok k', s') → FastParams n (i + 1) k' nkw s'
    let without (s : St O S) : Prop :=
      (i < x.min → (i < x.pos → Bad W k.fr y (s.format "TypeError" (positionalText x.fname (if min x.pos x.min < x.max then "at least" else "exactly") (min x.pos x.min) nargs))) ∧
        (x.pos ≤ i → Bad W k.fr y (s.format "TypeError" (missingText x.fname (W.text key s) (i + 1))))) ∧
      (x.min ≤ i → (nkw = 0 → y = (true, s)) ∧ (nkw ≠ 0 →
        (∀ m, fns.skip k.f k.va = .error m → FastParams n (i + 1) k nkw s) ∧ ∀ g va, fns.skip k.f k.va = .ok (g, va) → FastParams n (i + 1) ⟨g, va, k.fr⟩ nkw s))
    (i < nargs → give (stack.getD i W.none) nkw s) ∧ (nargs ≤ i →
      (nkw ≠ 0 ∧ x.pos ≤ i → NamedK W stack nargs kwargs kwnames key (Bad W k.fr y) (fun o s => (∀ a, o = some a → give a (nkw - 1) s) ∧ (o = none → without s)) s) ∧
      (nkw = 0 ∨ i < x.pos → without s))
end
/-- nargs positional arguments and the keywords against the parser p -/
def FastAt (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : Prop :=
  (parser = none → y = (false, s.format "SystemError" (W.file ++ cs ":2307: bad argument to internal function"), R)) ∧ ∀ p, parser = some p →
    ((∃ n, kwnames = some n ∧ W.isTuple n s = false) → y = (false, s.format "SystemError" (W.file ++ cs ":2312: bad argument to internal function"), R)) ∧ ((∀ n, kwnames = some n → W.isTuple n s = true) →
      ∀ ok s' R', fast.init W p s R = (ok, s', R') → (ok = false → y = (false, s', R')) ∧ (ok = true →
        let x := R'.get p
        let t := x.kwtuple.getD W.none
        let keys := W.items t s'
        let len := x.pos + keys.length
        let nkw := given W kwargs kwnames s'
        y.2.2 = R' ∧
        (8 < len ∧ W.alloc (len * 16) s' = false → (y.1, y.2.1) = (false, s'.format "MemoryError" [])) ∧ (len ≤ 8 ∨ W.alloc (len * 16) s' = true →
          (len < nargs + nkw → (y.1, y.2.1) = (false, s'.format "TypeError" (atMostText x.fname len nargs (nargs + nkw)))) ∧ (nargs + nkw ≤ len →
            (x.max < nargs → (y.1, y.2.1) = (false, s'.format "TypeError" (tooManyText x.fname (if x.min < x.max then "at most" else "exactly") x.max nargs))) ∧ (nargs ≤ x.max →
              FastParams W stack nargs kwargs kwnames x t keys (y.1, y.2.1) len 0 ⟨x.format.getD [], va, []⟩ nkw s')))))
/-- args must be a tuple, keywords NULL or a dict. -/
def FastEntry (args keywords : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : Prop :=
  let good := (∃ a, args = some a ∧ W.isTuple a s = true) ∧ ∀ d, keywords = some d → W.isDict d s = true
  (¬good → y = (false, s.format "SystemError" (W.file ++ cs ":2505: bad argument to internal function"), R)) ∧
  ∀ a, good → args = some a → FastAt W (W.items a s) (W.items a s).length keywords none parser va s R y

/-! ### _PyArg_UnpackKeywords() -/

section
variable (fname : Option T) (t : O) (keys : List O) (posonly minpos maxpos limit : Nat) (y : Arr × Bufs O × St O S)
/-- The parameters from i on, of which n are left; nkw keywords are left, and b is what buf holds: each place that was written, the last one first. -/
def Slots : Nat → Nat → Nat → Bufs O → St O S → Prop
  | n, i, nkw, b, s =>
    let over : Prop := (nkw = 0 → y = (.buf, b, s)) ∧ (nkw ≠ 0 → TwiceK W stack nargs kwargs kwnames fname (fun s => y = (.null, b, s)) (fun s => y = (.null, b, fns.strange W kwargs kwnames t fname s)) posonly (keys.take (nargs - posonly)) s)
    match n with
    | 0 => over
    | n + 1 =>
      let key := keys.getD (i - posonly) W.none
      let put (o : Option O) (s : St O S) : Prop := (∀ a, o = some a → Slots n (i + 1) (nkw - 1) ((i, some a) :: b) s) ∧ (o = none →
        (i < minpos ∨ (maxpos ≤ i ∧ i < limit) → y = (.null, (i, none) :: b, s.format "TypeError" (missingText fname (W.text key s) (i + 1)))) ∧
        (¬(i < minpos ∨ (maxpos ≤ i ∧ i < limit)) → Slots n (i + 1) nkw ((i, none) :: b) s))
      (nkw ≠ 0 → NamedK W stack nargs kwargs kwnames key (fun s => y = (.null, b, s)) put s) ∧ (nkw = 0 → (limit ≤ i → over) ∧ (i < limit → put none s))
end
def UnpackAt (args : Option (List O)) (parser : Option Nat) (minpos maxpos minkw : Nat) (varpos : Bool) (b : Bufs O) (s : St O S) (R : Reg O) (y : Arr × Bufs O × St O S × Reg O) : Prop :=
  (parser = none → y = (.null, b, s.format "SystemError" (W.file ++ cs ":2536: bad argument to internal function"), R)) ∧ ∀ p, parser = some p →
    ((∃ n, kwnames = some n ∧ W.isTuple n s = false) → y = (.null, b, s.format "SystemError" (W.file ++ cs ":2541: bad argument to internal function"), R)) ∧ ((∀ n, kwnames = some n → W.isTuple n s = true) →
      ∀ ok s' R', fast.init W p s R = (ok, s', R') → (ok = false → y = (.null, b, s', R')) ∧ (ok = true →
        let x := R'.get p
        let t := x.kwtuple.getD W.none
        let keys := W.items t s'
        let len := x.pos + keys.length
        let nkw := given W kwargs kwnames s'
        let z := (y.1, y.2.1, y.2.2.1)
        let told (text : T) := z = (.null, b, s'.format "TypeError" text)
        let least := min x.pos minpos
        y.2.2.2 = R' ∧
        (nkw = 0 ∧ minkw = 0 ∧ minpos ≤ nargs ∧ (varpos = true ∨ nargs ≤ maxpos) → z = (if args = none ∧ nargs = 0 then .buf else .args, b, s')) ∧
        (¬(nkw = 0 ∧ minkw = 0 ∧ minpos ≤ nargs ∧ (varpos = true ∨ nargs ≤ maxpos)) →
          (varpos = false ∧ len < nargs + nkw → told (atMostText x.fname len nargs (nargs + nkw))) ∧ (¬(varpos = false ∧ len < nargs + nkw) →
            (varpos = false ∧ maxpos < nargs → told (tooManyText x.fname (if minpos < maxpos then "at most" else "exactly") maxpos nargs)) ∧ (¬(varpos = false ∧ maxpos < nargs) →
              (nargs < least → told (positionalText x.fname (if varpos = true ∨ least < maxpos then "at least" else "exactly") least nargs)) ∧ (least ≤ nargs →
                let used := if varpos = true then min maxpos nargs else nargs
                let i := max used x.pos
                Slots W ((args.getD []).drop (nargs - used)) used kwargs kwnames x.fname t keys x.pos minpos maxpos (if minkw = 0 then minpos else maxpos + minkw) z (len - i) i nkw ((((args.getD []).take used).mapIdx fun i a => (i, some a)).reverse ++ b) s'))))))
end

structure FastLaw (F : FastFns) : Prop where
  parseFormat : ∀ {O S : Type} format total npos (s : St O S), Plainly format → FormatFrom format total npos (F.parseFormat format total npos s) total 0 format none none s
  init1 : ∀ {O S : Type} (W : World O S) p s R, InitAt W p s R (F.init1 W p s R)
  init : ∀ {O S : Type} (W : World O S) p s R, ((R.get p).once = true → F.init W p s R = (true, s, R)) ∧ ((R.get p).once = false → InitAt W p s R (F.init W p s R))
  clear : ∀ {O : Type} p (R : Reg O), (F.clear p R).head = R.head ∧ (F.clear p R).get p = cleared (R.get p) ∧ ∀ q, q ≠ p → (F.clear p R).get q = R.get q
  fini : ∀ {O : Type} (R : Reg O) l, Linked R R.head l → (F.fini R).head = none ∧ ∀ q, (F.fini R).get q = if q ∈ l then { cleared (R.get q) with next := none } else R.get q
  find : ∀ {O S : Type} [DecidableEq O] (W : World O S) kwnames kwstack key s, (key ∈ W.items kwnames s → First W (fun k => decide (k = key)) (W.items kwnames s) kwstack (F.find W kwnames kwstack key s)) ∧
    (key ∉ W.items kwnames s → First W (fun k => W.eqStr k key s) (W.items kwnames s) kwstack (F.find W kwnames kwstack key s))
  /-- stack has the values of the keywords in kwnames behind the first nargs. -/
  impl : ∀ {O S : Type} [DecidableEq O] (W : World O S) stack nargs kwargs kwnames parser va s R, FastAt W stack nargs kwargs kwnames parser va s R (F.impl W stack nargs kwargs kwnames parser va s R)
  fast : ∀ {O S : Type} [DecidableEq O] (W : World O S) args keywords parser va s R, FastEntry W args keywords parser va s R (F.fast W args keywords parser va s R)
  tuple : ∀ {O S : Type} [DecidableEq O] (W : World O S) args keywords parser va s R, FastEntry W args keywords parser va s R (F.tuple W args keywords parser va s R)
  tupleSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args keywords parser va s R, FastEntry W args keywords parser va s R (F.tupleSizeT W args keywords parser va s R)
  stack : ∀ {O S : Type} [DecidableEq O] (W : World O S) stack nargs kwnames parser va s R, FastAt W stack nargs none kwnames parser va s R (F.stack W stack nargs kwnames parser va s R)
  stackSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) stack nargs kwnames parser va s R, FastAt W stack nargs none kwnames parser va s R (F.stackSizeT W stack nargs kwnames parser va s R)
  unpack : ∀ {O S : Type} [DecidableEq O] (W : World O S) args nargs kwargs kwnames parser minpos maxpos minkw varpos b s R, UnpackAt W nargs kwargs kwnames args parser minpos maxpos minkw varpos b s R (F.unpack W args nargs kwargs kwnames parser minpos maxpos minkw varpos b s R)
end PyLean.CoreLibs.Gkw
