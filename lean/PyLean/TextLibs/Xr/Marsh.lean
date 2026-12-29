import PyLean.TextLibs.Xr.Values

/-! Lib/xmlrpc/client.py: ExpatParser and Marshaller (:413-606), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-! ### Attributes that go away, loops over any value, and the output -/
def S.del (s : S) (n : String) : S := { s with attrs := fun m => if m = cs n then none else s.attrs m }
theorem set_run_ {n v w s} : set n v w s = (.ok (), s.put [(cs n, v)]) := rfl
/-- `del self.x` -/
def delA (n c : String) : M V := do let _ ← ownA n c; fun _ s => (.ok .none, S.del s n)
def DelAt (n c : String) (s : S) (x : R V) : Prop := Own s n c x fun _ => x = (.ok .none, S.del s n)
theorem delA_iff {n c w s x} : DelAt n c s x ↔ x = delA n c w s := by unfold delA; rw [bind_run]; exact own_iff fun _ => Iff.rfl
/-- The pairs of a dict -/
def pairsOf : V → Option (List (V × V))
  | .dict l => (l.members).bind fun m => m.mapM fun p => match p with | .cons k (.cons v .nil) => some (k, v) | _ => none
  | _ => none
/-- What a loop over a value that is known takes: the members of a tuple or a list, the numbers of bytes, the characters of a text, the keys of a dict; None and a number have none. -/
def seqOf (v : V) : Option (List V) := if isMade v = true then none else match tupleOf v with
  | some l => some l
  | none => match rawOf v with
    | some t => some (t.map fun c => V.int (Int.ofNat c))
    | none => match v with
      | .str t => some (t.map fun c => .str [c])
      | .dict _ => (pairsOf v).map (·.map Prod.fst)
      | v => v.members
def overList (body : V → M V) : List V → M V | [] => return .none | x :: l => do let _ ← body x; overList body l
def OverList (Body : V → S → R V → Prop) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | x :: l, s => Got (Body x s) y fun _ s => OverList Body y l s
theorem overList_iff {Body body w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ∀ l s, OverList Body y l s ↔ y = overList body l w s
  | [], _ => Iff.rfl
  | x :: l, s => by unfold OverList overList; rw [bind_run]; exact got_iff (h x s) fun _ _ => overList_iff h l _
def noIter (v : V) : X := typeX (cs "'" ++ (kindOf v ++ cs "' object is not iterable"))
def turn (body : V → M V) (x : V) (_ : V) : M V := body x
/-- `for x in v: body`. An object is asked for an iterator and this for the next one, n times at most. -/
def forV (v : V) (body : V → M V) (n : Nat) : M V := match seqOf v with
  | some l => overList body l
  | none => if known v = true then raise (noIter v) else do forNext (← call "iter" [v]) (turn body) n .none
def ForV (v : V) (Body : V → S → R V → Prop) (n : Nat) (w : World) (s : S) (y : R V) : Prop := (∀ l, seqOf v = some l → OverList Body y l s) ∧ (seqOf v = none →
  (known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => ForNext it (fun x _ => Body x) w n .none s y))
theorem opt_iff {α : Type} {o : Option α} {P : α → Prop} {Q : Prop} {y : R V} {p : α → R V} {q : R V} (h1 : ∀ a, P a ↔ y = p a) (h2 : Q ↔ y = q) : ((∀ a, o = some a → P a) ∧ (o = none → Q)) ↔ y = match o with | some a => p a | none => q := by
  cases o with
  | some a => exact ⟨fun h => (h1 a).1 (h.1 a rfl), fun h => ⟨fun _ e => (by cases e; exact (h1 a).2 h), fun e => by cases e⟩⟩
  | none => exact ⟨fun h => h2.1 (h.2 rfl), fun h => ⟨fun _ e => (by cases e), fun _ => h2.2 h⟩⟩
theorem forV_iff {v Body body n w s y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ForV v Body n w s y ↔ y = forV v body n w s := by
  refine (opt_iff (overList_iff h · s) (if_iff Iff.rfl (on_iff fun it _ => forNext_iff (body := turn body) (fun x _ _ _ => h x _ _) n _ _ _))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold forV; cases seqOf v with
  | some l => rfl
  | none => dsimp only; rw [ite_run]; rfl
theorem overList_le {b b' : V → M V} (h : ∀ x, Le (b x) (b' x)) : ∀ l, Le (overList b l) (overList b' l)
  | [] => le_refl _
  | _ :: l => le_bind (h _) fun _ => overList_le h l
theorem forNext_le2 {A : Type} {it} {b b' : V → A → M A} (h : ∀ x a, Le (b x a) (b' x a)) : ∀ n a, Le (forNext it b n a) (forNext it b' n a)
  | 0, _ => le_refl _
  | n + 1, a => fun w s q => by
    unfold forNext at q ⊢
    rcases e : call "next" [it] [] w s with ⟨x | v, s'⟩
    · rfl
    · rw [e] at q
      exact le_bind (h v a) (fun a => forNext_le2 h n a) w s' q
theorem le_trans {β : Type} {a b c : M β} (h1 : Le a b) (h2 : Le b c) : Le a c := fun w s q => by rw [h2 w s (by rw [h1 w s q]; exact q), h1 w s q]
theorem forV_le {v} {b b' : V → M V} {n} (h : ∀ x, Le (b x) (b' x)) : Le (forV v b n) (forV v b' (n + 1)) := by
  unfold forV; cases seqOf v with
  | some l => exact overList_le h l
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_trans (forNext_le n _) (forNext_le2 (fun x _ => h x) _ _))

/-- `out.append`, for the list out of dumps, which the state has under this name -/
def outW : V := cls "out.append"
def append (v : V) : M V := fun _ s => match (s.attrs (cs "out")).bind V.members with | some l => (.ok .none, s.put [(cs "out", V.list (l ++ [v]))]) | none => (.error badShape, s)
def noCall (v : V) : X := typeX (cs "'" ++ (kindOf v ++ cs "' object is not callable"))
/-- `write(v)` -/
def putM (W v : V) : M V := if W = outW then append v else if known W = true then raise (noCall W) else call "call" [W, v]
/-- write is out.append, by which out gets v at its end, or another thing that is called. -/
def PutAt (W v : V) (w : World) (s : S) (x : R V) : Prop := (W = outW → (∀ l, (s.attrs (cs "out")).bind V.members = some l → x = (.ok .none, s.put [(cs "out", V.list (l ++ [v]))])) ∧ ((s.attrs (cs "out")).bind V.members = none → x = (.error badShape, s))) ∧
  (¬W = outW → (known W = true → x = (.error (noCall W), s)) ∧ (¬known W = true → x = w.ask "call" [W, v] s))
theorem put_iff {W v w s x} : PutAt W v w s x ↔ x = putM W v w s := by
  unfold putM; rw [ite_run, ite_run]
  refine if_iff ((opt_iff (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (x = ·) ?_))) (if_iff Iff.rfl Iff.rfl)
  unfold append; cases (s.attrs (cs "out")).bind V.members <;> rfl

/-! ### ExpatParser (:413-434) -/
def expatInit (target : V) : M V := do
  let p ← call "expat.ParserCreate" [.none, .none]
  set "self._parser" p
  set "self._target" target
  let _ ← call "setattr" [p, st "StartElementHandler", ← method ".start" target []]
  let _ ← call "setattr" [p, st "EndElementHandler", ← method ".end" target []]
  let _ ← call "setattr" [p, st "CharacterDataHandler", ← method ".data" target []]
  let _ ← method "xml" target [.none, .none]
  return .none
/-- Both attributes are set before the target is asked for anything. -/
def ExpatInitAt (target : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "expat.ParserCreate" [.none, .none] s) y fun p s =>
  Got (Method ".start" target [] [] w ((s.put [(cs "self._parser", p)]).put [(cs "self._target", target)])) y fun f s => On (w.ask "setattr" [p, st "StartElementHandler", f] s) y fun _ s =>
  Got (Method ".end" target [] [] w s) y fun f s => On (w.ask "setattr" [p, st "EndElementHandler", f] s) y fun _ s =>
  Got (Method ".data" target [] [] w s) y fun f s => On (w.ask "setattr" [p, st "CharacterDataHandler", f] s) y fun _ s => Got (Method "xml" target [.none, .none] [] w s) y fun _ s => y = (.ok .none, s)
theorem expatInit_iff {t w s y} : ExpatInitAt t w s y ↔ y = expatInit t w s := by
  unfold expatInit; simp only [bind_run, ask_run, set_run_, then_ok]
  exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def expatFeed (data : V) : M V := do let _ ← method "Parse" (← ownA "self._parser" "ExpatParser") [data, .bool false]; return .none
def ExpatFeedAt (data : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._parser" "ExpatParser" y fun p => Got (Method "Parse" p [data, .bool false] [] w s) y fun _ s => y = (.ok .none, s)
theorem expatFeed_iff {d w s y} : ExpatFeedAt d w s y ↔ y = expatFeed d w s := by unfold expatFeed; simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def expatEnd (p : V) : M V := do
  let _ ← delA "self._target" "ExpatParser"
  let _ ← delA "self._parser" "ExpatParser"
  let _ ← method "Parse" p [bytesV [], .bool true]
  return .none
def expatClose : M V := fun w s => match s.attrs (cs "self._parser") with | some p => expatEnd p w s | none => (.ok .none, s)
/-- Without a parser nothing is done. Else _target and _parser are deleted, and then the parser is told the end, with b'' and True. -/
def ExpatCloseAt (w : World) (s : S) (y : R V) : Prop := (∀ p, s.attrs (cs "self._parser") = some p → Got (DelAt "self._target" "ExpatParser" s) y fun _ s => Got (DelAt "self._parser" "ExpatParser" s) y fun _ s =>
  Got (Method "Parse" p [bytesV [], .bool true] [] w s) y fun _ s => y = (.ok .none, s)) ∧ (s.attrs (cs "self._parser") = none → y = (.ok .none, s))
theorem expatClose_iff {w s y} : ExpatCloseAt w s y ↔ y = expatClose w s := by
  refine (opt_iff (p := fun p => expatEnd p w s) (q := (.ok .none, s)) (fun p => ?_) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by unfold expatClose; cases s.attrs (cs "self._parser") <;> rfl)))
  unfold expatEnd; simp only [bind_run]
  exact got_iff (fun _ => delA_iff) fun _ _ => got_iff (fun _ => delA_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl

theorem le_ifV {β : Type} {v : V} {a a' b b' : M β} (h1 : Le a a') (h2 : Le b b') : Le (ifV v a b) (ifV v a' b') := by unfold ifV; exact le_ite h2 (le_ifM h1 h2)

/-! ### Marshaller (:447-606): the methods for one value -/
def ma (n : String) : M V := ownA n "Marshaller"
def marshInit (encoding allow_none : V) : M V := do
  puts [(cs "self.memo", .dict .nil), (cs "self.data", .none), (cs "self.encoding", encoding), (cs "self.allow_none", allow_none)]
  return .none
def noNil : X := typeX (cs "cannot marshal None unless allow_none is enabled")
def dumpNil (W : V) : M V := do ifV (← ma "self.allow_none") (do let _ ← putM W (st "<value><nil/></value>"); return .none) (raise noNil)
def DumpNilAt (W : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.allow_none" "Marshaller" y fun a => IfV a w s y (fun s => Got (PutAt W (st "<value><nil/></value>") w s) y fun _ s => y = (.ok .none, s)) fun s => y = (.error noNil, s)
theorem dumpNil_iff {W w s y} : DumpNilAt W w s y ↔ y = dumpNil W w s := by
  unfold dumpNil ma; rw [bind_run]; exact own_iff fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => put_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- Three pieces, of which the second is made after the first is written -/
def three (W : V) (a z : String) (m : M V) : M V := do let _ ← putM W (st a); let _ ← putM W (← m); let _ ← putM W (st z); return .none
def Three (W : V) (a z : String) (P : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop :=
  Got (PutAt W (st a) w s) y fun _ s => Got (P s) y fun t s => Got (PutAt W t w s) y fun _ s => Got (PutAt W (st z) w s) y fun _ s => y = (.ok .none, s)
theorem three_iff {W a z P m w s y} (h : ∀ s x, P s x ↔ x = m w s) : Three W a z P w s y ↔ y = three W a z m w s := by
  unfold three; simp only [bind_run]; exact got_iff (fun _ => put_iff) fun _ _ => got_iff (h _) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => Iff.rfl
def dumpBool (v W : V) : M V := three W "<value><boolean>" "</boolean></value>\n" (ifV v (return st "1") (return st "0"))
def DumpBoolAt (v W : V) (w : World) : S → R V → Prop := Three W "<value><boolean>" "</boolean></value>\n" (fun s x => IfV v w s x (fun s => x = (.ok (st "1"), s)) fun s => x = (.ok (st "0"), s)) w
theorem dumpBool_iff {v W w s y} : DumpBoolAt v W w s y ↔ y = dumpBool v W w s := three_iff fun _ _ => ifV_iff (a := pure (st "1")) (b := pure (st "0")) (fun _ => Iff.rfl) fun _ => Iff.rfl
def tooBig : X := builtinX "OverflowError" ["ArithmeticError"] (cs "int exceeds XML-RPC limits")
/-- `str(int(v))` -/
def intStr (v : V) : M V := match numOf v with | some i => do return .str (← numT i) | none => do return .str (← numT (← number (← call "int" [v])))
def IntStr (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ i, numOf v = some i → IsNumT i s x fun t => x = (.ok (.str t), s)) ∧
  (numOf v = none → On (w.ask "int" [v] s) x fun r s => IsNumber r s x fun i => IsNumT i s x fun t => x = (.ok (.str t), s))
theorem intStr_iff {v w s x} : IntStr v w s x ↔ x = intStr v w s := by
  refine (opt_iff (p := fun i => (do return .str (← numT i) : M V) w s) (q := (do return .str (← numT (← number (← call "int" [v]))) : M V) w s) (fun i => ?_) ?_).trans (iff_of_eq (congrArg (x = ·) ?_))
  · rw [bind_run]; exact isNumT_iff fun _ => Iff.rfl
  · simp only [bind_run, ask_run]; exact on_iff fun _ _ => isNumber_iff fun _ => isNumT_iff fun _ => Iff.rfl
  · unfold intStr; cases numOf v <;> rfl
def dumpLong (v W : V) : M V := do ifV (← cmpM .gt v (.int 2147483647)) (raise tooBig) (do ifV (← cmpM .lt v (.int (-2147483648))) (raise tooBig) (three W "<value><int>" "</int></value>\n" (intStr v)))
def DumpLongAt (v W : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .gt v (.int 2147483647) w s) y fun b s => IfV b w s y (fun s => y = (.error tooBig, s)) fun s =>
  Got (CmpAt .lt v (.int (-2147483648)) w s) y fun b s => IfV b w s y (fun s => y = (.error tooBig, s)) fun s => Three W "<value><int>" "</int></value>\n" (IntStr v w) w s y
theorem dumpLong_iff {v W w s y} : DumpLongAt v W w s y ↔ y = dumpLong v W w s := by
  unfold dumpLong; rw [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => three_iff fun _ _ => intStr_iff
def dumpDouble (v W : V) : M V := three W "<value><double>" "</double></value>\n" (do return .str (← reprM v))
def DumpDoubleAt (v W : V) (w : World) : S → R V → Prop := Three W "<value><double>" "</double></value>\n" (fun s x => Repr v w s x fun t s => x = (.ok (.str t), s)) w
theorem dumpDouble_iff {v W w s y} : DumpDoubleAt v W w s y ↔ y = dumpDouble v W w s := three_iff fun _ _ => by rw [bind_run]; exact repr_iff fun _ _ => Iff.rfl
/-- `escape(v)`, where escape is a parameter: that of the module when none is given -/
def escapeBy (f : Option V) (v : V) : M V := match f with | none => escape v | some f => if known f = true then raise (noCall f) else call "call" [f, v]
def EscapeBy (f : Option V) (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ g, f = some g → (known g = true → x = (.error (noCall g), s)) ∧ (¬known g = true → x = w.ask "call" [g, v] s)) ∧ (f = none → EscapeAt v w s x)
theorem escapeBy_iff {f v w s x} : EscapeBy f v w s x ↔ x = escapeBy f v w s := by
  refine (opt_iff (fun _ => if_iff Iff.rfl Iff.rfl) escape_iff).trans (iff_of_eq (congrArg (x = ·) ?_))
  unfold escapeBy; cases f with
  | none => rfl
  | some g => dsimp only; rw [ite_run]; rfl
def dumpUnicode (v W : V) (f : Option V) : M V := three W "<value><string>" "</string></value>\n" (escapeBy f v)
def DumpUnicodeAt (v W : V) (f : Option V) (w : World) : S → R V → Prop := Three W "<value><string>" "</string></value>\n" (EscapeBy f v w) w
theorem dumpUnicode_iff {v W f w s y} : DumpUnicodeAt v W f w s y ↔ y = dumpUnicode v W f w s := three_iff fun _ _ => escapeBy_iff
def dumpBytes (v W : V) : M V := three W "<value><base64>\n" "</base64></value>\n" (do asciiOf (← call "base64.encodebytes" [v]))
def DumpBytesAt (v W : V) (w : World) : S → R V → Prop := Three W "<value><base64>\n" "</base64></value>\n" (fun s x => On (w.ask "base64.encodebytes" [v] s) x fun e s => AsciiAt e w s x) w
theorem dumpBytes_iff {v W w s y} : DumpBytesAt v W w s y ↔ y = dumpBytes v W w s := three_iff fun _ _ => by rw [bind_run, ask_run]; exact on_iff fun _ _ => ascii_iff
def dumpDatetime (v W : V) : M V := three W "<value><dateTime.iso8601>" "</dateTime.iso8601></value>\n" (strftime v)
def DumpDatetimeAt (v W : V) (w : World) : S → R V → Prop := Three W "<value><dateTime.iso8601>" "</dateTime.iso8601></value>\n" (StrftimeAt v w) w
theorem dumpDatetime_iff {v W w s y} : DumpDatetimeAt v W w s y ↔ y = dumpDatetime v W w s := three_iff fun _ _ => strftime_iff

/-! ### The memo -/
def memoOf (v : V) : M (List (V × V)) := match pairsOf v with | some l => return l | none => raise badShape
def dictV (l : List (V × V)) : V := .dict (V.list (l.map fun p => V.list [p.1, p.2]))
/-- `if i in self.memo: raise ...`, `self.memo[i] = None` -/
def enter (what : String) (i : Int) : M V := do
  let l ← memoOf (← ma "self.memo")
  if (l.map Prod.fst).contains (V.int i) = true then raise (typeX (cs what)) else do set "self.memo" (dictV (l ++ [(V.int i, V.none)])); return .none
/-- The memo has not i yet, and gets it with None; or it is an error, and nothing changes. -/
def Enter (what : String) (i : Int) (s : S) (x : R V) : Prop := Own s "self.memo" "Marshaller" x fun m => (∀ l, pairsOf m = some l → ((∃ p ∈ l, p.1 = V.int i) → x = (.error (typeX (cs what)), s)) ∧
  (¬(∃ p ∈ l, p.1 = V.int i) → x = (.ok .none, s.put [(cs "self.memo", dictV (l ++ [(V.int i, V.none)]))]))) ∧ (pairsOf m = none → x = (.error badShape, s))
theorem has_iff {l : List (V × V)} {i : Int} : (∃ p ∈ l, p.1 = V.int i) ↔ (l.map Prod.fst).contains (V.int i) = true := by simp
theorem enter_iff {t i w s x} : Enter t i s x ↔ x = enter t i w s := by
  unfold enter ma; rw [bind_run]
  refine own_iff fun m => (opt_iff (p := fun l => (if (l.map Prod.fst).contains (V.int i) = true then raise (typeX (cs t)) else do set "self.memo" (dictV (l ++ [(V.int i, V.none)])); return .none : M V) w s) (q := (.error badShape, s))
    (fun l => ?_) Iff.rfl).trans (iff_of_eq (congrArg (x = ·) ?_))
  · rw [has_iff, ite_run]; exact if_iff Iff.rfl Iff.rfl
  · rw [bind_run]; unfold memoOf; cases pairsOf m <;> rfl
def keyX (i : Int) : X := builtinX "KeyError" ["LookupError"] (Bd.num i)
/-- `del self.memo[i]` -/
def leave (i : Int) : M V := do
  let l ← memoOf (← ma "self.memo")
  if (l.map Prod.fst).contains (V.int i) = true then do set "self.memo" (dictV (l.filter fun p => p.1 ≠ V.int i)); return .none else raise (keyX i)
def Leave (i : Int) (s : S) (x : R V) : Prop := Own s "self.memo" "Marshaller" x fun m => (∀ l, pairsOf m = some l → ((∃ p ∈ l, p.1 = V.int i) → x = (.ok .none, s.put [(cs "self.memo", dictV (l.filter fun p => p.1 ≠ V.int i))])) ∧
  (¬(∃ p ∈ l, p.1 = V.int i) → x = (.error (keyX i), s))) ∧ (pairsOf m = none → x = (.error badShape, s))
theorem leave_iff {i w s x} : Leave i s x ↔ x = leave i w s := by
  unfold leave ma; rw [bind_run]
  refine own_iff fun m => (opt_iff (p := fun l => (if (l.map Prod.fst).contains (V.int i) = true then do set "self.memo" (dictV (l.filter fun p => p.1 ≠ V.int i)); return .none else raise (keyX i) : M V) w s) (q := (.error badShape, s))
    (fun l => ?_) Iff.rfl).trans (iff_of_eq (congrArg (x = ·) ?_))
  · rw [has_iff, ite_run]; exact if_iff Iff.rfl Iff.rfl
  · rw [bind_run]; unfold memoOf; cases pairsOf m <;> rfl

/-! ### Arrays, structs and instances, where D is `self.__dump` -/
def dumpArray (D : V → V → M V) (n : Nat) (v W : V) : M V := do
  let i ← number (← call "id" [v])
  let _ ← enter "cannot marshal recursive sequences" i
  let _ ← putM W (st "<value><array><data>\n")
  let _ ← forV v (fun x => D x W) n
  let _ ← putM W (st "</data></array></value>\n")
  leave i
def DumpArrayAt (DAt : V → V → World → S → R V → Prop) (n : Nat) (v W : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "id" [v] s) y fun i s => IsNumber i s y fun i =>
  Got (Enter "cannot marshal recursive sequences" i s) y fun _ s => Got (PutAt W (st "<value><array><data>\n") w s) y fun _ s => Got (ForV v (fun x => DAt x W w) n w s) y fun _ s =>
  Got (PutAt W (st "</data></array></value>\n") w s) y fun _ s => Leave i s y
theorem dumpArray_iff {DAt D n v W w s y} (h : ∀ x s z, DAt x W w s z ↔ z = D x W w s) : DumpArrayAt DAt n v W w s y ↔ y = dumpArray D n v W w s := by
  unfold dumpArray; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isNumber_iff fun _ => got_iff (fun _ => enter_iff) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => forV_iff h) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => leave_iff
/-- `v.items()` -/
def itemsM (v : V) : M V := match pairsOf v with | some l => return V.list (l.map fun p => Dt.tupleV [p.1, p.2]) | none => method "items" v []
def ItemsAt (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ l, pairsOf v = some l → x = (.ok (V.list (l.map fun p => Dt.tupleV [p.1, p.2])), s)) ∧ (pairsOf v = none → Method "items" v [] [] w s x)
theorem items_iff {v w s x} : ItemsAt v w s x ↔ x = itemsM v w s := (opt_iff (fun _ => Iff.rfl) method_iff).trans (iff_of_eq (congrArg (x = ·) (by unfold itemsM; cases pairsOf v <;> rfl)))
def noKey : X := typeX (cs "dictionary key must be string")
def nameTag (W e : V) : M V := do putM W (.str (cs "<name>" ++ (← pctM strM e) ++ cs "</name>\n"))
def NameTag (W e : V) (w : World) (s : S) (x : R V) : Prop := Dt.PctAt (fun v K => Str v w s x K) e s x fun t s => PutAt W (.str (cs "<name>" ++ t ++ cs "</name>\n")) w s x
theorem nameTag_iff {W e w s x} : NameTag W e w s x ↔ x = nameTag W e w s := by unfold nameTag; rw [bind_run]; exact pctM_iff (f := strM) (F := fun v K => Str v w s x K) (fun _ _ _ h => str_iff h) fun _ _ => put_iff
def member (D : V → V → M V) (W : V) (f : Option V) (p : V) : M V := do
  let (k, v) ← duoM p
  let _ ← putM W (st "<member>\n")
  isA (isStr k) k (cls "str") (do
    let _ ← nameTag W (← escapeBy f k)
    let _ ← D v W
    putM W (st "</member>\n")) (raise noKey)
/-- <member> is written before the key is looked at. -/
def MemberAt (DAt : V → V → World → S → R V → Prop) (W : V) (f : Option V) (p : V) (w : World) (s : S) (y : R V) : Prop := IsDuo p s y fun k v => Got (PutAt W (st "<member>\n") w s) y fun _ s =>
  IsA (isStr k) k (cls "str") w s y (fun s => Got (EscapeBy f k w s) y fun e s => Got (NameTag W e w s) y fun _ s => Got (DAt v W w s) y fun _ s => PutAt W (st "</member>\n") w s y) fun s => y = (.error noKey, s)
theorem member_iff {DAt D W f p w s y} (h : ∀ x s z, DAt x W w s z ↔ z = D x W w s) : MemberAt DAt W f p w s y ↔ y = member D W f p w s := by
  unfold member; rw [bind_run]
  refine isDuo_iff fun k v => ?_
  dsimp only; rw [bind_run]
  refine got_iff (fun _ => put_iff) fun _ _ => isA_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]; exact got_iff (fun _ => escapeBy_iff) fun _ _ => got_iff (fun _ => nameTag_iff) fun _ _ => got_iff (h _ _) fun _ _ => put_iff
def dumpStruct (D : V → V → M V) (n : Nat) (v W : V) (f : Option V) : M V := do
  let i ← number (← call "id" [v])
  let _ ← enter "cannot marshal recursive dictionaries" i
  let _ ← putM W (st "<value><struct>\n")
  let _ ← forV (← itemsM v) (member D W f) n
  let _ ← putM W (st "</struct></value>\n")
  leave i
def DumpStructAt (DAt : V → V → World → S → R V → Prop) (n : Nat) (v W : V) (f : Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "id" [v] s) y fun i s => IsNumber i s y fun i =>
  Got (Enter "cannot marshal recursive dictionaries" i s) y fun _ s => Got (PutAt W (st "<value><struct>\n") w s) y fun _ s => Got (ItemsAt v w s) y fun l s => Got (ForV l (fun p => MemberAt DAt W f p w) n w s) y fun _ s =>
  Got (PutAt W (st "</struct></value>\n") w s) y fun _ s => Leave i s y
theorem dumpStruct_iff {DAt D n v W f w s y} (h : ∀ x s z, DAt x W w s z ↔ z = D x W w s) : DumpStructAt DAt n v W f w s y ↔ y = dumpStruct D n v W f w s := by
  unfold dumpStruct; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isNumber_iff fun _ => got_iff (fun _ => enter_iff) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => items_iff) fun _ _ => got_iff (fun _ => forV_iff fun _ _ _ => member_iff h) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => leave_iff
def classOf (v : V) : M V := if typed v = true then return .meth (kindOf v) else call ".__class__" [v]
def ClassOfAt (v : V) (w : World) (s : S) (x : R V) : Prop := (typed v = true → x = (.ok (.meth (kindOf v)), s)) ∧ (¬typed v = true → x = w.ask ".__class__" [v] s)
theorem classOf_iff {v w s x} : ClassOfAt v w s x ↔ x = classOf v w s := by unfold classOf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def dumpInstance (D : V → V → M V) (n : Nat) (v W : V) : M V := do
  let c ← classOf v
  if c = cls "DateTime" ∨ c = cls "Binary" then do
    set "self.write" W
    let _ ← call "encode" [v, me]
    let _ ← delA "self.write" "Marshaller"
    return .none
  else do
    let d ← method ".__dict__" v []
    let _ ← through "self.dump_struct" [d, W] (dumpStruct D n d W none)
    return .none
/-- A DateTime or Binary writes itself, by self.write, which is there only then. Of another thing its __dict__ is written by self.dump_struct, which is that of this class or the own one of a subclass. -/
def DumpInstanceAt (DAt : V → V → World → S → R V → Prop) (n : Nat) (v W : V) (w : World) (s : S) (y : R V) : Prop := Got (ClassOfAt v w s) y fun c s =>
  (c = cls "DateTime" ∨ c = cls "Binary" → On (w.ask "encode" [v, me] (s.put [(cs "self.write", W)])) y fun _ s => Got (DelAt "self.write" "Marshaller" s) y fun _ s => y = (.ok .none, s)) ∧
  (¬(c = cls "DateTime" ∨ c = cls "Binary") → Got (Method ".__dict__" v [] [] w s) y fun d s => Got (fun z => Through "self.dump_struct" [d, W] w s z (DumpStructAt DAt n d W none w · z)) y fun _ s => y = (.ok .none, s))
theorem dumpInstance_iff {DAt D n v W w s y} (h : ∀ x s z, DAt x W w s z ↔ z = D x W w s) : DumpInstanceAt DAt n v W w s y ↔ y = dumpInstance D n v W w s := by
  unfold dumpInstance; rw [bind_run]
  refine got_iff (fun _ => classOf_iff) fun _ _ => ?_
  rw [ite_run]; simp only [bind_run]
  exact if_iff (on_iff fun _ _ => got_iff (fun _ => delA_iff) fun _ _ => Iff.rfl) (got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => through_iff fun _ => dumpStruct_iff h) fun _ _ => Iff.rfl)

/-! ### __dump and dumps -/
inductive Way | nil | bool | long | double | unicode | bytes | array | struct | datetime | instance
/-- `dispatch`, by the names of the classes -/
def wayOf (c : V) : Option Way := match c with
  | .meth n => (([("NoneType", .nil), ("bool", .bool), ("int", .long), ("float", .double), ("str", .unicode), ("bytes", .bytes), ("bytearray", .bytes), ("tuple", .array), ("list", .array), ("dict", .struct), ("datetime", .datetime), ("DateTime", .instance), ("Binary", .instance)] : List (String × Way)).map
      fun x => (cs x.1, x.2)).lookup n
  | _ => none
def go (D : V → V → M V) (n : Nat) (v W : V) : Way → M V
  | .nil => dumpNil W | .bool => dumpBool v W | .long => dumpLong v W | .double => dumpDouble v W | .unicode => dumpUnicode v W none | .bytes => dumpBytes v W
  | .array => dumpArray D n v W | .struct => dumpStruct D n v W none | .datetime => dumpDatetime v W | .instance => dumpInstance D n v W
def GoAt (DAt : V → V → World → S → R V → Prop) (n : Nat) (v W : V) (w : World) (s : S) (y : R V) : Way → Prop
  | .nil => DumpNilAt W w s y | .bool => DumpBoolAt v W w s y | .long => DumpLongAt v W w s y | .double => DumpDoubleAt v W w s y | .unicode => DumpUnicodeAt v W none w s y | .bytes => DumpBytesAt v W w s y
  | .array => DumpArrayAt DAt n v W w s y | .struct => DumpStructAt DAt n v W none w s y | .datetime => DumpDatetimeAt v W w s y | .instance => DumpInstanceAt DAt n v W w s y
theorem go_iff {DAt D n v W w s y} (h : ∀ x s z, DAt x W w s z ↔ z = D x W w s) : ∀ m, GoAt DAt n v W w s y m ↔ y = go D n v W m w s
  | .nil => dumpNil_iff | .bool => dumpBool_iff | .long => dumpLong_iff | .double => dumpDouble_iff | .unicode => dumpUnicode_iff | .bytes => dumpBytes_iff
  | .array => dumpArray_iff h | .struct => dumpStruct_iff h | .datetime => dumpDatetime_iff | .instance => dumpInstance_iff h
def typeM (v : V) : M V := if typed v = true then return .meth (kindOf v) else call "type" [v]
def TypeAt (v : V) (w : World) (s : S) (x : R V) : Prop := (typed v = true → x = (.ok (.meth (kindOf v)), s)) ∧ (¬typed v = true → x = w.ask "type" [v] s)
theorem type_iff {v w s x} : TypeAt v w s x ↔ x = typeM v w s := by unfold typeM; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `raise TypeError("cannot marshal %s objects" % type(value))` -/
def cannot {β : Type} (v : V) : M β := do raise (typeX (cs "cannot marshal " ++ ((← strM (← typeM v)) ++ cs " objects")))
def CannotAt (v : V) (w : World) (s : S) (y : R V) : Prop := Got (TypeAt v w s) y fun c s => Str c w s y fun t s => y = (.error (typeX (cs "cannot marshal " ++ (t ++ cs " objects"))), s)
theorem cannot_iff {v w s y} : CannotAt v w s y ↔ y = cannot v w s := by unfold cannot; simp only [bind_run]; exact got_iff (fun _ => type_iff) fun _ _ => str_iff fun _ _ => Iff.rfl
/-- `Marshaller.__dump`; n is a bound for the depth and for the turns of a loop over an object. -/
def dumpM : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | n + 1, v, W => do
    match wayOf (← typeM v) with
    | some m => go (dumpM n) n v W m
    | none => do ifV (← call "hasattr" [v, st "__dict__"]) (do
        let _ ← forV (← call ".__mro__" [← typeM v]) (fun c => if (wayOf c).isSome = true then cannot v else return .none) n
        dumpInstance (dumpM n) n v W) (cannot v)
/-- The method of the exact type of v. When that has none, v needs a __dict__, and no class of its mro may have one; then it is written as an instance. -/
def DumpAt : Nat → V → V → World → S → R V → Prop
  | 0, _, _, _, s, y => y = (.error fuelX, s)
  | n + 1, v, W, w, s, y => Got (TypeAt v w s) y fun c s => (∀ m, wayOf c = some m → GoAt (DumpAt n) n v W w s y m) ∧ (wayOf c = none → On (w.ask "hasattr" [v, st "__dict__"] s) y fun h s => IfV h w s y
      (fun s => Got (TypeAt v w s) y fun t s => On (w.ask ".__mro__" [t] s) y fun l s => Got (ForV l (fun c s x => ((wayOf c).isSome = true → CannotAt v w s x) ∧ (¬(wayOf c).isSome = true → x = (.ok .none, s))) n w s) y fun _ s => DumpInstanceAt (DumpAt n) n v W w s y)
      fun s => CannotAt v w s y)
theorem dump_iff {w} : ∀ {n v W s y}, DumpAt n v W w s y ↔ y = dumpM n v W w s
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, v, W, s, y => by
    unfold DumpAt dumpM; rw [bind_run]
    refine got_iff (fun _ => type_iff) fun c s => (opt_iff (go_iff fun _ _ _ => dump_iff) (on_iff fun _ _ => ifV_iff (a := do
        let _ ← forV (← call ".__mro__" [← typeM v]) (fun c => if (wayOf c).isSome = true then cannot v else return .none) n
        dumpInstance (dumpM n) n v W) (fun _ => ?_) fun _ => cannot_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
    · simp only [bind_run]
      exact got_iff (fun _ => type_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => forV_iff fun _ _ _ => by rw [ite_run]; exact if_iff cannot_iff Iff.rfl) fun _ _ => dumpInstance_iff fun _ _ _ => dump_iff
    · cases wayOf c <;> rfl
def noItem (i : Nat) (v : V) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (kindOf v ++ cs " found"))))
/-- The texts at the head of a list, and the rest -/
def texts : List V → List T × List V | .str t :: l => let r := texts l; (t :: r.1, r.2) | l => ([], l)
/-- `"".join(l)` -/
def joinM (l : List V) : M V := match texts l with
  | (ts, []) => return .str ts.flatten
  | (ts, v :: _) => if typed v = true then raise (noItem ts.length v) else call "join" [st "", V.list l]
/-- A list of texts gives them one behind the other. The first thing that is no text is an error with its place and class, or, when it is an object, which may be a subclass of str, a call. -/
def JoinAt (l : List V) (w : World) (s : S) (x : R V) : Prop := (∀ ts : List T, l = ts.map V.str → x = (.ok (.str ts.flatten), s)) ∧ ∀ (ts : List T) v r, l = ts.map V.str ++ v :: r → (∀ t, v ≠ .str t) →
  (typed v = true → x = (.error (noItem ts.length v), s)) ∧ (¬typed v = true → x = w.ask "join" [st "", V.list l] s)
theorem texts_all : ∀ ts : List T, texts (ts.map V.str) = (ts, []) | [] => rfl | t :: ts => by simp [texts, texts_all ts]
theorem texts_some {v : V} {r} (h : ∀ t, v ≠ .str t) : ∀ ts : List T, texts (ts.map V.str ++ v :: r) = (ts, v :: r)
  | [] => by cases v <;> first | rfl | exact absurd rfl (h _)
  | t :: ts => by simp [texts, texts_some h ts]
theorem texts_split : ∀ l : List V, (∃ ts : List T, l = ts.map V.str) ∨ ∃ (ts : List T) (v : V) (r : List V), l = ts.map V.str ++ v :: r ∧ ∀ t, v ≠ .str t
  | [] => .inl ⟨[], rfl⟩
  | v :: l => by
    by_cases h : ∃ t, v = .str t
    · obtain ⟨t, rfl⟩ := h
      rcases texts_split l with ⟨ts, rfl⟩ | ⟨ts, v, r, rfl, k⟩
      · exact .inl ⟨t :: ts, rfl⟩
      · exact .inr ⟨t :: ts, v, r, rfl, k⟩
    · exact .inr ⟨[], v, l, rfl, fun t e => h ⟨t, e⟩⟩
theorem join_iff {l w s x} : JoinAt l w s x ↔ x = joinM l w s := by
  unfold joinM
  rcases texts_split l with ⟨ts, rfl⟩ | ⟨ts, v, r, rfl, k⟩
  · rw [texts_all]
    refine ⟨fun q => q.1 ts rfl, fun q => ⟨fun us e => ?_, fun us v r e h => ?_⟩⟩
    · have := texts_all us; rw [← e, texts_all] at this; cases this; exact q
    · have := texts_some (r := r) h us; rw [← e, texts_all] at this; cases this
  · rw [texts_some k]; dsimp only; rw [ite_run]
    refine Iff.trans (b := (typed v = true → x = (.error (noItem ts.length v), s)) ∧ (¬typed v = true → x = w.ask "join" [st "", V.list (ts.map V.str ++ v :: r)] s)) ?_ (if_iff Iff.rfl Iff.rfl)
    refine ⟨fun q => q.2 ts v r rfl k, fun q => ⟨fun us e => ?_, fun us v' r' e h => ?_⟩⟩
    · have := texts_all us; rw [← e, texts_some k] at this; cases this
    · have := texts_some (r := r') h us; rw [← e, texts_some k] at this; cases this; exact q
def outList : M (List V) := fun _ s => match (s.attrs (cs "out")).bind V.members with | some l => (.ok l, s) | none => (.error badShape, s)
def faultDict (c t : V) : V := dictV [(st "faultCode", c), (st "faultString", t)]
def writeAll (n : Nat) (values : V) : M V := isA false values (cls "Fault") (do
    let _ ← putM outW (st "<fault>\n")
    let c ← method ".faultCode" values []
    let t ← method ".faultString" values []
    let _ ← dumpM n (faultDict c t) outW
    putM outW (st "</fault>\n")) (do
    let _ ← putM outW (st "<params>\n")
    let _ ← forV values (fun v => do let _ ← putM outW (st "<param>\n"); let _ ← dumpM n v outW; putM outW (st "</param>\n")) n
    putM outW (st "</params>\n"))
def dumps (n : Nat) (values : V) : M V := do set "out" .nil; let _ ← writeAll n values; joinM (← outList)
/-- A Fault is a dict of its faultCode and faultString, between <fault> and </fault>; the members of anything else are each in <param>, all between <params> and </params>. -/
def WriteAllAt (n : Nat) (values : V) (w : World) (s : S) (y : R V) : Prop := IsA false values (cls "Fault") w s y
  (fun s => Got (PutAt outW (st "<fault>\n") w s) y fun _ s => Got (Method ".faultCode" values [] [] w s) y fun c s => Got (Method ".faultString" values [] [] w s) y fun t s =>
    Got (DumpAt n (dictV [(st "faultCode", c), (st "faultString", t)]) outW w s) y fun _ s => PutAt outW (st "</fault>\n") w s y)
  fun s => Got (PutAt outW (st "<params>\n") w s) y fun _ s => Got (ForV values (fun v s x => Got (PutAt outW (st "<param>\n") w s) x fun _ s => Got (DumpAt n v outW w s) x fun _ s => PutAt outW (st "</param>\n") w s x) n w s) y fun _ s => PutAt outW (st "</params>\n") w s y
/-- out is a new empty list; the answer is what it has in the end, one behind the other. -/
def DumpsAt (n : Nat) (values : V) (w : World) (s : S) (y : R V) : Prop := Got (WriteAllAt n values w (s.put [(cs "out", .nil)])) y fun _ s =>
  (∀ l, (s.attrs (cs "out")).bind V.members = some l → JoinAt l w s y) ∧ ((s.attrs (cs "out")).bind V.members = none → y = (.error badShape, s))
theorem writeAll_iff {n v w s y} : WriteAllAt n v w s y ↔ y = writeAll n v w s := by
  refine isA_iff (fun _ => ?_) fun _ => ?_ <;> simp only [bind_run]
  · exact got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => dump_iff) fun _ _ => put_iff
  · exact got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => forV_iff fun _ _ _ => by simp only [bind_run]; exact got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => dump_iff) fun _ _ => put_iff) fun _ _ => put_iff
theorem dumps_iff {n v w s y} : DumpsAt n v w s y ↔ y = dumps n v w s := by
  unfold dumps; simp only [bind_run, set_run_, then_ok]
  refine got_iff (fun _ => writeAll_iff) fun _ s => (opt_iff (p := fun l => joinM l w s) (q := (.error badShape, s)) (fun _ => join_iff) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold outList; cases (s.attrs (cs "out")).bind V.members <;> rfl

/-! ### When n is enough, a greater one changes nothing -/
theorem member_le {D D' : V → V → M V} {W f} (h : ∀ v W, Le (D v W) (D' v W)) (p) : Le (member D W f p) (member D' W f p) := by
  unfold member isA
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => by
    have k : ∀ k v : V, Le (do let _ ← nameTag W (← escapeBy f k); let _ ← D v W; putM W (st "</member>\n")) (do let _ ← nameTag W (← escapeBy f k); let _ ← D' v W; putM W (st "</member>\n")) :=
      fun _ v => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (h _ _) fun _ => le_refl _
    exact le_ite (le_ite (k _ _) (le_refl _)) (le_bind (le_refl _) fun _ => le_ite (k _ _) (le_refl _))
theorem struct_le {D D' : V → V → M V} {n v W f} (h : ∀ v W, Le (D v W) (D' v W)) : Le (dumpStruct D n v W f) (dumpStruct D' (n + 1) v W f) :=
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forV_le (member_le h)) fun _ => le_refl _
theorem array_le {D D' : V → V → M V} {n v W} (h : ∀ v W, Le (D v W) (D' v W)) : Le (dumpArray D n v W) (dumpArray D' (n + 1) v W) :=
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forV_le fun _ => h _ _) fun _ => le_refl _
theorem le_through {n a} {m m' : M V} (h : Le m m') : Le (through n a m) (through n a m') := fun w s q => by
  unfold through at q ⊢; split
  · rfl
  · rename_i e; rw [if_neg e] at q; exact h w s q
theorem instance_le {D D' : V → V → M V} {n v W} (h : ∀ v W, Le (D v W) (D' v W)) : Le (dumpInstance D n v W) (dumpInstance D' (n + 1) v W) :=
  le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_through (struct_le h)) fun _ => le_refl _)
theorem go_le {D D' : V → V → M V} {n v W} (h : ∀ v W, Le (D v W) (D' v W)) : ∀ m, Le (go D n v W m) (go D' (n + 1) v W m)
  | .nil => le_refl (dumpNil W) | .bool => le_refl (dumpBool v W) | .long => le_refl (dumpLong v W) | .double => le_refl (dumpDouble v W) | .unicode => le_refl (dumpUnicode v W none) | .bytes => le_refl (dumpBytes v W)
  | .array => array_le h | .struct => struct_le h | .datetime => le_refl (dumpDatetime v W) | .instance => instance_le h
def overMro (v : V) (n : Nat) : M V := do forV (← call ".__mro__" [← typeM v]) (fun c => if (wayOf c).isSome = true then cannot v else return .none) n
theorem overMro_le (v n) : Le (overMro v n) (overMro v (n + 1)) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => forV_le fun _ => le_refl _
def stepM (D : V → V → M V) (n : Nat) (v W : V) : Option Way → M V
  | some m => go D n v W m
  | none => do ifV (← call "hasattr" [v, st "__dict__"]) (do let _ ← overMro v n; dumpInstance D n v W) (cannot v)
theorem step_le {D D' : V → V → M V} {n v W} (h : ∀ v W, Le (D v W) (D' v W)) : ∀ o, Le (stepM D n v W o) (stepM D' (n + 1) v W o)
  | some m => go_le h m
  | none => le_bind (le_refl _) fun _ => le_ifV (le_bind (overMro_le v n) fun _ => instance_le h) (le_refl _)
theorem dumpM_step (n v W) : dumpM (n + 1) v W = (do stepM (dumpM n) n v W (wayOf (← typeM v))) := by
  funext w s
  rw [bind_run]; unfold dumpM; rw [bind_run]
  congr 1; funext c s
  cases wayOf c with
  | some m => rfl
  | none => simp only [stepM, overMro, bind_run]; congr 1; funext a s; congr 1; funext w s; simp only [bind_run, then_then]
theorem dump_le : ∀ n v W, Le (dumpM n v W) (dumpM (n + 1) v W)
  | 0, _, _ => le_none _
  | n + 1, v, W => by rw [dumpM_step, dumpM_step]; exact le_bind (le_refl _) fun _ => step_le (dump_le n) _
theorem dumps_le (n v) : Le (dumps n v) (dumps (n + 1) v) := by
  unfold dumps writeAll isA
  have a := fun v => dump_le n v outW
  have k1 : Le (do let _ ← putM outW (st "<fault>\n"); let c ← method ".faultCode" v []; let t ← method ".faultString" v []; let _ ← dumpM n (faultDict c t) outW; putM outW (st "</fault>\n"))
      (do let _ ← putM outW (st "<fault>\n"); let c ← method ".faultCode" v []; let t ← method ".faultString" v []; let _ ← dumpM (n + 1) (faultDict c t) outW; putM outW (st "</fault>\n")) :=
    le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (a _) fun _ => le_refl _
  refine le_bind (le_refl _) fun _ => le_bind ?_ fun _ => le_refl _
  have k2 : Le (do let _ ← putM outW (st "<params>\n"); let _ ← forV v (fun v => do let _ ← putM outW (st "<param>\n"); let _ ← dumpM n v outW; putM outW (st "</param>\n")) n; putM outW (st "</params>\n"))
      (do let _ ← putM outW (st "<params>\n"); let _ ← forV v (fun v => do let _ ← putM outW (st "<param>\n"); let _ ← dumpM (n + 1) v outW; putM outW (st "</param>\n")) (n + 1); putM outW (st "</params>\n")) :=
    le_bind (le_refl _) fun _ => le_bind (forV_le fun _ => le_bind (le_refl _) fun _ => le_bind (a _) fun _ => le_refl _) fun _ => le_refl _
  exact le_ite (le_ite k1 k2) (le_bind (le_refl _) fun _ => le_ite k1 k2)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
