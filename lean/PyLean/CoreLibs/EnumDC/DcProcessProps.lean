import PyLean.CoreLibs.EnumDC.DcProcess
import PyLean.CoreLibs.EnumDC.DcSlotsProps

/-!
`_process_class` (Lib/dataclasses.py:1002-1250, CPython 3.15.2): every outcome of the whole body, phase by phase, each
phase run from the state the one before left, with the exact intermediate values it hands on; then every phase in terms
of the operations of `DcEnv`, `AnnEnv`, `SlotsEnv`, `FnHeap` and `PcEnv` and of the reviewed helpers it calls (`addFn`,
`funcBuilderInit`, `dcTupleStr`, `isKwOnly`, `hashSetNone`, `hashException`, `makeAnnotateFunction`, `fieldNamesOf`,
`addSlots`, `truthOf`, `fmtS`, `dcGetattrDflt`, `hasattrS`). Scope: that of `DcProcess.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- One step's result: its exception goes out with its state; a value and a state go to the rest. Every phase below
is stated through it. -/
def thenR {α β : Type} (r : EStateM.Result PyExc σ α) (k : α → σ → EStateM.Result PyExc σ β) :
    EStateM.Result PyExc σ β :=
  match r with
  | .error e s1 => .error e s1
  | .ok a s1 => k a s1

/-- The whole body, :1002-1250, every outcome: `globals` (:1010-1018); `__dataclass_params__` set to a new
`_DataclassParams` of the ten arguments in order (:1020-1023); the walk over `cls.__mro__[-1:0:-1]` from empty fields,
`any_frozen_base = False`, `all_frozen_bases = None`, no dataclass base (:1029-1046, each base's `__dataclass_fields__.values()` iterated live, `valuesSrc`); the `FORWARDREF` annotations
(:1057-1058); `sys.modules['dataclasses']` (:1066); the annotation loop from the argument `kw_only` and no `KW_ONLY`
seen (:1067-1083); the class-attribute loop over its fields, starting from the bases' fields (:1085-1102); the stray
`Field` scan, a dict iterator over the class namespace made from the state then, each step reading it live (:1105-1107); the inheritance checks (:1110-1119);
`__dataclass_fields__` set to a new dict object `fd` of the fields (:1123); `has_explicit_hash` read from the namespace
after that (:1130-1132); `order and not eq` (:1136-1137); the init fields of `fd.values()`, a dict iterator over `fd`
made from the state then (after the metaclass `__setattr__` that got it and the `__bool__`s), each step reading `fd` as
the state of that step holds it, then the two tuples of `_fields_in_init_order` (:1142-1145); a new `_FuncBuilder(globals)` (:1147) through `__init__` (:1149-1165, `'self' in fd` read after the
`hasattr`); `__replace__` (:1167); the real fields of `fd.values()`, iterated the same way from the state after that
store (:1171); `__repr__`, `__eq__`, the ordering methods (:1173-1216); the frozen
methods when `frozen` is true (:1218-1219); `__hash__` (:1222-1227); `add_fns_to_class` (:1230); `__doc__`
(:1232-1235); `__match_args__` over the first tuple (:1237-1240); the slots step, `_add_slots` given `fd` itself
(:1243-1246);
`abc.update_abstractmethods` on the class it gave, whose result is dropped (:1248); that class returned (:1250). The
first exception goes out with its state. -/
def ProcessClassWhole (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) : Prop :=
  ∀ (cls i r q o u z m k sl w : O) (s : σ),
    processClassS E A F X P cls i r q o u z m k sl w s =
      thenR (pcGlobals E X P cls s) fun g s1 =>
      thenR (pcParams E P cls [i, r, q, o, u, z, m, k, sl, w] s1) fun _ s2 =>
      thenR (mroWalk E A X (basesRev A cls) ⟨[], P.falseO, E.noneO, false⟩ s2) fun acc s3 =>
      thenR (pcAnns E A cls s3) fun anns s4 =>
      thenR (P.modGet (E.ofStr "dataclasses".toList) s4) fun dcm s5 =>
      thenR (scanLoop E A P cls dcm anns k false s5) fun own s6 =>
      thenR (cleanupLoop E X P cls acc.fields own s6) fun fields s7 =>
      thenR (strayLoop E X P anns cls (dictFuel (X.clsIter s7 cls)) (X.clsIter s7 cls) s7) fun _ s8 =>
      thenR (inheritCheck E P acc z s8) fun _ s9 =>
      let fd := (X.mkDict fields s9).1
      thenR (E.setattr cls "__dataclass_fields__".toList fd (X.mkDict fields s9).2) fun _ s10 =>
      thenR (orderCheck E o q s10) fun _ s11 =>
      thenR (valuesSrc E fd s11) fun src1 s11' =>
      thenR (allInitFields E A P src1.fuel src1 s11') fun all s12 =>
      thenR (stdInitFields E all s12) fun std s13 =>
      thenR (kwInitFields E all s13) fun kw s14 =>
      thenR (pcInit E P cls i z sl fd all std kw (funcBuilderInit g) s14) fun fb1 s15 =>
      thenR (setNewAttr E X cls "__replace__".toList P.replaceO s15) fun _ s16 =>
      thenR (valuesSrc E fd s16) fun src2 s16' =>
      thenR (realFieldsS E P src2.fuel src2 s16') fun fl s17 =>
      thenR (pcRepr E P r fl fb1 s17) fun fb2 s18 =>
      thenR (pcEq E P q fl fb2 s18) fun fb3 s19 =>
      thenR (pcOrder E P o fl fb3 s19) fun fb4 s20 =>
      thenR (truthOf E z s20) fun bz s21 =>
      thenR ((if bz then frozenSetDelAttr E P cls fl fb4 else pure fb4) s21) fun fb5 s22 =>
      thenR (pcHash E P cls u q z (explicitHashS E P (X.clsDict s10 cls)) fl fb5 s22) fun fb6 s23 =>
      thenR (addFnsToClass E A F X P fb6 cls s23) fun _ s24 =>
      thenR (pcDoc E P cls s24) fun _ s25 =>
      thenR (pcMatchArgs E X P cls m std s25) fun _ s26 =>
      thenR (pcSlots E A X cls z sl w fd s26) fun c s27 =>
      thenR (P.updateAbstract c s27) fun _ s28 => .ok c s28

/-- The phases up to the checks, :1008-1137. -/
def ProcessClassFront (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) : Prop :=
  -- :1010-1018
  (∀ (cls : O) (s : σ), pcGlobals E X P cls s =
    thenR (E.getattr cls "__module__".toList s) fun mo s1 =>
      thenR (P.modIn mo s1) fun b s2 =>
        if b then
          thenR (E.getattr cls "__module__".toList s2) fun mo' s3 =>
            thenR (P.modGet mo' s3) fun md s4 => E.getattr md "__dict__".toList s4
        else .ok (X.mkDict [] s2).1 (X.mkDict [] s2).2) ∧
  -- :1020-1023
  (∀ (cls : O) (args : List O) (s : σ), pcParams E P cls args s =
    E.setattr cls "__dataclass_params__".toList (P.newParams args s).1 (P.newParams args s).2) ∧
  -- :1034, `cls.__mro__[-1:0:-1]`
  (∀ (c b1 b2 ob : O), A.mro c = [c, b1, b2, ob] → basesRev A c = [ob, b2, b1]) ∧
  (∀ (c : O), basesRev A c = ((A.mro c).drop 1).reverse) ∧
  -- :1040-1041
  (∀ (fuel : Nat) (acc : IDict O) (src : VSrc σ O O) (s : σ), putByName E X fuel acc src s =
    thenR (src.next s) fun o s0 =>
      match o with
      | none => .ok acc s0
      | some (f, src') =>
        match fuel with
        | 0 => .error .modelFuel s0
        | n + 1 => thenR (E.getattr f "name".toList s0) fun nm s1 => putByName E X n (dictPut acc (X.keyOf nm) f) src' s1) ∧
  -- :1034-1046
  (∀ (acc : MroAcc O) (s : σ), mroWalk E A X [] acc s = .ok acc s) ∧
  (∀ (b : O) rest (acc : MroAcc O) (s : σ), mroWalk E A X (b :: rest) acc s =
    thenR (dcGetattrDflt E b "__dataclass_fields__".toList s) fun bf s1 =>
      if E.isNone (bf.getD E.noneO) then mroWalk E A X rest acc s1 else
      thenR (valuesSrc E (bf.getD E.noneO) s1) fun src s2 =>
        thenR (putByName E X src.fuel acc.fields src s2) fun fs s3 =>
          thenR (E.getattr b "__dataclass_params__".toList s3) fun pr s4 =>
            thenR (E.getattr pr "frozen".toList s4) fun cf s5 =>
              thenR (truthOf E (if E.isNone acc.allF then A.trueO else acc.allF) s5) fun ta s6 =>
                thenR (truthOf E acc.anyF s6) fun tn s7 =>
                  mroWalk E A X rest
                    { fields := fs, anyF := if tn then acc.anyF else cf,
                      allF := if ta then cf else (if E.isNone acc.allF then A.trueO else acc.allF),
                      has := true } s7) ∧
  -- :1057-1058
  (∀ (cls : O) (s : σ), pcAnns E A cls s =
    thenR (E.getattr A.annlib "Format".toList s) fun fc s1 =>
      thenR (E.getattr fc "FORWARDREF".toList s1) fun fr s2 => A.getAnn cls fr s2) ∧
  -- :1067-1083
  (∀ (cls dcm kw : O) (seen : Bool) (s : σ), scanLoop E A P cls dcm [] kw seen s = .ok [] s) ∧
  (∀ (cls dcm : O) (key : List Char) (t : O) rest (kw : O) (seen : Bool) (s : σ),
    scanLoop E A P cls dcm ((key, t) :: rest) kw seen s =
    thenR (E.isStrInst t s) fun bs s1 =>
      thenR ((if bs then P.typeFromAnn t cls else pure t) s1) fun aT s2 =>
        thenR (isKwOnly E aT dcm s2) fun bk s3 =>
          if bk then
            if seen then
              thenR (E.repr (E.ofStr key) s3) fun rp s4 => .error (.typeError (String.ofList
                  (rp ++ " is KW_ONLY, but KW_ONLY has already been specified".toList))) s4
            else scanLoop E A P cls dcm rest A.trueO true s3
          else
            thenR (P.getField cls (E.ofStr key) t kw s3) fun f s4 =>
              thenR (scanLoop E A P cls dcm rest kw seen s4) fun fs s5 => .ok (f :: fs) s5) ∧
  -- :1085-1102
  (∀ (cls : O) (acc : IDict O) (s : σ), cleanupLoop E X P cls acc [] s = .ok acc s) ∧
  (∀ (cls : O) (acc : IDict O) (f : O) rest (s : σ), cleanupLoop E X P cls acc (f :: rest) s =
    thenR (E.getattr f "name".toList s) fun n s1 =>
      thenR (E.getattr f "name".toList s1) fun n2 s2 =>
        thenR (dcGetattrDflt E cls (X.keyOf n2) s2) fun a s3 =>
          thenR (P.isField (a.getD E.noneO) s3) fun bf s4 =>
            thenR (if bf then
                thenR (E.getattr f "default".toList s4) fun d s5 =>
                  if E.same d P.missing then
                    thenR (E.getattr f "name".toList s5) fun n3 s6 => P.delattr cls (X.keyOf n3) s6
                  else
                    thenR (E.getattr f "name".toList s5) fun n3 s6 =>
                      thenR (E.getattr f "default".toList s6) fun d2 s7 => E.setattr cls (X.keyOf n3) d2 s7
              else .ok () s4) fun _ s8 => cleanupLoop E X P cls (dictPut acc (X.keyOf n) f) rest s8) ∧
  -- :1105-1107
  (∀ (anns : IDict O) (cls : O) (fuel : Nat) (it : DictSet.DictIter) (s : σ), strayLoop E X P anns cls fuel it s =
    thenR (dictNextS (X.clsTabO cls) it s) fun o s0 =>
      match o with
      | none => .ok () s0
      | some ((key, v), it') =>
        match fuel with
        | 0 => .error .modelFuel s0
        | n + 1 =>
          thenR (P.isField v s0) fun bf s1 =>
            if bf && !anns.any (·.1 == key) then
              thenR (E.repr (E.ofStr key) s1) fun rp s2 => .error (.typeError (String.ofList (rp ++ " is a field but has no type annotation".toList))) s2
            else strayLoop E X P anns cls n it' s1) ∧
  -- :1110-1119
  (∀ (acc : MroAcc O) (z : O) (s : σ), inheritCheck E P acc z s =
    if acc.has then
      thenR (truthOf E acc.anyF s) fun ta s1 =>
        thenR (if ta then
            thenR (truthOf E z s1) fun bz s2 =>
              if !bz then .error (.typeError "cannot inherit non-frozen dataclass from a frozen one") s2
              else .ok () s2
          else .ok () s1) fun _ s3 =>
          if E.same acc.allF P.falseO then
            thenR (truthOf E z s3) fun bz s4 =>
              if bz then .error (.typeError "cannot inherit frozen dataclass from a non-frozen one") s4
              else .ok () s4
          else .ok () s3
    else .ok () s) ∧
  -- :1130-1132
  (∀ (d : IDict O), E.same P.missing P.missing = true →
    (explicitHashS E P d = true ↔
      ∃ h, (d.find? (·.1 == "__hash__".toList)).map (·.2) = some h ∧ E.same h P.missing = false ∧
        ¬ (E.isNone h = true ∧ d.any (·.1 == "__eq__".toList) = true))) ∧
  -- :1136-1137
  (∀ (o q : O) (s : σ), orderCheck E o q s =
    thenR (truthOf E o s) fun bo s1 =>
      if bo then
        thenR (truthOf E q s1) fun bq s2 => if !bq then .error (.valueError "eq must be true if order is true") s2 else .ok () s2
      else .ok () s1)

/-- The field lists and `__init__`, :1142-1171. -/
def ProcessClassFields (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) : Prop :=
  (∀ (x : O) (s : σ), inTuple E A x [] s = .ok false s) ∧
  (∀ (x mk : O) rest (s : σ), inTuple E A x (mk :: rest) s =
    if E.same mk x then .ok true s else
    thenR (A.eqB mk x s) fun b s1 => if b then .ok true s1 else inTuple E A x rest s1) ∧
  (∀ (fuel : Nat) (src : VSrc σ O O) (s : σ), allInitFields E A P fuel src s =
    thenR (src.next s) fun o s0 =>
      match o with
      | none => .ok [] s0
      | some (f, src') =>
        match fuel with
        | 0 => .error .modelFuel s0
        | n + 1 =>
          thenR (E.getattr f "_field_type".toList s0) fun ft s1 =>
            thenR (inTuple E A ft [P.fieldMark, P.initVarMark] s1) fun keep s2 =>
              thenR (allInitFields E A P n src' s2) fun fs s3 => .ok (if keep then f :: fs else fs) s3) ∧
  (∀ (s : σ), stdInitFields E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), stdInitFields E (f :: rest) s =
    thenR (E.getattr f "init".toList s) fun iv s1 =>
      thenR (truthOf E iv s1) fun bi s2 =>
        thenR (if bi then
            thenR (E.getattr f "kw_only".toList s2) fun kv s3 =>
              thenR (truthOf E kv s3) fun bk s4 => .ok (!bk) s4
          else .ok false s2) fun keep s5 =>
          thenR (stdInitFields E rest s5) fun fs s6 => .ok (if keep then f :: fs else fs) s6) ∧
  (∀ (s : σ), kwInitFields E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), kwInitFields E (f :: rest) s =
    thenR (E.getattr f "init".toList s) fun iv s1 =>
      thenR (truthOf E iv s1) fun bi s2 =>
        thenR (if bi then
            thenR (E.getattr f "kw_only".toList s2) fun kv s3 => truthOf E kv s3
          else .ok false s2) fun keep s5 =>
          thenR (kwInitFields E rest s5) fun fs s6 => .ok (if keep then f :: fs else fs) s6) ∧
  -- :915-921
  (∀ (cls : O) (name : List Char) (v : O) (s : σ), setNewAttr E X cls name v s =
    if (X.clsDict s cls).any (·.1 == name) then .ok true s
    else
      thenR (E.setattr cls name v s) fun _ s1 => .ok false s1) ∧
  -- :1149-1165
  (∀ (d : O) (k : List Char) (s : σ), dictHasStr E d k s =
    .ok (match E.dictItems s d with
      | some its => its.any (fun p => E.asStr p.1 == some k)
      | none => false) s) ∧
  (∀ (cls i z sl fd : O) (all std kw : List O) (fb : FuncBuilder O) (s : σ),
    pcInit E P cls i z sl fd all std kw fb s =
    thenR (truthOf E i s) fun bi s1 =>
      if bi then
        thenR (hasattrS E.toEnv (E.getattr cls "__post_init__".toList) s1) fun hp s2 =>
          thenR (dictHasStr E fd "self".toList s2) fun hs s3 =>
            P.initFn all std kw z hp (if hs then "__dataclass_self__".toList else "self".toList) fb sl s3
      else .ok fb s1) ∧
  -- :1171
  (∀ (fuel : Nat) (src : VSrc σ O O) (s : σ), realFieldsS E P fuel src s =
    thenR (src.next s) fun o s0 =>
      match o with
      | none => .ok [] s0
      | some (f, src') =>
        match fuel with
        | 0 => .error .modelFuel s0
        | n + 1 =>
          thenR (E.getattr f "_field_type".toList s0) fun ft s1 =>
            thenR (realFieldsS E P n src' s1) fun fs s2 => .ok (if E.same ft P.fieldMark then f :: fs else fs) s2) ∧
  (∀ (attr : List Char) (s : σ), filterAttr E attr [] s = .ok [] s) ∧
  (∀ (attr : List Char) (f : O) rest (s : σ), filterAttr E attr (f :: rest) s =
    thenR (E.getattr f attr s) fun v s1 =>
      thenR (truthOf E v s1) fun keep s2 =>
        thenR (filterAttr E attr rest s2) fun fs s3 => .ok (if keep then f :: fs else fs) s3)

/-- The body of an ordering method, :1213-1215. -/
def orderBody (st op ot : List Char) : List (List Char) :=
  ["  if other.__class__ is self.__class__:".toList, "   return ".toList ++ st ++ op ++ ot,
   "  return NotImplemented".toList]

/-- `overwrite_error='Consider using functools.total_ordering'`, :1216. -/
def orderErr : OverwriteErr := .str "Consider using functools.total_ordering".toList

/-- The generated methods, :1173-1227, with `_frozen_set_del_attr` (:721-741) and `_hash_add` (:936-942). -/
def ProcessClassMethods (E : DcEnv σ O) (P : PcEnv σ O) : Prop :=
  (∀ (s : σ), reprParts E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), reprParts E (f :: rest) s =
    thenR (E.getattr f "name".toList s) fun n1 s1 =>
      thenR (fmtS E n1 s1) fun t1 s2 =>
        thenR (E.getattr f "name".toList s2) fun n2 s3 =>
          thenR (fmtS E n2 s3) fun t2 s4 =>
            thenR (reprParts E rest s4) fun ps s5 => .ok ((t1 ++ "={self.".toList ++ t2 ++ "!r}".toList) :: ps) s5) ∧
  (∀ (r : O) (fl : List O) (fb : FuncBuilder O) (s : σ), pcRepr E P r fl fb s =
    thenR (truthOf E r s) fun br s1 =>
      if br then
        thenR (filterAttr E "repr".toList fl s1) fun flds s2 =>
          thenR (reprParts E flds s2) fun ps s3 => .ok (addFn fb "__repr__".toList ["self".toList]
              ["  return f\"{self.__class__.__qualname__}(".toList ++ ", ".toList.intercalate ps ++ ")\"".toList]
              (some [("__dataclasses_recursive_repr".toList, P.recReprO)]) P.missing (.bool false) false
              (some "@__dataclasses_recursive_repr()".toList) none) s3
      else .ok fb s1) ∧
  (∀ (s : σ), eqTerms E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), eqTerms E (f :: rest) s =
    thenR (E.getattr f "compare".toList s) fun c s1 =>
      thenR (truthOf E c s1) fun bc s2 =>
        if bc then
          thenR (E.getattr f "name".toList s2) fun n1 s3 =>
            thenR (fmtS E n1 s3) fun t1 s4 =>
              thenR (E.getattr f "name".toList s4) fun n2 s5 =>
                thenR (fmtS E n2 s5) fun t2 s6 =>
                  thenR (eqTerms E rest s6) fun ts s7 => .ok (("self.".toList ++ t1 ++ "==other.".toList ++ t2) :: ts) s7
        else eqTerms E rest s2) ∧
  (∀ (q : O) (fl : List O) (fb : FuncBuilder O) (s : σ), pcEq E P q fl fb s =
    thenR (truthOf E q s) fun bq s1 =>
      if bq then
        thenR (eqTerms E fl s1) fun ts s2 => .ok (addFn fb "__eq__".toList ["self".toList, "other".toList]
            ["  if self is other:".toList, "   return True".toList,
             "  if other.__class__ is self.__class__:".toList,
             "   return ".toList ++ (if ts.isEmpty then "True".toList else " and ".toList.intercalate ts),
             "  return NotImplemented".toList]
            none P.missing (.bool false) false none none) s2
      else .ok fb s1) ∧
  (∀ (o : O) (fl : List O) (fb : FuncBuilder O) (s : σ), pcOrder E P o fl fb s =
    thenR (truthOf E o s) fun bo s1 =>
      if bo then
        thenR (filterAttr E "compare".toList fl s1) fun flds s2 =>
          thenR (dcTupleStr E (E.ofStr "self".toList) flds s2) fun st s3 =>
            thenR (dcTupleStr E (E.ofStr "other".toList) flds s3) fun ot s4 =>
              .ok (addFn (addFn (addFn (addFn fb "__lt__".toList ["self".toList, "other".toList]
                  (orderBody st "<".toList ot) none P.missing orderErr false none none)
                "__le__".toList ["self".toList, "other".toList]
                  (orderBody st "<=".toList ot) none P.missing orderErr false none none)
                "__gt__".toList ["self".toList, "other".toList]
                  (orderBody st ">".toList ot) none P.missing orderErr false none none)
                "__ge__".toList ["self".toList, "other".toList]
                  (orderBody st ">=".toList ot) none P.missing orderErr false none none) s4
      else .ok fb s1) ∧
  (∀ (s : σ), reprNames E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), reprNames E (f :: rest) s =
    thenR (E.getattr f "name".toList s) fun n s1 =>
      thenR (E.repr n s1) fun rp s2 =>
        thenR (reprNames E rest s2) fun rs s3 => .ok (rp :: rs) s3) ∧
  (∀ (cls : O) (fl : List O) (fb : FuncBuilder O) (s : σ), frozenSetDelAttr E P cls fl fb s =
    thenR (if fl.isEmpty then .ok "type(self) is __class__".toList s else
        thenR (reprNames E fl s) fun rs s1 => .ok ("type(self) is __class__".toList ++ " or name in {".toList ++
          ", ".toList.intercalate rs ++ "}".toList) s1) fun cond s2 =>
      let lc : IDict O := [("__class__".toList, cls), ("FrozenInstanceError".toList, P.frozenErrO)]
      .ok (addFn (addFn fb "__setattr__".toList ["self".toList, "name".toList, "value".toList]
          ["  if ".toList ++ cond ++ ":".toList,
           "   raise FrozenInstanceError(f\"cannot assign to field {name!r}\")".toList,
           "  super(__class__, self).__setattr__(name, value)".toList]
          (some lc) P.missing (.bool true) false none none)
        "__delattr__".toList ["self".toList, "name".toList]
          ["  if ".toList ++ cond ++ ":".toList,
           "   raise FrozenInstanceError(f\"cannot delete field {name!r}\")".toList,
           "  super(__class__, self).__delattr__(name)".toList]
          (some lc) P.missing (.bool true) false none none) s2) ∧
  (∀ (s : σ), hashFlds E [] s = .ok [] s) ∧
  (∀ (f : O) rest (s : σ), hashFlds E (f :: rest) s =
    thenR (E.getattr f "hash".toList s) fun h s1 =>
      thenR ((if E.isNone h then E.getattr f "compare".toList else E.getattr f "hash".toList) s1) fun v s2 =>
        thenR (truthOf E v s2) fun keep s3 =>
          thenR (hashFlds E rest s3) fun fs s4 => .ok (if keep then f :: fs else fs) s4) ∧
  (∀ (fl : List O) (fb : FuncBuilder O) (s : σ), hashAddS E P fl fb s =
    thenR (hashFlds E fl s) fun flds s1 =>
      thenR (dcTupleStr E (E.ofStr "self".toList) flds s1) fun st s2 => .ok (addFn fb "__hash__".toList ["self".toList] ["  return hash(".toList ++ st ++ ")".toList]
          none P.missing (.bool false) true none none) s2) ∧
  (∀ (cls u q z : O) (ex : Bool) (fl : List O) (fb : FuncBuilder O) (s : σ), pcHash E P cls u q z ex fl fb s =
    thenR (truthOf E u s) fun bu s1 =>
      thenR (truthOf E q s1) fun bq s2 =>
        thenR (truthOf E z s2) fun bz s3 => hashStep E P cls (hashAction bu bq bz ex) fl fb s3) ∧
  (∀ (cls : O) (act : HashAction) (fl : List O) (fb : FuncBuilder O) (s3 : σ), hashStep E P cls act fl fb s3 =
          match act with
          | .none => .ok fb s3
          | .setNone =>
            thenR (E.setattr cls "__hash__".toList E.noneO s3) fun _ s4 =>
              thenR (E.setattr cls "__hash__".toList E.noneO s4) fun _ s5 => .ok fb s5
          | .add =>
            thenR (hashAddS E P fl fb s3) fun fb' s4 =>
              thenR (E.setattr cls "__hash__".toList E.noneO s4) fun _ s5 => .ok fb' s5
          | .exception =>
            thenR (E.getattr cls "__name__".toList s3) fun n s4 =>
              thenR (fmtS E n s4) fun t s5 =>
                .error (.typeError (String.ofList ("Cannot overwrite attribute __hash__ in class ".toList ++ t))) s5)

/-- `add_fns_to_class` (:471-526) and the end of the body, :1230-1250. -/
def ProcessClassBack (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) : Prop :=
  (∀ (fb : FuncBuilder O), createFnText fb =
    "def __create_fn__(".toList ++ ",".toList.intercalate (fb.locals.map (·.1)) ++ "):\n".toList ++
      "\n".toList.intercalate fb.src ++ "\n return ".toList ++
      (if fb.names.isEmpty then "()".toList else "(".toList ++ ",".toList.intercalate fb.names ++ ",)".toList)) ∧
  (∀ (cls fn : O) (oe : OverwriteErr) (s : σ), overwriteErr E cls fn oe s =
    thenR (E.getattr fn "__name__".toList s) fun a s1 =>
      thenR (fmtS E a s1) fun ta s2 =>
        thenR (E.getattr cls "__name__".toList s2) fun b s3 =>
          thenR (fmtS E b s3) fun tb s4 =>
            .error (.typeError (String.ofList (("Cannot overwrite attribute ".toList ++ ta ++ " in class ".toList ++ tb) ++
              (match oe with
               | .bool true => []
               | .bool false => " False".toList
               | .str x => " ".toList ++ x)))) s4) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (fns : List O) (s : σ), addFnsLoop E A F X P fb cls [] fns s = .ok () s) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (ns : List (List Char)) (s : σ), addFnsLoop E A F X P fb cls ns [] s = .ok () s) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (n : List Char) ns (fn : O) fns (s : σ),
    addFnsLoop E A F X P fb cls (n :: ns) (fn :: fns) s =
    thenR (E.getattr cls "__qualname__".toList s) fun qn s1 =>
      thenR (fmtS E qn s1) fun tq s2 =>
        thenR (E.getattr fn "__name__".toList s2) fun fnm s3 =>
          thenR (fmtS E fnm s3) fun tf s4 =>
            thenR (E.setattr fn "__qualname__".toList (E.ofStr (tq ++ ".".toList ++ tf)) s4) fun _ s5 =>
              thenR (annStep E A F P fb cls n fn s5) fun _ s6 =>
                thenR (storeStep E X fb cls n fn s6) fun _ s7 => addFnsLoop E A F X P fb cls ns fns s7) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (n : List Char) (fn : O) (s : σ), annStep E A F P fb cls n fn s =
    match fb.methodAnnotations.find? (fun p => p.1 == n) with
    | some (_, af, rt) =>
      thenR (makeAnnotateFunction E A F cls (E.ofStr n) (P.annNames af) rt s) fun an s1 => E.setattr fn "__annotate__".toList an s1
    | none => .ok () s) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (n : List Char) (fn : O) (s : σ), storeStep E X fb cls n fn s =
    if ((fb.unconditionalAdds.find? (fun p => p.1 == n)).map (·.2)).getD false then E.setattr cls n fn s
    else
      thenR (setNewAttr E X cls n fn s) fun ex s1 =>
        if ex then
          match fb.overwriteErrors.find? (fun p => p.1 == n) with
          | some (_, oe) => if oe.truth then overwriteErr E cls fn oe s1 else .ok () s1
          | none => .ok () s1
        else .ok () s1) ∧
  (∀ (fb : FuncBuilder O) (cls : O) (s : σ), addFnsToClass E A F X P fb cls s =
    thenR (P.execCreate (createFnText fb) fb.globals fb.locals s) fun fns s1 => addFnsLoop E A F X P fb cls fb.names fns s1) ∧
  (∀ (cls : O) (s : σ), pcDoc E P cls s =
    thenR (E.getattr cls "__doc__".toList s) fun d s1 =>
      thenR (truthOf E d s1) fun bd s2 => if !bd then E.setattr cls "__doc__".toList P.autoDocO s2 else .ok () s2) ∧
  (∀ (cls ma : O) (std : List O) (s : σ), pcMatchArgs E X P cls ma std s =
    thenR (truthOf E ma s) fun bm s1 =>
      if bm then
        thenR (fieldNamesOf E std s1) fun ns s2 =>
          thenR (setNewAttr E X cls "__match_args__".toList (P.newTuple ns s2).1 (P.newTuple ns s2).2) fun _ s3 => .ok () s3
      else .ok () s1) ∧
  (∀ (cls z sl w fd : O) (s : σ), pcSlots E A X cls z sl w fd s =
    thenR (truthOf E w s) fun bw s1 =>
      thenR (if bw then
          thenR (truthOf E sl s1) fun bs s2 =>
            if !bs then .error (.typeError "weakref_slot is True but slots is False") s2 else .ok () s2
        else .ok () s1) fun _ s3 =>
        thenR (truthOf E sl s3) fun bs s4 => if bs then addSlots E A X cls z w fd s4 else .ok cls s4)

/-- A builder holding two methods and the frozen locals. -/
def fbEx : FuncBuilder Unit :=
  { names := ["__eq__".toList, "__lt__".toList],
    src := [" def __eq__(self,other):\n  pass".toList, " def __lt__(self,other):\n  pass".toList],
    globals := (), locals := [("__class__".toList, ()), ("FrozenInstanceError".toList, ())],
    overwriteErrors := [], unconditionalAdds := [], methodAnnotations := [] }

/-- A builder with nothing in it. -/
def fbEmpty : FuncBuilder Unit :=
  { names := [], src := [], globals := (), locals := [], overwriteErrors := [], unconditionalAdds := [],
    methodAnnotations := [] }

/-- Concrete texts of the generated source, checked on 3.15.2 (see the difftest): `__eq__` over `x` and `y`, the
ordering method `__lt__` over them, the frozen `__setattr__` condition, and the text given to `exec` for a builder
holding those methods. -/
def ProcessClassTexts : Prop :=
  ("\n".toList.intercalate ["  if self is other:".toList, "   return True".toList,
     "  if other.__class__ is self.__class__:".toList,
     "   return ".toList ++ " and ".toList.intercalate ["self.x==other.x".toList, "self.y==other.y".toList],
     "  return NotImplemented".toList] =
    "  if self is other:\n   return True\n  if other.__class__ is self.__class__:\n   return self.x==other.x and self.y==other.y\n  return NotImplemented".toList) ∧
  (createFnText fbEx = "def __create_fn__(__class__,FrozenInstanceError):\n def __eq__(self,other):\n  pass\n def __lt__(self,other):\n  pass\n return (__eq__,__lt__,)".toList) ∧
  (createFnText fbEmpty = "def __create_fn__():\n\n return ()".toList)

/-- `_process_class`, every outcome: the whole body and every phase. -/
def ProcessClassExact : Prop :=
  ∀ (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O),
    ProcessClassWhole E A F X P ∧ ProcessClassFront E A X P ∧ ProcessClassFields E A X P ∧
    ProcessClassMethods E P ∧ ProcessClassBack E A F X P

/-- Closes an equation between two terms that agree up to the auxiliary matchers Lean made for each: split every
`match` and `if` until both sides are the same. -/
macro "pc_close" : tactic => `(tactic| repeat' (first | rfl | split))

theorem bindR {α β : Type} (x : PyS σ α) (f : α → PyS σ β) (s : σ) :
    (x >>= f) s = thenR (x s) (fun a s1 => f a s1) := by
  show EStateM.bind x f s = _
  unfold EStateM.bind
  cases x s <;> pc_close

theorem thenR_assoc {α β γ : Type} (r : EStateM.Result PyExc σ α) (k : α → σ → EStateM.Result PyExc σ β)
    (k' : β → σ → EStateM.Result PyExc σ γ) :
    thenR (thenR r k) k' = thenR r (fun a s1 => thenR (k a s1) k') := by
  cases r <;> rfl

theorem thenR_error {α β : Type} (e : PyExc) (s : σ) (k : α → σ → EStateM.Result PyExc σ β) :
    thenR (.error e s) k = .error e s := rfl

theorem iteApp {α : Type} (c : Prop) [Decidable c] (f g : PyS σ α) (s : σ) :
    (if c then f else g) s = if c then f s else g s := by
  split <;> pc_close

theorem processClassWhole_proven (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O)
    (P : PcEnv σ O) : ProcessClassWhole E A F X P := by
  intro cls i r q o u z m k sl w s
  simp only [processClassS, bindR, get_apply, pure_apply, allocS_apply] <;> pc_close

theorem explicitHashS_iff (E : DcEnv σ O) (P : PcEnv σ O) (d : IDict O) (hm : E.same P.missing P.missing = true) :
    explicitHashS E P d = true ↔
      ∃ h, (d.find? (·.1 == "__hash__".toList)).map (·.2) = some h ∧ E.same h P.missing = false ∧
        ¬ (E.isNone h = true ∧ d.any (·.1 == "__eq__".toList) = true) := by
  unfold explicitHashS
  cases hf : d.find? (·.1 == "__hash__".toList) with
  | none => simp [hm]
  | some p =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left'] <;> pc_close
    cases E.same p.2 P.missing <;> cases E.isNone p.2 <;> cases d.any (·.1 == "__eq__".toList) <;> simp

theorem processClassFront_proven (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) :
    ProcessClassFront E A X P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun d hm => explicitHashS_iff E P d hm, ?_⟩
  · intro cls s; simp only [pcGlobals, bindR, iteApp, pure_apply, allocS_apply] <;> pc_close
  · intro cls args s; simp only [pcParams, bindR, allocS_apply] <;> pc_close
  · intro c b1 b2 ob h; simp [basesRev, h]
  · intro c; rfl
  · intro fuel acc src s; cases fuel <;> simp only [putByName, bindR, pure_apply, throw_apply] <;> congr 1 <;> funext o s0 <;> cases o <;>
      simp only [bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro acc s; rfl
  · intro b rest acc s; simp only [mroWalk, bindR, iteApp, pure_apply] <;> pc_close
  · intro cls s; simp only [pcAnns, bindR] <;> pc_close
  · intro cls dcm kw seen s; rfl
  · intro cls dcm key t rest kw seen s; simp only [scanLoop, bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro cls acc s; rfl
  · intro cls acc f rest s; simp only [cleanupLoop, bindR, iteApp, pure_apply] <;> pc_close
  · intro anns cls fuel it s; cases fuel <;> simp only [strayLoop, bindR, iteApp, pure_apply, throw_apply] <;> congr 1 <;> funext o s0 <;> cases o <;>
      simp only [bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro acc z s; simp only [inheritCheck, bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro o q s; simp only [orderCheck, bindR, iteApp, pure_apply, throw_apply] <;> pc_close

theorem processClassFields_proven (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) :
    ProcessClassFields E A X P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s; rfl
  · intro x mk rest s; simp only [inTuple, bindR, iteApp, pure_apply] <;> pc_close
  · intro fuel src s; cases fuel <;> simp only [allInitFields, bindR, pure_apply, throw_apply] <;> congr 1 <;> funext o s0 <;> cases o <;>
      simp only [bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro s; rfl
  · intro f rest s; simp only [stdInitFields, bindR, iteApp, pure_apply] <;> pc_close
  · intro s; rfl
  · intro f rest s; simp only [kwInitFields, bindR, iteApp, pure_apply] <;> pc_close
  · intro cls name v s; simp only [setNewAttr, bindR, iteApp, pure_apply, get_apply] <;> pc_close
  · intro d k s; simp only [dictHasStr, bindR, get_apply, thenR]; cases E.dictItems s d <;> rfl
  · intro cls i z sl fd all std kw fb s; simp only [pcInit, bindR, iteApp, pure_apply] <;> pc_close
  · intro fuel src s; cases fuel <;> simp only [realFieldsS, bindR, pure_apply, throw_apply] <;> congr 1 <;> funext o s0 <;> cases o <;>
      simp only [bindR, iteApp, pure_apply, throw_apply] <;> pc_close
  · intro attr s; rfl
  · intro attr f rest s; simp only [filterAttr, bindR, pure_apply] <;> pc_close

theorem processClassMethods_proven (E : DcEnv σ O) (P : PcEnv σ O) : ProcessClassMethods E P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; rfl
  · intro f rest s; simp only [reprParts, bindR, pure_apply] <;> pc_close
  · intro r fl fb s; simp only [pcRepr, bindR, iteApp, pure_apply] <;> pc_close
  · intro s; rfl
  · intro f rest s; simp only [eqTerms, bindR, iteApp, pure_apply] <;> pc_close
  · intro q fl fb s; simp only [pcEq, bindR, iteApp, pure_apply] <;> pc_close
  · intro o fl fb s; simp only [pcOrder, orderOps, orderFn, orderBody, orderErr, List.foldl, bindR, iteApp,
      pure_apply] <;> pc_close
  · intro s; rfl
  · intro f rest s; simp only [reprNames, bindR, pure_apply] <;> pc_close
  · intro cls fl fb s; simp only [frozenSetDelAttr, bindR, iteApp, pure_apply] <;> pc_close
  · intro s; rfl
  · intro f rest s; simp only [hashFlds, bindR, iteApp, pure_apply] <;> pc_close
  · intro fl fb s; simp only [hashAddS, bindR, pure_apply] <;> pc_close
  · intro cls u q z ex fl fb s
    simp only [pcHash, bindR] <;> pc_close
  · intro cls act fl fb s
    cases act <;> simp only [hashStep, hashSetNone, hashException, bindR, pure_apply, throw_apply, thenR_assoc,
      thenR_error] <;> pc_close

theorem processClassBack_proven (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O)
    (P : PcEnv σ O) : ProcessClassBack E A F X P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fb; rfl
  · intro cls fn oe s
    cases oe with
    | bool b => cases b <;> simp only [overwriteErr, bindR, throw_apply, List.append_nil]
    | str x => simp only [overwriteErr, bindR, throw_apply, List.append_assoc]
  · intro fb cls fns s; rfl
  · intro fb cls ns s; cases ns <;> pc_close
  · intro fb cls n ns fn fns s; simp only [addFnsLoop, bindR] <;> pc_close
  · intro fb cls n fn s
    unfold annStep
    cases fb.methodAnnotations.find? (·.1 == n) with
    | none => rfl
    | some p => obtain ⟨_, af, rt⟩ := p; simp only [bindR] <;> pc_close
  · intro fb cls n fn s
    unfold storeStep
    split
    · rfl
    · simp only [bindR]
      cases setNewAttr E X cls n fn s with
      | error e s1 => rfl
      | ok ex s1 =>
        simp only [thenR]
        cases ex
        · rfl
        · simp only [ite_true]
          cases fb.overwriteErrors.find? (·.1 == n) with
          | none => rfl
          | some p => obtain ⟨_, oe⟩ := p; simp only; split <;> rfl
  · intro fb cls s; simp only [addFnsToClass, bindR] <;> pc_close
  · intro cls s; simp only [pcDoc, bindR, iteApp, pure_apply] <;> pc_close
  · intro cls ma std s; simp only [pcMatchArgs, bindR, iteApp, pure_apply, allocS_apply] <;> pc_close
  · intro cls z sl w fd s; simp only [pcSlots, bindR, iteApp, pure_apply, throw_apply] <;> pc_close

theorem processClassExact_proven : @ProcessClassExact σ O := fun E A F X P =>
  ⟨processClassWhole_proven E A F X P, processClassFront_proven E A X P, processClassFields_proven E A X P,
   processClassMethods_proven E P, processClassBack_proven E A F X P⟩

set_option maxRecDepth 20000 in
theorem processClassTexts_proven : ProcessClassTexts := by
  refine ⟨by decide, by simp only [createFnText, fbEx]; decide, by simp only [createFnText, fbEmpty]; decide⟩

/-- `ProcessClassExact` for every state and object type. -/
def ProcessClassExactAll : Prop := ∀ (σ O : Type), @ProcessClassExact σ O ∧ ProcessClassTexts

theorem processClassExactAll_proven : ProcessClassExactAll :=
  fun σ O => ⟨@processClassExact_proven σ O, processClassTexts_proven⟩

end PyLean.CoreLibs.EnumDC
