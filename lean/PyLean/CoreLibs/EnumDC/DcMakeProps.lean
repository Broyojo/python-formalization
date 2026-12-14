import PyLean.CoreLibs.EnumDC.DcMake
import PyLean.CoreLibs.EnumDC.DcProcessProps

/-!
`make_dataclass` (Lib/dataclasses.py:1649-1773, CPython 3.15.2): every outcome of the whole body, phase by phase, each
phase run from the state the one before left, with the exact intermediate values it hands on (the objects allocated,
the containers of the loop, the cells of the two inner functions); then every phase, and the bodies of
`annotate_method` (with `get_any`) and `exec_body_callback`, in terms of the operations of `DcEnv` and `MkEnv`. Scope:
that of `DcMake.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- An `except` clause on a step's result: its value goes on; its exception goes to the handler, with its state. -/
def catchR {α : Type} (r : EStateM.Result PyExc σ α) (h : PyExc → σ → EStateM.Result PyExc σ α) :
    EStateM.Result PyExc σ α :=
  match r with
  | .ok a s1 => .ok a s1
  | .error e s1 => h e s1

/-- The whole body, :1649-1773, every outcome: the defaults of the arguments not passed (`()`, `None`, the ten flags,
`None`, `dataclass`); `namespace` replaced by a new `{}` when it is `None` (:1680-1681); `iter(fields)` and the loop
from empty `seen`, `annotations`, `defaults` (:1684-1707); a new cell holding `True` (:1713); the new function
`annotate_method` over the loop's `annotations` and that cell (:1715); the new dict of the loop's `defaults` and the new
function `exec_body_callback` over `namespace` (the argument itself, or the new `{}`) and that dict (:1743); a new `{}`
and `types.new_class(cls_name, bases, {}, exec_body_callback)` (:1749); `cls.__annotate__ = annotate_method` (:1751);
the `__module__` chain (:1755-1762) and the store of a module that is not `None` (:1763-1764); the decorator called
with the class and the ten flags as keywords in order (:1767-1770); `False` stored in the cell only after the
decorator returned (:1772); its result returned (:1773). The first exception goes out with its state. -/
def MakeDataclassWhole (E : DcEnv σ O) (M : MkEnv σ O) : Prop :=
  ∀ (boolO : Bool → O) (clsName fields : O) (bases nsOpt : Option O) (k : DcKw O) (module decorator : Option O) (s : σ),
    makeDataclassS E M boolO clsName fields bases nsOpt k module decorator s =
      let nsArg := nsOpt.getD E.noneO
      thenR ((if E.isNone nsArg then allocS (M.mkDict []) else pure nsArg) s) fun ns s1 =>
      thenR (E.iter fields s1) fun it s2 =>
      thenR (fieldLoop E M it (2 ^ 64) {} s2) fun acc s3 =>
      let cell := (M.newCell true s3).1
      let s4 := (M.newCell true s3).2
      let am := (M.newAnnotate ⟨acc.anns.map (fun e => (e.1, e.2.2)), cell⟩ s4).1
      let s5 := (M.newAnnotate ⟨acc.anns.map (fun e => (e.1, e.2.2)), cell⟩ s4).2
      let dd := (M.mkDict (acc.dflts.map fun e => (e.1, e.2.2)) s5).1
      let s6 := (M.mkDict (acc.dflts.map fun e => (e.1, e.2.2)) s5).2
      let eb := (M.newExecBody ⟨ns, dd⟩ s6).1
      let s7 := (M.newExecBody ⟨ns, dd⟩ s6).2
      let kwds := (M.mkDict [] s7).1
      let s8 := (M.mkDict [] s7).2
      thenR (M.newClass clsName (bases.getD M.emptyTuple) kwds eb s8) fun cls s9 =>
      thenR (E.setattr cls "__annotate__".toList am s9) fun _ s10 =>
      thenR (moduleOf E M (module.getD E.noneO) s10) fun mod s11 =>
      thenR ((if !E.isNone mod then E.setattr cls "__module__".toList mod else pure ()) s11) fun _ s12 =>
      thenR (M.callKw (decorator.getD M.dataclassO) [cls]
          [("init".toList, k.init.getD (boolO true)), ("repr".toList, k.repr.getD (boolO true)),
           ("eq".toList, k.eq.getD (boolO true)), ("order".toList, k.order.getD (boolO false)),
           ("unsafe_hash".toList, k.unsafeHash.getD (boolO false)), ("frozen".toList, k.frozen.getD (boolO false)),
           ("match_args".toList, k.matchArgs.getD (boolO true)), ("kw_only".toList, k.kwOnly.getD (boolO false)),
           ("slots".toList, k.slots.getD (boolO false)), ("weakref_slot".toList, k.weakrefSlot.getD (boolO false))]
          s12) fun c s13 =>
      .ok c (M.cellSet s13 cell false)

/-- The local containers and `keyword.iskeyword`. -/
def MakeDataclassContainers (E : DcEnv σ O) (M : MkEnv σ O) : Prop :=
  (∀ (key : O) (h : Int) (i : Nat) (s : σ), hFind E M key h [] i s = .ok none s) ∧
  (∀ (key k' : O) (h h' : Int) rest (i : Nat) (s : σ), hFind E M key h ((k', h') :: rest) i s =
    if E.same k' key then .ok (some i) s
    else if h' = h then
      thenR (M.eqB k' key s) fun b s1 => if b then .ok (some i) s1 else hFind E M key h rest (i + 1) s1
    else hFind E M key h rest (i + 1) s) ∧
  (∀ (what : String) (key : O) (s : σ), hashIn E M what key s =
    catchR (E.hash key s) fun e s1 =>
      if e.className = "TypeError" then
        .error (.typeError (String.ofList ("cannot use '".toList ++ M.typeFQ key ++ s!"' as a {what} (".toList ++
          e.message.toList ++ ")".toList))) s1
      else .error e s1) ∧
  (∀ (d : List (O × Int × O)) (key v : O) (s : σ), hPut E M d key v s =
    thenR (hashIn E M "dict key" key s) fun h s1 =>
      thenR (hFind E M key h (d.map fun e => (e.1, e.2.1)) 0 s1) fun r s2 =>
        match r with
        | some i => .ok (d.modify i fun e => (e.1, e.2.1, v)) s2
        | none => .ok (d ++ [(key, h, v)]) s2) ∧
  (∀ (st : List (O × Int)) (key : O) (s : σ), hHas E M st key s =
    thenR (hashIn E M "set element" key s) fun h s1 => thenR (hFind E M key h st 0 s1) fun r s2 => .ok r.isSome s2) ∧
  (∀ (st : List (O × Int)) (key : O) (s : σ), hAdd E M st key s =
    thenR (hashIn E M "set element" key s) fun h s1 =>
      thenR (hFind E M key h st 0 s1) fun r s2 =>
        match r with
        | some _ => .ok st s2
        | none => .ok (st ++ [(key, h)]) s2) ∧
  (∀ (name : O) (s : σ), isKeywordS E M name s =
    hHas E M (kwList.map fun t => (E.ofStr t.toList, M.strHash t.toList)) name s)

/-- The loop over `fields`, :1687-1707, with the unpacking of `UNPACK_SEQUENCE`. -/
def MakeDataclassLoop (E : DcEnv σ O) (M : MkEnv σ O) : Prop :=
  -- `UNPACK_SEQUENCE`, Python/ceval.c:2358-2425
  (∀ (it : O) (n : Nat) (acc : List O) (s : σ), unpackItems E it n 0 acc s = .ok acc s) ∧
  (∀ (it : O) (n m : Nat) (acc : List O) (s : σ), unpackItems E it n (m + 1) acc s =
    thenR (E.next it s) fun o s1 =>
      match o with
      | none => .error (.valueError s!"not enough values to unpack (expected {n}, got {acc.length})") s1
      | some x => unpackItems E it n m (acc ++ [x]) s1) ∧
  (∀ (v : O) (n : Nat) (s : σ), unpackN E M v n s =
    thenR (catchR (E.iter v s) fun e s1 =>
        if E.catches e "TypeError" && M.noIterSeq v then
          .error (.typeError (String.ofList ("cannot unpack non-iterable ".toList ++ (E.tpName v).take 200 ++
            " object".toList))) s1
        else .error e s1) fun it s1 =>
      thenR (unpackItems E it n n [] s1) fun xs s2 =>
        thenR (E.next it s2) fun o s3 =>
          match o with
          | none => .ok xs s3
          | some _ =>
            match M.exactLen s3 v with
            | some ll =>
              if ll > n then .error (.valueError s!"too many values to unpack (expected {n}, got {ll})") s3
              else .error (.valueError s!"too many values to unpack (expected {n})") s3
            | none => .error (.valueError s!"too many values to unpack (expected {n})") s3) ∧
  -- :1688-1697
  (∀ (acc : MkAcc O) (item : O) (s : σ), splitItem E M acc item s =
    thenR (E.isStrInst item s) fun b s1 =>
      if b then .ok (item, M.anyMarker, acc) s1 else
      thenR (M.lenO item s1) fun n1 s2 =>
        if n1 = 2 then
          thenR (unpackN E M item 2 s2) fun xs s3 =>
            match xs with
            | [name, tp] => .ok (name, tp, acc) s3
            | _ => .error .modelFuel s3
        else
          thenR (M.lenO item s2) fun n2 s3 =>
            if n2 = 3 then
              thenR (unpackN E M item 3 s3) fun xs s4 =>
                match xs with
                | [name, tp, spec] =>
                  thenR (hPut E M acc.dflts name spec s4) fun d s5 => .ok (name, tp, { acc with dflts := d }) s5
                | _ => .error .modelFuel s4
            else
              thenR (E.repr item s3) fun r s4 => .error (.typeError (String.ofList ("Invalid field: ".toList ++ r))) s4) ∧
  -- every list `unpackN` gives back has the length asked for, so the `modelFuel` branches above are never taken
  (∀ (v : O) (n : Nat) (xs : List O) (s s' : σ), unpackN E M v n s = .ok xs s' → xs.length = n) ∧
  -- :1699-1707
  (∀ (acc : MkAcc O) (name tp : O) (s : σ), checkName E M acc name tp s =
    thenR (thenR (E.isStrInst name s) fun b s1 =>
        if b then
          thenR (E.getattr name "isidentifier".toList s1) fun m s2 =>
            thenR (E.call m [] s2) fun r s3 => truthOf E r s3
        else .ok false s1) fun ident s4 =>
      if !ident then
        thenR (E.repr name s4) fun r s5 =>
          .error (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ r))) s5
      else
      thenR (isKeywordS E M name s4) fun kw s5 =>
        if kw then
          thenR (E.repr name s5) fun r s6 =>
            .error (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ r))) s6
        else
        thenR (hHas E M acc.seen name s5) fun dup s6 =>
          if dup then
            thenR (E.repr name s6) fun r s7 =>
              .error (.typeError (String.ofList ("Field name duplicated: ".toList ++ r))) s7
          else
          thenR (hAdd E M acc.seen name s6) fun seen s7 =>
            thenR (hPut E M acc.anns name tp s7) fun anns s8 => .ok { acc with seen := seen, anns := anns } s8) ∧
  (∀ (acc : MkAcc O) (item : O) (s : σ), fieldItem E M acc item s =
    thenR (splitItem E M acc item s) fun r s1 => checkName E M r.2.2 r.1 r.2.1 s1) ∧
  -- :1687
  (∀ (it : O) (acc : MkAcc O) (s : σ), fieldLoop E M it 0 acc s = .error .modelFuel s) ∧
  (∀ (it : O) (fuel : Nat) (acc : MkAcc O) (s : σ), fieldLoop E M it (fuel + 1) acc s =
    thenR (E.next it s) fun o s1 =>
      match o with
      | none => .ok acc s1
      | some item => thenR (fieldItem E M acc item s1) fun acc' s2 => fieldLoop E M it fuel acc' s2)

/-- `annotate_method`, `get_any` and `exec_body_callback`, :1715-1745, and the `__module__` chain, :1755-1762. -/
def MakeDataclassInner (E : DcEnv σ O) (M : MkEnv σ O) : Prop :=
  -- :1716-1732
  (∀ (c : AnnMCells O) (format : O) (s : σ), getAny E M c format s =
    thenR (E.getattr M.annlib "Format".toList s) fun fc s1 =>
    thenR (E.getattr fc "STRING".toList s1) fun st s2 =>
    thenR (M.eqB format st s2) fun b1 s3 =>
    if b1 then .ok (E.ofStr "typing.Any".toList) s3 else
    thenR (E.getattr M.annlib "Format".toList s3) fun fc s4 =>
    thenR (E.getattr fc "FORWARDREF".toList s4) fun fr s5 =>
    thenR (M.eqB format fr s5) fun b2 s6 =>
    if b2 then
      thenR (E.getattr M.sysO "modules".toList s6) fun mods s7 =>
      thenR (E.getattr mods "get".toList s7) fun g s8 =>
      thenR (E.call g [E.ofStr "typing".toList] s8) fun typing s9 =>
      if E.isNone typing then
        thenR (E.getattr M.annlib "ForwardRef".toList s9) fun fref s10 =>
          M.callKw fref [E.ofStr "Any".toList] [("module".toList, E.ofStr "typing".toList)] s10
      else E.getattr typing "Any".toList s9
    else
    thenR (E.getattr M.annlib "Format".toList s6) fun fc s7 =>
    thenR (E.getattr fc "VALUE".toList s7) fun va s8 =>
    thenR (M.eqB format va s8) fun b3 s9 =>
    if b3 then
      if M.cellGet s9 c.blocked then .error (.named "NotImplementedError" "") s9
      else M.importFrom "typing".toList "Any".toList s9
    else .error (.named "NotImplementedError" "") s9) ∧
  -- :1733-1736
  (∀ (c : AnnMCells O) (format : O) (acc : List (O × Int × O)) (s : σ), annosLoop E M c format [] acc s = .ok acc s) ∧
  (∀ (c : AnnMCells O) (format key t : O) rest (acc : List (O × Int × O)) (s : σ),
    annosLoop E M c format ((key, t) :: rest) acc s =
      thenR ((if E.same t M.anyMarker then getAny E M c format else pure t) s) fun v s1 =>
        thenR (hPut E M acc key v s1) fun acc' s2 => annosLoop E M c format rest acc' s2) ∧
  -- :1715-1740
  (∀ (c : AnnMCells O) (format : O) (s : σ), annotateMethodBody E M c format s =
    thenR (annosLoop E M c format c.anns [] s) fun items s1 =>
      let d := (M.mkDict (items.map fun e => (e.1, e.2.2)) s1).1
      let s2 := (M.mkDict (items.map fun e => (e.1, e.2.2)) s1).2
      thenR (E.getattr M.annlib "Format".toList s2) fun fc s3 =>
      thenR (E.getattr fc "STRING".toList s3) fun st s4 =>
      thenR (M.eqB format st s4) fun b s5 =>
      if b then
        thenR (E.getattr M.annlib "annotations_to_string".toList s5) fun f s6 => E.call f [d] s6
      else .ok d s5) ∧
  -- :1743-1745
  (∀ (c : ExecCells O) (ns : O) (s : σ), execBodyBody E c ns s =
    thenR (E.getattr ns "update".toList s) fun u s1 =>
    thenR (E.call u [c.nsArg] s1) fun _ s2 =>
    thenR (E.getattr ns "update".toList s2) fun u2 s3 =>
    thenR (E.call u2 [c.defaults] s3) fun _ s4 => .ok E.noneO s4) ∧
  -- :1755-1762
  (∀ (module : O) (s : σ), moduleOf E M module s =
    if !E.isNone module then .ok module s else
    catchR (thenR (E.getattr M.sysO "_getframemodulename".toList s) fun f s1 =>
        thenR (E.call f [M.oneO] s1) fun r s2 =>
          thenR (truthOf E r s2) fun b s3 => if b then .ok r s3 else .ok (E.ofStr "__main__".toList) s3)
      fun e s1 =>
        if E.catches e "AttributeError" then
          catchR (thenR (E.getattr M.sysO "_getframe".toList s1) fun g s2 =>
              thenR (E.call g [M.oneO] s2) fun fr s3 =>
                thenR (E.getattr fr "f_globals".toList s3) fun gl s4 =>
                  thenR (E.getattr gl "get".toList s4) fun get s5 =>
                    E.call get [E.ofStr "__name__".toList, E.ofStr "__main__".toList] s5)
            fun e2 s6 =>
              if E.catches e2 "AttributeError" || E.catches e2 "ValueError" then .ok module s6
              else .error e2 s6
        else .error e s1)

@[simp] theorem thenR_ok {α β : Type} (a : α) (s : σ) (k : α → σ → EStateM.Result PyExc σ β) :
    thenR (.ok a s) k = k a s := rfl

theorem thenR_ite {α β : Type} (c : Prop) [Decidable c] (x y : EStateM.Result PyExc σ α)
    (k : α → σ → EStateM.Result PyExc σ β) :
    thenR (if c then x else y) k = if c then thenR x k else thenR y k := by
  split <;> rfl

theorem thenR_congr {α β : Type} (r : EStateM.Result PyExc σ α) (k k' : α → σ → EStateM.Result PyExc σ β)
    (h : ∀ a s1, k a s1 = k' a s1) : thenR r k = thenR r k' := by
  cases r <;> simp [thenR, h]

theorem catchR_congr {α : Type} (r r' : EStateM.Result PyExc σ α) (h h' : PyExc → σ → EStateM.Result PyExc σ α)
    (hr : r = r') (hh : ∀ e s1, h e s1 = h' e s1) : catchR r h = catchR r' h' := by
  subst hr; cases r <;> simp [catchR, hh]

/-- Closes an equation between a body run step by step and its statement: under each `thenR`/`catchR` continuation,
push the state into every `match`/`if` and the monadic steps, and split. -/
macro "mk_close" : tactic => `(tactic| repeat' (first
  | rfl
  | (apply thenR_congr; intro _ _)
  | (apply catchR_congr; rfl; intro _ _)
  | (simp only [bindR, pure_apply, throw_apply, get_apply, iteApp, modify_apply, thenR_ok, thenR_error, thenR_assoc, thenR_ite]; done)
  | (simp only [bindR, pure_apply, throw_apply, get_apply, iteApp, modify_apply, thenR_ok, thenR_error, thenR_assoc, thenR_ite])
  | split))

theorem catchR_tryCatch {α : Type} (x : PyS σ α) (h : PyExc → PyS σ α) (s : σ) :
    (tryCatch x h : PyS σ α) s = catchR (x s) (fun e s1 => h e s1) := by
  rw [tryCatch_apply]; cases x s <;> rfl

theorem makeDataclassWhole_proven (E : DcEnv σ O) (M : MkEnv σ O) : MakeDataclassWhole E M := by
  intro boolO clsName fields bases nsOpt k module decorator s
  simp only [makeDataclassS, mkFuel, decoKw, DcKw.bound, bindR, iteApp, pure_apply, allocS_apply, modify_apply,
    List.map, List.zip, List.zipWith] <;> mk_close

theorem makeDataclassContainers_proven (E : DcEnv σ O) (M : MkEnv σ O) : MakeDataclassContainers E M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key h i s; rfl
  · intro key k' h h' rest i s
    simp only [hFind, bindR, iteApp, pure_apply, beq_iff_eq] <;> mk_close
  · intro what key s
    simp only [hashIn, catchR_tryCatch, throw_apply, iteApp, beq_iff_eq] <;> mk_close
  · intro d key v s; simp only [hPut, bindR, pure_apply] <;> mk_close
  · intro st key s; simp only [hHas, bindR, pure_apply] <;> mk_close
  · intro st key s; simp only [hAdd, bindR, pure_apply] <;> mk_close
  · intro name s; rfl

theorem unpackItems_length (E : DcEnv σ O) (it : O) (n : Nat) :
    ∀ (m : Nat) (acc xs : List O) (s s' : σ), unpackItems E it n m acc s = .ok xs s' → xs.length = acc.length + m := by
  intro m
  induction m with
  | zero => intro acc xs s s' h; cases h; simp
  | succ m ih =>
    intro acc xs s s' h
    simp only [unpackItems, bindR] at h
    cases hn : E.next it s with
    | error e s1 => rw [hn] at h; cases h
    | ok o s1 =>
      rw [hn] at h
      cases o with
      | none => simp only [thenR, throw_apply] at h; cases h
      | some x =>
        simp only [thenR] at h
        have := ih _ _ _ _ h
        simp at this; omega

theorem unpackN_length (E : DcEnv σ O) (M : MkEnv σ O) (v : O) (n : Nat) (xs : List O) (s s' : σ)
    (h : unpackN E M v n s = .ok xs s') : xs.length = n := by
  simp only [unpackN, bindR, catchR_tryCatch] at h
  cases h1 : catchR (E.iter v s) _ with
  | error e s1 => rw [h1] at h; cases h
  | ok it s1 =>
    rw [h1] at h
    simp only [thenR] at h
    cases h2 : unpackItems E it n n [] s1 with
    | error e s2 => rw [h2] at h; cases h
    | ok ys s2 =>
      rw [h2] at h
      have hl := unpackItems_length E it n n [] ys s1 s2 h2
      simp only [thenR] at h
      cases h3 : E.next it s2 with
      | error e s3 => rw [h3] at h; cases h
      | ok o s3 =>
        rw [h3] at h
        cases o with
        | none => simp only [thenR, pure_apply] at h; cases h; simpa using hl
        | some _ =>
          simp only [thenR, bindR, get_apply] at h
          revert h
          cases M.exactLen s3 v with
          | none => intro h; cases h
          | some ll => intro h; by_cases hl : ll > (n : Int) <;> simp [hl, throw_apply] at h

theorem makeDataclassLoop_proven (E : DcEnv σ O) (M : MkEnv σ O) : MakeDataclassLoop E M := by
  refine ⟨?_, ?_, ?_, ?_, fun v n xs s s' h => unpackN_length E M v n xs s s' h, ?_, ?_, ?_, ?_⟩
  · intro it n acc s; rfl
  · intro it n m acc s; simp only [unpackItems, bindR, pure_apply, throw_apply] <;> mk_close
  · intro v n s
    simp only [unpackN, bindR, catchR_tryCatch, pure_apply, throw_apply, get_apply, iteApp] <;> mk_close <;>
      simp_all [throw_apply, iteApp] <;> intro h <;> omega
  · intro acc item s
    simp only [splitItem, bindR, iteApp, pure_apply, throw_apply, beq_iff_eq] <;> mk_close
  · intro acc name tp s
    simp only [checkName, bindR, iteApp, pure_apply, throw_apply] <;> mk_close
  · intro acc item s; simp only [fieldItem, bindR] <;> mk_close
  · intro it acc s; rfl
  · intro it fuel acc s; simp only [fieldLoop, bindR, pure_apply] <;> mk_close

theorem makeDataclassInner_proven (E : DcEnv σ O) (M : MkEnv σ O) : MakeDataclassInner E M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c format s
    simp only [getAny, bindR, iteApp, pure_apply, throw_apply, get_apply, notImpl] <;> mk_close
  · intro c format acc s; rfl
  · intro c format key t rest acc s; simp only [annosLoop, bindR] <;> mk_close
  · intro c format s
    simp only [annotateMethodBody, bindR, iteApp, pure_apply, allocS_apply] <;> mk_close
  · intro c ns s; simp only [execBodyBody, bindR, pure_apply] <;> mk_close
  · intro module s
    simp only [moduleOf, bindR, iteApp, pure_apply, throw_apply, catchR_tryCatch] <;> mk_close

/-- `make_dataclass`, every outcome of the body and of each phase. -/
def MakeDataclassExact : Prop :=
  ∀ (E : DcEnv σ O) (M : MkEnv σ O),
    MakeDataclassWhole E M ∧ MakeDataclassContainers E M ∧ MakeDataclassLoop E M ∧ MakeDataclassInner E M

theorem makeDataclassExact_proven : @MakeDataclassExact σ O := fun E M =>
  ⟨makeDataclassWhole_proven E M, makeDataclassContainers_proven E M, makeDataclassLoop_proven E M,
   makeDataclassInner_proven E M⟩

end PyLean.CoreLibs.EnumDC
