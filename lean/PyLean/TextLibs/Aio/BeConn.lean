import PyLean.TextLibs.Aio.BeServe
import PyLean.TextLibs.Aio.BeTasks
import PyLean.TextLibs.Sy.Cond

/-! Lib/asyncio/base_events.py, CPython 3.15.2: names and addresses, transports, pipes, sub-processes, sendfile() and start_tls() of BaseEventLoop, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Small parts -/
def valueE (t : String) : X := builtinX "ValueError" [] (cs t)
/-- `v != n` for a number n -/
def neNum (v : V) (n : Int) : M V := if isObj v = true then call "!=" [v, .int n] else return .bool (!sameVal v (.int n))
def NeNum {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "!=" [v, .int n] s) y K) ∧ (¬isObj v = true → (SameVal v (.int n) → K (.bool false) s) ∧ (¬SameVal v (.int n) → K (.bool true) s))
theorem neNum_iff {β : Type} {v n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NeNum v n w s y K ↔ y = Then (neNum v n w s) k := by
  unfold NeNum neNum; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal v (.int n) with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)

/-! ### The time of a look-up, in milliseconds with three digits (:925) -/
/-- n is the whole number that is nearest to q, and the even one of two. -/
def Near (q : Rat) (n : Int) : Prop := (n : Rat) - 1 / 2 ≤ q ∧ q ≤ (n : Rat) + 1 / 2 ∧ ((n : Rat) - 1 / 2 = q ∨ q = (n : Rat) + 1 / 2 → n % 2 = 0)
def nearest (q : Rat) : Int := let f := (q + 1 / 2).floor; if (f : Rat) = q + 1 / 2 ∧ f % 2 = 1 then f - 1 else f
theorem near_nearest (q : Rat) : Near q (nearest q) := by
  have a := Rat.floor_le (q + 1 / 2); have b : q + 1 / 2 < ((q + 1 / 2).floor : Rat) + 1 := by have := @Rat.lt_floor (q + 1 / 2); grind
  unfold Near nearest; dsimp only; split
  · next h => refine ⟨by push_cast; grind, by push_cast; grind, fun _ => by omega⟩
  · next h => refine ⟨by grind, by grind, fun c => ?_⟩
              have : ((q + 1 / 2).floor : Rat) = q + 1 / 2 := by grind
              have : ¬(q + 1 / 2).floor % 2 = 1 := fun x => h ⟨this, x⟩
              omega
theorem near_one {q n m} (h : Near q n) (g : Near q m) : n = m := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨d, e, f⟩ := g
  have x : (n : Rat) ≤ (m : Rat) + 1 := by grind
  have z : (m : Rat) ≤ (n : Rat) + 1 := by grind
  have x' : n ≤ m + 1 := by have : (n : Rat) ≤ ((m + 1 : Int) : Rat) := by push_cast; exact x
                            exact Rat.intCast_le_intCast.1 this
  have z' : m ≤ n + 1 := by have : (m : Rat) ≤ ((n + 1 : Int) : Rat) := by push_cast; exact z
                            exact Rat.intCast_le_intCast.1 this
  rcases Int.lt_trichotomy n m with l | l | l
  · have k : m = n + 1 := by omega
    subst k; have := c (.inr (by push_cast at d ⊢; grind)); have := f (.inl (by push_cast at d ⊢; grind)); omega
  · exact l
  · have k : n = m + 1 := by omega
    subst k; have := f (.inr (by push_cast at a ⊢; grind)); have := c (.inl (by push_cast at a ⊢; grind)); omega
/-- `format(x, '.3f')` for a finite x whose size is n thousandths, rounded -/
def milliT (neg : Bool) (n : Nat) : T := (if neg = true then cs "-" else []) ++ (Bd.num (n / 1000) ++ (cs "." ++ (Bd.num (n / 100 % 10) ++ (Bd.num (n / 10 % 10) ++ Bd.num (n % 10)))))
def sizeOf (x : F64) : Rat := if x.toRat < 0 then -x.toRat else x.toRat
def dot3 (x : F64) : T := if x.isNaN = true then cs "nan" else if x.isInf = true then (if x.sign = true then cs "-inf" else cs "inf") else milliT x.sign (nearest (sizeOf x * 1000)).toNat
def Dot3 (x : F64) (t : T) : Prop := (x.isNaN = true → t = cs "nan") ∧ (¬x.isNaN = true → (x.isInf = true → t = if x.sign = true then cs "-inf" else cs "inf") ∧ (¬x.isInf = true → ∀ n, Near (sizeOf x * 1000) n → t = milliT x.sign n.toNat))
theorem dot3_iff {x t} : Dot3 x t ↔ t = dot3 x := by
  unfold Dot3 dot3
  by_cases h : x.isNaN = true
  · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun n => absurd h n⟩⟩
  rw [if_neg h]; by_cases g : x.isInf = true
  · rw [if_pos g]; exact ⟨fun l => (l.2 h).1 g, fun l => ⟨fun q => absurd q h, fun _ => ⟨fun _ => l, fun n => absurd g n⟩⟩⟩
  · rw [if_neg g]; exact ⟨fun l => (l.2 h).2 g _ (near_nearest _), fun l => ⟨fun q => absurd q h, fun _ => ⟨fun q => absurd q g, fun _ n e => by rw [near_one e (near_nearest _)]; exact l⟩⟩⟩
def strOf : V → Option T | .str t => some t | _ => none
/-- 1e3 -/
def e3 : F64 := F64.ofBits 0x408F400000000000
def tooBig : X := builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")
def isSeq (v : V) : Bool := isTuple v || (rawIn v).isSome || (match v with | .str _ => true | _ => kindName v = cs "list")
/-- `d * 1e3` -/
def milliOf (d : V) : L V := do if isObj d = true then fn "*" [d,fltV e3] [] >>= fun v => return v else optL (fltOf d) (fun x => (return fltV (F64.mul x e3))) (optL (numOf d) (fun i => (do if (F64.ofInt i).isInf = true then fail tooBig else return fltV (F64.mul (F64.ofInt i) e3))) (do if isSeq d = true then fail (typeX (cs "can't multiply sequence by non-int of type 'float'")) else fail (typeX (cs "unsupported operand type(s) for *: '" ++ (kindName d ++ cs "' and 'float'")))))
def MilliOf (d : V) (w : World) (s : S) (y : R V) : Prop := (isObj d = true → On (w.ask "*" [d,fltV e3] s []) y fun v s => y = (.ok (v), s)) ∧ (¬(isObj d = true) → (∀ x, (fltOf d) = some x → y = (.ok (fltV (F64.mul x e3)), s)) ∧ ((fltOf d) = none → (∀ i, (numOf d) = some i → ((F64.ofInt i).isInf = true → y = (.error tooBig, s)) ∧ (¬((F64.ofInt i).isInf = true) → y = (.ok (fltV (F64.mul (F64.ofInt i) e3)), s))) ∧ ((numOf d) = none → (isSeq d = true → y = (.error (typeX (cs "can't multiply sequence by non-int of type 'float'")), s)) ∧ (¬(isSeq d = true) → y = (.error (typeX (cs "unsupported operand type(s) for *: '" ++ (kindName d ++ cs "' and 'float'"))), s)))))
theorem milliOf_iff {d w s y} : MilliOf d w s y ↔ Gives (milliOf d) w s y := by
  unfold MilliOf milliOf; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (optL_iff (fun _ => gives_pure) (optL_iff (fun _ => gives_if (gives_raise) (gives_pure)) (gives_if (gives_raise) (gives_raise))))
/-- `format(v, '.3f')` -/
def threeOf (v : V) : L T := do if isObj v = true then do let z ← fn "format" [v,st ".3f"] []; optL (strOf z) (fun t => (return t)) (fail badShape) else optL (fltOf v) (fun x => (do let t := dot3 x; return t)) (optL (numOf v) (fun i => (do if (F64.ofInt i).isInf = true then fail tooBig else do let t := dot3 (F64.ofInt i); return t)) (do if (strOf v).isSome = true then fail (valueE "Unknown format code 'f' for object of type 'str'") else fail (typeX (cs "unsupported format string passed to " ++ (kindName v ++ cs ".__format__")))))
def ThreeOf (v : V) (w : World) (s : S) (y : R T) : Prop := (isObj v = true → On (w.ask "format" [v,st ".3f"] s []) y fun z s => (∀ t, (strOf z) = some t → y = (.ok (t), s)) ∧ ((strOf z) = none → y = (.error badShape, s))) ∧ (¬(isObj v = true) → (∀ x, (fltOf v) = some x → ∀ t, Dot3 x t → y = (.ok (t), s)) ∧ ((fltOf v) = none → (∀ i, (numOf v) = some i → ((F64.ofInt i).isInf = true → y = (.error tooBig, s)) ∧ (¬((F64.ofInt i).isInf = true) → ∀ t, Dot3 (F64.ofInt i) t → y = (.ok (t), s))) ∧ ((numOf v) = none → ((strOf v).isSome = true → y = (.error (valueE "Unknown format code 'f' for object of type 'str'"), s)) ∧ (¬((strOf v).isSome = true) → y = (.error (typeX (cs "unsupported format string passed to " ++ (kindName v ++ cs ".__format__"))), s)))))
theorem threeOf_iff {v w s y} : ThreeOf v w s y ↔ Gives (threeOf v) w s y := by
  unfold ThreeOf threeOf; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) (optL_iff (fun _ => (one_iff fun _ => dot3_iff).trans (gives_pure)) (optL_iff (fun _ => gives_if (gives_raise) ((one_iff fun _ => dot3_iff).trans (gives_pure))) (gives_if (gives_raise) (gives_raise))))
/-! ### Names and addresses (:910-944, 1520-1538) -/
structure AskBy where
  o : V
  host : V
  port : V
  family : V
  type : V
  proto : V
  flags : V
/-- `if v: msg.append(f'k={v!r}')` -/
def cnPart (k : String) (v : V) (l : List T) : L (List T) := do let b ← lift (truthM v); if b = true then do let r ← lift (repA v); return l ++ [cs k ++ (cs "=" ++ r)] else return l
def CnPart (k : String) (v : V) (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := Truth v w s y fun b s => (b = true → RepW w y .whole v s fun r s => y = (.ok (l ++ [cs k ++ (cs "=" ++ r)]), s)) ∧ (¬b = true → y = (.ok (l), s))
theorem cnPart_iff {k v l w s y} : CnPart k v l w s y ↔ Gives (cnPart k v l) w s y := by
  unfold CnPart cnPart; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure) (gives_pure)
/-- _getaddrinfo_debug(host, port, family, type, proto, flags) -/
def cnDebug (a : AskBy) : L V := do let h ← lift (fmtA a.host); let p ← lift (repA a.port); let l ← cnPart "family" a.family [h ++ (cs ":" ++ p)]; let l ← cnPart "type" a.type l; let l ← cnPart "proto" a.proto l; let l ← cnPart "flags" a.flags l; let _ ← fn "logger.debug" [st "Get address info %s",.str (Ut.joinT (cs ", ") l)] []; let u ← me a.o "time" [] []; let i ← fn "socket.getaddrinfo" [a.host,a.port,a.family,a.type,a.proto,a.flags] []; let z ← me a.o "time" [] []; let d ← lift (subM z u); let m ← milliOf d; let m ← threeOf m; let r ← lift (repA i); let t := V.str (cs "Getting address info " ++ (Ut.joinT (cs ", ") l ++ (cs " took " ++ (m ++ (cs "ms: " ++ r))))); let x ← rd a.o "slow_callback_duration"; let g ← lift (geM d x); let b ← lift (truthM g); if b = true then do let _ ← fn "logger.info" [t] []; return i else do let _ ← fn "logger.debug" [t] []; return i
def CnDebug (a : AskBy) (w : World) (s : S) (y : R V) : Prop := FmtA a.host w s y fun h s => RepW w y .whole a.port s fun p s => Behind (CnPart "family" a.family [h ++ (cs ":" ++ p)] w s) y fun l s => Behind (CnPart "type" a.type l w s) y fun l s => Behind (CnPart "proto" a.proto l w s) y fun l s => Behind (CnPart "flags" a.flags l w s) y fun l s => On (w.ask "logger.debug" [st "Get address info %s",.str (Ut.joinT (cs ", ") l)] s []) y fun _ s => MethK a.o "time" [] [] w s y fun u s => On (w.ask "socket.getaddrinfo" [a.host,a.port,a.family,a.type,a.proto,a.flags] s []) y fun i s => MethK a.o "time" [] [] w s y fun z s => SubAt z u w s y fun d s => Behind (MilliOf d w s) y fun m s => Behind (ThreeOf m w s) y fun m s => RepW w y .whole i s fun r s => (let t := V.str (cs "Getting address info " ++ (Ut.joinT (cs ", ") l ++ (cs " took " ++ (m ++ (cs "ms: " ++ r))))); ReadP a.o "slow_callback_duration" w s y fun x s => GeM d x w s y fun g s => Truth g w s y fun b s => (b = true → On (w.ask "logger.info" [t] s []) y fun _ s => y = (.ok (i), s)) ∧ (¬b = true → On (w.ask "logger.debug" [t] s []) y fun _ s => y = (.ok (i), s)))
theorem cnDebug_iff {a w s y} : CnDebug a w s y ↔ Gives (cnDebug a) w s y := by
  unfold CnDebug cnDebug; exact step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => cnPart_iff) fun _ _ => behind_iff (fun _ => cnPart_iff) fun _ _ => behind_iff (fun _ => cnPart_iff) fun _ _ => behind_iff (fun _ => cnPart_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => behind_iff (fun _ => milliOf_iff) fun _ _ => behind_iff (fun _ => threeOf_iff) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
structure InfoBy where
  o : V
  host : V
  port : V
  family : Option V
  type : Option V
  proto : Option V
  flags : Option V
/-- The function that looks the name up -/
def cnFinder (o : V) : L V := do let d ← flagL o "_debug"; if d = true then rd o "_getaddrinfo_debug" >>= fun f => return f else return cls "socket.getaddrinfo"
def CnFinder (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_debug" w s) y fun d s => (d = true → ReadP o "_getaddrinfo_debug" w s y fun f s => y = (.ok (f), s)) ∧ (¬d = true → y = (.ok (cls "socket.getaddrinfo"), s))
theorem cnFinder_iff {o w s y} : CnFinder o w s y ↔ Gives (cnFinder o) w s y := by
  unfold CnFinder cnFinder; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)
/-- getaddrinfo(host, port, *, family=0, type=0, proto=0, flags=0) -/
def cnInfo (a : InfoBy) : L V := do let f := dflt a.family (.int 0); let t := dflt a.type (.int 0); let p := dflt a.proto (.int 0); let g := dflt a.flags (.int 0); let q ← cnFinder a.o; let c ← me a.o "run_in_executor" [.none,q,a.host,a.port,f,t,p,g] []; awaitL c >>= fun r => return r
def CnInfo (a : InfoBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.family (.int 0) f → ∀ t, Arg a.type (.int 0) t → ∀ p, Arg a.proto (.int 0) p → ∀ g, Arg a.flags (.int 0) g → Behind (CnFinder a.o w s) y fun q s => MethK a.o "run_in_executor" [.none,q,a.host,a.port,f,t,p,g] [] w s y fun c s => Awaited c w s y fun r s => y = (.ok (r), s)
theorem cnInfo_iff {a w s y} : CnInfo a w s y ↔ Gives (cnInfo a) w s y := by
  unfold CnInfo cnInfo; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => cnFinder_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure))))
/-- getnameinfo(sockaddr, flags=0) -/
def cnName (a : V × V × Option V) : L V := do let g := dflt a.2.2 (.int 0); let c ← me a.1 "run_in_executor" [.none,cls "socket.getnameinfo",a.2.1,g] []; awaitL c >>= fun r => return r
def CnName (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.2.2 (.int 0) g → MethK a.1 "run_in_executor" [.none,cls "socket.getnameinfo",a.2.1,g] [] w s y fun c s => Awaited c w s y fun r s => y = (.ok (r), s)
theorem cnName_iff {a w s y} : CnName a w s y ↔ Gives (cnName a) w s y := by
  unfold CnName cnName; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure)
structure ResolveBy where
  o : V
  address : V
  family : Option V
  type : Option V
  proto : Option V
  flags : Option V
  loop : V
/-- _ensure_resolved(address, *, family=0, type=SOCK_STREAM, proto=0, flags=0, loop) -/
def cnResolve (a : ResolveBy) : L V := do let f := dflt a.family (.int 0); let t := dflt a.type (.int 1); let p := dflt a.proto (.int 0); let g := dflt a.flags (.int 0); let x ← lift (cutM a.address "slice(None, 2, None)" (fun _ l => l.take 2)); let l ← lift ((unpackS 2) x); let x ← lift (cutM a.address "slice(2, None, None)" (fun _ l => l.drop 2)); let m ← starL x; let i ← fn "_ipaddr_info" ([nthV l 0,nthV l 1,f,t,p] ++ m) []; if i = .none then do let c ← me a.loop "getaddrinfo" [nthV l 0,nthV l 1] [(cs "family",f),(cs "type",t),(cs "proto",p),(cs "flags",g)]; awaitL c >>= fun r => return r else lift (newOf [i]) >>= fun r => return r
def CnResolve (a : ResolveBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.family (.int 0) f → ∀ t, Arg a.type (.int 1) t → ∀ p, Arg a.proto (.int 0) p → ∀ g, Arg a.flags (.int 0) g → Cut a.address "slice(None, 2, None)" (fun _ l => l.take 2) w s y fun x s => (UnpackS 2) x w s y fun l s => Cut a.address "slice(2, None, None)" (fun _ l => l.drop 2) w s y fun x s => Behind (StarL x w s) y fun m s => On (w.ask "_ipaddr_info" ([nthV l 0,nthV l 1,f,t,p] ++ m) s []) y fun i s => (i = .none → MethK a.loop "getaddrinfo" [nthV l 0,nthV l 1] [(cs "family",f),(cs "type",t),(cs "proto",p),(cs "flags",g)] w s y fun c s => Awaited c w s y fun r s => y = (.ok (r), s)) ∧ (¬i = .none → NewOf [i] s y fun r s => y = (.ok (r), s))
theorem cnResolve_iff {a w s y} : CnResolve a w s y ↔ Gives (cnResolve a) w s y := by
  unfold CnResolve cnResolve; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => cut_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => cut_iff h) fun _ _ => behind_iff (fun _ => starL_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure)))))
def osErr (t : T) : X := builtinX "OSError" [] t
/-- _create_server_getaddrinfo(host, port, family, flags) -/
def cnServeInfo (a : V × V × V × V × V) : L V := do let c ← me a.1 "_ensure_resolved" [V.list [a.2.1,a.2.2.1]] [(cs "family",a.2.2.2.1),(cs "type",.int 1),(cs "flags",a.2.2.2.2),(cs "loop",a.1)]; let r ← awaitL c; let b ← lift (truthM r); if b = true then return r else do let h ← lift (repA a.2.1); fail (osErr (cs "getaddrinfo(" ++ (h ++ cs ") returned empty list")))
def CnServeInfo (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_ensure_resolved" [V.list [a.2.1,a.2.2.1]] [(cs "family",a.2.2.2.1),(cs "type",.int 1),(cs "flags",a.2.2.2.2),(cs "loop",a.1)] w s y fun c s => Awaited c w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole a.2.1 s fun h s => y = (.error (osErr (cs "getaddrinfo(" ++ (h ++ cs ") returned empty list"))), s))
theorem cnServeInfo_iff {a w s y} : CnServeInfo a w s y ↔ Gives (cnServeInfo a) w s y := by
  unfold CnServeInfo cnServeInfo; exact step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)

/-! ### sock_sendfile(), sendfile() and their checks (:946-966, 993-1015, 1251-1299) -/
structure SendBy where
  o : V
  sock : V
  file : V
  offset : Option V
  count : Option V
  fallback : Option V
/-- `self._debug and sock.gettimeout() != 0` -/
def cnBlocks (o k : V) : L Bool := do let d ← flagL o "_debug"; if d = true then do let t ← me k "gettimeout" [] []; let u ← lift (neNum t 0); lift (truthM u) >>= fun b => return b else return false
def CnBlocks (o k : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_debug" w s) y fun d s => (d = true → MethK k "gettimeout" [] [] w s y fun t s => NeNum t 0 w s y fun u s => Truth u w s y fun b s => y = (.ok (b), s)) ∧ (¬d = true → y = (.ok (false), s))
theorem cnBlocks_iff {o k w s y} : CnBlocks o k w s y ↔ Gives (cnBlocks o k) w s y := by
  unfold CnBlocks cnBlocks; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- sock_sendfile(sock, file, offset=0, count=None, *, fallback=True) -/
def cnSockSend (a : SendBy) : L V := do let x := dflt a.offset (.int 0); let c := dflt a.count .none; let f := dflt a.fallback (.bool true); let b ← cnBlocks a.o a.sock; if b = true then fail (valueE "the socket must be non-blocking") else do let _ ← fn "_check_ssl_socket" [a.sock] []; let _ ← me a.o "_check_sendfile_params" [a.sock,a.file,x,c] []; match ← tryL (α := V) (do let t ← me a.o "_sock_sendfile_native" [a.sock,a.file,x,c] []; awaitL t >>= fun r => return r) ["SendfileNotAvailableError"] with | .inl e => (do let b ← lift (truthM f); if b = true then do let t ← me a.o "_sock_sendfile_fallback" [a.sock,a.file,x,c] []; awaitL t >>= fun r => return r else fail e) | .inr r => (return r)
def CnSockSend (a : SendBy) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.offset (.int 0) x → ∀ c, Arg a.count .none c → ∀ f, Arg a.fallback (.bool true) f → Behind (CnBlocks a.o a.sock w s) y fun b s => (b = true → y = (.error (valueE "the socket must be non-blocking"), s)) ∧ (¬b = true → On (w.ask "_check_ssl_socket" [a.sock] s []) y fun _ s => MethK a.o "_check_sendfile_params" [a.sock,a.file,x,c] [] w s y fun _ s => Caught (fun z' : R V => MethK a.o "_sock_sendfile_native" [a.sock,a.file,x,c] [] w s z' fun t s => Awaited t w s z' fun r s => z' = (.ok (r), s)) ["SendfileNotAvailableError"] y (fun e s => Truth f w s y fun b s => (b = true → MethK a.o "_sock_sendfile_fallback" [a.sock,a.file,x,c] [] w s y fun t s => Awaited t w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.error e, s))) (fun r s => y = (.ok (r), s)))
theorem cnSockSend_iff {a w s y} : CnSockSend a w s y ↔ Gives (cnSockSend a) w s y := by
  unfold CnSockSend cnSockSend; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => cnBlocks_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (gives_raise)) (fun _ _ => gives_pure)))))
def noSend (t : T) : X := builtinX "SendfileNotAvailableError" ["RuntimeError"] t
/-- _sock_sendfile_native(sock, file, offset, count) -/
def cnSockNative (a : V × V × V × V × V) : L V := do let r ← lift (repA a.2.1); let t ← lift (repA a.2.2.1); fail (noSend (cs "syscall sendfile is not available for socket " ++ (r ++ (cs " and file " ++ (t ++ cs " combination")))))
def CnSockNative (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2.1 s fun r s => RepW w y .whole a.2.2.1 s fun t s => y = (.error (noSend (cs "syscall sendfile is not available for socket " ++ (r ++ (cs " and file " ++ (t ++ cs " combination"))))), s)
theorem cnSockNative_iff {a w s y} : CnSockNative a w s y ↔ Gives (cnSockNative a) w s y := by
  unfold CnSockNative cnSockNative; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
def cnNative (_ : V × V × V × V × V) : L V := fail (noSend (cs "sendfile syscall is not supported"))
/-- _sendfile_native(transp, file, offset, count): a constant body -/
def CnNative (_ : V × V × V × V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (noSend (cs "sendfile syscall is not supported")), s)
theorem cnNative_iff {a w s y} : CnNative a w s y ↔ Gives (cnNative a) w s y := gives_raise
def cnCheckCount (c : V) : L V := do if c = .none then return .none else do let i ← askF "isinstance" [c,cls "int"] []; if i = true then do let l ← lift (loM c (.int 0)); let b ← lift (truthM l); if b = true then do let r ← lift (repA c); fail (valueX (cs "count must be a positive integer (got " ++ (r ++ cs ")"))) else return .none else do let r ← lift (repA c); fail (typeX (cs "count must be a positive integer (got " ++ (r ++ cs ")")))
def CnCheckCount (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok (.none), s)) ∧ (¬c = .none → Behind (AskF "isinstance" [c,cls "int"] [] w s) y fun i s => (i = true → LoM c (.int 0) w s y fun l s => Truth l w s y fun b s => (b = true → RepW w y .whole c s fun r s => y = (.error (valueX (cs "count must be a positive integer (got " ++ (r ++ cs ")"))), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬i = true → RepW w y .whole c s fun r s => y = (.error (typeX (cs "count must be a positive integer (got " ++ (r ++ cs ")"))), s)))
theorem cnCheckCount_iff {c w s y} : CnCheckCount c w s y ↔ Gives (cnCheckCount c) w s y := by
  unfold CnCheckCount cnCheckCount; exact gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))
def cnCheckOffset (x : V) : L V := do let i ← askF "isinstance" [x,cls "int"] []; if i = true then do let l ← lift (ltZ x (.int 0)); let b ← lift (truthM l); if b = true then do let r ← lift (repA x); fail (valueX (cs "offset must be a non-negative integer (got " ++ (r ++ cs ")"))) else return .none else do let r ← lift (repA x); fail (typeX (cs "offset must be a non-negative integer (got " ++ (r ++ cs ")")))
def CnCheckOffset (x : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [x,cls "int"] [] w s) y fun i s => (i = true → LtZ x (.int 0) w s y fun l s => Truth l w s y fun b s => (b = true → RepW w y .whole x s fun r s => y = (.error (valueX (cs "offset must be a non-negative integer (got " ++ (r ++ cs ")"))), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬i = true → RepW w y .whole x s fun r s => y = (.error (typeX (cs "offset must be a non-negative integer (got " ++ (r ++ cs ")"))), s))
theorem cnCheckOffset_iff {x w s y} : CnCheckOffset x w s y ↔ Gives (cnCheckOffset x) w s y := by
  unfold CnCheckOffset cnCheckOffset; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- _check_sendfile_params(sock, file, offset, count) -/
def cnCheck (a : V × V × V × V × V) : L V := do let m ← tryA a.2.2.1 "mode"; let b ← lift (inList "b" (m.getD (st "b"))); if b = true then do let t ← rd a.2.1 "type"; let q ← lift (eqZ t (.int 1)); let b ← lift (truthM q); if b = true then do let _ ← cnCheckCount a.2.2.2.2; cnCheckOffset a.2.2.2.1 else fail (valueE "only SOCK_STREAM type sockets are supported") else fail (valueE "file should be opened in binary mode")
def CnCheck (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (TryA a.2.2.1 "mode" w s) y fun m s => InList "b" (m.getD (st "b")) w s y fun b s => (b = true → ReadP a.2.1 "type" w s y fun t s => EqZ w y t (.int 1) s fun q s => Truth q w s y fun b s => (b = true → Behind (CnCheckCount a.2.2.2.2 w s) y fun _ s => CnCheckOffset a.2.2.2.1 w s y) ∧ (¬b = true → y = (.error (valueE "only SOCK_STREAM type sockets are supported"), s))) ∧ (¬b = true → y = (.error (valueE "file should be opened in binary mode"), s))
theorem cnCheck_iff {a w s y} : CnCheck a w s y ↔ Gives (cnCheck a) w s y := by
  unfold CnCheck cnCheck; exact behind_iff (fun _ => tryA_iff) fun _ _ => step_iff (fun _ h => inList_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cnCheckCount_iff) fun _ _ => cnCheckOffset_iff) (gives_raise)) (gives_raise)
/-- What sendfile() does when it does not send natively -/
def cnSendSlow (a : SendBy) (x c f : V) : L V := do let b ← lift (truthM f); if b = true then do let t ← me a.o "_sendfile_fallback" [a.sock,a.file,x,c] []; awaitL t >>= fun r => return r else do let r ← lift (repA a.sock); fail (rtX (cs "fallback is disabled and native sendfile is not supported for transport " ++ r))
def CnSendSlow (a : SendBy) (x c f : V) (w : World) (s : S) (y : R V) : Prop := Truth f w s y fun b s => (b = true → MethK a.o "_sendfile_fallback" [a.sock,a.file,x,c] [] w s y fun t s => Awaited t w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole a.sock s fun r s => y = (.error (rtX (cs "fallback is disabled and native sendfile is not supported for transport " ++ r)), s))
theorem cnSendSlow_iff {a x c f w s y} : CnSendSlow a x c f w s y ↔ Gives (cnSendSlow a x c f) w s y := by
  unfold CnSendSlow cnSendSlow; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- sendfile(transport, file, offset=0, count=None, *, fallback=True); a.sock is the transport. -/
def cnSend (a : SendBy) : L V := do let x := dflt a.offset (.int 0); let c := dflt a.count .none; let f := dflt a.fallback (.bool true); let b ← askB a.sock "is_closing" [] []; if b = true then fail (rtX (cs "Transport is closing")) else do let m ← tryA a.sock "_sendfile_compatible"; if m.getD (cls "constants._SendfileMode.UNSUPPORTED") = cls "constants._SendfileMode.UNSUPPORTED" then do let r ← lift (repA a.sock); fail (rtX (cs "sendfile is not supported for transport " ++ r)) else do if m = some (cls "constants._SendfileMode.TRY_NATIVE") then do match ← tryL (α := V) (do let t ← me a.o "_sendfile_native" [a.sock,a.file,x,c] []; awaitL t >>= fun r => return r) ["SendfileNotAvailableError"] with | .inl e => (do let b ← lift (truthM f); if b = true then cnSendSlow a x c f else fail e) | .inr r => (return r) else cnSendSlow a x c f
def CnSend (a : SendBy) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.offset (.int 0) x → ∀ c, Arg a.count .none c → ∀ f, Arg a.fallback (.bool true) f → Behind (AskB a.sock "is_closing" [] [] w s) y fun b s => (b = true → y = (.error (rtX (cs "Transport is closing")), s)) ∧ (¬b = true → Behind (TryA a.sock "_sendfile_compatible" w s) y fun m s => (m.getD (cls "constants._SendfileMode.UNSUPPORTED") = cls "constants._SendfileMode.UNSUPPORTED" → RepW w y .whole a.sock s fun r s => y = (.error (rtX (cs "sendfile is not supported for transport " ++ r)), s)) ∧ (¬(m.getD (cls "constants._SendfileMode.UNSUPPORTED") = cls "constants._SendfileMode.UNSUPPORTED") → (m = some (cls "constants._SendfileMode.TRY_NATIVE") → Caught (fun z' : R V => MethK a.o "_sendfile_native" [a.sock,a.file,x,c] [] w s z' fun t s => Awaited t w s z' fun r s => z' = (.ok (r), s)) ["SendfileNotAvailableError"] y (fun e s => Truth f w s y fun b s => (b = true → CnSendSlow a x c f w s y) ∧ (¬b = true → y = (.error e, s))) (fun r s => y = (.ok (r), s))) ∧ (¬(m = some (cls "constants._SendfileMode.TRY_NATIVE")) → CnSendSlow a x c f w s y)))
theorem cnSend_iff {a w s y} : CnSend a w s y ↔ Gives (cnSend a) w s y := by
  unfold CnSend cnSend; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => tryA_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_if (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (cnSendSlow_iff) (gives_raise)) (fun _ _ => gives_pure)) (cnSendSlow_iff))))))

/-! ### Transports (:1215-1249, 1326-1384, 1685-1744) -/
structure WireBy where
  o : V
  sock : V
  factory : V
  ssl : V
  host : V
  side : Option V
  hand : Option V
  shut : Option V
  context : Option V
def cnContext (c : V) : L V := do if c = .none then fn "contextvars.copy_context" [] [] >>= fun x => return x else return c
def CnContext (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → On (w.ask "contextvars.copy_context" [] s []) y fun x s => y = (.ok (x), s)) ∧ (¬c = .none → y = (.ok (c), s))
theorem cnContext_iff {c w s y} : CnContext c w s y ↔ Gives (cnContext c) w s y := by
  unfold CnContext cnContext; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The transport, the protocol and the waiter -/
def cnMade (a : WireBy) (d hs sh cx : V) : L (V × V × V) := do let _ ← me a.sock "setblocking" [.bool false] []; let x ← cnContext cx; let p ← app a.factory [] []; let u ← me a.o "create_future" [] []; let b ← lift (truthM a.ssl); if b = true then do let i ← askF "isinstance" [a.ssl,cls "bool"] []; let t ← me a.o "_make_ssl_transport" [a.sock,p,if i = true then .none else a.ssl,u] [(cs "server_side",d),(cs "server_hostname",a.host),(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh),(cs "context",x)]; return (t, p, u) else do let t ← me a.o "_make_socket_transport" [a.sock,p,u] [(cs "context",x)]; return (t, p, u)
def CnMade (a : WireBy) (d hs sh cx : V) (w : World) (s : S) (y : R (V × V × V)) : Prop := MethK a.sock "setblocking" [.bool false] [] w s y fun _ s => Behind (CnContext cx w s) y fun x s => Called a.factory [] [] w s y fun p s => MethK a.o "create_future" [] [] w s y fun u s => Truth a.ssl w s y fun b s => (b = true → Behind (AskF "isinstance" [a.ssl,cls "bool"] [] w s) y fun i s => MethK a.o "_make_ssl_transport" [a.sock,p,if i = true then .none else a.ssl,u] [(cs "server_side",d),(cs "server_hostname",a.host),(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh),(cs "context",x)] w s y fun t s => y = (.ok ((t, p, u)), s)) ∧ (¬b = true → MethK a.o "_make_socket_transport" [a.sock,p,u] [(cs "context",x)] w s y fun t s => y = (.ok ((t, p, u)), s))
theorem cnMade_iff {a d hs sh cx w s y} : CnMade a d hs sh cx w s y ↔ Gives (cnMade a d hs sh cx) w s y := by
  unfold CnMade cnMade; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => cnContext_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _create_connection_transport(sock, protocol_factory, ssl, server_hostname, server_side=False, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, context=None) -/
def cnWire (a : WireBy) : L V := do let d := dflt a.side (.bool false); let hs := dflt a.hand .none; let sh := dflt a.shut .none; let cx := dflt a.context .none; match ← tryL (α := (V × V × V)) (cnMade a d hs sh cx >>= fun z => return z) ["BaseException"] with | .inl e => (do let _ ← me a.sock "close" [] (handling e); fail e) | .inr z => (do let _ ← waitOr z.1 z.2.2; return V.list [z.1, z.2.1])
def CnWire (a : WireBy) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.side (.bool false) d → ∀ hs, Arg a.hand .none hs → ∀ sh, Arg a.shut .none sh → ∀ cx, Arg a.context .none cx → Caught (fun z' : R (V × V × V) => Behind (CnMade a d hs sh cx w s) z' fun z s => z' = (.ok (z), s)) ["BaseException"] y (fun e s => MethK a.sock "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun z s => Behind (WaitOr z.1 z.2.2 w s) y fun _ s => y = (.ok (V.list [z.1, z.2.1]), s))
theorem cnWire_iff {a w s y} : CnWire a w s y ↔ Gives (cnWire a) w s y := by
  unfold CnWire cnWire; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => cnMade_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => waitOr_iff) fun _ _ => gives_pure)))))
structure TlsBy where
  o : V
  transport : V
  protocol : V
  context : V
  side : Option V
  host : Option V
  hand : Option V
  shut : Option V
/-- What the reader r holds goes to the SSL protocol q. -/
def cnMoveBuf (r q : V) : L V := do if r = .none then return .none else do let f ← rd r "_buffer"; let b ← lift (truthM f); if b = true then do let i ← rd q "_incoming"; let _ ← me i "write" [f] []; let _ ← me f "clear" [] []; return .none else return .none
def CnMoveBuf (r q : V) (w : World) (s : S) (y : R V) : Prop := (r = .none → y = (.ok (.none), s)) ∧ (¬r = .none → ReadP r "_buffer" w s y fun f s => Truth f w s y fun b s => (b = true → ReadP q "_incoming" w s y fun i s => MethK i "write" [f] [] w s y fun _ s => MethK f "clear" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s)))
theorem cnMoveBuf_iff {r q w s y} : CnMoveBuf r q w s y ↔ Gives (cnMoveBuf r q) w s y := by
  unfold CnMoveBuf cnMoveBuf; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure))
def cnMove (d p q : V) : L V := do let b ← lift (truthM d); if b = true then do let i ← askF "isinstance" [p,cls "StreamReaderProtocol"] []; if i = true then do let r ← tryA p "_stream_reader"; cnMoveBuf (r.getD .none) q else return .none else return .none
def CnMove (d p q : V) (w : World) (s : S) (y : R V) : Prop := Truth d w s y fun b s => (b = true → Behind (AskF "isinstance" [p,cls "StreamReaderProtocol"] [] w s) y fun i s => (i = true → Behind (TryA p "_stream_reader" w s) y fun r s => CnMoveBuf (r.getD .none) q w s y) ∧ (¬i = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem cnMove_iff {d p q w s y} : CnMove d p q w s y ↔ Gives (cnMove d p q) w s y := by
  unfold CnMove cnMove; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => tryA_iff) fun _ _ => cnMoveBuf_iff) (gives_pure)) (gives_pure)
/-- start_tls(transport, protocol, sslcontext, *, server_side=False, server_hostname=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None); c.2 tells whether there is a module ssl. -/
def cnTls (c : TlsBy × Bool) : L V := do let d := dflt c.1.side (.bool false); let n := dflt c.1.host .none; let hs := dflt c.1.hand .none; let sh := dflt c.1.shut .none; if c.2 = true then do let i ← askF "isinstance" [c.1.context,cls "ssl.SSLContext"] []; if i = true then do let g ← tryA c.1.transport "_start_tls_compatible"; let b ← lift (truthM (g.getD (.bool false))); if b = true then do let u ← me c.1.o "create_future" [] []; let q ← fn "sslproto.SSLProtocol" [c.1.o,c.1.protocol,c.1.context,u,d,n] [(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh),(cs "call_connection_made",.bool false)]; let _ ← me c.1.transport "pause_reading" [] []; let _ ← cnMove d c.1.protocol q; let _ ← me c.1.transport "set_protocol" [q] []; let f ← rd c.1.o "call_soon"; let g ← rd q "connection_made"; let h ← app f [g,c.1.transport] []; let f ← rd c.1.o "call_soon"; let g ← rd c.1.transport "resume_reading"; let k ← app f [g] []; match ← tryL (α := V) (do let _ ← awaitL u; return .none) ["BaseException"] with | .inl e => (do let _ ← me c.1.transport "close" [] (handling e); let _ ← me h "cancel" [] (handling e); let _ ← me k "cancel" [] (handling e); fail e) | .inr _ => (rd q "_app_transport" >>= fun t => return t) else do let r ← lift (repA c.1.transport); fail (typeX (cs "transport " ++ (r ++ cs " is not supported by start_tls()"))) else do let r ← lift (repA c.1.context); fail (typeX (cs "sslcontext is expected to be an instance of ssl.SSLContext, got " ++ r)) else fail (rtX (cs "Python ssl module is not available"))
def CnTls (c : TlsBy × Bool) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg c.1.side (.bool false) d → ∀ n, Arg c.1.host .none n → ∀ hs, Arg c.1.hand .none hs → ∀ sh, Arg c.1.shut .none sh → (c.2 = true → Behind (AskF "isinstance" [c.1.context,cls "ssl.SSLContext"] [] w s) y fun i s => (i = true → Behind (TryA c.1.transport "_start_tls_compatible" w s) y fun g s => Truth (g.getD (.bool false)) w s y fun b s => (b = true → MethK c.1.o "create_future" [] [] w s y fun u s => On (w.ask "sslproto.SSLProtocol" [c.1.o,c.1.protocol,c.1.context,u,d,n] s [(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh),(cs "call_connection_made",.bool false)]) y fun q s => MethK c.1.transport "pause_reading" [] [] w s y fun _ s => Behind (CnMove d c.1.protocol q w s) y fun _ s => MethK c.1.transport "set_protocol" [q] [] w s y fun _ s => ReadP c.1.o "call_soon" w s y fun f s => ReadP q "connection_made" w s y fun g s => Called f [g,c.1.transport] [] w s y fun h s => ReadP c.1.o "call_soon" w s y fun f s => ReadP c.1.transport "resume_reading" w s y fun g s => Called f [g] [] w s y fun k s => Caught (fun z' : R V => Awaited u w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => MethK c.1.transport "close" [] (handling e) w s y fun _ s => MethK h "cancel" [] (handling e) w s y fun _ s => MethK k "cancel" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun _ s => ReadP q "_app_transport" w s y fun t s => y = (.ok (t), s))) ∧ (¬b = true → RepW w y .whole c.1.transport s fun r s => y = (.error (typeX (cs "transport " ++ (r ++ cs " is not supported by start_tls()"))), s))) ∧ (¬i = true → RepW w y .whole c.1.context s fun r s => y = (.error (typeX (cs "sslcontext is expected to be an instance of ssl.SSLContext, got " ++ r)), s))) ∧ (¬c.2 = true → y = (.error (rtX (cs "Python ssl module is not available")), s))
theorem cnTls_iff {c w s y} : CnTls c w s y ↔ Gives (cnTls c) w s y := by
  unfold CnTls cnTls; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => tryA_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => cnMove_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)) (gives_raise)))))
structure AcceptBy where
  o : V
  factory : V
  sock : V
  ssl : Option V
  hand : Option V
  shut : Option V
/-- `if v is not None and not ssl: raise ValueError(...)` -/
def cnOnlySsl (n : String) (v c : V) : L V := do if v = .none then return .none else do let b ← lift (truthM c); if b = true then return .none else fail (valueX (cs n ++ cs " is only meaningful with ssl"))
def CnOnlySsl (n : String) (v c : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (.none), s)) ∧ (¬v = .none → Truth c w s y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (valueX (cs n ++ cs " is only meaningful with ssl")), s)))
theorem cnOnlySsl_iff {n v c w s y} : CnOnlySsl n v c w s y ↔ Gives (cnOnlySsl n v c) w s y := by
  unfold CnOnlySsl cnOnlySsl; exact gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- connect_accepted_socket(protocol_factory, sock, *, ssl=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None) -/
def cnAccept (a : AcceptBy) : L V := do let c := dflt a.ssl .none; let hs := dflt a.hand .none; let sh := dflt a.shut .none; let t ← rd a.sock "type"; let t ← lift (neNum t 1); let b ← lift (truthM t); if b = true then do let r ← lift (repA a.sock); fail (valueX (cs "A Stream Socket was expected, got " ++ r)) else do let _ ← cnOnlySsl "ssl_handshake_timeout" hs c; let _ ← cnOnlySsl "ssl_shutdown_timeout" sh c; let _ ← fn "_check_ssl_socket" [a.sock] []; let u ← me a.o "_create_connection_transport" [a.sock,a.factory,c,st ""] [(cs "server_side",.bool true),(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh)]; let r ← awaitL u; let l ← lift ((unpackS 2) r); let d ← flagL a.o "_debug"; if d = true then do let k ← me (nthV l 0) "get_extra_info" [st "socket"] []; let _ ← fn "logger.debug" [st "%r handled: (%r, %r)",k,nthV l 0,nthV l 1] []; return V.list [nthV l 0, nthV l 1] else return V.list [nthV l 0, nthV l 1]
def CnAccept (a : AcceptBy) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.ssl .none c → ∀ hs, Arg a.hand .none hs → ∀ sh, Arg a.shut .none sh → ReadP a.sock "type" w s y fun t s => NeNum t 1 w s y fun t s => Truth t w s y fun b s => (b = true → RepW w y .whole a.sock s fun r s => y = (.error (valueX (cs "A Stream Socket was expected, got " ++ r)), s)) ∧ (¬b = true → Behind (CnOnlySsl "ssl_handshake_timeout" hs c w s) y fun _ s => Behind (CnOnlySsl "ssl_shutdown_timeout" sh c w s) y fun _ s => On (w.ask "_check_ssl_socket" [a.sock] s []) y fun _ s => MethK a.o "_create_connection_transport" [a.sock,a.factory,c,st ""] [(cs "server_side",.bool true),(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh)] w s y fun u s => Awaited u w s y fun r s => (UnpackS 2) r w s y fun l s => Behind (FlagL a.o "_debug" w s) y fun d s => (d = true → MethK (nthV l 0) "get_extra_info" [st "socket"] [] w s y fun k s => On (w.ask "logger.debug" [st "%r handled: (%r, %r)",k,nthV l 0,nthV l 1] s []) y fun _ s => y = (.ok (V.list [nthV l 0, nthV l 1]), s)) ∧ (¬d = true → y = (.ok (V.list [nthV l 0, nthV l 1]), s)))
theorem cnAccept_iff {a w s y} : CnAccept a w s y ↔ Gives (cnAccept a) w s y := by
  unfold CnAccept cnAccept; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (behind_iff (fun _ => cnOnlySsl_iff) fun _ _ => behind_iff (fun _ => cnOnlySsl_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)))))
/-- connect_read_pipe(protocol_factory, pipe) and connect_write_pipe(): n is the method that makes the transport, m the text that is logged. -/
def cnPipe (n m : String) (a : V × V × V) : L V := do let p ← app a.2.1 [] []; let u ← me a.1 "create_future" [] []; let t ← me a.1 n [a.2.2,p,u] []; let _ ← waitOr t u; let d ← flagL a.1 "_debug"; if d = true then do let k ← me a.2.2 "fileno" [] []; let _ ← fn "logger.debug" [st m,k,t,p] []; return V.list [t, p] else return V.list [t, p]
def CnPipe (n m : String) (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Called a.2.1 [] [] w s y fun p s => MethK a.1 "create_future" [] [] w s y fun u s => MethK a.1 n [a.2.2,p,u] [] w s y fun t s => Behind (WaitOr t u w s) y fun _ s => Behind (FlagL a.1 "_debug" w s) y fun d s => (d = true → MethK a.2.2 "fileno" [] [] w s y fun k s => On (w.ask "logger.debug" [st m,k,t,p] s []) y fun _ s => y = (.ok (V.list [t, p]), s)) ∧ (¬d = true → y = (.ok (V.list [t, p]), s))
theorem cnPipe_iff {n m a w s y} : CnPipe n m a w s y ↔ Gives (cnPipe n m a) w s y := by
  unfold CnPipe cnPipe; exact step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => waitOr_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)

/-! ### Sub-processes (:1746-1827) -/
/-- `f'k={_format_pipe(v)}'` -/
def cnPiece (k : String) (v : V) : L T := do let r ← fn "_format_pipe" [v] []; let t ← lift (fmtA r); return cs k ++ (cs "=" ++ t)
def CnPiece (k : String) (v : V) (w : World) (s : S) (y : R T) : Prop := On (w.ask "_format_pipe" [v] s []) y fun r s => FmtA r w s y fun t s => y = (.ok (cs k ++ (cs "=" ++ t)), s)
theorem cnPiece_iff {k v w s y} : CnPiece k v w s y ↔ Gives (cnPiece k v) w s y := by
  unfold CnPiece cnPiece; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
def cnOptPiece (k : String) (v : V) (l : List V) : L (List V) := do if v = .none then return l else do let t ← cnPiece k v; return l ++ [.str t]
def CnOptPiece (k : String) (v : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := (v = .none → y = (.ok (l), s)) ∧ (¬v = .none → Behind (CnPiece k v w s) y fun t s => y = (.ok (l ++ [.str t]), s))
theorem cnOptPiece_iff {k v l w s y} : CnOptPiece k v l w s y ↔ Gives (cnOptPiece k v l) w s y := by
  unfold CnOptPiece cnOptPiece; exact gives_if (gives_pure) (behind_iff (fun _ => cnPiece_iff) fun _ _ => gives_pure)
/-- `stdout is not None and stderr == subprocess.STDOUT` -/
def cnSameErr (o e : V) : L Bool := do if o = .none then return false else do let q ← lift (eqZ e (.int (-2))); lift (truthM q) >>= fun b => return b
def CnSameErr (o e : V) (w : World) (s : S) (y : R Bool) : Prop := (o = .none → y = (.ok (false), s)) ∧ (¬o = .none → EqZ w y e (.int (-2)) s fun q s => Truth q w s y fun b s => y = (.ok (b), s))
theorem cnSameErr_iff {o e w s y} : CnSameErr o e w s y ↔ Gives (cnSameErr o e) w s y := by
  unfold CnSameErr cnSameErr; exact gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
def cnOutErr (o e : V) (l : List V) : L (List V) := do let q ← cnSameErr o e; if q = true then do let t ← cnPiece "stdout=stderr" o; return l ++ [.str t] else do let l ← cnOptPiece "stdout" o l; cnOptPiece "stderr" e l
def CnOutErr (o e : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (CnSameErr o e w s) y fun q s => (q = true → Behind (CnPiece "stdout=stderr" o w s) y fun t s => y = (.ok (l ++ [.str t]), s)) ∧ (¬q = true → Behind (CnOptPiece "stdout" o l w s) y fun l s => CnOptPiece "stderr" e l w s y)
theorem cnOutErr_iff {o e l w s y} : CnOutErr o e l w s y ↔ Gives (cnOutErr o e l) w s y := by
  unfold CnOutErr cnOutErr; exact behind_iff (fun _ => cnSameErr_iff) fun _ _ => gives_if (behind_iff (fun _ => cnPiece_iff) fun _ _ => gives_pure) (behind_iff (fun _ => cnOptPiece_iff) fun _ _ => cnOptPiece_iff)
/-- `' '.join(l)` -/
def spacedJ (l : List V) : L T := do let t ← textsO 0 l; return Ut.joinT (cs " ") t
def SpacedJ (l : List V) (_ : World) (s : S) (y : R T) : Prop := Behind (TextsO 0 l s) y fun t s => y = (.ok (Ut.joinT (cs " ") t), s)
theorem spacedJ_iff {l w s y} : SpacedJ l w s y ↔ Gives (spacedJ l) w s y := behind_iff (fun _ => textsO_iff) fun _ _ => gives_pure
/-- _log_subprocess(msg, stdin, stdout, stderr) -/
def cnLog (a : V × V × V × V × V) : L V := do let l ← cnOptPiece "stdin" a.2.2.1 [a.2.1]; let l ← cnOutErr a.2.2.2.1 a.2.2.2.2 l; let t ← spacedJ l; let _ ← fn "logger.debug" [.str t] []; return .none
def CnLog (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (CnOptPiece "stdin" a.2.2.1 [a.2.1] w s) y fun l s => Behind (CnOutErr a.2.2.2.1 a.2.2.2.2 l w s) y fun l s => Behind (SpacedJ l w s) y fun t s => On (w.ask "logger.debug" [.str t] s []) y fun _ s => y = (.ok (.none), s)
theorem cnLog_iff {a w s y} : CnLog a w s y ↔ Gives (cnLog a) w s y := by
  unfold CnLog cnLog; exact behind_iff (fun _ => cnOptPiece_iff) fun _ _ => behind_iff (fun _ => cnOutErr_iff) fun _ _ => behind_iff (fun _ => spacedJ_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure SpawnBy where
  o : V
  factory : V
  cmd : V
  args : List V
  stdin : Option V
  stdout : Option V
  stderr : Option V
  newlines : Option V
  shell : Option V
  bufsize : Option V
  encoding : Option V
  errors : Option V
  text : Option V
  kw : List (T × V)
/-- The checks of bufsize, text, encoding and errors -/
def cnPlain (z x n t : V) : L V := do let q ← lift (neNum z 0); let b ← lift (truthM q); if b = true then fail (valueE "bufsize must be 0") else do let b ← lift (truthM t); if b = true then fail (valueE "text must be False") else do if x = .none then do if n = .none then return .none else fail (valueE "errors must be None") else fail (valueE "encoding must be None")
def CnPlain (z x n t : V) (w : World) (s : S) (y : R V) : Prop := NeNum z 0 w s y fun q s => Truth q w s y fun b s => (b = true → y = (.error (valueE "bufsize must be 0"), s)) ∧ (¬b = true → Truth t w s y fun b s => (b = true → y = (.error (valueE "text must be False"), s)) ∧ (¬b = true → (x = .none → (n = .none → y = (.ok (.none), s)) ∧ (¬n = .none → y = (.error (valueE "errors must be None"), s))) ∧ (¬x = .none → y = (.error (valueE "encoding must be None"), s))))
theorem cnPlain_iff {z x n t w s y} : CnPlain z x n t w s y ↔ Gives (cnPlain z x n t) w s y := by
  unfold CnPlain cnPlain; exact step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_if (gives_if (gives_pure) (gives_raise)) (gives_raise)))
/-- The text that is logged in debug mode; h stands before the repr() of c. -/
def cnTell (o : V) (h : T) (c i u e : V) : L (Option T) := do let d ← flagL o "_debug"; if d = true then do let r ← lift (repA c); let _ ← me o "_log_subprocess" [.str (h ++ r),i,u,e] []; return some (h ++ r) else return none
def CnTell (o : V) (h : T) (c i u e : V) (w : World) (s : S) (y : R (Option T)) : Prop := Behind (FlagL o "_debug" w s) y fun d s => (d = true → RepW w y .whole c s fun r s => MethK o "_log_subprocess" [.str (h ++ r),i,u,e] [] w s y fun _ s => y = (.ok (some (h ++ r)), s)) ∧ (¬d = true → y = (.ok (none), s))
theorem cnTell_iff {o h c i u e w s y} : CnTell o h c i u e w s y ↔ Gives (cnTell o h c i u e) w s y := by
  unfold CnTell cnTell; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- The transport is made and waited for, and logged when a text is there and _debug still holds. -/
def cnStart (o p : V) (t : Option T) (l : List V) (k : List (T × V)) : L V := do let c ← me o "_make_subprocess_transport" (p :: l) k; let z ← awaitL c; let d ← flagL o "_debug"; if d = true then optL t (fun m => (do let _ ← fn "logger.info" [st "%s: %r",.str m,z] []; return V.list [z, p])) (return V.list [z, p]) else return V.list [z, p]
def CnStart (o p : V) (t : Option T) (l : List V) (k : List (T × V)) (w : World) (s : S) (y : R V) : Prop := MethK o "_make_subprocess_transport" (p :: l) k w s y fun c s => Awaited c w s y fun z s => Behind (FlagL o "_debug" w s) y fun d s => (d = true → (∀ m, t = some m → On (w.ask "logger.info" [st "%s: %r",.str m,z] s []) y fun _ s => y = (.ok (V.list [z, p]), s)) ∧ (t = none → y = (.ok (V.list [z, p]), s))) ∧ (¬d = true → y = (.ok (V.list [z, p]), s))
theorem cnStart_iff {o p t l k w s y} : CnStart o p t l k w s y ↔ Gives (cnStart o p t l k) w s y := by
  unfold CnStart cnStart; exact step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- subprocess_shell(protocol_factory, cmd, *, stdin=PIPE, stdout=PIPE, stderr=PIPE, universal_newlines=False, shell=True, bufsize=0, encoding=None, errors=None, text=None, **kwargs) -/
def cnShell (a : SpawnBy) : L V := do let i := dflt a.stdin (.int (-1)); let u := dflt a.stdout (.int (-1)); let e := dflt a.stderr (.int (-1)); let v := dflt a.newlines (.bool false); let h := dflt a.shell (.bool true); let z := dflt a.bufsize (.int 0); let x := dflt a.encoding .none; let n := dflt a.errors .none; let t := dflt a.text .none; let q ← askF "isinstance" [a.cmd,V.list [cls "bytes",cls "str"]] []; if q = true then do let b ← lift (truthM v); if b = true then fail (valueE "universal_newlines must be False") else do let b ← lift (truthM h); if b = true then do let _ ← cnPlain z x n t; let p ← app a.factory [] []; let m ← cnTell a.o (cs "run shell command ") a.cmd i u e; cnStart a.o p m [a.cmd,.bool true,i,u,e,z] a.kw else fail (valueE "shell must be True") else fail (valueE "cmd must be a string")
def CnShell (a : SpawnBy) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.stdin (.int (-1)) i → ∀ u, Arg a.stdout (.int (-1)) u → ∀ e, Arg a.stderr (.int (-1)) e → ∀ v, Arg a.newlines (.bool false) v → ∀ h, Arg a.shell (.bool true) h → ∀ z, Arg a.bufsize (.int 0) z → ∀ x, Arg a.encoding .none x → ∀ n, Arg a.errors .none n → ∀ t, Arg a.text .none t → Behind (AskF "isinstance" [a.cmd,V.list [cls "bytes",cls "str"]] [] w s) y fun q s => (q = true → Truth v w s y fun b s => (b = true → y = (.error (valueE "universal_newlines must be False"), s)) ∧ (¬b = true → Truth h w s y fun b s => (b = true → Behind (CnPlain z x n t w s) y fun _ s => Called a.factory [] [] w s y fun p s => Behind (CnTell a.o (cs "run shell command ") a.cmd i u e w s) y fun m s => CnStart a.o p m [a.cmd,.bool true,i,u,e,z] a.kw w s y) ∧ (¬b = true → y = (.error (valueE "shell must be True"), s)))) ∧ (¬q = true → y = (.error (valueE "cmd must be a string"), s))
theorem cnShell_iff {a w s y} : CnShell a w s y ↔ Gives (cnShell a) w s y := by
  unfold CnShell cnShell; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cnPlain_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => cnTell_iff) fun _ _ => cnStart_iff) (gives_raise))) (gives_raise))))))))))
/-- subprocess_exec(protocol_factory, program, *args, stdin=PIPE, stdout=PIPE, stderr=PIPE, universal_newlines=False, shell=False, bufsize=0, encoding=None, errors=None, text=None, **kwargs); a.cmd is program. -/
def cnExec (a : SpawnBy) : L V := do let i := dflt a.stdin (.int (-1)); let u := dflt a.stdout (.int (-1)); let e := dflt a.stderr (.int (-1)); let v := dflt a.newlines (.bool false); let h := dflt a.shell (.bool false); let z := dflt a.bufsize (.int 0); let x := dflt a.encoding .none; let n := dflt a.errors .none; let t := dflt a.text .none; let b ← lift (truthM v); if b = true then fail (valueE "universal_newlines must be False") else do let b ← lift (truthM h); if b = true then fail (valueE "shell must be False") else do let _ ← cnPlain z x n t; let p ← app a.factory [] []; let m ← cnTell a.o (cs "execute program ") a.cmd i u e; cnStart a.o p m [V.list (a.cmd :: a.args),.bool false,i,u,e,z] a.kw
def CnExec (a : SpawnBy) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.stdin (.int (-1)) i → ∀ u, Arg a.stdout (.int (-1)) u → ∀ e, Arg a.stderr (.int (-1)) e → ∀ v, Arg a.newlines (.bool false) v → ∀ h, Arg a.shell (.bool false) h → ∀ z, Arg a.bufsize (.int 0) z → ∀ x, Arg a.encoding .none x → ∀ n, Arg a.errors .none n → ∀ t, Arg a.text .none t → Truth v w s y fun b s => (b = true → y = (.error (valueE "universal_newlines must be False"), s)) ∧ (¬b = true → Truth h w s y fun b s => (b = true → y = (.error (valueE "shell must be False"), s)) ∧ (¬b = true → Behind (CnPlain z x n t w s) y fun _ s => Called a.factory [] [] w s y fun p s => Behind (CnTell a.o (cs "execute program ") a.cmd i u e w s) y fun m s => CnStart a.o p m [V.list (a.cmd :: a.args),.bool false,i,u,e,z] a.kw w s y))
theorem cnExec_iff {a w s y} : CnExec a w s y ↔ Gives (cnExec a) w s y := by
  unfold CnExec cnExec; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => cnPlain_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => cnTell_iff) fun _ _ => cnStart_iff)))))))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

