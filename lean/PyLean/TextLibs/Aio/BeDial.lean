import PyLean.TextLibs.Aio.BeConn
import PyLean.TextLibs.Aio.BeAddr
import PyLean.TextLibs.Ut.LoaderPath

/-! Lib/asyncio/base_events.py, CPython 3.15.2: create_connection(), create_server(), create_datagram_endpoint(), _connect_sock() and the two loops that read a file, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Small parts -/
/-- `for x in v: ... break`: the body gives some value where it leaves the loop, and none where it goes on. -/
def BrkTurn {α : Type} (B : V → S → R (Option α) → Prop) (w : World) (q : Src) (s : S) (y : R (Src ⊕ Option α)) : Prop := Member q w s y (fun s => y = (.ok (.inr none), s)) fun x q s => Behind (B x s) y fun a s => (∀ b, a = some b → y = (.ok (.inr (some b)), s)) ∧ (a = none → y = (.ok (.inl q), s))
def brkTurn {α : Type} (b : V → L (Option α)) (q : Src) : L (Src ⊕ Option α) := do match ← lift (nextM q) with | none => return .inr none | some (x, q) => do let a ← b x; optL a (fun a => return .inr (some a)) (return .inl q)
theorem brkTurn_iff {α : Type} {B : V → S → R (Option α) → Prop} {b : V → L (Option α)} {w} (h : ∀ x s r, B x s r ↔ Gives (b x) w s r) (q s y) : BrkTurn B w q s y ↔ Gives (brkTurn b q) w s y :=
  step_iff (K := fun o s => match o with | none => y = (.ok (.inr none), s) | some (x, q) => Behind (B x s) y fun a s => (∀ b, a = some b → y = (.ok (.inr (some b)), s)) ∧ (a = none → y = (.ok (.inl q), s))) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨x, q⟩
    · exact gives_pure
    · exact behind_iff (h _ _) fun _ _ => optL_iff (fun _ => gives_pure) gives_pure
def ForB {α β : Type} (v : V) (B : V → S → R (Option α) → Prop) (w : World) (s : S) (y : R β) (K : Option α → S → Prop) : Prop := Source v w s y fun q s => Behind (Runs (BrkTurn B w) q s) y K
def forB {α : Type} (v : V) (b : V → L (Option α)) : L (Option α) := do let q ← lift (srcM v); loop (brkTurn b) q
theorem forB_iff {α β : Type} {v} {B : V → S → R (Option α) → Prop} {b : V → L (Option α)} {k : Option α → L β} {w s y K} (hB : ∀ x s r, B x s r ↔ Gives (b x) w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : ForB v B w s y K ↔ Gives (forB v b >>= k) w s y := by
  unfold ForB forB; rw [bind_bind]; exact step_iff (fun _ h => source_iff h) fun q s => behind_iff (fun r => gives_loop (brkTurn_iff hB)) h
/-- `a != b` for values that are no containers -/
def neAny (a b : V) : M V := if isObj a = true then call "!=" [a, b] else if isObj b = true then call "!=" [b, a] else if (isTuple a && isTuple b || twoHeld a b) = true then raise badShape else return .bool (!sameVal a b)
def NeAny {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask "!=" [a, b] s) y K) ∧ (¬isObj a = true → (isObj b = true → On (w.ask "!=" [b, a] s) y K) ∧ (¬isObj b = true →
  ((isTuple a && isTuple b || twoHeld a b) = true → y = (.error badShape, s)) ∧ (¬(isTuple a && isTuple b || twoHeld a b) = true → (SameVal a b → K (.bool false) s) ∧ (¬SameVal a b → K (.bool true) s))))
theorem neAny_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NeAny a b w s y K ↔ y = Then (neAny a b w s) k := by
  unfold NeAny neAny; simp only [ite_run, then_ite]; refine if_iff (on_iff h) (if_iff (on_iff h) (if_iff Iff.rfl ?_))
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal a b with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)

/-! ### A list that the body makes and that others change too: what is in it stands in the state, under the name of the variable. -/
def cell0 : V := .dict (V.list [.int 0, .int 1, .nil])
def newCell (n : String) : M V := fun _ s => (.ok cell0, s.put [(cs n, cell0)])
def NewCell {β : Type} (n : String) (_ : World) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K cell0 (s.put [(cs n, cell0)])
theorem newCell_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewCell n w s y K ↔ y = Then (newCell n w s) k := h _ _
def cellV (n : String) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (.error badShape, s)
def CellV {β : Type} (n : String) (_ : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ v, s.attrs (cs n) = some v → K v s) ∧ (s.attrs (cs n) = none → y = (.error badShape, s))
theorem cellV_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CellV n w s y K ↔ y = Then (cellV n w s) k := by
  unfold CellV cellV; cases s.attrs (cs n) with
  | some v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ (h _ _)
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
def cellIs (n : String) : M (List V) := fun _ s => match (s.attrs (cs n)).bind lstIn with | some l => (.ok l, s) | none => (.error badShape, s)
def CellIs {β : Type} (n : String) (_ : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, (s.attrs (cs n)).bind lstIn = some l → K l s) ∧ ((s.attrs (cs n)).bind lstIn = none → y = (.error badShape, s))
theorem cellIs_iff {β : Type} {n w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CellIs n w s y K ↔ y = Then (cellIs n w s) k := by
  unfold CellIs cellIs; cases (s.attrs (cs n)).bind lstIn with
  | some v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ (h _ _)
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
def putCell (n : String) (l : List V) : M Unit := fun _ s => (.ok (), s.putIn (cs n) (V.list l))
def PutCell {β : Type} (n : String) (l : List V) (_ : World) (s : S) (_ : R β) (K : Unit → S → Prop) : Prop := K () (s.putIn (cs n) (V.list l))
theorem putCell_iff {β : Type} {n l w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PutCell n l w s y K ↔ y = Then (putCell n l w s) k := h _ _
def pushCell (n : String) (v : V) : L V := do let l ← lift (cellIs n); let _ ← lift (putCell n (l ++ [v])); return .none
def PushCell (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := CellIs n w s y fun l s => PutCell n (l ++ [v]) w s y fun _ s => y = (.ok (.none), s)
theorem pushCell_iff {n v w s y} : PushCell n v w s y ↔ Gives (pushCell n v) w s y := by
  unfold PushCell pushCell; exact step_iff (fun _ h => cellIs_iff h) fun _ _ => step_iff (fun _ h => putCell_iff h) fun _ _ => gives_pure
def isOs (e : X) : Bool := e.is "OSError"
/-- `str(e).lower()` -/
def lowText (e : X) : T := lowerT' e.text

/-! ### _connect_sock() (:1017-1063) -/
structure DialBy where
  o : V
  excs : V
  info : V
  locals : Option V
/-- `sock.close()` in the handler of e: its OSError is dropped, and e goes on. -/
def cdShut (k : V) (e : X) : L V := do if k = .none then fail e else do match ← tryL (α := V) (do let _ ← me k "close" [] (handling e); return .none) ["OSError"] with | .inl _ => (fail e) | .inr _ => (fail e)
def CdShut (k : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (k = .none → y = (.error e, s)) ∧ (¬k = .none → Caught (fun z' : R V => MethK k "close" [] (handling e) w s z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun _ s => y = (.error e, s)) (fun _ s => y = (.error e, s)))
theorem cdShut_iff {k e w s y} : CdShut k e w s y ↔ Gives (cdShut k e) w s y := by
  unfold CdShut cdShut; exact gives_if (gives_raise) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_raise))
/-- What is done after the exception e: an OSError goes into my_exceptions. -/
def cdLost (k : V) (e : X) : L V := do if isOs e = true then do let _ ← pushCell "my_exceptions" (excObj e); cdShut k e else cdShut k e
def CdLost (k : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (isOs e = true → Behind (PushCell "my_exceptions" (excObj e) w s) y fun _ s => CdShut k e w s y) ∧ (¬(isOs e = true) → CdShut k e w s y)
theorem cdLost_iff {k e w s y} : CdLost k e w s y ↔ Gives (cdLost k e) w s y := by
  unfold CdLost cdLost; exact gives_if (behind_iff (fun _ => pushCell_iff) fun _ _ => cdShut_iff) (cdShut_iff)
/-- An OSError of bind() is kept with another text; a is the local address. -/
def cdNoBind (a : V) (e : X) : L V := do let r ← lift (repA a); let n ← fn "errno" [excObj e] (handling e); let x ← fn "OSError" [n,.str (cs "error while attempting to bind on address " ++ (r ++ (cs ": " ++ lowText e)))] (handling e); pushCell "my_exceptions" x
def CdNoBind (a : V) (e : X) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a s fun r s => On (w.ask "errno" [excObj e] s (handling e)) y fun n s => On (w.ask "OSError" [n,.str (cs "error while attempting to bind on address " ++ (r ++ (cs ": " ++ lowText e)))] s (handling e)) y fun x s => PushCell "my_exceptions" x w s y
theorem cdNoBind_iff {a e w s y} : CdNoBind a e w s y ↔ Gives (cdNoBind a e) w s y := by
  unfold CdNoBind cdNoBind; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => pushCell_iff
/-- One local address: some when sock is bound to it -/
def cdBindOne (k f x : V) : L (Option Unit) := do let l ← lift (unpackS 5 x); let n ← lift (neAny (nthV l 0) f); let b ← lift (truthM n); if b = true then return none else do match ← tryL (α := V) (do let _ ← me k "bind" [nthV l 4] []; return .none) ["OSError"] with | .inl e => (do let _ ← cdNoBind (nthV l 4) e; return none) | .inr _ => (return some ())
def CdBindOne (k f x : V) (w : World) (s : S) (y : R (Option Unit)) : Prop := UnpackS 5 x w s y fun l s => NeAny (nthV l 0) f w s y fun n s => Truth n w s y fun b s => (b = true → y = (.ok (none), s)) ∧ (¬b = true → Caught (fun z' : R V => MethK k "bind" [nthV l 4] [] w s z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => Behind (CdNoBind (nthV l 4) e w s) y fun _ s => y = (.ok (none), s)) (fun _ s => y = (.ok (some ()), s)))
theorem cdBindOne_iff {k f x w s y} : CdBindOne k f x w s y ↔ Gives (cdBindOne k f x) w s y := by
  unfold CdBindOne cdBindOne; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => cdNoBind_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- No local address could be bound. -/
def cdNoLocal (f : V) : L V := do let l ← lift (cellIs "my_exceptions"); optL l.getLast? (fun x => (do let _ ← lift (putCell "my_exceptions" l.dropLast); raiseE x)) (do let r ← lift (repA f); fail (osErr (cs "no matching local address with family=" ++ (r ++ cs " found"))))
def CdNoLocal (f : V) (w : World) (s : S) (y : R V) : Prop := CellIs "my_exceptions" w s y fun l s => (∀ x, l.getLast? = some x → PutCell "my_exceptions" l.dropLast w s y fun _ s => RaiseE x s y) ∧ (l.getLast? = none → RepW w y .whole f s fun r s => y = (.error (osErr (cs "no matching local address with family=" ++ (r ++ cs " found"))), s))
theorem cdNoLocal_iff {f w s y} : CdNoLocal f w s y ↔ Gives (cdNoLocal f) w s y := by
  unfold CdNoLocal cdNoLocal; exact step_iff (fun _ h => cellIs_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => putCell_iff h) fun _ _ => raiseE_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
def cdBind (k f l : V) : L V := do if l = .none then return .none else do let r ← forB l fun x => (cdBindOne k f x >>= fun z => return z); optL r (fun _u => (return .none)) (cdNoLocal f)
def CdBind (k f l : V) (w : World) (s : S) (y : R V) : Prop := (l = .none → y = (.ok (.none), s)) ∧ (¬l = .none → ForB l (fun x s z' => Behind (CdBindOne k f x w s) z' fun z s => z' = (.ok (z), s)) w s y fun r s => (∀ _u, r = some _u → y = (.ok (.none), s)) ∧ (r = none → CdNoLocal f w s y))
theorem cdBind_iff {k f l w s y} : CdBind k f l w s y ↔ Gives (cdBind k f l) w s y := by
  unfold CdBind cdBind; exact gives_if (gives_pure) (forB_iff (fun _ _ _ => behind_iff (fun _ => cdBindOne_iff) fun _ _ => gives_pure) fun _ _ => optL_iff (fun _ => gives_pure) (cdNoLocal_iff))
/-- What is done with the new socket k -/
def cdJoin (o k f a l : V) : L V := do let _ ← me k "setblocking" [.bool false] []; let _ ← cdBind k f l; let c ← me o "sock_connect" [k,a] []; let _ ← awaitL c; return k
def CdJoin (o k f a l : V) (w : World) (s : S) (y : R V) : Prop := MethK k "setblocking" [.bool false] [] w s y fun _ s => Behind (CdBind k f l w s) y fun _ s => MethK o "sock_connect" [k,a] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (k), s)
theorem cdJoin_iff {o k f a l w s y} : CdJoin o k f a l w s y ↔ Gives (cdJoin o k f a l) w s y := by
  unfold CdJoin cdJoin; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => cdBind_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- _connect_sock(exceptions, addr_info, local_addr_infos=None) -/
def cdConnect (a : DialBy) : L V := do let l := dflt a.locals .none; let f ← rd a.excs "append"; let m ← lift (newCell "my_exceptions"); let _ ← app f [m] []; let u ← lift (unpackS 5 a.info); match ← tryL (α := V) (fn "socket.socket" [] [(cs "family",nthV u 0),(cs "type",nthV u 1),(cs "proto",nthV u 2)] >>= fun k => return k) ["BaseException"] with | .inl e => (cdLost .none e) | .inr k => (do match ← tryL (α := V) (cdJoin a.o k (nthV u 0) (nthV u 4) l >>= fun r => return r) ["BaseException"] with | .inl e => (cdLost k e) | .inr r => (return r))
def CdConnect (a : DialBy) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.locals .none l → ReadP a.excs "append" w s y fun f s => NewCell "my_exceptions" w s y fun m s => Called f [m] [] w s y fun _ s => UnpackS 5 a.info w s y fun u s => Caught (fun z' : R V => On (w.ask "socket.socket" [] s [(cs "family",nthV u 0),(cs "type",nthV u 1),(cs "proto",nthV u 2)]) z' fun k s => z' = (.ok (k), s)) ["BaseException"] y (fun e s => CdLost .none e w s y) (fun k s => Caught (fun z' : R V => Behind (CdJoin a.o k (nthV u 0) (nthV u 4) l w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => CdLost k e w s y) (fun r s => y = (.ok (r), s)))
theorem cdConnect_iff {a w s y} : CdConnect a w s y ↔ Gives (cdConnect a) w s y := by
  unfold CdConnect cdConnect; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newCell_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => cdLost_iff) (fun _ _ => caught_iff (fun _ => behind_iff (fun _ => cdJoin_iff) fun _ _ => gives_pure) (fun _ _ => cdLost_iff) (fun _ _ => gives_pure)))

/-! ### create_connection() (:1065-1213) -/
structure OpenBy where
  o : V
  factory : V
  host : Option V
  port : Option V
  ssl : Option V
  family : Option V
  proto : Option V
  flags : Option V
  sock : Option V
  local_ : Option V
  name : Option V
  hand : Option V
  shut : Option V
  delay : Option V
  interleave : Option V
  all : Option V
/-- The server_hostname that is used; c is ssl and h the host. -/
def cdName (n c h : V) : L V := do if n = .none then do let b ← lift (truthM c); if b = true then do let b ← lift (truthM h); if b = true then return h else fail (valueE "You must set server_hostname when using ssl without a host") else return .none else do let b ← lift (truthM c); if b = true then return n else fail (valueE "server_hostname is only meaningful with ssl")
def CdName (n c h : V) (w : World) (s : S) (y : R V) : Prop := (n = .none → Truth c w s y fun b s => (b = true → Truth h w s y fun b s => (b = true → y = (.ok (h), s)) ∧ (¬b = true → y = (.error (valueE "You must set server_hostname when using ssl without a host"), s))) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬n = .none → Truth c w s y fun b s => (b = true → y = (.ok (n), s)) ∧ (¬b = true → y = (.error (valueE "server_hostname is only meaningful with ssl"), s)))
theorem cdName_iff {n c h w s y} : CdName n c h w s y ↔ Gives (cdName n c h) w s y := by
  unfold CdName cdName; exact gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_pure)) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- `await self._ensure_resolved(a, family=, type=t, proto=, flags=, loop=self)`, which must give something -/
def cdLook (t : Int) (o a f p g : V) : L V := do let c ← me o "_ensure_resolved" [a] [(cs "family",f),(cs "type",.int t),(cs "proto",p),(cs "flags",g),(cs "loop",o)]; let r ← awaitL c; let b ← lift (truthM r); if b = true then return r else fail (osErr (cs "getaddrinfo() returned empty list"))
def CdLook (t : Int) (o a f p g : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_ensure_resolved" [a] [(cs "family",f),(cs "type",.int t),(cs "proto",p),(cs "flags",g),(cs "loop",o)] w s y fun c s => Awaited c w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → y = (.error (osErr (cs "getaddrinfo() returned empty list")), s))
theorem cdLook_iff {t o a f p g w s y} : CdLook t o a f p g w s y ↔ Gives (cdLook t o a f p g) w s y := by
  unfold CdLook cdLook; exact step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)
def cdLocals (o a f p g : V) : L V := do if a = .none then return .none else cdLook 1 o a f p g
def CdLocals (o a f p g : V) (w : World) (s : S) (y : R V) : Prop := (a = .none → y = (.ok (.none), s)) ∧ (¬a = .none → CdLook 1 o a f p g w s y)
theorem cdLocals_iff {o a f p g w s y} : CdLocals o a f p g w s y ↔ Gives (cdLocals o a f p g) w s y := by
  unfold CdLocals cdLocals; exact gives_if (gives_pure) (cdLook_iff)
def cdMix (i n : V) : L V := do let b ← lift (truthM n); if b = true then fn "_interleave_addrinfos" [i,n] [] >>= fun r => return r else return i
def CdMix (i n : V) (w : World) (s : S) (y : R V) : Prop := Truth n w s y fun b s => (b = true → On (w.ask "_interleave_addrinfos" [i,n] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (i), s))
theorem cdMix_iff {i n w s y} : CdMix i n w s y ↔ Gives (cdMix i n) w s y := by
  unfold CdMix cdMix; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `self._connect_sock(exceptions, x, l)` -/
def cdDial (o x l : V) : L V := do let f ← rd o "_connect_sock"; let e ← lift (cellV "exceptions"); app f [e,x,l] [] >>= fun r => return r
def CdDial (o x l : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_connect_sock" w s y fun f s => CellV "exceptions" w s y fun e s => Called f [e,x,l] [] w s y fun r s => y = (.ok (r), s)
theorem cdDial_iff {o x l w s y} : CdDial o x l w s y ↔ Gives (cdDial o x l) w s y := by
  unfold CdDial cdDial; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => cellV_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
def cdTry (o x l : V) : L (Option V) := do match ← tryL (α := V) (do let c ← cdDial o x l; awaitL c >>= fun r => return r) ["OSError"] with | .inl _ => (return none) | .inr r => (return some r)
def CdTry (o x l : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => Behind (CdDial o x l w s) z' fun c s => Awaited c w s z' fun r s => z' = (.ok (r), s)) ["OSError"] y (fun _ s => y = (.ok (none), s)) (fun r s => y = (.ok (some r), s))
theorem cdTry_iff {o x l w s y} : CdTry o x l w s y ↔ Gives (cdTry o x l) w s y := by
  unfold CdTry cdTry; exact caught_iff (fun _ => behind_iff (fun _ => cdDial_iff) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The generator of the functions for staggered_race(): it holds an iterator of the addresses. -/
def gensOf (o i l : V) : V := V.list [cls "create_connection.<locals>.<genexpr>", o, i, l]
/-- `iter(v)`: the iterator of an object is asked for, and a list or tuple stands for its own. -/
def cdSourceV (v : V) : L V := do let q ← lift (srcM v); return (match q with | .inl _ => v | .inr i => i)
def CdSourceV (v : V) (w : World) (s : S) (y : R V) : Prop := Source v w s y fun q s => y = (.ok ((match q with | .inl _ => v | .inr i => i)), s)
theorem cdSourceV_iff {v w s y} : CdSourceV v w s y ↔ Gives (cdSourceV v) w s y := by
  unfold CdSourceV cdSourceV; exact step_iff (fun _ h => source_iff h) fun _ _ => gives_pure
/-- With happy eyeballs -/
def cdRace (o i l d : V) : L V := do let x ← cdSourceV i; let c ← fn "staggered.staggered_race" [gensOf o x l,d] [(cs "loop",o)]; let r ← awaitL c; lift (itemAt r 0) >>= fun r => return r
def CdRace (o i l d : V) (w : World) (s : S) (y : R V) : Prop := Behind (CdSourceV i w s) y fun x s => On (w.ask "staggered.staggered_race" [gensOf o x l,d] s [(cs "loop",o)]) y fun c s => Awaited c w s y fun r s => ItemAt r 0 w s y fun r s => y = (.ok (r), s)
theorem cdRace_iff {o i l d w s y} : CdRace o i l d w s y ↔ Gives (cdRace o i l d) w s y := by
  unfold CdRace cdRace; exact behind_iff (fun _ => cdSourceV_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure
/-- What the k-th function of the generator does when it is called without an argument: addrinfo is the address of its own turn. -/
def cdOneOf (a : V × V × V) : L V := cdDial a.1 a.2.1 a.2.2 >>= fun r => return r
def CdOneOf (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (CdDial a.1 a.2.1 a.2.2 w s) y fun r s => y = (.ok (r), s)
theorem cdOneOf_iff {a w s y} : CdOneOf a w s y ↔ Gives (cdOneOf a) w s y := by
  unfold CdOneOf cdOneOf; exact behind_iff (fun _ => cdDial_iff) fun _ _ => gives_pure
/-- The socket, or None -/
def cdSock (o i l d : V) : L V := do if d = .none then do let r ← forB i fun x => (cdTry o x l >>= fun z => return z); return r.getD .none else cdRace o i l d
def CdSock (o i l d : V) (w : World) (s : S) (y : R V) : Prop := (d = .none → ForB i (fun x s z' => Behind (CdTry o x l w s) z' fun z s => z' = (.ok (z), s)) w s y fun r s => y = (.ok (r.getD .none), s)) ∧ (¬d = .none → CdRace o i l d w s y)
theorem cdSock_iff {o i l d w s y} : CdSock o i l d w s y ↔ Gives (cdSock o i l d) w s y := by
  unfold CdSock cdSock; exact gives_if (forB_iff (fun _ _ _ => behind_iff (fun _ => cdTry_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (cdRace_iff)
/-- `str(v)` of an exception that is known by its class and text, or of an object -/
def cdText (v : V) : L T := optL (asX v) (fun e => (return e.text)) (lift (strA v) >>= fun t => return t)
def CdText (v : V) (w : World) (s : S) (y : R T) : Prop := (∀ e, (asX v) = some e → y = (.ok (e.text), s)) ∧ ((asX v) = none → StrA v w s y fun t s => y = (.ok (t), s))
theorem cdText_iff {v w s y} : CdText v w s y ↔ Gives (cdText v) w s y := by
  unfold CdText cdText; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure)
def cdSame (m : T) : List V → L Bool
  | [] => return true
  | v :: l => do let t ← cdText v; if t = m then cdSame m l else return false
def CdSame (w : World) (m : T) : List V → S → R Bool → Prop
  | [], s, y => y = (.ok true, s)
  | v :: l, s, y => Behind (CdText v w s) y fun t s => (t = m → CdSame w m l s y) ∧ (¬t = m → y = (.ok false, s))
theorem cdSame_iff {w m} : ∀ {l s y}, CdSame w m l s y ↔ Gives (cdSame m l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => behind_iff (fun _ => cdText_iff) fun _ _ => gives_if cdSame_iff gives_pure
def cdTexts : List V → L (List T)
  | [] => return []
  | v :: l => do let t ← cdText v; let r ← cdTexts l; return t :: r
def CdTexts (w : World) : List V → S → R (List T) → Prop
  | [], s, y => y = (.ok [], s)
  | v :: l, s, y => Behind (CdText v w s) y fun t s => Behind (CdTexts w l s) y fun r s => y = (.ok (t :: r), s)
theorem cdTexts_iff {w} : ∀ {l s y}, CdTexts w l s y ↔ Gives (cdTexts l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => behind_iff (fun _ => cdText_iff) fun _ _ => behind_iff (fun _ => cdTexts_iff) fun _ _ => gives_pure
def cdSameG (m : T) (l : List V) : L Bool := inGen (cdSame m l)
def CdSameG (m : T) (l : List V) (w : World) (s : S) (y : R Bool) : Prop := InGen (fun q => CdSame w m l s q) y
theorem cdSameG_iff {m l w s y} : CdSameG m l w s y ↔ Gives (cdSameG m l) w s y := inGen_iff fun _ => cdSame_iff
def cdTextsG (l : List V) : L (List T) := inGen (cdTexts l)
def CdTextsG (l : List V) (w : World) (s : S) (y : R (List T)) : Prop := InGen (fun q => CdTexts w l s q) y
theorem cdTextsG_iff {l w s y} : CdTextsG l w s y ↔ Gives (cdTextsG l) w s y := inGen_iff fun _ => cdTexts_iff
/-- `[exc for sub in l for exc in sub]` -/
def cdFlat (l : List V) : L (List V) := (forL (V.list l) [] fun r x => (do let m ← listL x; return r ++ m)) >>= fun r => return r
def CdFlat (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := For (V.list l) [] (fun r x s z' => ListOf x w s z' fun m s => z' = (.ok (r ++ m), s)) w s y fun r s => y = (.ok (r), s)
theorem cdFlat_iff {l w s y} : CdFlat l w s y ↔ Gives (cdFlat l) w s y := by
  unfold CdFlat cdFlat; exact for_iff (fun _ _ _ _ => listOf_iff fun _ _ => gives_pure) fun _ _ => gives_pure
/-- There are exceptions, x first and l behind it. -/
def cdMany (x : V) (l : List V) : L V := do if l = [] then raiseE x else do let m ← cdText x; let b ← cdSameG m (x :: l); if b = true then raiseE x else do let t ← cdTextsG (x :: l); fail (osErr (cs "Multiple exceptions: " ++ Ut.joinT (cs ", ") t))
def CdMany (x : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := (l = [] → RaiseE x s y) ∧ (¬(l = []) → Behind (CdText x w s) y fun m s => Behind (CdSameG m (x :: l) w s) y fun b s => (b = true → RaiseE x s y) ∧ (¬b = true → Behind (CdTextsG (x :: l) w s) y fun t s => y = (.error (osErr (cs "Multiple exceptions: " ++ Ut.joinT (cs ", ") t)), s)))
theorem cdMany_iff {x l w s y} : CdMany x l w s y ↔ Gives (cdMany x l) w s y := by
  unfold CdMany cdMany; exact gives_if (raiseE_iff) (behind_iff (fun _ => cdText_iff) fun _ _ => behind_iff (fun _ => cdSameG_iff) fun _ _ => gives_if (raiseE_iff) (behind_iff (fun _ => cdTextsG_iff) fun _ _ => gives_raise))
/-- No connection; a is all_errors. -/
def cdFailed (a : V) : L V := do let l ← lift (cellIs "exceptions"); let l ← cdFlat l; let b ← lift (truthM a); if b = true then do let n ← lift (newOf l); let x ← fn "ExceptionGroup" [st "create_connection failed",n] []; raiseE x else optL l.head? (fun x => (cdMany x l.tail)) (fail (builtinX "TimeoutError" ["OSError"] (cs "create_connection failed")))
def CdFailed (a : V) (w : World) (s : S) (y : R V) : Prop := CellIs "exceptions" w s y fun l s => Behind (CdFlat l w s) y fun l s => Truth a w s y fun b s => (b = true → NewOf l s y fun n s => On (w.ask "ExceptionGroup" [st "create_connection failed",n] s []) y fun x s => RaiseE x s y) ∧ (¬b = true → (∀ x, l.head? = some x → CdMany x l.tail w s y) ∧ (l.head? = none → y = (.error (builtinX "TimeoutError" ["OSError"] (cs "create_connection failed")), s)))
theorem cdFailed_iff {a w s y} : CdFailed a w s y ↔ Gives (cdFailed a) w s y := by
  unfold CdFailed cdFailed; exact step_iff (fun _ h => cellIs_iff h) fun _ _ => behind_iff (fun _ => cdFlat_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff) (optL_iff (fun _ => cdMany_iff) (gives_raise))
structure WhereBy where
  o : V
  host : V
  port : V
  family : V
  proto : V
  flags : V
  local_ : V
  delay : V
  interleave : V
  all : V
/-- The socket for a host and a port -/
def cdFind (a : WhereBy) : L V := do let i ← cdLook 1 a.o (V.list [a.host, a.port]) a.family a.proto a.flags; let l ← cdLocals a.o a.local_ a.family a.proto a.flags; let i ← cdMix i a.interleave; let _ ← lift (newCell "exceptions"); let k ← cdSock a.o i l a.delay; if k = .none then cdFailed a.all else return k
def CdFind (a : WhereBy) (w : World) (s : S) (y : R V) : Prop := Behind (CdLook 1 a.o (V.list [a.host, a.port]) a.family a.proto a.flags w s) y fun i s => Behind (CdLocals a.o a.local_ a.family a.proto a.flags w s) y fun l s => Behind (CdMix i a.interleave w s) y fun i s => NewCell "exceptions" w s y fun _ s => Behind (CdSock a.o i l a.delay w s) y fun k s => (k = .none → CdFailed a.all w s y) ∧ (¬k = .none → y = (.ok (k), s))
theorem cdFind_iff {a w s y} : CdFind a w s y ↔ Gives (cdFind a) w s y := by
  unfold CdFind cdFind; exact behind_iff (fun _ => cdLook_iff) fun _ _ => behind_iff (fun _ => cdLocals_iff) fun _ _ => behind_iff (fun _ => cdMix_iff) fun _ _ => step_iff (fun _ h => newCell_iff h) fun _ _ => behind_iff (fun _ => cdSock_iff) fun _ _ => gives_if (cdFailed_iff) (gives_pure)
/-- The socket of the caller -/
def cdGiven (k : V) : L V := do if k = .none then fail (valueE "host and port was not specified and no sock specified") else do let t ← rd k "type"; let t ← lift (neNum t 1); let b ← lift (truthM t); if b = true then do let r ← lift (repA k); fail (valueX (cs "A Stream Socket was expected, got " ++ r)) else return k
def CdGiven (k : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → y = (.error (valueE "host and port was not specified and no sock specified"), s)) ∧ (¬k = .none → ReadP k "type" w s y fun t s => NeNum t 1 w s y fun t s => Truth t w s y fun b s => (b = true → RepW w y .whole k s fun r s => y = (.error (valueX (cs "A Stream Socket was expected, got " ++ r)), s)) ∧ (¬b = true → y = (.ok (k), s)))
theorem cdGiven_iff {k w s y} : CdGiven k w s y ↔ Gives (cdGiven k) w s y := by
  unfold CdGiven cdGiven; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure))
def cdCheckSsl (k : V) : L V := do if k = .none then return .none else do let _ ← fn "_check_ssl_socket" [k] []; return .none
def CdCheckSsl (k : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → y = (.ok (.none), s)) ∧ (¬k = .none → On (w.ask "_check_ssl_socket" [k] s []) y fun _ s => y = (.ok (.none), s))
theorem cdCheckSsl_iff {k w s y} : CdCheckSsl k w s y ↔ Gives (cdCheckSsl k) w s y := by
  unfold CdCheckSsl cdCheckSsl; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
def cdPick (k : V) (a : WhereBy) : L V := do if a.host = .none ∧ a.port = .none then cdGiven k else do if k = .none then cdFind a else fail (valueE "host/port and sock can not be specified at the same time")
def CdPick (k : V) (a : WhereBy) (w : World) (s : S) (y : R V) : Prop := (a.host = .none ∧ a.port = .none → CdGiven k w s y) ∧ (¬(a.host = .none ∧ a.port = .none) → (k = .none → CdFind a w s y) ∧ (¬k = .none → y = (.error (valueE "host/port and sock can not be specified at the same time"), s)))
theorem cdPick_iff {k a w s y} : CdPick k a w s y ↔ Gives (cdPick k a) w s y := by
  unfold CdPick cdPick; exact gives_if (cdGiven_iff) (gives_if (cdFind_iff) (gives_raise))
/-- create_connection(protocol_factory, host=None, port=None, *, ssl=None, family=0, proto=0, flags=0, sock=None, local_addr=None, server_hostname=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, happy_eyeballs_delay=None, interleave=None, all_errors=False) -/
def cdOpen (a : OpenBy) : L V := do let h := dflt a.host .none; let p := dflt a.port .none; let c := dflt a.ssl .none; let f := dflt a.family (.int 0); let q := dflt a.proto (.int 0); let g := dflt a.flags (.int 0); let k := dflt a.sock .none; let l := dflt a.local_ .none; let n := dflt a.name .none; let hs := dflt a.hand .none; let sh := dflt a.shut .none; let d := dflt a.delay .none; let i := dflt a.interleave .none; let e := dflt a.all (.bool false); let n ← cdName n c h; let _ ← cnOnlySsl "ssl_handshake_timeout" hs c; let _ ← cnOnlySsl "ssl_shutdown_timeout" sh c; let _ ← cdCheckSsl k; let k ← cdPick k ⟨a.o, h, p, f, q, g, l, d, if d ≠ .none ∧ i = .none then .int 1 else i, e⟩; let u ← me a.o "_create_connection_transport" [k,a.factory,c,n] [(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh)]; let r ← awaitL u; let t ← lift (unpackS 2 r); let b ← flagL a.o "_debug"; if b = true then do let k ← me (nthV t 0) "get_extra_info" [st "socket"] []; let _ ← fn "logger.debug" [st "%r connected to %s:%r: (%r, %r)",k,h,p,nthV t 0,nthV t 1] []; return V.list [nthV t 0, nthV t 1] else return V.list [nthV t 0, nthV t 1]
def CdOpen (a : OpenBy) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.host .none h → ∀ p, Arg a.port .none p → ∀ c, Arg a.ssl .none c → ∀ f, Arg a.family (.int 0) f → ∀ q, Arg a.proto (.int 0) q → ∀ g, Arg a.flags (.int 0) g → ∀ k, Arg a.sock .none k → ∀ l, Arg a.local_ .none l → ∀ n, Arg a.name .none n → ∀ hs, Arg a.hand .none hs → ∀ sh, Arg a.shut .none sh → ∀ d, Arg a.delay .none d → ∀ i, Arg a.interleave .none i → ∀ e, Arg a.all (.bool false) e → Behind (CdName n c h w s) y fun n s => Behind (CnOnlySsl "ssl_handshake_timeout" hs c w s) y fun _ s => Behind (CnOnlySsl "ssl_shutdown_timeout" sh c w s) y fun _ s => Behind (CdCheckSsl k w s) y fun _ s => Behind (CdPick k ⟨a.o, h, p, f, q, g, l, d, if d ≠ .none ∧ i = .none then .int 1 else i, e⟩ w s) y fun k s => MethK a.o "_create_connection_transport" [k,a.factory,c,n] [(cs "ssl_handshake_timeout",hs),(cs "ssl_shutdown_timeout",sh)] w s y fun u s => Awaited u w s y fun r s => UnpackS 2 r w s y fun t s => Behind (FlagL a.o "_debug" w s) y fun b s => (b = true → MethK (nthV t 0) "get_extra_info" [st "socket"] [] w s y fun k s => On (w.ask "logger.debug" [st "%r connected to %s:%r: (%r, %r)",k,h,p,nthV t 0,nthV t 1] s []) y fun _ s => y = (.ok (V.list [nthV t 0, nthV t 1]), s)) ∧ (¬b = true → y = (.ok (V.list [nthV t 0, nthV t 1]), s))
theorem cdOpen_iff {a w s y} : CdOpen a w s y ↔ Gives (cdOpen a) w s y := by
  unfold CdOpen cdOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => cdName_iff) fun _ _ => behind_iff (fun _ => cnOnlySsl_iff) fun _ _ => behind_iff (fun _ => cnOnlySsl_iff) fun _ _ => behind_iff (fun _ => cdCheckSsl_iff) fun _ _ => behind_iff (fun _ => cdPick_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)))))))))))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

