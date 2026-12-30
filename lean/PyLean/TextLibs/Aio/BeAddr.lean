import PyLean.TextLibs.Aio.BeServe
import PyLean.CoreLibs.HttpMod.Base

/-! Lib/asyncio/base_events.py, CPython 3.15.2: _ipaddr_info() and _interleave_addrinfos(), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### _ipaddr_info() (:102-158); the numbers are those of Linux: AF_UNSPEC 0, AF_INET 2, AF_INET6 10, SOCK_STREAM 1, SOCK_DGRAM 2, IPPROTO_TCP 6, IPPROTO_UDP 17. -/
/-- The arguments, and whether the module socket has an AF_INET6 (_HAS_IPv6) -/
structure IpBy where
  host : V
  port : V
  family : V
  type : V
  proto : V
  flowinfo : Option V
  scopeid : Option V
  six : Bool
/-- `int(v)` for a value that is no object and no infinity, or None for a TypeError or a ValueError of it -/
def portNum (v : V) : V := match numOf v with
  | some i => .int i
  | none => match fltOf v with
    | some x => (match fltInt x with | .ok i => .int i | .error _ => .none)
    | none => match (match v with | .str t => CoreLibs.HttpMod.intOfStr t | v => (rawIn v).bind (CoreLibs.HttpMod.intOf 10)) with | some i => .int i | none => .none
/-- The number of the port, or None when int(port) raises a TypeError or a ValueError -/
def avPort (v : V) : L V := do if v = .none ∨ v = .str [] ∨ v = bytesV [] then return .int 0 else do if (fltOf v).any (fun x => x.isInf) = true then fail (builtinX "OverflowError" ["ArithmeticError"] (cs "cannot convert float infinity to integer")) else do if isObj v = true then do match ← tryL (α := V) (fn "int" [v] [] >>= fun i => return i) ["TypeError","ValueError"] with | .inl _e => (return .none) | .inr i => (return i) else return portNum v
def AvPort (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none ∨ v = .str [] ∨ v = bytesV [] → y = (.ok (.int 0), s)) ∧ (¬(v = .none ∨ v = .str [] ∨ v = bytesV []) → ((fltOf v).any (fun x => x.isInf) = true → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "cannot convert float infinity to integer")), s)) ∧ (¬((fltOf v).any (fun x => x.isInf) = true) → (isObj v = true → Caught (fun z' : R V => On (w.ask "int" [v] s []) z' fun i s => z' = (.ok (i), s)) ["TypeError","ValueError"] y (fun _e s => y = (.ok (.none), s)) (fun i s => y = (.ok (i), s))) ∧ (¬(isObj v = true) → y = (.ok (portNum v), s))))
theorem avPort_iff {v w s y} : AvPort v w s y ↔ Gives (avPort v) w s y := by
  unfold AvPort avPort; exact gives_if (gives_pure) (gives_if (gives_raise) (gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)))
/-- A host of the type bytes is decoded. -/
def avHost (h : V) : L V := do if kindName h = cs "bytes" then fn "bytes.decode" [h,st "idna"] [] >>= fun t => return t else return h
def AvHost (h : V) (w : World) (s : S) (y : R V) : Prop := (kindName h = cs "bytes" → On (w.ask "bytes.decode" [h,st "idna"] s []) y fun t s => y = (.ok (t), s)) ∧ (¬(kindName h = cs "bytes") → y = (.ok (h), s))
theorem avHost_iff {h w s y} : AvHost h w s y ↔ Gives (avHost h) w s y := by
  unfold AvHost avHost; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- One turn of `for af in afs`: h, p and q are host, port and proto; None when the family f does not fit. -/
def avOne (a : IpBy) (f h p q : V) : L (Option V) := do match ← tryL (α := V) (do let _ ← fn "socket.inet_pton" [f,h] []; if a.six = false then return V.list [f,a.type,q,.str [],V.list [h,p]] else do let e ← lift (eqZ f (.int 10)); let b ← lift (truthM e); if b = true then do let x := dflt a.flowinfo (.int 0); let z := dflt a.scopeid (.int 0); return V.list [f,a.type,q,.str [],V.list [h,p,x,z]] else return V.list [f,a.type,q,.str [],V.list [h,p]]) ["OSError"] with | .inl _e => (return none) | .inr v => (return some v)
def AvOne (a : IpBy) (f h p q : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "socket.inet_pton" [f,h] s []) z' fun _ s => (a.six = false → z' = (.ok (V.list [f,a.type,q,.str [],V.list [h,p]]), s)) ∧ (¬a.six = false → EqZ w z' f (.int 10) s fun e s => Truth e w s z' fun b s => (b = true → ∀ x, Arg a.flowinfo (.int 0) x → ∀ z, Arg a.scopeid (.int 0) z → z' = (.ok (V.list [f,a.type,q,.str [],V.list [h,p,x,z]]), s)) ∧ (¬b = true → z' = (.ok (V.list [f,a.type,q,.str [],V.list [h,p]]), s)))) ["OSError"] y (fun _e s => y = (.ok (none), s)) (fun v s => y = (.ok (some v), s))
theorem avOne_iff {a f h p q w s y} : AvOne a f h p q w s y ↔ Gives (avOne a f h p q) w s y := by
  unfold AvOne avOne; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_pure))) (gives_pure))) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
def avAll (a : IpBy) (h p q : V) : List V → L V
  | [] => return .none
  | f :: l => avOne a f h p q >>= fun r => optL r (fun v => return v) (avAll a h p q l)
def AvAll (a : IpBy) (h p q : V) : List V → World → S → R V → Prop
  | [], _, s, y => y = (.ok .none, s)
  | f :: l, w, s, y => Behind (AvOne a f h p q w s) y fun r s => (∀ v, r = some v → y = (.ok v, s)) ∧ (r = none → AvAll a h p q l w s y)
theorem avAll_iff {a h p q w} : ∀ {l s y}, AvAll a h p q l w s y ↔ Gives (avAll a h p q l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => behind_iff (fun _ => avOne_iff) fun _ _ => optL_iff (fun _ => gives_pure) avAll_iff
/-- What is behind the choice of proto -/
def avRest (a : IpBy) (q : V) : L V := do let p ← avPort a.port; if p = .none then return .none else do let e ← lift (eqZ a.family (.int 0)); let b ← lift (truthM e); let h ← avHost a.host; let c ← lift (inList "%" h); if c = true then return .none else avAll a h p q (if b = true then .int 2 :: (if a.six = true then [.int 10] else []) else [a.family])
def AvRest (a : IpBy) (q : V) (w : World) (s : S) (y : R V) : Prop := Behind (AvPort a.port w s) y fun p s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → EqZ w y a.family (.int 0) s fun e s => Truth e w s y fun b s => Behind (AvHost a.host w s) y fun h s => InList "%" h w s y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → AvAll a h p q (if b = true then .int 2 :: (if a.six = true then [.int 10] else []) else [a.family]) w s y))
theorem avRest_iff {a q w s y} : AvRest a q w s y ↔ Gives (avRest a q) w s y := by
  unfold AvRest avRest; exact behind_iff (fun _ => avPort_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => avHost_iff) fun _ _ => step_iff (fun _ h => inList_iff h) fun _ _ => gives_if (gives_pure) (avAll_iff))
/-- _ipaddr_info(host, port, family, type, proto, flowinfo=0, scopeid=0) -/
def avInfo (a : IpBy) : L V := do let i ← askF "hasattr" [cls "socket",st "inet_pton"] []; if i = true then do let k ← lift (inInts a.proto [0,6,17]); if k = false ∨ a.host = .none then return .none else do let e ← lift (eqZ a.type (.int 1)); let b ← lift (truthM e); if b = true then avRest a (.int 6) else do let e ← lift (eqZ a.type (.int 2)); let b ← lift (truthM e); if b = true then avRest a (.int 17) else return .none else return .none
def AvInfo (a : IpBy) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [cls "socket",st "inet_pton"] [] w s) y fun i s => (i = true → InInts a.proto [0,6,17] w s y fun k s => (k = false ∨ a.host = .none → y = (.ok (.none), s)) ∧ (¬(k = false ∨ a.host = .none) → EqZ w y a.type (.int 1) s fun e s => Truth e w s y fun b s => (b = true → AvRest a (.int 6) w s y) ∧ (¬b = true → EqZ w y a.type (.int 2) s fun e s => Truth e w s y fun b s => (b = true → AvRest a (.int 17) w s y) ∧ (¬b = true → y = (.ok (.none), s))))) ∧ (¬i = true → y = (.ok (.none), s))
theorem avInfo_iff {a w s y} : AvInfo a w s y ↔ Gives (avInfo a) w s y := by
  unfold AvInfo avInfo; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => inInts_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (avRest_iff) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (avRest_iff) (gives_pure)))) (gives_pure)

/-! ### _interleave_addrinfos() (:161-180) -/
/-- addrinfos_by_family: each family with its list, in the order in which the families came first -/
abbrev Fams := List (V × List V)
/-- The address a is appended to the list of the family k, which is made when there is none. -/
def addTo (k a : V) : Fams → Fams | [] => [(k, [a])] | p :: l => if keyEq p.1 k = true then (p.1, p.2 ++ [a]) :: l else p :: addTo k a l
/-- `k in d` for a dict: only that k can be hashed is asked here. -/
def asKey (v : V) : M Unit := match Cx.noHash v with
  | some t => raise (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')")))))
  | none => return ()
def AsKey {β : Type} (v : V) (_ : World) (s : S) (y : R β) (K : Unit → S → Prop) : Prop :=
  (∀ t, Cx.noHash v = some t → y = (.error (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧ (Cx.noHash v = none → K () s)
theorem asKey_iff {β : Type} {v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AsKey v w s y K ↔ y = Then (asKey v w s) k := by
  unfold AsKey asKey; rw [opt_two]; cases Cx.noHash v with | some i => exact Iff.rfl | none => exact h _ _
/-- The place in a list of n members up to which `l[:v]` goes; an object as v is outside. -/
def upTo (v : V) (n : Nat) : M Nat := if v = .none then return n else match numOf v with
  | some i => return (if i < 0 then i + n else min i n).toNat
  | none => if isObj v = true then raise badShape else raise (typeX (cs "slice indices must be integers or have an __index__ method"))
def UpTo {β : Type} (v : V) (n : Nat) (_ : World) (s : S) (y : R β) (K : Nat → S → Prop) : Prop := (v = .none → K n s) ∧ (¬v = .none → (∀ i, numOf v = some i → K (if i < 0 then i + n else min i n).toNat s) ∧
  (numOf v = none → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (typeX (cs "slice indices must be integers or have an __index__ method")), s))))
theorem upTo_iff {β : Type} {v n w s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : UpTo v n w s y K ↔ y = Then (upTo v n w s) k := by
  unfold UpTo upTo; rw [ite_run, then_ite]; refine if_iff (h _ _) ?_
  rw [opt_two]; cases numOf v with
  | some i => exact h _ _
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
/-- The members at the places 0, 1, ... of the lists, for each place in the order of the lists: what zip_longest() and the generator behind it give -/
def weave (l : List (List V)) (n : Nat) : List V := (List.range n).flatMap fun i => l.filterMap (·[i]?)
/-- The length of the longest list -/
def longest (l : List (List V)) : Nat := (l.map List.length).foldr max 0
/-- _interleave_addrinfos(addrinfos, first_address_family_count=1) -/
def avMix (a : V × Option V) : L V := do let d ← forL a.1 [] fun d x => (do let k ← lift (itemAt x 0); let _ ← lift (asKey k); return addTo k x d); let n := dflt a.2 (.int 1); let c ← lift (gtZ n (.int 1)); let b ← lift (truthM c); if b = true then optL d.head? (fun p => (do let m ← lift (subM n (.int 1)); let i ← lift (upTo m p.2.length); let m ← lift (subM n (.int 1)); let j ← lift (upTo m p.2.length); let r := (p.2.drop j)::(d.drop 1).map (·.2); lift (newOf (p.2.take i ++ weave r (longest r))) >>= fun v => return v)) (fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))) else do let r := d.map (·.2); lift (newOf (weave r (longest r))) >>= fun v => return v
def AvMix (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := For a.1 [] (fun d x s z' => ItemAt x 0 w s z' fun k s => AsKey k w s z' fun _ s => z' = (.ok (addTo k x d), s)) w s y fun d s => ∀ n, Arg a.2 (.int 1) n → GtZ n (.int 1) w s y fun c s => Truth c w s y fun b s => (b = true → (∀ p, d.head? = some p → SubAt n (.int 1) w s y fun m s => UpTo m p.2.length w s y fun i s => SubAt n (.int 1) w s y fun m s => UpTo m p.2.length w s y fun j s => (let r := (p.2.drop j)::(d.drop 1).map (·.2); NewOf (p.2.take i ++ weave r (longest r)) s y fun v s => y = (.ok (v), s))) ∧ (d.head? = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧ (¬b = true → (let r := d.map (·.2); NewOf (weave r (longest r)) s y fun v s => y = (.ok (v), s)))
theorem avMix_iff {a w s y} : AvMix a w s y ↔ Gives (avMix a) w s y := by
  unfold AvMix avMix; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => asKey_iff h) fun _ _ => gives_pure) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (optL_iff (fun _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => upTo_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => upTo_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (gives_raise)) (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure))

/-! ### What the mixture keeps -/
/-- No address is lost, doubled or changed; the addresses of one list stay in their order; and the first of each list, in the order of the lists, stand in front. -/
def WeaveKeeps : Prop := ∀ l : List (List V), (weave l (longest l)).Perm l.flatten ∧ (∀ x ∈ l, x.Sublist (weave l (longest l))) ∧ (l.filterMap (·.head?)) <+: weave l (longest l)
theorem range_get {α : Type} : ∀ (x : List α) (n), x.length ≤ n → (List.range n).flatMap (fun i => (x[i]?).toList) = x
  | [], n, _ => by simp
  | a :: x, 0, h => by simp at h
  | a :: x, n + 1, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simpa using range_get x n (by simpa using h)
theorem perm_flat {α β : Type} (f g : α → List β) : ∀ l : List α, (l.flatMap fun i => f i ++ g i).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ (((perm_flat f g l).append_left _).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
theorem fm_cons (x : List V) (l : List (List V)) (i : Nat) : (x :: l).filterMap (·[i]?) = (x[i]?).toList ++ l.filterMap (·[i]?) := by
  rw [List.filterMap_cons]; cases x[i]? <;> rfl
theorem weave_perm : ∀ (l : List (List V)) (n), longest l ≤ n → (weave l n).Perm l.flatten
  | [], n, _ => by simp [weave]
  | x :: l, n, h => by
    have h : max x.length (longest l) ≤ n := h
    unfold weave; simp only [fm_cons, List.flatten_cons]
    refine (perm_flat _ _ _).trans ?_
    rw [range_get x n (by omega)]; exact (weave_perm l n (by omega)).append_left _
theorem sub_flat {α β : Type} (f g : α → List β) (h : ∀ a, (f a).Sublist (g a)) : ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => .refl _
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (sub_flat f g h l)
theorem get_sub (i : Nat) : ∀ {l : List (List V)} {x}, x ∈ l → (x[i]?).toList.Sublist (l.filterMap (·[i]?))
  | [], _, m => by cases m
  | z :: l, x, m => by
    rw [fm_cons]; rcases List.mem_cons.1 m with rfl | m
    · exact List.sublist_append_left _ _
    · exact (get_sub i m).trans (List.sublist_append_right _ _)
theorem le_longest : ∀ {l : List (List V)} {x}, x ∈ l → x.length ≤ longest l
  | [], _, m => by cases m
  | z :: l, x, m => by
    show x.length ≤ max z.length (longest l)
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := le_longest m; omega
theorem heads_nil : ∀ {l : List (List V)}, longest l = 0 → l.filterMap (·.head?) = []
  | [], _ => rfl
  | z :: l, h => by
    have h : max z.length (longest l) = 0 := h
    have e : z = [] := List.length_eq_zero_iff.1 (by omega)
    subst e; simpa using heads_nil (l := l) (by omega)
theorem weaveKeeps : WeaveKeeps := fun l => by
  refine ⟨weave_perm l _ (Nat.le_refl _), fun x m => ?_, ?_⟩
  · have := sub_flat (fun i => (x[i]?).toList) (fun i => l.filterMap (·[i]?)) (fun i => get_sub i m) (List.range (longest l))
    rwa [range_get x _ (le_longest m)] at this
  · unfold weave; cases h : longest l with
    | zero => rw [heads_nil h]; exact List.nil_prefix
    | succ n =>
      rw [List.range_succ_eq_map, List.flatMap_cons]
      have : (fun x : List V => x[0]?) = (·.head?) := by funext x; cases x <;> rfl
      rw [this]; exact List.prefix_append _ _
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

