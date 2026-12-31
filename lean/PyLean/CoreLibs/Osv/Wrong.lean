import PyLean.CoreLibs.Osv.Real

/-! Functions that a person could write in the place of these of Objects/object.c, and that the laws refuse. The world is that of the difftest. -/

namespace PyLean.CoreLibs.Osv

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Osv.Real
open PyLean.CoreLibs.Cvar (step)

/-- o0 has every method, and keeps itself in `__del__`; `__bytes__`, `__bool__` and the attributes of o1 give a wrong type or raise; o2 has a name of 250 bytes and the module builtins. -/
def C0 : Array Ob := #[
  { repr := .val (.s [97]), str := .val (.s [98]), bytes := some (.val (.by_ [1])), hash := some (.val (.i 5)), bool := .val (.b false), dir := .val (.l 0), qual := .val (.s [102]), modu := .val (.s [109]), abs := .val (.b true), call := true, del := some true },
  { repr := .exc "Boom", str := .val (.s [98]), bytes := some (.val (.i 3)), bool := .exc "Boom", abs := .val (.i 0) },
  { cls := String.ofList (List.replicate 250 'L'), qual := .val (.s [102]), modu := .val (.s (codes "builtins")) }]
def W0 : World V X St := world C0
/-- Classes without tp_hash, ready; and one that gets a tp_hash by PyType_Ready() -/
def Wn : World V X St := { W0 with hashSlot := fun _ _ => none }
def Wr : World V X St := { W0 with isReady := fun _ s => s.frame = false, ready := fun _ s => (.ok (), { s with frame := false }), hashSlot := fun _ s => if s.frame = true then none else some (ret 5) }
/-- No frame runs, and `__main__` has globals; keys() that gives a tuple -/
def Wm : World V X St := { W0 with hasFrame := fun _ => false, mainGlobals := ret (some (.l 0)) }
def Wt : World V X St := { W0 with keys := fun _ => ret (.t 1) }
/-- Objects that the garbage collector does not know -/
def Wg : World V X St := { W0 with isGc := fun _ _ => false }
def s0 : St where
  seqs := #[[.s [98], .s [97]], [.s [98], .s [97]]]
  locals := .l 0
/-- repr() of o0, then of 7 and of o0 again runs, and an exception is set. -/
def s1 : St where
  seqs := #[[.s [98], .s [97]], [.o 0, .i 7, .o 0], [.i 1]]
  guard := some (.l 1)
  exc := some ⟨"Boom", ""⟩
/-- o0 is finalized already. -/
def s3 : St where
  fin := [.o 0]
/-- What a state shows -/
structure Shot where
  seqs : List (List V)
  guard : Option V
  fin : List V
  saved : List V
  exc : Option X
  out : List Nat
  err : List Nat
  bad : List Nat
  log : List String
  refs : List (V × Int)
  gcs : List V
  deriving DecidableEq
def shot (s : St) : Shot := ⟨s.seqs.toList, s.guard, s.fin, s.saved, s.exc, s.out, s.err, s.bad, s.log.toList, s.refs, s.gcs⟩
def differ {α : Type} [DecidableEq α] (p q : L X St α) (s : St) : Bool := match p.run 30 s, q.run 30 s with | some y, some z => decide (y.1 ≠ z.1) || decide (shot y.2 ≠ shot z.2) | _, _ => false
theorem no {α : Type} [DecidableEq α] {A : Res X St α → Prop} {p q : L X St α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : differ q p s = true) : False := by
  unfold differ at d
  cases hq : q.run 30 s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run 30 s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d
      have e := gives_one ⟨30, hp⟩ ((h y).1 ((g y).2 ⟨30, hq⟩))
      subst e; simp at d

theorem ascii_wrong1 : ¬Law { fns with ascii := fun W v => op (W.reprOf v) } := fun q => no (fun y => law.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (fun y => q.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (by decide +kernel)
theorem ascii_wrong2 : ¬Law { fns with ascii := fun W v => op (W.reprOf v) >>= fun r => withS fun s => make (W.str ((W.chars r s).flatMap fun c => if c < 128 then [c] else [63])) } := fun q => no (fun y => law.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (fun y => q.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (by decide +kernel)
theorem ascii_wrong3 : ¬Law { fns with ascii := fun W v => op (W.reprOf v) >>= fun r => withS fun s => make (W.str ((W.chars r s).flatMap fun c => if c < 128 then [c] else 92 :: 117 :: hexs 4 c)) } := fun q => no (fun y => law.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (fun y => q.ascii (E := X) (O := V) W0 (some (.s [233])) s0 y) (by decide +kernel)
theorem ascii_wrong4 : ¬Law { fns with ascii := fun W v => op (W.reprOf v) >>= fun r => withS fun s => make (W.str ((W.chars r s).flatMap fun c => if c < 256 then escape_ c else 92 :: 117 :: hexs 4 c)) } := fun q => no (fun y => law.ascii (E := X) (O := V) W0 (some (.s [128512])) s0 y) (fun y => q.ascii (E := X) (O := V) W0 (some (.s [128512])) s0 y) (by decide +kernel)
theorem ascii_wrong5 : ¬Law { fns with ascii := fun W v => op (W.strOf v) >>= fun r => return r } := fun q => no (fun y => law.ascii (E := X) (O := V) W0 (some (.o 0)) s0 y) (fun y => q.ascii (E := X) (O := V) W0 (some (.o 0)) s0 y) (by decide +kernel)
theorem bytes_wrong1 : ¬Law { fns with bytes := fun W v => match v with | none => make (W.bytes (codes "<NULL>")) | some v => op (W.fromObject v) } := fun q => no (fun y => law.bytes (E := X) (O := V) W0 (some (.o 0)) s0 y) (fun y => q.bytes (E := X) (O := V) W0 (some (.o 0)) s0 y) (by decide +kernel)
theorem bytes_wrong2 : ¬Law { fns with bytes := fun W v => match v with | none => make (W.bytes (codes "<NULL>")) | some v => withS fun s => if W.isBytes v s = true then return v else bytes_ W (some v) } := fun q => no (fun y => law.bytes (E := X) (O := V) W0 (some (.bs [97])) s0 y) (fun y => q.bytes (E := X) (O := V) W0 (some (.bs [97])) s0 y) (by decide +kernel)
theorem bytes_wrong3 : ¬Law { fns with bytes := fun W v => match v with | none => make (W.bytes (codes "<NULL>")) | some v => op (W.special v "__bytes__") >>= fun f => match f with | some f => op (W.callNoArgs f) | none => op (W.fromObject v) } := fun q => no (fun y => law.bytes (E := X) (O := V) W0 (some (.o 1)) s0 y) (fun y => q.bytes (E := X) (O := V) W0 (some (.o 1)) s0 y) (by decide +kernel)
theorem bytes_wrong4 : ¬Law { fns with bytes := fun W v => match v with | none => make (W.bytes (codes "<NULL>")) | some v => op (W.special v "__bytes__") >>= fun f => match f with | some f => op (W.callNoArgs f) >>= fun r => withS fun s => if W.isBytes r s = false then fail "TypeError" ("__bytes__ returned non-bytes (type " ++ W.tpName r s ++ ")") else return r | none => op (W.fromObject v) } := fun q => no (fun y => law.bytes (E := X) (O := V) W0 (some (.o 1)) s0 y) (fun y => q.bytes (E := X) (O := V) W0 (some (.o 1)) s0 y) (by decide +kernel)
theorem bytes_wrong5 : ¬Law { fns with bytes := fun W v => match v with | none => make (W.bytes []) | some v => bytes_ W (some v) } := fun q => no (fun y => law.bytes (E := X) (O := V) W0 none s0 y) (fun y => q.bytes (E := X) (O := V) W0 none s0 y) (by decide +kernel)
theorem functionStr_wrong1 : ¬Law { fns with functionStr := fun W x => op (W.strOf (some x)) } := fun q => no (fun y => law.functionStr (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.functionStr (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem functionStr_wrong2 : ¬Law { fns with functionStr := fun W x => op (W.optAttr x "__qualname__") >>= fun q => match q with | none => op (W.strOf (some x)) | some q => op (W.strOf (some q)) >>= fun b => withS fun s => make (W.str (W.chars b s ++ codes "()")) } := fun q => no (fun y => law.functionStr (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.functionStr (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem functionStr_wrong3 : ¬Law { fns with functionStr := fun W x => op (W.optAttr x "__qualname__") >>= fun q => match q with | none => op (W.reprOf (some x)) | some _ => functionStr_ W x } := fun q => no (fun y => law.functionStr (E := X) (O := V) W0 (.o 1) s0 y) (fun y => q.functionStr (E := X) (O := V) W0 (.o 1) s0 y) (by decide +kernel)
theorem functionStr_wrong4 : ¬Law { fns with functionStr := fun W x => op (W.optAttr x "__qualname__") >>= fun q => match q with | none => op (W.strOf (some x)) | some q => op (W.optAttr x "__module__") >>= fun m => op (W.strOf (some (m.getD W.none))) >>= fun a => op (W.strOf (some q)) >>= fun b => withS fun s => make (W.str (W.chars a s ++ codes "." ++ W.chars b s ++ codes "()")) } := fun q => no (fun y => law.functionStr (E := X) (O := V) W0 (.o 2) s0 y) (fun y => q.functionStr (E := X) (O := V) W0 (.o 2) s0 y) (by decide +kernel)
theorem print_wrong1 : ¬Law { fns with print := fun W v fp f => print_ W v fp 0 } := fun q => no (fun y => law.print (E := X) (O := V) W0 (some (.o 0)) 1 1 s0 y) (fun y => q.print (E := X) (O := V) W0 (some (.o 0)) 1 1 s0 y) (by decide +kernel)
theorem print_wrong2 : ¬Law { fns with print := fun W v fp f => match v with | none => print_ W v fp f | some _ => op (W.reprOf v) >>= fun r => op (W.utf8 r) >>= fun t => make (W.write fp t) >>= fun _ => return () } := fun q => no (fun y => law.print (E := X) (O := V) W0 (some (.i 7)) 3 0 s0 y) (fun y => q.print (E := X) (O := V) W0 (some (.i 7)) 3 0 s0 y) (by decide +kernel)
theorem print_wrong3 : ¬Law { fns with print := fun W v fp f => match v with | none => return () | some _ => print_ W v fp f } := fun q => no (fun y => law.print (E := X) (O := V) W0 none 1 0 s0 y) (fun y => q.print (E := X) (O := V) W0 none 1 0 s0 y) (by decide +kernel)
theorem print_wrong4 : ¬Law { fns with print := fun W v fp f => step (W.clearErr fp) >>= fun _ => match v with | none => print_ W v fp f | some _ => op (W.reprOf v) >>= fun r => op (W.utf8 r) >>= fun t => make (W.write fp t) >>= fun all => if all = true then return () else make W.osErr >>= fun e => throwX (.out e) } := fun q => no (fun y => law.print (E := X) (O := V) W0 (some (.i 7)) 3 0 s0 y) (fun y => q.print (E := X) (O := V) W0 (some (.i 7)) 3 0 s0 y) (by decide +kernel)
theorem dump_wrong1 : ¬Law { fns with dump := fun W v => return () } := fun q => no (fun y => law.dump (E := X) (O := V) W0 none s0 y) (fun y => q.dump (E := X) (O := V) W0 none s0 y) (by decide +kernel)
theorem dump_wrong2 : ¬Law { fns with dump := fun W v => match v with | none => dump_ W v | some x => print_ W (some x) W.stderr 0 } := fun q => no (fun y => law.dump (E := X) (O := V) W0 (some (.o 1)) s0 y) (fun y => q.dump (E := X) (O := V) W0 (some (.o 1)) s0 y) (by decide +kernel)
theorem dump_wrong3 : ¬Law { fns with dump := fun W v => dump_ W v >>= fun _ => step (W.setExc none) } := fun q => no (fun y => law.dump (E := X) (O := V) W0 (some (.o 0)) s1 y) (fun y => q.dump (E := X) (O := V) W0 (some (.o 0)) s1 y) (by decide +kernel)
theorem dump_wrong4 : ¬Law { fns with dump := fun W v => print_ W v W.stderr 0 >>= fun _ => dump_ W v } := fun q => no (fun y => law.dump (E := X) (O := V) W0 (some (.o 0)) s0 y) (fun y => q.dump (E := X) (O := V) W0 (some (.o 0)) s0 y) (by decide +kernel)
theorem hashNot_wrong1 : ¬Law { fns with hashNot := fun W v => return 0 } := fun q => no (fun y => law.hashNot (E := X) (O := V) W0 (.l 0) s0 y) (fun y => q.hashNot (E := X) (O := V) W0 (.l 0) s0 y) (by decide +kernel)
theorem hashNot_wrong2 : ¬Law { fns with hashNot := fun W v => withS fun s => fail "TypeError" ("unhashable type: " ++ W.tpName v s) } := fun q => no (fun y => law.hashNot (E := X) (O := V) W0 (.l 0) s0 y) (fun y => q.hashNot (E := X) (O := V) W0 (.l 0) s0 y) (by decide +kernel)
theorem hashNot_wrong3 : ¬Law { fns with hashNot := fun W v => withS fun s => fail "TypeError" ("unhashable type: '" ++ W.tpName v s ++ "'") } := fun q => no (fun y => law.hashNot (E := X) (O := V) W0 (.o 2) s0 y) (fun y => q.hashNot (E := X) (O := V) W0 (.o 2) s0 y) (by decide +kernel)
theorem hash_wrong1 : ¬Law { fns with hash := fun W v => hashNot_ W v } := fun q => no (fun y => law.hash (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.hash (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem hash_wrong2 : ¬Law { fns with hash := fun W v => match W.hashSlot v with | _ => return 0 } := fun q => no (fun y => law.hash (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.hash (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem hash_wrong3 : ¬Law { fns with hash := fun W v => withS fun s => match W.hashSlot v s with | some _ => hashNot_ W v | none => return 7 } := fun q => no (fun y => law.hash (E := X) (O := V) Wn (.i 7) s0 y) (fun y => q.hash (E := X) (O := V) Wn (.i 7) s0 y) (by decide +kernel)
theorem hash_wrong4 : ¬Law { fns with hash := fun W v => hashNot_ W v } := fun q => no (fun y => law.hash (E := X) (O := V) Wr (.i 7) s0 y) (fun y => q.hash (E := X) (O := V) Wr (.i 7) s0 y) (by decide +kernel)
theorem not_wrong1 : ¬Law { fns with not := fun W v => op (W.truth v) } := fun q => no (fun y => law.not (E := X) (O := V) W0 (.i 7) s0 y) (fun y => q.not (E := X) (O := V) W0 (.i 7) s0 y) (by decide +kernel)
theorem not_wrong2 : ¬Law { fns with not := fun W v => try_ (W.truth v) >>= fun r => match r with | .ok b => return !b | .error _ => return true } := fun q => no (fun y => law.not (E := X) (O := V) W0 (.o 1) s0 y) (fun y => q.not (E := X) (O := V) W0 (.o 1) s0 y) (by decide +kernel)
theorem not_wrong3 : ¬Law { fns with not := fun W v => return false } := fun q => no (fun y => law.not (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.not (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem isAbstract_wrong1 : ¬Law { fns with isAbstract := fun W v => match v with | none => return false | some v => op (W.optAttr v "__isabstractmethod__") >>= fun a => return a.isSome } := fun q => no (fun y => law.isAbstract (E := X) (O := V) W0 (some (.o 1)) s0 y) (fun y => q.isAbstract (E := X) (O := V) W0 (some (.o 1)) s0 y) (by decide +kernel)
theorem isAbstract_wrong2 : ¬Law { fns with isAbstract := fun W v => return false } := fun q => no (fun y => law.isAbstract (E := X) (O := V) W0 (some (.o 0)) s0 y) (fun y => q.isAbstract (E := X) (O := V) W0 (some (.o 0)) s0 y) (by decide +kernel)
theorem isAbstract_wrong3 : ¬Law { fns with isAbstract := fun W v => match v with | none => return false | some v => op (W.truth v) } := fun q => no (fun y => law.isAbstract (E := X) (O := V) W0 (some (.o 1)) s0 y) (fun y => q.isAbstract (E := X) (O := V) W0 (some (.o 1)) s0 y) (by decide +kernel)
theorem isAbstract_wrong4 : ¬Law { fns with isAbstract := fun W v => match v with | none => return true | some _ => isAbstract_ W v } := fun q => no (fun y => law.isAbstract (E := X) (O := V) W0 none s0 y) (fun y => q.isAbstract (E := X) (O := V) W0 none s0 y) (by decide +kernel)
theorem selfIter_wrong1 : ¬Law { fns with selfIter := fun W v => op (W.seqList v) } := fun q => no (fun y => law.selfIter (E := X) (O := V) W0 (.l 0) s0 y) (fun y => q.selfIter (E := X) (O := V) W0 (.l 0) s0 y) (by decide +kernel)
theorem selfIter_wrong2 : ¬Law { fns with selfIter := fun W v => return W.none } := fun q => no (fun y => law.selfIter (E := X) (O := V) W0 (.l 0) s0 y) (fun y => q.selfIter (E := X) (O := V) W0 (.l 0) s0 y) (by decide +kernel)
theorem selfIter_wrong3 : ¬Law { fns with selfIter := fun W v => withS fun s => fail "TypeError" ("'" ++ W.tpName v s ++ "' object is not iterable") } := fun q => no (fun y => law.selfIter (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.selfIter (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem nextNot_wrong1 : ¬Law { fns with nextNot := fun W v => return v } := fun q => no (fun y => law.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem nextNot_wrong2 : ¬Law { fns with nextNot := fun W v => withS fun s => fail "TypeError" ("'" ++ W.tpName v s ++ "' object is not an iterator") } := fun q => no (fun y => law.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem nextNot_wrong3 : ¬Law { fns with nextNot := fun W v => withS fun s => fail "TypeError" ("'" ++ W.tpName v s ++ "' object is not iterable") } := fun q => no (fun y => law.nextNot (E := X) (O := V) W0 (.o 2) s0 y) (fun y => q.nextNot (E := X) (O := V) W0 (.o 2) s0 y) (by decide +kernel)
theorem nextNot_wrong4 : ¬Law { fns with nextNot := fun W v => fail "StopIteration" "" } := fun q => no (fun y => law.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.nextNot (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem dirLocals_wrong1 : ¬Law { fns with dirLocals := fun W  => op W.frameLocals >>= fun l => op (W.keys l) } := fun q => no (fun y => law.dirLocals (E := X) (O := V) W0  s0 y) (fun y => q.dirLocals (E := X) (O := V) W0  s0 y) (by decide +kernel)
theorem dirLocals_wrong2 : ¬Law { fns with dirLocals := fun W  => op W.frameLocals >>= fun l => op (W.keys l) >>= fun n => op (W.sort n) >>= fun _ => return l } := fun q => no (fun y => law.dirLocals (E := X) (O := V) W0  s0 y) (fun y => q.dirLocals (E := X) (O := V) W0  s0 y) (by decide +kernel)
theorem dirLocals_wrong3 : ¬Law { fns with dirLocals := fun W  => withS fun s => if W.hasFrame s = true then dirLocals_ W else fail "SystemError" "frame does not exist" } := fun q => no (fun y => law.dirLocals (E := X) (O := V) Wm  s0 y) (fun y => q.dirLocals (E := X) (O := V) Wm  s0 y) (by decide +kernel)
theorem dirLocals_wrong4 : ¬Law { fns with dirLocals := fun W  => op W.frameLocals >>= fun l => op (W.keys l) >>= fun n => op (W.sort n) >>= fun _ => return n } := fun q => no (fun y => law.dirLocals (E := X) (O := V) Wt  s0 y) (fun y => q.dirLocals (E := X) (O := V) Wt  s0 y) (by decide +kernel)
theorem dirObject_wrong1 : ¬Law { fns with dirObject := fun W v => op (W.special v "__dir__") >>= fun f => match f with | none => fail "TypeError" "object does not provide __dir__" | some f => op (W.callNoArgs f) >>= fun r => op (W.seqList r) } := fun q => no (fun y => law.dirObject (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.dirObject (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem dirObject_wrong2 : ¬Law { fns with dirObject := fun W v => op (W.special v "__dir__") >>= fun f => match f with | none => fail "TypeError" "object does not provide __dir__" | some f => op (W.callNoArgs f) >>= fun r => op (W.sort r) >>= fun _ => return r } := fun q => no (fun y => law.dirObject (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.dirObject (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem dirObject_wrong3 : ¬Law { fns with dirObject := fun W v => op (W.special v "__dir__") >>= fun f => match f with | none => fail "AttributeError" "__dir__" | some f => op (W.callNoArgs f) >>= fun r => op (W.seqList r) >>= fun l => op (W.sort l) >>= fun _ => return l } := fun q => no (fun y => law.dirObject (E := X) (O := V) W0 (.i 7) s0 y) (fun y => q.dirObject (E := X) (O := V) W0 (.i 7) s0 y) (by decide +kernel)
theorem noneRepr_wrong1 : ¬Law { fns with noneRepr := fun W x => make (W.str (codes "NoneType")) } := fun q => no (fun y => law.noneRepr (E := X) (O := V) W0 .none s0 y) (fun y => q.noneRepr (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneRepr_wrong2 : ¬Law { fns with noneRepr := fun W x => return x } := fun q => no (fun y => law.noneRepr (E := X) (O := V) W0 .none s0 y) (fun y => q.noneRepr (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneRepr_wrong3 : ¬Law { fns with noneRepr := fun W x => make (W.str (codes "none")) } := fun q => no (fun y => law.noneRepr (E := X) (O := V) W0 .none s0 y) (fun y => q.noneRepr (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem niRepr_wrong1 : ¬Law { fns with niRepr := fun W x => make (W.str (codes "NotImplementedType")) } := fun q => no (fun y => law.niRepr (E := X) (O := V) W0 .ni s0 y) (fun y => q.niRepr (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niRepr_wrong2 : ¬Law { fns with niRepr := fun W x => return x } := fun q => no (fun y => law.niRepr (E := X) (O := V) W0 .ni s0 y) (fun y => q.niRepr (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niRepr_wrong3 : ¬Law { fns with niRepr := fun W x => make (W.str (codes "<NotImplemented>")) } := fun q => no (fun y => law.niRepr (E := X) (O := V) W0 .ni s0 y) (fun y => q.niRepr (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niReduce_wrong1 : ¬Law { fns with niReduce := fun W x => make (W.str (codes "NotImplementedType")) } := fun q => no (fun y => law.niReduce (E := X) (O := V) W0 .ni s0 y) (fun y => q.niReduce (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niReduce_wrong2 : ¬Law { fns with niReduce := fun W x => return x } := fun q => no (fun y => law.niReduce (E := X) (O := V) W0 .ni s0 y) (fun y => q.niReduce (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niReduce_wrong3 : ¬Law { fns with niReduce := fun W x => make (W.str (codes "None")) } := fun q => no (fun y => law.niReduce (E := X) (O := V) W0 .ni s0 y) (fun y => q.niReduce (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem noneNew_wrong1 : ¬Law { fns with noneNew := fun W a k => return W.none } := fun q => no (fun y => law.noneNew (E := X) (O := V) W0 [.i 1] [] s0 y) (fun y => q.noneNew (E := X) (O := V) W0 [.i 1] [] s0 y) (by decide +kernel)
theorem noneNew_wrong2 : ¬Law { fns with noneNew := fun W a k => if a.length ≠ 0 then fail "TypeError" "NoneType takes no arguments" else return W.none } := fun q => no (fun y => law.noneNew (E := X) (O := V) W0 [] [(.s [107], .i 1)] s0 y) (fun y => q.noneNew (E := X) (O := V) W0 [] [(.s [107], .i 1)] s0 y) (by decide +kernel)
theorem noneNew_wrong3 : ¬Law { fns with noneNew := fun W a k => if a.length ≠ 0 ∨ k.length ≠ 0 then fail "TypeError" "NoneType() takes no arguments" else return W.none } := fun q => no (fun y => law.noneNew (E := X) (O := V) W0 [.i 1] [] s0 y) (fun y => q.noneNew (E := X) (O := V) W0 [.i 1] [] s0 y) (by decide +kernel)
theorem noneNew_wrong4 : ¬Law { fns with noneNew := fun W a k => return W.notImpl } := fun q => no (fun y => law.noneNew (E := X) (O := V) W0 [] [] s0 y) (fun y => q.noneNew (E := X) (O := V) W0 [] [] s0 y) (by decide +kernel)
theorem niNew_wrong1 : ¬Law { fns with niNew := fun W a k => return W.notImpl } := fun q => no (fun y => law.niNew (E := X) (O := V) W0 [.i 1] [] s0 y) (fun y => q.niNew (E := X) (O := V) W0 [.i 1] [] s0 y) (by decide +kernel)
theorem niNew_wrong2 : ¬Law { fns with niNew := fun W a k => if a.length ≠ 0 then fail "TypeError" "NotImplementedType takes no arguments" else return W.notImpl } := fun q => no (fun y => law.niNew (E := X) (O := V) W0 [] [(.s [107], .i 1)] s0 y) (fun y => q.niNew (E := X) (O := V) W0 [] [(.s [107], .i 1)] s0 y) (by decide +kernel)
theorem niNew_wrong3 : ¬Law { fns with niNew := fun W a k => if a.length ≠ 0 ∨ k.length ≠ 0 then fail "TypeError" "NotImplementedType() takes no arguments" else return W.notImpl } := fun q => no (fun y => law.niNew (E := X) (O := V) W0 [.i 1] [] s0 y) (fun y => q.niNew (E := X) (O := V) W0 [.i 1] [] s0 y) (by decide +kernel)
theorem niNew_wrong4 : ¬Law { fns with niNew := fun W a k => return W.none } := fun q => no (fun y => law.niNew (E := X) (O := V) W0 [] [] s0 y) (fun y => q.niNew (E := X) (O := V) W0 [] [] s0 y) (by decide +kernel)
theorem noneBool_wrong1 : ¬Law { fns with noneBool := fun W x => return true } := fun q => no (fun y => law.noneBool (E := X) (O := V) W0 .none s0 y) (fun y => q.noneBool (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneBool_wrong2 : ¬Law { fns with noneBool := fun W x => fail "TypeError" "None should not be used in a boolean context" } := fun q => no (fun y => law.noneBool (E := X) (O := V) W0 .none s0 y) (fun y => q.noneBool (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneBool_wrong3 : ¬Law { fns with noneBool := fun W x => step (W.setExc none) >>= fun _ => return false } := fun q => no (fun y => law.noneBool (E := X) (O := V) W0 .none s1 y) (fun y => q.noneBool (E := X) (O := V) W0 .none s1 y) (by decide +kernel)
theorem noneHash_wrong1 : ¬Law { fns with noneHash := fun W x => return 0 } := fun q => no (fun y => law.noneHash (E := X) (O := V) W0 .none s0 y) (fun y => q.noneHash (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneHash_wrong2 : ¬Law { fns with noneHash := fun W x => return -56072160 } := fun q => no (fun y => law.noneHash (E := X) (O := V) W0 .none s0 y) (fun y => q.noneHash (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem noneHash_wrong3 : ¬Law { fns with noneHash := fun W x => hashNot_ W x } := fun q => no (fun y => law.noneHash (E := X) (O := V) W0 .none s0 y) (fun y => q.noneHash (E := X) (O := V) W0 .none s0 y) (by decide +kernel)
theorem niBool_wrong1 : ¬Law { fns with niBool := fun W x => return true } := fun q => no (fun y => law.niBool (E := X) (O := V) W0 .ni s0 y) (fun y => q.niBool (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niBool_wrong2 : ¬Law { fns with niBool := fun W x => fail "TypeError" "NotImplemented should not be used in boolean context" } := fun q => no (fun y => law.niBool (E := X) (O := V) W0 .ni s0 y) (fun y => q.niBool (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem niBool_wrong3 : ¬Law { fns with niBool := fun W x => return false } := fun q => no (fun y => law.niBool (E := X) (O := V) W0 .ni s0 y) (fun y => q.niBool (E := X) (O := V) W0 .ni s0 y) (by decide +kernel)
theorem enter_wrong1 : ¬Law { fns with enter := fun W x => return false } := fun q => no (fun y => law.enter (E := X) (O := V) W0 (.i 7) s1 y) (fun y => q.enter (E := X) (O := V) W0 (.i 7) s1 y) (by decide +kernel)
theorem enter_wrong2 : ¬Law { fns with enter := fun W x => withS fun s => match W.threadDict s with | none => return false | some d => op (W.dictGet d "Py_Repr") >>= fun l => match l with | none => return false | some l => withS fun s => return decide (x ∈ W.items l s) } := fun q => no (fun y => law.enter (E := X) (O := V) W0 .none s1 y) (fun y => q.enter (E := X) (O := V) W0 .none s1 y) (by decide +kernel)
theorem enter_wrong3 : ¬Law { fns with enter := fun W x => enter_ W x >>= fun _ => return false } := fun q => no (fun y => law.enter (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.enter (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem enter_wrong4 : ¬Law { fns with enter := fun W x => withS fun s => match W.threadDict s with | none => return false | some d => op (W.dictGet d "Py_Repr") >>= fun l => match l with | none => return false | some l => op (W.append l x) >>= fun _ => return true } := fun q => no (fun y => law.enter (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.enter (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem leave_wrong1 : ¬Law { fns with leave := fun W x => return () } := fun q => no (fun y => law.leave (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.leave (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem leave_wrong2 : ¬Law { fns with leave := fun W x => leave_ W x >>= fun _ => step (W.setExc none) } := fun q => no (fun y => law.leave (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.leave (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem leave_wrong3 : ¬Law { fns with leave := fun W x => leave_ W x >>= fun _ => leave_ W x } := fun q => no (fun y => law.leave (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.leave (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem leave_wrong4 : ¬Law { fns with leave := fun W x => withS fun s => match W.threadDict s with | none => return () | some d => op (W.dictGet d "Py_Repr") >>= fun l => match l with | none => return () | some l => op (W.delAt l 0) } := fun q => no (fun y => law.leave (E := X) (O := V) W0 (.o 0) s1 y) (fun y => q.leave (E := X) (O := V) W0 (.o 0) s1 y) (by decide +kernel)
theorem getConstant_wrong1 : ¬Law { fns with getConstant := fun W i => return (constants W).getD (3 - i) W.none } := fun q => no (fun y => law.getConstant (E := X) (O := V) W0 1 s0 y) (fun y => q.getConstant (E := X) (O := V) W0 1 s0 y) (by decide +kernel)
theorem getConstant_wrong2 : ¬Law { fns with getConstant := fun W i => return (constants W).getD i W.none } := fun q => no (fun y => law.getConstant (E := X) (O := V) W0 10 s0 y) (fun y => q.getConstant (E := X) (O := V) W0 10 s0 y) (by decide +kernel)
theorem getConstant_wrong3 : ¬Law { fns with getConstant := fun W i => match (constants W)[i]? with | some x => return x | none => fail "IndexError" "index out of range" } := fun q => no (fun y => law.getConstant (E := X) (O := V) W0 10 s0 y) (fun y => q.getConstant (E := X) (O := V) W0 10 s0 y) (by decide +kernel)
theorem getConstant_wrong4 : ¬Law { fns with getConstant := fun W i => match ((constants W).take 9)[i]? with | some x => return x | none => fail "SystemError" (W.file ++ ":3475: bad argument to internal function") } := fun q => no (fun y => law.getConstant (E := X) (O := V) W0 9 s0 y) (fun y => q.getConstant (E := X) (O := V) W0 9 s0 y) (by decide +kernel)
theorem getBorrowed_wrong1 : ¬Law { fns with getBorrowed := fun W i => return (constants W).getD (3 - i) W.none } := fun q => no (fun y => law.getBorrowed (E := X) (O := V) W0 1 s0 y) (fun y => q.getBorrowed (E := X) (O := V) W0 1 s0 y) (by decide +kernel)
theorem getBorrowed_wrong2 : ¬Law { fns with getBorrowed := fun W i => return (constants W).getD i W.none } := fun q => no (fun y => law.getBorrowed (E := X) (O := V) W0 10 s0 y) (fun y => q.getBorrowed (E := X) (O := V) W0 10 s0 y) (by decide +kernel)
theorem getBorrowed_wrong3 : ¬Law { fns with getBorrowed := fun W i => match (constants W)[i]? with | some x => return x | none => fail "IndexError" "index out of range" } := fun q => no (fun y => law.getBorrowed (E := X) (O := V) W0 10 s0 y) (fun y => q.getBorrowed (E := X) (O := V) W0 10 s0 y) (by decide +kernel)
theorem getBorrowed_wrong4 : ¬Law { fns with getBorrowed := fun W i => match ((constants W).take 9)[i]? with | some x => return x | none => fail "SystemError" (W.file ++ ":3475: bad argument to internal function") } := fun q => no (fun y => law.getBorrowed (E := X) (O := V) W0 9 s0 y) (fun y => q.getBorrowed (E := X) (O := V) W0 9 s0 y) (by decide +kernel)
theorem callFinalizer_wrong1 : ¬Law { fns with callFinalizer := fun W x => return () } := fun q => no (fun y => law.callFinalizer (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.callFinalizer (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem callFinalizer_wrong2 : ¬Law { fns with callFinalizer := fun W x => withS fun s => match W.finalize x s with | none => return () | some f => step f } := fun q => no (fun y => law.callFinalizer (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.callFinalizer (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem callFinalizer_wrong3 : ¬Law { fns with callFinalizer := fun W x => withS fun s => match W.finalize x s with | none => return () | some f => step f >>= fun _ => step (W.setFinalized x) } := fun q => no (fun y => law.callFinalizer (E := X) (O := V) W0 (.o 0) s3 y) (fun y => q.callFinalizer (E := X) (O := V) W0 (.o 0) s3 y) (by decide +kernel)
theorem callFinalizer_wrong4 : ¬Law { fns with callFinalizer := fun W x => callFinalizer_ W x >>= fun _ => callFinalizer_ W x } := fun q => no (fun y => law.callFinalizer (E := X) (O := V) Wg (.o 0) s0 y) (fun y => q.callFinalizer (E := X) (O := V) Wg (.o 0) s0 y) (by decide +kernel)
theorem fromDealloc_wrong1 : ¬Law { fns with fromDealloc := fun W x => callFinalizer_ W x >>= fun _ => return false } := fun q => no (fun y => law.fromDealloc (E := X) (O := V) W0 (.f 0 0) s0 y) (fun y => q.fromDealloc (E := X) (O := V) W0 (.f 0 0) s0 y) (by decide +kernel)
theorem fromDealloc_wrong2 : ¬Law { fns with fromDealloc := fun W x => step (W.resurrectStart x) >>= fun _ => callFinalizer_ W x >>= fun _ => make (W.resurrectEnd x) } := fun q => no (fun y => law.fromDealloc (E := X) (O := V) W0 (.o 0) s0 y) (fun y => q.fromDealloc (E := X) (O := V) W0 (.o 0) s0 y) (by decide +kernel)
theorem fromDealloc_wrong3 : ¬Law { fns with fromDealloc := fun W x => fromDealloc_ W x >>= fun b => return !b } := fun q => no (fun y => law.fromDealloc (E := X) (O := V) W0 (.f 0 0) s0 y) (fun y => q.fromDealloc (E := X) (O := V) W0 (.f 0 0) s0 y) (by decide +kernel)
theorem callable_wrong1 : ¬Law { fns with callable := fun W v _ => v.isSome } := fun q => absurd ((q.callable W0 (some (.i 7)) s0).1 rfl) (by rintro ⟨_, h, g⟩; cases h; revert g; decide)
theorem callable_wrong2 : ¬Law { fns with callable := fun W _ _ => false } := fun q => absurd ((q.callable W0 (some (.o 0)) s0).2 ⟨_, rfl, by decide⟩) (by decide)
theorem callable_wrong3 : ¬Law { fns with callable := fun W v s => match v with | none => true | some v => W.hasCall v s } := fun q => absurd ((q.callable W0 none s0).1 rfl) (by rintro ⟨_, h, _⟩; cases h)
theorem is_wrong1 : ¬Law { fns with is := fun W _ _ => true } := fun q => absurd ((q.is W0 .none .ni).1 rfl) (by decide)
theorem is_wrong2 : ¬Law { fns with is := fun W x y => decide (x = y ∧ x ≠ W.none) } := fun q => absurd ((q.is W0 .none .none).2 rfl) (by decide)
theorem is_wrong3 : ¬Law { fns with is := fun W x y => decide (x ≠ y) } := fun q => absurd ((q.is W0 .none .none).2 rfl) (by decide)
theorem isNone_wrong1 : ¬Law { fns with isNone := fun W x => decide (x = W.false_) } := fun q => absurd ((q.isNone W0 W0.false_).1 (by decide)) (by decide)
theorem isNone_wrong2 : ¬Law { fns with isNone := fun W _ => false } := fun q => absurd ((q.isNone W0 W0.none).2 rfl) (by decide)
theorem isNone_wrong3 : ¬Law { fns with isNone := fun W x => decide (x = W.none ∨ x = W.false_) } := fun q => absurd ((q.isNone W0 W0.false_).1 (by decide)) (by decide)
theorem isTrue_wrong1 : ¬Law { fns with isTrue := fun W x => decide (x = W.one) } := fun q => absurd ((q.isTrue W0 W0.one).1 (by decide)) (by decide)
theorem isTrue_wrong2 : ¬Law { fns with isTrue := fun W _ => false } := fun q => absurd ((q.isTrue W0 W0.true_).2 rfl) (by decide)
theorem isTrue_wrong3 : ¬Law { fns with isTrue := fun W x => decide (x = W.true_ ∨ x = W.one) } := fun q => absurd ((q.isTrue W0 W0.one).1 (by decide)) (by decide)
theorem isFalse_wrong1 : ¬Law { fns with isFalse := fun W x => decide (x = W.none) } := fun q => absurd ((q.isFalse W0 W0.none).1 (by decide)) (by decide)
theorem isFalse_wrong2 : ¬Law { fns with isFalse := fun W _ => false } := fun q => absurd ((q.isFalse W0 W0.false_).2 rfl) (by decide)
theorem isFalse_wrong3 : ¬Law { fns with isFalse := fun W x => decide (x = W.false_ ∨ x = W.none) } := fun q => absurd ((q.isFalse W0 W0.none).1 (by decide)) (by decide)
theorem dir_wrong1 : ¬Law { fns with dir := fun W v => match v with | none => fail "TypeError" "dir expected 1 argument, got 0" | some v => dirObject_ W v } := fun q => no (fun y => (law.dir (E := X) W0 s0 y).1) (fun y => (q.dir (E := X) W0 s0 y).1) (by decide +kernel)
theorem dir_wrong2 : ¬Law { fns with dir := fun W _ => dirLocals_ W } := fun q => no (fun y => (law.dir (E := X) W0 s0 y).2 (.o 0)) (fun y => (q.dir (E := X) W0 s0 y).2 (.o 0)) (by decide +kernel)
theorem dir_wrong3 : ¬Law { fns with dir := fun W v => match v with | none => dirLocals_ W | some v => op (W.seqList v) } := fun q => no (fun y => (law.dir (E := X) W0 s0 y).2 (.o 0)) (fun y => (q.dir (E := X) W0 s0 y).2 (.o 0)) (by decide +kernel)

/-- A new instance of the class of o0 that the garbage collector tracks, a str, and an int, with one reference each -/
def s4 : St where
  refs := [(.f 0 0, 1), (.s [97], 1), (.i 5, 1)]
  gcs := [.f 0 0]
theorem setImmortal_wrong1 : ¬Law { fns with setImmortal := fun W x => step (W.setRefcnt x 3221225472) >>= fun _ => return true } := fun q => no (fun y => law.setImmortal (E := X) W0 (.o 0) s4 y) (fun y => q.setImmortal (E := X) W0 (.o 0) s4 y) (by decide +kernel)
theorem setImmortal_wrong2 : ¬Law { fns with setImmortal := fun W x => withS fun s => if W.refcnt x s ≠ 1 then return false else step (W.setRefcnt x 3221225472) >>= fun _ => return true } := fun q => no (fun y => law.setImmortal (E := X) W0 (.s [97]) s4 y) (fun y => q.setImmortal (E := X) W0 (.s [97]) s4 y) (by decide +kernel)
theorem setImmortal_wrong3 : ¬Law { fns with setImmortal := fun W x => withS fun s => if W.refcnt x s ≠ 1 ∨ W.isStr x s = true then return false else step (W.setRefcnt x 3221225472) >>= fun _ => return true } := fun q => no (fun y => law.setImmortal (E := X) W0 (.f 0 0) s4 y) (fun y => q.setImmortal (E := X) W0 (.f 0 0) s4 y) (by decide +kernel)
theorem setImmortal_wrong4 : ¬Law { fns with setImmortal := fun W x => withS fun s => if W.refcnt x s ≠ 1 ∨ W.isStr x s = true then return false else return true } := fun q => no (fun y => law.setImmortal (E := X) W0 (.i 5) s4 y) (fun y => q.setImmortal (E := X) W0 (.i 5) s4 y) (by decide +kernel)
theorem setImmortal_wrong5 : ¬Law { fns with setImmortal := fun W x => setImmortal_ W x >>= fun b => return !b } := fun q => no (fun y => law.setImmortal (E := X) W0 (.i 5) s4 y) (fun y => q.setImmortal (E := X) W0 (.i 5) s4 y) (by decide +kernel)

end PyLean.CoreLibs.Osv
