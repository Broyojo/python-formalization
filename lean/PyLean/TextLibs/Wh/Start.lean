import PyLean.TextLibs.Wh.WrongSite

/-! Lib/site.py, CPython 3.15.2: the paths, the .pth and .start files, readline, the virtual environment, main() and the command line, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

macro "stp" : tactic => `(tactic| (
  try simp only [bind_run, ite_run, pure_run, raise_run, call_run, newM_run, tryE_run, set_run, then_then, then_ite, then_ok, then_error, then_else]
  repeat' first
    | with_reducible exact Iff.rfl
    | with_reducible exact ask_end
    | with_reducible exact meth_last
    | with_reducible refine if_iff ?_ ?_
    | with_reducible refine methK_iff' fun _ _ => ?_
    | with_reducible refine meth_iff fun _ _ => ?_
    | with_reducible refine readP_iff fun _ _ => ?_
    | with_reducible refine called_iff fun _ _ => ?_
    | with_reducible refine on_iff fun _ _ => ?_
    | with_reducible refine put_iff fun _ _ => ?_
    | with_reducible refine truth_iff fun _ _ => ?_
    | with_reducible refine compared_iff' fun _ _ => ?_
    | with_reducible refine notSame_iff fun _ _ => ?_
    | with_reducible refine in_iff fun _ _ => ?_
    | with_reducible refine iter_iff fun _ _ => ?_
    | with_reducible refine unpackTwo_iff fun _ _ _ => ?_
    | with_reducible refine fmtA_iff fun _ _ => ?_
    | with_reducible refine repW_iff fun _ _ => ?_
    | with_reducible refine strip_iff fun _ _ => ?_
    | with_reducible refine textAttr_iff fun _ _ => ?_
    | with_reducible refine global_iff fun _ => ?_
    | with_reducible refine plusAt_iff fun _ _ => ?_
    | with_reducible refine Hs.hashed_iff ?_
    | with_reducible refine or_iff (fun _ _ => ?_) fun _ _ => ?_))

/-! ### Small parts -/
/-- `v.<n>(x)` as a truth, where n is startswith or endswith and x a text or a tuple of texts: ok says it of a text; bytes refuse x with e. -/
def edgeM (n : String) (ok : T → Bool) (x : V) (e : String) (v : V) : M Bool := if (rawIn v).isSome = true then raise (typeX (cs e)) else textOr v (fun t => return ok t) (do truthM (← meth v n [x]))
def Edge {β : Type} (n : String) (Ok : T → Prop) (x : V) (e : String) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((rawIn v).isSome = true → y = (.error (typeX (cs e)), s)) ∧
  (¬(rawIn v).isSome = true → TextOr v (fun t => (Ok t → K true s) ∧ (¬Ok t → K false s)) (Meth v n [x] w s y fun r s => Truth r w s y K))
theorem edge_iff {β : Type} {n Ok ok x e v w s} {y : R β} {K} {k : Bool → S → R β} (g : ∀ t, Ok t ↔ ok t = true) (h : ∀ b s, K b s ↔ y = k b s) : Edge n Ok x e v w s y K ↔ y = Then (edgeM n ok x e v w s) k := by
  unfold Edge edgeM; rw [ite_run, then_ite]; refine if_iff Iff.rfl (textOr_then (fun t => ?_) (by rw [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff h))
  rw [g t]; cases q : ok t
  · exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun r => (by cases r), fun _ => (h _ _).2 l⟩⟩
  · exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun r => absurd rfl r⟩⟩
abbrev notBytes (n : String) : String := n ++ " first arg must be bytes or a tuple of bytes, not str"
/-- `v.startswith(p)` and `v.endswith(p)` for a text p -/
def begins (p : String) (v : V) : M Bool := edgeM "startswith" (fun t => decide (cs p <+: t)) (st p) (notBytes "startswith") v
def endsIn (p : String) (v : V) : M Bool := edgeM "endswith" (fun t => decide (cs p <:+ t)) (st p) (notBytes "endswith") v
def Begins {β : Type} (p : String) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Edge "startswith" (fun t => cs p <+: t) (.str (cs p)) "startswith first arg must be bytes or a tuple of bytes, not str" v w s y K
def EndsIn {β : Type} (p : String) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Edge "endswith" (fun t => cs p <:+ t) (.str (cs p)) "endswith first arg must be bytes or a tuple of bytes, not str" v w s y K
theorem begins_iff {β : Type} {p v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Begins p v w s y K ↔ y = Then (begins p v w s) k := edge_iff (fun _ => (decide_eq_true_iff).symm) h
theorem endsIn_iff {β : Type} {p v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EndsIn p v w s y K ↔ y = Then (endsIn p v w s) k := edge_iff (fun _ => (decide_eq_true_iff).symm) h
/-- `v in {l}` for a constant set of texts: a set as v is looked for as a frozenset. -/
def among (k : Kinds) (l : List T) (v : V) : M Bool := match noInSet k v with | some e => raise e | none => return l.any fun t => asText k v == .str t
def Among {β : Type} (k : Kinds) (l : List T) (v : V) (s : S) (y : R β) (K : Bool → Prop) : Prop := (∀ e, ¬bytesKind (k.see v) = some (cs "set") → noSetX k v = some e → y = (.error e, s)) ∧ (bytesKind (k.see v) = some (cs "set") ∨ noSetX k v = none →
  ((∃ t ∈ l, asText k v = .str t) → K true) ∧ (¬(∃ t ∈ l, asText k v = .str t) → K false))
theorem among_iff {β : Type} {q l v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b, K b ↔ y = k b s) : Among q l v s y K ↔ y = Then (among q l v w s) k := by
  unfold Among among; rw [noIn_two]; cases noInSet q v with
  | some e => exact Iff.rfl
  | none =>
    dsimp only
    have e : (∃ t ∈ l, asText q v = .str t) ↔ (l.any fun t => asText q v == .str t) = true := by simp only [List.any_eq_true, beq_iff_eq]
    rw [e]; cases l.any fun t => asText q v == .str t
    · exact ⟨fun g => (h _).1 (g.2 (by decide)), fun g => ⟨fun r => (by cases r), fun _ => (h _).2 g⟩⟩
    · exact ⟨fun g => (h _).1 (g.1 rfl), fun g => ⟨fun _ => (h _).2 g, fun r => absurd rfl r⟩⟩
/-- `d, c = makepath(*args)` -/
def dirOf (args : List V) : M (V × V) := do unpackTwo (← call "makepath" args)
def DirOf {β : Type} (args : List V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := On (w.ask "makepath" args s) y fun p s => UnpackTwo p w s y K
theorem dirOf_iff {β : Type} {a w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : DirOf a w s y K ↔ y = Then (dirOf a w s) k := by unfold DirOf dirOf; rw [bind_run, then_then]; exact on_iff fun _ _ => unpackTwo_iff h

/-! ### abs_paths, removeduppaths, _init_pathinfo (:106-154) -/
/-- The module of the loader of m, or None -/
def loaderOf (m : V) : M V := tryX (do readP (← readP m "__loader__") "__module__") ["AttributeError"] fun _ => tryX (do readP (← readP (← readP m "__spec__") "loader") "__module__") ["AttributeError"] fun _ => return .none
def LoaderOf {β : Type} (m : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Attempt (fun x => ReadP m "__loader__" w s x fun l s => ReadP l "__module__" w s x fun v s => x = (.ok v, s)) ["AttributeError"] y
  (fun _ s => Attempt (fun x => ReadP m "__spec__" w s x fun p s => ReadP p "loader" w s x fun l s => ReadP l "__module__" w s x fun v s => x = (.ok v, s)) ["AttributeError"] y (fun _ s => K .none s) K) K
theorem loaderOf_iff {β : Type} {m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LoaderOf m w s y K ↔ y = Then (loaderOf m w s) k := by
  unfold LoaderOf loaderOf; rw [try_run, then_else]
  refine attempt_iff (fun _ => by rw [bind_run]; exact readP_iff fun _ _ => Fi.readP_last) (fun _ s => ?_) h
  rw [try_run, then_else]; exact attempt_iff (fun _ => by simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => Fi.readP_last) (fun _ _ => h _ _) h
def frozenNames : List T := [cs "_frozen_importlib", cs "_frozen_importlib_external"]
def absOne (k : Kinds) (m : V) : M Unit := do
  if (← among k frozenNames (← loaderOf m)) = true then tryX (do let _ ← setV m "__file__" (← call "os.path.abspath" [← readP m "__file__"]); return ()) ["AttributeError", "OSError", "TypeError"] fun _ => return () else return ()
def AbsOne {β : Type} (k : Kinds) (w : World) (y : R β) (m : V) (s : S) (K : S → Prop) : Prop := LoaderOf m w s y fun l s => Among k [cs "_frozen_importlib", cs "_frozen_importlib_external"] l s y fun b =>
  (b = true → Attempt (fun x => ReadP m "__file__" w s x fun f s => On (w.ask "os.path.abspath" [f] s) x fun p s => Put m "__file__" p w s x fun s => x = (.ok (), s)) ["AttributeError", "OSError", "TypeError"] y (fun _ s => K s) fun _ s => K s) ∧ (¬b = true → K s)
theorem absOne_iff {β : Type} {q w} {y : R β} (m : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : AbsOne q w y m s K ↔ y = Then (absOne q m w s) k := by
  unfold AbsOne absOne; simp only [bind_run, ite_run, then_then, then_ite, try_run, then_else]
  exact loaderOf_iff fun _ _ => among_iff fun _ => if_iff (attempt_iff (fun _ => readP_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Iff.rfl) (fun _ _ => h _) fun _ _ => h _) (h _)
def absPaths (k : Kinds) : M V := do let v ← meth (← readP sysV "modules") "values"; let l ← iterM (← call "set" [v]); let _ ← Ut.eachM (absOne k) l; return .none
def AbsPathsAt (k : Kinds) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "modules" w s y fun m s => Meth m "values" [] w s y fun v s => On (w.ask "set" [v] s) y fun l s => Iter l w s y fun l s => Ut.Each (AbsOne k w y) l s fun s => y = (.ok .none, s)
theorem absPaths_iff {a w s y} : AbsPathsAt a w s y ↔ y = absPaths a w s := by unfold AbsPathsAt absPaths; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun m s K k h => absOne_iff m s K k h) fun _ => Iff.rfl
/-- A set that the body made, with its members as they came -/
def setOf (l : List V) : V := V.list (cls "set" :: l)
/-- ks is in known_paths, out in L. -/
def dupLoop (k : Kinds) : List V → List V → List V → M (List V × List V)
  | [], ks, out => return (ks, out)
  | v :: l, ks, out => do let (d, c) ← dirOf [v]; Hs.hashed k c; if ks.any (sameKey k c) = true then dupLoop k l ks out else dupLoop k l (ks ++ [c]) (out ++ [d])
def DupLoop (k : Kinds) (w : World) (y : R V) (K : List V → List V → S → Prop) : List V → List V → List V → S → Prop
  | [], ks, out, s => K ks out s
  | v :: l, ks, out, s => DirOf [v] w s y fun d c s => Hs.Hashed k c s y ((ks.any (sameKey k c) = true → DupLoop k w y K l ks out s) ∧ (¬ks.any (sameKey k c) = true → DupLoop k w y K l (ks ++ [c]) (out ++ [d]) s))
theorem dupLoop_iff {q w} {y : R V} {K} {k : List V × List V → S → R V} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : ∀ {l ks out s}, DupLoop q w y K l ks out s ↔ y = Then (dupLoop q l ks out w s) k
  | [], _, _, _ => h _ _ _
  | _ :: _, _, _, _ => by unfold DupLoop dupLoop; simp only [bind_run, ite_run, then_then, then_ite]; exact dirOf_iff fun _ _ _ => Hs.hashed_iff (if_iff (dupLoop_iff h) (dupLoop_iff h))
def removeDups (k : Kinds) : M V := do
  let (ks, out) ← dupLoop k (← iterM (← readP sysV "path")) [] []; let p ← readP sysV "path"
  if plain p = true then raise (noPutX p) else do let _ ← call "[]=" [p, cls "slice(None, None, None)", ← newM 0 (V.list out)]; newM 0 (setOf ks)
def RemoveDupsAt (k : Kinds) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "path" w s y fun p s => Iter p w s y fun l s => DupLoop k w y (fun ks out s => ReadP (.meth (cs "sys")) "path" w s y fun p s =>
  (plain p = true → y = (.error (typeX (cs "'" ++ (typeName p ++ cs "' object does not support item assignment"))), s)) ∧
  (¬plain p = true → On (w.ask "[]=" [p, .meth (cs "slice(None, None, None)"), newV s 0 (V.list out)] s) y fun _ s => y = (.ok (newV s 0 (V.list (.meth (cs "set") :: ks))), s))) l [] [] s
theorem removeDups_iff {a w s y} : RemoveDupsAt a w s y ↔ y = removeDups a w s := by unfold RemoveDupsAt removeDups; simp only [bind_run, ite_run, newM_run, then_ok]; exact readP_iff fun _ _ => iter_iff fun _ _ => dupLoop_iff fun _ _ _ => readP_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)
def infoOne (k : Kinds) (v : V) (ks : List V) : M (List V) := tryX (do
  if (← truthM (← call "os.path.exists" [v])) = true then do let (_, c) ← dirOf [v]; Hs.hashed k c; if ks.any (sameKey k c) = true then return ks else return ks ++ [c] else return ks) ["TypeError"] fun _ => return ks
def infoLoop (k : Kinds) : List V → List V → M V | [], ks => newM 0 (setOf ks) | v :: l, ks => do infoLoop k l (← infoOne k v ks)
def InfoLoop (k : Kinds) (w : World) (y : R V) : List V → List V → S → Prop
  | [], ks, s => y = (.ok (newV s 0 (V.list (.meth (cs "set") :: ks))), s)
  | v :: l, ks, s => Attempt (fun x => On (w.ask "os.path.exists" [v] s) x fun b s => Truth b w s x fun b s => (b = true → DirOf [v] w s x fun _ c s => Hs.Hashed k c s x ((ks.any (sameKey k c) = true → x = (.ok ks, s)) ∧ (¬ks.any (sameKey k c) = true → x = (.ok (ks ++ [c]), s)))) ∧ (¬b = true → x = (.ok ks, s)))
      ["TypeError"] y (fun _ s => InfoLoop k w y l ks s) fun ks s => InfoLoop k w y l ks s
theorem infoLoop_iff {q w} {y : R V} : ∀ {l ks s}, InfoLoop q w y l ks s ↔ y = infoLoop q l ks w s
  | [], _, _ => Iff.rfl
  | _ :: _, _, _ => by
    unfold InfoLoop infoLoop infoOne; rw [bind_run, try_run, then_else]
    refine attempt_iff (fun _ => ?_) (fun _ _ => infoLoop_iff) fun _ _ => infoLoop_iff
    simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (dirOf_iff fun _ _ _ => Hs.hashed_iff (if_iff Iff.rfl Iff.rfl)) Iff.rfl
def initInfo (k : Kinds) : M V := do infoLoop k (← iterM (← readP sysV "path")) []
def InitInfoAt (k : Kinds) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "path" w s y fun p s => Iter p w s y fun l s => InfoLoop k w y l [] s
theorem initInfo_iff {a w s y} : InitInfoAt a w s y ↔ y = initInfo a w s := by unfold InitInfoAt initInfo; simp only [bind_run]; exact readP_iff fun _ _ => iter_iff fun _ _ => infoLoop_iff

/-! ### _read_pthstart_file (:180-228) -/
/-- `_trace(t)` and `_trace(t, e)` -/
def told (t : T) (e : List V := []) : M V := call "_trace" (.str t :: e)
/-- `v & n` as a truth, where n is a power of two -/
def andBit (v : V) (n : Nat) : M Bool := if isObj v = true then do truthM (← call "&" [v, .int n]) else match numOf v with | some i => return decide (i / n % 2 = 1) | none => raise (typeX (cs "unsupported operand type(s) for &: '" ++ (kindName v ++ cs "' and 'int'")))
def AndBit {β : Type} (v : V) (n : Nat) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → On (w.ask "&" [v, .int n] s) y fun b s => Truth b w s y K) ∧ (¬isObj v = true →
  (∀ i, numOf v = some i → (i / n % 2 = 1 → K true s) ∧ (¬i / n % 2 = 1 → K false s)) ∧ (numOf v = none → y = (.error (typeX (cs "unsupported operand type(s) for &: '" ++ (kindName v ++ cs "' and 'int'"))), s)))
theorem andBit_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AndBit v n w s y K ↔ y = Then (andBit v n w s) k := by
  unfold AndBit andBit; rw [ite_run, then_ite, bind_run, then_then, opt_two]; refine if_iff (on_iff fun _ _ => truth_iff h) ?_
  cases numOf v with | none => exact Iff.rfl | some i => exact dec_iff h
/-- stat.UF_HIDDEN is 32768, stat.FILE_ATTRIBUTE_HIDDEN is 2 (Lib/stat.py). -/
def hiddenM (v : V) : M Bool := do if (← andBit (← Ut.getOr v "st_flags" (.int 0)) 32768) = true then return true else andBit (← Ut.getOr v "st_file_attributes" (.int 0)) 2
def Hidden {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Ut.GetOr v "st_flags" (.int 0) w s y fun f s => AndBit f 32768 w s y fun b s => (b = true → K true s) ∧ (¬b = true → Ut.GetOr v "st_file_attributes" (.int 0) w s y fun f s => AndBit f 2 w s y K)
theorem hidden_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Hidden v w s y K ↔ y = Then (hiddenM v w s) k := by
  unfold Hidden hiddenM; simp only [bind_run, ite_run, then_then, then_ite]; exact Ut.getOr_iff fun _ _ => andBit_iff fun _ _ => if_iff (h _ _) (Ut.getOr_iff fun _ _ => andBit_iff h)
/-- `with f as g: raw = g.read()`: what the file gives for the exception at its end is not looked at. -/
def readAll (f : V) : M V := do let g ← call "with" [f]; afterM (meth g "read") f
  where afterM (m : M V) (f : V) : M V := fun w s => match m w s with | (.ok v, s) => Then (w.ask "with end" [f, .none] s) fun _ s => (.ok v, s) | (.error e, s) => Then (w.ask "with end" [f, excObj e] s) fun _ s => (.error e, s)
def ReadAll (f : V) (w : World) (s : S) (x : R V) : Prop := On (w.ask "with" [f] s) x fun g s => ∀ r, (Meth g "read" [] w s r fun v s => r = (.ok v, s)) →
  (∀ v s, r = (.ok v, s) → On (w.ask "with end" [f, .none] s) x fun _ s => x = (.ok v, s)) ∧ ∀ e s, r = (.error e, s) → On (w.ask "with end" [f, excObj e] s) x fun _ s => x = (.error e, s)
theorem readAll_iff {f w s x} : ReadAll f w s x ↔ x = readAll f w s := by
  unfold ReadAll readAll; rw [bind_run]; refine on_iff fun g s => ?_; rw [one_iff fun _ => meth_last]; unfold readAll.afterM
  rcases meth g "read" [] w s with ⟨e | v, s⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l), fun _ _ q => by cases q⟩⟩
/-- `raw.decode("utf-8-sig")`, or `raw.decode(locale.getencoding())`: what the codec makes of bytes is an answer of the outside. -/
def decodeV (raw : V) (own : Bool) : M V := do
  let f ← (if (rawIn raw).isSome = true then return cls "bytes.decode" else readP raw "decode"); let n ← (if own = true then call "locale.getencoding" else return st "utf-8-sig")
  if (rawIn raw).isSome = true then call "bytes.decode" [raw, n] else callV f [n]
def DecodeAt (raw : V) (own : Bool) (w : World) (s : S) (x : R V) : Prop :=
  let Enc : S → (V → S → Prop) → Prop := fun s K => (own = true → On (w.ask "locale.getencoding" [] s) x K) ∧ (¬own = true → K (.str (cs "utf-8-sig")) s)
  ((rawIn raw).isSome = true → Enc s fun n s => On (w.ask "bytes.decode" [raw, n] s) x fun v s => x = (.ok v, s)) ∧ (¬(rawIn raw).isSome = true → ReadP raw "decode" w s x fun f s => Enc s fun n s => Called f [n] [] w s x fun v s => x = (.ok v, s))
theorem decode_iff {raw own w s x} : DecodeAt raw own w s x ↔ x = decodeV raw own w s := by
  unfold DecodeAt decodeV; by_cases h : (rawIn raw).isSome = true
  · simp only [h, if_true, true_implies, not_true_eq_false, false_implies, and_true, bind_run, ite_run, then_ite, pure_run, then_ok]; exact if_iff (on_iff fun _ _ => call_end) call_end
  · simp only [h, if_false, false_implies, not_false_eq_true, true_implies, true_and, bind_run, ite_run, then_ite, pure_run, then_ok, Bool.false_eq_true]; exact readP_iff fun _ _ => if_iff (on_iff fun _ _ => called_end) called_end
/-- `return content.splitlines(), filename`, with a new list for a text -/
def linesOf (c file : V) : M V := do let l ← textOr c (fun t => newM 0 (V.list ((StrSearch.strSplitlines t false).map .str))) (meth c "splitlines"); return V.list [l, file]
def LinesOf (c file : V) (w : World) (s : S) (y : R V) : Prop := TextOr c (fun t => y = (.ok (V.list [newV s 0 (V.list ((StrSearch.strSplitlines t false).map .str)), file]), s)) (Meth c "splitlines" [] w s y fun l s => y = (.ok (V.list [l, file]), s))
theorem linesOf_iff {c f w s y} : LinesOf c f w s y ↔ y = linesOf c f w s := by unfold LinesOf linesOf; rw [bind_run]; exact textOr_then (fun _ => Iff.rfl) (meth_iff fun _ _ => Iff.rfl)
def noLines (file : V) : V := V.list [.none, file]
/-- What is done with the bytes: a is the file and the suffix. -/
def decoded (a : V × V) (raw : V) : M V := do
  match ← tryE (decodeV raw false) ["UnicodeDecodeError"] with
  | .inr c => linesOf c a.1
  | .inl _ => do
    let r ← repA a.1; let _ ← told (cs "Cannot read " ++ (r ++ cs " as UTF-8.")); let _ ← call "_warn_future_us" [st ".pth files decoded to locale encoding as a fallback"] [(cs "remove", V.list [.int 3, .int 20])]
    if (← truthM (← eqM a.2 (st ".pth"))) = true then do let c ← decodeV raw true; let r ← repA (← call "locale.getencoding"); let _ ← told (cs "Using fallback encoding " ++ r); linesOf c a.1 else return noLines a.1
def DecodedAt (a : V × V) (raw : V) (w : World) (s : S) (y : R V) : Prop := Attempt (DecodeAt raw false w s) ["UnicodeDecodeError"] y (fun _ s => RepW w y .whole a.1 s fun r s => On (w.ask "_trace" [.str (cs "Cannot read " ++ (r ++ cs " as UTF-8."))] s) y fun _ s =>
  On (w.ask "_warn_future_us" [.str (cs ".pth files decoded to locale encoding as a fallback")] s [(cs "remove", V.list [.int 3, .int 20])]) y fun _ s => Compared a.2 (.str (cs ".pth")) w s y fun b s => Truth b w s y fun b s =>
  (b = true → ∀ x, DecodeAt raw true w s x → On x y fun c s => On (w.ask "locale.getencoding" [] s) y fun n s => RepW w y .whole n s fun r s => On (w.ask "_trace" [.str (cs "Using fallback encoding " ++ r)] s) y fun _ s => LinesOf c a.1 w s y) ∧ (¬b = true → y = (.ok (V.list [.none, a.1]), s)))
  fun c s => LinesOf c a.1 w s y
theorem decoded_iff {a raw w s y} : DecodedAt a raw w s y ↔ y = decoded a raw w s := by
  unfold DecodedAt decoded; rw [bind_run, tryE_run]; refine attempt_iff (fun _ => decode_iff) (fun _ _ => ?_) fun _ _ => linesOf_iff
  dsimp only; unfold told; simp only [bind_run, ite_run]; refine repW_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff ?_ Iff.rfl
  rw [one_iff fun _ => decode_iff]; exact on_iff fun _ _ => on_iff fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => linesOf_iff
/-- a is sitedir, name and suffix. -/
def readStart (a : V × V × V) : M V := do
  let file ← call "os.path.join" [a.1, a.2.1]; let _ ← told (cs "Reading startup configuration file: " ++ (← fmtA file))
  match ← tryE (call "os.lstat" [file]) ["OSError"] with
  | .inl e => do let _ ← told (cs "Cannot stat " ++ (← repA file)) [excObj e]; return noLines file
  | .inr v => do
    if (← hiddenM v) = true then do let x ← fmtA a.2.2; let r ← repA file; let _ ← told (cs "Skipping hidden " ++ (x ++ (cs " file: " ++ r))); return noLines file
    else do
      let x ← fmtA a.2.2; let r ← repA file; let _ ← told (cs "Processing " ++ (x ++ (cs " file: " ++ r)))
      match ← tryE (do readAll (← call "io.open_code" [file])) ["OSError"] with
      | .inl e => do let _ ← told (cs "Cannot read " ++ (← repA file)) [excObj e]; return noLines file
      | .inr raw => decoded (file, a.2.2) raw
def ReadStartAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.join" [a.1, a.2.1] s) y fun file s => FmtA file w s y fun t s => On (w.ask "_trace" [.str (cs "Reading startup configuration file: " ++ t)] s) y fun _ s =>
  Or (w.ask "os.lstat" [file] s) ["OSError"] y (fun e s => RepW w y .whole file s fun r s => On (w.ask "_trace" [.str (cs "Cannot stat " ++ r), excObj e] s) y fun _ s => y = (.ok (V.list [.none, file]), s)) fun v s => Hidden v w s y fun b s =>
    (b = true → FmtA a.2.2 w s y fun x s => RepW w y .whole file s fun r s => On (w.ask "_trace" [.str (cs "Skipping hidden " ++ (x ++ (cs " file: " ++ r)))] s) y fun _ s => y = (.ok (V.list [.none, file]), s)) ∧
    (¬b = true → FmtA a.2.2 w s y fun x s => RepW w y .whole file s fun r s => On (w.ask "_trace" [.str (cs "Processing " ++ (x ++ (cs " file: " ++ r)))] s) y fun _ s =>
      Attempt (fun x => On (w.ask "io.open_code" [file] s) x fun f s => ReadAll f w s x) ["OSError"] y (fun e s => RepW w y .whole file s fun r s => On (w.ask "_trace" [.str (cs "Cannot read " ++ r), excObj e] s) y fun _ s => y = (.ok (V.list [.none, file]), s)) fun raw s => DecodedAt (file, a.2.2) raw w s y)
theorem readStart_iff {a w s y} : ReadStartAt a w s y ↔ y = readStart a w s := by
  unfold ReadStartAt readStart told noLines; simp only [bind_run, ite_run, tryE_run]
  refine on_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => or_iff (fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => hidden_iff fun _ _ => if_iff (fmtA_iff fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fmtA_iff fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => ?_)
  exact attempt_iff (fun _ => on_iff fun _ _ => readAll_iff) (fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => decoded_iff

/-! ### StartupState: _addsitedir, _record_sitedir (:331-389) -/
/-- The members for which f says true -/
def keepM (f : V → M Bool) : List V → M (List V) | [] => return [] | v :: l => do if (← f v) = true then do let r ← keepM f l; return v :: r else keepM f l
def Keep (P : V → S → (Bool → S → Prop) → Prop) : List V → S → (List V → S → Prop) → Prop | [], s, K => K [] s | v :: l, s, K => P v s fun b s => (b = true → Keep P l s fun r s => K (v :: r) s) ∧ (¬b = true → Keep P l s K)
theorem keep_iff {β : Type} {f : V → M Bool} {P} {w} {y : R β} (hP : ∀ v s K (k : Bool → S → R β), (∀ b s, K b s ↔ y = k b s) → (P v s K ↔ y = Then (f v w s) k)) :
    ∀ {l s K} {k : List V → S → R β}, (∀ r s, K r s ↔ y = k r s) → (Keep P l s K ↔ y = Then (keepM f l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold Keep keepM; simp only [bind_run, ite_run, then_then, then_ite]; exact hP _ _ _ _ fun _ _ => if_iff (keep_iff hP fun _ _ => h _ _) (keep_iff hP h)
/-- `name.endswith(x) and not name.startswith(".")` -/
def wanted (x : String) (v : V) : M Bool := do if (← endsIn x v) = true then return !(← begins "." v) else return false
def Wanted {β : Type} (x : String) (w : World) (y : R β) (v : V) (s : S) (K : Bool → S → Prop) : Prop := EndsIn x v w s y fun b s => (b = true → Begins "." v w s y fun b s => K (!b) s) ∧ (¬b = true → K false s)
theorem wanted_iff {β : Type} {x w} {y : R β} (v s) (K : Bool → S → Prop) (k : Bool → S → R β) (h : ∀ b s, K b s ↔ y = k b s) : Wanted x w y v s K ↔ y = Then (wanted x v w s) k := by unfold Wanted wanted; simp only [bind_run, ite_run, then_then, then_ite]; exact endsIn_iff fun _ _ => if_iff (begins_iff fun _ _ => h _ _) (h _ _)
/-- `for name in sorted(name for name in names if ...): self.n(sitedir, name)`: iter(names) is outside of the generator, so that only a StopIteration of the tests becomes a RuntimeError. -/
def readKind (o dir names : V) (x n : String) : M Unit := do
  let l ← iterM names; let l ← noStopM (keepM (wanted x) l); let l ← iterM (← call "sorted" [V.list l]); Ut.eachM (fun v => do let _ ← meth o n [dir, v]; return ()) l
def ReadKind {β : Type} (o dir names : V) (x n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Iter names w s y fun l s => ∀ r, (Keep (Wanted x w r) l s fun l s => r = (.ok l, s)) → ∀ z, NoStop r z → On z y fun l s =>
  On (w.ask "sorted" [V.list l] s) y fun l s => Iter l w s y fun l s => Ut.Each (fun v s K => Meth o n [dir, v] w s y fun _ s => K s) l s K
theorem readKind_iff {β : Type} {o d a x n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ReadKind o d a x n w s y K ↔ y = Then (readKind o d a x n w s) k := by
  unfold ReadKind readKind; rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  rw [one_iff (c := (keepM (wanted x) l : M (List V)) w s) fun r => ?_, one_iff fun _ => noStop_iff]
  · simp only [bind_run, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun _ _ _ _ h => by rw [bind_run, then_then]; exact meth_iff fun _ _ => h _) h
  · exact (keep_iff (fun v s K k h => wanted_iff v s K k h) fun _ _ => Iff.rfl).trans (by rw [then_pure])
/-- a is self, sitedir and process_known_sitedirs. -/
def addDir (a : V × V × V) : M V := do
  let r ← methK a.1 "_record_sitedir" [a.2.1] [(cs "process_known_sitedirs", a.2.2)]
  if r = .none then return .none else do
    match ← tryE (call "os.listdir" [r]) ["OSError"] with | .inl _ => return .none | .inr l => do readKind a.1 r l ".pth" "_read_pth_file"; readKind a.1 r l ".start" "_read_start_file"; return .none
def AddDirAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Ut.MethK a.1 "_record_sitedir" [a.2.1] [(cs "process_known_sitedirs", a.2.2)] w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none →
  Or (w.ask "os.listdir" [r] s) ["OSError"] y (fun _ s => y = (.ok .none, s)) fun l s => ReadKind a.1 r l ".pth" "_read_pth_file" w s y fun s => ReadKind a.1 r l ".start" "_read_start_file" w s y fun s => y = (.ok .none, s))
theorem addDir_iff {a w s y} : AddDirAt a w s y ↔ y = addDir a w s := by unfold AddDirAt addDir; simp only [bind_run, ite_run, tryE_run]; exact methK_iff' fun _ _ => if_iff Iff.rfl (or_iff (fun _ _ => Iff.rfl) fun _ _ => readKind_iff fun _ => readKind_iff fun _ => Iff.rfl)
/-- a is self, sitedir and process_known_sitedirs, which may be left out. -/
def recordDir (a : V × V × Option V) : M V := do
  let (d, c) ← dirOf [a.2.1]
  if (← inM c (← readP a.1 "_processed_sitedirs")) = true then return .none else do
    let go : M V := do
      let _ ← meth (← readP a.1 "_processed_sitedirs") "add" [c]
      if (← inM c (← readP a.1 "_known_paths")) = true then return d else do let _ ← meth (← readP a.1 "_known_paths") "add" [c]; let _ ← meth (← readP a.1 "_path_entries") "append" [V.list [.none, d]]; return d
    if (← truthM (dflt a.2.2 (.bool true))) = true then go else do if (← inM c (← readP a.1 "_known_paths")) = true then return .none else go
def RecordDirAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2.2 (.bool true) p → DirOf [a.2.1] w s y fun d c s => ReadP a.1 "_processed_sitedirs" w s y fun q s => InAt c q w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
  let Go : S → Prop := fun s => ReadP a.1 "_processed_sitedirs" w s y fun q s => Meth q "add" [c] w s y fun _ s => ReadP a.1 "_known_paths" w s y fun q s => InAt c q w s y fun b s => (b = true → y = (.ok d, s)) ∧
    (¬b = true → ReadP a.1 "_known_paths" w s y fun q s => Meth q "add" [c] w s y fun _ s => ReadP a.1 "_path_entries" w s y fun q s => Meth q "append" [V.list [.none, d]] w s y fun _ s => y = (.ok d, s))
  Truth p w s y fun b s => (b = true → Go s) ∧ (¬b = true → ReadP a.1 "_known_paths" w s y fun q s => InAt c q w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → Go s)))
theorem recordDir_iff {a w s y} : RecordDirAt a w s y ↔ y = recordDir a w s := by
  unfold RecordDirAt recordDir; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; refine dirOf_iff fun _ _ _ => ?_; stp
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
