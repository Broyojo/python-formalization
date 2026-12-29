import PyLean.TextLibs.EtC.ExpatLaw
import PyLean.TextLibs.EtC.BuildWrong

/-! Wrong functions that do not have the laws of `ExpatLaw.lean`, in a small world -/

namespace PyLean.TextLibs.EtC
open PyLean

/-- `BW` with the calls of the handlers. The builder is 80. The name `a` has the str 45 already. Bytes with 255 cannot be decoded. The dict has the value 46 for the first name that is asked for, or nothing if 6 is in the log. -/
def XW : XIO W := { BW with
  dictGet := fun d k s => (.ok (if 6 ∈ s.w then none else some 46), { s with w := s.w ++ [code 83 [d, k]] })
  dictSet := fun d k v => say (code 84 [d, k, v]) ()
  newDict := fresh 85
  warn := fun c t n => say (code 86 [c.length, t.length, n]) ()
  isBuilder := (· == 80)
  names := fun _ => [([97], 45)]
  setNames := fun l w => w ++ [match l with | (n, v) :: _ => code 87 (v :: n) | [] => 87]
  decode := fun l => if 255 ∈ l then err (.user 255) else fresh (code 88 l)
  shown := fun l => String.ofList (l.map Char.ofNat)
  errorString := fun n => if n = 11 then "e" else "?"
  newInt := fun n => fresh (code 89 [n.toNat])
  newError := fun t => fresh (code 78 (t.toList.map Char.toNat))
  hasDoctype := fun s => (.ok (6 ∈ s.w), s)
  position := fun _ => (1, 7) }
/-- A target with all methods, one that raises (93), and one without methods -/
def pT (g : Option Obj) : Parser := ⟨1, 5, g, g, g, g, g, g, g, g⟩
def pB : Parser := { pT none with target := 80 }
def obH (z : Option Exc × S W) : Option Exc × Except Exc Unit × List (Option Elem) × Builder × Nat × W := (z.1, obB (α := Unit) (.ok (), z.2))
/-- The entry of a name that is not in the dict; the parser has `doctype` -/
def s6 : S W := { sB b0 with w := [6] }
macro "nh " h:term : term => `(absurd (congrArg obH $h) (by decide +kernel))

/-- A call whose answer is dropped -/
def call_ {α : Type} (m : M W α) : M W Unit := m >>= fun _ => pure ()

abbrev Xu := XIO W → List Nat → M W Obj
/-- Without the `{` -/
def wXu1 : Xu := fun E n => do
  match (← now fun s => E.names s.w).lookup n with
  | some v => return v
  | none => do let v ← E.decode n; modify fun s => { s with w := E.setNames ((n, v) :: E.names s.w) s.w }; return v
/-- A new str each time -/
def wXu2 : Xu := fun E n => E.decode (if n.contains 125 = true then 123 :: n else n)
/-- Kept under the name with the `{` -/
def wXu3 : Xu := fun E n => universal E (if n.contains 125 = true then 123 :: n else n)
/-- `{}` before a name without a uri -/
def wXu4 : Xu := fun E n => do
  match (← now fun s => E.names s.w).lookup n with
  | some v => return v
  | none => do let v ← E.decode (if n.contains 125 = true then 123 :: n else 123 :: 125 :: n); modify fun s => { s with w := E.setNames ((n, v) :: E.names s.w) s.w }; return v
theorem wXu1_no : ¬UniversalLaw wXu1 := fun h => nb (snd (h XW [117, 125, 98] (sB b0)) rfl [123, 117, 125, 98] (fun _ => rfl) (fun h => absurd (by decide) h))
theorem wXu2_no : ¬UniversalLaw wXu2 := fun h => nb (fst (h XW [97] (sB b0)) 45 rfl)
theorem wXu3_no : ¬UniversalLaw wXu3 := fun h => nb (snd (h XW [117, 125, 98] (sB b0)) rfl [123, 117, 125, 98] (fun _ => rfl) (fun h => absurd (by decide) h))
theorem wXu4_no : ¬UniversalLaw wXu4 := fun h => nb (snd (h XW [98] (sB b0)) rfl [98] (fun h => absurd h (by decide)) (fun _ => rfl))

abbrev Xe := XIO W → Nat → Int → Int → Option (List Nat) → M W Unit
/-- The message is dropped. -/
def wXe1 : Xe := fun E c l k _ => setError E c l k none
/-- The place turned round -/
def wXe2 : Xe := fun E c l k m => setError E c k l m
/-- Without the attributes -/
def wXe3 : Xe := fun E c l k m => do let e ← E.newError ((match m with | some m => E.shown m | none => E.errorString c) ++ ": line " ++ toString l ++ ", column " ++ toString k); err (.user e)
/-- `ExpatError`, as pyexpat raises it, has no comma. -/
def wXe4 : Xe := setError ∘ fun E => { E with newError := fun t => E.newError (String.ofList (t.toList.filter (· ≠ ','))) }
theorem setError_at {f : Xe} (h : SetErrorLaw f) (m : Option (List Nat)) (hm : m = none ∨ m = some [120]) : obB (f XW 11 1 7 m (sB b0)) = obB (setError XW 11 1 7 m (sB b0)) := by
  rcases hm with rfl | rfl
  · exact (congrArg obB (h XW 11 1 7 none (sB b0) "e" (fun _ h => nomatch h) (fun _ => rfl))).trans (by decide +kernel)
  · exact (congrArg obB (h XW 11 1 7 (some [120]) (sB b0) "x" (fun _ h => Option.some.inj h ▸ rfl) (fun h => nomatch h))).trans (by decide +kernel)
theorem wXe1_no : ¬SetErrorLaw wXe1 := fun h => nob (setError_at h (some [120]) (.inr rfl))
theorem wXe2_no : ¬SetErrorLaw wXe2 := fun h => nob (setError_at h none (.inl rfl))
theorem wXe3_no : ¬SetErrorLaw wXe3 := fun h => nob (setError_at h none (.inl rfl))
theorem wXe4_no : ¬SetErrorLaw wXe4 := fun h => nob (setError_at h none (.inl rfl))

/-- The exception of the handler is dropped; an exception that is set already is not looked at. -/
def drops (h : H W) : H W := fun p s => match h p s with | (some _, s) => (p, s) | r => r
def forgetsOld (h : H W) : H W := fun _ s => h none s

abbrev X1 := XIO W → Parser → List Nat → H W
/-- The name with its `;` -/
def wXd1 : X1 := fun E p d e s => if d.length < 2 ∨ d.head? ≠ some 38 then (e, s) else defaultHandler E p (d ++ [59]) e s
/-- A name that is not there is ignored. -/
def wXd2 : X1 := fun E p d e s => if d.length < 2 ∨ d.head? ≠ some 38 then (e, s) else handler (do
  let key ← E.decode ((d.drop 1).take (d.length - 2))
  match ← E.dictGet p.entity key, p.data with
  | some v, some g => call_ (E.call g [v])
  | _, _ => pure ()) e s
def wXd3 : X1 := fun E p d => forgetsOld (defaultHandler E p d)
/-- Any text is looked up. -/
def wXd4 : X1 := fun E p d => handler (defaultBody E p d)
/-- The code of a syntax error -/
def wXd5 : X1 := fun E => defaultHandler { E with newInt := fun n => E.newInt (if n = 11 then 2 else n) }
theorem wXd1_no : ¬DefaultLaw wXd1 := fun h => nh (snd (snd (fst (snd (snd (h XW (pT (some 90)) [38, 98, 59]) [98] 59 rfl) (sB b0)) 46 rfl) rfl) 90 rfl)
theorem default_at {f : X1} (h : DefaultLaw f) : obH (f XW (pT none) [38, 98, 59] none s6) = obH (defaultHandler XW (pT none) [38, 98, 59] none s6) :=
  (congrArg obH (snd (snd (snd (h XW (pT none) [38, 98, 59]) [98] 59 rfl) s6) rfl)).trans (by decide +kernel)
theorem wXd2_no : ¬DefaultLaw wXd2 := fun h => nob (default_at h)
theorem wXd3_no : ¬DefaultLaw wXd3 := fun h => nh (fst (snd (h XW (pT (some 90)) [38, 98, 59]) [98] 59 rfl) (.user 1) (sB b0))
theorem wXd4_no : ¬DefaultLaw wXd4 := fun h => nh (fst (h XW (pT (some 90)) [98, 98, 59]) (.inr (by decide)) none (sB b0))
theorem wXd5_no : ¬DefaultLaw wXd5 := fun h => nob (default_at h)

abbrev Xs := XIO W → Parser → List Nat → List (List Nat × List Nat) → H W
/-- Without attributes the builder gets an empty dict. -/
def wXr1 : Xs := fun E p t a => if a = [] then handler (do let t ← universal E t; let d ← E.newDict; let _ ← handleStart E.toBIO p.target t (some d); return ()) else startHandler E p t a
/-- Without attributes the method gets None. -/
def wXr2 : Xs := fun E p t a => if a = [] then handler (do
  let t ← universal E t
  match p.start with
  | some g => call_ (E.call g [t, E.none])
  | none => pure ()) else startHandler E p t a
/-- The names of the attributes stay as expat gives them. -/
def wXr3 : Xs := fun E p t a => handler do
  let t ← universal E t
  let d ← E.newDict
  for (k, v) in a do E.dictSet d (← E.decode k) (← E.decode v)
  match p.start with
  | some g => call_ (E.call g [t, d])
  | none => pure ()
def wXr4 : Xs := fun E p t a => drops (startHandler E p t a)
theorem wXr1_no : ¬StartHandlerLaw wXr1 := fun h => nh (fst (fst (snd (h XW pB [97] []) (sB b0)) rfl) rfl)
theorem wXr2_no : ¬StartHandlerLaw wXr2 := fun h => nh (snd (snd (snd (fst (snd (h XW (pT (some 90)) [97] []) (sB b0)) rfl) rfl) 90 rfl) rfl)
theorem wXr3_no : ¬StartHandlerLaw wXr3 := fun h => nh (fst (snd (snd (snd (snd (h XW (pT (some 90)) [97] [([97], [98])]) (sB b0)) (by decide)) rfl) 90 rfl) 100 rfl)
theorem wXr4_no : ¬StartHandlerLaw wXr4 := fun h => nh (snd (snd (snd (fst (snd (h XW (pT (some 93)) [97] []) (sB b0)) rfl) rfl) 93 rfl) rfl)

/-- Only a TreeBuilder gets data. -/
def wXt1 : X1 := fun E p d => handler do
  let x ← E.decode d
  if E.isBuilder p.target = true then call_ (handleData E.toBIO p.target x)
def wXt2 : X1 := fun E p d => drops (dataHandler E p d)
def wXt3 : X1 := fun E p d => forgetsOld (dataHandler E p d)
/-- The data as a name, which is kept -/
def wXt4 : X1 := fun E => dataHandler { E with decode := universal E }
theorem wXt1_no : ¬DataHandlerLaw wXt1 := fun h => nh (snd (snd (snd (h XW (pT (some 90)) [98]) (sB b0)) rfl) 90 rfl)
theorem wXt2_no : ¬DataHandlerLaw wXt2 := fun h => nh (snd (h XW (pT (some 90)) [255]) (sB b0))
theorem wXt3_no : ¬DataHandlerLaw wXt3 := fun h => nh (fst (h XW (pT (some 90)) [98]) (.user 1) (sB b0))
theorem wXt4_no : ¬DataHandlerLaw wXt4 := fun h => nh (snd (snd (snd (h XW (pT (some 90)) [98]) (sB b0)) rfl) 90 rfl)

/-- The tag is read for a builder too. -/
def wXn1 : X1 := fun E p t => handler do
  let t ← universal E t
  if E.isBuilder p.target = true then call_ (handleEnd E.toBIO p.target t)
  else match p.end_ with
    | some g => call_ (E.call g [t])
    | none => pure ()
/-- The name as expat gives it -/
def wXn2 : X1 := fun E p t => handler do
  if E.isBuilder p.target = true then call_ (handleEnd E.toBIO p.target E.none)
  else match p.end_ with
    | some g => do let t ← E.decode t; call_ (E.call g [t])
    | none => pure ()
def wXn3 : X1 := fun E p t => drops (endHandler E p t)
theorem wXn1_no : ¬EndHandlerLaw wXn1 := fun h => nh (fst (snd (h XW pB [98]) (sB b0)) rfl)
theorem wXn2_no : ¬EndHandlerLaw wXn2 := fun h => nh (snd (snd (snd (h XW (pT (some 90)) [117, 125, 98]) (sB b0)) rfl) 90 rfl)
theorem wXn3_no : ¬EndHandlerLaw wXn3 := fun h => nh (snd (snd (snd (h XW (pT (some 93)) [97]) (sB b0)) rfl) 93 rfl)

abbrev Xo := XIO W → Parser → Option (List Nat) → Option (List Nat) → H W
def wXo1 : Xo := fun E p a b => startNsHandler E p b a
/-- The builder is called without a look at its events. -/
def wXo2 : Xo := fun E p a b => handler do
  let x ← E.decode (a.getD [])
  let y ← E.decode (b.getD [])
  if E.isBuilder p.target = true then call_ (handleStartNs E.toBIO p.target x y)
  else match p.startNs with
    | some g => call_ (E.call g [x, y])
    | none => pure ()
/-- None for a missing prefix -/
def wXo3 : Xo := fun E p a b => handler do
  let x ← match a with
    | some a => E.decode a
    | none => pure E.none
  let y ← E.decode (b.getD [])
  match p.startNs with
  | some g => call_ (E.call g [x, y])
  | none => pure ()
def wXo4 : Xo := fun E p a b => drops (startNsHandler E p a b)
theorem startNs_at {f : Xo} (h : StartNsHandlerLaw f) (g : Obj) (hg : g = 90 ∨ g = 93) : obH (f XW (pT (some g)) none (some [98]) none (sB b0)) = obH (startNsHandler XW (pT (some g)) none (some [98]) none (sB b0)) := by
  rcases hg with rfl | rfl
  · exact (congrArg obH (snd (snd (snd (h XW (pT (some 90)) none (some [98]) [] [98] (fun _ => rfl) (fun _ h => nomatch h) (fun h => nomatch h) (fun _ h => Option.some.inj h)) (sB b0)) rfl) 90 rfl)).trans (by decide +kernel)
  · exact (congrArg obH (snd (snd (snd (h XW (pT (some 93)) none (some [98]) [] [98] (fun _ => rfl) (fun _ h => nomatch h) (fun h => nomatch h) (fun _ h => Option.some.inj h)) (sB b0)) rfl) 93 rfl)).trans (by decide +kernel)
theorem wXo1_no : ¬StartNsHandlerLaw wXo1 := fun h => nob (startNs_at h 90 (.inl rfl))
theorem wXo2_no : ¬StartNsHandlerLaw wXo2 := fun h => nh (fst (fst (snd (h XW pB none none [] [] (fun _ => rfl) (fun _ h => nomatch h) (fun _ => rfl) (fun _ h => nomatch h)) (sB b0)) rfl) (.inl rfl))
theorem wXo3_no : ¬StartNsHandlerLaw wXo3 := fun h => nob (startNs_at h 90 (.inl rfl))
theorem wXo4_no : ¬StartNsHandlerLaw wXo4 := fun h => nob (startNs_at h 93 (.inr rfl))

abbrev Xp := XIO W → Parser → Option (List Nat) → H W
/-- The builder gets the prefix. -/
def wXp1 : Xp := fun E p a => handler do
  let x ← E.decode (a.getD [])
  if E.isBuilder p.target = true then call_ (handleEndNs E.toBIO p.target x)
  else match p.endNs with
    | some g => call_ (E.call g [x])
    | none => pure ()
/-- The method gets None, as the builder does. -/
def wXp2 : Xp := fun E p _ => handler do
  match p.endNs with
  | some g => call_ (E.call g [E.none])
  | none => pure ()
def wXp3 : Xp := fun E p a => drops (endNsHandler E p a)
theorem wXp1_no : ¬EndNsHandlerLaw wXp1 := fun h => nh (fst (fst (snd (h XW pB none [] (fun _ => rfl) (fun _ h => nomatch h)) (sB b0)) rfl) (.inl rfl))
theorem wXp2_no : ¬EndNsHandlerLaw wXp2 := fun h => nh (snd (snd (snd (h XW (pT (some 90)) none [] (fun _ => rfl) (fun _ h => nomatch h)) (sB b0)) rfl) 90 rfl)
theorem wXp3_no : ¬EndNsHandlerLaw wXp3 := fun h => nh (snd (snd (snd (h XW (pT (some 93)) none [] (fun _ => rfl) (fun _ h => nomatch h)) (sB b0)) rfl) 93 rfl)

/-- A builder that neither reports nor inserts comments is not called, as with the pis. -/
def wXc1 : X1 := fun E p t => handler do
  if E.isBuilder p.target = true then do
    let b ← now fun s => s.bld p.target
    let x ← E.decode t
    if (b.eventsAppend.isSome = true ∧ b.commentEvent.isSome = true) ∨ b.insertComments = true then call_ (handleComment E.toBIO p.target x)
  else match p.comment with
    | some g => do let x ← E.decode t; call_ (E.call g [x])
    | none => pure ()
/-- The text is decoded without a method too. -/
def wXc2 : X1 := fun E p t => handler do
  let x ← E.decode t
  if E.isBuilder p.target = true then call_ (handleComment E.toBIO p.target x)
  else match p.comment with
    | some g => call_ (E.call g [x])
    | none => pure ()
def wXc3 : X1 := fun E p t => drops (commentHandler E p t)
theorem comment_atX {f : X1} (h : CommentHandlerLaw f) : f XW pB [98] none (sB (bData 50)) = commentHandler XW pB [98] none (sB (bData 50)) := (fst (snd (h XW pB [98]) (sB (bData 50))) rfl).trans rfl
theorem wXc1_no : ¬CommentHandlerLaw wXc1 := fun h => nh (comment_atX h)
theorem wXc2_no : ¬CommentHandlerLaw wXc2 := fun h => nh (fst (snd (snd (h XW (pT none) [98]) (sB b0)) rfl) rfl)
theorem wXc3_no : ¬CommentHandlerLaw wXc3 := fun h => nh (snd (snd (snd (h XW (pT (some 93)) [98]) (sB b0)) rfl) 93 rfl)

abbrev Xy := XIO W → Parser → List Nat → Option (List Nat) → Option (List Nat) → H W
/-- The system id before the public id -/
def wXy1 : Xy := fun E => doctypeHandler { E with call := fun g l => E.call g (match l with | [n, q, s] => [n, s, q] | l => l) }
/-- No warning -/
def wXy2 : Xy := fun E => doctypeHandler { E with warn := fun _ _ _ => pure () }
/-- '' for a missing id -/
def wXy3 : Xy := fun E => doctypeHandler { E with none := E.emptyStr }
/-- The warning without a look at the parser -/
def wXy4 : Xy := fun E => doctypeHandler { E with hasDoctype := pure true }
/-- A DeprecationWarning -/
def wXy5 : Xy := fun E => doctypeHandler { E with warn := fun _ t n => E.warn "DeprecationWarning" t n }
theorem wXy1_no : ¬DoctypeHandlerLaw wXy1 := fun h => nh (fst (fst (snd (snd (h XW (pT (some 90)) [97] (some [97]) none) (sB b0)) [97] rfl) rfl) 90 rfl)
theorem wXy2_no : ¬DoctypeHandlerLaw wXy2 := fun h => nh (snd (snd (fst (fst (snd (h XW (pT none) [97] none none) s6) rfl) rfl) rfl) rfl)
theorem wXy3_no : ¬DoctypeHandlerLaw wXy3 := fun h => nh (fst (fst (fst (snd (h XW (pT (some 90)) [97] none none) (sB b0)) rfl) rfl) 90 rfl)
theorem wXy4_no : ¬DoctypeHandlerLaw wXy4 := fun h => nh (fst (snd (fst (fst (snd (h XW (pT none) [97] none none) (sB b0)) rfl) rfl) rfl) rfl)
theorem wXy5_no : ¬DoctypeHandlerLaw wXy5 := fun h => nh (snd (snd (fst (fst (snd (h XW (pT none) [97] none none) s6) rfl) rfl) rfl) rfl)

abbrev Xi := XIO W → Parser → List Nat → List Nat → H W
/-- The builder is always called. -/
def wXi1 : Xi := fun E p t d => handler do
  if E.isBuilder p.target = true then do let x ← E.decode t; let y ← E.decode d; call_ (handlePi E.toBIO p.target x y)
  else match p.pi with
    | some g => do let x ← E.decode t; let y ← E.decode d; call_ (E.call g [x, y])
    | none => pure ()
/-- The builder is called only if it reports pis. -/
def wXi2 : Xi := fun E p t d e s => if E.isBuilder p.target = true ∧ (s.bld p.target).piEvent = none then (e, s) else piHandler E p t d e s
/-- One str of both for the method -/
def wXi3 : Xi := fun E p t d => if E.isBuilder p.target = true then piHandler E p t d else handler do
  let x ← E.decode (t ++ 32 :: d)
  match p.pi with
  | some g => call_ (E.call g [x])
  | none => pure ()
def wXi4 : Xi := fun E p t d => forgetsOld (piHandler E p t d)
theorem wXi1_no : ¬PiHandlerLaw wXi1 := fun h => nh (fst (fst (snd (h XW pB [97] [98]) (sB (bData 50))) rfl) (.inl rfl) rfl)
theorem wXi2_no : ¬PiHandlerLaw wXi2 := fun h => nh ((snd (fst (snd (h XW pB [97] [98]) (sB { b0 with insertPis := true })) rfl) (.inr rfl)).trans (rfl : _ = piHandler XW pB [97] [98] none (sB { b0 with insertPis := true })))
theorem wXi3_no : ¬PiHandlerLaw wXi3 := fun h => nh (snd (snd (snd (h XW (pT (some 90)) [97] [98]) (sB b0)) rfl) 90 rfl)
theorem wXi4_no : ¬PiHandlerLaw wXi4 := fun h => nh (fst (h XW (pT (some 90)) [97] [98]) (.user 1) (sB b0))
end PyLean.TextLibs.EtC
