import PyLean.TextLibs.EtC.BuildLaw
import PyLean.TextLibs.EtC.MethodsWrong

/-! Wrong functions that do not have the laws of `BuildLaw.lean`, in a small world -/

namespace PyLean.TextLibs.EtC
open PyLean

def code (n : Nat) (l : List Nat) : Nat := l.foldl (fun a x => 1000 * a + x) n
/-- `EW` with the calls of the builder. 60, 61 and 62 are bytes: `*`, one with one owner, and another one. 90 to 92 are functions; 92 gives the element 12, 93 raises, and all others give a new object. -/
def BW : BIO W := { EW with
  newTuple := fun l => fresh (code 600 l)
  newList := fun l => fresh (code 500 l)
  unique := fun x _ => x = 61
  call := fun f l => if f = 93 then err (.user 93) else if f = 92 then say (code 92 l) 12 else fresh (code f l)
  getAttr := fun e n => say (code 70 [e, n.length, if n = "tail" then 1 else 0]) (if n = "tail" then 41 else 0)
  setAttr := fun e n v => say (code 71 [e, v, if n = "tail" then 1 else 0]) ()
  plus := fun a b => fresh (code 72 [a, b])
  extend := fun l d => say (code 73 [l, d]) ()
  method := fun e n c => fresh (code 74 [e, c, n.length])
  isBytesExact := fun x => x = 60 || x = 61 || x = 62
  grow := fun d c => fresh (code 75 [d, c])
  isCallable := fun x => 90 ≤ x && x ≤ 93
  factories := fun w => if 7 ∈ w then (none, none) else (some 90, some 91)
  setCommentFactory := fun f w => w ++ [code 76 [f.getD 1]]
  setPiFactory := fun f w => w ++ [code 77 [f.getD 1]] }
/-- A builder with one open node 11, no data, no factories and no events -/
def b0 : Builder := ⟨some 11, 11, 11, none, none, [some 0, none], 1, none, none, none, none, none, none, none, none, none, none, false, false⟩
def sB (b : Builder) : S W := { s0 with tb := fun x => if x = 80 then some b else none }
def obB {α : Type} (z : Except Exc α × S W) : Except Exc α × List (Option Elem) × Builder × Nat × W := (z.1, [10, 11, 12, 13, 100, 101, 102].map z.2.el, z.2.bld (if (z.2.tb 80).isSome then 80 else 100), z.2.next, z.2.w)
macro "nb " h:term : term => `(absurd (congrArg obB $h) (by decide +kernel))
theorem fst {a b : Prop} (h : a ∧ b) : a := h.1
theorem snd {a b : Prop} (h : a ∧ b) : b := h.2

/-- The stack has no places. -/
def wBn1 : BIO W → M W Obj := fun E s => (.ok s.next, s.addB { b0 with root := none, this := E.none, last := E.none, stack := [], index := 0 })
/-- Comments and pis are inserted. -/
def wBn2 : BIO W → M W Obj := fun E => do let b ← builderNew E; updB b fun b => { b with insertComments := true, insertPis := true }; return b
/-- The data is '' in place of nothing. -/
def wBn3 : BIO W → M W Obj := fun E => do let b ← builderNew E; updB b fun b => { b with data := some E.emptyStr }; return b
theorem wBn1_no : ¬BuilderNewLaw wBn1 := fun h => nb (h BW s0)
theorem wBn2_no : ¬BuilderNewLaw wBn2 := fun h => nb (h BW s0)
theorem wBn3_no : ¬BuilderNewLaw wBn3 := fun h => nb (h BW s0)

abbrev Bi := BIO W → Obj → Obj → Obj → Obj → Bool → Bool → M W Unit
/-- None for a comment factory is no factory; the one of the module is not looked at. -/
def wBi1 : Bi := fun E self e c p ic ip => do builderInit E self e c p ic ip; if c = E.none then updB self fun b => { b with commentFactory := none, insertComments := false }
/-- The insert flag is kept without a factory. -/
def wBi2 : Bi := fun E self e c p ic ip => do builderInit E self e c p ic ip; updB self fun b => { b with insertPis := ip }
/-- None keeps the old factory for elements. -/
def wBi3 : Bi := fun E self e c p ic ip => do let old ← now fun s => (s.bld self).elementFactory; builderInit E self e c p ic ip; if e = E.none then updB self fun b => { b with elementFactory := old }
/-- What is built is dropped. -/
def wBi4 : Bi := fun E self e c p ic ip => do builderInit E self e c p ic ip; updB self fun b => { b with root := none }
theorem init_at {f : Bi} (h : BuilderInitLaw f) (b : Builder) : f BW 80 0 0 0 true true (sB b) = (.ok (), (sB b).putB 80 { b with elementFactory := none, commentFactory := some 90, piFactory := some 91, insertComments := true, insertPis := true }) :=
  h BW 80 0 0 0 true true (sB b) none (some 90) (some 91) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h)
theorem wBi1_no : ¬BuilderInitLaw wBi1 := fun h => nb (init_at h b0)
theorem wBi2_no : ¬BuilderInitLaw wBi2 := fun h => nb (h BW 80 0 0 0 true true { sB b0 with w := [7] } none none none (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h))
theorem wBi3_no : ¬BuilderInitLaw wBi3 := fun h => nb (init_at h { b0 with elementFactory := some 92 })
theorem wBi4_no : ¬BuilderInitLaw wBi4 := fun h => nb (init_at h b0)

abbrev Bs := BIO W → Obj → Obj → M W Obj
/-- The factory for pis is not checked. -/
def wBs1 : Bs := fun E c p s => setFactories { E with isCallable := fun x => E.isCallable x || x == p } c p s
/-- The answer has the new ones. -/
def wBs2 : Bs := fun E c p => do let _ ← setFactories E c p; E.newTuple [c, p]
/-- None is refused. -/
def wBs3 : Bs := fun E c p => if E.isCallable c = false then err (typeError ("Comment factory must be callable, not " ++ cut 100 (E.tpName c))) else setFactories E c p
/-- The name is cut at 200. -/
def wBs4 : Bs := fun E c p => if E.isCallable c = false ∧ c ≠ E.none then err (typeError ("Comment factory must be callable, not " ++ cut 200 (E.tpName c))) else setFactories E c p
theorem wBs1_no : ¬SetFactoriesLaw wBs1 := fun h => nb (fst (snd (h BW 90 50 (sB b0))) (by decide) (by decide))
theorem wBs2_no : ¬SetFactoriesLaw wBs2 := fun h => nb (snd (snd (h BW 90 91 (sB b0))) (by decide) (by decide))
theorem wBs3_no : ¬SetFactoriesLaw wBs3 := fun h => nb (snd (snd (h BW 0 91 (sB b0))) (by decide) (by decide))
theorem wBs4_no : ¬SetFactoriesLaw wBs4 := fun h => nb (fst (h BW 51 91 (sB b0)) (by decide))

abbrev Bx := BIO W → Obj → Obj → Bool → M W Unit
/-- The data is not taken away. -/
def wBx1 : Bx := fun E self e t => do let d ← now fun s => (s.bld self).data; extendText E self e t; updB self fun b => { b with data := d }
/-- A list is stored without the flag, so that it is never joined. -/
def wBx2 : Bx := fun E self e t => do extendText E self e t; upd e fun x => { x with text := ⟨x.text.obj, false⟩ }
/-- The old text is lost. -/
def wBx3 : Bx := fun E => extendText { E with plus := fun _ b => pure b }
/-- The tail goes to the text. -/
def wBx4 : Bx := fun E self e _ => extendText E self e false
def bData (d : Obj) : Builder := { b0 with data := some d }
theorem wBx1_no : ¬ExtendLaw wBx1 := fun h => nb (fst (fst (h BW 80 10 false 40 (sB (bData 40)) rfl) rfl rfl) rfl)
theorem wBx2_no : ¬ExtendLaw wBx2 := fun h => nb (fst (fst (h BW 80 10 false 30 (sB (bData 30)) rfl) rfl rfl) rfl)
theorem wBx3_no : ¬ExtendLaw wBx3 := fun h => nb (snd (snd (snd (h BW 80 13 true 30 (sB (bData 30)) rfl)) (.inl rfl) 30 rfl) (by decide))
theorem wBx4_no : ¬ExtendLaw wBx4 := fun h => nb (snd (fst (h BW 80 10 true 40 (sB (bData 40)) rfl) rfl rfl) rfl)

abbrev Bf := BIO W → Obj → M W Unit
/-- Always the text of the last node -/
def wBf1 : Bf := fun E self => do let b ← now fun s => s.bld self; if b.data.isSome = true then extendText E self b.last false
/-- The data is dropped. -/
def wBf2 : Bf := fun _ self => updB self fun b => { b with data := none }
/-- The tail of the last node, not of the one that takes a tail -/
def wBf3 : Bf := fun E self => do let b ← now fun s => s.bld self; if b.data.isSome = true then extendText E self b.last b.lastForTail.isSome
def bTail : Builder := { b0 with data := some 40, lastForTail := some 10 }
theorem flush_at {f : Bf} (h : FlushLaw f) : f BW 80 (sB bTail) = (.ok (), ((sB bTail).put 10 { e10 with tail := ⟨40, false⟩ }).putB 80 { bTail with data := none }) := snd (fst (snd (snd (h BW 80 (sB bTail)) 40 rfl) 10 rfl) rfl rfl) rfl
theorem wBf1_no : ¬FlushLaw wBf1 := fun h => nb (flush_at h)
theorem wBf2_no : ¬FlushLaw wBf2 := fun h => nb (flush_at h)
theorem wBf3_no : ¬FlushLaw wBf3 := fun h => nb (flush_at h)

abbrev Ba := BIO W → Obj → Obj → M W Unit
/-- Any object is a child. -/
def wBa1 : Ba := fun E e c => do if (← now (isElemExact E.toIO e)) = true then do { resize e 1; upd e fun x => { x with extra := x.extra.map fun y => { y with children := y.children ++ [c] } } } else addChild E e c
/-- `append` is called for each parent. -/
def wBa2 : Ba := fun E e c => do let _ ← E.method e "append" c; return ()
/-- An element of a subclass is taken as an exact one. -/
def wBa3 : Ba := fun E => addSubelement E.toIO
theorem wBa1_no : ¬AddChildLaw wBa1 := fun h => nb (fst (fst (h BW 11 50 (sB b0)) rfl) rfl)
theorem wBa2_no : ¬AddChildLaw wBa2 := fun h => nb (fst (fst (h BW 11 50 (sB b0)) rfl) rfl)
theorem wBa3_no : ¬AddChildLaw wBa3 := fun h => nb (snd (h BW 12 10 (sB b0)) rfl)

abbrev Be := BIO W → Obj → Option Obj → Obj → M W Unit
def bEv (g : Obj) : Builder := { b0 with eventsAppend := some g, startEvent := some 41, endEvent := some 42, startNsEvent := some 43, endNsEvent := some 44, commentEvent := some 45, piEvent := some 46 }
/-- The node comes first. -/
def wBe1 : Be := fun E self a n => match a with | none => pure () | some a => appendEvent E self (some n) a
/-- An exception is dropped. -/
def wBe2 : Be := fun E self a n s => match appendEvent E self a n s with | (.error _, s) => (.ok (), s) | r => r
/-- Without an action the event has None. -/
def wBe3 : Be := fun E self a n => appendEvent E self (some (a.getD E.none)) n
theorem wBe1_no : ¬EventLaw wBe1 := fun h => nb (snd (h BW 80 (some 41) 11 (sB (bEv 90))) 41 rfl 90 rfl)
theorem wBe2_no : ¬EventLaw wBe2 := fun h => nb (snd (h BW 80 (some 41) 11 (sB (bEv 93))) 41 rfl 93 rfl)
theorem wBe3_no : ¬EventLaw wBe3 := fun h => nb (fst (h BW 80 none 11 (sB (bEv 90))) rfl)

abbrev Bg := BIO W → Obj → Obj → Option Obj → M W Obj
/-- The data stays. -/
def wBg1 : Bg := fun E self t a => makeNode E self t a >>= startRest E self
/-- A second root takes the place of the first one. -/
def wBg2 : Bg := fun E self t a => do { if (← now fun s => (s.bld self).this) = E.none then { updB self fun b => { b with root := none } }; handleStart E self t a }
/-- The old node still takes a tail. -/
def wBg3 : Bg := fun E self t a => do let o ← now fun s => (s.bld self).lastForTail; let r ← handleStart E self t a; updB self fun b => { b with lastForTail := o }; return r
/-- The factory gets None if there is no dict. -/
def wBg4 : Bg := fun E self t a => handleStart E self t (some (a.getD E.none))
/-- No event -/
def wBg5 : Bg := fun E self t a => do let o ← now fun s => (s.bld self).startEvent; updB self fun b => { b with startEvent := none }; let r ← handleStart E self t a; updB self fun b => { b with startEvent := o }; return r
def bRoot : Builder := { b0 with this := 0, index := 0 }
theorem wBg1_no : ¬StartLaw wBg1 := fun h => nb (fst (snd (fst (h BW 80 40 none (sB { bRoot with data := some 50, lastForTail := some 10 })) rfl) rfl) (by decide))
theorem wBg2_no : ¬StartLaw wBg2 := fun h => nb (fst (snd (fst (h BW 80 40 none (sB bRoot)) rfl) rfl) (by decide))
macro "obs " h:term : term => `((congrArg obB $h).trans (by decide +kernel))
macro "nob " h:term : term => `(absurd $h (by decide +kernel))
/-- A root and a node that takes a tail -/
def bS : Builder := { bRoot with root := none, lastForTail := some 10 }
theorem start_at {f : Bg} (h : StartLaw f) : obB (f BW 80 40 none (sB bS)) = obB (handleStart BW 80 40 none (sB bS)) :=
  obs (fst (snd (snd (fst (h BW 80 40 none (sB bS)) rfl) rfl) rfl _ (fun _ => rfl) (fun h => absurd h (by decide))) rfl)
theorem wBg3_no : ¬StartLaw wBg3 := fun h => nob (start_at h)
theorem wBg4_no : ¬StartLaw wBg4 := fun h => nb (fst (snd (snd (snd (h BW 80 40 none (sB { bRoot with elementFactory := some 90 })) 90 rfl) rfl) rfl) (by decide))
theorem wBg5_no : ¬StartLaw wBg5 := fun h => nb (snd (snd (snd (fst (h BW 80 40 none (sB { bEv 90 with root := none, this := 0, index := 0 })) rfl) rfl) rfl _ (fun _ => rfl) (fun h => absurd h (by decide))) 41 rfl 90 rfl)
abbrev Bm := BIO W → Obj → Obj → Obj → M W Obj
theorem startMethod_at {f : Bm} (h : StartMethodLaw f) : obB (f BW 80 40 20 (sB bS)) = obB (startMethod BW 80 40 20 (sB bS)) :=
  obs (fst (snd (snd (fst (h BW 80 40 20 (sB bS)) rfl) rfl) rfl _ (fun _ => rfl) (fun h => absurd h (by decide))) rfl)
/-- The same mistakes in the method `start`, and one that drops the dict -/
theorem wBg6_no : ¬StartMethodLaw (fun E self t a => wBg3 E self t (some a)) := fun h => nob (startMethod_at h)
def wBg7 : Bm := fun E self t _ => handleStart E self t none
theorem wBg7_no : ¬StartMethodLaw wBg7 := fun h => nob (startMethod_at h)
theorem wBg8_no : ¬StartMethodLaw (fun E self t a => wBg2 E self t (some a)) := fun h => nb (fst (snd (fst (h BW 80 40 20 (sB bRoot)) rfl) rfl) (by decide))

abbrev Bd := BIO W → Obj → Obj → M W Obj
/-- Data before the first node is kept. -/
def wBd1 : Bd := fun E self d => do if (← now fun s => (s.bld self).data.isNone) then { updB self fun b => { b with data := some d }; return E.none } else handleData E self d
/-- The first piece goes into a list at once. -/
def wBd2 : Bd := fun E self d => do if (← now fun s => (s.bld self).data.isNone && (s.bld self).last != E.none) then { let l ← E.newList [d]; updB self fun b => { b with data := some l }; return E.none } else handleData E self d
/-- A list is put into a new list with the new piece. -/
def wBd3 : Bd := fun E => handleData { E with isListExact := fun _ => false }
/-- Bytes are always made longer, also if others hold them. -/
def wBd4 : Bd := fun E => handleData { E with unique := fun _ _ => true }
/-- The data is the answer. -/
def wBd5 : Bd := fun E self d => do let _ ← handleData E self d; return d
theorem wBd1_no : ¬DataLaw wBd1 := fun h => nb (fst (h BW 80 40 (sB { b0 with last := 0 })) rfl rfl)
theorem wBd2_no : ¬DataLaw wBd2 := fun h => nb (fst (snd (h BW 80 40 (sB b0))) rfl (by decide))
theorem wBd3_no : ¬DataLaw wBd3 := fun h => nb (fst (snd (snd (snd (h BW 80 40 (sB (bData 30)))) 30 rfl)) (fun ⟨a, _⟩ => absurd a (by decide)) rfl)
theorem wBd4_no : ¬DataLaw wBd4 := fun h => nb (snd (snd (snd (snd (h BW 80 60 (sB (bData 62)))) 62 rfl)) (fun ⟨_, a, _⟩ => absurd a (by decide)) rfl)
theorem wBd5_no : ¬DataLaw wBd5 := fun h => nb (fst (h BW 80 40 (sB { b0 with last := 0 })) rfl rfl)

/-- Another tag than that of the open node is an AssertionError, as in the Python class. -/
def wBh1 : Bd := fun E self t => do
  let o ← now fun s => (s.get (s.bld self).this).tag
  if o ≠ t then err (.py (.named "AssertionError" "end tag mismatch")) else handleEnd E self t
/-- The node that is closed takes no tail. -/
def wBh2 : Bd := fun E self t => do let r ← handleEnd E self t; updB self fun b => { b with lastForTail := none }; return r
/-- None in place of the IndexError -/
def wBh3 : Bd := fun E self t s => match handleEnd E self t s with | (.error _, s) => (.ok E.none, s) | r => r
/-- The answer is the parent. -/
def wBh4 : Bd := fun E self t => do let _ ← handleEnd E self t; now fun s => (s.bld self).this
theorem end_at {f : Bd} (h : EndLaw f) : f BW 80 40 (sB b0) = (.ok 11, (sB b0).putB 80 { b0 with last := 11, lastForTail := some 11, index := 0, this := 0 }) := fst (snd (h BW 80 40 (sB b0)) 0 0 rfl rfl) rfl
theorem wBh1_no : ¬EndLaw wBh1 := fun h => nb (end_at h)
theorem wBh2_no : ¬EndLaw wBh2 := fun h => nb (end_at h)
theorem wBh3_no : ¬EndLaw wBh3 := fun h => nb (fst (h BW 80 40 (sB { b0 with index := 0 })) rfl)
theorem wBh4_no : ¬EndLaw wBh4 := fun h => nb (end_at h)

/-- The flag is not looked at. -/
def wBj1 : Bd := fun E self t => do
  let o ← now fun s => (s.bld self).insertComments
  updB self fun b => { b with insertComments := true }
  let r ← handleComment E self t
  updB self fun b => { b with insertComments := o }; return r
/-- The new node does not take a tail. -/
def wBj2 : Bd := fun E self t => do let r ← handleComment E self t; updB self fun b => { b with lastForTail := none }; return r
/-- An event of `end` -/
def wBj3 : Bd := fun E self t => do
  let o ← now fun s => (s.bld self).commentEvent
  updB self fun b => { b with commentEvent := b.endEvent }
  let r ← handleComment E self t
  updB self fun b => { b with commentEvent := o }; return r
/-- Without a factory an Element is made. -/
def wBj4 : Bd := fun E self t => do if (← now fun s => (s.bld self).commentFactory.isNone) then newElement E.toIO t none else handleComment E self t
def bIns (c p : Bool) : Builder := { b0 with commentFactory := some 92, piFactory := some 92, insertComments := c, insertPis := p }
theorem wBj1_no : ¬CommentLaw wBj1 := fun h => nb (fst (snd (fst (h BW 80 40 (sB (bIns false false))) 92 rfl) (.inr (.inl rfl))) rfl)
theorem comment_at {f : Bd} (h : CommentLaw f) : obB (f BW 80 40 (sB (bIns true false))) = obB (handleComment BW 80 40 (sB (bIns true false))) :=
  obs (fst (fst (fst (h BW 80 40 (sB (bIns true false))) 92 rfl) ⟨rfl, rfl, by decide⟩) rfl)
theorem wBj2_no : ¬CommentLaw wBj2 := fun h => nob (comment_at h)
theorem wBj3_no : ¬CommentLaw wBj3 := fun h => nb (snd (snd (snd (snd (h BW 80 40 (sB (bEv 90))) rfl) (.inl rfl)) (by decide)) 45 rfl 90 rfl)
theorem wBj4_no : ¬CommentLaw wBj4 := fun h => nb (fst (snd (snd (h BW 80 40 (sB b0)) rfl) (.inl rfl)) rfl)

/-- The factory gets only the target. -/
def wBk1 : Bm := fun E => handlePi { E with call := fun f l => E.call f (if f = 91 then l.take 1 else l) }
/-- Without a factory the node is the target. -/
def wBk2 : Bm := fun E => handlePi { E with newTuple := fun l => if l.length = 2 ∧ l.headD 0 = 40 then pure 40 else E.newTuple l }
/-- The flag of the comments is used. -/
def wBk3 : Bm := fun E self t x => do
  let o ← now fun s => (s.bld self).insertPis
  updB self fun b => { b with insertPis := b.insertComments }
  let r ← handlePi E self t x
  updB self fun b => { b with insertPis := o }; return r
def bPi : Builder := { b0 with piFactory := some 91 }
theorem wBk1_no : ¬PiLaw wBk1 := fun h => nb (fst (snd (fst (h BW 80 40 41 (sB bPi)) 91 rfl) (.inr (.inl rfl))) rfl)
theorem wBk2_no : ¬PiLaw wBk2 := fun h => nb (fst (snd (snd (h BW 80 40 41 (sB b0)) rfl) (.inl rfl)) rfl)
theorem wBk3_no : ¬PiLaw wBk3 := fun h => nb (fst (snd (fst (h BW 80 40 41 (sB (bIns true false))) 92 rfl) (.inr (.inl rfl))) rfl)
abbrev Bp := BIO W → Obj → Obj → Option Obj → M W Obj
/-- The text is '' if it is omitted; the factory gets only the target; without a factory the node is the target. -/
def wBk4 : Bp := fun E self t x => handlePi E self t (x.getD E.emptyStr)
def wBk5 : Bp := fun E self t x => wBk1 E self t (x.getD E.none)
def wBk6 : Bp := fun E self t x => wBk2 E self t (x.getD E.none)
theorem wBk4_no : ¬PiMethodLaw wBk4 := fun h => nb (fst (snd (snd (fst (h BW 80 40 (sB b0))) rfl) (.inl rfl)) rfl)
theorem wBk5_no : ¬PiMethodLaw wBk5 := fun h => nb (fst (snd (fst (snd (h BW 80 40 (sB bPi)) 41) 91 rfl) (.inr (.inl rfl))) rfl)
theorem wBk6_no : ¬PiMethodLaw wBk6 := fun h => nb (fst (snd (snd (snd (h BW 80 40 (sB b0)) 41) rfl) (.inl rfl)) rfl)

/-- The node of the event is the uri. -/
def wBl1 : Bm := fun E self p u => do report E self (·.startNsEvent) u; let _ := p; return E.none
/-- The data is given away first. -/
def wBl2 : Bm := fun E self p u => do flushData E self; handleStartNs E self p u
/-- The tuple is the answer. -/
def wBl3 : Bm := fun E self p u => do let _ ← handleStartNs E self p u; E.newTuple [p, u]
theorem wBl1_no : ¬StartNsLaw wBl1 := fun h => nb (snd (snd (h BW 80 40 41 (sB (bEv 90))) (by decide) (by decide)) 43 rfl 90 rfl)
theorem wBl2_no : ¬StartNsLaw wBl2 := fun h => nb (fst (h BW 80 40 41 (sB (bData 50))) (.inl rfl))
theorem wBl3_no : ¬StartNsLaw wBl3 := fun h => nb (fst (h BW 80 40 41 (sB b0)) (.inl rfl))
/-- The prefix in a tuple -/
def wBm1 : Bd := fun E self p => do let t ← E.newTuple [p]; report E self (·.endNsEvent) t; return E.none
/-- An event of `end` -/
def wBm2 : Bd := fun E self p => do report E self (·.endEvent) p; return E.none
/-- An exception is dropped. -/
def wBm3 : Bd := fun E self p s => match handleEndNs E self p s with | (.error _, s) => (.ok E.none, s) | r => r
theorem wBm1_no : ¬EndNsLaw wBm1 := fun h => nb (fst (h BW 80 40 (sB b0)) (.inl rfl))
theorem wBm2_no : ¬EndNsLaw wBm2 := fun h => nb (snd (snd (h BW 80 40 (sB (bEv 90))) (by decide)) 44 rfl 90 rfl)
theorem wBm3_no : ¬EndNsLaw wBm3 := fun h => nb (snd (snd (h BW 80 40 (sB (bEv 93))) (by decide)) 44 rfl 93 rfl)

abbrev Bq := BIO W → Obj → M W Obj
/-- An AssertionError if a node is open, as in the Python class -/
def wBq1 : Bq := fun E self => do if (← now fun s => (s.bld self).index) ≠ 0 then err (.py (.named "AssertionError" "missing end tags")) else builderDone E self
/-- The root is taken away. -/
def wBq2 : Bq := fun E self => do let r ← builderDone E self; updB self fun b => { b with root := none }; return r
/-- The last node -/
def wBq3 : Bq := fun _ self => now fun s => (s.bld self).last
/-- An AssertionError without a root, as in the Python class -/
def wBq4 : Bq := fun E self => do if (← now fun s => (s.bld self).root.isNone) = true then err (.py (.named "AssertionError" "missing toplevel element")) else builderDone E self
theorem wBq1_no : ¬DoneLaw wBq1 := fun h => nb (fst (h BW 80 (sB b0)) 11 rfl)
theorem wBq2_no : ¬DoneLaw wBq2 := fun h => nb (fst (h BW 80 (sB b0)) 11 rfl)
theorem wBq3_no : ¬DoneLaw wBq3 := fun h => nb (fst (h BW 80 (sB { b0 with last := 12 })) 11 rfl)
theorem wBq4_no : ¬DoneLaw wBq4 := fun h => nb (snd (h BW 80 (sB { b0 with root := none })) rfl)
end PyLean.TextLibs.EtC
