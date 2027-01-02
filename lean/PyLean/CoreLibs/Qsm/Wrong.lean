import PyLean.CoreLibs.Qsm.Proofs

/-! Wrong functions that the laws of Modules/_queuemodule.c refute, each in a small world whose state is the list of the calls so far. -/

namespace PyLean.CoreLibs.Qsm
set_option maxRecDepth 20000

section
variable {O S : Type} [DecidableEq O] [DecidableEq S]
syntax "decides" : tactic
macro_rules | `(tactic| decides) => `(tactic| repeat' (first | infer_instance | apply instDecidableAnd | split))
instance (b : Buf O) (l : List O) : Decidable (Holds b l) := by unfold Holds; infer_instance
instance (b : Buf O) : Decidable (Good b) := by unfold Good; infer_instance
instance (W : World O S) (c n s l r) : Decidable (Moved W c n s l r) := by unfold Moved; decides
instance (W : World O S) (s r) : Decidable (InitSays W s r) := by unfold InitSays; decides
instance (W : World O S) (n s r) : Decidable (ResizeSays W n s r) := by unfold ResizeSays; decides
instance (W : World O S) (s r) : Decidable (TakeSays W s r) := by unfold TakeSays; infer_instance
instance (W : World O S) (x s r) : Decidable (AppendSays W x s r) := by unfold AppendSays; decides
instance (W : World O S) (x s r) : Decidable (PutSays W x s r) := by unfold PutSays; decides
instance getDec (W : World O S) (c w t) : ∀ n s r, Decidable (GetSays W c w t n s r)
  | 0, _, _ => by unfold GetSays; infer_instance
  | n + 1, s, r => by have := getDec W c w t n; unfold GetSays; dsimp only; decides
instance (W : World O S) (n c b t s r) : Decidable (CallSays W n c b t s r) := by unfold CallSays; decides
instance (W : World O S) (c s r) : Decidable (NewSays W c s r) := by unfold NewSays; decides
instance (W : World O S) (m s r) : Decidable (ExecSays W m s r) := by unfold ExecSays; decides
end

abbrev Log := List (String × List Int)
abbrev Q := St Nat Log
def opt (o : Option Nat) : Int := match o with | some n => n | none => -1
def did (n : String) (a : List Int) (s : Q) : Q := { s with rest := (n, a) :: s.rest }
/-- Each call works and is in the log. 0 is None; the time of an object is its number less 50. No thread comes: a call that waits has a timeout. -/
def W0 : World Nat Log where
  calloc n k r := (some (100 + r.length), ("calloc", [n, k]) :: r)
  free p r := ("free", [opt p]) :: r
  eff e s := match e with | .untrack o => did "untrack" [o] s | .decref o => did "decref" [o] s | .clearWeak o => did "clearWeak" [o] s | .tpFree t o => did "tpFree" [t, o] s
  alloc t n s := (some 77, did "alloc" [t, n] { s with waiting := false, buf := Buf.zero, weak := some 0 })
  typeOf o := o + 1000
  stateOf m := m + 1
  moduleOf c := c + 10
  emptyOf s _ := some (s + 100)
  setEmpty s v r := ("setEmpty", [s, opt v]) :: r
  setType s v r := ("setType", [s, opt v]) :: r
  isNone o := o == 0
  fromSeconds o k s := (some (o - 50), did "fromSeconds" [o, k] s)
  deadlineInit t r := (t + 1000, ("deadlineInit", [t]) :: r)
  deadlineGet d r := (d - 1005, ("deadlineGet", [d]) :: r)
  park e ns d s := ((.timeout, none), did "park" [if e then 1 else 0, ns, if d then 1 else 0, if s.waiting then 1 else 0] s)
  unpark r := ((some 7, true), ("unpark", []) :: r)
  store p x r := ("store", [p, x]) :: r
  pending s := (0, did "pending" [] s)
  newExc n d b k s := (some 5, did (n ++ d) [opt b, opt k] s)
  addObject m n o s := (0, did n [m, o] s)
  fromSpec m b s := (some 6, did "fromSpec" [m, opt b] s)
  addType m t s := (1, did "addType" [m, t] s)
  defInit s := (some 9, did "defInit" [] s)
theorem kept0 : Kept W0 := ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
/-- No memory -/
def wNoMem : World Nat Log := { W0 with calloc := fun n k r => (none, ("calloc", [n, k]) :: r) }
/-- No thread waits -/
def wNobody : World Nat Log := { W0 with unpark := fun r => ((none, false), ("unpark", []) :: r) }
/-- The thread is given 8 -/
def wGiven : World Nat Log := { W0 with park := fun _ ns _ s => ((.ok, some 8), did "park" [ns] s) }
/-- It is interrupted, and a signal handler raises -/
def wRaises : World Nat Log := { W0 with park := fun _ ns _ s => ((.intr, none), did "park" [ns] s), pending := fun s => (-1, did "pending" [] { s with exc := some (.obj 3) }) }
/-- It is interrupted, and then an item is there -/
def wAgain (st : Status) : World Nat Log := { W0 with park := fun _ ns _ s => ((st, none), did "park" [ns] { s with buf := ⟨1, 0, 8, 1, some 50, some 4 :: List.replicate 7 none⟩ }) }
theorem keptGiven : Kept wGiven := ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
theorem keptRaises : Kept wRaises := ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩
theorem keptAgain (st : Status) : Kept (wAgain st) := ⟨fun _ _ _ h => h, fun _ _ _ _ _ => by show Good (⟨1, 0, 8, 1, some 50, some 4 :: List.replicate 7 none⟩ : Buf Nat); decide, fun _ h => h⟩
/-- A time that fails -/
def wNoTime : World Nat Log := { W0 with fromSeconds := fun o k s => (none, did "fromSeconds" [o, k] { s with exc := some (.obj 2) }) }
theorem keptNoTime : Kept wNoTime := ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ h => h⟩

def st (b : Buf Nat) (w : Bool := false) : Q := ⟨none, w, b, none, []⟩
/-- Empty; 1, 2, 3 around the end; eight items around the end; two items of sixteen places -/
def sE : Q := st ⟨3, 3, 8, 0, some 50, List.replicate 8 none⟩
def s3 : Q := st ⟨1, 6, 8, 3, some 50, [some 3, none, none, none, none, none, some 1, some 2]⟩
def s8 : Q := st ⟨5, 5, 8, 8, some 50, [some 4, some 5, some 6, some 7, some 8, some 1, some 2, some 3]⟩
def s16 : Q := st ⟨2, 0, 16, 2, some 50, [some 1, some 2] ++ List.replicate 14 none⟩
def sW : Q := { sE with waiting := true }
theorem gE : Good sE.buf := by decide
theorem g3 : Good s3.buf := by decide
theorem g8 : Good s8.buf := by decide
theorem g16 : Good s16.buf := by decide +kernel
theorem gW : Good sW.buf := gE

/-- A wrong function in the place of one field -/
abbrev F0 : Fns Nat Log := fns

theorem state_wrong1 : ¬ Law { F0 with state := fun _ m => m } := fun q => absurd (q.state W0 1) (by decide +kernel)
theorem state_wrong2 : ¬ Law { F0 with state := fun W m => W.moduleOf m } := fun q => absurd (q.state W0 1) (by decide +kernel)
theorem state_wrong3 : ¬ Law { F0 with state := fun W m => W.stateOf (W.stateOf m) } := fun q => absurd (q.state W0 1) (by decide +kernel)
theorem init_wrong1 : ¬ Law { F0 with init := fun W s => init_ { W with calloc := fun n _ => W.calloc n 1 } s } := fun q => absurd (q.init W0 sE) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun W s => (0, (init_ W s).2) } := fun q => absurd (q.init wNoMem sE) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun W s => ((init_ W s).1, { (init_ W s).2 with exc := s.exc }) } := fun q => absurd (q.init wNoMem sE) (by decide +kernel)
theorem init_wrong4 : ¬ Law { F0 with init := fun W s => match W.calloc 8 8 s.rest with | (_, r) => (0, { s with rest := r }) } := fun q => absurd (q.init W0 s3) (by decide +kernel)
theorem at__wrong1 : ¬ Law { F0 with at_ := fun i s => slot s.buf.items i } := fun q => absurd (q.at_ 1 s3 g3 (by decide)) (by decide +kernel)
theorem at__wrong2 : ¬ Law { F0 with at_ := fun i s => at_ (i + 1) s } := fun q => absurd (q.at_ 1 s3 g3 (by decide)) (by decide +kernel)
theorem at__wrong3 : ¬ Law { F0 with at_ := fun i s => slot s.buf.items (s.buf.get + i) } := fun q => absurd (q.at_ 2 s3 g3 (by decide)) (by decide +kernel)
theorem fini_wrong1 : ¬ Law { F0 with fini := fun W s => { fini_ W s with buf := s.buf } } := fun q => absurd (q.fini W0 s3 g3) (by decide +kernel)
theorem fini_wrong2 : ¬ Law { F0 with fini := fun W s => let t := (view s.buf).reverse.foldl (fun s x => W.eff (.decref x) s) { s with buf := Buf.zero }; { t with rest := W.free s.buf.mem t.rest } } := fun q => absurd (q.fini W0 s3 g3) (by decide +kernel)
theorem fini_wrong3 : ¬ Law { F0 with fini := fun W s => fini_ { W with free := fun _ r => r } s } := fun q => absurd (q.fini W0 s3 g3) (by decide +kernel)
theorem fini_wrong4 : ¬ Law { F0 with fini := fun W s => { s with buf := Buf.zero, rest := W.free s.buf.mem s.rest } } := fun q => absurd (q.fini W0 s3 g3) (by decide +kernel)
theorem fini_wrong5 : ¬ Law { F0 with fini := fun W s => let t := (view s.buf).foldl (fun s x => W.eff (.decref x) s) { s with buf := Buf.zero, rest := W.free s.buf.mem s.rest }; t } := fun q => absurd (q.fini W0 s3 g3) (by decide +kernel)
theorem resize_wrong1 : ¬ Law { F0 with resize := fun W n s => resize_ W n { s with buf := { s.buf with items := s.buf.items.map fun _ => none } } } := fun q => absurd (q.resize W0 20 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong2 : ¬ Law { F0 with resize := fun W n s => match resize_ W n s with | (r, s) => (r, { s with buf := { s.buf with put := 0 } }) } := fun q => absurd (q.resize W0 20 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong3 : ¬ Law { F0 with resize := fun W n s => resize_ { W with free := fun _ r => r } n s } := fun q => absurd (q.resize W0 20 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong4 : ¬ Law { F0 with resize := fun W n s => (0, (resize_ W n s).2) } := fun q => absurd (q.resize wNoMem 20 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong5 : ¬ Law { F0 with resize := fun W n s => match resize_ W n s with | (r, s) => (r, if r < 0 then s.raise .memory else s) } := fun q => absurd (q.resize wNoMem 20 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong6 : ¬ Law { F0 with resize := fun W n s => match W.calloc n 8 s.rest with | (_, r) => (0, { s with rest := r }) } := fun q => absurd (q.resize W0 4 s3 g3 (by decide)) (by decide +kernel)
theorem resize_wrong7 : ¬ Law { F0 with resize := fun W n s => match W.calloc n 8 s.rest with | (some p, r) => (0, { s with buf := ⟨s.buf.num, 0, n, s.buf.num, some p, s.buf.items ++ List.replicate (n - s.buf.cap) none⟩, rest := W.free s.buf.mem r }) | (none, r) => (-1, { s with rest := r }) } := fun q => absurd (q.resize W0 20 s3 g3 (by decide)) (by decide +kernel)
theorem bufGet_wrong1 : ¬ Law { F0 with bufGet := fun _ s => (slot s.buf.items (s.buf.put - 1), { s with buf := { s.buf with items := s.buf.items.set (s.buf.put - 1) none, put := s.buf.put - 1, num := s.buf.num - 1 } }) } := fun q => absurd (q.bufGet W0 s3 g3 (by decide)) (by decide +kernel)
theorem bufGet_wrong2 : ¬ Law { F0 with bufGet := fun W s => bufGet_ { W with calloc := fun _ _ r => (none, r) } s } := fun q => absurd (q.bufGet W0 s16 g16 (by decide)) (by decide +kernel)
theorem bufGet_wrong3 : ¬ Law { F0 with bufGet := fun W s => match bufGet_ W s with | (x, s) => (x, s.raise .memory) } := fun q => absurd (q.bufGet wNoMem s16 g16 (by decide)) (by decide +kernel)
theorem bufGet_wrong4 : ¬ Law { F0 with bufGet := fun _ s => (slot s.buf.items s.buf.get, s) } := fun q => absurd (q.bufGet W0 s3 g3 (by decide)) (by decide +kernel)
theorem bufGet_wrong5 : ¬ Law { F0 with bufGet := fun W s => match resize_ W 8 s with | (r, s) => if r < 0 then (none, s) else bufGet_ W s } := fun q => absurd (q.bufGet wNoMem s16 g16 (by decide)) (by decide +kernel)
theorem bufGet_wrong6 : ¬ Law { F0 with bufGet := fun W s => bufGet_ W (if s.buf.num < s.buf.cap / 2 then (resize_ W 16 s).2 else s) } := fun q => absurd (q.bufGet W0 s3 g3 (by decide)) (by decide +kernel)
theorem bufPut_wrong1 : ¬ Law { F0 with bufPut := fun W x s => bufPut_ { W with calloc := fun n k r => W.calloc (n - 7) k r } x s } := fun q => absurd (q.bufPut W0 9 s8 g8) (by decide +kernel)
theorem bufPut_wrong2 : ¬ Law { F0 with bufPut := fun W x s => (0, (bufPut_ W x s).2) } := fun q => absurd (q.bufPut wNoMem 9 s8 g8) (by decide +kernel)
theorem bufPut_wrong3 : ¬ Law { F0 with bufPut := fun W x s => match bufPut_ W x s with | (r, t) => (r, { t with exc := s.exc }) } := fun q => absurd (q.bufPut wNoMem 9 s8 g8) (by decide +kernel)
theorem bufPut_wrong4 : ¬ Law { F0 with bufPut := fun W x s => append_ x s } := fun q => absurd (q.bufPut W0 9 s8 g8) (by decide +kernel)
theorem bufPut_wrong5 : ¬ Law { F0 with bufPut := fun _ x s => (0, { s with buf := { s.buf with items := s.buf.items.set (s.buf.get - 1) (some x), get := s.buf.get - 1, num := s.buf.num + 1 } }) } := fun q => absurd (q.bufPut W0 9 s3 g3) (by decide +kernel)
theorem bufPut_wrong6 : ¬ Law { F0 with bufPut := fun W x s => match bufPut_ W x s with | (r, s) => (r, { s with buf := { s.buf with num := s.buf.num - 1 } }) } := fun q => absurd (q.bufPut W0 9 s3 g3) (by decide +kernel)
theorem len_wrong1 : ¬ Law { F0 with len := fun s => s.buf.cap } := fun q => absurd (q.len s3 g3) (by decide +kernel)
theorem len_wrong2 : ¬ Law { F0 with len := fun s => s.buf.put - s.buf.get } := fun q => absurd (q.len s3 g3) (by decide +kernel)
theorem len_wrong3 : ¬ Law { F0 with len := fun s => s.buf.num + 1 } := fun q => absurd (q.len s3 g3) (by decide +kernel)
theorem isEmpty_wrong1 : ¬ Law { F0 with isEmpty := fun s => s.buf.put == s.buf.get } := fun q => absurd (q.isEmpty s8 g8) (by decide +kernel)
theorem isEmpty_wrong2 : ¬ Law { F0 with isEmpty := fun s => s.buf.num == s.buf.cap } := fun q => absurd (q.isEmpty sE gE) (by decide +kernel)
theorem isEmpty_wrong3 : ¬ Law { F0 with isEmpty := fun s => s.buf.num != 0 } := fun q => absurd (q.isEmpty sE gE) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W s => (1, fini_ W s) } := fun q => absurd (q.clear W0 s3 g3) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun _ s => (0, s) } := fun q => absurd (q.clear W0 s3 g3) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun _ s => (0, { s with buf := { s.buf with num := 0, get := 0, put := 0 } }) } := fun q => absurd (q.clear W0 s3 g3) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W s => (0, fini_ { W with eff := fun _ s => s } s) } := fun q => absurd (q.clear W0 s3 g3) (by decide +kernel)
theorem dealloc_wrong1 : ¬ Law { F0 with dealloc := fun W o s => dealloc_ W o { s with weak := none } } := fun q => absurd (q.dealloc (W0) 70 { s3 with weak := some 1 } g3) (by decide +kernel)
theorem dealloc_wrong2 : ¬ Law { F0 with dealloc := fun W o s => W.eff (.decref (W.typeOf o)) (W.eff (.tpFree (W.typeOf o) o) (clear_ W (W.eff (.clearWeak o) (W.eff (.untrack o) s))).2) } := fun q => absurd (q.dealloc (W0) 70 { s3 with weak := some 1 } g3) (by decide +kernel)
theorem dealloc_wrong3 : ¬ Law { F0 with dealloc := fun W o s => dealloc_ { W with eff := fun e s => if e = .untrack o then s else W.eff e s } o s } := fun q => absurd (q.dealloc (W0) 70 { s3 with weak := some 1 } g3) (by decide +kernel)
theorem dealloc_wrong4 : ¬ Law { F0 with dealloc := fun W o s => dealloc_ { W with eff := fun e s => if e = .decref (W.typeOf o) then s else W.eff e s } o s } := fun q => absurd (q.dealloc (W0) 70 { s3 with weak := some 1 } g3) (by decide +kernel)
theorem dealloc_wrong5 : ¬ Law { F0 with dealloc := fun W o s => W.eff (.decref (W.typeOf o)) (W.eff (.tpFree (W.typeOf o) o) (W.eff (.clearWeak o) (W.eff (.untrack o) s))) } := fun q => absurd (q.dealloc (W0) 70 { s3 with weak := some 1 } g3) (by decide +kernel)
theorem new_wrong1 : ¬ Law { F0 with new := fun W c s => (some 77, (new_ W c s).2) } := fun q => absurd (q.new wNoMem 3 sE) (by decide +kernel)
theorem new_wrong2 : ¬ Law { F0 with new := fun W c s => new_ { W with eff := fun _ s => s } c s } := fun q => absurd (q.new wNoMem 3 sE) (by decide +kernel)
theorem new_wrong3 : ¬ Law { F0 with new := fun W c s => new_ { W with alloc := fun t _ s => W.alloc t 8 s } c s } := fun q => absurd (q.new W0 3 sE) (by decide +kernel)
theorem new_wrong4 : ¬ Law { F0 with new := fun W c s => match new_ W c s with | (r, s) => (r, { s with weak := some 0 }) } := fun q => absurd (q.new W0 3 sE) (by decide +kernel)
theorem new_wrong5 : ¬ Law { F0 with new := fun W c s => W.alloc c 0 s } := fun q => absurd (q.new W0 3 sE) (by decide +kernel)
theorem handoff_wrong1 : ¬ Law { F0 with handoff := fun W x p m s => match handoff_ W x p m s with | (r, t) => (r, { t with waiting := s.waiting }) } := fun q => absurd (q.handoff W0 1 (some 7) false sW) (by decide +kernel)
theorem handoff_wrong2 : ¬ Law { F0 with handoff := fun W x p m s => match handoff_ W x p m s with | (r, t) => (r, { t with waiting := p.isSome }) } := fun q => absurd (q.handoff W0 1 (some 7) false sW) (by decide +kernel)
theorem handoff_wrong3 : ¬ Law { F0 with handoff := fun _ _ p m s => (p.isSome, { s with waiting := m }) } := fun q => absurd (q.handoff W0 1 (some 7) false sW) (by decide +kernel)
theorem handoff_wrong4 : ¬ Law { F0 with handoff := fun W x p m s => (true, (handoff_ W x p m s).2) } := fun q => absurd (q.handoff W0 1 none false sW) (by decide +kernel)
theorem handoff_wrong5 : ¬ Law { F0 with handoff := fun W x p m s => match handoff_ W x p m s with | (r, t) => (!r, t) } := fun q => absurd (q.handoff W0 1 none false sW) (by decide +kernel)
theorem put_wrong1 : ¬ Law { F0 with put := fun W x b t s => match bufPut_ W x s with | (r, s) => (!decide (r < 0), s) } := fun q => absurd (q.put W0 9 1 0 sW gW) (by decide +kernel)
theorem put_wrong2 : ¬ Law { F0 with put := fun W x b t s => match put_ W x 0 0 s with | (r, s) => (r, (bufPut_ W x s).2) } := fun q => absurd (q.put W0 9 1 0 sW gW) (by decide +kernel)
theorem put_wrong3 : ¬ Law { F0 with put := fun W x b t s => if s.waiting then (true, (handoff_ W x (W.unpark s.rest).1.1 (W.unpark s.rest).1.2 { s with rest := (W.unpark s.rest).2 }).2) else put_ W x 0 0 s } := fun q => absurd (q.put wNobody 9 1 0 sW gW) (by decide +kernel)
theorem put_wrong4 : ¬ Law { F0 with put := fun W x b t s => match put_ W x 0 0 s with | (r, t) => (r, { t with waiting := s.waiting }) } := fun q => absurd (q.put wNobody 9 1 0 sW gW) (by decide +kernel)
theorem put_wrong5 : ¬ Law { F0 with put := fun W x b t s => (true, (put_ W x 0 0 s).2) } := fun q => absurd (q.put wNoMem 9 1 0 s8 g8) (by decide +kernel)
theorem put_wrong6 : ¬ Law { F0 with put := fun W x b t s => (false, (put_ W x 0 0 s).2) } := fun q => absurd (q.put W0 9 1 0 sW gW) (by decide +kernel)
theorem putNowait_wrong1 : ¬ Law { F0 with putNowait := fun W o x s => match bufPut_ W x s with | (r, s) => (!decide (r < 0), s) } := fun q => absurd (q.putNowait W0 0 9 sW gW) (by decide +kernel)
theorem putNowait_wrong2 : ¬ Law { F0 with putNowait := fun W o x s => match put_ W x 0 0 s with | (r, s) => (r, (bufPut_ W x s).2) } := fun q => absurd (q.putNowait W0 0 9 sW gW) (by decide +kernel)
theorem putNowait_wrong3 : ¬ Law { F0 with putNowait := fun W o x s => if s.waiting then (true, (handoff_ W x (W.unpark s.rest).1.1 (W.unpark s.rest).1.2 { s with rest := (W.unpark s.rest).2 }).2) else put_ W x 0 0 s } := fun q => absurd (q.putNowait wNobody 0 9 sW gW) (by decide +kernel)
theorem putNowait_wrong4 : ¬ Law { F0 with putNowait := fun W o x s => match put_ W x 0 0 s with | (r, t) => (r, { t with waiting := s.waiting }) } := fun q => absurd (q.putNowait wNobody 0 9 sW gW) (by decide +kernel)
theorem putNowait_wrong5 : ¬ Law { F0 with putNowait := fun W o x s => (true, (put_ W x 0 0 s).2) } := fun q => absurd (q.putNowait wNoMem 0 9 s8 g8) (by decide +kernel)
theorem putNowait_wrong6 : ¬ Law { F0 with putNowait := fun W o x s => (false, (put_ W x 0 0 s).2) } := fun q => absurd (q.putNowait W0 0 9 sW gW) (by decide +kernel)
theorem put_wrong7 : ¬ Law { F0 with put := fun W x b t s => if b = 0 then (false, s.raise (.value "full")) else put_ W x b t s } := fun q => absurd (q.put W0 9 0 0 s8 g8) (by decide +kernel)
theorem put_wrong8 : ¬ Law { F0 with put := fun W x b t s => if W.isNone t then put_ W x b t s else match W.fromSeconds t 1 s with | (_, s) => put_ W x b t s } := fun q => absurd (q.put W0 9 1 60 s3 g3) (by decide +kernel)
theorem putNowait_wrong7 : ¬ Law { F0 with putNowait := fun W _ x s => if s.buf.num = s.buf.cap then (false, s.raise (.value "full")) else put_ W x 0 0 s } := fun q => absurd (q.putNowait W0 0 9 s8 g8) (by decide +kernel)
theorem emptyError_wrong1 : ¬ Law { F0 with emptyError := fun W c s => (none, s.raise (.none_ (W.emptyOf (W.stateOf c) s.rest))) } := fun q => absurd (q.emptyError W0 1 sE) (by decide +kernel)
theorem emptyError_wrong2 : ¬ Law { F0 with emptyError := fun W c s => (some c, (emptyError_ W c s).2) } := fun q => absurd (q.emptyError W0 1 sE) (by decide +kernel)
theorem emptyError_wrong3 : ¬ Law { F0 with emptyError := fun _ _ s => (none, s) } := fun q => absurd (q.emptyError W0 1 sE) (by decide +kernel)
theorem emptyError_wrong4 : ¬ Law { F0 with emptyError := fun _ _ s => (none, s.raise (.value "Empty")) } := fun q => absurd (q.emptyError W0 1 sE) (by decide +kernel)
theorem get_wrong1 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with fromSeconds := fun o _ => W.fromSeconds o 0 } n c b t s } := fun q => absurd (q.get W0 3 1 1 60 sE kept0 gE) (by decide +kernel)
theorem get_wrong2 : ¬ Law { F0 with get := fun W n c b t s => get_ W n c b 0 s } := fun q => absurd (q.get W0 3 1 1 60 sE kept0 gE) (by decide +kernel)
theorem get_wrong3 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with fromSeconds := fun o k s => match W.fromSeconds o k s with | (v, s) => (v.map fun v => if v = 0 then -1 else v, s) } n c b t s } := fun q => absurd (q.get W0 3 1 1 50 sE kept0 gE) (by decide +kernel)
theorem get_wrong4 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with fromSeconds := fun o k s => match W.fromSeconds o k s with | (v, s) => (v.map fun v => if v < 0 then 0 else v, s) } n c b t s } := fun q => absurd (q.get W0 3 1 1 40 s3 kept0 g3) (by decide +kernel)
theorem get_wrong5 : ¬ Law { F0 with get := fun W n c b t s => (get_ W n c b t s).map fun r => (r.1, if r.2.exc = some (.value "'timeout' must be a non-negative number") then r.2.raise (.value "timeout value must be a non-negative number") else r.2) } := fun q => absurd (q.get W0 3 1 1 40 s3 kept0 g3) (by decide +kernel)
theorem get_wrong6 : ¬ Law { F0 with get := fun W n c b t s => get_ W n c 1 t s } := fun q => absurd (q.get W0 3 1 0 40 sE kept0 gE) (by decide +kernel)
theorem get_wrong7 : ¬ Law { F0 with get := fun W n c b t s => if view s.buf = [] then get_ W n c b t s else some (bufGet_ W s) } := fun q => absurd (q.get W0 3 1 1 40 s3 kept0 g3) (by decide +kernel)
theorem get_wrong8 : ¬ Law { F0 with get := fun W n c b t s => get_ W n c b 0 s } := fun q => absurd (q.get wNoTime 3 1 1 60 s3 keptNoTime g3) (by decide +kernel)
theorem get_wrong9 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with deadlineInit := fun t r => (t, r) } n c b t s } := fun q => absurd (q.get W0 3 1 1 60 sE kept0 gE) (by decide +kernel)
theorem get_wrong10 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with deadlineGet := fun d r => (d, (W.deadlineGet d r).2) } n c b t s } := fun q => absurd (q.get W0 3 1 1 60 sE kept0 gE) (by decide +kernel)
theorem get_wrong11 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with deadlineGet := fun d r => match W.deadlineGet d r with | (v, r) => (max v 0, r) } n c b t s } := fun q => absurd (q.get W0 3 1 1 52 sE kept0 gE) (by decide +kernel)
theorem get_wrong12 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with park := fun e ns d s => W.park e ns d { s with waiting := false } } n c b t s } := fun q => absurd (q.get W0 3 1 1 0 sE kept0 gE) (by decide +kernel)
theorem get_wrong13 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with park := fun e ns _ s => W.park e ns false s } n c b t s } := fun q => absurd (q.get W0 3 1 1 0 sE kept0 gE) (by decide +kernel)
theorem get_wrong14 : ¬ Law { F0 with get := fun W n c b t s => (get_ W n c b t s).map fun r => (none, r.2) } := fun q => absurd (q.get wGiven 3 1 1 0 sE keptGiven gE) (by decide +kernel)
theorem get_wrong15 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with pending := fun s => (0, s) } n c b t s } := fun q => absurd (q.get wRaises 3 1 1 0 sE keptRaises gE) (by decide +kernel)
theorem get_wrong16 : ¬ Law { F0 with get := fun W n c b t s => (get_ W n c b t s).map fun r => (none, r.2.raise (.none_ (some 112))) } := fun q => absurd (q.get wRaises 3 1 1 0 sE keptRaises gE) (by decide +kernel)
theorem get_wrong17 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with park := fun e ns d s => match W.park e ns d s with | ((.intr, x), s) => ((.timeout, x), s) | r => r } n c b t s } := fun q => absurd (q.get (wAgain .intr) 3 1 1 0 sE (keptAgain _) gE) (by decide +kernel)
theorem get_wrong18 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with park := fun e ns d s => match W.park e ns d s with | ((.again, x), s) => ((.timeout, x), s) | r => r } n c b t s } := fun q => absurd (q.get (wAgain .again) 3 1 1 0 sE (keptAgain _) gE) (by decide +kernel)
theorem get_wrong19 : ¬ Law { F0 with get := fun W n c b t s => get_ { W with park := fun e ns d s => match W.park e ns d s with | ((.timeout, x), s) => ((.again, x), s) | r => r } n c b t s } := fun q => absurd (q.get (wAgain .timeout) 3 1 1 0 sE (keptAgain _) gE) (by decide +kernel)
theorem get_wrong20 : ¬ Law { F0 with get := fun W n c b t s => if s.buf.num = 1 then some (none, s) else get_ W n c b t s } := fun q => absurd (q.get W0 3 1 1 0 (st ⟨1, 0, 8, 1, some 50, some 4 :: List.replicate 7 none⟩) kept0 (by decide)) (by decide +kernel)
theorem getNowait_wrong1 : ¬ Law { F0 with getNowait := fun W n o c s => get_ W n c 1 o s } := fun q => absurd (q.getNowait W0 3 0 1 sE kept0 gE) (by decide +kernel)
theorem getNowait_wrong2 : ¬ Law { F0 with getNowait := fun _ _ _ _ s => some (none, s) } := fun q => absurd (q.getNowait W0 3 0 1 sE kept0 gE) (by decide +kernel)
theorem getNowait_wrong3 : ¬ Law { F0 with getNowait := fun W _ _ c s => some (emptyError_ W (c + 1) s) } := fun q => absurd (q.getNowait W0 3 0 1 sE kept0 gE) (by decide +kernel)
theorem getNowait_wrong4 : ¬ Law { F0 with getNowait := fun W n o c s => (get_ W n c 0 o s).map fun r => (some o, r.2) } := fun q => absurd (q.getNowait W0 3 0 1 sE kept0 gE) (by decide +kernel)
theorem getNowait_wrong5 : ¬ Law { F0 with getNowait := fun W _ _ c s => some (emptyError_ W c s) } := fun q => absurd (q.getNowait W0 3 0 1 s3 kept0 g3) (by decide +kernel)
theorem empty_wrong1 : ¬ Law { F0 with empty := fun s => 1 - empty_ s } := fun q => absurd (q.empty sE gE) (by decide +kernel)
theorem empty_wrong2 : ¬ Law { F0 with empty := fun s => s.buf.num } := fun q => absurd (q.empty sE gE) (by decide +kernel)
theorem empty_wrong3 : ¬ Law { F0 with empty := fun _ => 0 } := fun q => absurd (q.empty sE gE) (by decide +kernel)
theorem qsize_wrong1 : ¬ Law { F0 with qsize := fun s => s.buf.cap } := fun q => absurd (q.qsize s3 g3) (by decide +kernel)
theorem qsize_wrong2 : ¬ Law { F0 with qsize := fun s => s.buf.num - 1 } := fun q => absurd (q.qsize s3 g3) (by decide +kernel)
theorem qsize_wrong3 : ¬ Law { F0 with qsize := fun s => s.buf.put - s.buf.get } := fun q => absurd (q.qsize s3 g3) (by decide +kernel)
theorem sizeof_wrong1 : ¬ Law { F0 with sizeof := fun _ => 72 } := fun q => absurd (q.sizeof s3) (by decide +kernel)
theorem sizeof_wrong2 : ¬ Law { F0 with sizeof := fun s => 72 + 8 * s.buf.num } := fun q => absurd (q.sizeof s3) (by decide +kernel)
theorem sizeof_wrong3 : ¬ Law { F0 with sizeof := fun s => 72 + s.buf.cap } := fun q => absurd (q.sizeof s3) (by decide +kernel)
theorem sizeof_wrong4 : ¬ Law { F0 with sizeof := fun s => 88 + 8 * s.buf.cap } := fun q => absurd (q.sizeof s3) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { F0 with exec := fun W m s => exec_ { W with newExc := fun _ d => W.newExc "queue.Empty" d } m s } := fun q => absurd (q.exec W0 1 sE) (by decide +kernel)
theorem exec_wrong2 : ¬ Law { F0 with exec := fun W m s => exec_ { W with addObject := fun m _ => W.addObject m "_Empty" } m s } := fun q => absurd (q.exec W0 1 sE) (by decide +kernel)
theorem exec_wrong3 : ¬ Law { F0 with exec := fun W m s => exec_ { W with setType := fun _ _ r => r } m s } := fun q => absurd (q.exec W0 1 sE) (by decide +kernel)
theorem exec_wrong4 : ¬ Law { F0 with exec := fun W m s => exec_ { W with setEmpty := fun _ _ r => r } m s } := fun q => absurd (q.exec W0 1 sE) (by decide +kernel)
theorem exec_wrong5 : ¬ Law { F0 with exec := fun W m s => (1, (exec_ W m s).2) } := fun q => absurd (q.exec W0 1 sE) (by decide +kernel)
theorem exec_wrong6 : ¬ Law { F0 with exec := fun W m s => exec_ { W with addObject := fun m n o s => (0, (W.addObject m n o s).2) } m s } := fun q => absurd (q.exec { W0 with addObject := fun _ _ _ s => (-1, s) } 1 sE) (by decide +kernel)
theorem exec_wrong7 : ¬ Law { F0 with exec := fun W m s => exec_ { W with addType := fun m o s => (0, (W.addType m o s).2) } m s } := fun q => absurd (q.exec { W0 with addType := fun _ _ s => (-1, s) } 1 sE) (by decide +kernel)
theorem exec_wrong8 : ¬ Law { F0 with exec := fun W m s => (0, (exec_ W m s).2) } := fun q => absurd (q.exec { W0 with fromSpec := fun _ _ s => (none, s) } 1 sE) (by decide +kernel)
theorem exec_wrong9 : ¬ Law { F0 with exec := fun W m s => (0, (exec_ W m s).2) } := fun q => absurd (q.exec { W0 with newExc := fun _ _ _ _ s => (none, s) } 1 sE) (by decide +kernel)
theorem pyInit_wrong1 : ¬ Law { F0 with pyInit := fun _ s => (none, s) } := fun q => absurd (q.pyInit W0 sE) (by decide +kernel)
theorem pyInit_wrong2 : ¬ Law { F0 with pyInit := fun W s => ((W.defInit s).1, s) } := fun q => absurd (q.pyInit W0 sE) (by decide +kernel)
theorem pyInit_wrong3 : ¬ Law { F0 with pyInit := fun W s => W.defInit (W.defInit s).2 } := fun q => absurd (q.pyInit W0 sE) (by decide +kernel)

/-! Several threads -/
def B0 : World Nat (Lot Nat Log) where
  calloc _ _ r := (none, r)
  free _ r := r
  eff _ s := s
  alloc _ _ s := (none, s)
  typeOf o := o
  stateOf m := m
  moduleOf c := c
  emptyOf _ _ := none
  setEmpty _ _ r := r
  setType _ _ r := r
  isNone _ := true
  fromSeconds _ _ s := (none, s)
  deadlineInit _ r := (0, r)
  deadlineGet _ r := (0, r)
  park _ _ _ s := ((.timeout, none), s)
  unpark r := ((none, false), r)
  store _ _ r := r
  pending s := (0, s)
  newExc _ _ _ _ s := (none, s)
  addObject _ _ _ s := (0, s)
  fromSpec _ _ s := (none, s)
  addType _ _ s := (0, s)
  defInit s := (none, s)
def s0 : St Nat (Lot Nat Log) := ⟨none, false, ⟨0, 0, 8, 0, some 50, List.replicate 8 none⟩, none, ⟨[], [], [], false, []⟩⟩
theorem thread_wrong {F : Steps} (q : ThreadsFor F) (events : List (Event Nat)) : let e := events.foldl (happen F (lotWorld W0 B0) 1 0) s0
    e.rest.got.map (·.2) ++ view e.buf = e.rest.kept ∧ (e.rest.line ≠ [] → view e.buf = [] ∧ e.waiting = true) :=
  have k := q Nat Log W0 B0 1 0 events s0 (by decide) (by decide) rfl rfl rfl
  ⟨k.2.1, k.2.2.1⟩
theorem threads_wrong1 : ¬ ThreadsFor { steps with put := fun W x _ _ s => match bufPut_ W x s with | (r, s) => (!decide (r < 0), s) } := fun q => absurd (thread_wrong q [.pass 1 1 0, .put 5]) (by decide +kernel)
theorem threads_wrong2 : ¬ ThreadsFor { steps with put := fun W x b t s => match put_ W x b t s with | (r, s) => (r, (bufPut_ W x s).2) } := fun q => absurd (thread_wrong q [.pass 1 1 0, .put 5]) (by decide +kernel)
theorem threads_wrong3 : ¬ ThreadsFor { steps with pass := fun W c b e s => if s.buf.num = 2 then (.ends (slot s.buf.items (s.buf.put - 1)), { s with buf := { s.buf with items := s.buf.items.set (s.buf.put - 1) none, put := s.buf.put - 1, num := s.buf.num - 1 } }) else pass_ W c b e s } := fun q => absurd (thread_wrong q [.put 5, .put 6, .pass 1 1 0]) (by decide +kernel)
theorem threads_wrong4 : ¬ ThreadsFor { steps with pass := fun W c b e s => match pass_ W c b e s with | (r, t) => (r, { t with waiting := s.waiting }) } := fun q => absurd (thread_wrong q [.pass 1 1 0]) (by decide +kernel)
theorem threads_wrong5 : ¬ ThreadsFor { steps with pass := fun _ _ _ _ s => (.parks (-1), { s with waiting := true }) } := fun q => absurd (thread_wrong q [.put 5, .pass 1 1 0]) (by decide +kernel)

end PyLean.CoreLibs.Qsm
