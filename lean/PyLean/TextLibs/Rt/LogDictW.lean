import PyLean.TextLibs.Rt.LogDictH

/-! Wrong functions for `ConfigureHandlerLaw`, and the claim about `handlers` that cannot be iterated over -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Dh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Rt.Li (E)

def errOf (x : Except E α) : Option (String × T) := match x with | .error e => some (e.cls, e.arg) | .ok _ => none
/-- 1 is a handler, 2 is a dict of one; 10 to 13 are a MemoryHandler, a QueueHandler, a class of other handlers and a class that is no listener. The factory raises with the names of its arguments. -/
def w1 : W where
  conv := false
  truth := fun v => v ≠ .none
  repr := fun v => match v with | .s t => cs "'" ++ t ++ cs "'" | .o 8 => cs "('f', 1)" | .o 9 => cs "('f',)" | _ => cs "o"
  tup := fun v => if v = .o 8 then some [.s (cs "f"), .o 1] else if v = .o 9 then some [.s (cs "f")] else none
  fmtAt := fun v => if v = .s (cs "f") then .ok (.o 3) else .error ⟨"KeyError", []⟩
  handAt := fun v => if v = .s (cs "h") then .ok (.o 1) else if v = .s (cs "later") then .ok (.o 2) else .error ⟨"KeyError", []⟩
  isHandler := fun v => v = .o 1
  resolve := fun _ => .error ⟨"ValueError", cs "Cannot resolve"⟩
  custom := fun v => .ok v
  call0 := fun v => .ok v
  tuple := fun v => v
  level := fun v => if v = .s (cs "INFO") then .ok (.o 20) else .error ⟨"ValueError", cs "Unknown level"⟩
  callable := fun v => match v with | .o n => 10 ≤ n | _ => false
  kind := fun v => if v = .o 10 then some .mem else if v = .o 11 then some .queue else some .other
  isType := fun v => match v with | .o n => 10 ≤ n | _ => false
  isListener := fun _ => false
  isDict := fun _ => false
  parens := fun _ => false
  queueLike := fun _ => false
  items := fun v => if v = .none then ([], some ⟨"TypeError", cs "'NoneType' object is not iterable"⟩) else ([v], none)
  list := fun _ => .o 7
  props := fun _ => []
  ident := fun t => t.all fun c => c ≠ 45
  make := fun _ kw => .error ⟨"Args", kw.flatMap (·.1)⟩
  act := fun _ _ => .ok ()
/-- The factory accepts everything. -/
def w2 : W := { w1 with make := fun _ _ => .ok 0 }
/-- The factory knows strm, not stream. -/
def w3 : W := { w1 with make := fun _ kw => if (get (cs "stream") kw).isSome then .error ⟨"TypeError", cs "unexpected keyword argument 'stream'"⟩ else if (get (cs "strm") kw).isSome then .ok 1 else .ok 0 }
theorem out {f : Fn} (H : ConfigureHandlerLaw f) (w : W) (c : D) (nd : (c.map (·.1)).Nodup) : (f w c).1 = (configureHandler w c).1 := ((H w c nd).1).trans (outcome w c nd).symm

/-- class goes before '()' -/
theorem confH_wrong1 : ¬ ConfigureHandlerLaw fun w c => configureHandler w (if (get (cs "class") c).isSome then del (cs "()") c else c) := fun H => by
  have := congrArg errOf (out H w1 [(cs "()", .o 12), (cs "class", .o 12)] (by decide)); revert this; decide
/-- the level is checked before the handler is made -/
theorem confH_wrong2 : ¬ ConfigureHandlerLaw fun w c => match get (cs "level") c with
    | some v => (match w.level v with | .error e => (.error e, c) | .ok _ => configureHandler w c)
    | none => configureHandler w c := fun H => by
  have := congrArg errOf (out H w1 [(cs "class", .o 12), (cs "level", .s (cs "x"))] (by decide)); revert this; decide
/-- arguments whose names are no identifiers are passed over -/
theorem confH_wrong3 : ¬ ConfigureHandlerLaw fun w c => configureHandler w (c.filter fun p => p.1 ∈ [cs "()", cs "."] ∨ w.ident p.1 = true) := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 12), (cs "a-b", .none)] (by decide)); revert this; decide
/-- the dict is not restored for a target that comes later -/
theorem confH_wrong4 : ¬ ConfigureHandlerLaw fun w c => match configureHandler w c with | (.error e, _) => (.error e, base c) | r => r := fun H => by
  have := (H w1 [(cs "class", .o 10), (cs "target", .s (cs "later"))] (by decide)).2.1 (by decide) (.call (.o 10)) rfl (fun v h => nomatch ((show get (cs "flushLevel") [(cs "class", V.o 10), (cs "target", V.s (cs "later"))] = none by decide).symm.trans h)) (.s (cs "later")) (.o 2) rfl rfl rfl (cs "class")
  revert this; decide
/-- the second try is without the stream -/
theorem confH_wrong5 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with make := fun f kw => w.make f (del (cs "strm") kw) } c := fun H => by
  have := congrArg (·.toOption) (out H w3 [(cs "class", .o 12), (cs "stream", .o 5)] (by decide)); revert this; decide
/-- a formatter that is not there is passed over -/
theorem confH_wrong6 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with fmtAt := fun v => match w.fmtAt v with | .error _ => .ok .none | x => x } c := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 12), (cs "formatter", .s (cs "g"))] (by decide)); revert this; decide
/-- a class that is no QueueListener is taken for the listener -/
theorem confH_wrong7 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with isListener := fun _ => true } c := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 11), (cs "listener", .o 13)] (by decide)); revert this; decide
/-- a QueueHandler is made as every other class: its handlers stay names -/
theorem confH_wrong8 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with kind := fun v => match w.kind v with | some .queue => some .other | x => x } c := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 11), (cs "handlers", .s (cs "x"))] (by decide)); revert this; decide

/-- the repr of the value is in every message, also for a tuple (the function of the note) -/
theorem confH_wrong9 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with tup := fun _ => none } c := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 12), (cs "formatter", .o 8)] (by decide)); revert this; decide
/-- a tuple with one member is shown as a tuple -/
theorem confH_wrong10 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with tup := fun v => match w.tup v with | some [_] => none | x => x } c := fun H => by
  have := congrArg errOf (out H w2 [(cs "class", .o 11), (cs "queue", .o 9)] (by decide)); revert this; decide
/-- the handlers before the point where the iterable raises are taken -/
theorem confH_wrong11 : ¬ ConfigureHandlerLaw fun w c => configureHandler { w with items := fun v => ((w.items v).1, none) } c := fun H => by
  have := congrArg (·.toOption) (out H w2 [(cs "class", .o 11), (cs "handlers", .none)] (by decide)); revert this; decide

/-- If the value of handlers for a QueueHandler cannot be iterated over (None, a number), the error is the ValueError of the code: Unable to set required handler. -/
def HandlersErrorIsValueError : Prop := ∀ (w : W) (c : D) (fac : Fac) (v : V) (e : E), (c.map (·.1)).Nodup → fmE w c = [] → factoryOf w c = .ok (fac, .queue) → convE [(cs "queue", convQueue w), (cs "listener", convListener w)] c = [] →
  get (cs "handlers") c = some v → w.items v = ([], some e) → ∃ e', (configureHandler w c).1 = .error e' ∧ e'.cls = "ValueError"
theorem handlersErrorIsValueError_refuted : ¬ HandlersErrorIsValueError := fun H => by
  obtain ⟨e, h, k⟩ := H w2 [(cs "class", .o 11), (cs "handlers", .none)] (.queueH (.o 11)) .none _ (by decide) (by decide) rfl (by decide) rfl rfl
  have g := congrArg errOf h
  have g' : errOf (configureHandler w2 [(cs "class", .o 11), (cs "handlers", .none)]).1 = some ("UnboundLocalError", unbound.arg) := by decide
  rw [g'] at g; have := congrArg (fun x => x.map (·.1)) g; simp only [errOf, Option.map_some, k] at this; revert this; decide
def ConfigureHandlerLawHere : Prop := ConfigureHandlerLaw configureHandler
end PyLean.TextLibs.Rt.Dh
