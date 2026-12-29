import PyLean.TextLibs.Ut.UtilLists

/-! Lib/unittest/_log.py, CPython 3.15.2, with its laws: the handler that keeps the records, and the context of assertLogs and assertNoLogs. `c` is the name of the class of self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- `x.append(v)` for what is under the name n of the state; e is the exception when it is not there. A list gets the member; a tuple, a text and the like have no append; another object is asked for its own. -/
def appendTo (n : String) (e : X) (v : V) : M Unit := do
  let d ← heldM n e
  match listOf d with
  | some l => setIn n (V.list (l ++ [v]))
  | none => do let _ ← callV (← readK d "append") [v]; return ()
def AppendTo {β : Type} (n : String) (e : X) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Held s n e y fun d => (∀ l, listOf d = some l → K (s.putIn (cs n) (V.list (l ++ [v])))) ∧
  (listOf d = none → ReadK d "append" w s y fun f s => Called f [v] [] w s y fun _ s => K s)
theorem appendTo_iff {β : Type} {n e v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : AppendTo n e v w s y K ↔ y = Then (appendTo n e v w s) k := by
  unfold AppendTo appendTo; rw [bind_run, then_then]; refine held_iff fun d => ?_; rw [opt_iff]; cases listOf d with
  | some l => exact h _
  | none => dsimp only; simp only [bind_run, then_then, pure_run, then_ok]; exact readK_iff fun _ _ => called_iff fun _ _ => h _
/-- An attribute that the class has too, with the value d -/
def orClass (n : String) (d : V) : M V := fun _ s => (.ok ((s.attrs (cs n)).getD d), s)
def OrClass (s : S) (n : String) (d : V) (K : V → Prop) : Prop := (∀ v, s.attrs (cs n) = some v → K v) ∧ (s.attrs (cs n) = none → K d)
theorem orClass_iff {β : Type} {n d w} {s : S} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : OrClass s n d K ↔ y = Then (orClass n d w s) k := by
  unfold OrClass orClass; rw [opt_iff]; cases s.attrs (cs n) <;> exact h _
/-- `v[:]`: a new list for a list; a text or a tuple is the same one; another object is asked. -/
def copyM (v : V) : M V := match listOf v with
  | some l => newM 0 (V.list l)
  | none => match seqU v with
    | some _ => return v
    | none => if plain v = true then raise (noItemX v) else call "[:]" [v, .none, .none]
def Copied {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, listOf v = some l → K (newV s 0 (V.list l)) s) ∧
  (listOf v = none → (∀ l, seqU v = some l → K v s) ∧ (seqU v = none → (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[:]" [v, .none, .none] s) y K)))
theorem copied_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Copied v w s y K ↔ y = Then (copyM v w s) k := by
  unfold Copied copyM; rw [opt_iff]; cases listOf v with
  | some l => exact h _ _
  | none =>
    dsimp only; rw [opt_iff]; cases seqU v with
    | some l => exact h _ _
    | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
theorem readP_end {o n w s} {y : R V} : ReadP o n w s y (fun v s => y = (.ok v, s)) ↔ y = readP o n w s := by rw [readP_iff fun _ _ => Iff.rfl, then_pure]
theorem call_end {f a w s} {y : R V} : On (World.ask w f a s) y (fun v s => y = (.ok v, s)) ↔ y = w.ask f a s := by rw [on_iff fun _ _ => Iff.rfl, then_pure]
theorem called_end {f a k w s} {y : R V} : Called f a k w s y (fun v s => y = (.ok v, s)) ↔ y = callV f a k w s := by rw [called_iff fun _ _ => Iff.rfl, then_pure]
macro "utl" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, set_run, setIn_run, newM_run, puts, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' first
  | with_reducible exact readP_end
  | with_reducible exact call_end
  | with_reducible exact called_end
  | with_reducible refine self_iff fun _ => ?_
  | with_reducible refine len_iff fun _ _ => ?_
  | with_reducible refine appendTo_iff fun _ => ?_
  | with_reducible refine orClass_iff fun _ => ?_
  | with_reducible refine copied_iff fun _ _ => ?_
  | ut1))

/-! ### _CapturingHandler (:10-25) -/
/-- The fields records and output of the watcher are the attributes self.watcher.records and self.watcher.output. -/
def handlerInit : M V := do
  let _ ← call "logging.Handler.__init__" [me]
  let r ← newM 0 .nil; let o ← newM 1 .nil
  puts [(cs "self.watcher.records", r), (cs "self.watcher.output", o)]
  return .none
def HandlerInitAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "logging.Handler.__init__" [me] s) y fun _ s => y = (.ok .none, s.put [(cs "self.watcher.records", newV s 0 .nil), (cs "self.watcher.output", newV s 1 .nil)])
theorem handlerInit_iff {u w s y} : HandlerInitAt u w s y ↔ y = handlerInit w s := by unfold HandlerInitAt handlerInit; utl
def emit (c : T) (record : V) : M V := do
  appendTo "self.watcher.records" (noField c "watcher") record
  let m ← call "self.format" [record]
  appendTo "self.watcher.output" (noField c "watcher") m
  return .none
def EmitAt (c : T) (record : V) (w : World) (s : S) (y : R V) : Prop := AppendTo "self.watcher.records" (noField c "watcher") record w s y fun s => On (w.ask "self.format" [record] s) y fun m s => AppendTo "self.watcher.output" (noField c "watcher") m w s y fun s => y = (.ok .none, s)
theorem emit_iff {c r w s y} : EmitAt c r w s y ↔ y = emit c r w s := by unfold EmitAt emit; utl

/-! ### _AssertLogsContext (:28-87) -/
def logsInit (tc name level noLogs formatter : V) : M V := do
  let _ ← ctxInit tc
  set "self.logger_name" name
  if (← truthM level) = true then do set "self.level" (← call "logging._nameToLevel.get" [level, level]) else set "self.level" (.int 20)
  puts [(cs "self.msg", .none), (cs "self.no_logs", noLogs), (cs "self.formatter", formatter)]
  return .none
def logsInitA (tc name level noLogs : V) (formatter : Option V) : M V := logsInit tc name level noLogs (dflt formatter .none)
def LogsInitAt (tc name level noLogs formatter : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (l : V) (s : S) : Prop := y = (.ok .none, (s.put [(cs "self.level", l)]).put [(cs "self.msg", .none), (cs "self.no_logs", noLogs), (cs "self.formatter", formatter)])
  Truth level w ((s.put [(cs "self.test_case", tc)]).put [(cs "self.logger_name", name)]) y fun b s => (b = true → On (w.ask "logging._nameToLevel.get" [level, level] s) y Rest) ∧ (¬b = true → Rest (.int 20) s)
theorem logsInit_iff {a b c d f w s y} : LogsInitAt a b c d f w s y ↔ y = logsInit a b c d f w s := by unfold LogsInitAt logsInit ctxInit; utl
def logFormat : V := st "%(levelname)s:%(name)s:%(message)s"
def logsEnter (c : T) : M V := do
  let is ← call "isinstance" [← sf c "logger_name", cls "logging.Logger"]
  let logger ← (do if (← truthM is) = true then sf c "logger_name" else do call "logging.getLogger" [← sf c "logger_name"] : M V)
  set "self.logger" logger
  let f ← sf c "formatter"
  let formatter ← (do if (← truthM f) = true then return f else do call "logging.Formatter" [← orClass "self.LOGGING_FORMAT" logFormat] : M V)
  let handler ← call "_CapturingHandler" []
  let g ← readP handler "setLevel"
  let _ ← callV g [← sf c "level"]
  let g ← readP handler "setFormatter"
  let _ ← callV g [formatter]
  set "self.watcher" (← readP handler "watcher")
  set "self.old_handlers" (← copyM (← readP logger "handlers"))
  set "self.old_level" (← readP logger "level")
  set "self.old_propagate" (← readP logger "propagate")
  let l ← newM 0 (V.list [handler])
  let _ ← setV logger "handlers" l
  let g ← readP logger "setLevel"
  let _ ← callV g [← sf c "level"]
  let _ ← setV logger "propagate" (.bool false)
  if (← truthM (← sf c "no_logs")) = true then return .none else readP handler "watcher"
/-- The logger, given itself or by its name; then what is done to it -/
def LogsEnterAt (c : T) (w : World) (s : S) (y : R V) : Prop :=
  let Swap (logger handler : V) (s : S) : Prop := ReadP handler "watcher" w s y fun v s => ReadP logger "handlers" w (s.put [(cs "self.watcher", v)]) y fun v s => Copied v w s y fun v s => ReadP logger "level" w (s.put [(cs "self.old_handlers", v)]) y fun v s => ReadP logger "propagate" w (s.put [(cs "self.old_level", v)]) y fun v s =>
    let s := s.put [(cs "self.old_propagate", v)]
    Put logger "handlers" (newV s 0 (V.list [handler])) w s y fun s => ReadP logger "setLevel" w s y fun g s => Self s c "level" y fun l => Called g [l] [] w s y fun _ s => Put logger "propagate" (.bool false) w s y fun s =>
    Self s c "no_logs" y fun n => Truth n w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → ReadP handler "watcher" w s y fun v s => y = (.ok v, s))
  let New (logger formatter : V) (s : S) : Prop := On (w.ask "_CapturingHandler" [] s) y fun handler s => ReadP handler "setLevel" w s y fun g s => Self s c "level" y fun l => Called g [l] [] w s y fun _ s => ReadP handler "setFormatter" w s y fun g s => Called g [formatter] [] w s y fun _ s => Swap logger handler s
  let With (logger : V) (s : S) : Prop := Self (s.put [(cs "self.logger", logger)]) c "formatter" y fun f => Truth f w (s.put [(cs "self.logger", logger)]) y fun b s => (b = true → New logger f s) ∧ (¬b = true → OrClass s "self.LOGGING_FORMAT" logFormat fun t => On (w.ask "logging.Formatter" [t] s) y fun f s => New logger f s)
  Self s c "logger_name" y fun n => On (w.ask "isinstance" [n, cls "logging.Logger"] s) y fun r s => Truth r w s y fun b s => (b = true → Self s c "logger_name" y fun n => With n s) ∧ (¬b = true → Self s c "logger_name" y fun n => On (w.ask "logging.getLogger" [n] s) y With)
theorem logsEnter_iff {c w s y} : LogsEnterAt c w s y ↔ y = logsEnter c w s := by unfold LogsEnterAt logsEnter; utl
/-- `self.logger.n = self.v` -/
def giveBack (c : T) (n v : String) : M Unit := do let x ← sf c v; let l ← sf c "logger"; let _ ← setV l n x; return ()
def GiveBack {β : Type} (c : T) (n v : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c v y fun x => Self s c "logger" y fun l => Put l n x w s y K
theorem giveBack_iff {β : Type} {c n v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : GiveBack c n v w s y K ↔ y = Then (giveBack c n v w s) k := by
  unfold GiveBack giveBack; simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => self_iff fun _ => put_iff fun _ _ => h _
def logsExit (c : T) (excType : V) : M V := do
  giveBack c "handlers" "old_handlers"
  giveBack c "propagate" "old_propagate"
  let g ← readP (← sf c "logger") "setLevel"
  let _ ← callV g [← sf c "old_level"]
  if excType ≠ .none then return .bool false
  else if (← truthM (← sf c "no_logs")) = true then do
    if 0 < (← lenM (← readP (← sf c "watcher") "records")) then do
      let t ← reprM (← readP (← sf c "watcher") "output")
      let _ ← call "self._raiseFailure" [.str (cs "Unexpected logs found: " ++ t)]
      return .none
    else return .none
  else do
    if (← lenM (← readP (← sf c "watcher") "records")) = 0 then do
      let l ← call "logging.getLevelName" [← sf c "level"]
      let n ← readP (← sf c "logger") "name"
      let l ← shown l; let n ← shown n
      let _ ← call "self._raiseFailure" [.str (cs "no logs of level " ++ (l ++ (cs " or higher triggered on " ++ n)))]
      return .none
    else return .none
def LogsExitAt (c : T) (excType : V) (w : World) (s : S) (y : R V) : Prop :=
  let End (s : S) : Prop := y = (.ok .none, s)
  GiveBack c "handlers" "old_handlers" w s y fun s => GiveBack c "propagate" "old_propagate" w s y fun s => Self s c "logger" y fun l => ReadP l "setLevel" w s y fun g s => Self s c "old_level" y fun l => Called g [l] [] w s y fun _ s =>
  (excType ≠ .none → y = (.ok (.bool false), s)) ∧ (¬excType ≠ .none → Self s c "no_logs" y fun n => Truth n w s y fun b s =>
    (b = true → Self s c "watcher" y fun v => ReadP v "records" w s y fun v s => Len v w s y fun n s => (0 < n → Self s c "watcher" y fun v => ReadP v "output" w s y fun v s => Repr v w s y fun t s => On (w.ask "self._raiseFailure" [.str (cs "Unexpected logs found: " ++ t)] s) y fun _ s => End s) ∧ (¬0 < n → End s)) ∧
    (¬b = true → Self s c "watcher" y fun v => ReadP v "records" w s y fun v s => Len v w s y fun n s => (n = 0 → Self s c "level" y fun l => On (w.ask "logging.getLevelName" [l] s) y fun l s => Self s c "logger" y fun g => ReadP g "name" w s y fun n s => Shown l w s y fun l s => Shown n w s y fun n s =>
      On (w.ask "self._raiseFailure" [.str (cs "no logs of level " ++ (l ++ (cs " or higher triggered on " ++ n)))] s) y fun _ s => End s) ∧ (¬n = 0 → End s)))
theorem logsExit_iff {c e w s y} : LogsExitAt c e w s y ↔ y = logsExit c e w s := by
  unfold LogsExitAt logsExit; simp only [bind_run]
  refine giveBack_iff fun _ => giveBack_iff fun _ => ?_
  utl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
