import PyLean.TextLibs.Rt.Time

/-! `TimedRotatingFileHandler.doRollover` on actual values: the name of the rotated file, the calls to the outside and their order, and the attributes afterwards -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The outside of `doRollover`: the clock (a float), the two calendars, `computeRollover` and `rotation_filename` as functions, which files are there, what `getFilesToDelete` gives when the calls so far were made, and which calls raise -/
structure DoW where
  now : Int × Int
  loc : Int → Stamp
  gm : Int → Stamp
  roll : List V → Int → Int
  name : T → T
  exists_ : T → Bool
  old : List V → List T
  bad : String → List V → Option V
def oldM (w : DoW) : Mv V := fun s => match s.heap 7 "log" with | some (.lst l) => (.ok (.lst ((w.old l).map .str)), s) | _ => (.error (.exc "unmodelled" []), s)
theorem oldM_run (w : DoW) {s : St} {l : List V} (h : s.heap 7 "log" = some (.lst l)) : oldM w s = (.ok (.lst ((w.old l).map .str)), s) := by unfold oldM; rw [h]
def doT (w : DoW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "time.time()", [] => some (pure (flo w.now.1 w.now.2))
  | "int(_)", [.clo "float" [.int n, .int d]] => some (pure (.int (n.tdiv d)))
  | "time.gmtime(_)", [.int t] => some (pure (w.gm t).v)
  | "time.localtime(_)", [.int t] => some (pure (w.loc t).v)
  | "_[_]", [.tup l, .int (-1)] => some (pure (l.getLast?.getD .none))
  | "time.strftime(_, _)", [.str f, t] => some (strftimeM f t)
  | "_.rotation_filename(_)", [_, .str t] => some (pure (.str (w.name t)))
  | "_.computeRollover(_)", [k, .int t] => some do return .int (w.roll (← rollArgs k) t)
  | "os.path.exists(_)", [.str f] => some (pure (.bool (w.exists_ f)))
  | "_.close()", [f] => some (out w.bad "close" [f] .none)
  | "_.rotate(_, _)", [_, a, b] => some (out w.bad "rotate" [a, b] .none)
  | "_.getFilesToDelete()", [_] => some (oldM w)
  | "os.remove(_)", [f] => some (out w.bad "remove" [f] .none)
  | "_._open()", [_] => some (out w.bad "open" [] (.name "opened"))
  | _, _ => none
rtable doT
abbrev Wdo (w : DoW) : World St V := vW (also (doT w) base) cmps
/-- The fields of the start of the interval that ends: `t` seconds in UTC, or in local time; there, when the summer time holds now and did not hold then, one hour more, and one hour less in the other case -/
def Start (w : DoW) (utc : Bool) (t now : Int) (r : Stamp) : Prop :=
  (utc = true ∧ r = w.gm t) ∨ utc = false ∧ (((w.loc now).dst = (w.loc t).dst ∧ r = w.loc t) ∨ ((w.loc now).dst = true ∧ (w.loc t).dst = false ∧ r = w.loc (t + 3600)) ∨ ((w.loc now).dst = false ∧ (w.loc t).dst = true ∧ r = w.loc (t - 3600)))
/-- `doRollover()`: the new name is what `rotation_filename` gives for the base name, a dot and the start of the interval that ends (`rolloverAt - interval`), written in the format `suffix`. `rolloverAt` becomes what `computeRollover` gives for the time now in whole seconds. If a file of the new name is there, nothing else happens. Otherwise the calls are, in this order: the open stream is closed; the base file is rotated to the new name; for a `backupCount` above 0 each file that `getFilesToDelete` gives after that is removed, in its order; and without `delay` the file is opened. The first call that raises ends it, with its exception. `stream` is then the new stream, or None if none was opened, and the old one only if its close raised. No other attribute changes. -/
def DoLaw (f : DoW → Nat → V → Mv Unit) : Prop := ∀ (w : DoW) (s : St) (n k : Nat) (base when_ : T) (at_ : V) (suffix : List Piece) (utc delay opened : Bool) (i r b : Int) (l : List V) (start : Stamp), (∀ L, (w.old L).length < n) →
  let get := s.heap k
  let now := w.now.1.tdiv w.now.2
  s.heap 7 "log" = some (.lst l) → get "baseFilename" = some (.str base) → get "suffix" = some (.str (suffix.flatMap (·.src))) → get "utc" = some (.bool utc) → get "delay" = some (.bool delay) → get "interval" = some (.int i) → get "rolloverAt" = some (.int r) → get "backupCount" = some (.int b) →
  get "stream" = some (if opened = true then .name "stream" else .none) → get "when" = some (.str when_) → get "atTime" = some at_ → (∀ p ∈ suffix, p.plain) → Start w utc (r - i) now start → start.ok →
  let done := f w n (.obj k) s
  ∃ t, Written start (suffix.flatMap (·.src)) t ∧
  let new := w.name (base ++ cs "." ++ t)
  let first := (if opened = true then [("close", [V.name "stream"])] else []) ++ [("rotate", [V.str base, .str new])]
  let gone := if 0 < b then (w.old (l ++ first.map fun c => .tup (.str (cs c.1) :: c.2))).map fun f => ("remove", [V.str f]) else []
  let made := if w.exists_ new = true then ([], none) else callsOf w.bad none (first ++ gone ++ if delay = true then [] else [("open", [])])
  done.1 = (match made.2 with | none => .ok () | some e => .error e) ∧ done.2.heap 7 "log" = some (.lst (l ++ made.1)) ∧
  done.2.heap k "rolloverAt" = some (.int (w.roll [.str when_, .int i, .bool utc, at_, (get "dayOfWeek").getD .none] now)) ∧
  done.2.heap k "stream" = (if w.exists_ new = true ∨ opened = true ∧ (w.bad "close" [V.name "stream"]).isSome = true then get "stream" else if made.2 = none ∧ delay = false then some (.name "opened") else some .none) ∧
  ∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = k ∧ (a = "rolloverAt" ∨ a = "stream")) → done.2.heap j a = s.heap j a
def DoReal : Prop := DoLaw fun w => Lh.timedRollover (Wdo w)
theorem start_run (w : DoW) (s : St) (k : Nat) (utc : Bool) (i r now : Int) (start : Stamp) (h1 : s.heap k "utc" = some (.bool utc)) (h2 : s.heap k "interval" = some (.int i)) (h3 : s.heap k "rolloverAt" = some (.int r)) (h : Start w utc (r - i) now start) :
    Lh.startTuple (Wdo w) (.obj k) (.int now) s = (.ok start.v, s) := by
  have la : ∀ t : Stamp, t.v = .tup [.int t.y, .int t.mo, .int t.d, .int t.h, .int t.mi, .int t.s, .int t.wd, .none, .int (if t.dst = true then 1 else 0)] := fun _ => rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨d, rfl⟩ | ⟨d, e, rfl⟩ | ⟨d, e, rfl⟩⟩
  · unfold Lh.startTuple; vrun [h1, h2, h3]
  · unfold Lh.startTuple Lh.isDst; vrun [h1, h2, h3, la, List.getLast?_cons_cons, List.getLast?_singleton, d]; simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  · unfold Lh.startTuple Lh.isDst; vrun [h1, h2, h3, la, List.getLast?_cons_cons, List.getLast?_singleton, d, e]; rfl
  · unfold Lh.startTuple Lh.isDst; vrun [h1, h2, h3, la, List.getLast?_cons_cons, List.getLast?_singleton, d, e]; rfl
/-- The removals, up to one that raises -/
theorem remove_run (w : DoW) (k : Nat) : ∀ (fs : List T) (n : Nat) (s : St) (l : List V), fs.length < n → s.its k = fs.map .str → s.heap 7 "log" = some (.lst l) →
    ∃ s', forX (Wdo w) (fun _ f => do let _ ← out w.bad "remove" [f] .none; pure ()) (.it k) n () s = (match (callsOf w.bad none (fs.map fun f => ("remove", [V.str f]))).2 with | none => .ok () | some e => .error e, s') ∧
      s'.heap 7 "log" = some (.lst (l ++ (callsOf w.bad none (fs.map fun f => ("remove", [V.str f]))).1)) ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → s'.heap j a = s.heap j a
  | [], n + 1, s, l, _, h, hl => ⟨s, for_nil rfl h, by simpa [callsOf] using hl, fun _ _ _ => rfl⟩
  | f :: fs, n + 1, s, l, hn, h, hl => by
    have e0 : (do let _ ← out w.bad "remove" [.str f] .none; pure () : Mv Unit) (pop s k (fs.map .str)) = (match w.bad "remove" [.str f] with | some e => (.error e, noted (pop s k (fs.map .str)) (.tup [.str (cs "remove"), .str f])) | none => (.ok (), noted (pop s k (fs.map .str)) (.tup [.str (cs "remove"), .str f]))) := by
      cases hb : w.bad "remove" [.str f] <;> vrun [hb]
    rw [for_cons (W := Wdo w) rfl h, e0]
    have hl' : (pop s k (fs.map .str)).heap 7 "log" = some (.lst l) := hl
    simp only [List.map_cons, callsOf]
    cases hb : w.bad "remove" [.str f] with
    | some e => exact ⟨_, rfl, noted_log hl' _, fun j a c => noted_other _ _ j a c⟩
    | none =>
      dsimp only
      obtain ⟨s', a1, a2, a3⟩ := remove_run w k fs n (noted (pop s k (fs.map .str)) (.tup [.str (cs "remove"), .str f])) (l ++ [.tup [.str (cs "remove"), .str f]]) (by simp at hn; omega) (by unfold noted; split <;> simp [pop]) (noted_log hl' _)
      exact ⟨s', a1, by rw [a2]; simp, fun j a c => by rw [a3 j a c, noted_other _ _ j a c]; rfl⟩
theorem close_run (w : DoW) (s : St) (k : Nat) (opened : Bool) (h : s.heap k "stream" = some (if opened = true then .name "stream" else .none)) :
    Lh.closeStream (Wdo w) (.obj k) s = if opened = true then (match w.bad "close" [.name "stream"] with | some e => (.error e, noted s (.tup [.str (cs "close"), .name "stream"])) | none => (.ok (), { noted s (.tup [.str (cs "close"), .name "stream"]) with heap := (noted s (.tup [.str (cs "close"), .name "stream"])).heap.set k "stream" .none })) else (.ok (), s) := by
  unfold Lh.closeStream
  cases opened
  · vrun [h, Bool.false_eq_true, if_false]
  · simp only [if_true] at h; cases hb : w.bad "close" [.name "stream"] <;> vrun [h, hb, show ∀ s, truthM (.name "stream") s = (.ok true, s) from fun _ => rfl]
theorem open_run (w : DoW) (s : St) (k : Nat) (delay : Bool) (h : s.heap k "delay" = some (.bool delay)) :
    Lh.openStream (Wdo w) (.obj k) s = if delay = true then (.ok (), s) else (match w.bad "open" [] with | some e => (.error e, noted s (.tup [.str (cs "open")])) | none => (.ok (), { noted s (.tup [.str (cs "open")]) with heap := (noted s (.tup [.str (cs "open")])).heap.set k "stream" (.name "opened") })) := by
  unfold Lh.openStream
  cases delay
  · cases hb : w.bad "open" [] <;> vrun [h, hb, Bool.false_eq_true, if_false]
  · vrun [h]
/-- From the rotation on, with `stream` None -/
theorem tail_run (w : DoW) (n k : Nat) (base new : T) (delay : Bool) (b : Int) (s : St) (l : List V) (hn : ∀ L, (w.old L).length < n) (hl : s.heap 7 "log" = some (.lst l)) (h1 : s.heap k "delay" = some (.bool delay)) (h2 : s.heap k "backupCount" = some (.int b)) (h3 : s.heap k "stream" = some .none) (h0 : s.heap k "baseFilename" = some (.str base)) :
    let made := callsOf w.bad none ([("rotate", [V.str base, .str new])] ++ (if 0 < b then (w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])).map fun f => ("remove", [V.str f]) else []) ++ if delay = true then [] else [("open", [])])
    ∃ s', (do
        do_ (Wdo w) "_.rotate(_, _)" [.obj k, ← (Wdo w).attr "baseFilename" (.obj k), .str new]
        if (← (Wdo w).test "_ > _" [← (Wdo w).attr "backupCount" (.obj k), .int 0]) = true then over (Wdo w) n (← (Wdo w).call "_.getFilesToDelete()" [.obj k]) () fun _ f => do_ (Wdo w) "os.remove(_)" [f]
        Lh.openStream (Wdo w) (.obj k) : Mv Unit) s = (match made.2 with | none => .ok () | some e => .error e, s') ∧ s'.heap 7 "log" = some (.lst (l ++ made.1)) ∧
      s'.heap k "stream" = (if made.2 = none ∧ delay = false then some (.name "opened") else some .none) ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = k ∧ a = "stream") → s'.heap j a = s.heap j a := by
  dsimp only
  let s1 := noted s (.tup [.str (cs "rotate"), .str base, .str new])
  have l1 : s1.heap 7 "log" = some (.lst (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])) := noted_log hl _
  have o1 : ∀ j a, ¬(j = 7 ∧ a = "log") → s1.heap j a = s.heap j a := fun j a c => noted_other _ _ j a c
  have at1 : ∀ a, a ≠ "log" → s1.heap k a = s.heap k a := fun a ha => o1 k a fun x => ha x.2
  rw [List.append_assoc, List.singleton_append, callsOf]
  cases hr : w.bad "rotate" [.str base, .str new] with
  | some e =>
    refine ⟨s1, by vrun [h0, hr]; rfl, l1, ?_, fun j a c _ => o1 j a c⟩
    rw [at1 _ (by decide), h3]; simp
  | none =>
    dsimp only
    -- the opening, after a state in which the other calls were made
    have fin : ∀ (s2 : St) (x : List V), s2.heap 7 "log" = some (.lst x) → (∀ j a, ¬(j = 7 ∧ a = "log") → s2.heap j a = s.heap j a) →
        let c := callsOf w.bad none (if delay = true then [] else [("open", [])])
        ∃ s', Lh.openStream (Wdo w) (.obj k) s2 = (match c.2 with | none => .ok () | some e => .error e, s') ∧ s'.heap 7 "log" = some (.lst (x ++ c.1)) ∧ s'.heap k "stream" = (if c.2 = none ∧ delay = false then some (.name "opened") else some .none) ∧ ∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = k ∧ a = "stream") → s'.heap j a = s.heap j a := by
      intro s2 x hx ho
      dsimp only
      have d2 : s2.heap k "delay" = some (.bool delay) := by rw [ho _ _ (by simp), h1]
      have t2 : s2.heap k "stream" = some .none := by rw [ho _ _ (by simp), h3]
      rw [open_run w s2 k delay d2]
      cases delay with
      | true => exact ⟨s2, rfl, by simpa [callsOf] using hx, by simp [t2], fun j a c _ => ho j a c⟩
      | false =>
        simp only [Bool.false_eq_true, if_false, callsOf]
        cases hb : w.bad "open" [] with
        | some e => exact ⟨_, rfl, noted_log hx _, by rw [noted_other _ _ _ _ (by simp), t2]; simp, fun j a c _ => by rw [noted_other _ _ j a c, ho j a c]⟩
        | none => exact ⟨_, rfl, by simp only [Heap.set, String.reduceEq, and_false, if_false]; exact noted_log hx _, by simp [Heap.set], fun j a c d => by simp only [Heap.set, d, if_false]; rw [noted_other _ _ j a c, ho j a c]⟩
    by_cases hb : 0 < b
    · simp only [hb, if_true]
      obtain ⟨s2, a1, a2, a3⟩ := remove_run w s1.top (w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])) n (begun s1 ((w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])).map .str)) _ (hn _) (by simp [begun]) l1
      rw [calls_app]
      have go : (do
        do_ (Wdo w) "_.rotate(_, _)" [.obj k, ← (Wdo w).attr "baseFilename" (.obj k), .str new]
        if (← (Wdo w).test "_ > _" [← (Wdo w).attr "backupCount" (.obj k), .int 0]) = true then over (Wdo w) n (← (Wdo w).call "_.getFilesToDelete()" [.obj k]) () fun _ f => do_ (Wdo w) "os.remove(_)" [f]
        Lh.openStream (Wdo w) (.obj k) : Mv Unit) s = match (callsOf w.bad none ((w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])).map fun f => ("remove", [V.str f]))).2 with | none => Lh.openStream (Wdo w) (.obj k) s2 | some e => (.error e, s2) := by
        have a1' := a1
        simp only [s1] at a1'
        vrun [h0, hr, h2, oldM_run w (noted_log hl _), hb, decide_true, over]
        rw [openIt_run]; dsimp only; rw [a1']
        cases (callsOf w.bad none ((w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])).map fun f => ("remove", [V.str f]))).2 <;> rfl
      rw [go]
      generalize callsOf w.bad none ((w.old (l ++ [.tup [.str (cs "rotate"), .str base, .str new]])).map fun f => ("remove", [V.str f])) = c at a2 ⊢
      obtain ⟨c1, c2⟩ := c
      cases c2 with
      | some e =>
        refine ⟨s2, rfl, by rw [a2]; simp, ?_, fun j a c _ => (a3 j a c).trans (o1 j a c)⟩
        rw [a3 _ _ (by simp)]; show s1.heap k "stream" = _; rw [at1 _ (by decide), h3]; simp
      | none =>
        obtain ⟨s', d1, d2, d3, d4⟩ := fin s2 _ a2 fun j a c => (a3 j a c).trans (o1 j a c)
        exact ⟨s', d1, by rw [d2]; simp, d3, d4⟩
    · simp only [hb, if_false, List.nil_append]
      obtain ⟨s', d1, d2, d3, d4⟩ := fin s1 _ l1 o1
      have b1 : s1.heap k "backupCount" = some (.int b) := by rw [at1 _ (by decide), h2]
      refine ⟨s', ?_, by rw [d2]; simp, d3, d4⟩
      rw [← d1]
      vrun [h0, hr, h2, hb, decide_false]; rfl
theorem doReal_proven : DoReal := by
  intro w s n k base when_ at_ suffix utc delay opened i r b l start hn
  dsimp only
  intro hl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hs hst hok
  obtain ⟨t, e, wt⟩ := strf_is hok suffix hs
  refine ⟨t, wt, ?_⟩
  generalize hN : w.name (base ++ cs "." ++ t) = new
  let R : V := .int (w.roll [.str when_, .int i, .bool utc, at_, (s.heap k "dayOfWeek").getD .none] (w.now.1.tdiv w.now.2))
  let s1 : St := { s with heap := s.heap.set k "rolloverAt" R }
  have st := start_run w s k utc i r _ start h3 h5 h6 hst
  have begin_ : Lh.timedRollover (Wdo w) n (.obj k) s = if w.exists_ new = true then (.ok (), s1) else (do
      Lh.closeStream (Wdo w) (.obj k)
      do_ (Wdo w) "_.rotate(_, _)" [.obj k, ← (Wdo w).attr "baseFilename" (.obj k), .str new]
      if (← (Wdo w).test "_ > _" [← (Wdo w).attr "backupCount" (.obj k), .int 0]) = true then over (Wdo w) n (← (Wdo w).call "_.getFilesToDelete()" [.obj k]) () fun _ f => do_ (Wdo w) "os.remove(_)" [f]
      Lh.openStream (Wdo w) (.obj k) : Mv Unit) s1 := by
    have hN' : w.name (base ++ (cs "." ++ t)) = new := by rw [← hN, List.append_assoc]
    unfold Lh.timedRollover Lh.wholeNow
    cases he : w.exists_ new <;> vrun [flo, st, h1, h2, h3, h5, h6, h9, h10, strftimeM, timeOf_v, e, hN, hN', rollArgs, he] <;> rfl
  rw [begin_]
  have a1 : ∀ a, a ≠ "rolloverAt" → s1.heap k a = s.heap k a := fun a h => by simp [s1, Heap.set, h]
  have l1 : s1.heap 7 "log" = some (.lst l) := by simp [s1, Heap.set, hl]
  have r1 : s1.heap k "rolloverAt" = some R := by simp [s1, Heap.set]
  have o1 : ∀ j a, ¬(j = k ∧ (a = "rolloverAt" ∨ a = "stream")) → s1.heap j a = s.heap j a := fun j a h => by
    have : ¬(j = k ∧ a = "rolloverAt") := fun x => h ⟨x.1, .inl x.2⟩
    simp only [s1, Heap.set, this, if_false]
  cases he : w.exists_ new with
  | true => 
    simp only [if_true, true_or]
    exact ⟨True.intro, by simpa using l1, r1, a1 _ (by decide), fun j a _ h => o1 j a h⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, false_or]
    rw [bind_run, close_run w s1 k opened (by rw [a1 _ (by decide), h8])]
    cases opened with
    | false =>
      simp only [Bool.false_eq_true, if_false, List.nil_append, false_and]
      obtain ⟨s', d1, d2, d3, d4⟩ := tail_run w n k base new delay b s1 l hn l1 (by rw [a1 _ (by decide), h4]) (by rw [a1 _ (by decide), h7]) (by rw [a1 _ (by decide), h8]; rfl) (by rw [a1 _ (by decide), h1])
      rw [d1]
      exact ⟨rfl, d2, by rw [d4 _ _ (by simp) (by simp)]; exact r1, d3, fun j a c d => by rw [d4 j a c (fun x => d ⟨x.1, .inr x.2⟩)]; exact o1 j a d⟩
    | true =>
      simp only [if_true, true_and, List.singleton_append, List.cons_append, List.append_assoc]
      rw [callsOf]
      cases hc : w.bad "close" [.name "stream"] with
      | some x =>
        dsimp only
        have q := noted_other s1 (.tup [.str (cs "close"), .name "stream"])
        exact ⟨rfl, noted_log l1 _, by rw [q _ _ (by simp)]; exact r1, by rw [q _ _ (by simp), a1 _ (by decide), h8]; simp, fun j a c d => by rw [q j a c]; exact o1 j a d⟩
      | none =>
        dsimp only
        let s2 : St := { noted s1 (.tup [.str (cs "close"), .name "stream"]) with heap := (noted s1 (.tup [.str (cs "close"), .name "stream"])).heap.set k "stream" .none }
        have l2 : s2.heap 7 "log" = some (.lst (l ++ [.tup [.str (cs "close"), .name "stream"]])) := by simp only [s2, Heap.set, String.reduceEq, and_false, if_false]; exact noted_log l1 _
        have a2 : ∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = k ∧ a = "stream") → s2.heap j a = s1.heap j a := fun j a c d => by simp only [s2, Heap.set, d, if_false]; exact noted_other _ _ j a c
        obtain ⟨s', d1, d2, d3, d4⟩ := tail_run w n k base new delay b s2 _ hn l2 (by rw [a2 _ _ (by simp) (by simp), a1 _ (by decide), h4]) (by rw [a2 _ _ (by simp) (by simp), a1 _ (by decide), h7]) (by simp [s2, Heap.set]) (by rw [a2 _ _ (by simp) (by simp), a1 _ (by decide), h1])
        rw [d1]
        simp only [List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at d2 d3 ⊢
        exact ⟨True.intro, d2, by rw [d4 _ _ (by simp) (by simp), a2 _ _ (by simp) (by simp)]; exact r1, by simpa using d3, fun j a c d => by rw [d4 j a c (fun x => d ⟨x.1, .inr x.2⟩), a2 j a c (fun x => d ⟨x.1, .inr x.2⟩)]; exact o1 j a d⟩
end PyLean.TextLibs.Rt
