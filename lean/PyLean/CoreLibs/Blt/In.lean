import PyLean.CoreLibs.Blt.EnvWrong

/-! input() of Python/bltinmodule.c, CPython 3.15.2 (:2420-2659), with its law -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-- What input() calls besides -/
structure InEnv (O E S : Type) extends Env O E S where
  /-- PyObject_CallMethodNoArgs(f, "fileno") and PyLong_AsLong() -/
  fileno : O → Op E S O
  asLong : O → Op E S Int
  /-- fileno() of the C stdin and stdout, and isatty() -/
  cIn : Int
  cOut : Int
  isatty : Int → S → Bool
  /-- the names `encoding` and `errors` as objects -/
  encodingName : O
  errorsName : O
  /-- PyUnicode_AsUTF8(), PyObject_Str(), PyUnicode_AsEncodedString(), PyUnicode_Decode() -/
  utf8 : O → Op E S String
  str : O → Op E S O
  encode : O → String → String → Op E S (List Nat)
  decode : List Nat → String → String → Op E S O
  /-- PyOS_Readline(stdin, stdout, prompt): `none` is NULL without an exception; and PyErr_CheckSignals() -/
  readline : List Nat → Op E S (Option (List Nat))
  signals : Op E S Unit
  /-- PyFile_GetLine() -/
  getLine : O → Int → Op E S O

def isStr (N : Env O E S) (x : O) : Bool := match N.chars x with | .str _ => true | _ => false
/-- sys.stdin, sys.stdout, sys.stderr -/
def stream (N : Env O E S) [DecidableEq O] (name : String) : L E S O := do
  let f ← op (N.sys name)
  if f = N.none then fail "RuntimeError" ("lost sys." ++ name) else return f
/-- Is f the C stream with the descriptor `c`, and this one a terminal? -/
def onTerminal (I : InEnv O E S) (f : O) (c : Int) : L E S Bool := do
  match ← try_ (I.fileno f) with
  | .error _ => return false
  | .ok t => do let fd ← op (I.asLong t); withS fun s => return (fd == c && I.isatty fd s)
/-- The two attributes of a stream as C strings; `none` is `tty = 0; goto _readline_errors`. -/
def codec (I : InEnv O E S) (f : O) (between : L E S Unit) : L E S (Option (String × String)) := do
  match ← try_ (I.getAttr f I.encodingName) with
  | .error _ => return none
  | .ok enc => do
    match ← try_ (I.getAttr f I.errorsName) with
    | .error _ => return none
    | .ok err => do
      if ¬(isStr I.toEnv enc = true ∧ isStr I.toEnv err = true) then return none else do
        let e ← op (I.utf8 enc)
        let r ← op (I.utf8 err)
        let _ ← between
        return some (e, r)
/-- The line behind PyOS_Readline(), with its length -/
def stripped (l : List Nat) : List Nat := let len := l.length - 1; let len := if len ≠ 0 ∧ l[len - 1]? = some 13 then len - 1 else len; l.take len
def readTerminal (I : InEnv O E S) (enc err : String) (prompt : List Nat) : L E S O := do
  match ← try_ (I.readline prompt) with
  | .error e => do let _ ← op I.signals; throwX (.out e)
  | .ok none => do let _ ← op I.signals; fail "KeyboardInterrupt" ""
  | .ok (some l) => do
    if l.length = 0 then fail "EOFError" "" else do
      let result ← op (I.decode (stripped l) enc err)
      let _ ← op (I.audit "builtins.input/result" result)
      return result
/-- `if (tty) { … }`; `none` goes on with the fallback. -/
def terminal (I : InEnv O E S) (fin fout : O) (prompt : Option O) : L E S (Option O) := do
  match ← codec I fin (do let _ ← try_ (I.flush fout); return ()) with
  | none => return none
  | some (ie, ir) => match prompt with
    | none => do let r ← readTerminal I ie ir []; return some r
    | some p => do
      match ← codec I fout (return ()) with
      | none => return none
      | some (oe, or) => do
        let t ← op (I.str p)
        let po ← op (I.encode t oe or)
        if 0 ∈ po then fail "ValueError" "input: prompt string cannot contain null characters" else do let r ← readTerminal I ie ir po; return some r
def fallback (I : InEnv O E S) (fin fout : O) (prompt : Option O) : L E S O := do
  match prompt with
  | none => do let _ ← try_ (I.flush fout); op (I.getLine fin (-1))
  | some p => do let _ ← op (I.writeObj p fout); let _ ← try_ (I.flush fout); op (I.getLine fin (-1))
def input_ (I : InEnv O E S) [DecidableEq O] (prompt : Option O) : L E S O := do
  let fin ← stream I.toEnv "stdin"
  let fout ← stream I.toEnv "stdout"
  let ferr ← stream I.toEnv "stderr"
  let _ ← op (I.audit "builtins.input" (prompt.getD I.none))
  let _ ← try_ (I.flush ferr)
  let tty ← onTerminal I fin I.cIn
  let tty ← (if tty = true then onTerminal I fout I.cOut else return false)
  if tty = true then do
    match ← terminal I fin fout prompt with
    | some r => return r
    | none => fallback I fin fout prompt
  else fallback I fin fout prompt

/-! ### The law -/
/-- A stream of sys, which has to be there -/
def Stream (N : Env O E S) (name : String) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop :=
  Ask (N.sys name s) y fun f s => (f = N.none → y = (.error (.new "RuntimeError" ("lost sys." ++ name)), s)) ∧ (f ≠ N.none → K f s)
/-- An exception of the step is forgotten, and so is its answer. -/
def After (r : Except E α × S) (K : S → Prop) : Prop := Try r (fun _ s => K s) fun _ s => K s
/-- K of the question whether f is the C stream with the descriptor c and this a terminal; False when fileno() raises -/
def Term (I : InEnv O E S) (f : O) (c : Int) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop :=
  Try (I.fileno f s) (fun _ s => K false s) fun t s => Ask (I.asLong t s) y fun fd s => K (decide (fd = c ∧ I.isatty fd s = true)) s
/-- f.encoding and f.errors, as C strings: back to `Kx` when one is missing, raises, or is no str -/
def Codec (I : InEnv O E S) (f : O) (s : S) (y : Res E S β) (Kx : S → Prop) (K : String → String → S → Prop) : Prop :=
  Try (I.getAttr f I.encodingName s) (fun _ s => Kx s) fun enc s => Try (I.getAttr f I.errorsName s) (fun _ s => Kx s) fun err s =>
    (((∃ l, I.chars enc = .str l) ∧ ∃ l, I.chars err = .str l) → Ask (I.utf8 enc s) y fun e s => Ask (I.utf8 err s) y fun r s => K e r s) ∧ (¬((∃ l, I.chars enc = .str l) ∧ ∃ l, I.chars err = .str l) → Kx s)
/-- The line without its last byte, and without a carriage return before that -/
def Line (l t : List Nat) : Prop := ∃ c, l = t ++ [13, c] ∨ (l = t ++ [c] ∧ t.getLast? ≠ some 13)
/-- One line from the terminal, decoded -/
def Typed (I : InEnv O E S) (enc err : String) (prompt : List Nat) (s : S) (y : Res E S O) : Prop :=
  Try (I.readline prompt s) (fun e s => Ask (I.signals s) y fun _ s => y = (.error (.out e), s)) fun l s =>
    (l = none → Ask (I.signals s) y fun _ s => y = (.error (.new "KeyboardInterrupt" ""), s)) ∧ (l = some [] → y = (.error (.new "EOFError" ""), s)) ∧
    ∀ l' t, l = some l' → Line l' t → Ask (I.decode t enc err s) y fun r s => Ask (I.audit "builtins.input/result" r s) y fun _ s => y = (.ok r, s)
/-- The way without a terminal: write the prompt, flush, and one line of sys.stdin -/
def Plain (I : InEnv O E S) (fin fout : O) (prompt : Option O) (s : S) (y : Res E S O) : Prop :=
  let rest := fun s => After (I.flush fout s) fun s => Ask (I.getLine fin (-1) s) y fun r s => y = (.ok r, s)
  (prompt = none → rest s) ∧ ∀ p, prompt = some p → Ask (I.writeObj p fout s) y fun _ s => rest s
def InputAt (I : InEnv O E S) (prompt : Option O) (s : S) (y : Res E S O) : Prop :=
  Stream I.toEnv "stdin" s y fun fin s => Stream I.toEnv "stdout" s y fun fout s => Stream I.toEnv "stderr" s y fun ferr s =>
  Ask (I.audit "builtins.input" (prompt.getD I.none) s) y fun _ s => After (I.flush ferr s) fun s =>
  Term I fin I.cIn s y fun a s => (a = false → Plain I fin fout prompt s y) ∧ (a = true → Term I fout I.cOut s y fun b s => (b = false → Plain I fin fout prompt s y) ∧ (b = true →
    Codec I fin s y (fun s => Plain I fin fout prompt s y) fun enc err s => After (I.flush fout s) fun s =>
      (prompt = none → Typed I enc err [] s y) ∧ ∀ p, prompt = some p → Codec I fout s y (fun s => Plain I fin fout prompt s y) fun oe or s =>
        Ask (I.str p s) y fun t s => Ask (I.encode t oe or s) y fun po s =>
          (0 ∈ po → y = (.error (.new "ValueError" "input: prompt string cannot contain null characters"), s)) ∧ (0 ∉ po → Typed I enc err po s y)))
def InputLaw (f : ∀ {O E S : Type}, InEnv O E S → [DecidableEq O] → Option O → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (I : InEnv O E S) prompt s y, InputAt I prompt s y ↔ Gives (f I prompt) s y

/-! ### The proof -/
theorem stream_iff [DecidableEq O] {N : Env O E S} {name s} {y : Res E S β} {K : O → S → Prop} {k : O → L E S β} (h : ∀ a s, K a s ↔ Gives (k a) s y) : Stream N name s y K ↔ Gives (stream N name >>= k) s y := by
  unfold stream; rw [bind_bind]; refine ask_iff fun f s => ?_
  rw [ite_bind]; exact if_iff fail_bind ((h f s).trans pure_bind_iff.symm)
theorem after_iff {f : Op E S α} {s} {y : Res E S β} {K : S → Prop} {k : L E S β} (h : ∀ s, K s ↔ Gives k s y) : After (f s) K ↔ Gives (try_ f >>= fun _ => k) s y := try_iff (fun _ s => h s) fun _ s => h s
theorem term_iff {I : InEnv O E S} {f c s} {y : Res E S β} {K : Bool → S → Prop} {k : Bool → L E S β} (h : ∀ a s, K a s ↔ Gives (k a) s y) : Term I f c s y K ↔ Gives (onTerminal I f c >>= k) s y := by
  unfold onTerminal; rw [bind_bind]
  refine try_iff (fun _ s => (h _ s).trans pure_bind_iff.symm) fun t s => ?_
  show _ ↔ Gives ((op (I.asLong t) >>= fun fd => withS fun s => pure (fd == c && I.isatty fd s)) >>= k) s y
  rw [bind_bind]; refine ask_iff fun fd s => ?_
  have e : decide (fd = c ∧ I.isatty fd s = true) = (fd == c && I.isatty fd s) := by rw [Bool.decide_and, Bool.decide_eq_true]; rfl
  rw [e, h]; exact (gives_of_run (r := (.ok (fd == c && I.isatty fd s), s)) fun _ => rfl).symm
theorem isStr_iff {N : Env O E S} {x} : isStr N x = true ↔ ∃ l, N.chars x = .str l := by unfold isStr; cases N.chars x <;> simp
theorem codec_iff {I : InEnv O E S} {f s} {b : L E S Unit} {y : Res E S β} {Kx : S → Prop} {K : String → String → S → Prop} {k : Option (String × String) → L E S β}
    (hx : ∀ s, Kx s ↔ Gives (k none) s y) (h : ∀ e r s, K e r s ↔ Gives (b >>= fun _ => k (some (e, r))) s y) : Codec I f s y Kx K ↔ Gives (codec I f b >>= k) s y := by
  unfold codec; rw [bind_bind]
  refine try_iff (fun _ s => (hx s).trans pure_bind_iff.symm) fun enc s => ?_
  dsimp only; rw [bind_bind]
  refine try_iff (fun _ s => (hx s).trans pure_bind_iff.symm) fun err s => ?_
  dsimp only; rw [and_congr isStr_iff.symm isStr_iff.symm, ite_bind]
  refine Iff.trans ?_ (if_iff ((hx s).trans pure_bind_iff.symm) (B := Ask (I.utf8 enc s) y fun e s => Ask (I.utf8 err s) y fun r s => K e r s) ?_)
  · rw [Decidable.not_not]; exact and_comm
  rw [bind_bind]; refine ask_iff fun e s => ?_
  rw [bind_bind]; refine ask_iff fun r s => ?_
  rw [bind_bind]; exact h e r s
theorem line_iff {l t : List Nat} (h : l ≠ []) : Line l t ↔ t = stripped l := by
  have last : ∀ {a b : List Nat} {x y : Nat}, a ++ [x] = b ++ [y] → a = b ∧ x = y := fun e => let q := List.append_inj' e rfl; ⟨q.1, by simpa using q.2⟩
  rcases l.eq_nil_or_concat with rfl | ⟨t', c, rfl⟩
  · exact absurd rfl h
  rw [List.concat_eq_append]
  rcases t'.eq_nil_or_concat with rfl | ⟨u, d, rfl⟩
  · have v : stripped ([] ++ [c]) = [] := by simp [stripped]
    rw [v]; constructor
    · rintro ⟨c', e | ⟨e, _⟩⟩
      · have := congrArg List.length e; simp at this
      · exact (last e).1.symm
    · rintro rfl; exact ⟨c, .inr ⟨rfl, by simp⟩⟩
  · rw [List.concat_eq_append]
    have v : stripped (u ++ [d] ++ [c]) = if d = 13 then u else u ++ [d] := by
      unfold stripped
      have a : (u ++ [d] ++ [c]).length - 1 = u.length + 1 := by simp
      have b : (u ++ [d] ++ [c])[u.length + 1 - 1]? = some d := by simp
      dsimp only; rw [a, b]
      by_cases hd : d = 13 <;> simp [hd, List.take_append, List.take_of_length_le]
    rw [v]; constructor
    · rintro ⟨c', e | ⟨e, g⟩⟩
      · have e : u ++ [d] ++ [c] = t ++ [13] ++ [c'] := by rw [e]; simp
        have q := last (last e).1; rw [ite_eq_left q.2]; exact q.1.symm
      · have q := (last e).1; subst q
        rw [ite_eq_right]; intro hd; subst hd; simp at g
    · intro e; by_cases hd : d = 13
      · rw [ite_eq_left hd] at e; subst e; subst hd; exact ⟨c, .inl (by simp)⟩
      · rw [ite_eq_right hd] at e; subst e; exact ⟨c, .inr ⟨rfl, by simp [hd]⟩⟩
theorem typed_iff {I : InEnv O E S} {enc err p s} {y : Res E S O} : Typed I enc err p s y ↔ Gives (readTerminal I enc err p) s y := by
  unfold Typed readTerminal
  refine try_iff (fun e s => ask_iff fun _ s => gives_throw) fun l s => ?_
  match l with
  | none => dsimp only; rw [← ask_iff fun _ s => gives_fail]; simp
  | some [] => dsimp only; rw [ite_eq_left (by simp), ← gives_fail]; exact ⟨fun h => h.2.1 rfl, fun h => ⟨nofun, fun _ => h, fun l' t e q => by cases e; obtain ⟨c, e | ⟨e, _⟩⟩ := q <;> simp at e⟩⟩
  | some (a :: l) =>
    dsimp only; rw [ite_eq_right (by simp)]
    refine Iff.trans ?_ (ask_iff (K := fun r s => Ask (I.audit "builtins.input/result" r s) y fun _ s => y = (.ok r, s)) fun r s => ask_iff fun _ s => gives_pure)
    refine ⟨fun h => h.2.2 _ _ rfl ((line_iff (by simp)).2 rfl), fun h => ⟨nofun, nofun, fun l' t e q => ?_⟩⟩
    cases e; rw [(line_iff (by simp)).1 q]; exact h
/-- What comes behind a part changes nothing. -/
theorem tail_iff {m : L E S α} {k : α → L E S α} {s y} (h : ∀ a s, y = (.ok a, s) ↔ Gives (k a) s y) : Gives (m >>= k) s y ↔ Gives m s y := by
  rw [gives_bind]; constructor
  · rintro ⟨⟨e | a, s'⟩, g, q⟩
    · have q : y = _ := q; rw [q]; exact g
    · rw [(h a s').2 q]; exact g
  · intro g; refine ⟨y, g, ?_⟩; rcases y with ⟨e | a, s'⟩
    · rfl
    · exact (h a s').1 rfl
theorem plain_iff {I : InEnv O E S} {fin fout prompt s} {y : Res E S O} : Plain I fin fout prompt s y ↔ Gives (fallback I fin fout prompt) s y := by
  unfold Plain fallback
  have rest : ∀ s, After (I.flush fout s) (fun s => Ask (I.getLine fin (-1) s) y fun r s => y = (.ok r, s)) ↔ Gives (try_ (I.flush fout) >>= fun _ => op (I.getLine fin (-1))) s y := fun s => after_iff fun _ => ask_last
  exact opt_iff (rest s) fun p => ask_iff fun _ s => rest s
theorem inputLaw : InputLaw @input_ := fun O E S _ I prompt s y => by
  show _ ↔ Gives (input_ I prompt) s y
  unfold InputAt input_
  refine stream_iff fun fin s => stream_iff fun fout s => stream_iff fun ferr s => ask_iff fun _ s => after_iff fun s => term_iff fun a s => ?_
  have two : ∀ (b : Bool) {A B : Prop} {p q : L E S O} {s}, (A ↔ Gives p s y) → (B ↔ Gives q s y) → (((b = false → B) ∧ (b = true → A)) ↔ Gives (if b = true then p else q) s y) := fun b _ _ _ _ _ h1 h2 => by
    cases b
    · rw [ite_eq_right (by simp), ← h2]; simp
    · rw [ite_eq_left rfl, ← h1]; simp
  have ty : ∀ {enc err po s}, Typed I enc err po s y ↔ Gives (((readTerminal I enc err po >>= fun r => pure (some r)) : L E S (Option O)) >>= fun o => match o with | some r => pure r | none => fallback I fin fout prompt) s y := fun {_ _ _ _} => by
    rw [bind_bind]; exact typed_iff.trans (tail_iff fun a s => gives_pure.trans (Iff.symm pure_bind_iff)).symm
  cases a with
  | false => rw [ite_eq_right (by simp), pure_bind_iff, ite_eq_right (by simp), ← plain_iff]; simp
  | true =>
    rw [ite_eq_left rfl]
    refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ (term_iff fun b s => ?_)
    refine two b ?_ plain_iff
    unfold terminal; rw [bind_bind]
    refine codec_iff (fun s => plain_iff.trans pure_bind_iff.symm) fun enc err s => ?_
    rw [bind_bind]
    refine after_iff fun s => ?_
    rw [pure_bind_iff]; dsimp only
    match prompt with
    | none => dsimp only; rw [← ty]; simp
    | some p =>
      dsimp only
      refine Iff.trans ⟨fun h => h.2 p rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ ?_
      rw [bind_bind]
      refine codec_iff (fun s => plain_iff.trans pure_bind_iff.symm) fun oe or s => ?_
      rw [pure_bind_iff]; dsimp only; rw [bind_bind]
      refine ask_iff fun t s => ?_
      rw [bind_bind]
      refine ask_iff fun po s => ?_
      rw [ite_bind]; exact if_iff fail_bind ty

def InputLaws : Prop := InputLaw @input_
theorem inputLaws : InputLaws := inputLaw
/-- A line without a newline, as the end of the file behind some characters gives it, loses its last character: `abc` is read as `ab` (bugs/corelibs-input-strips-last-character.yaml). -/
theorem stripped_loses : stripped [97, 98, 99] = [97, 98] := by decide

/-! ### Wrong functions -/
/-- An outside for input(): the C streams are 0 and 1, both terminals; stream n has the descriptor n - 60, the names give the str 71, and the line is what the log's flag says. -/
def smallIn : InEnv Nat Nat Lg where
  toEnv := { small with
    sys := fun n => rec1 n [] (if n = "stdin" then 60 else if n = "stdout" then 61 else 62)
    getAttr := fun x y => rec1 "get" [x, y] (if y = 9 then 5 else 71)
    flush := fun f => rec1 "flush" [if f = 62 then 90 else f] () }
  fileno x := rec1 "fileno" [x] x
  asLong x s := (.ok ((x : Int) - 60), s)
  cIn := 0
  cOut := 1
  isatty _ s := s.frame
  encodingName := 6
  errorsName := 7
  utf8 x := rec1 "utf8" [x] "a"
  str x := rec1 "str" [x] (100 + x)
  encode x _ _ := rec1 "encode" [x] (if x = 105 then [97, 0] else [97, x])
  decode l _ _ := rec1 "decode" l 33
  readline p := rec1 "readline" p (if 107 ∈ p then none else if 108 ∈ p then some [] else some [97, 98, 13, 10])
  signals := rec1 "signals" [] ()
  getLine x n := rec1 "getline" [x, n.natAbs] 34
/-- The prompt is dropped where there is no terminal -/
def input1 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := withS fun s => if I.isatty 0 s = true then input_ I p else input_ I none
/-- None is no prompt -/
def input2 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := if p = some I.none then input_ I none else input_ I p
/-- Never the terminal: sys.stdin.readline() always -/
def input3 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := input_ { I with isatty := fun _ _ => false } p
/-- The exception of flushing sys.stderr comes out -/
def input4 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := do
  let _ ← stream I.toEnv "stdin"; let _ ← stream I.toEnv "stdout"; let e ← stream I.toEnv "stderr"; let _ ← op (I.flush e); input_ I p
/-- A carriage return stays at the end of the line -/
def input5 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := input_ { I with readline := fun q s => match I.readline q s with | (.ok (some l), s) => (.ok (some (l.filter (· ≠ 13))), s) | r => r, decode := fun l => I.decode (l ++ [13]) } p
/-- EOF gives an empty str -/
def input6 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := input_ { I with readline := fun q s => match I.readline q s with | (.ok (some []), s) => (.ok (some [10]), s) | r => r } p
/-- An interrupted line is an EOFError -/
def input7 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := input_ { I with readline := fun q s => match I.readline q s with | (.ok none, s) => (.ok (some []), s) | r => r } p
/-- A prompt with a null character goes to the terminal, cut there -/
def input8 (I : InEnv O E S) [DecidableEq O] (p : Option O) : L E S O := input_ { I with encode := fun t e r s => match I.encode t e r s with | (.ok l, s) => (.ok (l.takeWhile (· ≠ 0)), s) | r => r } p
macro "refuteInput" f:term:max s:term:max p:term:max : tactic => `(tactic| exact fun l => no_law (q := $f smallIn $p) (fun y => inputLaw _ _ _ smallIn $p $s y) 3 (by decide +kernel) fun y => l _ _ _ smallIn $p $s y)
theorem input_wrong1 : ¬InputLaw @input1 := by refuteInput input1 s1 (some 1)
theorem input_wrong2 : ¬InputLaw @input2 := by refuteInput input2 s1 (some 0)
theorem input_wrong3 : ¬InputLaw @input3 := by refuteInput input3 s0 (some 1)
theorem input_wrong4 : ¬InputLaw @input4 := by refuteInput input4 s0 none
theorem input_wrong5 : ¬InputLaw @input5 := by refuteInput input5 s0 none
theorem input_wrong6 : ¬InputLaw @input6 := by refuteInput input6 s0 (some 8)
theorem input_wrong7 : ¬InputLaw @input7 := by refuteInput input7 s0 (some 7)
theorem input_wrong8 : ¬InputLaw @input8 := by refuteInput input8 s0 (some 5)
end PyLean.CoreLibs.Blt
