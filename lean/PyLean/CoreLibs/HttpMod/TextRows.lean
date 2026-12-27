import PyLean.CoreLibs.HttpMod.ReqRows
import PyLean.CoreLibs.HttpMod.Small

/-! The small functions of a response, the exceptions, and `getallmatchingheaders`. Lib/http/client.py:195-222, 273-303, 776-853 and 1546-1611, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} (W : World ω U)

/-- `fileno()`: that of the file. -/
def FilenoIs (_ : Unit) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop := FpIs "fileno" W.fileno s R k
theorem fileno_iff (i : Unit) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : FilenoIs W i s R k ↔ Then (filenoR W s) R k := fp_iff ..
/-- `getheader(name, default)`: before the headers are there ResponseNotReady; the values of all headers of this name, with ', ' between them, also a single empty one; without one the default, where an iterable of str is joined in the same way. -/
def GetheaderIs (i : PStr × HV U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : HV U → RS ω U → Prop) : Prop := match s.r.headers with
  | none => Raises R "ResponseNotReady" [] s
  | some h => Then (call (W.hall h i.1) s) R fun l s => if l = none ∨ l = some [] then (match i.2 with | .strs d => k (.str (join (cs ", ") d)) s | d => k d s) else k (.str (join (cs ", ") (l.getD []))) s
theorem getheader_iff (i : PStr × HV U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : HV U → RS ω U → Prop) : GetheaderIs W i s R k ↔ Then (getheader W i.1 i.2 s) R k := by
  unfold GetheaderIs getheader Raises; rw [then_bind, then_getH]
  cases s.r.headers with
  | none => exact (then_errH ..).symm
  | some h =>
    dsimp only; rw [then_bind]
    refine then_congr fun l s => ?_
    rcases l with _ | _ | ⟨a, l⟩
    · rw [if_pos (.inl rfl)]; dsimp only [Option.getD]; rw [then_pure]; cases i.2 <;> rfl
    · rw [if_pos (.inr rfl)]; dsimp only [Option.getD]; rw [then_pure]; cases i.2 <;> rfl
    · rw [if_neg (by simp)]; dsimp only [Option.getD]; rw [then_pure]
/-- `getheaders()`: the pairs of the message, in order, or ResponseNotReady. -/
def GetheadersIs (_ : Unit) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : List (PStr × PStr) → RS ω U → Prop) : Prop := match s.r.headers with
  | none => Raises R "ResponseNotReady" [] s
  | some h => Then (call (W.hitems h) s) R k
theorem getheaders_iff (i : Unit) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : List (PStr × PStr) → RS ω U → Prop) : GetheadersIs W i s R k ↔ Then (getheaders W s) R k := by
  unfold GetheadersIs getheaders Raises; rw [then_bind, then_getH]
  cases s.r.headers with
  | none => exact (then_errH ..).symm
  | some h => exact Iff.rfl
/-- `HTTPResponse(sock, debuglevel, method, url)`: the file is `sock.makefile("rb")`; `url` is not looked at, and no attribute of that name is made; everything about the answer is unknown. -/
def InitRIs {σ : Type} [HasExt σ ω] (i : U × Int × Option PStr × Option PStr) (s : σ) (R : Out (Exc U) σ β) (k : Resp U → σ → Prop) : Prop :=
  Then (call (W.makefile i.1) s) R fun f s => k { fp := some f, debug := i.2.1, method := i.2.2.1, headers := none, version := none, status := none, reason := none, chunked := none, code := none, chunkLeft := none, length := none, willClose := none, maxHeaders := none, closed := false, url := none } s
def initR {σ : Type} [HasExt σ ω] (i : U × Int × Option PStr × Option PStr) : XM (Exc U) σ (Resp U) := newResp W i.1 i.2.1 i.2.2.1
theorem initR_iff {σ : Type} [HasExt σ ω] (i : U × Int × Option PStr × Option PStr) (s : σ) (R : Out (Exc U) σ β) (k : Resp U → σ → Prop) : InitRIs W i s R k ↔ Then (initR W i s) R k := by
  unfold InitRIs initR newResp; stepsH
end

/-! ### Bodies that give one field -/

/-- `isclosed()`: whether the file is gone. `info()`, `getcode()`, `geturl()`: the headers, the status, and the attribute `url`, which only urllib sets. `readable()`: True. `__iter__()`: the response itself, here its state. None of them changes anything or calls anything. -/
def IsclosedE (m : ∀ ω U, M ω U Bool) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = (.ok (decide (s.r.fp = none)), s)
def InfoE (m : ∀ ω U, M ω U (Option U)) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = (.ok s.r.headers, s)
def GetcodeE (m : ∀ ω U, M ω U (Option Int)) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = (.ok s.r.status, s)
def GeturlE (m : ∀ ω U, M ω U PStr) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = match s.r.url with
  | some t => (.ok t, s)
  | none => (.error (.py "AttributeError" (cs "'HTTPResponse' object has no attribute 'url'")), s)
def ReadableE (m : ∀ ω U, M ω U Bool) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = (.ok true, s)
/-- `__iter__`, :808-809. -/
def iterR (ω U : Type) : M ω U (Resp U) := do return (← getH).r
def IterE (m : ∀ ω U, M ω U (Resp U)) : Prop := ∀ (ω U : Type) (s : RS ω U), m ω U s = (.ok s.r, s)
/-- `set_debuglevel(level)`: this field, and nothing else. -/
def SetDebugE (m : ∀ ω U, Int → C ω U Unit) : Prop := ∀ (ω U : Type) (n : Int) (s : CS ω U), m ω U n s = (.ok (), { s with c := { s.c with debug := n } })
/-- `_output(s)`: one more line at the end of the buffer; nothing is sent. -/
def AppendE (m : ∀ ω U, Bytes → C ω U Unit) : Prop := ∀ (ω U : Type) (l : Bytes) (s : CS ω U), m ω U l s = (.ok (), { s with c := { s.c with buffer := s.c.buffer ++ [l] } })
/-- `_is_textIO(stream)`: whether it is a text file; no None, bytes, str or int is one. -/
def TextE (f : ∀ ω U, World ω U → V U → Bool) : Prop := ∀ (ω U : Type) (W : World ω U) (v : V U), f ω U W v = true ↔ ∃ u, v = .other u ∧ W.isText u = true
def FieldRow : Prop := IsclosedE (fun _ _ => isclosed) ∧ InfoE (fun _ _ => info) ∧ GetcodeE (fun _ _ => getcode) ∧ GeturlE (fun _ _ => geturl) ∧ ReadableE (fun _ _ => readable) ∧ IterE iterR ∧ SetDebugE (fun _ _ => setDebug) ∧ AppendE (fun _ _ => output) ∧ TextE (fun _ _ W v => v.isText W)
theorem fieldRow : FieldRow := by
  refine ⟨fun ω U s => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun ω U s => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun ω U W v => by cases v <;> simp [V.isText]⟩
  · show (Except.ok s.r.fp.isNone, s) = _
    cases s.r.fp <;> rfl
  · obtain ⟨r, b, x⟩ := s
    show (match r.url with | some t => (pure t : M ω U PStr) | none => errH _ _) _ = _
    cases h : r.url <;> rfl
/-- Wrong ones: `isclosed` by the flag `closed`; `info` and `getcode` that give nothing; a URL of None; not readable; a new response; the level is not kept; the line replaces the others; every object is a text file. -/
theorem fieldWrong : ¬ IsclosedE (fun _ _ => do return (← getH).r.closed) ∧ ¬ InfoE (fun _ _ => pure none) ∧ ¬ GetcodeE (fun _ _ => do return (← getH).r.version) ∧ ¬ GeturlE (fun _ _ => do return (← getH).r.url.getD []) ∧ ¬ ReadableE (fun _ _ => do return (← getH).r.fp.isSome) ∧
    ¬ IterE (fun _ _ => pure {}) ∧ ¬ SetDebugE (fun _ _ _ => pure ()) ∧ ¬ AppendE (fun _ _ l => setC fun c => { c with buffer := [l] }) ∧ ¬ TextE (fun _ _ _ v => match v with | .other _ => true | _ => false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) Bool => o.1.toOption) (h Nat Nat { r := {}, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) (Option Nat) => o.1.toOption) (h Nat Nat { r := { headers := some 1 }, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) (Option Int) => o.1.toOption) (h Nat Nat { r := { status := some 1 }, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) PStr => o.1.toOption) (h Nat Nat { r := {}, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) Bool => o.1.toOption) (h Nat Nat { r := {}, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (RS Nat Nat) (Resp Nat) => o.1.toOption) (h Nat Nat { r := { status := some 1 }, ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (CS Nat Nat) Unit => o.2.c.debug) (h Nat Nat 1 { ext := 0 }); exact absurd this (by decide)
  · have := congrArg (fun o : Out (Exc Nat) (CS Nat Nat) Unit => o.2.c.buffer) (h Nat Nat [1] { c := { buffer := [[2]] }, ext := 0 }); exact absurd this (by decide)
  · exact absurd ((h Sm Nat T (.other 1)).1 rfl) (by simp [T])

/-! ### The exceptions -/

/-- `UnknownProtocol(version)`: the version is the only argument, and the attribute `version`. -/
def UnknownE (f : Arg → ExcObj) : Prop := ∀ v, f v = { args := [v], attrs := [("version", v)] }
/-- `IncompleteRead(partial, expected)`: only `partial` is an argument; both are attributes. -/
def IncompleteE (f : Arg → Arg → ExcObj) : Prop := ∀ p e, f p e = { args := [p], attrs := [("partial", p), ("expected", e)] }
/-- `LineTooLong(line_type)`: the text with the limit. -/
def LineE (f : Nat → PStr → ExcObj) : Prop := ∀ n t, f n t = { args := [.str (cs "got more than " ++ intText n ++ cs " bytes when reading " ++ t)], attrs := [] }
/-- `repr` of an IncompleteRead: the name of the class, the number of bytes, and what is missing if that is known, also 0. -/
def ReprE (f : PStr → Bytes → Option Int → PStr) : Prop := (∀ c p, f c p none = c ++ cs "(" ++ intText p.length ++ cs " bytes read)") ∧ ∀ c p n, f c p (some n) = c ++ cs "(" ++ intText p.length ++ cs " bytes read, " ++ intText n ++ cs " more expected)"
/-- `BadStatusLine(line)`: a line that is false, None, 0 or empty, is replaced by its `repr`; it is the only argument, and the attribute `line`. -/
def BadE (f : Arg → ExcObj) : Prop := ∀ l, f l = let l' := if l = .none then .str (cs "None") else if l = .str [] then .str (cs "''") else if l = .bytes [] then .str (cs "b''") else if l = .int 0 then .str (cs "0") else l
  { args := [l'], attrs := [("line", l')] }
/-- `RemoteDisconnected(*pos)`: `line` is `"''"`; the arguments are those that OSError keeps: all of them, but two of three to five whose third, the name of a file, is not None. -/
def RemoteE (f : List Arg → ExcObj) : Prop := ∀ pos, f pos = { args := (match pos with | [a, b, .none] => [a, b, .none] | [a, b, .none, d] => [a, b, .none, d] | [a, b, .none, d, e] => [a, b, .none, d, e] | [a, b, _] => [a, b] | [a, b, _, _] => [a, b] | [a, b, _, _, _] => [a, b] | l => l), attrs := [("line", .str (cs "''"))] }
def ExcRow : Prop := UnknownE newUnknownProtocol ∧ IncompleteE newIncomplete ∧ LineE newLineTooLong ∧ ReprE incompleteRepr ∧ BadE newBadStatus ∧ RemoteE newRemote
theorem excRow : ExcRow := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨fun c p => ?_, fun c p n => ?_⟩, fun l => ?_, fun pos => ?_⟩
  · simp [incompleteRepr, cs]
  · simp [incompleteRepr, cs]
  · rcases l with _ | (_ | ⟨a, l⟩) | (_ | ⟨a, l⟩) | n
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases h : n = 0
      · subst h; rfl
      · unfold newBadStatus; split <;> simp_all
  · rcases pos with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, l⟩⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · cases c <;> simp [newRemote, newBadStatus]
    · cases c <;> simp [newRemote, newBadStatus]
    · cases c <;> simp [newRemote, newBadStatus]
    · simp [newRemote, newBadStatus]
/-- Wrong ones, three for each with a branch: no `repr` of a false line, or only of an empty str, or of every line; `expected` left out if it is 0, or always, or without the number of bytes; all arguments, or none, or two of any, stay in RemoteDisconnected; and for the constant bodies an argument too many, one too few, or another word. -/
theorem excWrong : ¬ UnknownE (fun v => { args := [], attrs := [("version", v)] }) ∧ ¬ IncompleteE (fun p e => { args := [p, e], attrs := [("partial", p), ("expected", e)] }) ∧ ¬ LineE (fun n t => { args := [.str (cs "got more than " ++ intText n ++ cs " bytes when reading the " ++ t)] }) ∧
    (¬ ReprE (fun c p e => incompleteRepr c p (if e = some 0 then none else e)) ∧ ¬ ReprE (fun c p _ => incompleteRepr c p none) ∧ ¬ ReprE (fun c _ e => incompleteRepr c [] e)) ∧
    (¬ BadE (fun l => { args := [l], attrs := [("line", l)] }) ∧ ¬ BadE (fun l => if l = .str [] then newBadStatus l else { args := [l], attrs := [("line", l)] }) ∧ ¬ BadE (fun l => match l with | .str s => { args := [.str (repr s)], attrs := [("line", .str (repr s))] } | l => newBadStatus l)) ∧
    (¬ RemoteE (fun pos => { args := pos, attrs := [("line", .str (cs "''"))] }) ∧ ¬ RemoteE (fun _ => { args := [], attrs := [("line", .str (cs "''"))] }) ∧ ¬ RemoteE (fun pos => { args := pos.take 2, attrs := [("line", .str (cs "''"))] })) := by
  refine ⟨fun h => absurd (h .none) (by decide +kernel), fun h => absurd (h .none .none) (by decide +kernel), fun h => absurd (h 0 []) (by decide +kernel), ⟨fun h => absurd (h.2 [] [] 0) (by decide +kernel), fun h => absurd (h.2 [] [] 0) (by decide +kernel), fun h => absurd (h.1 [] [1]) (by decide +kernel)⟩,
    ⟨fun h => absurd (h (.str [])) (by decide +kernel), fun h => absurd (h (.bytes [])) (by decide +kernel), fun h => absurd (h (.str [97])) (by decide +kernel)⟩, ⟨fun h => absurd (h [.int 1, .int 2, .int 3]) (by decide +kernel), fun h => absurd (h [.int 1]) (by decide +kernel), fun h => absurd (h [.int 1, .int 2, .none]) (by decide +kernel)⟩⟩

/-! ### `getallmatchingheaders` -/

/-- The lines that are found among those of `keys`, where `hit` says whether the line before was: one that begins with the name and a ':', without regard to the case of letters; and one that begins with white space after one that was found. -/
def Found (name : PStr) : Bool → List PStr → List PStr → Prop
  | _, [], out => out = []
  | hit, l :: ls, out => if lower (l.take (name.length + 1)) = name ++ [58] ∨ (hit = true ∧ ∃ c ∈ l.head?, UnicodeObj.isSpace c = true) then ∃ r, out = l :: r ∧ Found name true ls r else Found name false ls out
def MatchingE (f : PStr → List PStr → List PStr) : Prop := ∀ name keys out, Found (lower name) false keys out ↔ out = f name keys
/-- They, as a list. -/
def found (name : PStr) : Bool → List PStr → List PStr
  | _, [] => []
  | hit, l :: ls => if lower (l.take (name ++ [58]).length) = name ++ [58] ∨ (hit = true ∧ (l.take 1).any UnicodeObj.isSpace = true) then l :: found name true ls else found name false ls
theorem found_iff (name : PStr) : ∀ (keys : List PStr) (hit : Bool) (out : List PStr), Found name hit keys out ↔ out = found name hit keys
  | [], hit, out => by simp [Found, found]
  | l :: ls, hit, out => by
    have hs : (∃ c ∈ l.head?, UnicodeObj.isSpace c = true) ↔ (l.take 1).any UnicodeObj.isSpace = true := by cases l <;> simp
    unfold Found found; simp only [hs, List.length_append, List.length_singleton, found_iff name ls, exists_eq_right]
    split <;> rfl
theorem found_fold (name : PStr) : ∀ (keys : List PStr) (hit : Bool) (acc : List PStr), (keys.foldl (fun (q : Bool × List PStr) line =>
    let hit := if lower (line.take (name ++ [58]).length) = name ++ [58] then true else if ((line.take 1).any UnicodeObj.isSpace) then q.1 else false
    (hit, if hit then q.2 ++ [line] else q.2)) (hit, acc)).2 = acc ++ found name hit keys
  | [], hit, acc => by simp [found]
  | l :: ls, hit, acc => by
    unfold found; rw [List.foldl_cons, found_fold name ls]
    by_cases h1 : lower (l.take (name ++ [58]).length) = name ++ [58]
    · simp only [h1, ite_true, true_or, List.append_assoc, List.singleton_append]
    · by_cases h2 : (l.take 1).any UnicodeObj.isSpace = true
      · cases hit <;> simp only [h1, h2, ite_true, ite_false, false_or, and_true, Bool.false_eq_true, List.append_assoc, List.singleton_append]
      · simp only [h1, h2, ite_false, false_or, and_false, Bool.false_eq_true]
theorem matchingE : MatchingE matching := fun name keys out => by
  rw [found_iff]; unfold matching; rw [found_fold]; rfl
/-- Wrong ones: the name without its ':'; no lines that go on; every line that begins with white space. -/
theorem matchingWrong : ¬ MatchingE (fun name keys => keys.filter fun l => lower l = lower name) ∧ ¬ MatchingE (fun name keys => keys.filter fun l => lower (l.take (name.length + 1)) = lower name ++ [58]) ∧
    ¬ MatchingE (fun name keys => keys.filter fun l => lower (l.take (name.length + 1)) = lower name ++ [58] ∨ (l.take 1).any UnicodeObj.isSpace) := by
  have key (f : PStr → List PStr → List PStr) (keys : List PStr) (h : f [97] keys ≠ matching [97] keys) : ¬ MatchingE f := fun g => h (((matchingE [97] keys _).1 ((g [97] keys _).2 rfl)))
  exact ⟨key _ [[97]] (by decide +kernel), key _ [[65, 58, 98], [32]] (by decide +kernel), key _ [[32]] (by decide +kernel)⟩

end PyLean.CoreLibs.HttpMod
