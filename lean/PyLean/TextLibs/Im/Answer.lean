import PyLean.TextLibs.Im.Command

/-! Lib/imaplib.py: how IMAP4 reads the answer to a command; in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### _command_complete (:1234-1249) and _simple_command (:1501-1503) -/
/-- An abort stays an abort, and another error an error, with the name of the command before the text. -/
def told2 {β : Type} (name : V) (e : X) : M β := do
  let n ← strN name
  let t ← strE e
  if e.is "abort" = true then raise (abortX (cs "command: " ++ (n ++ (cs " => " ++ t)))) else raise (errX (cs "command: " ++ (n ++ (cs " => " ++ t))))
def Told2 {β : Type} (name : V) (e : X) (w : World) (s : S) (y : R β) : Prop := StrN name w s y fun n s => StrE e w s y fun t s => (e.is "abort" = true → y = (.error (abortX (cs "command: " ++ (n ++ (cs " => " ++ t)))), s)) ∧ (¬e.is "abort" = true → y = (.error (errX (cs "command: " ++ (n ++ (cs " => " ++ t)))), s))
theorem told2_iff {β : Type} {n e w s} {y : R β} : Told2 n e w s y ↔ y = told2 n e w s := by
  unfold told2; simp only [bind_run]
  exact strN_iff fun _ _ => strE_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def byeCheck (logout : V) : M V := do ifV logout (return .none) (call "self._check_bye")
def ByeCheck (logout : V) (w : World) (s : S) (y : R V) : Prop := IfV logout w s y (fun s => y = (.ok .none, s)) fun s => y = w.ask "self._check_bye" [] s
theorem byeCheck_iff {l w s y} : ByeCheck l w s y ↔ y = byeCheck l w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
theorem then_id {α : Type} (r : R α) : (Then r fun a s => (.ok a, s)) = r := by rcases r with ⟨_ | _, _⟩ <;> rfl
def commandComplete (name tag : V) : M V := do
  let logout ← cmpM .eq name (st "LOGOUT")
  let _ ← byeCheck logout
  let p ← tryX (do unpack2 (← call "self._get_tagged_response" [tag] [(cs "expect_bye", logout)])) ["error"] (told2 name)
  let _ ← byeCheck logout
  ifV (← cmpM .eq p.1 (st "BAD")) (do
    let n ← strN name
    let t ← strN p.1
    let d ← strN p.2
    raise (errX (n ++ (cs " command error: " ++ (t ++ (32 :: d)))))) (return Dt.tupleV [p.1, p.2])
/-- A BYE is looked for before and after the answer is read, but not for LOGOUT; BAD is an error; else the answer is a new pair of the type and the data. -/
def CompleteAt (name tag : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq name (st "LOGOUT") w s) y fun logout s => Got (ByeCheck logout w s) y fun _ s =>
  Got (fun z => Tried (fun x => On (w.ask "self._get_tagged_response" [tag] s [(cs "expect_bye", logout)]) x fun r s => Unpack2 r w s x fun a b s => x = (.ok (a, b), s)) ["error"] z (fun e s => Told2 name e w s z) fun a s => z = (.ok a, s)) y fun p s =>
  Got (ByeCheck logout w s) y fun _ s => Got (CmpAt .eq p.1 (st "BAD") w s) y fun r s => IfV r w s y
    (fun s => StrN name w s y fun n s => StrN p.1 w s y fun t s => StrN p.2 w s y fun d s => y = (.error (errX (n ++ (cs " command error: " ++ (t ++ (32 :: d))))), s)) fun s => y = (.ok (Dt.tupleV [p.1, p.2]), s)
theorem complete_iff {n t w s y} : CompleteAt n t w s y ↔ y = commandComplete n t w s := by
  unfold commandComplete; simp only [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => byeCheck_iff) fun _ _ => got_iff (fun _ => ?_) fun _ _ => got_iff (fun _ => byeCheck_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  · rw [try_run]; exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => (unpack2_iff (k := fun a s => (.ok a, s)) fun _ _ _ => Iff.rfl).trans (by rw [then_id])) (fun _ _ => told2_iff) fun _ _ => Iff.rfl
  · simp only [bind_run]; exact strN_iff fun _ _ => strN_iff fun _ _ => strN_iff fun _ _ => Iff.rfl
def simpleCommand (name : V) (args : List V) : M V := do call "self._command_complete" [name, ← call "self._command" (name :: args)]
def SimpleAt (name : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._command" (name :: args) s) y fun tag s => y = w.ask "self._command_complete" [name, tag] s
theorem simple_iff {n a w s y} : SimpleAt n a w s y ↔ y = simpleCommand n a w s := by unfold simpleCommand; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl

/-! ### _get_capabilities (:1252-1258) and _refresh_capabilities (:1261-1271) -/
/-- `dat == [None]` -/
def onlyNone (dat : V) : M V := match listOf dat with
  | some [x] => if known x = true then return .bool (decide (x = .none)) else call "==" [x, .none]
  | some _ => return .bool false
  | none => if known dat = true then return .bool false else call "==" [dat, V.list [.none]]
def OnlyNone (dat : V) (w : World) (s : S) (y : R V) : Prop := (∀ x, listOf dat = some [x] → (x = .none → y = (.ok (.bool true), s)) ∧ (x ≠ .none → (known x = true → y = (.ok (.bool false), s)) ∧ (¬known x = true → y = w.ask "==" [x, .none] s))) ∧
  (∀ l, listOf dat = some l → l.length ≠ 1 → y = (.ok (.bool false), s)) ∧ (listOf dat = none → (known dat = true → y = (.ok (.bool false), s)) ∧ (¬known dat = true → y = w.ask "==" [dat, V.list [.none]] s))
theorem onlyNone_iff {d w s y} : OnlyNone d w s y ↔ y = onlyNone d w s := by
  unfold OnlyNone onlyNone
  cases listOf d with
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  | some l =>
    match l with
    | [] => exact ⟨fun q => q.2.1 [] rfl (by simp), fun q => ⟨fun _ e => (by cases e), fun _ _ _ => q, fun e => by cases e⟩⟩
    | x :: z :: l => exact ⟨fun q => q.2.1 _ rfl (by simp), fun q => ⟨fun _ e => (by cases e), fun _ _ _ => q, fun e => by cases e⟩⟩
    | [x] =>
      have : ((x = .none → y = (.ok (.bool true), s)) ∧ (x ≠ .none → (known x = true → y = (.ok (.bool false), s)) ∧ (¬known x = true → y = w.ask "==" [x, .none] s))) ↔ y = (if known x = true then return .bool (decide (x = .none)) else call "==" [x, .none] : M V) w s := by
        by_cases h : x = .none
        · subst h; exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun n => absurd rfl n⟩⟩
        · rw [ite_run]; simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, decide_false]; exact if_iff Iff.rfl Iff.rfl
      dsimp only; rw [← this]
      exact ⟨fun q => q.1 x rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun _ e n => (by cases e; exact absurd rfl n), fun e => by cases e⟩⟩
/-- `self.capabilities = tuple(str(v, self._encoding).upper().split())` -/
def keepCaps (v : V) : M V := do
  let t ← text (← strIn v (← im "_encoding"))
  let t := t.flatMap UnicodeObj.toUpperFull
  set "self.capabilities" (Dt.tupleV ((cutAt UnicodeObj.isSpace (t.length + 1) t).map V.str))
  return .none
def KeepCaps (v : V) (w : World) (s : S) (y : R V) : Prop := Im s "_encoding" y fun e => Got (StrIn v e w s) y fun t s => IsText t s y fun t =>
  ∀ ws, CutAt UnicodeObj.isSpace ws (t.flatMap UnicodeObj.toUpperFull) → y = (.ok .none, s.put [(cs "self.capabilities", Dt.tupleV (ws.map V.str))])
theorem keepCaps_iff {v w s y} : KeepCaps v w s y ↔ y = keepCaps v w s := by
  unfold keepCaps; simp only [bind_run]
  refine im_iff fun _ => got_iff (fun _ => strIn_iff) fun _ _ => isText_iff fun t => ?_
  simp only [cutAt_iff _ _ _ (Nat.lt_succ_self _), forall_eq]; rfl
def getCapabilities : M V := do
  let (_, dat) ← unpack2 (← call "self.capability")
  ifV (← onlyNone dat) (raise (errX (cs "no CAPABILITY response from server"))) (do keepCaps (← lastItem dat))
/-- The words of the last response, in capitals, become self.capabilities. -/
def GetCapsAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.capability" [] s) y fun r s => Unpack2 r w s y fun _ dat s => Got (OnlyNone dat w s) y fun r s => IfV r w s y (fun s => y = (.error (errX (cs "no CAPABILITY response from server")), s))
  fun s => Got (LastItem dat w s) y fun v s => KeepCaps v w s y
theorem getCaps_iff {w s y} : GetCapsAt w s y ↔ y = getCapabilities w s := by
  unfold getCapabilities; rw [bind_run]
  refine on_iff fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]; exact got_iff (fun _ => onlyNone_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => lastItem_iff) fun _ _ => keepCaps_iff
def refreshCapabilities (consume : V) : M V := do
  onSome (← getK "untagged_responses" (st "CAPABILITY")) (fun _ => do
    let v ← lastItem (← atK "untagged_responses" (st "CAPABILITY"))
    let _ ← ifV consume (delK "untagged_responses" (st "CAPABILITY")) (return .none)
    keepCaps v) (do let _ ← call "self._get_capabilities"; return .none)
/-- A response that is there is used, and taken away when consume is true; without one the server is asked. -/
def RefreshAt (consume : V) (w : World) (s : S) (y : R V) : Prop := GetK "untagged_responses" (st "CAPABILITY") w s y (fun _ s => Got (AtK "untagged_responses" (st "CAPABILITY") w s) y fun l s => Got (LastItem l w s) y fun v s =>
  Got (fun z => IfV consume w s z (fun s => DelK "untagged_responses" (st "CAPABILITY") w s z) fun s => z = (.ok .none, s)) y fun _ s => KeepCaps v w s y) fun s => On (w.ask "self._get_capabilities" [] s) y fun _ s => y = (.ok .none, s)
theorem refresh_iff {c w s y} : RefreshAt c w s y ↔ y = refreshCapabilities c w s := by
  refine getK_iff (fun _ _ => ?_) fun _ => ?_ <;> simp only [bind_run]
  · exact got_iff (fun _ => atK_iff) fun _ _ => got_iff (fun _ => lastItem_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => delK_iff) fun _ => Iff.rfl) fun _ _ => keepCaps_iff
  · exact on_iff fun _ _ => Iff.rfl

/-! ### _get_response (:1274-1378) -/
def readLine : M V := call "self._get_line"
/-- `assert start_timeout is None or start_timeout > 0` -/
def goodTime (start : V) : M V := if start = V.none then return .none else do ifV (← cmpM .gt start (.int 0)) (return .none) (raise (builtinX "AssertionError" []))
def GoodTime (start : V) (w : World) (s : S) (y : R V) : Prop := (start = .none → y = (.ok .none, s)) ∧ (¬start = .none → Got (CmpAt .gt start (.int 0) w s) y fun r s => IfV r w s y (fun s => y = (.ok .none, s)) fun s => y = (.error (builtinX "AssertionError" []), s))
theorem goodTime_iff {t w s y} : GoodTime t w s y ↔ y = goodTime t w s := by unfold goodTime; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl)
/-- `try: resp = self._get_line() except TimeoutError: raise self._responsetimeout`, and the old timeout is set again whatever comes -/
def timedLine (start : V) : M V := do
  let _ ← goodTime start
  let saved ← method "gettimeout" (← im "sock") []
  let _ ← method "settimeout" (← im "sock") [start]
  finally_ (tryX readLine ["TimeoutError"] fun _ => raise (builtinX "_responsetimeout" ["TimeoutError", "OSError"])) (do let _ ← method "settimeout" (← im "sock") [saved]; pure ())
def TimedLine (start : V) (w : World) (s : S) (y : R V) : Prop := Got (GoodTime start w s) y fun _ s =>
  Im s "sock" y fun k => Got (Method "gettimeout" k [] [] w s) y fun saved s => Im s "sock" y fun k => Got (Method "settimeout" k [start] [] w s) y fun _ s =>
  ∀ z, Or (w.ask "self._get_line" [] s) ["TimeoutError"] z (fun _ s => z = (.error (builtinX "_responsetimeout" ["TimeoutError", "OSError"]), s)) (fun a s => z = (.ok a, s)) → Im z.2 "sock" y fun k => Got (Method "settimeout" k [saved] [] w z.2) y fun _ s => y = (z.1, s)
theorem timedLine_iff {t w s y} : TimedLine t w s y ↔ y = timedLine t w s := by
  unfold timedLine; simp only [bind_run]
  refine got_iff (fun _ => goodTime_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun saved _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ s => ?_
  · unfold finally_; simp only [try_run]
    have h : ∀ z : R V, Or (w.ask "self._get_line" [] s) ["TimeoutError"] z (fun _ s => z = (.error (builtinX "_responsetimeout" ["TimeoutError", "OSError"]), s)) (fun a s => z = (.ok a, s)) ↔ z = _ := fun z => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    simp only [h, forall_eq]
    refine (im_iff (w := w) (k := fun k s' => Then (method "settimeout" k [saved] [] w s') fun _ s => (_, s)) fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    simp only [bind_run, then_then, readLine, ask_run]; rfl
def firstLine (start : V) : M V := do
  if start = .bool false then readLine else do ifV (← im "sock") (timedLine start) readLine
def FirstLine (start : V) (w : World) (s : S) (y : R V) : Prop := (start = .bool false → y = w.ask "self._get_line" [] s) ∧ (¬start = .bool false → Im s "sock" y fun k => IfV k w s y (fun s => TimedLine start w s y) fun s => y = w.ask "self._get_line" [] s)
theorem firstLine_iff {t w s y} : FirstLine t w s y ↔ y = firstLine t w s := by unfold firstLine; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact im_iff fun _ => ifV_iff (fun _ => timedLine_iff) fun _ => Iff.rfl)
/-- `while resp == b'': resp = self._get_line()` -/
def skipBlank : Nat → V → M V | 0, _ => raise fuelX | n + 1, r => do ifV (← eqRaw r (bytesV [])) (do skipBlank n (← readLine)) (return r)
def SkipBlank (w : World) (y : R V) : Nat → V → S → Prop | 0, _, s => y = (.error fuelX, s) | n + 1, r, s => Got (EqRaw r (bytesV []) w s) y fun e s => IfV e w s y (fun s => On (w.ask "self._get_line" [] s) y fun r s => SkipBlank w y n r s) fun s => y = (.ok r, s)
theorem skipBlank_iff {w y} : ∀ n r s, SkipBlank w y n r s ↔ y = skipBlank n r w s
  | 0, _, _ => Iff.rfl
  | n + 1, r, s => by unfold SkipBlank skipBlank; rw [bind_run]; exact got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => skipBlank_iff n _ _) fun _ => Iff.rfl
/-- `while dat == b'' and depth > 0: dat = self._get_line()` -/
def skipIn (depth : V) : Nat → V → M V | 0, _ => raise fuelX | n + 1, d => do ifV (← eqRaw d (bytesV [])) (do ifV (← cmpM .gt depth (.int 0)) (do skipIn depth n (← readLine)) (return d)) (return d)
def SkipIn (depth : V) (w : World) (y : R V) : Nat → V → S → Prop | 0, _, s => y = (.error fuelX, s) | n + 1, d, s => Got (EqRaw d (bytesV []) w s) y fun e s => IfV e w s y (fun s => Got (CmpAt .gt depth (.int 0) w s) y fun g s => IfV g w s y (fun s => On (w.ask "self._get_line" [] s) y fun r s => SkipIn depth w y n r s) fun s => y = (.ok d, s)) fun s => y = (.ok d, s)
theorem skipIn_iff {p w y} : ∀ n r s, SkipIn p w y n r s ↔ y = skipIn p n r w s
  | 0, _, _ => Iff.rfl
  | n + 1, r, s => by unfold SkipIn skipIn; rw [bind_run]; exact got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => skipIn_iff n _ _) fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `str(self.mo.group(k), self._encoding)`, a text -/
def word (k : String) : M T := do let v ← group k; text (← strIn v (← im "_encoding"))
def Word {β : Type} (k : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Got (Group k w s) y fun v s => Im s "_encoding" y fun e => Got (StrIn v e w s) y fun t s => IsText t s y (K · s)
theorem word_iff {β : Type} {k w s} {y : R β} {K : T → S → Prop} {g : T → S → R β} (h : ∀ t s, K t s ↔ y = g t s) : Word k w s y K ↔ y = Then (word k w s) g := by
  unfold word; simp only [bind_run, then_then]; exact got_iff (fun _ => group_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => strIn_iff) fun _ _ => isText_iff fun _ => h _ _
/-- `int(v)`: of digits as bytes, which is what the pattern gives; more than 4300 of them are an error; another value is asked. -/
def intOf (v : V) : M V := onSome ((rawOf v).filter fun t => decide (t ≠ [] ∧ ∀ c ∈ t, 48 ≤ c ∧ c ≤ 57)) (fun t =>
  if 4300 < t.length then raise (builtinX "ValueError" [] (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num t.length ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit")))
  else return .int (t.foldl (fun n c => 10 * n + (c - 48)) 0 : Nat)) (toInt v)
/-- The number of the digits, of which the first is the highest -/
def valueOf : T → Nat | [] => 0 | c :: l => (c - 48) * 10 ^ l.length + valueOf l
theorem fold_value : ∀ (l : T) (n : Nat), l.foldl (fun n c => 10 * n + (c - 48)) n = n * 10 ^ l.length + valueOf l
  | [], n => by simp [valueOf]
  | c :: l, n => by simp only [List.foldl_cons, fold_value l, valueOf, List.length_cons, Nat.pow_succ]; rw [Nat.add_mul, ← Nat.add_assoc]; congr 2; rw [Nat.mul_comm 10 n, Nat.mul_assoc, Nat.mul_comm 10]
def IntOf (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome ((rawOf v).filter fun t => decide (t ≠ [] ∧ ∀ c ∈ t, 48 ≤ c ∧ c ≤ 57)) (fun t =>
  (4300 < t.length → y = (.error (builtinX "ValueError" [] (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num t.length ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit"))), s)) ∧ (¬4300 < t.length → y = (.ok (.int (valueOf t)), s))) (ToInt v w s y)
theorem intOf_iff {v w s y} : IntOf v w s y ↔ y = intOf v w s := onSome_iff (fun t => by rw [ite_run]; exact if_iff Iff.rfl (by rw [fold_value, Nat.zero_mul, Nat.zero_add]; rfl)) toInt_iff
/-- One turn for each literal that dat announces: its bytes are read, the pair of the line and them is kept, and the next line goes on. Blank lines are skipped as long as a parenthesis is open. -/
def pieces2 (typ : T) : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | n + 1, dat, depth => do ifV (← call "self._match" [← im "Literal", dat]) (do
      let size ← intOf (← group "size")
      let _ ← say 4 (leadS "read literal size " size)
      let data ← call "self.read" [size]
      let _ ← call "self._append_untagged" [.str typ, Dt.tupleV [dat, data]]
      let depth ← call "_paren_depth" [dat, depth]
      let dat ← skipIn depth n (← readLine)
      pieces2 typ n dat depth) (return dat)
def Pieces2 (typ : T) (w : World) (y : R V) : Nat → V → V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, dat, depth, s => Im s "Literal" y fun p => On (w.ask "self._match" [p, dat] s) y fun m s => IfV m w s y (fun s => Got (Group "size" w s) y fun v s => Got (IntOf v w s) y fun size s => Got (Say 4 (fun s x => LeadS "read literal size " size w s x) w s) y fun _ s =>
      On (w.ask "self.read" [size] s) y fun data s => On (w.ask "self._append_untagged" [.str typ, Dt.tupleV [dat, data]] s) y fun _ s => On (w.ask "_paren_depth" [dat, depth] s) y fun depth s =>
      On (w.ask "self._get_line" [] s) y fun d s => Got (fun z => SkipIn depth w z n d s) y fun dat s => Pieces2 typ w y n dat depth s) fun s => y = (.ok dat, s)
theorem pieces2_iff {t w y} : ∀ n d p s, Pieces2 t w y n d p s ↔ y = pieces2 t n d p w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, d, p, s => by
    unfold Pieces2 pieces2; simp only [bind_run]
    refine im_iff fun _ => on_iff fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
    simp only [bind_run]
    exact got_iff (fun _ => group_iff) fun _ _ => got_iff (fun _ => intOf_iff) fun _ _ => got_iff (fun _ => say_iff fun _ _ => leadS_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => skipIn_iff _ _ _) fun _ _ => pieces2_iff n _ _ _
/-- The end of a command: its tag must be one that waits, and gets the pair of the type and the list of the data. -/
def taggedLine (resp : V) : M (Option (T × V)) := do
  let tag ← group "tag"
  onSome (← getK "tagged_commands" tag) (fun _ => do
    let typ ← word "type"
    let dat ← group "data"
    let _ ← putK "tagged_commands" tag (Dt.tupleV [.str typ, V.list [dat]])
    return some (typ, dat)) (do let _ ← abortWith "unexpected tagged response: " resp; return none)
def TaggedLine (resp : V) (w : World) (s : S) (y : R (Option (T × V))) : Prop := Got (Group "tag" w s) y fun tag s => GetK "tagged_commands" tag w s y
  (fun _ s => Word "type" w s y fun typ s => Got (Group "data" w s) y fun dat s => Got (PutK "tagged_commands" tag (Dt.tupleV [.str typ, V.list [dat]]) w s) y fun _ s => y = (.ok (some (typ, dat)), s)) fun s => Got (AbortWith "unexpected tagged response: " resp w s) y fun _ s => y = (.ok none, s)
theorem taggedLine_iff {r w s y} : TaggedLine r w s y ↔ y = taggedLine r w s := by
  unfold taggedLine; rw [bind_run]
  refine got_iff (fun _ => group_iff) fun _ _ => getK_iff (fun _ _ => ?_) fun _ => ?_ <;> simp only [bind_run]
  · exact word_iff fun _ _ => got_iff (fun _ => group_iff) fun _ _ => got_iff (fun _ => putK_iff) fun _ _ => Iff.rfl
  · exact got_iff (fun _ => abortWith_iff) fun _ _ => Iff.rfl
/-- A compiled pattern: its source and its flags -/
def patV (src : String) (flags : Int) : V := V.list [cls "re.compile", bytesV (cs src), .int flags]
/-- The three patterns that the module compiles itself (:106, :124, :125) -/
def untaggedresponseP : V := patV "\\* (?P<type>[A-Z-]+)( (?P<data>.*))?" 0
def continuationP : V := patV "\\+( (?P<data>.*))?" 0
def responsecodeP : V := patV "\\[(?P<type>[A-Z-]+)( (?P<data>.*))?\\]" 0
/-- The data behind the number of a status response, or None -/
def second (resp : V) : M V := do
  ifV (← call "self._match" [untaggedresponseP, resp]) (return .none) (do ifV (← call "self._match" [← im "Untagged_status", resp]) (group "data2") (return .none))
def Second (resp : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._match" [untaggedresponseP, resp] s) y fun m s => IfV m w s y (fun s => y = (.ok .none, s))
  fun s => Im s "Untagged_status" y fun p => On (w.ask "self._match" [p, resp] s) y fun m s => IfV m w s y (fun s => Group "data2" w s y) fun s => y = (.ok .none, s)
theorem second_iff {r w s y} : Second r w s y ↔ y = second r w s := by
  unfold second; rw [bind_run]
  exact on_iff fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by simp only [bind_run]; exact im_iff fun _ => on_iff fun _ _ => ifV_iff (fun _ => group_iff) fun _ => Iff.rfl
/-- With neither a match for a response nor for a status only a continuation is left; its data are kept. -/
def goOnLine (resp : V) : M (Option (T × V)) := do
  ifV (← call "self._match" [continuationP, resp]) (do set "self.continuation_response" (← group "data"); return none) (do let _ ← abortWith "unexpected response: " resp; return none)
def GoOnLine (resp : V) (w : World) (s : S) (y : R (Option (T × V))) : Prop := On (w.ask "self._match" [continuationP, resp] s) y fun m s => IfV m w s y (fun s => Got (Group "data" w s) y fun d s => y = (.ok none, s.put [(cs "self.continuation_response", d)]))
  fun s => Got (AbortWith "unexpected response: " resp w s) y fun _ s => y = (.ok none, s)
theorem goOnLine_iff {r w s y} : GoOnLine r w s y ↔ y = goOnLine r w s := by
  unfold goOnLine; rw [bind_run]
  exact on_iff fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => group_iff) fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => abortWith_iff) fun _ _ => Iff.rfl
/-- An untagged response; none for a continuation -/
def untaggedLine (n : Nat) (resp : V) : M (Option (T × V)) := do
  let dat2 ← second resp
  if (← im "mo") = .none then goOnLine resp else do
    let typ ← word "type"
    let dat ← group "data"
    let dat ← ifV dat2 (do addM (← addM (noneToEmpty dat) (bytesV [32])) dat2) (return noneToEmpty dat)
    let dat ← pieces2 typ n dat (.int 0)
    let _ ← call "self._append_untagged" [.str typ, dat]
    return some (typ, dat)
def UntaggedLine (n : Nat) (resp : V) (w : World) (s : S) (y : R (Option (T × V))) : Prop := Got (Second resp w s) y fun dat2 s => Im s "mo" y fun m => (m = .none → GoOnLine resp w s y) ∧ (¬m = .none → Word "type" w s y fun typ s => Got (Group "data" w s) y fun dat s =>
  Got (fun z => IfV dat2 w s z (fun s => Got (AddAt (if dat = .none then bytesV [] else dat) (bytesV [32]) w s) z fun d s => AddAt d dat2 w s z) fun s => z = (.ok (if dat = .none then bytesV [] else dat), s)) y fun dat s =>
  Got (fun z => Pieces2 typ w z n dat (.int 0) s) y fun dat s => On (w.ask "self._append_untagged" [.str typ, dat] s) y fun _ s => y = (.ok (some (typ, dat)), s))
theorem untaggedLine_iff {n r w s y} : UntaggedLine n r w s y ↔ y = untaggedLine n r w s := by
  unfold untaggedLine; simp only [bind_run]
  refine got_iff (fun _ => second_iff) fun _ _ => im_iff fun _ => ?_
  rw [ite_run]; refine if_iff goOnLine_iff ?_
  simp only [bind_run]
  exact word_iff fun _ _ => got_iff (fun _ => group_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => add_iff) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => pieces2_iff _ _ _ _) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The information in brackets behind OK, NO and BAD is a response too, whose type is the type from then on. -/
def bracket (typ : T) (dat : V) : M T :=
  if typ = cs "OK" ∨ typ = cs "NO" ∨ typ = cs "BAD" then do ifV (← call "self._match" [responsecodeP, dat]) (do let t ← word "type"; let _ ← call "self._append_untagged" [.str t, ← group "data"]; return t) (return typ) else return typ
def Bracket (typ : T) (dat : V) (w : World) (s : S) (y : R T) : Prop := (typ = cs "OK" ∨ typ = cs "NO" ∨ typ = cs "BAD" → On (w.ask "self._match" [responsecodeP, dat] s) y fun m s => IfV m w s y
  (fun s => Word "type" w s y fun t s => Got (Group "data" w s) y fun d s => On (w.ask "self._append_untagged" [.str t, d] s) y fun _ s => y = (.ok t, s)) fun s => y = (.ok typ, s)) ∧ (¬(typ = cs "OK" ∨ typ = cs "NO" ∨ typ = cs "BAD") → y = (.ok typ, s))
theorem bracket_iff {t d w s y} : Bracket t d w s y ↔ y = bracket t d w s := by
  unfold bracket; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  rw [bind_run]
  exact on_iff fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact word_iff fun _ _ => got_iff (fun _ => group_iff) fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
def badNews (typ : T) (dat : V) : M V := dbg 1 (if typ = cs "NO" ∨ typ = cs "BAD" ∨ typ = cs "BYE" then do let d ← reprN 9 dat; mesg (.str (typ ++ (cs " response: " ++ d))) else return .none) (return .none)
def BadNews (typ : T) (dat : V) (w : World) (s : S) (y : R V) : Prop := Dbg 1 w s y (fun s => (typ = cs "NO" ∨ typ = cs "BAD" ∨ typ = cs "BYE" → ReprN w y 9 dat s fun d s => y = w.ask "self._mesg" [.str (typ ++ (cs " response: " ++ d))] s) ∧ (¬(typ = cs "NO" ∨ typ = cs "BAD" ∨ typ = cs "BYE") → y = (.ok .none, s))) fun s => y = (.ok .none, s)
theorem badNews_iff {t d w s y} : BadNews t d w s y ↔ y = badNews t d w s := dbg_iff (fun _ => by rw [ite_run]; exact if_iff (by rw [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl) Iff.rfl) fun _ => Iff.rfl
def getResponse (n : Nat) (start : V) : M V := do
  let resp ← skipBlank n (← firstLine start)
  let r ← ifV (← call "self._match" [← im "tagre", resp]) (taggedLine resp) (untaggedLine n resp)
  onSome r (fun p => do let typ ← bracket p.1 p.2; let _ ← badNews typ p.2; return resp) (return .none)
/-- n bounds the turns of the loops. The first line that is not blank is the answer, or None when it asks for the continuation. -/
def ResponseAt (n : Nat) (start : V) (w : World) (s : S) (y : R V) : Prop := Got (FirstLine start w s) y fun r s => Got (fun z => SkipBlank w z n r s) y fun resp s => Im s "tagre" y fun p => On (w.ask "self._match" [p, resp] s) y fun m s =>
  Got (fun z => IfV m w s z (fun s => TaggedLine resp w s z) fun s => UntaggedLine n resp w s z) y fun r s => OnSome r (fun p => Got (Bracket p.1 p.2 w s) y fun typ s => Got (BadNews typ p.2 w s) y fun _ s => y = (.ok resp, s)) (y = (.ok .none, s))
theorem response_iff {n t w s y} : ResponseAt n t w s y ↔ y = getResponse n t w s := by
  unfold getResponse; simp only [bind_run]
  exact got_iff (fun _ => firstLine_iff) fun _ _ => got_iff (fun _ => skipBlank_iff _ _ _) fun _ _ => im_iff fun _ => on_iff fun _ _ => got_iff (fun _ => ifV_iff (fun _ => taggedLine_iff) fun _ => untaggedLine_iff) fun _ _ =>
    onSome_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => bracket_iff) fun _ _ => got_iff (fun _ => badNews_iff) fun _ _ => Iff.rfl) Iff.rfl
theorem skipBlank_le : ∀ n r, Le (skipBlank n r) (skipBlank (n + 1) r)
  | 0, _ => le_none _
  | n + 1, _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => skipBlank_le n _) (le_refl _)
theorem skipIn_le (p : V) : ∀ n r, Le (skipIn p n r) (skipIn p (n + 1) r)
  | 0, _ => le_none _
  | n + 1, _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => skipIn_le p n _) (le_refl _)) (le_refl _)
theorem pieces2_le (t : T) : ∀ n d p, Le (pieces2 t n d p) (pieces2 t (n + 1) d p)
  | 0, _, _ => le_none _
  | n + 1, _, _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
      le_bind (le_refl _) fun _ => le_bind (skipIn_le _ n _) fun _ => pieces2_le t n _ _) (le_refl _)
theorem response_settled (start) : Settled fun n => getResponse n start := settled fun n =>
  le_bind (le_refl _) fun _ => le_bind (skipBlank_le n _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (le_refl _) (
    le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (pieces2_le _ n _ _) fun _ => le_refl _))) fun _ => le_refl _

/-! ### _get_tagged_response (:1381-1411) and _untagged_response (:1506-1515) -/
/-- `self.n.pop(k)`, where none stands for a key that is not there: an empty dict does not even hash the key (Objects/dictobject.c:3295-3300). -/
def popK (n : String) (k : V) : M (Option V) := do
  let i ← loaded n
  let l ← pairsD ("self." ++ n) i
  if l = [] then return none else (do
    let l ← hashedD ("self." ++ n) i k
    onSome (← fun _ s => (.ok (findIn s k l), s)) (fun v => do let _ ← (fun w s => writeD ("self." ++ n) i (eraseK (keyText s) k l) w s : M V); return some v) (return none))
def PopK (n : String) (k : V) (w : World) (s : S) (y : R (Option V)) : Prop := Loaded n s y fun i => PairsD ("self." ++ n) i s y fun l => (l = [] → y = (.ok none, s)) ∧ (¬l = [] →
  HashedD ("self." ++ n) i k w s y fun l s => FindIn s k l (fun v => ∀ r, Erased (keyText s) l k r → Got (WriteD ("self." ++ n) i r s) y fun _ s => y = (.ok (some v), s)) (y = (.ok none, s)))
theorem popK_iff {n k w s y} : PopK n k w s y ↔ y = popK n k w s := by
  unfold popK; simp only [bind_run]
  refine loaded_iff fun i => pairsD_iff fun l => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  rw [bind_run]
  refine hashedD_iff fun l s => (findIn_iff (p := fun v => Then (writeD ("self." ++ n) i (eraseK (keyText s) k l) w s) fun _ s => (.ok (some v), s)) (q := (.ok none, s)) (fun _ => by simp only [erased_iff, forall_eq]; exact got_iff (fun _ => writeD_iff) fun _ _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  rw [bind_run, then_ok]; cases findIn s k l <;> rfl
def readMore : M V := tryX (call "self._get_response") ["abort"] fun e => do let _ ← dbg 1 (call "self.print_log") (return .none); raise e
def ReadMore (w : World) (s : S) (y : R V) : Prop := Or (w.ask "self._get_response" [] s) ["abort"] y (fun e s => Got (fun z => Dbg 1 w s z (fun s => z = w.ask "self.print_log" [] s) fun s => z = (.ok .none, s)) y fun _ s => y = (.error e, s)) fun a s => y = (.ok a, s)
theorem readMore_iff {w s y} : ReadMore w s y ↔ y = readMore w s := by unfold readMore; rw [try_run]; exact or_iff (fun _ _ => by rw [bind_run]; exact got_iff (fun _ => dbg_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def getTagged (tag expect : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let result ← atK "tagged_commands" tag
    if ¬result = .none then do let _ ← delK "tagged_commands" tag; return result else do
      let bye ← (do ifV expect (do onSome (← popK "untagged_responses" (st "BYE")) (fun v => return v) (return .none)) (return .none) : M V)
      if ¬bye = .none then return Dt.tupleV [st "BYE", bye] else do
        let _ ← call "self._check_bye"
        let _ ← readMore
        getTagged tag expect n
/-- The result of the command, which is taken away; until it is there, each turn reads one more response. For LOGOUT a BYE is a result; else a BYE is looked for before each reading. -/
def TaggedAt (tag expect : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (AtK "tagged_commands" tag w s) y fun result s => (¬result = .none → Got (DelK "tagged_commands" tag w s) y fun _ s => y = (.ok result, s)) ∧ (¬¬result = .none →
    Got (fun z => IfV expect w s z (fun s => Got (PopK "untagged_responses" (st "BYE") w s) z fun o s => OnSome o (fun v => z = (.ok v, s)) (z = (.ok .none, s))) fun s => z = (.ok .none, s)) y fun bye s =>
    (¬bye = .none → y = (.ok (Dt.tupleV [st "BYE", bye]), s)) ∧ (¬¬bye = .none → On (w.ask "self._check_bye" [] s) y fun _ s => Got (ReadMore w s) y fun _ s => TaggedAt tag expect w y n s))
theorem tagged_iff {t e w y} : ∀ n s, TaggedAt t e w y n s ↔ y = getTagged t e n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold TaggedAt getTagged; rw [bind_run]
    refine got_iff (fun _ => atK_iff) fun _ _ => ?_
    rw [ite_run]; refine if_iff (by rw [bind_run]; exact got_iff (fun _ => delK_iff) fun _ _ => Iff.rfl) ?_
    rw [bind_run]
    refine got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => popK_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) fun _ => Iff.rfl) fun _ _ => ?_
    rw [ite_run]; refine if_iff Iff.rfl ?_
    simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => readMore_iff) fun _ _ => tagged_iff n _
theorem tagged_le (t e : V) : ∀ n, Le (getTagged t e n) (getTagged t e (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => tagged_le t e n))
def untaggedText (name data : V) : M V := do let n ← strN name; let d ← strN data; return .str (cs "untagged_responses[" ++ (n ++ (cs "] => " ++ d)))
def untaggedResponse (typ dat name : V) : M V := do
  ifV (← cmpM .eq typ (st "NO")) (return Dt.tupleV [typ, dat]) (do
    onSome (← getK "untagged_responses" name) (fun _ => do
      let data ← (do onSome (← popK "untagged_responses" name) (fun v => return v) (noKey name) : M V)
      let _ ← say 5 (untaggedText name data)
      return Dt.tupleV [typ, data]) (return Dt.tupleV [typ, V.list [.none]]))
/-- For NO the given data; else the responses that were kept under the name, which are taken away, or a new list with None. -/
def UntaggedAt (typ dat name : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq typ (st "NO") w s) y fun r s => IfV r w s y (fun s => y = (.ok (Dt.tupleV [typ, dat]), s)) fun s => GetK "untagged_responses" name w s y
  (fun _ s => Got (fun z => Got (PopK "untagged_responses" name w s) z fun o s => OnSome o (fun v => z = (.ok v, s)) (NoKey name s z)) y fun data s =>
    Got (Say 5 (fun s x => StrN name w s x fun n s => StrN data w s x fun d s => x = (.ok (.str (cs "untagged_responses[" ++ (n ++ (cs "] => " ++ d)))), s)) w s) y fun _ s => y = (.ok (Dt.tupleV [typ, data]), s))
  fun s => y = (.ok (Dt.tupleV [typ, V.list [.none]]), s)
theorem untagged_iff {t d n w s y} : UntaggedAt t d n w s y ↔ y = untaggedResponse t d n w s := by
  unfold untaggedResponse; rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => getK_iff (fun _ _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  exact got_iff (fun _ => got_iff (fun _ => popK_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) noKey_iff) fun _ _ => got_iff (fun _ => say_iff fun _ _ => by unfold untaggedText; simp only [bind_run]; exact strN_iff fun _ _ => strN_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
