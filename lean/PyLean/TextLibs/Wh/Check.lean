import PyLean.TextLibs.Wh.Valid

/-! Lib/wsgiref/validate.py:295-438, CPython 3.15.2: the checks, with their laws. A message is made before the check is looked at, so an exception of a `repr` comes out also where the check holds. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- `check_string_type(v, title)` for a title that is a text: the text itself -/
def needText (v : V) (title : String) : M T := textOr v (fun t => return t) do let r ← repA v; raise (assertX (cs title ++ (cs " must be of type str (got " ++ (r ++ cs ")"))))
def NeedText {β : Type} (v : V) (title : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := TextOr v (fun t => K t s) (RepW w y .whole v s fun r s => y = (.error (builtinX "AssertionError" [] (cs title ++ (cs " must be of type str (got " ++ (r ++ cs ")")))), s))
theorem needText_iff {β : Type} {v title w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NeedText v title w s y K ↔ y = Then (needText v title w s) k := textOr_then (fun _ => h _ _) (by simp only [bind_run, then_then]; exact repW_iff fun _ _ => Iff.rfl)
/-- `t.split(None, 1)[0]` -/
def firstWord (t : T) : M T := match Pdb.words t with | [] => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")) | a :: _ => return a
def FirstWord {β : Type} (t : T) (s : S) (y : R β) (K : T → S → Prop) : Prop := ∀ l, Pdb.Words t l → (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧ ∀ a r, l = a :: r → K a s
theorem firstWord_iff {β : Type} {t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FirstWord t s y K ↔ y = Then (firstWord t w s) k := by
  unfold FirstWord firstWord; rw [one_iff fun _ => Pdb.words_iff.trans eq_comm]; cases Pdb.words t with
  | nil => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => by cases e⟩⟩
  | cons a r => exact Iff.trans ⟨fun g => g.2 a r rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ (h _ _)
/-- `int(t)`, a call of the outside that gives an int -/
def intM (t : T) : M Int := do match ← call "int" [.str t] with | .int n => return n | _ => raise badShape
def IntAt {β : Type} (t : T) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := On (w.ask "int" [.str t] s) y fun v s => (∀ n, v = .int n → K n s) ∧ ((∀ n, v ≠ .int n) → y = (.error badShape, s))
theorem intM_iff {β : Type} {t w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IntAt t w s y K ↔ y = Then (intM t w s) k := by
  unfold IntAt intM; rw [bind_run, then_then]; refine on_iff fun v s => ?_; cases v with
  | int n => exact Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => absurd rfl (e n)⟩⟩ (h _ _)
  | _ => exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
/-- The attributes l in turn: v is asked for each, and its repr is taken, too. -/
def needsAll (what : String) (v : V) : List String → M V
  | [] => return .none
  | n :: l => do let b ← hasA v n; let r ← repA v; if b = true then needsAll what v l else raise (assertX (cs what ++ (cs " (" ++ (r ++ (cs ") doesn't have the attribute " ++ cs n)))))
def NeedsAll (what : String) (v : V) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok .none, s)
  | n :: l, s => HasA v n w s y fun b s => RepW w y .whole v s fun r s => (b = true → NeedsAll what v w y l s) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs what ++ (cs " (" ++ (r ++ (cs ") doesn't have the attribute " ++ cs n))))), s))
theorem needsAll_iff {what v w} {y : R V} : ∀ {l s}, NeedsAll what v w y l s ↔ y = needsAll what v l w s
  | [], _ => Iff.rfl
  | _ :: _, _ => by unfold NeedsAll needsAll; simp only [bind_run, ite_run]; exact hasA_iff fun _ _ => repW_iff fun _ _ => if_iff needsAll_iff Iff.rfl
def checkInput (v : V) : M V := needsAll "wsgi.input" v ["read", "readline", "readlines", "__iter__"]
def CheckInputAt (v : V) (w : World) (s : S) (y : R V) : Prop := NeedsAll "wsgi.input" v w y ["read", "readline", "readlines", "__iter__"] s
theorem checkInput_iff {v w s y} : CheckInputAt v w s y ↔ y = checkInput v w s := needsAll_iff
def checkErrors (v : V) : M V := needsAll "wsgi.errors" v ["flush", "write", "writelines"]
def CheckErrorsAt (v : V) (w : World) (s : S) (y : R V) : Prop := NeedsAll "wsgi.errors" v w y ["flush", "write", "writelines"] s
theorem checkErrors_iff {v w s y} : CheckErrorsAt v w s y ↔ y = checkErrors v w s := needsAll_iff

/-! ### check_status (:372-384) -/
def warnW (t : T) : M V := do let _ ← call "warnings.warn" [.str t, cls "WSGIWarning"]; return .none
def WarnW (t : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.warn" [.str t, .meth (cs "WSGIWarning")] s) y fun _ s => y = (.ok .none, s)
theorem warnW_iff {t w s y} : WarnW t w s y ↔ y = warnW t w s := by unfold WarnW warnW; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def checkStatus (v : V) : M V := do
  let t ← needText v "Status"; let c ← firstWord t; let r ← repA (.str c)
  if c.length = 3 then do
    let n ← intM c; let m ← numT n
    if 100 ≤ n then do
      if t.length < 4 ∨ t[3]? ≠ some 32 then do let r ← repA (.str t); warnW (cs "The status string (" ++ (r ++ cs ") should be a three-digit integer followed by a single space and a status explanation")) else return .none
    else raise (assertX (cs "Status code is invalid: " ++ m))
  else raise (assertX (cs "Status codes must be three characters: " ++ r))
def CheckStatusAt (v : V) (w : World) (s : S) (y : R V) : Prop := NeedText v "Status" w s y fun t s => FirstWord t s y fun c s => RepW w y .whole (.str c) s fun r s =>
  (c.length = 3 → IntAt c w s y fun n s => IsNumT n s y fun m => (100 ≤ n → (t.length < 4 ∨ t[3]? ≠ some 32 → RepW w y .whole (.str t) s fun r s => WarnW (cs "The status string (" ++ (r ++ cs ") should be a three-digit integer followed by a single space and a status explanation")) w s y) ∧
      (¬(t.length < 4 ∨ t[3]? ≠ some 32) → y = (.ok .none, s))) ∧ (¬100 ≤ n → y = (.error (builtinX "AssertionError" [] (cs "Status code is invalid: " ++ m)), s))) ∧
  (¬c.length = 3 → y = (.error (builtinX "AssertionError" [] (cs "Status codes must be three characters: " ++ r)), s))
theorem checkStatus_iff {v w s y} : CheckStatusAt v w s y ↔ y = checkStatus v w s := by
  unfold CheckStatusAt checkStatus; simp only [bind_run, ite_run]
  exact needText_iff fun _ _ => firstWord_iff fun _ _ => repW_iff fun _ _ => if_iff (intM_iff fun _ _ => num_iff fun _ => if_iff (if_iff (repW_iff fun _ _ => warnW_iff) Iff.rfl) Iff.rfl) Iff.rfl

/-! ### check_headers (:386-409) -/
/-- A letter of ASCII -/
abbrev Alpha (c : Nat) : Prop := (97 ≤ c ∧ c ≤ 122) ∨ (65 ≤ c ∧ c ≤ 90)
/-- `^[a-zA-Z][a-zA-Z0-9\\-_]*$`, for a text without a line feed -/
abbrev GoodName (n : T) : Prop := n ≠ [] ∧ (∀ c ∈ n.take 1, Alpha c) ∧ ∀ c ∈ n.drop 1, Alpha c ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 45 ∨ c = 95
/-- c is the first character of v that is under 32. -/
def FirstLow (v : T) (c : Nat) : Prop := ∃ a r, v = a ++ c :: r ∧ c < 32 ∧ ∀ d ∈ a, ¬d < 32
def lowIn (v : T) : Option Nat := v.find? fun c => decide (c < 32)
theorem lowIn_iff {v c} : FirstLow v c ↔ lowIn v = some c := by
  unfold FirstLow lowIn; rw [List.find?_eq_some_iff_append]; constructor
  · rintro ⟨a, r, e, h, g⟩; exact ⟨by simpa using h, a, r, e, fun d m => by simpa using g d m⟩
  · rintro ⟨h, a, r, e, g⟩; exact ⟨a, r, e, by simpa using h, fun d m => by simpa using g d m⟩
def headPair (n v : V) : M Unit := do
  let n ← needText n "Header name"; let v ← needText v "Header value"; let rv ← repA (.str v); let rn ← repA (.str n)
  if lowerT' n = cs "status" then raise (assertX (cs "The Status header cannot be used; it conflicts with CGI script, and HTTP status is not given through headers (value: " ++ (rv ++ cs ").")))
  else if 10 ∈ n ∨ 58 ∈ n then raise (assertX (cs "Header names may not contain ':' or '\\n': " ++ rn))
  else if GoodName n then do
    if n.getLast? = some 45 ∨ n.getLast? = some 95 then raise (assertX (cs "Names may not end in '-' or '_': " ++ rn))
    else match lowIn v with | some c => do let rc ← repA (.str [c]); raise (assertX (cs "Bad header value: " ++ (rv ++ (cs " (bad char: " ++ (rc ++ cs ")"))))) | none => return ()
  else raise (assertX (cs "Bad header name: " ++ rn))
def HeadPair {β : Type} (n v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := NeedText n "Header name" w s y fun n s => NeedText v "Header value" w s y fun v s => RepW w y .whole (.str v) s fun rv s => RepW w y .whole (.str n) s fun rn s =>
  (lowerT' n = cs "status" → y = (.error (builtinX "AssertionError" [] (cs "The Status header cannot be used; it conflicts with CGI script, and HTTP status is not given through headers (value: " ++ (rv ++ cs ")."))), s)) ∧ (¬lowerT' n = cs "status" →
  (10 ∈ n ∨ 58 ∈ n → y = (.error (builtinX "AssertionError" [] (cs "Header names may not contain ':' or '\\n': " ++ rn)), s)) ∧ (¬(10 ∈ n ∨ 58 ∈ n) → (GoodName n →
    (n.getLast? = some 45 ∨ n.getLast? = some 95 → y = (.error (builtinX "AssertionError" [] (cs "Names may not end in '-' or '_': " ++ rn)), s)) ∧ (¬(n.getLast? = some 45 ∨ n.getLast? = some 95) →
      (∀ c, FirstLow v c → RepW w y .whole (.str [c]) s fun rc s => y = (.error (builtinX "AssertionError" [] (cs "Bad header value: " ++ (rv ++ (cs " (bad char: " ++ (rc ++ cs ")"))))), s)) ∧ ((∀ c, ¬FirstLow v c) → K s))) ∧
    (¬GoodName n → y = (.error (builtinX "AssertionError" [] (cs "Bad header name: " ++ rn)), s))))
theorem headPair_iff {β : Type} {n v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : HeadPair n v w s y K ↔ y = Then (headPair n v w s) k := by
  unfold HeadPair headPair; simp only [bind_run, then_then]
  refine needText_iff fun n _ => needText_iff fun v s => repW_iff fun rv _ => repW_iff fun rn _ => ?_
  simp only [ite_run, then_ite]; refine if_iff Iff.rfl (if_iff Iff.rfl (if_iff (if_iff Iff.rfl ?_) Iff.rfl)); simp only [lowIn_iff]
  cases lowIn v with
  | none => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (h _)
  | some c => refine Iff.trans ⟨fun g => g.1 c rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => absurd rfl (e c)⟩⟩ ?_
              dsimp only; rw [bind_run, then_then]; exact repW_iff fun _ _ => Iff.rfl
def headItem (k : Kinds) (x : V) : M Unit := do
  let r ← repA x
  if isTuple x = true then match x with | .cons n (.cons v .nil) => headPair n v | _ => raise plainX
  else raise (assertX (cs "Individual headers (" ++ (r ++ (cs ") must be of type tuple: " ++ typeR k x))))
def HeadItem {β : Type} (k : Kinds) (w : World) (y : R β) (x : V) (s : S) (K : S → Prop) : Prop := RepW w y .whole x s fun r s =>
  (isTuple x = true → (∀ n v, x = V.list [n, v] → HeadPair n v w s y K) ∧ ((∀ n v, x ≠ V.list [n, v]) → y = (.error (builtinX "AssertionError" [] []), s))) ∧
  (¬isTuple x = true → y = (.error (builtinX "AssertionError" [] (cs "Individual headers (" ++ (r ++ (cs ") must be of type tuple: <class '" ++ (k.fullOf x ++ cs "'>"))))), s))
theorem headItem_iff {β : Type} {q w} {y : R β} (x : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : HeadItem q w y x s K ↔ y = Then (headItem q x w s) k := by
  unfold HeadItem headItem; rw [bind_run, then_then]; refine repW_iff fun _ _ => ?_; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl
  split
  · rename_i n v; exact Iff.trans ⟨fun g => g.1 n v rfl, fun g => ⟨fun _ _ e => (by cases e; exact g), fun e => absurd rfl (e n v)⟩⟩ (headPair_iff h)
  · rename_i ne; exact ⟨fun g => g.2 fun n v e => ne n v e, fun g => ⟨fun n v e => absurd e (ne n v), fun _ => g⟩⟩
def checkHeaders (a : Kinds × V) : M V := do let r ← repA a.2; match listIn a.2 with | some l => do let _ ← Ut.eachM (headItem a.1) l; return .none | none => raise (assertX (cs "Headers (" ++ (r ++ (cs ") must be of type list: " ++ typeR a.1 a.2))))
def CheckHeadersAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2 s fun r s => (∀ l, listIn a.2 = some l → Ut.Each (HeadItem a.1 w y) l s fun s => y = (.ok .none, s)) ∧
  (listIn a.2 = none → y = (.error (builtinX "AssertionError" [] (cs "Headers (" ++ (r ++ (cs ") must be of type list: <class '" ++ (a.1.fullOf a.2 ++ cs "'>"))))), s))
theorem checkHeaders_iff {a w s y} : CheckHeadersAt a w s y ↔ y = checkHeaders a w s := by
  unfold CheckHeadersAt checkHeaders; rw [bind_run]; refine repW_iff fun _ _ => ?_; rw [opt_two]; cases listIn a.2 with
  | none => exact Iff.rfl
  | some l => dsimp only; rw [bind_run]; exact Ut.each_iff (fun x s K k h => headItem_iff x s K k h) fun _ => Iff.rfl

/-! ### check_content_type, check_exc_info, check_iterator (:411-438) -/
/-- What the loop over the headers comes to: true when a Content-Type is there and the code may have one -/
def typeLoop (n : Int) : List V → M Bool
  | [] => return false
  | x :: l => do
    let (a, _) ← unpackTwo x; let a ← needText a "Header name"
    if lowerT' a = cs "content-type" then do
      if n = 204 ∨ n = 304 then do let m ← numT n; raise (assertX (cs "Content-Type header found in a " ++ (m ++ cs " response, which must not return content."))) else return true
    else typeLoop n l
def TypeLoop (n : Int) (w : World) (y : R V) (K : Bool → S → Prop) : List V → S → Prop
  | [], s => K false s
  | x :: l, s => UnpackTwo x w s y fun a _ s => NeedText a "Header name" w s y fun a s =>
    (lowerT' a = cs "content-type" → (n = 204 ∨ n = 304 → IsNumT n s y fun m => y = (.error (builtinX "AssertionError" [] (cs "Content-Type header found in a " ++ (m ++ cs " response, which must not return content."))), s)) ∧ (¬(n = 204 ∨ n = 304) → K true s)) ∧
    (¬lowerT' a = cs "content-type" → TypeLoop n w y K l s)
theorem typeLoop_iff {n w} {y : R V} {K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : ∀ {l s}, TypeLoop n w y K l s ↔ y = Then (typeLoop n l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by
    unfold TypeLoop typeLoop; simp only [bind_run, ite_run, then_then, then_ite]
    exact unpackTwo_iff fun _ _ _ => needText_iff fun _ _ => if_iff (if_iff (num_iff fun _ => Iff.rfl) (h _ _)) (typeLoop_iff h)
def checkType (a : Kinds × V × V) : M V := do
  let t ← needText a.2.1 "Status"; let c ← firstWord t; let n ← intM c; let l ← iterM a.2.2
  if (← typeLoop n l) = true then return .none
  else do if n = 204 ∨ n = 304 then return .none else do let r ← pct strW a.1 a.2.2; raise (assertX (cs "No Content-Type header found in headers (" ++ (r ++ cs ")")))
def CheckTypeAt (a : Kinds × V × V) (w : World) (s : S) (y : R V) : Prop := NeedText a.2.1 "Status" w s y fun t s => FirstWord t s y fun c s => IntAt c w s y fun n s => Iter a.2.2 w s y fun l s => TypeLoop n w y (fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
  (n = 204 ∨ n = 304 → y = (.ok .none, s)) ∧ (¬(n = 204 ∨ n = 304) → Pct (fun v s K => StrW v w s y K) a.1 a.2.2 s y fun r s => y = (.error (builtinX "AssertionError" [] (cs "No Content-Type header found in headers (" ++ (r ++ cs ")"))), s)))) l s
theorem checkType_iff {a w s y} : CheckTypeAt a w s y ↔ y = checkType a w s := by
  unfold CheckTypeAt checkType; simp only [bind_run, ite_run]
  exact needText_iff fun _ _ => firstWord_iff fun _ _ => intM_iff fun _ _ => iter_iff fun _ _ => typeLoop_iff fun _ _ => if_iff Iff.rfl (if_iff Iff.rfl (pct_iff (F := fun v s K => StrW v w s y K) (f := strW) (w := w) (fun h => strW_iff h) fun _ _ => Iff.rfl))
def checkExc (a : Kinds × V) : M V := do let r ← repA a.2; if a.2 = .none ∨ isTuple a.2 = true then return .none else raise (assertX (cs "exc_info (" ++ (r ++ (cs ") is not a tuple: " ++ typeR a.1 a.2))))
def CheckExcAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2 s fun r s => (a.2 = .none ∨ isTuple a.2 = true → y = (.ok .none, s)) ∧ (¬(a.2 = .none ∨ isTuple a.2 = true) → y = (.error (builtinX "AssertionError" [] (cs "exc_info (" ++ (r ++ (cs ") is not a tuple: <class '" ++ (a.1.fullOf a.2 ++ cs "'>"))))), s))
theorem checkExc_iff {a w s y} : CheckExcAt a w s y ↔ y = checkExc a w s := by unfold CheckExcAt checkExc; simp only [bind_run, ite_run]; exact repW_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def stringX : X := assertT "You should not return a string as your application iterator, instead return a single-item list containing a bytestring."
/-- An object is asked with isinstance(); the type of each other value is known. -/
def checkIter (v : V) : M V := if isObj v = true then do if (← isA "isinstance" [v, V.list [cls "str", cls "bytes"]]) = true then raise stringX else return .none
  else if kindName v = cs "str" ∨ kindName v = cs "bytes" then raise stringX else return .none
def CheckIterAt (v : V) (w : World) (s : S) (y : R V) : Prop := let Bad : S → Prop := fun s => y = (.error (builtinX "AssertionError" [] (cs "You should not return a string as your application iterator, instead return a single-item list containing a bytestring.")), s)
  (isObj v = true → IsA "isinstance" [v, V.list [.meth (cs "str"), .meth (cs "bytes")]] w s y fun b s => (b = true → Bad s) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬isObj v = true → (kindName v = cs "str" ∨ kindName v = cs "bytes" → Bad s) ∧ (¬(kindName v = cs "str" ∨ kindName v = cs "bytes") → y = (.ok .none, s)))
theorem checkIter_iff {v w s y} : CheckIterAt v w s y ↔ y = checkIter v w s := by unfold CheckIterAt checkIter; simp only [bind_run, ite_run]; exact if_iff (isA_iff fun _ _ => if_iff Iff.rfl Iff.rfl) (if_iff Iff.rfl Iff.rfl)

/-! ### check_environ (:295-358) -/
abbrev Dic := List (V × V)
/-- The items of a dict in turn -/
def dictIn (v : V) : Option Dic := if kindName v = cs "dict" then (match inner v with | .dict l => some (Ut.pairsOf l) | _ => none) else none
/-- The value for the key t: a key that is an instance of a subclass of str is known by its text. -/
def atKey (k : Kinds) (d : Dic) (t : String) : Option V := (d.find? fun p => decide (asText k p.1 = .str (cs t))).map (·.2)
/-- v is the value of d for the key t. -/
def Holds (k : Kinds) (d : Dic) (t : String) (v : V) : Prop := ∃ a x r, d = a ++ (x, v) :: r ∧ asText k x = .str (cs t) ∧ ∀ p ∈ a, asText k p.1 ≠ .str (cs t)
theorem holds_iff {k d t v} : Holds k d t v ↔ atKey k d t = some v := by
  unfold Holds atKey; rw [Option.map_eq_some_iff]; constructor
  · rintro ⟨a, x, r, e, h, g⟩; exact ⟨(x, v), List.find?_eq_some_iff_append.2 ⟨by simpa using h, a, r, e, fun p m => by simpa using g p m⟩, rfl⟩
  · rintro ⟨⟨x, u⟩, e, rfl⟩; obtain ⟨h, a, r, e, g⟩ := List.find?_eq_some_iff_append.1 e; exact ⟨a, x, r, e, by simpa using h, fun p m => by simpa using g p m⟩
/-- What follows for the value of a key, and without one -/
def KeyOr (k : Kinds) (d : Dic) (t : String) (A : V → Prop) (B : Prop) : Prop := (∀ v, Holds k d t v → A v) ∧ ((∀ v, ¬Holds k d t v) → B)
theorem keyOr_iff {β : Type} {k d t} {A : V → Prop} {B} {y : β} {f : V → β} {g : β} (h1 : ∀ v, A v ↔ y = f v) (h2 : B ↔ y = g) : KeyOr k d t A B ↔ y = (match atKey k d t with | some v => f v | none => g) := by
  unfold KeyOr; simp only [holds_iff]; cases atKey k d t with
  | none => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ h2
  | some v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => absurd rfl (e v)⟩⟩ (h1 v)
/-- `d[t]` -/
def noKeyX (t : String) : X := builtinX "KeyError" ["LookupError"] (cs "'" ++ (cs t ++ cs "'"))
def getD (k : Kinds) (d : Dic) (t : String) : M V := match atKey k d t with | some v => return v | none => raise (noKeyX t)
def GetD {β : Type} (k : Kinds) (d : Dic) (t : String) (s : S) (y : R β) (K : V → S → Prop) : Prop := KeyOr k d t (fun v => K v s) (y = (.error (builtinX "KeyError" ["LookupError"] (cs "'" ++ (cs t ++ cs "'"))), s))
theorem getD_iff {β : Type} {q d t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetD q d t s y K ↔ y = Then (getD q d t w s) k := by
  unfold GetD getD; refine (keyOr_iff (fun v => h v s) Iff.rfl).trans ?_; cases atKey q d t <;> exact Iff.rfl
def missing (l : List String) (k : Kinds) (d : Dic) : M Unit := match l.find? fun t => (atKey k d t).isNone with | some t => raise (assertX (cs "Environment missing required key: '" ++ (cs t ++ cs "'"))) | none => return ()
def Missing {β : Type} (k : Kinds) (d : Dic) (s : S) (y : R β) (K : S → Prop) : List String → Prop
  | [] => K s
  | t :: l => KeyOr k d t (fun _ => Missing k d s y K l) (y = (.error (builtinX "AssertionError" [] (cs "Environment missing required key: '" ++ (cs t ++ cs "'"))), s))
theorem missing_iff {β : Type} {q d w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l}, Missing q d s y K l ↔ y = Then (missing l q d w s) k
  | [] => h _
  | t :: l => by
    unfold Missing; refine (keyOr_iff (fun _ => missing_iff (w := w) h) Iff.rfl).trans ?_; unfold missing; rw [List.find?_cons]; cases atKey q d t <;> exact Iff.rfl
def tooMany (t u : String) (k : Kinds) (d : Dic) : M Unit := match atKey k d t with | some _ => raise (assertX (cs "Environment should not have the key: " ++ (cs t ++ (cs " (use " ++ (cs u ++ cs " instead)"))))) | none => return ()
def TooMany {β : Type} (t u : String) (k : Kinds) (d : Dic) (s : S) (y : R β) (K : S → Prop) : Prop := KeyOr k d t (fun _ => y = (.error (builtinX "AssertionError" [] (cs "Environment should not have the key: " ++ (cs t ++ (cs " (use " ++ (cs u ++ cs " instead)"))))), s)) (K s)
theorem tooMany_iff {β : Type} {t u q d w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : TooMany t u q d s y K ↔ y = Then (tooMany t u q d w s) k := by
  unfold TooMany tooMany; refine (keyOr_iff (fun _ => Iff.rfl) (h s)).trans ?_; cases atKey q d t <;> exact Iff.rfl
def isT : V → Bool | .str _ => true | _ => false
theorem isT_iff {v : V} : (∃ t, v = .str t) ↔ isT v = true := by cases v <;> simp [isT]
/-- One key in the loop over all keys -/
def oneKey (k : Kinds) : List V → M Unit
  | .cons x (.cons v .nil) :: l => do
    if (← inM (st ".") (asText k x)) = true then oneKey k l
    else do let t ← strW x; let r ← repA v; if isT v = true then oneKey k l else raise (assertX (cs "Environmental variable " ++ (t ++ (cs " is not a string: " ++ (typeR k v ++ (cs " (value: " ++ (r ++ cs ")")))))))
  | _ => return ()
def OneKey {β : Type} (k : Kinds) (w : World) (y : R β) (K : S → Prop) : List V → S → Prop
  | .cons x (.cons v .nil) :: l, s => InAt (.str (cs ".")) (asText k x) w s y fun b s => (b = true → OneKey k w y K l s) ∧ (¬b = true → StrW x w s y fun t s => RepW w y .whole v s fun r s => ((∃ t, v = .str t) → OneKey k w y K l s) ∧
      (¬(∃ t, v = .str t) → y = (.error (builtinX "AssertionError" [] (cs "Environmental variable " ++ (t ++ (cs " is not a string: <class '" ++ (k.fullOf v ++ (cs "'>" ++ (cs " (value: " ++ (r ++ cs ")")))))))), s)))
  | _, s => K s
theorem oneKey_iff {β : Type} {q w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, OneKey q w y K l s ↔ y = Then (oneKey q l w s) k := by
  intro l; fun_induction oneKey q l <;> intro s
  · rename_i a b; unfold OneKey; simp only [bind_run, ite_run, then_then, then_ite, isT_iff]
    refine in_iff fun _ _ => if_iff b (strW_iff fun t _ => repW_iff fun r _ => if_iff b ?_)
    simp only [typeR, raise_run, then_error, assertX, List.append_assoc]; exact Iff.rfl
  · rename_i ne; unfold OneKey; split <;> first | exact h _ | exact (ne _ _ _ rfl).elim
def keyList (d : Dic) : List V := d.map fun p => V.list [p.1, p.2]
/-- `environ.get(n)` is not true or starts with '/'; the message reads environ[n], so a missing n is a KeyError. -/
def slashed (k : Kinds) (d : Dic) (n : String) : M Unit := do
  match ← getD k d n with
  | .str t => do let r ← repA (.str t); if t = [] ∨ t.head? = some 47 then return () else raise (assertX (cs n ++ (cs " doesn't start with /: " ++ r)))
  | _ => raise badShape
def Slashed {β : Type} (k : Kinds) (d : Dic) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := GetD k d n s y fun v s => TextOr v (fun t => RepW w y .whole (.str t) s fun r s => (t = [] ∨ t.head? = some 47 → K s) ∧
  (¬(t = [] ∨ t.head? = some 47) → y = (.error (builtinX "AssertionError" [] (cs n ++ (cs " doesn't start with /: " ++ r))), s))) (y = (.error badShape, s))
theorem slashed_iff {β : Type} {q d n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Slashed q d n w s y K ↔ y = Then (slashed q d n w s) k := by
  unfold Slashed slashed; rw [bind_run, then_then]; refine getD_iff fun v s => ?_
  refine (textOr_then (a := fun t => (do let r ← repA (.str t); if t = [] ∨ t.head? = some 47 then return () else raise (assertX (cs n ++ (cs " doesn't start with /: " ++ r))) : M Unit)) (b := raise badShape) (k := k) (w := w) (s := s) (fun t => ?_) Iff.rfl).trans (by cases v <;> exact Iff.rfl)
  simp only [bind_run, ite_run, then_then, then_ite]; exact repW_iff fun _ _ => if_iff (h _) Iff.rfl
def lengthCheck (k : Kinds) (d : Dic) : M Unit := match atKey k d "CONTENT_LENGTH" with
  | some (.str t) => if t = [] then return () else do let n ← intM t; let r ← repA (.str t); if 0 ≤ n then return () else raise (assertX (cs "Invalid CONTENT_LENGTH: " ++ r))
  | some _ => raise badShape
  | none => return ()
def LengthCheck {β : Type} (k : Kinds) (d : Dic) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := KeyOr k d "CONTENT_LENGTH" (fun v => TextOr v (fun t => (t = [] → K s) ∧ (¬t = [] → IntAt t w s y fun n s => RepW w y .whole (.str t) s fun r s => (0 ≤ n → K s) ∧
  (¬0 ≤ n → y = (.error (builtinX "AssertionError" [] (cs "Invalid CONTENT_LENGTH: " ++ r)), s)))) (y = (.error badShape, s))) (K s)
theorem lengthCheck_iff {β : Type} {q d w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : LengthCheck q d w s y K ↔ y = Then (lengthCheck q d w s) k := by
  unfold LengthCheck lengthCheck
  refine (keyOr_iff (f := fun v => Then (textOr v (fun t => if t = [] then return () else do let n ← intM t; let r ← repA (.str t); if 0 ≤ n then return () else raise (assertX (cs "Invalid CONTENT_LENGTH: " ++ r))) (raise badShape) w s) k) (fun v => ?_) (h s)).trans ?_
  · refine textOr_then (fun t => ?_) Iff.rfl; simp only [ite_run, bind_run, then_then, then_ite]; exact if_iff (h _) (intM_iff fun _ _ => repW_iff fun _ _ => if_iff (h _) Iff.rfl)
  · rcases atKey q d "CONTENT_LENGTH" with _ | v
    · exact Iff.rfl
    · cases v <;> exact Iff.rfl
def rootT : String := "SCRIPT_NAME cannot be '/'; it should instead be '', and PATH_INFO should be '/'"
/-- The last two checks, for a SCRIPT_NAME that is a text -/
def rootCheck (k : Kinds) (d : Dic) : M V := do
  match ← getD k d "SCRIPT_NAME" with
  | .str t => if t = [] ∧ (atKey k d "PATH_INFO").isNone = true then raise (assertT "One of SCRIPT_NAME or PATH_INFO are required (PATH_INFO should at least be '/' if SCRIPT_NAME is empty)") else if t = [47] then raise (assertT rootT) else return .none
  | _ => raise badShape
def RootCheck (k : Kinds) (d : Dic) (s : S) (y : R V) : Prop := GetD k d "SCRIPT_NAME" s y fun v s => TextOr v (fun t =>
  (t = [] ∧ (∀ v, ¬Holds k d "PATH_INFO" v) → y = (.error (builtinX "AssertionError" [] (cs "One of SCRIPT_NAME or PATH_INFO are required (PATH_INFO should at least be '/' if SCRIPT_NAME is empty)")), s)) ∧ (¬(t = [] ∧ ∀ v, ¬Holds k d "PATH_INFO" v) →
    (t = cs "/" → y = (.error (builtinX "AssertionError" [] (cs "SCRIPT_NAME cannot be '/'; it should instead be '', and PATH_INFO should be '/'")), s)) ∧ (¬t = cs "/" → y = (.ok .none, s)))) (y = (.error badShape, s))
theorem rootCheck_iff {k d w s y} : RootCheck k d s y ↔ y = rootCheck k d w s := by
  unfold RootCheck rootCheck; rw [bind_run]; refine getD_iff fun v s => ?_
  have e : (∀ v, ¬Holds k d "PATH_INFO" v) ↔ (atKey k d "PATH_INFO").isNone = true := by simp only [holds_iff]; cases atKey k d "PATH_INFO" <;> simp
  rw [e]
  refine (textOr_iff (a := fun t => (if t = [] ∧ (atKey k d "PATH_INFO").isNone = true then raise (assertT "One of SCRIPT_NAME or PATH_INFO are required (PATH_INFO should at least be '/' if SCRIPT_NAME is empty)") else if t = [47] then raise (assertT rootT) else return .none : M V)) (b := raise badShape) (w := w) (s := s) (fun t => ?_) Iff.rfl).trans (by cases v <;> exact Iff.rfl)
  simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
/-- `v in ('http', 'https')`: a text, also of a subclass, is looked for, an object is asked, and no other value is in it. -/
def knownScheme (k : Kinds) (v : V) : M Bool := match asText k v with | .str t => return decide (t = cs "http" ∨ t = cs "https") | v => if isObj v = true then isAmong v [cs "http", cs "https"] else return false
def KnownScheme (k : Kinds) (v : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := TextOr (asText k v) (fun t => (t = cs "http" ∨ t = cs "https" → K true s) ∧ (¬(t = cs "http" ∨ t = cs "https") → K false s))
  ((isObj (asText k v) = true → IsAmong (asText k v) w y K [cs "http", cs "https"] s) ∧ (¬isObj (asText k v) = true → K false s))
theorem knownScheme_iff {q v w s} {y : R V} {K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : KnownScheme q v w s y K ↔ y = Then (knownScheme q v w s) k := by
  unfold KnownScheme knownScheme; generalize asText q v = u
  refine (textOr_then (a := fun t => (return decide (t = cs "http" ∨ t = cs "https") : M Bool)) (b := if isObj u = true then isAmong u [cs "http", cs "https"] else return false) (k := k) (w := w) (s := s) (fun t => ?_) ?_).trans (by cases u <;> exact Iff.rfl)
  · rw [pure_run, then_ok]; by_cases e : t = cs "http" ∨ t = cs "https" <;> simp [e, h]
  · rw [ite_run, then_ite]; exact if_iff (isAmong_iff h) (h _ _)
def methods : List V := [.str (cs "GET"), .str (cs "HEAD"), .str (cs "POST"), .str (cs "OPTIONS"), .str (cs "PATCH"), .str (cs "PUT"), .str (cs "DELETE"), .str (cs "TRACE")]
def needed : List String := ["REQUEST_METHOD", "SERVER_NAME", "SERVER_PORT", "wsgi.version", "wsgi.input", "wsgi.errors", "wsgi.multithread", "wsgi.multiprocess", "wsgi.run_once"]
def queryT : String := "QUERY_STRING is not in the WSGI environment; the cgi module will use sys.argv when this variable is missing, so application errors are more likely"
def envEnd (k : Kinds) (d : Dic) : M V := do let _ ← slashed k d "SCRIPT_NAME"; let _ ← slashed k d "PATH_INFO"; let _ ← lengthCheck k d; rootCheck k d
def envValues (k : Kinds) (d : Dic) : M V := do
  let _ ← oneKey k (keyList d)
  let v ← getD k d "wsgi.version"; let r ← repA v
  if isTuple v = true then do
    let u ← getD k d "wsgi.url_scheme"; let b ← knownScheme k u; let r ← pct repA k u
    if b = true then do
      let _ ← call "check_input" [← getD k d "wsgi.input"]; let _ ← call "check_errors" [← getD k d "wsgi.errors"]; let m ← getD k d "REQUEST_METHOD"
      if m ∈ methods then envEnd k d else do let r ← repA m; let _ ← warnW (cs "Unknown REQUEST_METHOD: " ++ r); envEnd k d
    else raise (assertX (cs "wsgi.url_scheme unknown: " ++ r))
  else raise (assertX (cs "wsgi.version should be a tuple (" ++ (r ++ cs ")")))
def checkEnviron (a : Kinds × V) : M V := do
  let r ← repA a.2
  match dictIn a.2 with
  | none => raise (assertX (cs "Environment is not of the right type: " ++ (typeR a.1 a.2 ++ (cs " (environment: " ++ (r ++ cs ")")))))
  | some d => do
    let _ ← missing needed a.1 d; let _ ← tooMany "HTTP_CONTENT_TYPE" "CONTENT_TYPE" a.1 d; let _ ← tooMany "HTTP_CONTENT_LENGTH" "CONTENT_LENGTH" a.1 d
    if (atKey a.1 d "QUERY_STRING").isNone = true then do let _ ← warnW (cs queryT); envValues a.1 d else envValues a.1 d
def EnvEnd (k : Kinds) (d : Dic) (w : World) (s : S) (y : R V) : Prop := Slashed k d "SCRIPT_NAME" w s y fun s => Slashed k d "PATH_INFO" w s y fun s => LengthCheck k d w s y fun s => RootCheck k d s y
def Warned (t : T) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := On (w.ask "warnings.warn" [.str t, .meth (cs "WSGIWarning")] s) y fun _ s => K s
def EnvValues (k : Kinds) (d : Dic) (w : World) (s : S) (y : R V) : Prop := OneKey k w y (fun s => GetD k d "wsgi.version" s y fun v s => RepW w y .whole v s fun r s =>
  (isTuple v = true → GetD k d "wsgi.url_scheme" s y fun u s => KnownScheme k u w s y fun b s => Pct (fun v s K => RepW w y .whole v s K) k u s y fun r s =>
    (b = true → GetD k d "wsgi.input" s y fun i s => On (w.ask "check_input" [i] s) y fun _ s => GetD k d "wsgi.errors" s y fun e s => On (w.ask "check_errors" [e] s) y fun _ s => GetD k d "REQUEST_METHOD" s y fun m s =>
      (m ∈ [.str (cs "GET"), .str (cs "HEAD"), .str (cs "POST"), .str (cs "OPTIONS"), .str (cs "PATCH"), .str (cs "PUT"), .str (cs "DELETE"), .str (cs "TRACE")] → EnvEnd k d w s y) ∧
      (¬m ∈ [.str (cs "GET"), .str (cs "HEAD"), .str (cs "POST"), .str (cs "OPTIONS"), .str (cs "PATCH"), .str (cs "PUT"), .str (cs "DELETE"), .str (cs "TRACE")] → RepW w y .whole m s fun r s => Warned (cs "Unknown REQUEST_METHOD: " ++ r) w s y fun s => EnvEnd k d w s y)) ∧
    (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "wsgi.url_scheme unknown: " ++ r)), s))) ∧
  (¬isTuple v = true → y = (.error (builtinX "AssertionError" [] (cs "wsgi.version should be a tuple (" ++ (r ++ cs ")"))), s))) (d.map fun p => V.list [p.1, p.2]) s
def CheckEnvironAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2 s fun r s =>
  (∀ d, dictIn a.2 = some d → Missing a.1 d s y (fun s => TooMany "HTTP_CONTENT_TYPE" "CONTENT_TYPE" a.1 d s y fun s => TooMany "HTTP_CONTENT_LENGTH" "CONTENT_LENGTH" a.1 d s y fun s => KeyOr a.1 d "QUERY_STRING" (fun _ => EnvValues a.1 d w s y)
    (Warned (cs "QUERY_STRING is not in the WSGI environment; the cgi module will use sys.argv when this variable is missing, so application errors are more likely") w s y fun s => EnvValues a.1 d w s y))
    ["REQUEST_METHOD", "SERVER_NAME", "SERVER_PORT", "wsgi.version", "wsgi.input", "wsgi.errors", "wsgi.multithread", "wsgi.multiprocess", "wsgi.run_once"]) ∧
  (dictIn a.2 = none → y = (.error (builtinX "AssertionError" [] (cs "Environment is not of the right type: " ++ (cs "<class '" ++ (a.1.fullOf a.2 ++ (cs "'>" ++ (cs " (environment: " ++ (r ++ cs ")"))))))), s))
theorem warned_iff {t w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : Warned t w s y K ↔ y = Then (warnW t w s) k := by unfold Warned warnW; rw [bind_run, then_then]; exact on_iff fun _ _ => h _ _
theorem envEnd_iff {k d w s y} : EnvEnd k d w s y ↔ y = envEnd k d w s := by unfold EnvEnd envEnd; simp only [bind_run]; exact slashed_iff fun _ => slashed_iff fun _ => lengthCheck_iff fun _ => rootCheck_iff
theorem envValues_iff {k d w s y} : EnvValues k d w s y ↔ y = envValues k d w s := by
  unfold EnvValues; rw [show ([.str (cs "GET"), .str (cs "HEAD"), .str (cs "POST"), .str (cs "OPTIONS"), .str (cs "PATCH"), .str (cs "PUT"), .str (cs "DELETE"), .str (cs "TRACE")] : List V) = methods from rfl]
  unfold envValues; simp only [bind_run, ite_run]
  refine oneKey_iff fun _ => getD_iff fun _ _ => repW_iff fun _ _ => if_iff ?_ Iff.rfl
  refine getD_iff fun u _ => knownScheme_iff fun _ _ => ?_
  refine pct_iff (F := fun v s K => RepW w y .whole v s K) (f := repA) (w := w) (fun h => repW_iff h) fun _ _ => ?_
  refine if_iff ?_ Iff.rfl
  refine getD_iff fun _ _ => on_iff fun _ _ => getD_iff fun _ _ => on_iff fun _ _ => getD_iff fun m _ => ?_
  refine if_iff ?_ ?_
  · exact envEnd_iff
  · exact repW_iff fun _ _ => warned_iff fun _ _ => envEnd_iff
theorem checkEnviron_iff {a w s y} : CheckEnvironAt a w s y ↔ y = checkEnviron a w s := by
  unfold CheckEnvironAt checkEnviron needed queryT; rw [bind_run]; refine repW_iff fun r s => ?_; rw [opt_two]; cases dictIn a.2 with
  | none => simp only [typeR, raise_run, assertX, List.append_assoc]
  | some d =>
    dsimp only; simp only [bind_run]; refine missing_iff fun _ => ?_
    refine tooMany_iff fun _ => ?_
    refine tooMany_iff fun s => ?_
    have e : ∀ {A B : R V}, (match atKey a.1 d "QUERY_STRING" with | some _ => A | none => B) = if (atKey a.1 d "QUERY_STRING").isNone = true then B else A := by intro A B; cases atKey a.1 d "QUERY_STRING" <;> rfl
    simp only [ite_run, bind_run]; rw [← e]
    exact keyOr_iff (fun _ => envValues_iff) (warned_iff fun _ _ => envValues_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
