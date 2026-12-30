import PyLean.TextLibs.Wh.Head
import PyLean.TextLibs.Hs.Page

/-! Lib/wsgiref/util.py and types.py, and format_date_time and read_environ of handlers.py, CPython 3.15.2, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Hs (latinM Latin latin_iff)

macro "steps2" : tactic => `(tactic| (
  try simp only [bind_run, ite_run, pure_run, raise_run, call_run, newM_run, then_then, then_ite, then_ok, then_error]
  repeat' first
    | with_reducible exact Iff.rfl
    | with_reducible exact readP_end
    | with_reducible exact ask_end
    | with_reducible exact meth_last
    | with_reducible refine if_iff ?_ ?_
    | with_reducible refine methK_iff' fun _ _ => ?_
    | with_reducible refine meth_iff fun _ _ => ?_
    | with_reducible refine readP_iff fun _ _ => ?_
    | with_reducible refine called_iff fun _ _ => ?_
    | with_reducible refine on_iff fun _ _ => ?_
    | with_reducible refine put_iff fun _ _ => ?_
    | with_reducible refine truth_iff fun _ _ => ?_
    | with_reducible refine eqT_iff fun _ _ => ?_
    | with_reducible refine notSame_iff fun _ _ => ?_
    | with_reducible refine lower_iff fun _ _ => ?_
    | with_reducible refine itemGet_iff fun _ _ => ?_
    | with_reducible refine setAt_iff fun _ _ => ?_
    | with_reducible refine in_iff fun _ _ => ?_
    | with_reducible refine has_iff fun _ _ => ?_
    | with_reducible refine plusAt_iff fun _ _ => ?_))

/-! ### FileWrapper (:11-27) -/
def wrapInit (a : V × V × Option V) : M V := do
  let _ ← setV a.1 "filelike" a.2.1; let _ ← setV a.1 "blksize" (dflt a.2.2 (.int 8192))
  if (← hasM a.2.1 "close") = true then do let _ ← setV a.1 "close" (← readP a.2.1 "close"); return .none else return .none
def WrapInitAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.2 (.int 8192) n → Put a.1 "filelike" a.2.1 w s y fun s => Put a.1 "blksize" n w s y fun s => Ut.Has a.2.1 "close" w s y fun b s =>
  (b = true → ReadP a.2.1 "close" w s y fun c s => Put a.1 "close" c w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem wrapInit_iff {a w s y} : WrapInitAt a w s y ↔ y = wrapInit a w s := by unfold WrapInitAt wrapInit; rw [one_iff fun _ => arg_iff]; steps2
def noMoreX : X := builtinX "StopIteration" [] []
def wrapNext (o : V) : M V := do
  let r ← readP (← readP o "filelike") "read"; let d ← callV r [← readP o "blksize"]
  if (← truthM d) = true then return d else raise noMoreX
def WrapNextAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "filelike" w s y fun f s => ReadP f "read" w s y fun r s => ReadP o "blksize" w s y fun n s => Called r [n] [] w s y fun d s => Truth d w s y fun b s =>
  (b = true → y = (.ok d, s)) ∧ (¬b = true → y = (.error (builtinX "StopIteration" [] []), s))
theorem wrapNext_iff {o w s y} : WrapNextAt o w s y ↔ y = wrapNext o w s := by unfold WrapNextAt wrapNext noMoreX; steps2

/-! ### The addresses (:29-68) -/
def guessM (e : V) : M V := do let v ← meth e "get" [st "HTTPS"]; if (← isAmong v [cs "yes", cs "on", cs "1"]) = true then return st "https" else return st "http"
def GuessAt (e : V) (w : World) (s : S) (y : R V) : Prop := Meth e "get" [.str (cs "HTTPS")] w s y fun v s => IsAmong v w y (fun b s => (b = true → y = (.ok (.str (cs "https")), s)) ∧ (¬b = true → y = (.ok (.str (cs "http")), s))) [cs "yes", cs "on", cs "1"] s
theorem guess_iff {e w s y} : GuessAt e w s y ↔ y = guessM e w s := by unfold GuessAt guessM; simp only [bind_run, ite_run]; exact meth_iff fun _ _ => isAmong_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def portM (e url : V) (port : String) : M V := do
  if (← truthM (← neM (← itemGet e (st "SERVER_PORT")) (st port))) = true then plusM "+=" url (← plusM "+" (st ":") (← itemGet e (st "SERVER_PORT"))) else return url
def PortAt (e url : V) (port : String) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ItemGet e (.str (cs "SERVER_PORT")) w s y fun p s => NotSame p (.str (cs port)) w s y fun b s => Truth b w s y fun b s =>
  (b = true → ItemGet e (.str (cs "SERVER_PORT")) w s y fun p s => PlusAt "+" (.str (cs ":")) p w s y fun p s => PlusAt "+=" url p w s y K) ∧ (¬b = true → K url s)
theorem port_iff {e url port w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PortAt e url port w s y K ↔ y = Then (portM e url port w s) k := by
  unfold PortAt portM; simp only [bind_run, ite_run, then_then, then_ite]
  exact itemGet_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (itemGet_iff fun _ _ => plusAt_iff fun _ _ => plusAt_iff h) (h _ _)
def latinQ : Names := [(cs "encoding", .str (cs "latin1"))]
def scriptM (e url : V) : M V := do
  let v ← meth e "get" [st "SCRIPT_NAME"]
  let q ← (if (← truthM v) = true then call "quote" [v] latinQ else call "quote" [st "/"] latinQ)
  plusM "+=" url q
def ScriptAt (e url : V) (w : World) (s : S) (y : R V) : Prop := Meth e "get" [.str (cs "SCRIPT_NAME")] w s y fun v s => Truth v w s y fun b s =>
  (b = true → On (w.ask "quote" [v] s [(cs "encoding", .str (cs "latin1"))]) y fun q s => PlusAt "+=" url q w s y fun u s => y = (.ok u, s)) ∧
  (¬b = true → On (w.ask "quote" [.str (cs "/")] s [(cs "encoding", .str (cs "latin1"))]) y fun q s => PlusAt "+=" url q w s y fun u s => y = (.ok u, s))
theorem plus_end {op a b w s} {y : R V} : (PlusAt op a b w s y fun u s => y = (.ok u, s)) ↔ y = plusM op a b w s := (plusAt_iff fun _ _ => Iff.rfl).trans (by
  have : Then (plusM op a b w s) (fun u s => (.ok u, s)) = plusM op a b w s := by cases plusM op a b w s with | mk r s => cases r <;> rfl
  rw [this])
theorem script_iff {e url w s y} : ScriptAt e url w s y ↔ y = scriptM e url w s := by
  unfold ScriptAt scriptM; simp only [bind_run, ite_run, then_ite]
  exact meth_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => plus_end) (on_iff fun _ _ => plus_end)
def appUri (e : V) : M V := do
  let url ← plusM "+" (← itemGet e (st "wsgi.url_scheme")) (st "://"); let _ ← call "import" [st "urllib.parse"]
  if (← truthM (← meth e "get" [st "HTTP_HOST"])) = true then scriptM e (← plusM "+=" url (← itemGet e (st "HTTP_HOST")))
  else do
    let url ← plusM "+=" url (← itemGet e (st "SERVER_NAME"))
    if (← eqT (← itemGet e (st "wsgi.url_scheme")) "https") = true then scriptM e (← portM e url "443") else scriptM e (← portM e url "80")
def AppUriAt (e : V) (w : World) (s : S) (y : R V) : Prop := ItemGet e (.str (cs "wsgi.url_scheme")) w s y fun v s => PlusAt "+" v (.str (cs "://")) w s y fun url s => On (w.ask "import" [.str (cs "urllib.parse")] s) y fun _ s =>
  Meth e "get" [.str (cs "HTTP_HOST")] w s y fun h s => Truth h w s y fun b s => (b = true → ItemGet e (.str (cs "HTTP_HOST")) w s y fun h s => PlusAt "+=" url h w s y fun url s => ScriptAt e url w s y) ∧
  (¬b = true → ItemGet e (.str (cs "SERVER_NAME")) w s y fun h s => PlusAt "+=" url h w s y fun url s => ItemGet e (.str (cs "wsgi.url_scheme")) w s y fun v s => EqT v "https" w s y fun b s =>
    (b = true → PortAt e url "443" w s y fun url s => ScriptAt e url w s y) ∧ (¬b = true → PortAt e url "80" w s y fun url s => ScriptAt e url w s y))
theorem appUri_iff {e w s y} : AppUriAt e w s y ↔ y = appUri e w s := by
  unfold AppUriAt appUri; simp only [bind_run, ite_run]
  exact itemGet_iff fun _ _ => plusAt_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (itemGet_iff fun _ _ => plusAt_iff fun _ _ => script_iff)
    (itemGet_iff fun _ _ => plusAt_iff fun _ _ => itemGet_iff fun _ _ => eqT_iff fun _ _ => if_iff (port_iff fun _ _ => script_iff) (port_iff fun _ _ => script_iff))
def queryM (e url : V) (q : V) : M V := do
  if (← truthM q) = true then do
    if (← truthM (← meth e "get" [st "QUERY_STRING"])) = true then plusM "+=" url (← plusM "+" (st "?") (← itemGet e (st "QUERY_STRING"))) else return url
  else return url
def QueryAt (e url q : V) (w : World) (s : S) (y : R V) : Prop := Truth q w s y fun b s => (b = true → Meth e "get" [.str (cs "QUERY_STRING")] w s y fun v s => Truth v w s y fun b s =>
  (b = true → ItemGet e (.str (cs "QUERY_STRING")) w s y fun v s => PlusAt "+" (.str (cs "?")) v w s y fun v s => PlusAt "+=" url v w s y fun u s => y = (.ok u, s)) ∧ (¬b = true → y = (.ok url, s))) ∧ (¬b = true → y = (.ok url, s))
theorem query_iff {e url q w s y} : QueryAt e url q w s y ↔ y = queryM e url q w s := by
  unfold QueryAt queryM; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (itemGet_iff fun _ _ => plusAt_iff fun _ _ => plus_end) Iff.rfl) Iff.rfl
def reqUri (a : V × Option V) : M V := do
  let url ← call "application_uri" [a.1]; let _ ← call "import" [st "urllib.parse"]
  let p ← call "quote" [← meth a.1 "get" [st "PATH_INFO", st ""]] [(cs "safe", st "/;=,"), (cs "encoding", st "latin1")]
  if (← truthM (← meth a.1 "get" [st "SCRIPT_NAME"])) = true then queryM a.1 (← plusM "+=" url p) (dflt a.2 (.bool true))
  else queryM a.1 (← plusM "+=" url (← cutM p "slice(1, None, None)" fun _ l => l.drop 1)) (dflt a.2 (.bool true))
def ReqUriAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ q, Arg a.2 (.bool true) q → On (w.ask "application_uri" [a.1] s) y fun url s => On (w.ask "import" [.str (cs "urllib.parse")] s) y fun _ s =>
  Meth a.1 "get" [.str (cs "PATH_INFO"), .str []] w s y fun p s => On (w.ask "quote" [p] s [(cs "safe", .str (cs "/;=,")), (cs "encoding", .str (cs "latin1"))]) y fun p s => Meth a.1 "get" [.str (cs "SCRIPT_NAME")] w s y fun v s => Truth v w s y fun b s =>
  (b = true → PlusAt "+=" url p w s y fun url s => QueryAt a.1 url q w s y) ∧ (¬b = true → Cut p "slice(1, None, None)" (fun _ l => l.drop 1) w s y fun p s => PlusAt "+=" url p w s y fun url s => QueryAt a.1 url q w s y)
theorem reqUri_iff {a w s y} : ReqUriAt a w s y ↔ y = reqUri a w s := by
  unfold ReqUriAt reqUri; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (plusAt_iff fun _ _ => query_iff) (cut_iff fun _ _ => plusAt_iff fun _ _ => query_iff)

/-! ### shift_path_info (:70-109) -/
/-- `v.endswith('/')` -/
def slashM (v : V) : M Bool := textOr v (fun t => return decide (t.getLast? = some 47)) do truthM (← meth v "endswith" [st "/"])
def Slash {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := TextOr v (fun t => ((∃ a, t = a ++ [47]) → K true s) ∧ (¬(∃ a, t = a ++ [47]) → K false s)) (Meth v "endswith" [.str (cs "/")] w s y fun b s => Truth b w s y K)
theorem slash_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Slash v w s y K ↔ y = Then (slashM v w s) k := by
  unfold Slash slashM; refine textOr_then (fun t => ?_) (by rw [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff h)
  have e : (∃ a, t = a ++ [47]) ↔ t.getLast? = some 47 := by rw [List.getLast?_eq_some_iff]
  rw [e, pure_run, then_ok]; by_cases g : t.getLast? = some 47 <;> simp [g, h]
def noSplitX (v : V) : X := if (rawIn v).isSome = true then typeX (cs "a bytes-like object is required, not 'str'") else builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'split'"))
/-- The two items that are set, and the answer -/
def putPath (e : V) (n : T) (r : List T) (v : V) : M V := do let _ ← setAt e "SCRIPT_NAME" v; let _ ← setAt e "PATH_INFO" (.str (Pdb.glueC 47 r)); if n = [46] then return .none else return .str n
/-- An empty piece leaves a '/' at the end. -/
def endPath (e : V) (n : T) (r : List T) (v : V) : M V := if n = [] then (do if (← slashM v) = true then putPath e n r v else putPath e n r (← plusM "+=" v (st "/"))) else putPath e n r v
/-- n is the piece that goes over, r the pieces that stay. -/
def shiftTo (e : V) (n : T) (r : List T) : M V := do
  let v ← plusM "+" (← meth e "get" [st "SCRIPT_NAME", st ""]) (st "/"); let v ← call "posixpath.normpath" [← plusM "+" v (.str n)]
  if (← slashM v) = true then endPath e n r (← cutM v "slice(None, -1, None)" fun _ l => l.dropLast) else endPath e n r v
def shiftText (e : V) (t : T) : M V := match Pdb.splitC 47 t with
  | a :: b :: l => (match ((b :: l).dropLast.filter fun q => decide (q ≠ [] ∧ q ≠ [46])) ++ [(b :: l).getLast (by simp)] with | n :: r => shiftTo e n (a :: r) | [] => raise badShape)
  | _ => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
def shiftM (a : Kinds × V) : M V := do
  let e := a.2; let p := a.1.see (← meth e "get" [st "PATH_INFO", st ""])
  if (← truthM p) = true then textOr p (shiftText e) (if isObj p = true then raise badShape else raise (noSplitX p)) else return .none
def PutPath (e : V) (n : T) (r : List T) (v : V) (w : World) (s : S) (y : R V) : Prop := SetAt e "SCRIPT_NAME" v w s y fun s => SetAt e "PATH_INFO" (.str (Pdb.glueC 47 r)) w s y fun s => (n = cs "." → y = (.ok .none, s)) ∧ (¬n = cs "." → y = (.ok (.str n), s))
def EndPath (e : V) (n : T) (r : List T) (v : V) (w : World) (s : S) (y : R V) : Prop := (n = [] → Slash v w s y fun b s => (b = true → PutPath e n r v w s y) ∧ (¬b = true → PlusAt "+=" v (.str (cs "/")) w s y fun v s => PutPath e n r v w s y)) ∧ (¬n = [] → PutPath e n r v w s y)
def ShiftTo (e : V) (n : T) (r : List T) (w : World) (s : S) (y : R V) : Prop := Meth e "get" [.str (cs "SCRIPT_NAME"), .str []] w s y fun v s => PlusAt "+" v (.str (cs "/")) w s y fun v s => PlusAt "+" v (.str n) w s y fun v s =>
  On (w.ask "posixpath.normpath" [v] s) y fun v s => Slash v w s y fun b s => (b = true → Cut v "slice(None, -1, None)" (fun _ l => l.dropLast) w s y fun v s => EndPath e n r v w s y) ∧ (¬b = true → EndPath e n r v w s y)
/-- An instance of a plain subclass of str counts as its text; split() gives plain texts. -/
def ShiftAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := let e := a.2; Meth e "get" [.str (cs "PATH_INFO"), .str []] w s y fun p s => ∀ q, q = a.1.see p → let p := q; Truth p w s y fun b s => (b = true → TextOr p
    (fun t => ∀ l, l ≠ [] → Pdb.glueC 47 l = t → (∀ q ∈ l, 47 ∉ q) → (∀ a, l = [a] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧
      ∀ a m z, l = a :: (m ++ [z]) → ∀ n r, m.filter (fun q => decide (q ≠ [] ∧ q ≠ cs ".")) ++ [z] = n :: r → ShiftTo e n (a :: r) w s y)
    ((isObj p = true → y = (.error badShape, s)) ∧ (¬isObj p = true → ((rawIn p).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧
      (¬(rawIn p).isSome = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName p ++ cs "' object has no attribute 'split'"))), s))))) ∧ (¬b = true → y = (.ok .none, s))
theorem putPath_iff {e n r v w s y} : PutPath e n r v w s y ↔ y = putPath e n r v w s := by unfold PutPath putPath; simp only [bind_run, ite_run]; exact setAt_iff fun _ _ => setAt_iff fun _ _ => if_iff Iff.rfl Iff.rfl
theorem endPath_iff {e n r v w s y} : EndPath e n r v w s y ↔ y = endPath e n r v w s := by unfold EndPath endPath; simp only [bind_run, ite_run]; exact if_iff (slash_iff fun _ _ => if_iff putPath_iff (plusAt_iff fun _ _ => putPath_iff)) putPath_iff
theorem shiftTo_iff {e n r w s y} : ShiftTo e n r w s y ↔ y = shiftTo e n r w s := by
  unfold ShiftTo shiftTo; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => plusAt_iff fun _ _ => plusAt_iff fun _ _ => on_iff fun _ _ => slash_iff fun _ _ => if_iff (cut_iff fun _ _ => endPath_iff) endPath_iff
theorem shift_iff {a w s y} : ShiftAt a w s y ↔ y = shiftM a w s := by
  obtain ⟨k, e⟩ := a
  unfold ShiftAt shiftM; simp only [bind_run, ite_run]
  refine meth_iff fun p _ => ?_
  rw [forall_eq]; generalize k.see p = p
  refine truth_iff fun _ s => if_iff (textOr_iff (fun t => ?_) ?_) Iff.rfl
  · unfold shiftText
    have one : ∀ {P : List T → Prop}, (∀ l, l ≠ [] → Pdb.glueC 47 l = t → (∀ q ∈ l, 47 ∉ q) → P l) ↔ P (Pdb.splitC 47 t) := fun {P} => ⟨fun g => g _ (Pdb.splitC_iff.1 rfl).1 (Pdb.splitC_iff.1 rfl).2.1 (Pdb.splitC_iff.1 rfl).2.2, fun g l a b c => Pdb.splitC_iff.2 ⟨a, b, c⟩ ▸ g⟩
    rw [one]; have ne := (Pdb.splitC_iff (c := 47) (t := t)).1 rfl |>.1
    rcases hq : Pdb.splitC 47 t with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact absurd hq ne
    · exact ⟨fun g => g.1 a rfl, fun g => ⟨fun _ _ => g, fun _ m z e => by simp at e⟩⟩
    · have back : b :: l = (b :: l).dropLast ++ [(b :: l).getLast (by simp)] := (List.dropLast_concat_getLast _).symm
      dsimp only
      generalize hm : (b :: l).dropLast = m at back ⊢
      generalize hz : (b :: l).getLast (by simp) = z at back ⊢
      rw [back]
      have : ∀ {P : T → List T → List T → Prop} , (∀ a' m' z', a :: (m ++ [z]) = a' :: (m' ++ [z']) → ∀ n r, m'.filter (fun q => decide (q ≠ [] ∧ q ≠ cs ".")) ++ [z'] = n :: r → P n r [a']) ↔ ∀ n r, m.filter (fun q => decide (q ≠ [] ∧ q ≠ cs ".")) ++ [z] = n :: r → P n r [a] :=
        fun {P} => ⟨fun g => g a m z rfl, fun g a' m' z' e => by
          injection e with e1 e2; obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl; injection e4 with e5; subst e1 e3 e5; exact g⟩
      refine Iff.trans ⟨fun g => g.2 a m z rfl, fun g => ⟨fun _ e => by simp at e, (this (P := fun n r a => ShiftTo e n (a ++ r) w s y)).2 g⟩⟩ ?_
      show (∀ n r, m.filter (fun q => decide (q ≠ [] ∧ q ≠ [46])) ++ [z] = n :: r → ShiftTo e n (a :: r) w s y) ↔ _
      rcases q : m.filter (fun q => decide (q ≠ [] ∧ q ≠ [46])) ++ [z] with _ | ⟨n, r⟩
      · exact absurd q (by simp)
      · exact ⟨fun g => shiftTo_iff.1 (g n r rfl), fun g _ _ e => by injection e with e1 e2; subst e1 e2; exact shiftTo_iff.2 g⟩
  · rw [ite_run]; unfold noSplitX; refine if_iff Iff.rfl ?_; cases (rawIn p).isSome <;> simp [raise_run]

/-! ### setup_testing_defaults, is_hop_by_hop (:111-159) -/
def defM (e : V) (k : String) (v : V) : M V := meth e "setdefault" [st k, v]
def Def (e : V) (k : String) (v : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Meth e "setdefault" [.str (cs k), v] w s y fun _ s => K s
theorem def_iff {e k v w s y K} {q : V → S → R V} (h : ∀ v s, K s ↔ y = q v s) : Def e k v w s y K ↔ y = Then (defM e k v w s) q := meth_iff h
/-- `environ.setdefault(k, f(…))` for an outside function f: setdefault is looked up first. -/
def defBy (e : V) (k f : String) (a : List V) : M V := do let g ← readP e "setdefault"; callV g [st k, ← call f a]
def DefBy (e : V) (k f : String) (a : List V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ReadP e "setdefault" w s y fun g s => On (w.ask f a s) y fun v s => Called g [.str (cs k), v] [] w s y fun _ s => K s
theorem defBy_iff {e k f a w s y K} {q : V → S → R V} (h : ∀ v s, K s ↔ y = q v s) : DefBy e k f a w s y K ↔ y = Then (defBy e k f a w s) q := by unfold DefBy defBy; simp only [bind_run, then_then]; exact readP_iff fun _ _ => on_iff fun _ _ => called_iff h
def setupRest (e : V) : M V := do
  let _ ← defM e "wsgi.version" (V.list [.int 1, .int 0]); let _ ← defM e "wsgi.run_once" (.int 0); let _ ← defM e "wsgi.multithread" (.int 0); let _ ← defM e "wsgi.multiprocess" (.int 0)
  let _ ← call "import" [st "io"]; let _ ← defBy e "wsgi.input" "BytesIO" []; let _ ← defBy e "wsgi.errors" "StringIO" []; let _ ← defBy e "wsgi.url_scheme" "guess_scheme" [e]
  if (← eqT (← itemGet e (st "wsgi.url_scheme")) "http") = true then do let _ ← defM e "SERVER_PORT" (st "80"); return .none
  else do if (← eqT (← itemGet e (st "wsgi.url_scheme")) "https") = true then (do let _ ← defM e "SERVER_PORT" (st "443"); return .none) else return .none
def setupTest (e : V) : M V := do
  let _ ← defM e "SERVER_NAME" (st "127.0.0.1"); let _ ← defM e "SERVER_PROTOCOL" (st "HTTP/1.0")
  let g ← readP e "setdefault"; let _ ← callV g [st "HTTP_HOST", ← itemGet e (st "SERVER_NAME")]; let _ ← defM e "REQUEST_METHOD" (st "GET")
  if (← inM (st "SCRIPT_NAME") e) = true then setupRest e
  else do if (← inM (st "PATH_INFO") e) = true then setupRest e else do let _ ← defM e "SCRIPT_NAME" (st ""); let _ ← defM e "PATH_INFO" (st "/"); setupRest e
def SetupRest (e : V) (w : World) (s : S) (y : R V) : Prop :=
  Def e "wsgi.version" (V.list [.int 1, .int 0]) w s y fun s => Def e "wsgi.run_once" (.int 0) w s y fun s => Def e "wsgi.multithread" (.int 0) w s y fun s => Def e "wsgi.multiprocess" (.int 0) w s y fun s =>
  On (w.ask "import" [.str (cs "io")] s) y fun _ s => DefBy e "wsgi.input" "BytesIO" [] w s y fun s => DefBy e "wsgi.errors" "StringIO" [] w s y fun s => DefBy e "wsgi.url_scheme" "guess_scheme" [e] w s y fun s =>
  ItemGet e (.str (cs "wsgi.url_scheme")) w s y fun v s => EqT v "http" w s y fun b s => (b = true → Def e "SERVER_PORT" (.str (cs "80")) w s y fun s => y = (.ok .none, s)) ∧
  (¬b = true → ItemGet e (.str (cs "wsgi.url_scheme")) w s y fun v s => EqT v "https" w s y fun b s => (b = true → Def e "SERVER_PORT" (.str (cs "443")) w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s)))
def SetupTestAt (e : V) (w : World) (s : S) (y : R V) : Prop := Def e "SERVER_NAME" (.str (cs "127.0.0.1")) w s y fun s => Def e "SERVER_PROTOCOL" (.str (cs "HTTP/1.0")) w s y fun s =>
  ReadP e "setdefault" w s y fun g s => ItemGet e (.str (cs "SERVER_NAME")) w s y fun n s => Called g [.str (cs "HTTP_HOST"), n] [] w s y fun _ s => Def e "REQUEST_METHOD" (.str (cs "GET")) w s y fun s =>
  InAt (.str (cs "SCRIPT_NAME")) e w s y fun b s => (b = true → SetupRest e w s y) ∧ (¬b = true → InAt (.str (cs "PATH_INFO")) e w s y fun b s => (b = true → SetupRest e w s y) ∧
    (¬b = true → Def e "SCRIPT_NAME" (.str []) w s y fun s => Def e "PATH_INFO" (.str (cs "/")) w s y fun s => SetupRest e w s y))
theorem setupRest_iff {e w s y} : SetupRest e w s y ↔ y = setupRest e w s := by
  unfold SetupRest setupRest; simp only [bind_run, ite_run]
  exact def_iff fun _ _ => def_iff fun _ _ => def_iff fun _ _ => def_iff fun _ _ => on_iff fun _ _ => defBy_iff fun _ _ => defBy_iff fun _ _ => defBy_iff fun _ _ => itemGet_iff fun _ _ => eqT_iff fun _ _ =>
    if_iff (def_iff fun _ _ => Iff.rfl) (itemGet_iff fun _ _ => eqT_iff fun _ _ => if_iff (def_iff fun _ _ => Iff.rfl) Iff.rfl)
theorem setupTest_iff {e w s y} : SetupTestAt e w s y ↔ y = setupTest e w s := by
  unfold SetupTestAt setupTest; simp only [bind_run, ite_run]
  exact def_iff fun _ _ => def_iff fun _ _ => readP_iff fun _ _ => itemGet_iff fun _ _ => called_iff fun _ _ => def_iff fun _ _ => in_iff fun _ _ => if_iff setupRest_iff (in_iff fun _ _ => if_iff setupRest_iff (def_iff fun _ _ => def_iff fun _ _ => setupRest_iff))
def hopNames : List T := [cs "connection", cs "keep-alive", cs "proxy-authenticate", cs "proxy-authorization", cs "te", cs "trailers", cs "transfer-encoding", cs "upgrade"]
/-- A set, also of a subclass: k sees it as the value `rawV "set" t`. -/
def isSet (k : Kinds) (v : V) : Bool := decide (bytesKind (k.see v) = some (cs "set"))
/-- What `v in s` raises for a frozenset s: a set has no hash, but is looked for as the frozenset of its members (Objects/setobject.c, set_contains_lock_held). -/
def noInSet (k : Kinds) (v : V) : Option X := if isSet k v = true then none else noSetX k v
def hopM (a : Kinds × V) : M V := do let v ← lowerM a.2; match noInSet a.1 v with | some e => raise e | none => return .bool (hopNames.any fun t => asText a.1 v == .str t)
def HopAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := Lower a.2 w s y fun v s => (∀ e, ¬bytesKind (a.1.see v) = some (cs "set") → noSetX a.1 v = some e → y = (.error e, s)) ∧ (bytesKind (a.1.see v) = some (cs "set") ∨ noSetX a.1 v = none →
  ((∃ t ∈ [cs "connection", cs "keep-alive", cs "proxy-authenticate", cs "proxy-authorization", cs "te", cs "trailers", cs "transfer-encoding", cs "upgrade"], asText a.1 v = .str t) → y = (.ok (.bool true), s)) ∧
  (¬(∃ t ∈ [cs "connection", cs "keep-alive", cs "proxy-authenticate", cs "proxy-authorization", cs "te", cs "trailers", cs "transfer-encoding", cs "upgrade"], asText a.1 v = .str t) → y = (.ok (.bool false), s)))
theorem noIn_two {k v} {A : X → Prop} {B : Prop} : ((∀ e, ¬bytesKind (k.see v) = some (cs "set") → noSetX k v = some e → A e) ∧ (bytesKind (k.see v) = some (cs "set") ∨ noSetX k v = none → B)) ↔ (match noInSet k v with | some e => A e | none => B) := by
  unfold noInSet isSet; by_cases h : bytesKind (k.see v) = some (cs "set")
  · rw [if_pos (by simpa using h)]; exact ⟨fun g => g.2 (.inl h), fun g => ⟨fun _ n => absurd h n, fun _ => g⟩⟩
  · rw [if_neg (by simpa using h)]; cases noSetX k v with
    | some e => exact ⟨fun g => g.1 e h rfl, fun g => ⟨fun _ _ q => (by cases q; exact g), fun q => by rcases q with q | q; exact absurd q h; cases q⟩⟩
    | none => exact ⟨fun g => g.2 (.inr rfl), fun g => ⟨fun _ _ q => (by cases q), fun _ => g⟩⟩
theorem hop_iff {a w s y} : HopAt a w s y ↔ y = hopM a w s := by
  unfold HopAt hopM; rw [bind_run]; refine lower_iff fun v s => ?_
  rw [noIn_two]; cases noInSet a.1 v with
  | some e => exact Iff.rfl
  | none =>
    dsimp only
    have e : (∃ t ∈ hopNames, asText a.1 v = .str t) ↔ (hopNames.any fun t => asText a.1 v == .str t) = true := by simp only [List.any_eq_true, beq_iff_eq]
    show ((∃ t ∈ hopNames, asText a.1 v = .str t) → _) ∧ (¬(∃ t ∈ hopNames, asText a.1 v = .str t) → _) ↔ _
    rw [e]; cases hopNames.any fun t => asText a.1 v == .str t <;> simp [pure_run]

/-! ### types.py: bodies that are `...` -/
def stub {α : Type} (_ : α) : M V := return .none
def StubAt {α : Type} (_ : α) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem stub_iff {α : Type} {a : α} {w s y} : StubAt a w s y ↔ y = stub a w s := Iff.rfl

/-! ### handlers.py: format_date_time (:19-23) -/
def two0 (n : Int) (t : T) : T := if 0 ≤ n ∧ n < 10 then 48 :: t else t
/-- `l[i]`, also for an i below 0 -/
def pickIn (l : List T) (i : Int) : M T := match (if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) with | some t => return t | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
def PickIn {β : Type} (l : List T) (i : Int) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ n : Nat, ∀ t, (i = n ∨ i + l.length = n ∧ i < 0) → l[n]? = some t → K t) ∧ ((i < -l.length ∨ (l.length : Int) ≤ i) → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))
theorem pickIn_iff {β : Type} {l i w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : PickIn l i s y K ↔ y = Then (pickIn l i w s) k := by
  unfold PickIn pickIn
  have in_ : ∀ n : Nat, (i = n ∨ i + l.length = n ∧ i < 0) → n < l.length → ((∀ m : Nat, ∀ t, (i = m ∨ i + l.length = m ∧ i < 0) → l[m]? = some t → K t) ∧ ((i < -l.length ∨ (l.length : Int) ≤ i) → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ↔ y = Then ((match l[n]? with | some t => return t | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")) : M T) w s) k) := fun n hn hl => by
    rw [List.getElem?_eq_getElem hl]; dsimp only; rw [pure_run, then_ok, ← h]
    refine ⟨fun g => g.1 n _ hn (List.getElem?_eq_getElem hl), fun g => ⟨fun m t hm ht => ?_, fun q => by omega⟩⟩
    obtain rfl : m = n := by omega
    rw [List.getElem?_eq_getElem hl] at ht; exact Option.some.inj ht ▸ g
  have out : (i < -l.length ∨ (l.length : Int) ≤ i) → (((∀ m : Nat, ∀ t, (i = m ∨ i + l.length = m ∧ i < 0) → l[m]? = some t → K t) ∧ ((i < -l.length ∨ (l.length : Int) ≤ i) → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ↔ y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) := fun o =>
    ⟨fun g => g.2 o, fun g => ⟨fun m t hm ht => by have := (List.getElem?_eq_some_iff.1 ht).1; omega, fun _ => g⟩⟩
  by_cases a : 0 ≤ i
  · rw [if_pos a]; by_cases b : i < l.length
    · exact in_ i.toNat (.inl (by omega)) (by omega)
    · rw [List.getElem?_eq_none (by omega)]; exact out (.inr (by omega))
  · rw [if_neg a]; by_cases b : 0 ≤ i + l.length
    · rw [if_pos b]; exact in_ (i + l.length).toNat (.inr (by omega)) (by omega)
    · rw [if_neg b]; exact out (.inl (by omega))
/-- `l[i]`: an int outside of Py_ssize_t has an error of its own. -/
def pickAt (l : List T) (i : Int) : M T := if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then raise (builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")) else pickIn l i
def PickAt {β : Type} (l : List T) (i : Int) (s : S) (y : R β) (K : T → Prop) : Prop := (i < -2 ^ 63 ∨ 2 ^ 63 ≤ i → y = (.error (builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")), s)) ∧ (¬(i < -2 ^ 63 ∨ 2 ^ 63 ≤ i) → PickIn l i s y K)
theorem pickAt_iff {β : Type} {l i w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : PickAt l i s y K ↔ y = Then (pickAt l i w s) k := by unfold PickAt pickAt; rw [ite_run, then_ite]; exact if_iff Iff.rfl (pickIn_iff h)
def dayNames : List T := [cs "Mon", cs "Tue", cs "Wed", cs "Thu", cs "Fri", cs "Sat", cs "Sun"]
/-- The first one is None, whose text this is. -/
def monthNames : List T := [cs "None", cs "Jan", cs "Feb", cs "Mar", cs "Apr", cs "May", cs "Jun", cs "Jul", cs "Aug", cs "Sep", cs "Oct", cs "Nov", cs "Dec"]
def dateM (v : V) : M V := do
  let l ← unpackN 9 (← call "time.gmtime" [v])
  match l.mapM numOf with
  | some [y, mo, d, h, mi, sec, wd, _, _] => do
    let a ← pickAt dayNames wd; let b ← pickAt monthNames mo
    let d' ← numT d; let y' ← numT y; let h' ← numT h; let mi' ← numT mi; let s' ← numT sec
    return .str (a ++ (cs ", " ++ (two0 d d' ++ (cs " " ++ (b ++ (cs " " ++ (List.replicate (4 - y'.length) 32 ++ (y' ++ (cs " " ++ (two0 h h' ++ (cs ":" ++ (two0 mi mi' ++ (cs ":" ++ (two0 sec s' ++ cs " GMT"))))))))))))))
  | _ => raise badShape
/-- t is n in decimal digits, with a 0 in front of a single digit. -/
def Two (n : Int) (t u : T) : Prop := (0 ≤ n ∧ n < 10 → u = cs "0" ++ t) ∧ (¬(0 ≤ n ∧ n < 10) → u = t)
theorem two_iff {n t u} : Two n t u ↔ u = two0 n t := by unfold Two two0; by_cases h : 0 ≤ n ∧ n < 10 <;> simp only [h, if_true, if_false, true_implies, not_true_eq_false, false_implies, and_true, true_and, not_false_eq_true] <;> exact Iff.rfl
def DateAt (v : V) (w : World) (s : S) (r : R V) : Prop := On (w.ask "time.gmtime" [v] s) r fun x s => UnpackN 9 x w s r fun l s => (¬(∃ m, l.mapM numOf = some m ∧ m.length = 9) → r = (.error badShape, s)) ∧ ∀ y mo d h mi sec wd a b, l.mapM numOf = some [y, mo, d, h, mi, sec, wd, a, b] →
  PickAt [cs "Mon", cs "Tue", cs "Wed", cs "Thu", cs "Fri", cs "Sat", cs "Sun"] wd s r fun day => PickAt [cs "None", cs "Jan", cs "Feb", cs "Mar", cs "Apr", cs "May", cs "Jun", cs "Jul", cs "Aug", cs "Sep", cs "Oct", cs "Nov", cs "Dec"] mo s r fun month =>
  IsNumT d s r fun d' => IsNumT y s r fun y' => IsNumT h s r fun h' => IsNumT mi s r fun mi' => IsNumT sec s r fun s' => ∀ d2 h2 m2 s2, Two d d' d2 → Two h h' h2 → Two mi mi' m2 → Two sec s' s2 →
  r = (.ok (.str (day ++ (cs ", " ++ (d2 ++ (cs " " ++ (month ++ (cs " " ++ (List.replicate (4 - y'.length) 32 ++ (y' ++ (cs " " ++ (h2 ++ (cs ":" ++ (m2 ++ (cs ":" ++ (s2 ++ cs " GMT"))))))))))))))), s)
theorem date_iff {v w s y} : DateAt v w s y ↔ y = dateM v w s := by
  unfold DateAt dateM; simp only [bind_run]
  refine on_iff fun x _ => ?_
  refine unpackN_iff fun l _ => ?_
  rcases l.mapM numOf with _ | m
  · exact ⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, fun _ _ _ _ _ _ _ _ _ e => by cases e⟩⟩
  · rcases m with _ | ⟨y, _ | ⟨mo, _ | ⟨d, _ | ⟨h, _ | ⟨mi, _ | ⟨sec, _ | ⟨wd, _ | ⟨a, _ | ⟨b, _ | ⟨c, m⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    case cons.cons.cons.cons.cons.cons.cons.cons.cons.nil =>
      refine Iff.trans ⟨fun g => g.2 _ _ _ _ _ _ _ _ _ rfl, fun g => ⟨fun q => absurd ⟨_, rfl, rfl⟩ q, fun _ _ _ _ _ _ _ _ _ e => by cases e; exact g⟩⟩ ?_
      dsimp only; simp only [bind_run]
      refine pickAt_iff fun _ => pickAt_iff fun _ => num_iff fun _ => num_iff fun _ => num_iff fun _ => num_iff fun _ => num_iff fun _ => ?_
      exact ⟨fun g => g _ _ _ _ (two_iff.2 rfl) (two_iff.2 rfl) (two_iff.2 rfl) (two_iff.2 rfl), fun g _ _ _ _ a b c d => by rw [two_iff.1 a, two_iff.1 b, two_iff.1 c, two_iff.1 d]; exact g⟩
    all_goals exact ⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, fun _ _ _ _ _ _ _ _ _ e => by cases e⟩⟩

/-! ### handlers.py: read_environ (:34-92) -/
/-- The error of the first character that is neither in the codec (ok) nor an escaped byte, with the characters of any kind behind it that are not in the codec (Objects/unicodeobject.c, unicode_encode_ucs1 and unicode_encode_utf8) -/
def escX (codec why : String) (ok : Nat → Bool) (t : T) : X := let r := t.dropWhile (fun c => ok c || Hs.escaped c); codeX codec why (r.headD 0) (t.length - r.length) (r.takeWhile fun c => !ok c).length
/-- `t.encode(codec, 'surrogateescape')`: U+DC80 to U+DCFF are the bytes 0x80 to 0xff. -/
def encEsc (codec why : String) (ok : Nat → Bool) (f : Nat → T) (t : T) : M T := if t.all (fun c => ok c || Hs.escaped c) = true then return t.flatMap (fun c => if Hs.escaped c = true then [c - 0xdc00] else f c) else raise (escX codec why ok t)
def EncEsc {β : Type} (codec why : String) (ok : Nat → Bool) (f : Nat → T) (t : T) (s : S) (y : R β) (K : T → Prop) : Prop := ((∀ c ∈ t, ok c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → K (t.flatMap fun c => if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00] else f c)) ∧
  (∀ a c b r, t = a ++ c :: (b ++ r) → (∀ c ∈ a, ok c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → ¬(ok c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → (∀ c ∈ b, ok c = false) → (∀ c, r.head? = some c → ok c = true) → y = (.error (codeX codec why c a.length (1 + b.length)), s))
theorem escC' {ok : Nat → Bool} {c : Nat} : (ok c || Hs.escaped c) = true ↔ ok c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff) := by unfold Hs.escaped; simp
theorem encEsc_iff {β : Type} {codec why ok f t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : EncEsc codec why ok f t s y K ↔ y = Then (encEsc codec why ok f t w s) k := by
  unfold EncEsc encEsc; rw [ite_run, then_ite]
  have fl : (t.flatMap fun c => if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00] else f c) = t.flatMap (fun c => if Hs.escaped c = true then [c - 0xdc00] else f c) := by
    congr 1; funext c; unfold Hs.escaped; by_cases q : 0xdc80 ≤ c ∧ c ≤ 0xdcff <;> simp [q]
  by_cases g : t.all (fun c => ok c || Hs.escaped c) = true
  · have g' : ∀ c ∈ t, ok c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff) := fun c hc => escC'.1 (List.all_eq_true.1 g c hc)
    rw [if_pos g, fl]; exact ⟨fun l => (h _).1 (l.1 g'), fun l => ⟨fun _ => (h _).2 l, fun a c b r e _ n => absurd (g' c (by rw [e]; simp)) n⟩⟩
  · rw [if_neg g]
    obtain ⟨a, u, e, ha, hu⟩ := split_has (fun c => ok c || Hs.escaped c) t
    cases u with
    | nil => exact absurd (List.all_eq_true.2 fun c hc => ha c (by rw [e] at hc; simpa using hc)) g
    | cons c u =>
      have hc : (ok c || Hs.escaped c) = false := hu c rfl
      obtain ⟨b, r, e2, hb, hr⟩ := split_has (fun c => !ok c) u
      have nc : ok c = false := by cases q : ok c with | false => rfl | true => rw [q] at hc; cases hc
      have key : ∀ a c b r, t = a ++ c :: (b ++ r) → (∀ c ∈ a, (ok c || Hs.escaped c) = true) → (ok c || Hs.escaped c) = false → ok c = false → (∀ c ∈ b, (!ok c) = true) → (∀ c, r.head? = some c → (!ok c) = false) →
          escX codec why ok t = codeX codec why c a.length (1 + b.length) := fun a c b r e ha hc nc hb hr => by
        unfold escX; rw [e, (split_at _ ha fun x hx => by cases hx; exact hc).2]
        have := (split_at (fun c => !ok c) (a := c :: b) (b := r) (fun x hx => (List.mem_cons.1 hx).elim (fun e => by rw [e, nc]; rfl) (hb x)) hr).1
        rw [List.cons_append] at this
        dsimp only; rw [this]; simp [Nat.add_comm]
      constructor
      · intro l; rw [e2] at e
        rw [l.2 a c b r e (fun x hx => escC'.1 (ha x hx)) (fun q => by rw [escC'.2 q] at hc; cases hc) (fun x hx => by have := hb x hx; simpa using this) (fun x hx => by have := hr x hx; simpa using this), ← key a c b r e ha hc nc hb hr]; rfl
      · intro l; refine ⟨fun n => absurd (List.all_eq_true.2 fun c hc => escC'.2 (n c hc)) g, fun a c b r e ha hc hb hr => ?_⟩
        have nc : ok c = false := by cases q : ok c with | false => rfl | true => exact absurd (.inl q) hc
        rw [l, key a c b r e (fun x hx => escC'.2 (ha x hx)) (by cases q : (ok c || Hs.escaped c) with | false => rfl | true => exact absurd (escC'.1 q) hc) nc (fun x hx => by rw [hb x hx]; rfl) (fun x hx => by rw [hr x hx]; rfl)]; rfl
/-- `v.encode(enc, 'surrogateescape').decode('iso-8859-1')`: the codecs utf-8, ascii and latin-1, the last also as 'iso8859-1', which is what nl_langinfo() says, are computed; another one is asked of the outside. -/
def recEsc (enc : V) (t : T) : M V := if enc = st "utf-8" then (do return .str (← encEsc "utf-8" "surrogates not allowed" noSur UnicodeObj.utf8EncodeChar t)) else if enc = st "ascii" then (do return .str (← encEsc "ascii" "ordinal not in range(128)" (· < 128) (fun c => [c]) t))
  else if enc = st "latin-1" ∨ enc = st "iso8859-1" then (do return .str (← encEsc "latin-1" "ordinal not in range(256)" (· < 256) (fun c => [c]) t)) else do meth (← call "str.encode" [.str t, enc, st "surrogateescape"]) "decode" [st "iso-8859-1"]
def RecEsc {β : Type} (enc : V) (t : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (enc = .str (cs "utf-8") → EncEsc "utf-8" "surrogates not allowed" noSur UnicodeObj.utf8EncodeChar t s y fun b => K (.str b) s) ∧ (¬enc = .str (cs "utf-8") →
  (enc = .str (cs "ascii") → EncEsc "ascii" "ordinal not in range(128)" (· < 128) (fun c => [c]) t s y fun b => K (.str b) s) ∧ (¬enc = .str (cs "ascii") →
  (enc = .str (cs "latin-1") ∨ enc = .str (cs "iso8859-1") → EncEsc "latin-1" "ordinal not in range(256)" (· < 256) (fun c => [c]) t s y fun b => K (.str b) s) ∧ (¬(enc = .str (cs "latin-1") ∨ enc = .str (cs "iso8859-1")) →
  On (w.ask "str.encode" [.str t, enc, .str (cs "surrogateescape")] s) y fun b s => Meth b "decode" [.str (cs "iso-8859-1")] w s y K)))
theorem recEsc_iff {β : Type} {enc t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : RecEsc enc t w s y K ↔ y = Then (recEsc enc t w s) k := by
  unfold RecEsc recEsc; simp only [ite_run, then_ite, bind_run, then_then]
  exact if_iff (encEsc_iff fun _ => h _ _) (if_iff (encEsc_iff fun _ => h _ _) (if_iff (encEsc_iff fun _ => h _ _) (on_iff fun _ _ => meth_iff h)))
/-- `v.encode(enc, 'replace').decode('iso-8859-1')`: a '?' for each character that is not in the codec -/
def recRep (enc : V) (t : T) : M V := if enc = st "utf-8" then return .str (t.flatMap fun c => if noSur c = true then UnicodeObj.utf8EncodeChar c else [63]) else if enc = st "ascii" then return .str (t.map fun c => if c < 128 then c else 63)
  else if enc = st "latin-1" ∨ enc = st "iso8859-1" then return .str (t.map fun c => if c < 256 then c else 63) else do meth (← call "str.encode" [.str t, enc, st "replace"]) "decode" [st "iso-8859-1"]
def RecRep {β : Type} (enc : V) (t : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (enc = .str (cs "utf-8") → K (.str (t.flatMap fun c => if noSur c = true then UnicodeObj.utf8EncodeChar c else cs "?")) s) ∧ (¬enc = .str (cs "utf-8") →
  (enc = .str (cs "ascii") → K (.str (t.map fun c => if c < 128 then c else 63)) s) ∧ (¬enc = .str (cs "ascii") →
  (enc = .str (cs "latin-1") ∨ enc = .str (cs "iso8859-1") → K (.str (t.map fun c => if c < 256 then c else 63)) s) ∧ (¬(enc = .str (cs "latin-1") ∨ enc = .str (cs "iso8859-1")) →
  On (w.ask "str.encode" [.str t, enc, .str (cs "replace")] s) y fun b s => Meth b "decode" [.str (cs "iso-8859-1")] w s y K)))
theorem recRep_iff {β : Type} {enc t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : RecRep enc t w s y K ↔ y = Then (recRep enc t w s) k := by
  unfold RecRep recRep; simp only [ite_run, then_ite, bind_run, then_then]
  exact if_iff (h _ _) (if_iff (h _ _) (if_iff (h _ _) (on_iff fun _ _ => meth_iff h)))
def recode (enc v : V) : M V := textOr v (fun t => do
    if (← truthM (← eqM (← readP (cls "sys") "platform") (st "win32"))) = true then do
      let g ← lowerM (← call "os.environ.get" [st "SERVER_SOFTWARE", st ""])
      textOr g (fun g => if cs "microsoft-iis/" <+: g then do return .str (← encodeM (st "utf-8") t) else if cs "apache/" <+: g then return .str t
        else if cs "simplehttp/" <+: g ∧ cs "python/3" <:+: g then do return .str (← encodeM (st "utf-8") t)
        else recRep enc t) (raise badShape)
    else recEsc enc t) (raise badShape)
def Recode {β : Type} (enc v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => ReadP (.meth (cs "sys")) "platform" w s y fun p s => Compared p (.str (cs "win32")) w s y fun b s => Truth b w s y fun win s =>
    (win = true → On (w.ask "os.environ.get" [.str (cs "SERVER_SOFTWARE"), .str []] s) y fun g s => Lower g w s y fun g s => TextOr g (fun g =>
      ((∃ r, cs "microsoft-iis/" ++ r = g) → Encode (.str (cs "utf-8")) t s y fun b => K (.str b) s) ∧ (¬(∃ r, cs "microsoft-iis/" ++ r = g) → ((∃ r, cs "apache/" ++ r = g) → K (.str t) s) ∧ (¬(∃ r, cs "apache/" ++ r = g) →
      ((∃ r, cs "simplehttp/" ++ r = g) ∧ (∃ a r, a ++ cs "python/3" ++ r = g) → Encode (.str (cs "utf-8")) t s y fun b => K (.str b) s) ∧ (¬((∃ r, cs "simplehttp/" ++ r = g) ∧ ∃ a r, a ++ cs "python/3" ++ r = g) →
      RecRep enc t w s y K))))
      (y = (.error badShape, s))) ∧
    (¬win = true → RecEsc enc t w s y K)) (y = (.error badShape, s))
theorem recode_iff {β : Type} {enc v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Recode enc v w s y K ↔ y = Then (recode enc v w s) k := by
  unfold Recode recode; refine textOr_then (fun t => ?_) Iff.rfl
  simp only [ite_run, then_ite, bind_run, then_then]
  refine readP_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => lower_iff fun _ _ => textOr_then (fun g => ?_) Iff.rfl) (recEsc_iff h)
  simp only [ite_run, then_ite, bind_run, then_then]
  exact if_iff (c := cs "microsoft-iis/" <+: g) (encode_iff fun _ => h _ _) (if_iff (c := cs "apache/" <+: g) (h _ _) (if_iff (c := cs "simplehttp/" <+: g ∧ cs "python/3" <:+: g) (encode_iff fun _ => h _ _) (recRep_iff h)))
def envOne (enc x : V) : M (V × V) := do let (k, v) ← unpackTwo x; if (← truthM (← call "_needs_transcode" [k])) = true then return (k, ← recode enc v) else return (k, v)
def readEnv (_ : Unit) : M V := do
  let enc ← call "sys.getfilesystemencoding"; let d ← newM 0 .nil; let r ← Tm.eachM (envOne enc) (← iterM (← call "os.environ.items"))
  return refill d (.dict (pairsV (r.foldl (fun l x => putItem l x.1 x.2) [])))
/-- e is the dict d with e[k] = v set. -/
def Put1 (d : List (V × V)) (x : V × V) (e : List (V × V)) : Prop := ((∀ p ∈ d, p.1 ≠ x.1) → e = d ++ [x]) ∧ ((∃ p ∈ d, p.1 = x.1) → e.length = d.length ∧ ∀ (i : Nat) (p : V × V), d[i]? = some p → (p.1 = x.1 → e[i]? = some x) ∧ (p.1 ≠ x.1 → e[i]? = some p))
/-- e is the dict d after each item of the list was set in turn. -/
inductive Fill1 : List (V × V) → List (V × V) → List (V × V) → Prop | nil {d} : Fill1 d [] d | cons {d x e l f} : Put1 d x e → Fill1 e l f → Fill1 d (x :: l) f
theorem put1_iff {d x e} : Put1 d x e ↔ e = putItem d x.1 x.2 := by
  unfold Put1 putItem
  by_cases h : ∃ p ∈ d, p.1 = x.1
  · have a : d.any (·.1 == x.1) = true := by simpa using h
    have n : ¬∀ p ∈ d, p.1 ≠ x.1 := fun g => by obtain ⟨p, m, q⟩ := h; exact g p m q
    rw [if_pos a]; constructor
    · intro g; obtain ⟨g1, g2⟩ := g.2 h; refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map]; cases q : d[i]? with
      | none => rw [List.getElem?_eq_none]; rfl; rw [g1]; exact List.getElem?_eq_none_iff.1 q
      | some p => by_cases c : p.1 = x.1
                  · rw [(g2 i p q).1 c]; simp [c]
                  · rw [(g2 i p q).2 c]; simp [c]
    · rintro rfl; exact ⟨fun g => absurd g n, fun _ => ⟨by simp, fun i p q => ⟨fun c => by simp [q, c], fun c => by simp [q, c]⟩⟩⟩
  · have a : ¬d.any (·.1 == x.1) = true := by simpa using h
    have n : ∀ p ∈ d, p.1 ≠ x.1 := fun p m q => h ⟨p, m, q⟩
    rw [if_neg a]; exact ⟨fun g => g.1 n, fun g => ⟨fun _ => g, fun q => absurd q h⟩⟩
theorem fill1_iff : ∀ {l d e}, Fill1 d l e ↔ e = l.foldl (fun l x => putItem l x.1 x.2) d
  | [], _, _ => ⟨fun h => (by cases h; rfl), fun h => h ▸ .nil⟩
  | x :: l, d, e => ⟨fun h => (by cases h with | cons a b => have := fill1_iff.1 b; rw [put1_iff.1 a] at this; exact this), fun h => .cons (put1_iff.2 rfl) (fill1_iff.2 h)⟩
def ReadEnvAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.getfilesystemencoding" [] s) y fun enc s0 => On (w.ask "os.environ.items" [] s0) y fun x s => Iter x w s y fun l s =>
  Tm.EachAt (fun x s K => UnpackTwo x w s y fun k v s => On (w.ask "_needs_transcode" [k] s) y fun b s => Truth b w s y fun b s => (b = true → Recode enc v w s y fun v s => K (k, v) s) ∧ (¬b = true → K (k, v) s)) l s
    fun r s => ∀ d, Fill1 [] r d → y = (.ok (newV s0 0 (.dict (pairsV d))), s)
theorem readEnv_iff {a w s y} : ReadEnvAt a w s y ↔ y = readEnv a w s := by
  unfold ReadEnvAt readEnv; simp only [bind_run, newM_run, then_ok]
  refine on_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => ?_
  · unfold envOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact unpackTwo_iff fun _ _ _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff (recode_iff fun _ _ => h _ _) (h _ _)
  · rw [one_iff fun _ => fill1_iff]; exact Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
