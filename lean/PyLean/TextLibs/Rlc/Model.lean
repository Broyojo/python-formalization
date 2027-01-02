import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Tmt.Model

/-! Lib/rlcompleter.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- isinstance(n, dict) -/
def rlcIsDict (n : V) : L Bool := do if isObj n = true then askF "isinstance" [n, cls "dict"] [] >>= fun b => return b else return decide (kindName n = cs "dict")
def RlcIsDict (n : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj n = true → Behind (AskF "isinstance" [n, cls "dict"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj n = true) → y = (.ok (decide (kindName n = cs "dict")), s))
theorem rlcIsDict_iff {n w s y} : RlcIsDict n w s y ↔ Gives (rlcIsDict n) w s y := by
  unfold RlcIsDict rlcIsDict; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- :65-69 -/
def rlcKeep (o n : V) : L V := do if n = .none then do let _ ← sets o "use_main_ns" (.int 1); return V.none else do let _ ← sets o "use_main_ns" (.int 0); let _ ← sets o "namespace" n; return V.none
def RlcKeep (o n : V) (w : World) (s : S) (y : R V) : Prop := (n = .none → Put o "use_main_ns" (.int 1) w s y fun s => y = (.ok (V.none), s)) ∧ (¬n = .none → Put o "use_main_ns" (.int 0) w s y fun s => Put o "namespace" n w s y fun s => y = (.ok (V.none), s))
theorem rlcKeep_iff {o n w s y} : RlcKeep o n w s y ↔ Gives (rlcKeep o n) w s y := by
  unfold RlcKeep rlcKeep; exact gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- x in front of the first text of a sorted list that is not before it; list.sort() of texts, by insertion -/
def rlcPut (x : T) : List T → List T | [] => [x] | z :: l => if x ≤ z then x :: z :: l else z :: rlcPut x l
def rlcSort (l : List T) : List T := l.foldr rlcPut []
/-- Completer.__init__(self, namespace=None) (:44-69) -/
def rlcInit (o : V) (space : Option V) : L V := do let n := dflt space .none; let b ← lift (truthM n); if b = true then do let k ← rlcIsDict n; if k = true then rlcKeep o n else fail (typeX (cs "namespace must be a dictionary")) else rlcKeep o n
def RlcInit (o : V) (space : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg space .none n → Truth n w s y fun b s => (b = true → Behind (RlcIsDict n w s) y fun k s => (k = true → RlcKeep o n w s y) ∧ (¬k = true → y = (.error (typeX (cs "namespace must be a dictionary")), s))) ∧ (¬b = true → RlcKeep o n w s y)
theorem rlcInit_iff {o space w s y} : RlcInit o space w s y ↔ Gives (rlcInit o space) w s y := by
  unfold RlcInit rlcInit; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => rlcIsDict_iff) fun _ _ => gives_if (rlcKeep_iff) (gives_raise)) (rlcKeep_iff))
structure RlcBy where
  self : V
  text : V
  state : V
  readline : Bool
/-- :84-89 -/
def rlcTab (r : Bool) : L V := do if r = true then do let _ ← fn "readline.insert_text" [st "\t"] []; let _ ← fn "readline.redisplay" [] []; return st "" else return st "\t"
def RlcTab (r : Bool) (w : World) (s : S) (y : R V) : Prop := (r = true → On (w.ask "readline.insert_text" [st "\t"] s []) y fun _ s => On (w.ask "readline.redisplay" [] s []) y fun _ s => y = (.ok (st ""), s)) ∧ (¬r = true → y = (.ok (st "\t"), s))
theorem rlcTab_iff {r w s y} : RlcTab r w s y ↔ Gives (rlcTab r) w s y := by
  unfold RlcTab rlcTab; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :93-98 -/
def rlcFill (o t : V) : L Unit := do let c ← fn "warnings.catch_warnings" [] [(cs "action", st "ignore")]; let _v ← Cs.withV c (fun _g => (do let b ← lift (inList "." t); if b = true then do let l ← me o "attr_matches" [t] []; let _ ← sets o "matches" l; return V.none else do let l ← me o "global_matches" [t] []; let _ ← sets o "matches" l; return V.none : L V)); return ()
def RlcFill (o t : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "warnings.catch_warnings" [] s [(cs "action", st "ignore")]) y fun c s => Behind (fun z => Cs.WithV c (fun _g s z' => InList "." t w s z' fun b s => (b = true → MethK o "attr_matches" [t] [] w s z' fun l s => Put o "matches" l w s z' fun s => z' = (.ok (V.none), s)) ∧ (¬b = true → MethK o "global_matches" [t] [] w s z' fun l s => Put o "matches" l w s z' fun s => z' = (.ok (V.none), s))) w s z) y fun _v s => y = (.ok (()), s)
theorem rlcFill_iff {o t w s y} : RlcFill o t w s y ↔ Gives (rlcFill o t) w s y := by
  unfold RlcFill rlcFill; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => inList_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) fun _ _ => gives_pure
/-- l[i] for an int i, and none where this is an IndexError -/
def rlcAt (l : List V) (i : Int) : Option V := if 0 ≤ i then l[i.toNat]? else if -i ≤ l.length then l[(i + l.length).toNat]? else none
/-- `l[i]`, with None for an int that is no place of a list -/
def rlcItem (l i : V) : L V := optL (listIn l) (fun m => (optL (numOf i) (fun n => (return (rlcAt m n).getD .none)) (do if isObj i = true then fail badShape else fail (typeX (cs "list indices must be integers or slices, not " ++ kindName i))))) (lift (itemGet l i) >>= fun v => return v)
def RlcItem (l i : V) (w : World) (s : S) (y : R V) : Prop := (∀ m, (listIn l) = some m → (∀ n, (numOf i) = some n → y = (.ok ((rlcAt m n).getD .none), s)) ∧ ((numOf i) = none → (isObj i = true → y = (.error badShape, s)) ∧ (¬(isObj i = true) → y = (.error (typeX (cs "list indices must be integers or slices, not " ++ kindName i)), s)))) ∧ ((listIn l) = none → ItemGet l i w s y fun v s => y = (.ok (v), s))
theorem rlcItem_iff {l i w s y} : RlcItem l i w s y ↔ Gives (rlcItem l i) w s y := by
  unfold RlcItem rlcItem; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))) (step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure)
/-- :99-102; an IndexError of the reading of self.matches is caught too -/
def rlcGive (o i : V) : L V := do match ← tryL (α := V) (do let l ← rd o "matches"; rlcItem l i >>= fun v => return v) ["IndexError"] with | .inl _e => (return V.none) | .inr v => (return v)
def RlcGive (o i : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "matches" w s z' fun l s => Behind (RlcItem l i w s) z' fun v s => z' = (.ok (v), s)) ["IndexError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem rlcGive_iff {o i w s y} : RlcGive o i w s y ↔ Gives (rlcGive o i) w s y := by
  unfold RlcGive rlcGive; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => rlcItem_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `text.strip()` -/
def rlcStrip (v : V) : L V := do if (hmaText v).isSome || (rawIn v).isSome = true then lift (stripM v) >>= fun t => return t else do if isObj v = true then me v "strip" [] [] >>= fun t => return t else fail (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'strip'"))
def RlcStrip (v : V) (w : World) (s : S) (y : R V) : Prop := ((hmaText v).isSome || (rawIn v).isSome = true → Strip v w s y fun t s => y = (.ok (t), s)) ∧ (¬((hmaText v).isSome || (rawIn v).isSome = true) → (isObj v = true → MethK v "strip" [] [] w s y fun t s => y = (.ok (t), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'strip'")), s)))
theorem rlcStrip_iff {v w s y} : RlcStrip v w s y ↔ Gives (rlcStrip v) w s y := by
  unfold RlcStrip rlcStrip; exact gives_if (step_iff (fun _ h => strip_iff h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- Completer.complete(self, text, state) (:71-102) -/
def rlcComplete (a : RlcBy) : L V := do let u ← flagL a.self "use_main_ns"; let _ ← whenL u (do let d ← rd (cls "__main__") "__dict__"; let _ ← sets a.self "namespace" d; return ()); let t ← rlcStrip a.text; let b ← lift (truthM t); if b = true then do let b ← lift (eqZ a.state (.int 0)); let b ← lift (truthM b); let _ ← whenL b (do let _ ← rlcFill a.self a.text; return ()); rlcGive a.self a.state else do let b ← lift (eqZ a.state (.int 0)); let b ← lift (truthM b); if b = true then rlcTab a.readline else return V.none
def RlcComplete (a : RlcBy) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "use_main_ns" w s) y fun u s => Behind (WhenL u (fun s z' => ReadP (cls "__main__") "__dict__" w s z' fun d s => Put a.self "namespace" d w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => Behind (RlcStrip a.text w s) y fun t s => Truth t w s y fun b s => (b = true → EqZ w y a.state (.int 0) s fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => Behind (RlcFill a.self a.text w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => RlcGive a.self a.state w s y) ∧ (¬b = true → EqZ w y a.state (.int 0) s fun b s => Truth b w s y fun b s => (b = true → RlcTab a.readline w s y) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem rlcComplete_iff {a w s y} : RlcComplete a w s y ↔ Gives (rlcComplete a) w s y := by
  unfold RlcComplete rlcComplete; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => rlcStrip_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => rlcFill_iff) fun _ _ => gives_pure) fun _ _ => rlcGive_iff) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (rlcTab_iff) (gives_pure))
/-- Completer._callable_postfix(self, val, word) (:103-112) -/
def rlcPost (v t : V) : L V := do let b ← hmaCallable v; if b = true then do let t ← lift (plusM "+=" t (st "(")); match ← tryL (α := V) (do let q ← fn "inspect.signature" [v] []; let p ← rd q "parameters"; let b ← lift (truthM p); if b = true then return t else lift (plusM "+=" t (st ")")) >>= fun t => return t) ["ValueError"] with | .inl _e => (return t) | .inr t => (return t) else return t
def RlcPost (v t : V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaCallable v w s) y fun b s => (b = true → PlusAt "+=" t (st "(") w s y fun t s => Caught (fun z' : R V => On (w.ask "inspect.signature" [v] s []) z' fun q s => ReadP q "parameters" w s z' fun p s => Truth p w s z' fun b s => (b = true → z' = (.ok (t), s)) ∧ (¬b = true → PlusAt "+=" t (st ")") w s z' fun t s => z' = (.ok (t), s))) ["ValueError"] y (fun _e s => y = (.ok (t), s)) (fun t s => y = (.ok (t), s))) ∧ (¬b = true → y = (.ok (t), s))
theorem rlcPost_iff {v t w s y} : RlcPost v t w s y ↔ Gives (rlcPost v t) w s y := by
  unfold RlcPost rlcPost; exact behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- keyword.kwlist + keyword.softkwlist of CPython 3.15.2 -/
def rlcWords : List String := ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "_", "case", "lazy", "match", "type"]
/-- What stands for a keyword: with a colon, as it is, or with a blank (:127-131) -/
def rlcShown (w : String) : T := if w ∈ ["finally", "try"] then cs w ++ cs ":" else if w ∈ ["False", "None", "True", "break", "continue", "pass", "else", "_"] then cs w else cs w ++ cs " "
structure RlcSt where
  seen : List V
  found : List V
def rlcStart : RlcSt := ⟨[st "__builtins__"], []⟩
/-- The truth of `word[:n] == text` -/
def rlcBegins (k : V) (n : Int) (t : V) : L Bool := do let x ← lift (Wh.cutM k "[:n]" (fun _ l => l.take n.toNat)); let b ← lift (eqZ x t); lift (truthM b) >>= fun b => return b
def RlcBegins (k : V) (n : Int) (t : V) (w : World) (s : S) (y : R Bool) : Prop := Wh.Cut k "[:n]" (fun _ l => l.take n.toNat) w s y fun x s => EqZ w y x t s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem rlcBegins_iff {k n t w s y} : RlcBegins k n t w s y ↔ Gives (rlcBegins k n t) w s y := by
  unfold RlcBegins rlcBegins; exact step_iff (fun _ h => Wh.cut_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- :121-132 -/
def rlcKeys (n : Int) (t : V) : L RlcSt := (forL (V.list (rlcWords.map st)) rlcStart fun q x => (do let b ← rlcBegins x n t; if b = true then optL (rlcWords.find? fun k => decide (st k = x)) (fun k => (return ⟨q.seen ++ [x], q.found ++ [.str (rlcShown k)]⟩)) (return q) else return q)) >>= fun q => return q
def RlcKeys (n : Int) (t : V) (w : World) (s : S) (y : R RlcSt) : Prop := For (V.list (rlcWords.map st)) rlcStart (fun q x s z' => Behind (RlcBegins x n t w s) z' fun b s => (b = true → (∀ k, (rlcWords.find? fun k => decide (st k = x)) = some k → z' = (.ok (⟨q.seen ++ [x], q.found ++ [.str (rlcShown k)]⟩), s)) ∧ ((rlcWords.find? fun k => decide (st k = x)) = none → z' = (.ok (q), s))) ∧ (¬b = true → z' = (.ok (q), s))) w s y fun q s => y = (.ok (q), s)
theorem rlcKeys_iff {n t w s y} : RlcKeys n t w s y ↔ Gives (rlcKeys n t) w s y := by
  unfold RlcKeys rlcKeys; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => rlcBegins_iff) fun _ _ => gives_if (optL_iff (fun _ => gives_pure) (gives_pure)) (gives_pure)) fun _ _ => gives_pure
/-- :134-138 for one namespace d -/
def rlcSpace (o : V) (n : Int) (t : V) (d : V) (q : RlcSt) : L RlcSt := do let l ← pairsOf d; (forL l q fun q p => (do let m ← lift (unpackS 2 p); let b ← rlcBegins (m.getD 0 .none) n t; if b = true ∧ q.seen.any (sameVal (m.getD 0 .none)) = false then do let v ← me o "_callable_postfix" [m.getD 1 .none, m.getD 0 .none] []; return ⟨q.seen ++ [m.getD 0 .none], q.found ++ [v]⟩ else return q)) >>= fun q => return q
def RlcSpace (o : V) (n : Int) (t : V) (d : V) (q : RlcSt) (w : World) (s : S) (y : R RlcSt) : Prop := Behind (PairsOf d w s) y fun l s => For l q (fun q p s z' => UnpackS 2 p w s z' fun m s => Behind (RlcBegins (m.getD 0 .none) n t w s) z' fun b s => (b = true ∧ q.seen.any (sameVal (m.getD 0 .none)) = false → MethK o "_callable_postfix" [m.getD 1 .none, m.getD 0 .none] [] w s z' fun v s => z' = (.ok (⟨q.seen ++ [m.getD 0 .none], q.found ++ [v]⟩), s)) ∧ (¬(b = true ∧ q.seen.any (sameVal (m.getD 0 .none)) = false) → z' = (.ok (q), s))) w s y fun q s => y = (.ok (q), s)
theorem rlcSpace_iff {o n t d q w s y} : RlcSpace o n t d q w s y ↔ Gives (rlcSpace o n t d q) w s y := by
  unfold RlcSpace rlcSpace; exact behind_iff (fun _ => pairsOf_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => rlcBegins_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) fun _ _ => gives_pure
/-- Completer.global_matches(self, text) (:114-139) -/
def rlcGlobal (o t : V) : L V := do let n ← lift (lenZ t); let q ← rlcKeys n t; let d ← rd o "namespace"; let e ← rd (cls "builtins") "__dict__"; let q ← rlcSpace o n t d q; let q ← rlcSpace o n t e q; lift (newOf q.found) >>= fun r => return r
def RlcGlobal (o t : V) (w : World) (s : S) (y : R V) : Prop := LenZ t w s y fun n s => Behind (RlcKeys n t w s) y fun q s => ReadP o "namespace" w s y fun d s => ReadP (cls "builtins") "__dict__" w s y fun e s => Behind (RlcSpace o n t d q w s) y fun q s => Behind (RlcSpace o n t e q w s) y fun q s => NewOf q.found s y fun r s => y = (.ok (r), s)
theorem rlcGlobal_iff {o t w s y} : RlcGlobal o t w s y ↔ Gives (rlcGlobal o t) w s y := by
  unfold RlcGlobal rlcGlobal; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => behind_iff (fun _ => rlcKeys_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => rlcSpace_iff) fun _ _ => behind_iff (fun _ => rlcSpace_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- A letter or digit of any script, or `_`: `\w` -/
def rlcWordy (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
/-- The words that stand at the beginning of t with one dot between two of them, and what is behind them -/
def rlcChain : Nat → T → List T × T
  | 0, t => ([], t)
  | k + 1, t => match t.takeWhile rlcWordy, t.dropWhile rlcWordy with
    | [], _ => ([], t)
    | w, [] => ([w], [])
    | w, c :: r => if c = 46 then (match rlcChain k r with | ([], _) => ([w], c :: r) | (l, u) => (w :: l, u)) else ([w], c :: r)
/-- re.match(r"(\w+(\.\w+)*)\.(\w*)", t): the groups 1 and 3 -/
def rlcSplit (t : T) : Option (T × T) := match rlcChain (t.length + 1) t with
  | (l, 46 :: _) => if l = [] then none else some (List.intercalate [46] l, [])
  | (l, _) => if l.length < 2 then none else some (List.intercalate [46] l.dropLast, l.getLastD [])
/-- re.match() for any text; ty gives the name of the type of an object, of which at most 200 bytes of UTF-8 stand in the text -/
def rlcHead (ty : V → T) (v : V) : L (Option (T × T)) := optL (hmaText v) (fun t => (return rlcSplit t)) (do if (rawIn v).isSome = true then fail (typeX (cs "cannot use a string pattern on a bytes-like object")) else fail (typeX (cs "expected string or bytes-like object, got '" ++ ((if isObj v = true then Ut.cutB 200 (ty v) else kindName v) ++ cs "'"))))
def RlcHead (ty : V → T) (v : V) (_ : World) (s : S) (y : R (Option (T × T))) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (rlcSplit t), s)) ∧ ((hmaText v) = none → ((rawIn v).isSome = true → y = (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)) ∧ (¬((rawIn v).isSome = true) → y = (.error (typeX (cs "expected string or bytes-like object, got '" ++ ((if isObj v = true then Ut.cutB 200 (ty v) else kindName v) ++ cs "'"))), s)))
theorem rlcHead_iff {ty v w s y} : RlcHead ty v w s y ↔ Gives (rlcHead ty v) w s y := by
  unfold RlcHead rlcHead; exact optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- set(q), or what update(q) puts into a set: each name once, in the order in which they come -/
def rlcNames (q : V) : L (List T) := (forL q [] fun l v => (optL (hmaText v) (fun t => (return (if t ∈ l then l else l ++ [t]))) (fail badShape))) >>= fun l => return l
def RlcNames (q : V) (w : World) (s : S) (y : R (List T)) : Prop := For q [] (fun l v s z' => (∀ t, (hmaText v) = some t → z' = (.ok ((if t ∈ l then l else l ++ [t])), s)) ∧ ((hmaText v) = none → z' = (.error badShape, s))) w s y fun l s => y = (.ok (l), s)
theorem rlcNames_iff {q w s y} : RlcNames q w s y ↔ Gives (rlcNames q) w s y := by
  unfold RlcNames rlcNames; exact for_iff (fun _ _ _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) fun _ _ => gives_pure
/-- words (:164-170) -/
def rlcContent (x : V) : L (List T) := do let q ← fn "dir" [x] []; let l ← rlcNames q; let l := l.filter fun t => decide (t ≠ cs "__builtins__"); let b ← askF "hasattr" [x, st "__class__"] []; if b = true then do let c ← fn "getattr" [x, st "__class__"] []; let q ← fn "get_class_members" [c] []; let m ← rlcNames q; let l := if cs "__class__" ∈ l then l else l ++ [cs "__class__"]; return (l ++ m.filter fun t => decide (t ∉ l)) else return l
def RlcContent (x : V) (w : World) (s : S) (y : R (List T)) : Prop := On (w.ask "dir" [x] s []) y fun q s => Behind (RlcNames q w s) y fun l s => (let l := l.filter fun t => decide (t ≠ cs "__builtins__"); Behind (AskF "hasattr" [x, st "__class__"] [] w s) y fun b s => (b = true → On (w.ask "getattr" [x, st "__class__"] s []) y fun c s => On (w.ask "get_class_members" [c] s []) y fun q s => Behind (RlcNames q w s) y fun m s => (let l := if cs "__class__" ∈ l then l else l ++ [cs "__class__"]; y = (.ok ((l ++ m.filter fun t => decide (t ∉ l))), s))) ∧ (¬b = true → y = (.ok (l), s)))
theorem rlcContent_iff {x w s y} : RlcContent x w s y ↔ Gives (rlcContent x) w s y := by
  unfold RlcContent rlcContent; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => rlcNames_iff) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => rlcNames_iff) fun _ _ => gives_pure) (gives_pure)
/-- :184-190: is the word t an attribute that must not be asked? -/
def rlcHeld (x t : V) : L Bool := do let k ← fn "type" [x] []; let c ← fn "getattr" [k, t, .none] []; let b ← askF "isinstance" [c, V.list [cls "property", cls "getset_descriptor", cls "member_descriptor"]] []; if b = true then return true else do let b ← askF "hasattr" [c, st "__get__"] []; if b = true then do let b ← hmaCallable c; return !b else return false
def RlcHeld (x t : V) (w : World) (s : S) (y : R Bool) : Prop := On (w.ask "type" [x] s []) y fun k s => On (w.ask "getattr" [k, t, .none] s []) y fun c s => Behind (AskF "isinstance" [c, V.list [cls "property", cls "getset_descriptor", cls "member_descriptor"]] [] w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (AskF "hasattr" [c, st "__get__"] [] w s) y fun b s => (b = true → Behind (HmaCallable c w s) y fun b s => y = (.ok (!b), s)) ∧ (¬b = true → y = (.ok (false), s)))
theorem rlcHeld_iff {x t w s y} : RlcHeld x t w s y ↔ Gives (rlcHeld x t) w s y := by
  unfold RlcHeld rlcHeld; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_pure) (gives_pure))
/-- :195-198 -/
def rlcLazy (x t : V) : L Bool := do let b ← askF "isinstance" [x, cls "module"] []; if b = true then do let d ← rd x "__dict__"; let v ← me d "get" [t] []; askF "isinstance" [v, cls "lazy_import"] [] >>= fun b => return b else return false
def RlcLazy (x t : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (AskF "isinstance" [x, cls "module"] [] w s) y fun b s => (b = true → ReadP x "__dict__" w s y fun d s => MethK d "get" [t] [] w s y fun v s => Behind (AskF "isinstance" [v, cls "lazy_import"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem rlcLazy_iff {x t w s y} : RlcLazy x t w s y ↔ Gives (rlcLazy x t) w s y := by
  unfold RlcLazy rlcLazy; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- :195-202 -/
def rlcValue (x t : V) : L V := do let b ← rlcLazy x t; if b = true then do let d ← rd x "__dict__"; me d "get" [t] [] >>= fun v => return v else fn "getattr" [x, t, .none] [] >>= fun v => return v
def RlcValue (x t : V) (w : World) (s : S) (y : R V) : Prop := Behind (RlcLazy x t w s) y fun b s => (b = true → ReadP x "__dict__" w s y fun d s => MethK d "get" [t] [] w s y fun v s => y = (.ok (v), s)) ∧ (¬b = true → On (w.ask "getattr" [x, t, .none] s []) y fun v s => y = (.ok (v), s))
theorem rlcValue_iff {x t w s y} : RlcValue x t w s y ↔ Gives (rlcValue x t) w s y := by
  unfold RlcValue rlcValue; exact behind_iff (fun _ => rlcLazy_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
structure RlcTry where
  self : V
  thing : V
  expr : T
  attr : T
  words : List T
/-- What goes into the list for the word w (:182-207) -/
def rlcWord (a : RlcTry) (k : T) : L V := do let b ← rlcHeld a.thing (.str k); if b = true then return .str (a.expr ++ (cs "." ++ k)) else do let v ← rlcValue a.thing (.str k); if v = .none then return .str (a.expr ++ (cs "." ++ k)) else me a.self "_callable_postfix" [v, .str (a.expr ++ (cs "." ++ k))] [] >>= fun v => return v
def RlcWord (a : RlcTry) (k : T) (w : World) (s : S) (y : R V) : Prop := Behind (RlcHeld a.thing (.str k) w s) y fun b s => (b = true → y = (.ok (.str (a.expr ++ (cs "." ++ k))), s)) ∧ (¬b = true → Behind (RlcValue a.thing (.str k) w s) y fun v s => (v = .none → y = (.ok (.str (a.expr ++ (cs "." ++ k))), s)) ∧ (¬v = .none → MethK a.self "_callable_postfix" [v, .str (a.expr ++ (cs "." ++ k))] [] w s y fun v s => y = (.ok (v), s)))
theorem rlcWord_iff {a k w s y} : RlcWord a k w s y ↔ Gives (rlcWord a k) w s y := by
  unfold RlcWord rlcWord; exact behind_iff (fun _ => rlcHeld_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => rlcValue_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- Is w one of the words that are shown, when those that begin with p are not? -/
def rlcWanted (attr w : T) (p : Option T) : Bool := decide (attr <+: w) && !(p.any fun p => decide (w.take (attr.length + 1) = p))
/-- One turn of the loop (:179-211) -/
def rlcTurn (a : RlcTry) (p : Option T) : L (Option T ⊕ V) := do let l ← forL (V.list ((a.words.filter fun k => rlcWanted a.attr k p).map .str)) [] fun l x => (do let v ← rlcWord a ((hmaText x).getD []); return (l ++ [v])); if l ≠ [] ∨ p = none then optL (l.mapM hmaText) (fun t => (do let r ← lift (newOf ((rlcSort t).map .str)); return .inr r)) (fail badShape) else return .inl (if p = some (cs "_") then some (cs "__") else none)
def RlcTurn (a : RlcTry) (w : World) (p : Option T) (s : S) (y : R (Option T ⊕ V)) : Prop := For (V.list ((a.words.filter fun k => rlcWanted a.attr k p).map .str)) [] (fun l x s z' => Behind (RlcWord a ((hmaText x).getD []) w s) z' fun v s => z' = (.ok ((l ++ [v])), s)) w s y fun l s => (l ≠ [] ∨ p = none → (∀ t, (l.mapM hmaText) = some t → NewOf ((rlcSort t).map .str) s y fun r s => y = (.ok (.inr r), s)) ∧ ((l.mapM hmaText) = none → y = (.error badShape, s))) ∧ (¬(l ≠ [] ∨ p = none) → y = (.ok (.inl (if p = some (cs "_") then some (cs "__") else none)), s))
theorem rlcTurn_iff {a w p s y} : RlcTurn a w p s y ↔ Gives (rlcTurn a p) w s y := by
  unfold RlcTurn rlcTurn; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => rlcWord_iff) fun _ _ => gives_pure) fun _ _ => gives_if (optL_iff (fun _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure) (gives_raise)) (gives_pure)
structure RlcAttrBy where
  self : V
  text : V
  order : List T → List T
  ty : V → T := kindName
/-- :158-161: none when the text cannot be evaluated -/
def rlcEval (o : V) (x : T) : L (Option V) := do match ← tryL (α := V) (do let d ← rd o "namespace"; fn "eval" [.str x, d] [] >>= fun v => return v) ["Exception"] with | .inl _e => (return none) | .inr v => (return some v)
def RlcEval (o : V) (x : T) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => ReadP o "namespace" w s z' fun d s => On (w.ask "eval" [.str x, d] s []) z' fun v s => z' = (.ok (v), s)) ["Exception"] y (fun _e s => y = (.ok (none), s)) (fun v s => y = (.ok (some v), s))
theorem rlcEval_iff {o x w s y} : RlcEval o x w s y ↔ Gives (rlcEval o x) w s y := by
  unfold RlcEval rlcEval; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- Completer.attr_matches(self, text) (:141-213) -/
def rlcAttr (a : RlcAttrBy) : L V := do let m ← rlcHead a.ty a.text; optL m (fun p => (do let v ← rlcEval a.self p.1; optL v (fun x => (do let l ← rlcContent x; let q := (⟨a.self, x, p.1, p.2, a.order l⟩ : RlcTry); loop (rlcTurn q) (if p.2 = [] then some (cs "_") else if p.2 = cs "_" then some (cs "__") else none) >>= fun r => return r)) (lift (newOf []) >>= fun r => return r))) (lift (newOf []) >>= fun r => return r)
def RlcAttr (a : RlcAttrBy) (w : World) (s : S) (y : R V) : Prop := Behind (RlcHead a.ty a.text w s) y fun m s => (∀ p, m = some p → Behind (RlcEval a.self p.1 w s) y fun v s => (∀ x, v = some x → Behind (RlcContent x w s) y fun l s => (let q := (⟨a.self, x, p.1, p.2, a.order l⟩ : RlcTry); Behind (Runs (RlcTurn q w) (if p.2 = [] then some (cs "_") else if p.2 = cs "_" then some (cs "__") else none) s) y fun r s => y = (.ok (r), s))) ∧ (v = none → NewOf [] s y fun r s => y = (.ok (r), s))) ∧ (m = none → NewOf [] s y fun r s => y = (.ok (r), s))
theorem rlcAttr_iff {a w s y} : RlcAttr a w s y ↔ Gives (rlcAttr a) w s y := by
  unfold RlcAttr rlcAttr; exact behind_iff (fun _ => rlcHead_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => rlcEval_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => rlcContent_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := RlcTurn _ w) (step := rlcTurn _) fun _ _ _ => rlcTurn_iff) fun _ _ => gives_pure) (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure)
/-- get_class_members(klass) (:215-220) -/
def rlcMembers (c : V) : L V := do let r ← fn "dir" [c] []; let b ← askF "hasattr" [c, st "__bases__"] []; if b = true then do let q ← rd c "__bases__"; (forL q r fun r x => (do let m ← fn "get_class_members" [x] []; lift (plusM "+" r m) >>= fun r => return r)) >>= fun r => return r else return r
def RlcMembers (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dir" [c] s []) y fun r s => Behind (AskF "hasattr" [c, st "__bases__"] [] w s) y fun b s => (b = true → ReadP c "__bases__" w s y fun q s => For q r (fun r x s z' => On (w.ask "get_class_members" [x] s []) z' fun m s => PlusAt "+" r m w s z' fun r s => z' = (.ok (r), s)) w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (r), s))
theorem rlcMembers_iff {c w s y} : RlcMembers c w s y ↔ Gives (rlcMembers c) w s y := by
  unfold RlcMembers rlcMembers; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

