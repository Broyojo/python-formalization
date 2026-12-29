import PyLean.TextLibs.Hs.Log
import PyLean.TextLibs.Sl.Send
import PyLean.TextLibs.Ut.Runner

/-! Lib/http/server.py: SimpleHTTPRequestHandler (:722-1001), with its laws. os, posixpath, urllib.parse, html, shutil, mimetypes, email.utils, datetime, io.BytesIO and open are calls of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __init__, do_GET, do_HEAD, copyfile (:749-769, 962-976) -/
structure SimpleArgs where
  args : List V
  directory : Option V := none
  extra : Option V := none
  kw : Names := []
def simpleInit (a : V × SimpleArgs) : M V := do
  let (o, b) := a
  let d ← (if dflt b.directory .none = .none then call "os.getcwd" else return dflt b.directory .none : M V)
  let _ ← setV o "directory" (← call "os.fspath" [d])
  let _ ← setV o "extra_response_headers" (dflt b.extra .none)
  let _ ← call "super().__init__" (o :: b.args) b.kw
  return .none
def SimpleInitAt (a : V × SimpleArgs) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.directory .none d → ∀ x, Arg a.2.extra .none x →
  let Go : V → S → Prop := fun d s => On (w.ask "os.fspath" [d] s) y fun p s => Put a.1 "directory" p w s y fun s => Put a.1 "extra_response_headers" x w s y fun s => On (w.ask "super().__init__" (a.1 :: a.2.args) s a.2.kw) y fun _ s => y = (.ok .none, s)
  (d = .none → On (w.ask "os.getcwd" [] s) y Go) ∧ (¬d = .none → Go d s)
theorem simpleInit_iff {a w s y} : SimpleInitAt a w s y ↔ y = simpleInit a w s := by
  unfold SimpleInitAt simpleInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; sl
def doGet (o : V) : M V := do
  let f ← meth o "send_head"
  if (← truthM f) = true then do let _ ← finalM (do let c ← readP o "copyfile"; let t ← readP o "wfile"; callV c [f, t]) (meth f "close"); return .none else return .none
def DoGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "send_head" [] w s y fun f s => Truth f w s y fun b s =>
  (b = true → ∀ z, Final (fun r => ReadP o "copyfile" w s r fun c s => ReadP o "wfile" w s r fun t s => Called c [f, t] [] w s r fun v s => r = (.ok v, s)) z (fun s K => Meth f "close" [] w s z fun _ s => K s) → On z y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem called_last {f a w s} {y : R V} : (Called f a [] w s y fun v s => y = (.ok v, s)) ↔ y = callV f a [] w s := (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem final_close {m : M V} {f : V} {A : R V → Prop} {w s z} (h : ∀ r, A r ↔ r = m w s) : Final A z (fun s K => Meth f "close" [] w s z fun _ s => K s) ↔ z = finalM m (meth f "close") w s := final_iff h fun _ _ => meth_iff fun _ _ => Iff.rfl
theorem doGet_iff {o w s y} : DoGetAt o w s y ↔ y = doGet o w s := by
  unfold DoGetAt doGet; simp only [bind_run, ite_run, pure_run]
  refine meth_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ Iff.rfl
  rw [one_iff fun z => final_close (m := do let c ← readP o "copyfile"; let t ← readP o "wfile"; callV c [_, t]) fun r => by simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => called_last]
  exact on_iff fun _ _ => Iff.rfl
def doHead (o : V) : M V := do let f ← meth o "send_head"; if (← truthM f) = true then do let _ ← meth f "close"; return .none else return .none
def DoHeadAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "send_head" [] w s y fun f s => Truth f w s y fun b s => (b = true → Meth f "close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem doHead_iff {o w s y} : DoHeadAt o w s y ↔ y = doHead o w s := by unfold DoHeadAt doHead; sl
def copyfile (a : V × V × V) : M V := do let _ ← call "shutil.copyfileobj" [a.2.1, a.2.2]; return .none
def CopyfileAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "shutil.copyfileobj" [a.2.1, a.2.2] s) y fun _ s => y = (.ok .none, s)
theorem copyfile_iff {a w s y} : CopyfileAt a w s y ↔ y = copyfile a w s := by unfold CopyfileAt copyfile; sl

/-! ### _send_extra_response_headers (:771-779) -/
def setFail (k : Kinds) (v : V) (e : X) : X := if e.mro.head? = some (cs "TypeError") then typeX (cs "cannot use '" ++ (k.fullOf v ++ (cs "' as a set element (" ++ (e.text ++ cs ")")))) else e
/-- The hash of v for a set: an exception of it, or it goes on -/
def hashed (k : Kinds) (v : V) : M Unit := match hashOf k v with | some e => raise (setFail k v e) | none => return ()
def Hashed {β : Type} (k : Kinds) (v : V) (s : S) (y : R β) (K : Prop) : Prop := (∀ e, hashOf k v = some e → (e.mro.head? = some (cs "TypeError") → y = (.error (builtinX "TypeError" [] (cs "cannot use '" ++ (k.fullOf v ++ (cs "' as a set element (" ++ (e.text ++ cs ")"))))), s)) ∧ (¬e.mro.head? = some (cs "TypeError") → y = (.error e, s))) ∧ (hashOf k v = none → K)
theorem hashed_iff {β : Type} {q v w s} {y : R β} {K} {k : Unit → S → R β} (h : K ↔ y = k () s) : Hashed q v s y K ↔ y = Then (hashed q v w s) k := by
  unfold Hashed hashed; rw [opt_iff]; cases hashOf q v with
  | none => exact h
  | some e => show _ ↔ y = (.error (setFail q v e), s); unfold setFail; dsimp only; by_cases g : e.mro.head? = some (cs "TypeError")
              · rw [if_pos g]; exact ⟨fun l => l.1 g, fun l => ⟨fun _ => l, fun n => absurd g n⟩⟩
              · rw [if_neg g]; exact ⟨fun l => l.2 g, fun l => ⟨fun n => absurd n g, fun _ => l⟩⟩
/-- `{h.lower() for h, _ in l}` -/
def lowSet (k : Kinds) : List V → M (List V)
  | [] => return []
  | p :: l => do let (h, _) ← unpackTwo p; let v ← lowerM h; hashed k v; let r ← lowSet k l; return v :: r
def LowSet {β : Type} (k : Kinds) (w : World) (y : R β) : List V → S → (List V → S → Prop) → Prop
  | [], s, K => K [] s
  | p :: l, s, K => UnpackTwo p w s y fun h _ s => Lower h w s y fun v s => Hashed k v s y (LowSet k w y l s fun r s => K (v :: r) s)
theorem lowSet_iff {β : Type} {q w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ r s, K r s ↔ y = k r s) → (LowSet q w y l s K ↔ y = Then (lowSet q l w s) k)
  | [], _, _, _, h => h _ _
  | p :: l, _, _, _, h => by unfold LowSet lowSet; simp only [bind_run, then_then]; exact unpackTwo_iff fun _ _ _ => lower_iff fun _ _ => hashed_iff (lowSet_iff fun _ _ => h _ _)
/-- The headers of self that are not among the names d, each with _is_extra=True -/
def extras (k : Kinds) (o : V) (d : List V) : List V → M V
  | [] => return .none
  | p :: l => do
    let (h, v) ← unpackTwo p
    let n ← lowerM h; hashed k n
    if d.any (fun x => sameKey k x n) = true then extras k o d l
    else do let _ ← methK o "send_header" [h, v] [(cs "_is_extra", .bool true)]; extras k o d l
def Extras (k : Kinds) (o : V) (d : List V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok .none, s)
  | p :: l, s => UnpackTwo p w s y fun h v s => Lower h w s y fun n s => Hashed k n s y (((∃ x ∈ d, sameKey k x n = true) → Extras k o d w y l s) ∧ (¬(∃ x ∈ d, sameKey k x n = true) → MethK o "send_header" [h, v] [(cs "_is_extra", .bool true)] w s y fun _ s => Extras k o d w y l s))
theorem extras_iff {k o d w} {y : R V} : ∀ {l s}, Extras k o d w y l s ↔ y = extras k o d l w s
  | [], _ => Iff.rfl
  | p :: l, _ => by
    unfold Extras extras; simp only [bind_run]
    refine unpackTwo_iff fun _ _ _ => lower_iff fun _ _ => hashed_iff ?_
    simp only [ite_run, bind_run, List.any_eq_true]; exact if_iff extras_iff (methK_iff fun _ _ => extras_iff)
def sendExtra (a : Kinds × V) : M V := do
  let (k, o) := a
  if (← readP o "extra_response_headers") ≠ .none then do
    let d ← lowSet k (← iterM (← readP o "_default_response_headers"))
    extras k o d (← iterM (← readP o "extra_response_headers"))
  else return .none
def SendExtraAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "extra_response_headers" w s y fun h s =>
  (h ≠ .none → ReadP a.2 "_default_response_headers" w s y fun d s => Iter d w s y fun d s => LowSet a.1 w y d s fun d s => ReadP a.2 "extra_response_headers" w s y fun h s => Iter h w s y fun l s => Extras a.1 a.2 d w y l s) ∧ (¬h ≠ .none → y = (.ok .none, s))
theorem sendExtra_iff {a w s y} : SendExtraAt a w s y ↔ y = sendExtra a w s := by
  unfold SendExtraAt sendExtra; simp only [bind_run, ite_run, then_then]
  exact readP_iff fun _ _ => if_iff (readP_iff fun _ _ => iter_iff fun _ _ => lowSet_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => extras_iff) Iff.rfl

/-! ### Paths -/
/-- `v.split(c, 1)[0]` -/
def headAt (c : Nat) (v : V) : M V := textOr v (fun t => return .str (t.takeWhile (· ≠ c))) do firstM (← meth v "split" [.str [c], .int 1])
/-- a is what stands before the first c in t, or t when it has none. -/
def UpTo (c : Nat) (t a : T) : Prop := c ∉ a ∧ (t = a ∨ ∃ r, t = a ++ c :: r)
theorem upTo_iff {c t a} : UpTo c t a ↔ a = t.takeWhile (· ≠ c) := by
  constructor
  · rintro ⟨n, h⟩
    have all : ∀ x ∈ a, (decide (x ≠ c)) = true := fun x hx => decide_eq_true fun e => n (e ▸ hx)
    rcases h with rfl | ⟨r, rfl⟩
    · have := (split_at (fun x => decide (x ≠ c)) (a := t) (b := []) all (by simp)).1; rw [List.append_nil] at this; exact this.symm
    · exact (split_at (fun x => decide (x ≠ c)) all fun x hx => by cases hx; simp).1.symm
  · rintro rfl
    obtain ⟨a, b, e, ha, hb⟩ := split_has (fun x => decide (x ≠ c)) t
    rw [e, (split_at _ ha hb).1]
    refine ⟨fun h => by have := ha c h; simp at this, ?_⟩
    cases b with
    | nil => exact .inl (by simp)
    | cons d b => have := hb d rfl; simp at this; subst this; exact .inr ⟨b, rfl⟩
def HeadAt {β : Type} (c : Nat) (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => ∀ a, UpTo c t a → K (.str a) s) (Meth v "split" [.str [c], .int 1] w s y fun l s => First l w s y K)
theorem headAt_iff {β : Type} {c v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HeadAt c v w s y K ↔ y = Then (headAt c v w s) k := by
  unfold HeadAt headAt; refine textOr_then (fun t => ?_) ?_
  · rw [one_iff fun _ => upTo_iff]; exact h _ _
  · simp only [bind_run, then_then]; exact meth_iff fun _ _ => first_iff h
/-- `path` without what stands behind '#' and '?', and without its %-codes -/
def plainPath (v : V) : M V := do
  let v ← headAt 63 (← headAt 35 v)
  match ← tryE (call "urllib.parse.unquote" [v] [(cs "errors", st "surrogatepass")]) ["UnicodeDecodeError"] with | .inl _ => call "urllib.parse.unquote" [v] | .inr r => return r
def PlainPath {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := HeadAt 35 v w s y fun v s => HeadAt 63 v w s y fun v s =>
  Or (w.ask "urllib.parse.unquote" [v] s [(cs "errors", .str (cs "surrogatepass"))]) ["UnicodeDecodeError"] y (fun _ s => On (w.ask "urllib.parse.unquote" [v] s) y K) K
theorem plainPath_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PlainPath v w s y K ↔ y = Then (plainPath v w s) k := by
  unfold PlainPath plainPath; simp only [bind_run, then_then, tryE_run, then_else]
  exact headAt_iff fun _ _ => headAt_iff fun _ _ => or_iff (fun _ _ => on_iff h) fun _ _ => h _ _
/-- `v.endswith(…)` for texts that are given -/
def endsM (v : V) (l : List T) (arg : V) : M Bool := textOr v (fun t => return l.any fun e => decide (e <:+ t)) do truthM (← meth v "endswith" [arg])
def Ends {β : Type} (v : V) (l : List T) (arg : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  TextOr v (fun t => ((∃ e ∈ l, ∃ a, t = a ++ e) → K true s) ∧ (¬(∃ e ∈ l, ∃ a, t = a ++ e) → K false s)) (Meth v "endswith" [arg] w s y fun r s => Truth r w s y K)
theorem ends_iff {β : Type} {v l a w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Ends v l a w s y K ↔ y = Then (endsM v l a w s) k := by
  unfold Ends endsM; refine textOr_then (fun t => ?_) ?_
  · have e : (∃ e ∈ l, ∃ a, t = a ++ e) ↔ (l.any fun e => decide (e <:+ t)) = true := by
      rw [List.any_eq_true]; exact exists_congr fun e => and_congr_right fun _ => by rw [decide_eq_true_iff]; exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
    rw [e, pure_run, then_ok]
    cases l.any fun e => decide (e <:+ t) with
    | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun n => absurd rfl n⟩⟩
    | false => exact ⟨fun l => (h _ _).1 (l.2 (by simp)), fun l => ⟨fun n => (by cases n), fun _ => (h _ _).2 l⟩⟩
  · simp only [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff h
/-- l are the parts of t between the c, in their order. -/
inductive Parts (c : Nat) : T → List T → Prop
  | last {a} : c ∉ a → Parts c a [a]
  | more {a t l} : c ∉ a → Parts c t l → Parts c (a ++ c :: t) (a :: l)
theorem parts_has (c : Nat) : ∀ t, Parts c t (splitC c t)
  | [] => .last (by simp)
  | x :: r => by
    have ih := parts_has c r
    unfold splitC; by_cases e : x = c
    · rw [if_pos e, e]; exact .more (a := []) (by simp) ih
    · rw [if_neg e]; generalize splitC c r = l at ih
      cases ih with
      | last h => exact .last (by simp [h, Ne.symm e])
      | @more a t l h ih => exact .more (a := x :: a) (by simp [h, Ne.symm e]) ih
theorem parts_one {c t l l'} (h : Parts c t l) (g : Parts c t l') : l = l' := by
  have cut : ∀ {a b r r' : T}, c ∉ a → c ∉ b → a ++ c :: r = b ++ c :: r' → a = b ∧ r = r' := fun {a b r r'} ha hb e => by
    have h1 := split_at (fun x => decide (x ≠ c)) (a := a) (b := c :: r) (fun x hx => decide_eq_true fun e => ha (e ▸ hx)) (fun x hx => by cases hx; simp)
    have h2 := split_at (fun x => decide (x ≠ c)) (a := b) (b := c :: r') (fun x hx => decide_eq_true fun e => hb (e ▸ hx)) (fun x hx => by cases hx; simp)
    rw [e] at h1; exact ⟨h1.1.symm.trans h2.1, (List.cons.inj (h1.2.symm.trans h2.2)).2⟩
  induction h generalizing l' with
  | last h => cases g with | last _ => rfl | more _ _ => exact absurd (by simp) h
  | @more a t l h _ ih =>
    generalize e : a ++ c :: t = u at g
    cases g with
    | last n => exact absurd (by rw [← e]; simp) n
    | more n g => obtain ⟨rfl, rfl⟩ := cut h n e; rw [ih g]
theorem parts_iff {c t l} : Parts c t l ↔ l = splitC c t := ⟨fun h => parts_one h (parts_has c t), fun h => h ▸ parts_has c t⟩

/-! ### translate_path (:932-960) -/
/-- `for word in words:`, over the words that are not empty: one with a directory in it, '.' and '..' is left out, each other goes behind the path. -/
def walk (p : V) : List T → M V
  | [] => return p
  | t :: l => if t = [] then walk p l else do
    if (← truthM (← call "os.path.dirname" [.str t])) = true then walk p l
    else if t = cs "." ∨ t = cs ".." then walk p l
    else do walk (← call "os.path.join" [p, .str t]) l
def Walk {β : Type} (w : World) (y : R β) (K : V → S → Prop) : V → List T → S → Prop
  | p, [], s => K p s
  | p, t :: l, s => (t = [] → Walk w y K p l s) ∧ (¬t = [] → On (w.ask "os.path.dirname" [.str t] s) y fun d s => Truth d w s y fun b s => (b = true → Walk w y K p l s) ∧ (¬b = true →
    (t = cs "." ∨ t = cs ".." → Walk w y K p l s) ∧ (¬(t = cs "." ∨ t = cs "..") → On (w.ask "os.path.join" [p, .str t] s) y fun p s => Walk w y K p l s)))
theorem walk_iff {β : Type} {w} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l p s}, Walk w y K p l s ↔ y = Then (walk p l w s) k
  | [], _, _ => h _ _
  | t :: l, _, _ => by
    unfold Walk walk; simp only [ite_run, bind_run, then_ite, then_then]
    exact if_iff (walk_iff h) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (walk_iff h) (if_iff (walk_iff h) (on_iff fun _ _ => walk_iff h)))
/-- `path += '/'` -/
def slashed (p : V) : M V := textOr p (fun t => return .str (t ++ [47])) (if plain p = true then raise (typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName p ++ cs "' and 'str'"))) else call "+=" [p, st "/"])
def Slashed {β : Type} (p : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr p (fun t => K (.str (t ++ cs "/")) s)
  ((plain p = true → y = (.error (typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName p ++ cs "' and 'str'"))), s)) ∧ (¬plain p = true → On (w.ask "+=" [p, .str (cs "/")] s) y K))
theorem slashed_iff {β : Type} {p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Slashed p w s y K ↔ y = Then (slashed p w s) k := by
  unfold Slashed slashed; refine textOr_then (fun _ => h _ _) ?_; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `v.endswith('/')`, before its truth is asked -/
def slashEnd (v : V) : M V := textOr v (fun t => return .bool (decide (cs "/" <:+ t))) (meth v "endswith" [st "/"])
def SlashEnd {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => ((∃ a, t = a ++ cs "/") → K (.bool true) s) ∧ (¬(∃ a, t = a ++ cs "/") → K (.bool false) s)) (Meth v "endswith" [.str (cs "/")] w s y K)
theorem slashEnd_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SlashEnd v w s y K ↔ y = Then (slashEnd v w s) k := by
  unfold SlashEnd slashEnd; refine textOr_then (fun t => ?_) (meth_iff h)
  have e : (∃ a, t = a ++ cs "/") ↔ cs "/" <:+ t := ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  rw [e, pure_run, then_ok]
  by_cases q : cs "/" <:+ t
  · rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 (l.1 q), fun l => ⟨fun _ => (h _ _).2 l, fun n => absurd q n⟩⟩
  · rw [decide_eq_false q]; exact ⟨fun l => (h _ _).1 (l.2 q), fun l => ⟨fun n => absurd n q, fun _ => (h _ _).2 l⟩⟩
def translatePath (a : V × V) : M V := do
  let (o, path) := a
  let p ← plainPath path
  let e ← slashEnd p
  let n ← text (← call "posixpath.normpath" [p])
  let r ← walk (← readP o "directory") (splitC 47 n)
  if (← truthM e) = true then slashed r else return r
def TranslatePathAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := PlainPath a.2 w s y fun p s => SlashEnd p w s y fun e s => On (w.ask "posixpath.normpath" [p] s) y fun n s => IsText n s y fun n =>
  ∀ l, Parts 47 n l → ReadP a.1 "directory" w s y fun d s => Walk w y (fun r s => Truth e w s y fun b s => (b = true → Slashed r w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok r, s))) d l s
theorem slashed_last {p w s} {y : R V} : (Slashed p w s y fun v s => y = (.ok v, s)) ↔ y = slashed p w s := (slashed_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem translatePath_iff {a w s y} : TranslatePathAt a w s y ↔ y = translatePath a w s := by
  unfold TranslatePathAt translatePath; simp only [bind_run]
  refine plainPath_iff fun _ _ => slashEnd_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => ?_
  rw [one_iff fun _ => parts_iff]
  exact readP_iff fun _ _ => walk_iff fun _ _ => by refine truth_iff fun _ _ => ?_; rw [ite_run]; exact if_iff slashed_last Iff.rfl

/-! ### guess_type (:978-1001) -/
def guessType (a : V × V) : M V := do
  let (o, path) := a
  let (_, ext) ← unpackTwo (← call "posixpath.splitext" [path])
  if (← inM ext (← readP o "extensions_map")) = true then do itemGet (← readP o "extensions_map") ext
  else do
    let ext ← lowerM ext
    if (← inM ext (← readP o "extensions_map")) = true then do itemGet (← readP o "extensions_map") ext
    else do
      let (g, _) ← unpackTwo (← call "mimetypes.guess_file_type" [path])
      if (← truthM g) = true then return g else readP o "default_content_type"
def GuessTypeAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "posixpath.splitext" [a.2] s) y fun r s => UnpackTwo r w s y fun _ ext s =>
  let Found : V → S → Prop := fun e s => ReadP a.1 "extensions_map" w s y fun m s => ItemGet m e w s y fun v s => y = (.ok v, s)
  ReadP a.1 "extensions_map" w s y fun m s => InAt ext m w s y fun b s => (b = true → Found ext s) ∧ (¬b = true → Lower ext w s y fun ext s => ReadP a.1 "extensions_map" w s y fun m s => InAt ext m w s y fun b s =>
  (b = true → Found ext s) ∧ (¬b = true → On (w.ask "mimetypes.guess_file_type" [a.2] s) y fun r s => UnpackTwo r w s y fun g _ s => Truth g w s y fun b s => (b = true → y = (.ok g, s)) ∧ (¬b = true → ReadP a.1 "default_content_type" w s y fun v s => y = (.ok v, s))))
theorem itemGet_last {d k w s} {y : R V} : (ItemGet d k w s y fun v s => y = (.ok v, s)) ↔ y = itemGet d k w s := (itemGet_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem readP_last {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := (readP_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem guessType_iff {a w s y} : GuessTypeAt a w s y ↔ y = guessType a w s := by
  unfold GuessTypeAt guessType; simp only [bind_run, ite_run]
  refine on_iff fun _ _ => unpackTwo_iff fun _ _ _ => readP_iff fun _ _ => in_iff fun _ _ => if_iff (readP_iff fun _ _ => itemGet_last) ?_
  exact lower_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ => if_iff (readP_iff fun _ _ => itemGet_last) (on_iff fun _ _ => unpackTwo_iff fun _ _ _ => truth_iff fun _ _ => if_iff Iff.rfl readP_last)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
