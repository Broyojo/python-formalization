import PyLean.CoreLibs.ValMod.GnMulti
import PyLean.CoreLibs.ValMod.MgFormat
import PyLean.CoreLibs.EmailMod.MsgTwo

/-!
The parameters of a header on actual texts: Lib/email/message.py:668-687, 745-794, 796-816, 879-923

The state is the list of the headers. Two functions are given: `split` is `_parseparam`, and `dec` is `utils.decode_params`; the statements are for all such functions.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ValMod.Pm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open Hd (self')
open Wo (joinT)

abbrev Heads := List (T × T)
/-- A parameter: its name, and a text or the tuple of an RFC 2231 value -/
abbrev Prm := T × V
structure Pa where
  /-- `list(_parseparam(text))` -/
  split : T → List T
  /-- `utils.decode_params` -/
  dec : List (T × T) → List Prm
  /-- `_get_params_preserve` for a header with this text -/
  kept : T → List Prm
  /-- `get_params(unquote=q)` for a header with this text -/
  prm : T → Bool → List Prm
  /-- `str` of a tuple -/
  rep : V → T
  /-- The exception with which `policy.header_store_parse` refuses a name, if it does -/
  refuse : T → Option V
def isNamed (n : T) (h : T × T) : Bool := lower h.1 == lower n
/-- The text of the first header of a name -/
def ix (n : T) (hs : Heads) : Option T := (hs.find? (isNamed n)).map (·.2)
def prV (p : Prm) : V := .tup [.str p.1, p.2]
def hdV (p : T × T) : V := .tup [.str p.1, .str p.2]
/-- The first header of the name gets the text. -/
def replFirst (n t : T) : Heads → Option Heads
  | [] => none
  | h :: r => if isNamed n h = true then some ((h.1, t) :: r) else (replFirst n t r).map (h :: ·)
def optV : Option T → V | some t => .str t | none => .none
def pStrs (l : List V) : List T := l.filterMap fun v => match v with | .str t => some t | _ => none
def showV (rep : V → T) : V → T | .str t => t | v => rep v
def pmC (p : Pa) (n : String) (a : List V) : M Heads V V := match n, a with
  | "object()", [] => pure (.name "missing")
  | "_.get(_, _)", [_, .str h, d] => fun s => (.ok (match ix h s with | some t => .str t | none => d), s)
  | "_.get(_)", [_, .str h] => fun s => (.ok (optV (ix h s)), s)
  | "_parseparam(_)", [.str t] => pure (.lst ((p.split t).map .str))
  | "_.split(_, _)", [.str t, .str [c], .int 1] => pure (if c ∈ t then .lst [.str (t.takeWhile (· != c)), .str ((t.dropWhile (· != c)).drop 1)] else .lst [.str t])
  | "_.strip()", [.str t] => pure (.str (strip t))
  | "_.lower()", [.str t] => pure (.str (lower t))
  | "utils.decode_params(_)", [.lst l] => pure (.lst ((p.dec (l.filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none)).map prV))
  | "_._get_params_preserve(_, _)", [_, d, .str h] => fun s => (.ok (match ix h s with | some t => .lst ((p.kept t).map prV) | none => d), s)
  | "_.get_params(header=_, unquote=_)", [_, .str h, .bool q] => fun s => (.ok (match ix h s with | some t => .lst ((p.prm t q).map prV) | none => .none), s)
  | "_.get_param(_, header=_)", [_, .str k, .str h] => fun s => (.ok (match ix h s with | some t => ((p.prm t true).find? fun x => lower x.1 == lower k).elim .none (·.2) | none => .none), s)
  | "_formatparam(_, _, _)", [.str k, v, .bool q] => fun s => ((Mg.fmtF k (some v) (some q)).map fun v => .str (Gn.ofV v), s)
  | "_.join(_)", [.str d, .lst l] => pure (.str (joinT d (pStrs l)))
  | "del _[_]", [_, .str h] => fun s => (.ok .none, s.filter fun x => !isNamed h x)
  | "_[_] = _", [_, .str h, .str t] => fun s => match p.refuse h with | none => (.ok .none, s ++ [(h, t)]) | some e => (.error e, s)
  | "_.replace_header(_, _)", [_, .str h, .str t] => fun s => match (s.find? (isNamed h)).bind (fun x => p.refuse x.1) with | some e => (.error e, s) | none => match replFirst h t s with | some s => (.ok .none, s) | none => (.error (.exc "KeyError" [.str (lower h)]), s)
  | "_ % _", [.str f, .str b] => pure (.str (f.take 1 ++ b ++ f.drop 3))
  | "_ % _", [.str _, .tup [.str k, v]] => pure (.str (k ++ cs "=" ++ showV p.rep v))
  | "_.header_store_parse(_, _)", [_, .str h, .str t] => match p.refuse h with | none => pure (hdV (h, t)) | some e => raise e
  | _, _ => unmodelled
def Bpm (p : Pa) : World Heads V := { vW (fun _ _ => none) cmps with
  call := pmC p
  same := fun a b => match a, b with | .name a, .name b => a == b | _, _ => false
  test := fun n a => match n, a with
    | "isinstance(_, tuple)", [.tup _] => pure true
    | "isinstance(_, tuple)", [_] => pure false
    | "_ in _", [.str h, .name _] => fun s => (.ok (ix h s).isSome, s)
    | "_ == _", [.str a, .str b] => pure (a == b)
    | "_ == _", [.tup _, .str _] => pure false
    | "_ != _", [.str a, .str b] => pure (a != b)
    | "_ != _", [.str _, .none] => pure true
    | _, _ => unmodelled
  attr := fun n _ => if n = "_headers" then fun s => (.ok (.lst (s.map hdV)), s) else pure (.name "policy")
  setattr := fun _ _ v _ => (.ok (), match v with | .lst l => l.filterMap (fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none) | _ => [])
  pair := fun v => match v with | .tup [a, b] => pure (a, b) | .lst [a, b] => pure (a, b) | .lst _ => raise (bad "ValueError" "not enough values to unpack (expected 2, got 1)") | _ => unmodelled }

/-! ### _get_params_preserve -/

def keptF (p : Pa) (hs : Heads) (d : V) (h : T) : Except V V := (runG (paramsKept (gW (Bpm p)) ((match ix h hs with | some t => (p.split t).length | none => 0) + 1) (self', d, .str h)) hs).1
/-- Name and value of a piece: the parts before and after the first `=`, or the piece and nothing -/
def Halves (t : T) (r : T × T) : Prop := (61 ∉ t ∧ r = (strip t, [])) ∨ ∃ a b, t = a ++ 61 :: b ∧ 61 ∉ a ∧ r = (strip a, strip b)
def KeptLaw (f : Pa → Heads → V → T → Except V V) : Prop := ∀ p hs d h,
  (ix h hs = none → f p hs d h = .ok d) ∧
  ∀ t, ix h hs = some t → ∃ l : List (T × T), l.length = (p.split t).length ∧ (∀ (i : Nat) (x : T) (r : T × T), (p.split t)[i]? = some x → l[i]? = some r → Halves x r) ∧ f p hs d h = .ok (.lst ((p.dec l).map prV))
def half (t : T) : T × T := if 61 ∈ t then (strip (t.takeWhile (· != 61)), strip ((t.dropWhile (· != 61)).drop 1)) else (strip t, [])
theorem half_ok (t : T) : Halves t (half t) := by
  unfold half Halves
  by_cases h : 61 ∈ t
  · rw [if_pos h]; right
    have key : ∀ t : T, 61 ∈ t → t = t.takeWhile (· != 61) ++ 61 :: (t.dropWhile (· != 61)).drop 1 ∧ 61 ∉ t.takeWhile (· != 61) := by
      intro t; induction t with
      | nil => intro h; cases h
      | cons c t ih =>
        intro h
        by_cases hc : c = 61
        · subst hc; simp
        · have h2 : 61 ∈ t := by rcases List.mem_cons.1 h with h | h; exact absurd h.symm hc; exact h
          obtain ⟨i1, i2⟩ := ih h2
          have hb : (c != 61) = true := by simpa using hc
          rw [List.takeWhile_cons, if_pos hb, List.dropWhile_cons, if_pos hb]
          exact ⟨by rw [List.cons_append, ← i1], by simp [i2]; exact fun h => hc h.symm⟩
    exact ⟨_, _, (key t h).1, (key t h).2, rfl⟩
  · rw [if_neg h]; exact .inl ⟨h, rfl⟩
theorem nameValue_run (p : Pa) (t : T) (s : Heads) : nameValue (Bpm p) (.str t) s = (.ok (hdV (half t)), s) := by
  unfold nameValue Cli.tryX half
  have a1 : (Bpm p).call "_.split(_, _)" [.str t, (Bpm p).s "=", (Bpm p).int 1] s = (.ok (if 61 ∈ t then .lst [.str (t.takeWhile (· != 61)), .str ((t.dropWhile (· != 61)).drop 1)] else .lst [.str t]), s) := rfl
  have a2 : ∀ t s, (Bpm p).call "_.strip()" [.str t] s = (.ok (.str (strip t)), s) := fun _ _ => rfl
  by_cases h : 61 ∈ t
  · rw [if_pos h] at a1 ⊢
    simp only [bind_run, a1, show ∀ a b s, (Bpm p).pair (.lst [a, b]) s = (.ok (a, b), s) from fun _ _ _ => rfl, a2, pure_run]; rfl
  · rw [if_neg h] at a1 ⊢
    simp only [bind_run, a1, show ∀ a s, (Bpm p).pair (.lst [a]) s = (.error (bad "ValueError" "not enough values to unpack (expected 2, got 1)"), s) from fun _ _ => rfl]
    rfl
theorem list_app {σ β : Type} (body : List V → V → M σ V (List V)) (g : β → V) (g' : β → V) (s : σ) (h : ∀ acc x, body acc (g x) s = (.ok (acc ++ [g' x]), s)) : ∀ (l : List β) (acc : List V), listF body (l.map g) acc s = (.ok (acc ++ l.map g'), s)
  | [], acc => by rw [List.map_nil, listF_nil]; simp [pure_run]
  | x :: l, acc => by rw [List.map_cons, listF_cons, h]; show listF body (l.map g) (acc ++ [g' x]) s = _; rw [list_app body g g' s h l]; simp
theorem ofHd (l : List (T × T)) : ((l.map hdV).filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filterMap_cons]; show a :: _ = _; rw [ih]
theorem keptLaw_proven : KeptLaw keptF := by
  intro p hs d h
  have a1 : ∀ s c, (gW (Bpm p)).call "object()" [] ⟨s, c⟩ = (.ok (.name "missing"), ⟨s, c⟩) := fun _ _ => rfl
  have a2 : ∀ s c, (gW (Bpm p)).call "_.get(_, _)" [self', .str h, .name "missing"] ⟨s, c⟩ = (.ok (match ix h s with | some t => .str t | none => .name "missing"), ⟨s, c⟩) := fun _ _ => rfl
  constructor
  · intro hn
    unfold keptF runG paramsKept; dsimp only
    rw [bind_run, a1]; dsimp only
    rw [bind_run, a2, hn]; rfl
  · intro t ht
    refine ⟨(p.split t).map half, by simp, fun i x r h1 h2 => ?_, ?_⟩
    · rw [List.getElem?_map, h1] at h2; injection h2 with h2; subst h2; exact half_ok x
    · have sm : SimAt (paramsKept (gW (Bpm p)) ((p.split t).length + 1) (self', d, .str h)) (do
          let l ← listF (fun l p' => do return l ++ [← nameValue (Bpm p) p']) ((p.split t).map .str) []
          (Bpm p).call "utils.decode_params(_)" [.lst l]) hs := by
        intro c; unfold paramsKept; dsimp only
        rw [bind_run, a1]; dsimp only
        rw [bind_run, a2, ht]; dsimp only
        rw [if_neg (show ¬(gW (Bpm p)).same (.str t) (.name "missing") = true from by show ¬false = true; simp)]
        rw [bind_run, show (gW (Bpm p)).call "_parseparam(_)" [.str t] ⟨hs, c⟩ = (.ok (.lst ((p.split t).map .str)), ⟨hs, c⟩) from rfl]; dsimp only
        refine Sim.bind (sim_over (Bpm p) _ _ ((p.split t).map .str) rfl (by simp) [] fun b x _ => Sim.bind ?_ fun _ => Sim.pure _) (fun x => Sim.up _) _ c
        unfold nameValue
        refine Sim.tryX ?_ fun e => ?_
        · sim
        · unfold on
          rw [show (gW (Bpm p)).isExc = (Bpm p).isExc from rfl]
          by_cases he : (Bpm p).isExc "ValueError" e = true
          · rw [if_pos he, if_pos he]; dsimp only; sim
          · rw [if_neg he, if_neg he]; trivial
      unfold keptF; rw [ht]
      rw [runG_at sm, bind_run, list_app _ V.str (fun x => hdV (half x)) hs (fun acc x => by rw [bind_run, nameValue_run]; rfl)]
      show Except.ok _ = _
      rw [List.nil_append, show (p.split t).map (fun x => hdV (half x)) = ((p.split t).map half).map hdV by rw [List.map_map]; rfl]
      congr 2
      rw [← ofHd ((p.split t).map half)]
      rw [ofHd, ofHd]

/-! ### set_param and del_param -/

structure SetA where
  param : T
  value : V
  header : T
  requote : Bool
  charset : V
  language : T
  replace : Bool
def SetA.args (a : SetA) : SetArgs V := ⟨self', .str a.param, a.value, some (.str a.header), some (.bool a.requote), some a.charset, some (.str a.language), some (.bool a.replace)⟩
def setF (p : Pa) (hs : Heads) (a : SetA) : Except V Unit × Heads := runG (setParam (gW (Bpm p)) ((match ix a.header hs with | some t => (p.prm t a.requote).length | none => 0) + 1) a.args) hs
def delF (p : Pa) (hs : Heads) (param header : T) (requote : Bool) : Except V Unit × Heads := runG (delParam (gW (Bpm p)) ((match ix header hs with | some t => (p.prm t requote).length | none => 0) + 1) (self', .str param, some (.str header), some (.bool requote))) hs
/-- The value that is written: with a charset it is the tuple of RFC 2231. -/
def SetA.val (a : SetA) : V := match a.value with | .tup l => .tup l | v => if truthV a.charset = true then .tup [a.charset, .str a.language, v] else v
/-- The texts of parameters, or the exception of the first that has none; `_formatparam` is the body, see FormatLaw -/
def fmtAll (q : Bool) : List Prm → Except V (List T)
  | [] => .ok []
  | x :: r => match Mg.fmtF x.1 (some x.2) (some q) with
    | .ok v => (fmtAll q r).map (Gn.ofV v :: ·)
    | .error e => .error e
/-- The parameters in one text; those without a text at the start are left out. -/
def together (l : List T) : T := joinT (cs "; ") (l.dropWhile (·.isEmpty))
/-- The first header of the name has the text `new` in its place. -/
def InPlace (n new : T) (hs hs' : Heads) : Prop := ∃ a h b, hs = a ++ h :: b ∧ (∀ x ∈ a, isNamed n x = false) ∧ isNamed n h = true ∧ hs' = a ++ (h.1, new) :: b
/-- The header has the text `new` now: nothing is done if it had it; else it is put in its place, or all of the name are deleted and it is put at the end. A name that the policy refuses raises, and then the headers of the name are deleted already, but not with `replace`. -/
def Stored (p : Pa) (n new : T) (replace : Bool) (hs : Heads) (r : Except V Unit × Heads) : Prop :=
  if ix n hs = some new then r = (.ok (), hs) else
  if replace = true then match (hs.find? (isNamed n)).bind (fun x => p.refuse x.1) with
    | some e => r = (.error e, hs)
    | none => (r.1 = .ok () ∧ InPlace n new hs r.2) ∨ (ix n hs = none ∧ r = (.error (.exc "KeyError" [.str (lower n)]), hs))
  else match p.refuse n with
    | some e => r = (.error e, hs.filter fun x => !isNamed n x)
    | none => r = (.ok (), (hs.filter fun x => !isNamed n x) ++ [(n, new)])
def isPrm (k : T) (x : Prm) : Bool := lower x.1 == lower k
/-- What the header is taken to be if it is absent -/
def before (hs : Heads) (n : T) : T := (ix n hs).getD (if lower n = cs "content-type" then cs "text/plain" else [])
/-- The header has the parameter, and the first value of it is not empty. -/
def Has (p : Pa) (hs : Heads) (n k : T) : Prop := ∃ t x, ix n hs = some t ∧ (p.prm t true).find? (isPrm k) = some x ∧ truthV x.2 = true
def SetLaw (f : Pa → Heads → SetA → Except V Unit × Heads) : Prop := ∀ p hs a,
  (Has p hs a.header a.param → ∀ t, ix a.header hs = some t →
    match fmtAll a.requote ((p.prm t a.requote).map fun x => if isPrm a.param x = true then (a.param, a.val) else x) with
    | .ok l => Stored p a.header (together l) a.replace hs (f p hs a)
    | .error e => f p hs a = (.error e, hs)) ∧
  (¬Has p hs a.header a.param →
    match Mg.fmtF a.param (some a.val) (some a.requote) with
    | .ok v => Stored p a.header (if before hs a.header = [] then Gn.ofV v else before hs a.header ++ cs "; " ++ Gn.ofV v) a.replace hs (f p hs a)
    | .error e => f p hs a = (.error e, hs))
def DelLaw (f : Pa → Heads → T → T → Bool → Except V Unit × Heads) : Prop := ∀ p hs k n q,
  (ix n hs = none → f p hs k n q = (.ok (), hs)) ∧
  ∀ t, ix n hs = some t → match fmtAll q ((p.prm t q).filter fun x => !isPrm k x) with
    | .ok l => Stored p n (together l) false hs (f p hs k n q)
    | .error e => f p hs k n q = (.error e, hs)

/-- One more parameter, as the loop does it -/
def plus (acc t : T) : T := if acc = [] then t else acc ++ cs "; " ++ t
theorem plus_all : ∀ (l : List T) (acc : T), l.foldl plus acc = if acc = [] then together l else joinT (cs "; ") (acc :: l)
  | [], acc => by
    by_cases h : acc = []
    · subst h; rfl
    · rw [if_neg h]; rfl
  | t :: l, acc => by
    rw [List.foldl_cons, plus_all l]
    by_cases h : acc = []
    · subst h
      show (if (if ([] : T) = [] then t else _) = [] then _ else joinT _ ((if ([] : T) = [] then t else _) :: l)) = _
      rw [if_pos rfl, if_pos rfl]
      unfold together
      by_cases ht : t = []
      · subst ht; rw [if_pos rfl]; rfl
      · rw [if_neg ht, List.dropWhile_cons, if_neg (by cases t <;> simp at ht ⊢)]
    · rw [if_neg h, show plus acc t = acc ++ cs "; " ++ t from if_neg h, if_neg (by simp [h]), Gn.join_flat, Gn.join_flat, List.flatMap_cons]; simp
/-- One pass of either loop: `g` gives the parameter to write, if there is one. -/
theorem loop_run (p : Pa) (q : Bool) (body : V → V → M Heads V V) (g : Prm → Option Prm) (s : Heads)
    (h : ∀ (acc : T) (x : Prm), body (.str acc) (prV x) s = match g x with
      | none => (.ok (.str acc), s)
      | some y => match Mg.fmtF y.1 (some y.2) (some q) with | .ok v => (.ok (.str (plus acc (Gn.ofV v))), s) | .error e => (.error e, s)) :
    ∀ (l : List Prm) (acc : T), listF body (l.map prV) (.str acc) s = match fmtAll q (l.filterMap g) with | .ok ts => (.ok (.str (ts.foldl plus acc)), s) | .error e => (.error e, s)
  | [], acc => rfl
  | x :: l, acc => by
    rw [List.map_cons, listF_cons, h, List.filterMap_cons]
    cases hg : g x with
    | none => exact loop_run p q body g s h l acc
    | some y =>
      dsimp only
      rw [fmtAll]
      cases hf : Mg.fmtF y.1 (some y.2) (some q) with
      | error e => rfl
      | ok v =>
        dsimp only
        rw [loop_run p q body g s h l]
        cases fmtAll q (l.filterMap g) <;> rfl
theorem bne_dec (a b : T) : (a != b) = decide (some b ≠ some a) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : ¬b = a := fun h' => h h'.symm
    simp [h, h']
theorem repl_ok (n t : T) : ∀ hs : Heads, (∀ hs', replFirst n t hs = some hs' → InPlace n t hs hs') ∧ (replFirst n t hs = none → ix n hs = none)
  | [] => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | h :: r => by
    obtain ⟨i1, i2⟩ := repl_ok n t r
    unfold replFirst ix
    by_cases hn : isNamed n h = true
    · rw [if_pos hn]
      refine ⟨fun hs' h' => ?_, fun h' => by cases h'⟩
      injection h' with h'; subst h'; exact ⟨[], h, r, rfl, by simp, hn, rfl⟩
    · rw [if_neg hn, List.find?_cons, show isNamed n h = false by simpa using hn]
      constructor
      · intro hs' h'
        cases hr : replFirst n t r with
        | none => rw [hr] at h'; cases h'
        | some r' =>
          rw [hr] at h'; injection h' with h'; subst h'
          obtain ⟨a, x, b, rfl, h2, h3, rfl⟩ := i1 r' hr
          refine ⟨h :: a, x, b, rfl, fun y hy => ?_, h3, rfl⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · simpa using hn
          · exact h2 y hy
      · intro h'
        cases hr : replFirst n t r with
        | none => exact i2 hr
        | some r' => rw [hr] at h'; cases h'
/-- The end of both methods -/
theorem store_run (p : Pa) (n new : T) (replace : Bool) (hs : Heads) (m : M Heads V Unit)
    (hm : m = (do if (← (Bpm p).test "_ != _" [.str new, ← (Bpm p).call "_.get(_)" [self', .str n]]) = true then
      if replace = true then do_ (Bpm p) "_.replace_header(_, _)" [self', .str n, .str new] else do delItem (Bpm p) self' (.str n); putItem (Bpm p) self' (.str n) (.str new))) : Stored p n new replace hs (m hs) := by
  subst hm
  have a1 : (Bpm p).call "_.get(_)" [self', .str n] hs = (.ok (optV (ix n hs)), hs) := rfl
  have a2 : ∀ o, (Bpm p).test "_ != _" [.str new, optV o] hs = (.ok (decide (o ≠ some new)), hs) := by
    intro o; cases o with
    | none => rfl
    | some t => show ((.ok (new != t), hs) : Except V Bool × Heads) = _; rw [bne_dec]
  unfold Stored
  rw [bind_run, a1]; dsimp only
  rw [bind_run, a2]; dsimp only
  by_cases h : ix n hs = some new
  · rw [if_pos h, h]; simp only [ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false]; rfl
  · have hd : decide (ix n hs ≠ some new) = true := by simpa using h
    rw [if_neg h, hd]
    cases replace with
    | false =>
      simp only [ite_true, Bool.false_eq_true, ite_false]
      unfold delItem putItem do_
      rw [bind_run, bind_run, show (Bpm p).call "del _[_]" [self', .str n] hs = (.ok .none, hs.filter fun x => !isNamed n x) from rfl]; dsimp only [pure_run]
      rw [bind_run, show (Bpm p).call "_[_] = _" [self', .str n, .str new] (hs.filter fun x => !isNamed n x) = (match p.refuse n with | none => (.ok .none, (hs.filter fun x => !isNamed n x) ++ [(n, new)]) | some e => (.error e, hs.filter fun x => !isNamed n x)) from rfl]
      cases p.refuse n <;> rfl
    | true =>
      simp only [ite_true]
      unfold do_
      rw [bind_run, show (Bpm p).call "_.replace_header(_, _)" [self', .str n, .str new] hs = (match (hs.find? (isNamed n)).bind (fun x => p.refuse x.1) with | some e => (.error e, hs) | none => match replFirst n new hs with | some s => (.ok .none, s) | none => (.error (.exc "KeyError" [.str (lower n)]), hs)) from rfl]
      cases (hs.find? (isNamed n)).bind (fun x => p.refuse x.1) with
      | some e => rfl
      | none =>
      dsimp only
      cases hr : replFirst n new hs with
      | some r => exact .inl ⟨rfl, (repl_ok n new hs).1 r hr⟩
      | none => exact .inr ⟨(repl_ok n new hs).2 hr, rfl⟩
/-- The step that both loops have -/
theorem add_run (p : Pa) (q : Bool) (acc : T) (y : Prm) (hs : Heads) :
    (if (!acc.isEmpty) = false then (Bpm p).call "_formatparam(_, _, _)" [.str y.1, y.2, .bool q] else do TextLibs.Op.join (Bpm p) "; " ((Bpm p).lst [.str acc, ← (Bpm p).call "_formatparam(_, _, _)" [.str y.1, y.2, .bool q]])) hs =
      match Mg.fmtF y.1 (some y.2) (some q) with | .ok v => (.ok (.str (plus acc (Gn.ofV v))), hs) | .error e => (.error e, hs) := by
  have b4 : (Bpm p).call "_formatparam(_, _, _)" [.str y.1, y.2, .bool q] hs = ((Mg.fmtF y.1 (some y.2) (some q)).map fun v => .str (Gn.ofV v), hs) := rfl
  unfold plus
  cases acc with
  | nil => rw [if_pos (show (!([] : T).isEmpty) = false from rfl), b4]; cases Mg.fmtF y.1 (some y.2) (some q) <;> rfl
  | cons c r =>
    rw [if_neg (by simp), bind_run, b4]
    cases Mg.fmtF y.1 (some y.2) (some q) with
    | error e => rfl
    | ok v => dsimp only; rw [if_neg (by simp)]; rfl
theorem delLaw_proven : DelLaw delF := by
  intro p hs k n q
  constructor
  · intro h
    unfold delF runG delParam; dsimp only
    rw [bind_run, show isIn (gW (Bpm p)) ((some (V.str n)).getD ((gW (Bpm p)).s "content-type")) self' ⟨hs, []⟩ = (.ok (ix n hs).isSome, ⟨hs, []⟩) from rfl, h]; rfl
  · intro t ht
    let step : V → V → M Heads V V := fun new x => do
      let (p', v) ← (Bpm p).pair x
      let l ← (Bpm p).call "_.lower()" [p']
      if (← (Bpm p).test "_ != _" [l, ← (Bpm p).call "_.lower()" [.str k]]) = false then return new else
      if (← (Bpm p).truth new) = false then (Bpm p).call "_formatparam(_, _, _)" [p', v, .bool q]
      else do TextLibs.Op.join (Bpm p) "; " ((Bpm p).lst [new, ← (Bpm p).call "_formatparam(_, _, _)" [p', v, .bool q]])
    have sm : SimAt (delParam (gW (Bpm p)) ((p.prm t q).length + 1) (self', .str k, some (.str n), some (.bool q))) (do
        let new ← listF step ((p.prm t q).map prV) (.str [])
        if (← (Bpm p).test "_ != _" [new, ← (Bpm p).call "_.get(_)" [self', .str n]]) = true then do
          delItem (Bpm p) self' (.str n)
          putItem (Bpm p) self' (.str n) new) hs := by
      intro c; unfold delParam; dsimp only
      rw [bind_run, show isIn (gW (Bpm p)) ((some (V.str n)).getD ((gW (Bpm p)).s "content-type")) self' ⟨hs, c⟩ = (.ok (ix n hs).isSome, ⟨hs, c⟩) from rfl, ht]; dsimp only
      rw [if_pos (show (some t).isSome = true from rfl)]
      rw [bind_run, show (gW (Bpm p)).call "_.get_params(header=_, unquote=_)" [self', (some (V.str n)).getD ((gW (Bpm p)).s "content-type"), (some (V.bool q)).getD ((gW (Bpm p)).bool true)] ⟨hs, c⟩ = (.ok (match ix n hs with | some t => .lst ((p.prm t q).map prV) | none => .none), ⟨hs, c⟩) from rfl, ht]; dsimp only
      refine Sim.bind (sim_over (Bpm p) _ _ ((p.prm t q).map prV) rfl (by simp) (V.str []) (body' := step) fun b x _ => ?_) (fun x => ?_) _ c
      · refine Sim.bind (Sim.up _) fun y => ?_
        unfold TextLibs.Op.join; sim
      · unfold delItem putItem do_; sim
    unfold delF; rw [ht]; dsimp only
    rw [runG_at sm]
    rw [bind_run, loop_run p q step (fun x => if isPrm k x = true then none else some x) hs (fun acc x => ?_)]
    · have hfl : ∀ l : List Prm, l.filterMap (fun x => if isPrm k x = true then none else some x) = l.filter fun x => !isPrm k x := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => rw [List.filterMap_cons, List.filter_cons, ← ih]; cases isPrm k x <;> rfl
      rw [hfl]
      cases hq : fmtAll q ((p.prm t q).filter fun x => !isPrm k x) with
      | error e => rfl
      | ok l =>
        dsimp only
        rw [plus_all, if_pos rfl]
        exact store_run p n (together l) false hs _ rfl
    · show (do
        let l ← (Bpm p).call "_.lower()" [.str x.1]
        if (← (Bpm p).test "_ != _" [l, ← (Bpm p).call "_.lower()" [.str k]]) = false then return (V.str acc) else
        if (← (Bpm p).truth (.str acc)) = false then (Bpm p).call "_formatparam(_, _, _)" [.str x.1, x.2, .bool q]
        else do TextLibs.Op.join (Bpm p) "; " ((Bpm p).lst [.str acc, ← (Bpm p).call "_formatparam(_, _, _)" [.str x.1, x.2, .bool q]]) : M Heads V V) hs = _
      have b1 : ∀ t s, (Bpm p).call "_.lower()" [.str t] s = (.ok (.str (lower t)), s) := fun _ _ => rfl
      have b2 : ∀ a b s, (Bpm p).test "_ != _" [.str a, .str b] s = (.ok (a != b), s) := fun _ _ _ => rfl
      have b3 : ∀ t s, (Bpm p).truth (.str t) s = (.ok (!t.isEmpty), s) := fun _ _ => rfl
      have hb : (lower x.1 != lower k) = !isPrm k x := rfl
      simp only [bind_run, b1, b2, b3, hb]
      cases isPrm k x with
      | true => rfl
      | false => exact add_run p q acc x hs

theorem has_iff (p : Pa) (hs : Heads) (n k : T) : Has p hs n k ↔ truthV (match ix n hs with | some t => ((p.prm t true).find? (isPrm k)).elim V.none (·.2) | none => .none) = true := by
  unfold Has
  cases ix n hs with
  | none => exact ⟨fun ⟨_, _, h, _⟩ => (by cases h), fun h => (by cases h)⟩
  | some t =>
    dsimp only
    cases hq : (p.prm t true).find? (isPrm k) with
    | none => constructor
              · rintro ⟨t', x, h1, h2, h3⟩; injection h1 with h1; subst h1; rw [hq] at h2; cases h2
              · intro h; cases h
    | some y => constructor
                · rintro ⟨t', x, h1, h2, h3⟩; injection h1 with h1; subst h1; rw [hq] at h2; injection h2 with h2; subst h2; exact h3
                · intro h; exact ⟨t, y, rfl, hq, h⟩
/-- The rest of `paramText`, after the value and the text of the header are found -/
def tailP {U : Type} (W : World U V) (n : Nat) (a : SetA) (value ctype : V) : M U V V := do
  if (← asks W "_.get_param(_, header=_)" [self', .str a.param, .str a.header]) = false then
    if (← W.truth ctype) = false then W.call "_formatparam(_, _, _)" [.str a.param, value, .bool a.requote]
    else do TextLibs.Op.join W "; " (W.lst [ctype, ← W.call "_formatparam(_, _, _)" [.str a.param, value, .bool a.requote]])
  else
    overP W n (← W.call "_.get_params(header=_, unquote=_)" [self', .str a.header, .bool a.requote]) (W.s "") fun ctype (k, v) => do
      let l ← W.call "_.lower()" [k]
      let part ← if (← W.test "_ == _" [l, ← W.call "_.lower()" [.str a.param]]) = true then W.call "_formatparam(_, _, _)" [.str a.param, value, .bool a.requote] else W.call "_formatparam(_, _, _)" [k, v, .bool a.requote]
      addPart W ctype part
/-- What the text of the header is made of, in a world with the loop as a recursion -/
def setStep (p : Pa) (a : SetA) : V → V → M Heads V V := fun ctype x => do
  let (k, v) ← (Bpm p).pair x
  let l ← (Bpm p).call "_.lower()" [k]
  let part ← if (← (Bpm p).test "_ == _" [l, ← (Bpm p).call "_.lower()" [.str a.param]]) = true then (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote] else (Bpm p).call "_formatparam(_, _, _)" [k, v, .bool a.requote]
  addPart (Bpm p) ctype part
def textRun (p : Pa) (hs : Heads) (a : SetA) : M Heads V V := fun s =>
    if truthV (match ix a.header hs with | some t => ((p.prm t true).find? (isPrm a.param)).elim V.none (·.2) | none => .none) = true then
      listF (setStep p a) (match ix a.header hs with | some t => (p.prm t a.requote).map prV | none => []) (.str []) s
    else if before hs a.header = [] then (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote] s
    else (do TextLibs.Op.join (Bpm p) "; " ((Bpm p).lst [.str (before hs a.header), ← (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote]]) : M Heads V V) s
theorem ptext_sim (p : Pa) (hs : Heads) (a : SetA) : SimAt (paramText (gW (Bpm p)) ((match ix a.header hs with | some t => (p.prm t a.requote).length | none => 0) + 1) a.args) (textRun p hs a) hs := by
  intro c
  have v1 : ∀ s c, (gW (Bpm p)).test "isinstance(_, tuple)" [a.value] ⟨s, c⟩ = (.ok (match a.value with | .tup _ => true | _ => false), ⟨s, c⟩) := fun _ _ => by cases a.value <;> rfl
  have v2 : ∀ s c, (gW (Bpm p)).truth a.charset ⟨s, c⟩ = (.ok (truthV a.charset), ⟨s, c⟩) := fun _ _ => rfl
  have c1 : ∀ s c, isIn (gW (Bpm p)) (.str a.header) self' ⟨s, c⟩ = (.ok (ix a.header s).isSome, ⟨s, c⟩) := fun _ _ => rfl
  have c2 : ∀ s c, lowerIs (gW (Bpm p)) (.str a.header) ((gW (Bpm p)).s "content-type") ⟨s, c⟩ = (.ok (lower a.header == cs "content-type"), ⟨s, c⟩) := fun _ _ => rfl
  have c3 : ∀ s c, (gW (Bpm p)).call "_.get(_)" [self', .str a.header] ⟨s, c⟩ = (.ok (optV (ix a.header s)), ⟨s, c⟩) := fun _ _ => rfl
  let ct : V := if ix a.header hs = none ∧ lower a.header = cs "content-type" then .str (cs "text/plain") else optV (ix a.header hs)
  have e1 : andB (isIn (gW (Bpm p)) (.str a.header) self' >>= fun b => pure !b) (lowerIs (gW (Bpm p)) (.str a.header) ((gW (Bpm p)).s "content-type")) ⟨hs, c⟩ = (.ok (decide (ix a.header hs = none ∧ lower a.header = cs "content-type")), ⟨hs, c⟩) := by
    unfold andB
    rw [bind_run, bind_run, c1]; dsimp only
    cases ix a.header hs with
    | some t => simp [pure_run]
    | none =>
      simp only [pure_run, Option.isSome_none, Bool.not_false, ite_true]
      rw [c2]; congr 2
      by_cases h : lower a.header = cs "content-type" <;> simp [h]
  have hct : (ct = .str (before hs a.header) ∨ (ct = .none ∧ before hs a.header = [])) := by
    show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _ ∧ _
    unfold before
    cases ix a.header hs with
    | some t => left; rw [if_neg (by simp)]; rfl
    | none =>
      by_cases h : lower a.header = cs "content-type"
      · left; rw [if_pos ⟨rfl, h⟩, if_pos h]; rfl
      · right; rw [if_neg (by simp [h]), if_neg h]; exact ⟨rfl, rfl⟩
  have e2 : ∀ n, paramText (gW (Bpm p)) n a.args ⟨hs, c⟩ = tailP (gW (Bpm p)) n a a.val ct ⟨hs, c⟩ := by
    intro n
    have key : ∀ v, ((if decide (ix a.header hs = none ∧ lower a.header = cs "content-type") = true then tailP (gW (Bpm p)) n a v (.str (cs "text/plain")) else (gW (Bpm p)).call "_.get(_)" [self', .str a.header] >>= fun ctype => tailP (gW (Bpm p)) n a v ctype) : M (G Heads) V V) ⟨hs, c⟩ = tailP (gW (Bpm p)) n a v ct ⟨hs, c⟩ := by
      intro v
      show _ = tailP _ n a v (if _ then _ else _) _
      by_cases h : ix a.header hs = none ∧ lower a.header = cs "content-type"
      · rw [if_pos h, if_pos (by simpa using h)]
      · rw [if_neg h, if_neg (by simpa using h), bind_run, c3]
    unfold paramText SetA.args
    dsimp only [Option.getD_some]
    rw [bind_run, v1]
    unfold SetA.val
    cases a.value <;> dsimp only <;> first
      | (simp only [ite_true, bind_run, pure_run, e1]; exact key _)
      | (simp only [Bool.false_eq_true, ite_false, bind_run, v2]
         cases truthV a.charset <;> simp only [Bool.false_eq_true, ite_true, ite_false, bind_run, pure_run, e1] <;> exact key _)
  rw [e2]
  have g1 : asks (gW (Bpm p)) "_.get_param(_, header=_)" [self', .str a.param, .str a.header] ⟨hs, c⟩ = (.ok (truthV (match ix a.header hs with | some t => ((p.prm t true).find? (isPrm a.param)).elim V.none (·.2) | none => .none)), ⟨hs, c⟩) := rfl
  unfold tailP
  rw [bind_run, g1]; unfold textRun; dsimp only
  cases h : truthV (match ix a.header hs with | some t => ((p.prm t true).find? (isPrm a.param)).elim V.none (·.2) | none => .none) with
  | true =>
    rw [if_neg (by simp), if_pos rfl]
    cases ht : ix a.header hs with
    | none => rw [ht] at h; cases h
    | some t =>
      dsimp only
      rw [bind_run, show (gW (Bpm p)).call "_.get_params(header=_, unquote=_)" [self', .str a.header, .bool a.requote] ⟨hs, c⟩ = (.ok (match ix a.header hs with | some t => .lst ((p.prm t a.requote).map prV) | none => .none), ⟨hs, c⟩) from rfl, ht]; dsimp only
      refine sim_over (Bpm p) _ _ ((p.prm t a.requote).map prV) rfl (by simp) (V.str []) (body' := setStep p a) (fun b x _ => ?_) hs c
      refine Sim.bind (Sim.up _) fun y => ?_
      unfold addPart TextLibs.Op.join; sim
  | false =>
    rw [if_pos rfl, if_neg (by simp)]
    have tr : (gW (Bpm p)).truth ct ⟨hs, c⟩ = (.ok (!(before hs a.header).isEmpty), ⟨hs, c⟩) := by
      rcases hct with h | ⟨h, h2⟩
      · rw [h]; rfl
      · rw [h, h2]; rfl
    rw [bind_run, tr]; dsimp only
    by_cases hb : before hs a.header = []
    · rw [if_pos (by rw [hb]; rfl), if_pos hb]
      exact Sim.up ((Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote]) hs c
    · have hc2 : ct = .str (before hs a.header) := by rcases hct with h | ⟨_, h⟩; exact h; exact absurd h hb
      rw [if_neg (by cases hq : before hs a.header <;> simp [hq] at hb ⊢), if_neg hb, hc2]
      have : Sim (do TextLibs.Op.join (gW (Bpm p)) "; " ((gW (Bpm p)).lst [.str (before hs a.header), ← (gW (Bpm p)).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote]])) (do TextLibs.Op.join (Bpm p) "; " ((Bpm p).lst [.str (before hs a.header), ← (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote]])) := by unfold TextLibs.Op.join; sim
      exact this hs c
theorem setLaw_proven : SetLaw setF := by
  intro p hs a
  have sm : SimAt (setParam (gW (Bpm p)) ((match ix a.header hs with | some t => (p.prm t a.requote).length | none => 0) + 1) a.args) (textRun p hs a >>= fun new => do
      if (← (Bpm p).test "_ != _" [new, ← (Bpm p).call "_.get(_)" [self', .str a.header]]) = true then
        if (← (Bpm p).truth (.bool a.replace)) = true then do_ (Bpm p) "_.replace_header(_, _)" [self', .str a.header, new] else do delItem (Bpm p) self' (.str a.header); putItem (Bpm p) self' (.str a.header) new) hs := by
    refine SimAt.bind (ptext_sim p hs a) fun x a2 _ => Sim.at ?_ _
    refine Sim.bind (Sim.up _) fun _ => Sim.bind (Sim.up _) fun b => Sim.ite ?_ (Sim.pure _)
    refine Sim.bind (Sim.up ((Bpm p).truth (.bool a.replace))) fun b => ?_
    unfold delItem putItem do_; sim
  unfold setF
  rw [runG_at sm]; clear sm
  have hh := has_iff p hs a.header a.param
  have fin : ∀ new : T, Stored p a.header new a.replace hs ((do
      if (← (Bpm p).test "_ != _" [.str new, ← (Bpm p).call "_.get(_)" [self', .str a.header]]) = true then
        if (← (Bpm p).truth (.bool a.replace)) = true then do_ (Bpm p) "_.replace_header(_, _)" [self', .str a.header, .str new] else do delItem (Bpm p) self' (.str a.header); putItem (Bpm p) self' (.str a.header) (.str new) : M Heads V Unit) hs) := fun new => store_run p a.header new a.replace hs _ rfl
  constructor
  · intro h t ht
    rw [ht] at hh
    rw [bind_run, show textRun p hs a hs = listF (setStep p a) ((p.prm t a.requote).map prV) (.str []) hs from by unfold textRun; rw [ht, if_pos (hh.1 h)]]
    rw [loop_run p a.requote (setStep p a) (fun x => some (if isPrm a.param x = true then (a.param, a.val) else x)) hs (fun acc x => ?_)]
    · rw [show (p.prm t a.requote).filterMap (fun x => some (if isPrm a.param x = true then (a.param, a.val) else x)) = (p.prm t a.requote).map fun x => if isPrm a.param x = true then (a.param, a.val) else x from by rw [← List.filterMap_eq_map]; rfl]
      cases hq : fmtAll a.requote ((p.prm t a.requote).map fun x => if isPrm a.param x = true then (a.param, a.val) else x) with
      | error e => rfl
      | ok l => dsimp only; rw [plus_all, if_pos rfl]; exact fin (together l)
    · show (do
        let l ← (Bpm p).call "_.lower()" [.str x.1]
        let part ← if (← (Bpm p).test "_ == _" [l, ← (Bpm p).call "_.lower()" [.str a.param]]) = true then (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote] else (Bpm p).call "_formatparam(_, _, _)" [.str x.1, x.2, .bool a.requote]
        addPart (Bpm p) (.str acc) part : M Heads V V) hs = _
      have b1 : ∀ t s, (Bpm p).call "_.lower()" [.str t] s = (.ok (.str (lower t)), s) := fun _ _ => rfl
      have b2 : ∀ a b s, (Bpm p).test "_ == _" [.str a, .str b] s = (.ok (a == b), s) := fun _ _ _ => rfl
      have b5 : ∀ (y : Prm), (Bpm p).call "_formatparam(_, _, _)" [.str y.1, y.2, .bool a.requote] hs = ((Mg.fmtF y.1 (some y.2) (some a.requote)).map fun v => .str (Gn.ofV v), hs) := fun _ => rfl
      have b6 : ∀ t, addPart (Bpm p) (.str acc) (.str t) hs = (.ok (.str (plus acc t)), hs) := fun t => by
        unfold addPart plus; cases acc <;> rfl
      have hb : (lower x.1 == lower a.param) = isPrm a.param x := rfl
      simp only [bind_run, b1, b2, hb]
      cases isPrm a.param x with
      | true =>
        simp only [ite_true]
        rw [bind_run, show (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote] hs = _ from b5 (a.param, a.val)]
        cases Mg.fmtF a.param (some a.val) (some a.requote) with
        | error e => rfl
        | ok v => exact b6 _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [bind_run, b5 x]
        cases Mg.fmtF x.1 (some x.2) (some a.requote) with
        | error e => rfl
        | ok v => exact b6 _
  · intro h
    rw [bind_run]
    unfold textRun
    rw [if_neg (fun h' => h (hh.2 h'))]
    have b5 : (Bpm p).call "_formatparam(_, _, _)" [.str a.param, a.val, .bool a.requote] hs = ((Mg.fmtF a.param (some a.val) (some a.requote)).map fun v => .str (Gn.ofV v), hs) := rfl
    by_cases hb : before hs a.header = []
    · rw [if_pos hb, b5]
      cases Mg.fmtF a.param (some a.val) (some a.requote) with
      | error e => rfl
      | ok v => dsimp only; rw [if_pos hb]; exact fin _
    · rw [if_neg hb, bind_run, b5]
      cases Mg.fmtF a.param (some a.val) (some a.requote) with
      | error e => rfl
      | ok v => dsimp only; rw [if_neg hb]; exact fin _

/-! ### set_boundary -/

def boundF (p : Pa) (hs : Heads) (b : T) : Except V Unit × Heads := runG (setBoundary (gW (Bpm p)) (hs.length + (match ix (cs "content-type") hs with | some t => (p.kept t).length | none => 0) + 1) (self', .str b)) hs
/-- The parameters with the boundary in quotes: in each place that has one, or else at the end -/
def bounded (b : T) (l : List Prm) : List Prm :=
  let new : Prm := (cs "boundary", .str (cs "\"" ++ b ++ cs "\""))
  l.map (fun x => if lower x.1 = cs "boundary" then new else x) ++ if l.any (fun x => lower x.1 == cs "boundary") = true then [] else [new]
/-- A parameter as a text: the name alone if the value is empty; a tuple is written as `str` gives it. -/
def written (rep : V → T) (x : Prm) : T := match x.2 with | .str [] => x.1 | v => x.1 ++ cs "=" ++ showV rep v
/-- Each header of the name has the new text in its place; the others are as they were. -/
def BoundLaw (f : Pa → Heads → T → Except V Unit × Heads) : Prop := ∀ p hs b,
  (∀ t, ∀ x ∈ p.kept t, (∃ u, x.2 = .str u) ∨ ∃ l, x.2 = .tup l) →
  (∀ h, lower h = cs "content-type" → p.refuse h = none) →
  (ix (cs "content-type") hs = none → f p hs b = (.error (.exc "errors.HeaderParseError" [.str (cs "No Content-Type header found")]), hs)) ∧
  ∀ t, ix (cs "content-type") hs = some t → f p hs b = (.ok (), hs.map fun h => if lower h.1 = cs "content-type" then (h.1, joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep))) else h)
theorem shown_run (p : Pa) (s : Heads) : ∀ (l : List Prm) (acc : List V), (∀ x ∈ l, (∃ u, x.2 = .str u) ∨ ∃ l, x.2 = .tup l) →
    eachX (fun l (x : V × V) => do if (← (Bpm p).test "_ == _" [x.2, (Bpm p).s ""]) = true then return l ++ [x.1] else return l ++ [← TextLibs.Op.fmt (Bpm p) "%s=%s" ((Bpm p).tup [x.1, x.2])]) (l.map fun x => (V.str x.1, x.2)) acc s = (.ok (acc ++ (l.map (written p.rep)).map .str), s)
  | [], acc, _ => by simp [eachX, pure_run]
  | x :: l, acc, h => by
    have h1 : (do if (← (Bpm p).test "_ == _" [x.2, (Bpm p).s ""]) = true then return acc ++ [V.str x.1] else return acc ++ [← TextLibs.Op.fmt (Bpm p) "%s=%s" ((Bpm p).tup [.str x.1, x.2])] : M Heads V (List V)) s = (.ok (acc ++ [.str (written p.rep x)]), s) := by
      unfold written
      rcases h x (by simp) with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [hu]
      · cases u with
        | nil => rfl
        | cons c u => rfl
      · rfl
    rw [List.map_cons, eachX, bind_run]
    dsimp only
    rw [h1]
    refine (shown_run p s l _ fun y hy => h y (by simp [hy])).trans ?_
    simp
def newB (b : T) : Prm := (cs "boundary", .str (cs "\"" ++ b ++ cs "\""))
theorem with_run (p : Pa) (b : T) (s : Heads) : ∀ (l : List Prm) (acc : List (V × V)) (f : Bool),
    listF (fun (a : List (V × V) × Bool) x => do
      let (k, v) ← (Bpm p).pair x
      if (← lowerIs (Bpm p) k ((Bpm p).s "boundary")) = true then return (a.1 ++ [← boundaryPair (Bpm p) (.str b)], true) else return (a.1 ++ [(k, v)], a.2)) (l.map prV) (acc, f) s =
      (.ok (acc ++ (l.map fun x => if lower x.1 = cs "boundary" then newB b else x).map (fun x => (V.str x.1, x.2)), f || l.any fun x => lower x.1 == cs "boundary"), s)
  | [], acc, f => by simp [listF_nil, pure_run]
  | x :: l, acc, f => by
    rw [List.map_cons, listF_cons, bind_run, show (Bpm p).pair (prV x) s = (.ok (.str x.1, x.2), s) from rfl]
    dsimp only
    rw [bind_run, show lowerIs (Bpm p) (.str x.1) ((Bpm p).s "boundary") s = (.ok (lower x.1 == cs "boundary"), s) from rfl]
    dsimp only
    by_cases h : lower x.1 = cs "boundary"
    · rw [if_pos (by simpa using h), bind_run, show boundaryPair (Bpm p) (.str b) s = (.ok (.str (newB b).1, (newB b).2), s) from rfl]
      dsimp only [pure_run]
      rw [with_run p b s l]; simp [h]
    · rw [if_neg (by simpa using h)]
      dsimp only [pure_run]
      have hb : (lower x.1 == cs "boundary") = false := by simpa using h
      rw [with_run p b s l]; simp [h, hb]
def boundStep (p : Pa) (b : T) : List (V × V) × Bool → V → M Heads V (List (V × V) × Bool) := fun a x => do
  let (k, v) ← (Bpm p).pair x
  if (← lowerIs (Bpm p) k ((Bpm p).s "boundary")) = true then return (a.1 ++ [← boundaryPair (Bpm p) (.str b)], true) else return (a.1 ++ [(k, v)], a.2)
def headStep (p : Pa) (new : List (V × V)) : List V → V → M Heads V (List V) := fun l x => do
  let (h, v) ← (Bpm p).pair x
  if (← lowerIs (Bpm p) h ((Bpm p).s "content-type")) = true then
    let val ← paramsText (Bpm p) new
    return l ++ [← byPolicy (Bpm p) "_.header_store_parse(_, _)" self' h val]
  else return l ++ [(Bpm p).tup [h, v]]
theorem boundLaw_proven : BoundLaw boundF := by
  intro p hs b hk href
  have a1 : ∀ s c, (gW (Bpm p)).call "object()" [] ⟨s, c⟩ = (.ok (.name "missing"), ⟨s, c⟩) := fun _ _ => rfl
  have a2 : ∀ s c, (gW (Bpm p)).call "_._get_params_preserve(_, _)" [self', .name "missing", (gW (Bpm p)).s "content-type"] ⟨s, c⟩ = (.ok (match ix (cs "content-type") s with | some t => .lst ((p.kept t).map prV) | none => .name "missing"), ⟨s, c⟩) := fun _ _ => rfl
  constructor
  · intro h
    unfold boundF runG setBoundary; dsimp only
    rw [bind_run, a1]; dsimp only
    rw [bind_run, a2, h]; rfl
  · intro t ht
    have sm : SimAt (setBoundary (gW (Bpm p)) (hs.length + (p.kept t).length + 1) (self', .str b)) (do
        let new ← (listF (boundStep p b) ((p.kept t).map prV) ([], false) >>= fun x => if x.2 = true then pure x.1 else do return x.1 ++ [← boundaryPair (Bpm p) (.str b)])
        let hs' ← listF (headStep p new) (hs.map hdV) []
        (Bpm p).setattr "_headers" self' (.lst hs')) hs := by
      intro c; unfold setBoundary; dsimp only
      rw [bind_run, a1]; dsimp only
      rw [bind_run, a2, ht]; dsimp only
      rw [if_neg (show ¬(gW (Bpm p)).same (.lst ((p.kept t).map prV)) (.name "missing") = true from by show ¬false = true; simp)]
      unfold withBoundary
      have s1 := sim_overP (Bpm p) (hs.length + (p.kept t).length + 1) (.lst ((p.kept t).map prV)) _ rfl (by simp; omega) (([], false) : List (V × V) × Bool)
        (body := fun (l, found) (k, v) => do
          if (← lowerIs (gW (Bpm p)) k ((gW (Bpm p)).s "boundary")) = true then return (l ++ [← boundaryPair (gW (Bpm p)) (.str b)], true) else return (l ++ [(k, v)], found))
        (body' := fun (l, found) (k, v) => do
          if (← lowerIs (Bpm p) k ((Bpm p).s "boundary")) = true then return (l ++ [← boundaryPair (Bpm p) (.str b)], true) else return (l ++ [(k, v)], found))
        (fun _ _ => by unfold lowerIs boundaryPair TextLibs.Op.fmt; dsimp only; sim)
      have s2 : ∀ new, SimAt (do
          let hs' ← overP (gW (Bpm p)) (hs.length + (p.kept t).length + 1) (← (gW (Bpm p)).attr "_headers" self') [] fun l (h, v) => do
            if (← lowerIs (gW (Bpm p)) h ((gW (Bpm p)).s "content-type")) = true then
              let val ← paramsText (gW (Bpm p)) new
              return l ++ [← byPolicy (gW (Bpm p)) "_.header_store_parse(_, _)" self' h val]
            else return l ++ [(gW (Bpm p)).tup [h, v]]
          (gW (Bpm p)).setattr "_headers" self' ((gW (Bpm p)).lst hs')) (do
          let hs' ← listF (headStep p new) (hs.map hdV) []
          (Bpm p).setattr "_headers" self' (.lst hs')) hs := by
        intro new c
        rw [bind_run, show (gW (Bpm p)).attr "_headers" self' ⟨hs, c⟩ = (.ok (.lst (hs.map hdV)), ⟨hs, c⟩) from rfl]; dsimp only
        refine Sim.bind (sim_over (Bpm p) _ _ (hs.map hdV) rfl (by simp; omega) [] fun b x _ => ?_) (fun x => Sim.up _) hs c
        refine Sim.bind (Sim.up _) fun y => ?_
        unfold paramsText byPolicy lowerIs TextLibs.Op.fmt TextLibs.Op.join
        repeat' (first | exact Sim.up _ | exact Sim.pure _ | (apply Sim.ite) | (refine Sim.eachX _ _ fun _ _ _ => ?_) | (refine Sim.bind ?_ ?_) | (intro x; dsimp only) | intro _)
      have w1 := with_run p b hs (p.kept t) [] false
      refine SimAt.bind (SimAt.bind (Sim.at s1 hs) fun x a2 hx => (?_ : SimAt _ (if x.2 = true then pure x.1 else do return x.1 ++ [← boundaryPair (Bpm p) (.str b)]) _)) (fun new a2 hx => ?_) c
      · obtain ⟨l, f⟩ := x
        refine Sim.at ?_ _
        unfold boundaryPair TextLibs.Op.fmt; sim
      · have : a2 = hs := by
          rw [bind_run] at hx
          have w1' : listF (fun b' x => do
            let q ← (Bpm p).pair x
            (fun (l, found) (k, v) => do
              if (← lowerIs (Bpm p) k ((Bpm p).s "boundary")) = true then return (l ++ [← boundaryPair (Bpm p) (.str b)], true) else return (l ++ [(k, v)], found) : List (V × V) × Bool → V × V → M Heads V (List (V × V) × Bool)) b' q) ((p.kept t).map prV) ([], false) hs = _ := w1
          rw [w1'] at hx; dsimp only at hx
          split at hx <;> injection hx with h1 h2 <;> exact h2.symm
        subst this
        exact s2 new
    have w1 := with_run p b hs (p.kept t) [] false
    have hB : ((listF (boundStep p b) ((p.kept t).map prV) ([], false) >>= fun x => if x.2 = true then pure x.1 else do return x.1 ++ [← boundaryPair (Bpm p) (.str b)]) : M Heads V (List (V × V))) hs = (.ok ((bounded b (p.kept t)).map fun x => (V.str x.1, x.2)), hs) := by
      rw [bind_run, show listF (boundStep p b) ((p.kept t).map prV) ([], false) hs = _ from w1]
      dsimp only
      unfold bounded
      cases h : (p.kept t).any fun x => lower x.1 == cs "boundary" with
      | true => simp [newB, pure_run]
      | false =>
        simp only [Bool.false_or, Bool.false_eq_true, ite_false, List.nil_append]
        rw [bind_run, show boundaryPair (Bpm p) (.str b) hs = (.ok (.str (newB b).1, (newB b).2), hs) from rfl]
        simp [newB, pure_run]
    have hk' : ∀ x ∈ bounded b (p.kept t), (∃ u, x.2 = .str u) ∨ ∃ l, x.2 = .tup l := by
      intro x hx
      unfold bounded at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        split
        · exact .inl ⟨_, rfl⟩
        · exact hk t y hy
      · split at hx
        · cases hx
        · rw [List.mem_singleton.1 hx]; exact .inl ⟨_, rfl⟩
    have hL := list_app (headStep p ((bounded b (p.kept t)).map fun x => (V.str x.1, x.2))) hdV (fun h => hdV (if lower h.1 = cs "content-type" then (h.1, joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep))) else h)) hs (fun acc h => by
      unfold headStep
      rw [bind_run, show (Bpm p).pair (hdV h) hs = (.ok (.str h.1, .str h.2), hs) from rfl]; dsimp only
      rw [bind_run, show lowerIs (Bpm p) (.str h.1) ((Bpm p).s "content-type") hs = (.ok (lower h.1 == cs "content-type"), hs) from rfl]; dsimp only
      by_cases hc : lower h.1 = cs "content-type"
      · rw [if_pos (by simpa using hc), if_pos hc]
        have hp : paramsText (Bpm p) ((bounded b (p.kept t)).map fun x => (V.str x.1, x.2)) hs = (.ok (.str (joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep)))), hs) := by
          unfold paramsText
          rw [bind_run, show eachX _ _ _ hs = _ from shown_run p hs (bounded b (p.kept t)) [] hk']; dsimp only
          rw [List.nil_append]
          show ((.ok (.str (joinT (cs "; ") (pStrs (((bounded b (p.kept t)).map (written p.rep)).map .str)))), hs) : Except V V × Heads) = _
          have : ∀ l : List T, pStrs (l.map .str) = l := by
            intro l; induction l with
            | nil => rfl
            | cons a l ih => unfold pStrs at ih ⊢; rw [List.map_cons, List.filterMap_cons, ih]
          rw [this]
        rw [bind_run, hp]; dsimp only
        rw [bind_run, show byPolicy (Bpm p) "_.header_store_parse(_, _)" self' (.str h.1) (.str (joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep)))) hs = (.ok (hdV (h.1, joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep)))), hs) from by unfold byPolicy; show (match p.refuse h.1 with | none => pure _ | some e => raise e : M Heads V V) hs = _; rw [href _ hc]; rfl]; rfl
      · rw [if_neg (by simpa using hc), if_neg hc]; rfl) hs []
    unfold boundF; rw [ht]; dsimp only
    rw [runG_at sm, bind_run, hB]; dsimp only
    rw [bind_run, hL]; dsimp only
    show ((.ok (), (([] ++ hs.map fun h => hdV _).filterMap _)) : Except V Unit × Heads) = _
    congr 1
    rw [List.nil_append, show (hs.map fun h => hdV (if lower h.1 = cs "content-type" then (h.1, joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep))) else h)) = (hs.map fun h => if lower h.1 = cs "content-type" then (h.1, joinT (cs "; ") ((bounded b (p.kept t)).map (written p.rep))) else h).map hdV by rw [List.map_map]; rfl]
    exact ofHd _
end PyLean.CoreLibs.ValMod.Pm
