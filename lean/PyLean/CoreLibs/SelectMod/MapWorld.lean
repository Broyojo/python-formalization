import PyLean.CoreLibs.SelectMod.Polls
import PyLean.CoreLibs.SelectMod.Tape0
import PyLean.CoreLibs.EmailMod.LawWorld
import PyLean.CoreLibs.SubprocMod.WaitWorld

/-!
The world for the laws of a selector over `poll`, `epoll` or `devpoll`: the dict `_fd_to_key`, the lower selector, which has a number for each descriptor, and file objects. The methods that call each other run their mirrored bodies.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod (tie arg)
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

/-- What a program registers: a number, or an object with a `fileno()` -/
inductive File where
  | num (i : Int)
  | obj (n : Nat)
  deriving DecidableEq
def File.val : File → Val | .num i => .int i | .obj n => .clo "file" [.int n]
structure Key where
  file : File
  fd : Int
  ev : Int
  data : Val
def Key.val (k : Key) : Val := .clo "SelectorKey" [k.file.val, .int k.fd, .int k.ev, k.data]
def fileOf : Val → Option File | .int i => some (.num i) | .clo _ [.int i] => some (.obj i.toNat) | _ => none
def keyOfVal : Val → Option Key
  | .clo _ [f, .int i, .int e, d] => (fileOf f).map fun f => ⟨f, i, e, d⟩
  | _ => none
theorem fileOf_val (f : File) : fileOf f.val = some f := by cases f <;> rfl
theorem keyOf_val (k : Key) : keyOfVal k.val = some k := by simp [keyOfVal, Key.val, fileOf_val]
/-- A dict in its order -/
abbrev Dict := List (Int × Key)
def Dict.get (d : Dict) (i : Int) : Option Key := (d.find? fun p => p.1 == i).map (·.2)
def Dict.put (d : Dict) (i : Int) (k : Key) : Dict := if (d.get i).isSome = true then d.map fun p => if p.1 = i then (i, k) else p else d ++ [(i, k)]
def Dict.del (d : Dict) (i : Int) : Dict := d.filter fun p => p.1 != i
/-- `low`: the number that the lower selector has for a descriptor -/
structure Sel where
  keys : Dict
  low : Int → Option Int
def setLow (l : Int → Option Int) (i : Int) (v : Option Int) : Int → Option Int := fun j => if j = i then v else l j
/-- The outside of one call. `fd n` is what `fileno()` of the object n gives, or none if it raises a ValueError, as that of a closed file. `fail`: the class of the exception that a call of the lower selector raises; the descriptor is not in it then. `ne`: `a != b` for the data -/
structure Env where
  fd : Nat → Option Int
  fail : Option String
  ne : Val → Val → Except Val Bool
/-- For `SelectSelector`, `low` is the two sets: bit 1 for a member of `_readers`, bit 2 for one of `_writers`, none for a number that is in neither -/
def setBit (w : String) : Int := if w = "_readers" then 1 else 2
def noZero (i : Int) : Option Int := if i = 0 then none else some i
def lowCall (E : Env) (i : Int) (s : Sel) (v : Option Int) (must : Option String) : Except Val Val × Sel :=
  match E.fail with
  | some c => (.error (.exc c []), { s with low := setLow s.low i none })
  | none => match must with
    | some c => if (s.low i).isNone = true then (.error (.exc c []), s) else (.ok .none, { s with low := setLow s.low i v })
    | none => (.ok .none, { s with low := setLow s.low i v })
def Env.call (E : Env) (n : String) (a : List Val) (s : Sel) : Except Val Val × Sel := match n, a with
  | "_.fileno()", [.clo _ [.int i]] => match E.fd i.toNat with | some i => (.ok (.int i), s) | none => (.error (.exc "ValueError" []), s)
  | "int(_)", [x] => (.ok x, s)
  | "_.values()", _ => (.ok (.clo "values" []), s)
  | "_[_]", [_, .int i] => match s.keys.get i with | some k => (.ok k.val, s) | none => (.error (.exc "KeyError" []), s)
  | "_.pop(_)", [_, .int i] => match s.keys.get i with | some k => (.ok k.val, { s with keys := s.keys.del i }) | none => (.error (.exc "KeyError" []), s)
  | "_[_] = _", [_, .int i, x] => (.ok .none, { s with keys := match keyOfVal x with | some k => s.keys.put i k | none => [] })
  | "SelectorKey(_, _, _, _)", [a, b, c, d] => (.ok (.clo "SelectorKey" [a, b, c, d]), s)
  | "_._replace(events=_, data=_)", [.clo _ [a, b, _, _], c, d] => (.ok (.clo "SelectorKey" [a, b, c, d]), s)
  | "_ & _", [.int a, .int b] => (.ok (.int (andI a b)), s)
  | "_ | _", [.int a, .int b] => (.ok (.int (orI a b)), s)
  | "_.register(_, _)", [_, .int i, .int m] => lowCall E i s (some m) none
  | "_.modify(_, _)", [_, .int i, .int m] => lowCall E i s (some m) (some "OSError")
  | "_.unregister(_)", [_, .int i] => lowCall E i s none (some "KeyError")
  | "_._replace(data=_)", [.clo _ [a, b, c, _], d] => (.ok (.clo "SelectorKey" [a, b, c, d]), s)
  | "_.add(_)", [.obj w, .int i] => (.ok .none, { s with low := setLow s.low i (some (orI ((s.low i).getD 0) (setBit w))) })
  | "_.discard(_)", [.obj w, .int i] => (.ok .none, { s with low := setLow s.low i (noZero (andI ((s.low i).getD 0) (3 - setBit w))) })
  | _, _ => (.error (.exc "TypeError" []), s)
def Env.out (E : Env) : Out' Sel where
  attr n o s := match n, o with
    | "_EVENT_READ", _ => .int 1
    | "_EVENT_WRITE", _ => .int 4
    | "fileobj", .clo _ [a, _, _, _] => a
    | "fd", .clo _ [_, b, _, _] => b
    | "events", .clo _ [_, _, c, _] => c
    | "data", .clo _ [_, _, _, d] => d
    | n, _ => .obj n
  setattr _ _ _ s := s
  call := E.call
  num _ _ _ := 0
  test n a s := match n, a with
    | "isinstance(_, int)", [.int _] => true
    | "_ < _", [.int a, .int b] => decide (a < b)
    | "_ in _", [.int i, _] => (s.keys.get i).isSome
    | _, _ => false
  same a b := decide ((fileOf a).isSome ∧ fileOf a = fileOf b)
  isExc c x := match x with | .exc d _ => c == d | _ => false
  view x s := match x with | .clo "values" _ => some (s.keys.map (·.2.val)) | _ => none
def neT (E : Env) (a b : Val) : Except Val Bool := match a, b with | .int a, .int b => .ok (a != b) | a, b => E.ne a b
def Env.W0 (E : Env) : World (Store Sel) Val := { E.out.W with test := fun n a u => if n = "_ != _" then (neT E (arg a 0) (arg a 1), u) else E.out.W.test n a u }
def self : Val := .obj "self"
variable (E : Env) (n : Nat)
def Env.WA : World (Store Sel) Val := tie E.W0 "_fileobj_to_fd(_)" fun a => fileobjToFd E.W0 (arg a 0)
def Env.WB : World (Store Sel) Val := tie E.W0 "_._fileobj_lookup(_)" fun a => implLookup E.WA n (arg a 0, arg a 1)
def Env.WC : World (Store Sel) Val := tie (tie (E.WB n) "super().register(_, _, _)" fun a => implRegister (E.WB n) (arg a 0, arg a 1, arg a 2, some (arg a 3))) "super().unregister(_)" fun a => implUnregister (E.WB n) (arg a 0, arg a 1)

/-! ### What the bodies compute, on the dict and the lower selector -/

def notNeg (i : Int) : Option Int := if i < 0 then none else some i
def File.fdOf (f : File) : Option Int := match f with | .num i => notNeg i | .obj m => (E.fd m).bind notNeg
/-- The number that a file object gives now, or else the one that it was registered with -/
def find (d : Dict) (f : File) : Option Int := match f.fdOf E with
  | some i => some i
  | none => (d.find? fun p => decide (p.2.file = f)).map (·.2.fd)
def bitOr0 (ev bit v : Int) : Int := if andI ev bit = 0 then 0 else v
/-- The number of the lower selector for some events: 1 for reading and 4 for writing -/
def lowOf (ev : Int) : Int := orI (bitOr0 ev 1 1) (bitOr0 ev 2 4)
def badEv (ev : Int) : Bool := ev == 0 || andI ev (-4) != 0
/-- The class of an exception, or the value -/
def cls : Except Val Val → Except String Val
  | .ok v => .ok v
  | .error (.exc c _) => .error c
  | .error _ => .error ""

theorem isExc_W (c d : String) (l : List Val) : E.out.isExc c (.exc d l) = (c == d) := rfl
/-! ### The steps, one by one -/
section
variable {E} (d : Dict) (l : Int → Option Int) (b : List (List Val)) (u : Store Sel)
variable (W : World (Store Sel) Val) (m : String) (f : List Val → M (Store Sel) Val Val)
theorem t_call {c : String} {a : List Val} (h : c ≠ m) : (tie W m f).call c a = W.call c a := by show (if c = m then f a else W.call c a) = _; rw [ite_eq_right h]
theorem t_same {a : List Val} : (tie W m f).call m a = f a := by show (if m = m then f a else W.call m a) = _; rw [ite_eq_left rfl]
theorem t_attr : (tie W m f).attr = W.attr := rfl
theorem t_set : (tie W m f).setattr = W.setattr := rfl
theorem t_test : (tie W m f).test = W.test := rfl
theorem t_truth : (tie W m f).truth = W.truth := rfl
theorem t_repr : (tie W m f).repr = W.repr := rfl
theorem t_text : (tie W m f).text = W.text := rfl
theorem t_exc : (tie W m f).exc = W.exc := rfl
theorem t_isExc : (tie W m f).isExc = W.isExc := rfl
theorem t_none : (tie W m f).none = W.none := rfl
theorem t_isNone : (tie W m f).isNone = W.isNone := rfl
theorem t_int : (tie W m f).int = W.int := rfl
theorem t_str : (tie W m f).str = W.str := rfl
theorem t_same' : (tie W m f).same = W.same := rfl
theorem t_next : (tie W m f).next = W.next := rfl
theorem t_pair : (tie W m f).pair = W.pair := rfl
theorem t_lst : (tie W m f).lst = W.lst := rfl
theorem t_tup : (tie W m f).tup = W.tup := rfl
theorem t_glob : (tie W m f).glob = W.glob := rfl
theorem w_none : E.W0.none = .none := rfl
theorem w_int (i : Int) : E.W0.int i = .int i := rfl
theorem w_str (i : T) : E.W0.str i = .str i := rfl
theorem w_exc (c : String) (l : List Val) : E.W0.exc c l = .exc c l := rfl
theorem w_isExc (c e : String) (l : List Val) : E.W0.isExc c (.exc e l) = (c == e) := rfl
theorem w_truth (v : Val) : E.W0.truth v u = (.ok v.truth, u) := rfl
theorem w_repr (v : Val) : E.W0.repr v u = (.ok [], u) := rfl
theorem w_text (i : Int) : E.W0.text (.int i) u = (.ok [], u) := rfl
theorem w_set (c : String) (o v : Val) : E.W0.setattr c o v u = (.ok (), u) := rfl
theorem w_isInt (i : Int) : E.W0.test "isinstance(_, int)" [.int i] u = (.ok true, u) := rfl
theorem w_noInt (i : Int) : E.W0.test "isinstance(_, int)" [.clo "file" [.int i]] u = (.ok false, u) := rfl
theorem w_lt (i j : Int) : E.W0.test "_ < _" [.int i, .int j] u = (.ok (decide (i < j)), u) := rfl
theorem w_in (i : Int) (o : Val) : E.W0.test "_ in _" [.int i, o] ⟨⟨d, l⟩, b⟩ = (.ok (d.get i).isSome, ⟨⟨d, l⟩, b⟩) := rfl
theorem w_ne (i j : Val) : E.W0.test "_ != _" [i, j] u = (neT E i j, u) := rfl
theorem w_keys : E.W0.attr "_fd_to_key" self u = (.ok (.obj "_fd_to_key"), u) := rfl
theorem w_low : E.W0.attr "_selector" self u = (.ok (.obj "_selector"), u) := rfl
theorem w_read : E.W0.attr "_EVENT_READ" self u = (.ok (.int 1), u) := rfl
theorem w_write : E.W0.attr "_EVENT_WRITE" self u = (.ok (.int 4), u) := rfl
theorem w_file (k : Key) : E.W0.attr "fileobj" k.val u = (.ok k.file.val, u) := rfl
theorem w_fd (k : Key) : E.W0.attr "fd" k.val u = (.ok (.int k.fd), u) := rfl
theorem w_events (k : Key) : E.W0.attr "events" k.val u = (.ok (.int k.ev), u) := rfl
theorem w_data (k : Key) : E.W0.attr "data" k.val u = (.ok k.data, u) := rfl
theorem w_same (f g : File) : E.W0.same f.val g.val = decide (f = g) := by show decide ((fileOf f.val).isSome ∧ fileOf f.val = fileOf g.val) = _; simp [fileOf_val]
theorem w_fileno (m : Nat) : E.W0.call "_.fileno()" [.clo "file" [.int m]] u = (match E.fd m with | some i => .ok (.int i) | none => .error (.exc "ValueError" []), u) := by
  have h : E.W0.call "_.fileno()" [.clo "file" [.int m]] u = (let r : Except Val Val × Sel := match E.fd (m : Int).toNat with | some i => (.ok (.int i), u.s) | none => (.error (.exc "ValueError" []), u.s); (r.1, ⟨r.2, u.its⟩)) := rfl
  rw [h]; rw [Int.toNat_natCast]; rcases E.fd m <;> rfl
theorem w_toInt (v : Val) : E.W0.call "int(_)" [v] u = (.ok v, u) := rfl
theorem w_values (o : Val) : E.W0.call "_.values()" [o] u = (.ok (.clo "values" []), u) := rfl
theorem w_iter : E.W0.call "iter(_)" [.clo "values" []] ⟨⟨d, l⟩, b⟩ = (.ok (.iter b.length), ⟨⟨d, l⟩, b ++ [d.map (·.2.val)]⟩) := rfl
theorem w_item (o : Val) (i : Int) : E.W0.call "_[_]" [o, .int i] ⟨⟨d, l⟩, b⟩ = (match d.get i with | some k => .ok k.val | none => .error (.exc "KeyError" []), ⟨⟨d, l⟩, b⟩) := by
  have h : E.W0.call "_[_]" [o, .int i] ⟨⟨d, l⟩, b⟩ = (let r : Except Val Val × Sel := match d.get i with | some k => (.ok k.val, ⟨d, l⟩) | none => (.error (.exc "KeyError" []), ⟨d, l⟩); (r.1, ⟨r.2, b⟩)) := rfl
  rw [h]; rcases d.get i <;> rfl
theorem w_pop (o : Val) (i : Int) : E.W0.call "_.pop(_)" [o, .int i] ⟨⟨d, l⟩, b⟩ = (match d.get i with | some k => .ok k.val | none => .error (.exc "KeyError" []), ⟨⟨if (d.get i).isSome = true then d.del i else d, l⟩, b⟩) := by
  have h : E.W0.call "_.pop(_)" [o, .int i] ⟨⟨d, l⟩, b⟩ = (let r : Except Val Val × Sel := match d.get i with | some k => (.ok k.val, ⟨d.del i, l⟩) | none => (.error (.exc "KeyError" []), ⟨d, l⟩); (r.1, ⟨r.2, b⟩)) := rfl
  rw [h]; rcases d.get i <;> rfl
theorem w_put (o : Val) (i : Int) (k : Key) : E.W0.call "_[_] = _" [o, .int i, k.val] ⟨⟨d, l⟩, b⟩ = (.ok .none, ⟨⟨d.put i k, l⟩, b⟩) := by
  have h : E.W0.call "_[_] = _" [o, .int i, k.val] ⟨⟨d, l⟩, b⟩ = (let r : Except Val Val × Sel := (.ok .none, ⟨match keyOfVal k.val with | some k => d.put i k | none => [], l⟩); (r.1, ⟨r.2, b⟩)) := rfl
  rw [h]; rw [keyOf_val]
theorem w_new (f : File) (i e : Int) (x : Val) : E.W0.call "SelectorKey(_, _, _, _)" [f.val, .int i, .int e, x] u = (.ok (Key.val ⟨f, i, e, x⟩), u) := rfl
theorem w_replace (k : Key) (e : Int) (x : Val) : E.W0.call "_._replace(events=_, data=_)" [k.val, .int e, x] u = (.ok (Key.val { k with ev := e, data := x }), u) := rfl
theorem w_replaceData (k : Key) (x : Val) : E.W0.call "_._replace(data=_)" [k.val, x] u = (.ok (Key.val { k with data := x }), u) := rfl
theorem w_add (w : String) (i : Int) : E.W0.call "_.add(_)" [.obj w, .int i] ⟨⟨d, l⟩, b⟩ = (.ok .none, ⟨⟨d, setLow l i (some (orI ((l i).getD 0) (setBit w)))⟩, b⟩) := rfl
theorem w_discard (w : String) (i : Int) : E.W0.call "_.discard(_)" [.obj w, .int i] ⟨⟨d, l⟩, b⟩ = (.ok .none, ⟨⟨d, setLow l i (noZero (andI ((l i).getD 0) (3 - setBit w)))⟩, b⟩) := rfl
theorem w_readers : E.W0.attr "_readers" self u = (.ok (.obj "_readers"), u) := rfl
theorem w_writers : E.W0.attr "_writers" self u = (.ok (.obj "_writers"), u) := rfl
theorem w_and (i j : Int) : E.W0.call "_ & _" [.int i, .int j] u = (.ok (.int (andI i j)), u) := rfl
theorem w_or (i j : Int) : E.W0.call "_ | _" [.int i, .int j] u = (.ok (.int (orI i j)), u) := rfl
theorem w_lreg (o : Val) (i m : Int) : E.W0.call "_.register(_, _)" [o, .int i, .int m] u = ((lowCall E i u.s (some m) none).1, { u with s := (lowCall E i u.s (some m) none).2 }) := rfl
theorem w_lmod (o : Val) (i m : Int) : E.W0.call "_.modify(_, _)" [o, .int i, .int m] u = ((lowCall E i u.s (some m) (some "OSError")).1, { u with s := (lowCall E i u.s (some m) (some "OSError")).2 }) := rfl
theorem w_lunreg (o : Val) (i : Int) : E.W0.call "_.unregister(_)" [o, .int i] u = ((lowCall E i u.s none (some "KeyError")).1, { u with s := (lowCall E i u.s none (some "KeyError")).2 }) := rfl
end
/-- Runs a body as far as the values are known. -/
macro "run" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [bind_run, pure_run, raise_run, tryX, on, onAny, do_, PyLean.TextLibs.Lg.onAll, t_call, t_same, t_attr, t_set, t_test, t_truth, t_repr, t_text, t_exc, t_isExc, t_none, t_isNone, t_int, t_str, t_same',
      w_none, w_int, w_str, w_exc, w_isExc, w_truth, w_repr, w_text, w_set, w_isInt, w_noInt, w_lt, w_in, w_ne, w_keys, w_low, w_read, w_write, w_file, w_fd, w_events, w_data, w_same, w_fileno, w_toInt, w_values, w_iter, w_item, w_pop, w_put, w_new, w_replace, w_and, w_or, $l,*])
theorem toFd_run (f : File) (u : Store Sel) : ∃ t, fileobjToFd E.W0 f.val u = (match f.fdOf E with | some i => .ok (.int i) | none => .error (.exc "ValueError" t), u) := by
  cases f with
  | num i => by_cases h : i < 0 <;> unfold fileobjToFd File.fdOf noCause File.val notNeg <;> run [h]
  | obj m =>
    rcases hm : E.fd m with _ | i
    · unfold fileobjToFd File.fdOf noCause File.val; run [hm]
    · by_cases h : i < 0 <;> unfold fileobjToFd File.fdOf noCause File.val <;> run [hm, notNeg, h]
theorem w_next (x : Val) (r : List Val) (s : Sel) (b : List (List Val)) : E.W0.next (.iter b.length) ⟨s, b ++ [x :: r]⟩ = (.ok (some x), ⟨s, b ++ [r]⟩) := next_cons E.out s b x r
theorem w_next0 (s : Sel) (b : List (List Val)) : E.W0.next (.iter b.length) ⟨s, b ++ [[]]⟩ = (.ok none, ⟨s, b ++ [[]]⟩) := next_nil E.out s b
def found (f : File) (d : Dict) : Bool × Val := match d.find? fun p => decide (p.2.file = f) with | some p => (true, .int p.2.fd) | none => (false, .none)
theorem find_run (f : File) (d : Dict) (l : Int → Option Int) (b : List (List Val)) (hn : d.length < n) :
    ∃ b', findKey E.WA n self f.val ⟨⟨d, l⟩, b⟩ = (.ok (found f d), ⟨⟨d, l⟩, b'⟩) := by
  have h1 : E.WA.attr "_fd_to_key" self = E.W0.attr "_fd_to_key" self := rfl
  have h2 : ∀ a, E.WA.call "_.values()" a = E.W0.call "_.values()" a := fun a => t_call _ _ _ (by decide)
  have h3 : ∀ a, E.WA.call "iter(_)" a = E.W0.call "iter(_)" a := fun a => t_call _ _ _ (by decide)
  unfold findKey overE
  simp only [bind_run, h1, w_keys, h2, w_values, h3, w_iter]
  generalize hG : (fun v : Unit => _) = G
  have g0 : G () ⟨⟨d, l⟩, b ++ [[]]⟩ = (.ok (.inr (false, .none)), ⟨⟨d, l⟩, b ++ [[]]⟩) := by rw [← hG]; unfold Env.WA; run [t_next, w_next0]
  have g1 : ∀ (k : Key) r, G () ⟨⟨d, l⟩, b ++ [k.val :: r]⟩ = (.ok (if k.file = f then .inr (true, .int k.fd) else .inl ()), ⟨⟨d, l⟩, b ++ [r]⟩) := by
    intro k r; rw [← hG]; unfold Env.WA
    by_cases h : k.file = f <;> run [t_next, w_next, h]
  have key : ∀ (e : Dict) (n : Nat), e.length < n → ∃ b', whileX E.WA G n () ⟨⟨d, l⟩, b ++ [e.map (·.2.val)]⟩ = (.ok (found f e), ⟨⟨d, l⟩, b'⟩) := by
    intro e; induction e with
    | nil =>
      intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      refine ⟨b ++ [[]], ?_⟩; unfold whileX; simp [bind_run, pure_run, g0, found]
    | cons p e ih =>
      intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨b', hb⟩ := ih n (by simp at hn; omega)
      by_cases h : p.2.file = f
      · refine ⟨b ++ [e.map (·.2.val)], ?_⟩; unfold whileX; simp [bind_run, pure_run, g1, found, h]
      · refine ⟨b', ?_⟩
        have hf : found f (p :: e) = found f e := by simp [found, h]
        rw [hf, ← hb]
        conv => lhs; unfold whileX
        simp [bind_run, pure_run, g1, h]
  obtain ⟨b', hb⟩ := key d n hn
  exact ⟨b', by rw [hb]⟩
theorem lookup_run (f : File) (d : Dict) (l : Int → Option Int) (b : List (List Val)) (hn : d.length < n) :
    ∃ b' t, implLookup E.WA n (self, f.val) ⟨⟨d, l⟩, b⟩ = (match find E d f with | some i => .ok (.int i) | none => .error (.exc "ValueError" t), ⟨⟨d, l⟩, b'⟩) := by
  obtain ⟨t, ht⟩ := toFd_run E f ⟨⟨d, l⟩, b⟩
  obtain ⟨b', hb⟩ := find_run E n f d l b hn
  have hc : E.WA.call "_fileobj_to_fd(_)" [f.val] ⟨⟨d, l⟩, b⟩ = fileobjToFd E.W0 f.val ⟨⟨d, l⟩, b⟩ := by simp [Env.WA, tie, arg]
  have he : ∀ c e, E.WA.isExc c (.exc e t) = (c == e) := fun _ _ => rfl
  unfold implLookup find
  rcases hf : f.fdOf E with _ | i
  · simp only [hf] at ht
    rcases hg : d.find? (fun p => decide (p.2.file = f)) with _ | p <;> simp only [found, hg] at hb <;>
      simp [tryX, on, hc, ht, he, bind_run, hb, pure_run, raise_run, hg]
  · simp only [hf] at ht
    simp [tryX, on, hc, ht]
end PyLean.CoreLibs.SelectMod
