import PyLean.TextLibs.Pl.Obj

/-! What the steps of Pl/Obj.lean do, and what stays true of a path while a body runs -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_)

/-! ### The statements -/

/-- The text that `_raw_path` gives, and its drive, root and names -/
def rawText (w : Bool) : List T → T
  | [] => []
  | [a] => a
  | a :: l => match joinPy w a l with | .ok v => v.s | .error _ => []
def pts (w : Bool) (raw : List T) : Parts := parse w (rawText w raw)
/-- What `_str_normcase` gives: the text, on Windows through `str.lower` -/
def norm (E : Env) (w : Bool) (p : Parts) : T := if w then E.low (show_ w p) else show_ w p
def HasOr {α : Type} (o : Option α) (v : α) : Prop := ∀ x, o = some x → x = v
/-- A record of a path made from the texts `raw`: a slot that is set has the right value. -/
structure Fits (E : Env) (w : Bool) (raw : List T) (r : Rec) : Prop where
  kind : r.w = w
  raws : r.raw = some raw
  drv : HasOr r.drv (pts w raw).1
  root : HasOr r.root (pts w raw).2.1
  tail : HasOr r.tail (pts w raw).2.2
  str : HasOr r.str (show_ w (pts w raw))
  norm : HasOr r.norm (Obj.norm E w (pts w raw))
  parts : HasOr r.parts (cut (sepOf w) (Obj.norm E w (pts w raw)))
  hash : HasOr r.hash (E.hash (Obj.norm E w (pts w raw)))
/-- The object `i` is a path of this flavour, made from the texts `raw`. -/
def Is (E : Env) (s : PS) (w : Bool) (i : Nat) (raw : List T) : Prop := ∃ r, s.heap[i]? = some r ∧ Fits E w raw r
def Keep {α : Type} (l l' : List α) : Prop := ∀ (j : Nat) (x : α), l[j]? = some x → l'[j]? = some x
/-- From `s` to `s'` every path stays the path that it is, an object without `_raw_paths` stays without all slots, and nothing else that is there changes. -/
structure Le (E : Env) (s s' : PS) : Prop where
  paths : ∀ w i raw, Is E s w i raw → Is E s' w i raw
  blank : ∀ (w : Bool) (i : Nat), s.heap[i]? = some { w } → s'.heap[i]? = some { w }
  pars : Keep s.pars s'.pars
  cells : Keep s.cells s'.cells
  its : Keep s.its s'.its
/-- `m` gives a value with `Q`, and what is there stays. -/
def To (E : Env) {α : Type} (m : PM α) (s : PS) (Q : α → PS → Prop) : Prop := ∃ a s', m s = (.ok a, s') ∧ Le E s s' ∧ Q a s'
abbrev Val (E : Env) {α : Type} (m : PM α) (s : PS) (v : α) : Prop := To E m s fun a _ => a = v
/-- `m` gives a new path made from `raw`. -/
abbrev New (E : Env) (m : PM Ob) (s : PS) (w : Bool) (raw : List T) : Prop := To E m s fun a s' => ∃ i, a = .path w i ∧ Is E s' w i raw
/-- `m` raises `e`. -/
def Er (E : Env) {α : Type} (m : PM α) (s : PS) (e : Ob) : Prop := ∃ s', m s = (.error e, s') ∧ Le E s s'

theorem Keep.refl {α : Type} (l : List α) : Keep l l := fun _ _ h => h
theorem Keep.app {α : Type} (l a : List α) : Keep l (l ++ a) := fun j x h => by
  have := (List.getElem?_eq_some_iff.1 h).1; rw [List.getElem?_append_left this]; exact h
theorem Keep.trans {α : Type} {a b c : List α} (h : Keep a b) (h' : Keep b c) : Keep a c := fun j x k => h' j x (h j x k)
section
variable {E : Env} {W : World PS Ob} {α β : Type} {s : PS}
theorem Le.refl (s : PS) : Le E s s := ⟨fun _ _ _ h => h, fun _ _ h => h, .refl _, .refl _, .refl _⟩
theorem Le.trans {a b c : PS} (h : Le E a b) (h' : Le E b c) : Le E a c := ⟨fun w i r k => h'.1 w i r (h.1 w i r k), fun w i k => h'.2 w i (h.2 w i k), h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5⟩
theorem Is.le {s' : PS} {w : Bool} {i : Nat} {raw : List T} (h : Is E s w i raw) (l : Le E s s') : Is E s' w i raw := l.1 w i raw h
theorem To.bind {m : PM α} {f : α → PM β} {Q : α → PS → Prop} {R : β → PS → Prop} (h : To E m s Q) (k : ∀ a s', Le E s s' → Q a s' → To E (f a) s' R) : To E (m >>= f) s R := by
  obtain ⟨a, s1, e, l, q⟩ := h; obtain ⟨b, s2, e', l', r⟩ := k a s1 l q
  exact ⟨b, s2, by rw [bind_run, e]; exact e', l.trans l', r⟩
theorem To.er {m : PM α} {f : α → PM β} {Q : α → PS → Prop} {x : Ob} (h : To E m s Q) (k : ∀ a s', Le E s s' → Q a s' → Er E (f a) s' x) : Er E (m >>= f) s x := by
  obtain ⟨a, s1, e, l, q⟩ := h; obtain ⟨s2, e', l'⟩ := k a s1 l q
  exact ⟨s2, by rw [bind_run, e]; exact e', l.trans l'⟩
theorem vb {m : PM α} {f : α → PM β} {v : α} {R : β → PS → Prop} (h : Val E m s v) (k : ∀ s', Le E s s' → To E (f v) s' R) : To E (m >>= f) s R := h.bind fun a s' l e => by subst e; exact k s' l
theorem ve {m : PM α} {f : α → PM β} {v : α} {x : Ob} (h : Val E m s v) (k : ∀ s', Le E s s' → Er E (f v) s' x) : Er E (m >>= f) s x := h.er fun a s' l e => by subst e; exact k s' l
theorem Er.first {m : PM α} {f : α → PM β} {x : Ob} (h : Er E m s x) : Er E (m >>= f) s x := by
  obtain ⟨s1, e, l⟩ := h; exact ⟨s1, by rw [bind_run, e], l⟩
theorem val_pure (v : α) : Val E (pure v) s v := ⟨v, s, rfl, .refl _, rfl⟩
theorem to_pure {v : α} {Q : α → PS → Prop} (h : Q v s) : To E (pure v) s Q := ⟨v, s, rfl, .refl _, h⟩
theorem er_raise (e : Ob) : Er E (raise e : PM α) s e := ⟨s, rfl, .refl _⟩
theorem Val.of {m : PM α} {v v' : α} (h : Val E m s v) (e : v = v') : Val E m s v' := e ▸ h
theorem New.of {m : PM Ob} {w : Bool} {r r' : List T} (h : New E m s w r) (e : r = r') : New E m s w r' := e ▸ h
/-- `try:` without an exception, and with one -/
theorem To.try_ {m : PM α} {g : Ob → Option (PM α)} {Q : α → PS → Prop} (h : To E m s Q) : To E (tryX m g) s Q := by
  obtain ⟨a, s1, e, r⟩ := h; exact ⟨a, s1, by unfold tryX; rw [e], r⟩
theorem Er.try_ {m k : PM α} {g : Ob → Option (PM α)} {Q : α → PS → Prop} {x : Ob} (h : Er E m s x) (hk : g x = some k) (H : ∀ s', Le E s s' → To E k s' Q) : To E (tryX m g) s Q := by
  obtain ⟨s1, e, l⟩ := h; obtain ⟨b, s2, e', l', r⟩ := H s1 l
  exact ⟨b, s2, by unfold tryX; rw [e]; dsimp only; rw [hk]; exact e', l.trans l', r⟩
end

/-- `W` runs bodies in which bodies run, `k` deep. -/
def Deep (E : Env) : Nat → World PS Ob → Prop
  | 0, W => ∃ W', W = step E W'
  | k + 1, W => ∃ W', W = step E W' ∧ Deep E k W'
theorem Deep.less {E : Env} : ∀ {k : Nat} {W : World PS Ob}, Deep E (k + 1) W → Deep E k W
  | 0, _, ⟨W', e, _⟩ => ⟨W', e⟩
  | _ + 1, _, ⟨W', e, h⟩ => ⟨W', e, h.less⟩
theorem Deep.to {E : Env} {W : World PS Ob} {k n : Nat} (h : Deep E n W) (l : k ≤ n) : Deep E k W := by
  induction n with
  | zero => cases Nat.le_zero.1 l; exact h
  | succ n ih => rcases Nat.le_succ_iff.1 l with l | l
                 · exact ih h.less l
                 · rw [l]; exact h
theorem world_deep (E : Env) : ∀ n, Deep E n (world E n)
  | 0 => ⟨_, rfl⟩
  | n + 1 => ⟨_, rfl, world_deep E n⟩

/-! ### Steps without a state -/

section
variable {E : Env} {W : World PS Ob} {α β : Type}
theorem pb (a : α) (f : α → PM β) : (pure a >>= f) = f a := rfl
theorem bp (m : PM α) : (m >>= pure) = m := by
  funext s; rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem bb {γ : Type} (m : PM α) (f : α → PM β) (g : β → PM γ) : ((m >>= f) >>= g) = m >>= fun a => f a >>= g := by
  funext s; rw [bind_run, bind_run, bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem strs_ofT (l : List T) : strs (ofT l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih
theorem ofT_len (l : List T) : (ofT l).length = l.length := List.length_map ..
theorem s_none : (step E W).none = .none := rfl
theorem s_bool (b : Bool) : (step E W).bool b = .bool b := rfl
theorem s_int (n : Int) : (step E W).int n = .int n := rfl
theorem s_str (t : T) : (step E W).str t = .str t := rfl
theorem s_s (x : String) : (step E W).s x = .str (cs x) := rfl
theorem s_tup (l : List Ob) : (step E W).tup l = .tup l := rfl
theorem s_lst (l : List Ob) : (step E W).lst l = .lst l := rfl
theorem s_exc (c : String) (l : List Ob) : (step E W).exc c l = .exc c l := rfl
theorem s_posix : (step E W).glob "posixpath" = .parser false := by simp [step]
theorem s_nimpl : (step E W).glob "NotImplemented" = .nimpl := by simp [step]
theorem s_same (a b : Bool) : (step E W).same (.parser a) (.parser b) = (a == b) := rfl
theorem s_truth_str (t : T) : (step E W).truth (.str t) = pure !t.isEmpty := rfl
theorem s_truth_bool (b : Bool) : (step E W).truth (.bool b) = pure b := rfl
theorem s_truth_lst (l : List Ob) : (step E W).truth (.lst l) = pure !l.isEmpty := by cases l <;> rfl
theorem s_truth_tup (l : List Ob) : (step E W).truth (.tup l) = pure !l.isEmpty := by cases l <;> rfl
theorem s_truth_none : (step E W).truth .none = pure false := rfl
theorem s_items_lst (l : List Ob) : (step E W).items (.lst l) = pure l := rfl
theorem s_items_tup (l : List Ob) : (step E W).items (.tup l) = pure l := rfl
theorem s_triple (a b c : Ob) : (step E W).triple (.tup [a, b, c]) = pure (a, b, c) := rfl
theorem s_text (t : T) : (step E W).text (.str t) = pure t := rfl
theorem s_repr (t : T) : (step E W).repr (.str t) = pure (E.rep t) := rfl
theorem s_sep (w : Bool) : (step E W).attr "sep" (.parser w) = pure (.str [sepOf w]) := rfl
theorem s_altsep (w : Bool) : (step E W).attr "altsep" (.parser w) = pure (if w then .str [47] else .none) := rfl
theorem s_parser (w : Bool) (i : Nat) : (step E W).attr "parser" (.path w i) = pure (.parser w) := rfl
theorem s_class (w : Bool) (i : Nat) : (step E W).attr "__class__" (.path w i) = pure (.cls w) := rfl
theorem s_cname (w : Bool) : (step E W).attr "__name__" (.cls w) = pure (.str (cs (if w then "PureWindowsPath" else "PurePosixPath"))) := rfl
theorem s_type (w : Bool) (i : Nat) : (step E W).call "type(_)" [.path w i] = pure (.cls w) := rfl
theorem s_isP (w : Bool) (i : Nat) : (step E W).test "isinstance(_, PurePath)" [.path w i] = pure true := rfl
theorem s_isP_str (t : T) : (step E W).test "isinstance(_, PurePath)" [.str t] = pure false := rfl
theorem s_isS_str (t : T) : (step E W).test "isinstance(_, str)" [.str t] = pure true := rfl
theorem s_hasattr (w : Bool) (i : Nat) : (step E W).test "hasattr(_, 'with_segments')" [.path w i] = pure true := rfl
theorem s_hasattr_str (t : T) : (step E W).test "hasattr(_, 'with_segments')" [.str t] = pure false := rfl
theorem s_isslice (n : Int) : (step E W).test "isinstance(_, slice)" [.int n] = pure false := rfl
theorem s_ne (a b : T) : (step E W).test "_ != _" [.str a, .str b] = pure (a != b) := rfl
theorem s_tge (a b : Int) : (step E W).test "_ >= _" [.int a, .int b] = pure (decide (a ≥ b)) := rfl
theorem s_tlt (a b : Int) : (step E W).test "_ < _" [.int a, .int b] = pure (decide (a < b)) := rfl
theorem s_in (a b : T) : (step E W).test "_ in _" [.str a, .str b] = pure (within a b) := rfl
theorem s_teq (a b : T) : (step E W).test "_ == _" [.str a, .str b] = pure (a == b) := rfl
theorem s_len_str (t : T) : (step E W).num "len(_)" [.str t] = pure (t.length : Int) := rfl
theorem s_len_lst (l : List Ob) : (step E W).num "len(_)" [.lst l] = pure (l.length : Int) := rfl
theorem s_rfind (t : T) (c : Nat) : (step E W).num "_.rfind(_)" [.str t, .str [c]] = pure (match lastAt c t with | some i => (i : Int) | none => -1) := rfl
theorem s_fspath (t : T) : (step E W).call "os.fspath(_)" [.str t] = pure (.str t) := rfl
theorem s_strstr (t : T) : (step E W).call "str(_)" [.str t] = pure (.str t) := rfl
theorem s_ceq (a b : T) : (step E W).call "_ == _" [.str a, .str b] = pure (.bool (a == b)) := rfl
theorem s_splitroot (w : Bool) (t : T) : (step E W).call "_.splitroot(_)" [.parser w, .str t] = pure (.tup [.str (splitroot w t).1, .str (splitroot w t).2.1, .str (splitroot w t).2.2]) := rfl
theorem s_splitdrive (w : Bool) (t : T) : (step E W).call "_.splitdrive(_)" [.parser w, .str t] = pure (.tup [.str (splitroot w t).1, .str ((splitroot w t).2.1 ++ (splitroot w t).2.2)]) := rfl
theorem s_lower (t : T) : (step E W).call "_.lower()" [.str t] = pure (.str (E.low t)) := rfl
theorem s_hash (t : T) : (step E W).call "hash(_)" [.str t] = pure (.int (E.hash t)) := rfl
theorem s_split (t : T) (c : Nat) : (step E W).call "_.split(_)" [.str t, .str [c]] = pure (.lst (ofT (cut c t))) := rfl
theorem s_join (l : List Ob) (c : Nat) : (step E W).call "_.join(_)" [.str [c], .lst l] = pure (.str (joinT c (strs l))) := rfl
theorem s_starts (t p : T) : (step E W).call "_.startswith(_)" [.str t, .str p] = pure (.bool (p.isPrefixOf t)) := rfl
theorem s_ends (t p : T) : (step E W).call "_.endswith(_)" [.str t, .str p] = pure (.bool (p.isSuffixOf t)) := rfl
theorem s_lstrip (t : T) (c : Nat) : (step E W).call "_.lstrip(_)" [.str t, .str [c]] = pure (.str (t.dropWhile (· == c))) := rfl
theorem s_replace (t : T) (a b : Nat) : (step E W).call "_.replace(_, _)" [.str t, .str [a], .str [b]] = pure (.str (t.map fun c => if c == a then b else c)) := rfl
theorem s_lt (a b : List Ob) : (step E W).call "_ < _" [.lst a, .lst b] = pure (.bool (decide (strs a < strs b))) := rfl
theorem s_le (a b : List Ob) : (step E W).call "_ <= _" [.lst a, .lst b] = pure (.bool (decide (strs a ≤ strs b))) := rfl
theorem s_gt (a b : List Ob) : (step E W).call "_ > _" [.lst a, .lst b] = pure (.bool (decide (strs b < strs a))) := rfl
theorem s_ge (a b : List Ob) : (step E W).call "_ >= _" [.lst a, .lst b] = pure (.bool (decide (strs b ≤ strs a))) := rfl
theorem s_add (a b : T) : (step E W).call "_ + _" [.str a, .str b] = pure (.str (a ++ b)) := rfl
theorem s_addl (a b : List Ob) : (step E W).call "_ + _" [.lst a, .lst b] = pure (.lst (a ++ b)) := rfl
theorem s_iadd (a b : Int) : (step E W).call "_ += _" [.int a, .int b] = pure (.int (a + b)) := rfl
theorem s_sub (a b : Int) : (step E W).call "_ - _" [.int a, .int b] = pure (.int (a - b)) := rfl
theorem s_neg (a : Int) : (step E W).call "-_" [.int a] = pure (.int (-a)) := rfl
theorem s_upTo (t : T) (i : Int) : (step E W).call "_[:_]" [.str t, .int i] = pure (.str (upTo t i)) := rfl
theorem s_upTol (l : List Ob) (i : Int) : (step E W).call "_[:_]" [.lst l, .int i] = pure (.lst (upTo l i)) := rfl
theorem s_from (t : T) (i : Int) : (step E W).call "_[_:]" [.str t, .int i] = pure (.str (from_ t i)) := rfl
theorem s_froml (l : List Ob) (i : Int) : (step E W).call "_[_:]" [.lst l, .int i] = pure (.lst (from_ l i)) := rfl
theorem s_item0 (a : Ob) (l : List Ob) : (step E W).call "_[_]" [.lst (a :: l), .int 0] = pure a := rfl
theorem s_item0t (a : Ob) (l : List Ob) : (step E W).call "_[_]" [.tup (a :: l), .int 0] = pure a := rfl
end
/-- Makes the steps without a state. -/
macro "prim" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [pb, bb, asks, do_, strs_ofT, ofT_len, s_none, s_bool, s_int, s_str, s_s, s_tup, s_lst, s_exc, s_posix, s_nimpl, s_same, s_truth_str, s_truth_bool, s_truth_lst,
  s_truth_tup, s_truth_none, s_items_lst, s_items_tup, s_triple, s_text, s_repr, s_sep, s_altsep, s_parser, s_class, s_cname, s_type, s_isP, s_isP_str, s_isS_str, s_hasattr, s_hasattr_str, s_isslice, s_ne, s_tge, s_tlt, s_in, s_teq, s_len_str,
  s_len_lst, s_rfind, s_fspath, s_strstr, s_ceq, s_splitroot, s_splitdrive, s_lower, s_hash, s_split, s_join, s_starts, s_ends, s_lstrip, s_replace, s_lt, s_le, s_gt, s_ge, s_add, s_addl, s_iadd, s_sub, s_neg, s_upTo, s_upTol, s_from,
  s_froml, s_item0, s_item0t, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, $l,*])
end PyLean.TextLibs.Pl.Obj
