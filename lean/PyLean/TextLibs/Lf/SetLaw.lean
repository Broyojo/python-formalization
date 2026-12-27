import PyLean.TextLibs.Lh.QueueLaw
import PyLean.TextLibs.Lf.Dict

/-! Which loggers `dictConfig` enables, and what an incremental configuration changes. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now)
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (tryX_ok do_run ite_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- A logger: its level, `propagate`, `disabled`, its handlers and filters by number; `ph` for a placeholder -/
structure Log where
  level : Int := 0
  prop : Bool := true
  off : Bool := false
  hs : List Nat := []
  fs : List Nat := []
  ph : Bool := false
  deriving DecidableEq
/-- What logging knows: the names in `loggerDict` and what is under each, the names in `_handlers` and the level of each handler; and of a running configuration what is left of a loop, and the lists `existing` and `child_loggers` -/
structure S where
  names : List T := []
  ls : T → Log := fun _ => {}
  hnames : List T := []
  hlev : T → Int := fun _ => 0
  it : List T := []
  ex : List T := []
  ch : List T := []
/-- The entry of a logger or a handler in the configuration: the level and `propagate`, each if it is there -/
structure Ent where
  level : Option Int := none
  prop : Option Bool := none
/-- The configuration: the names in `handlers` and `loggers` with their entries, whether there is a true `root`, and `disable_existing_loggers`. `common` is what `common_logger_config` does to a logger in a full configuration; it can be anything. -/
structure Conf where
  handlers : List T
  handler : T → Ent
  loggers : List T
  logger : T → Ent
  root : Bool
  disable : Bool
  common : T → Log → Log
/-- The objects: the text, int, bool and None; the config, its dict `handlers`, its dict `loggers`, an empty dict, the entry of a handler, of a logger, of root; a logger, the root logger, a handler; the manager, `loggerDict`, `_handlers`; the list `existing`, a new empty list (`nil`: that is also `child_loggers`, to which names are given; only the empty list `deferred` is walked), an iterator; the configurator; an exception -/
inductive Z where
  | str (t : T) | int (i : Int) | bool (b : Bool) | none | conf | hD | lD | noD | hE (t : T) | lE (t : T) | rE | log (t : T) | root | hand (t : T) | man | tab | hTab | exL | nil | iter | self | exc (c : String)
def no {α : Type} : M S Z α := raise (.exc "odd")
def upd {α : Type} (f : T → α) (t : T) (v : α) : T → α := fun x => if x = t then v else f x
def optInt : Option Int → Z | some i => .int i | Option.none => .none
def optBool : Option Bool → Z | some i => .bool i | Option.none => .none
/-- The order of texts by code points -/
def leT : T → T → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => decide (a < b) || (decide (a = b) && leT x y)
/-- `getLogger`: a new logger, also in place of a placeholder. (That it makes placeholders for names above is left out: no step looks at them.) -/
def S.get (s : S) (t : T) : S := if t ∈ s.names then (if (s.ls t).ph then { s with ls := upd s.ls t {} } else s) else { s with names := s.names ++ [t], ls := upd s.ls t {} }
def setW (P : Conf) : World S Z where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup _ := .none
  lst _ := .none
  glob _ := .none
  clo _ _ := .none
  exc c _ := .exc c
  isNone v := match v with | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc c e := match e with | .exc d => c == d || c == "Exception" | _ => false
  attr n o := match n, o with
    | "manager", .root => pure .man
    | "loggerDict", .man => pure .tab
    | _, _ => no
  setattr n o v := match n, o, v with
    | "disabled", .log t, .bool b => fun s => (.ok (), { s with ls := upd s.ls t { s.ls t with off := b } })
    | "propagate", .log t, .bool b => fun s => (.ok (), { s with ls := upd s.ls t { s.ls t with prop := b } })
    | "handlers", .log t, .nil => fun s => (.ok (), { s with ls := upd s.ls t { s.ls t with hs := [] } })
    | _, _, _ => no
  call n a := match n, a with
    | "_.get(_, _)", [.conf, .str x, .noD] => pure (if x = cs "handlers" then .hD else if x = cs "loggers" then .lD else .noD)
    | "_.get(_, _)", [.conf, .str _, .none] => pure (if P.root then .rE else .none)
    | "_.get(_, _)", [.hE t, .str _, .none] => pure (optInt (P.handler t).level)
    | "_.get(_, _)", [.lE t, .str x, .none] => pure (if x = cs "level" then optInt (P.logger t).level else if x = cs "propagate" then optBool (P.logger t).prop else .none)
    | "_.pop(_, _)", [.conf, .str _, .bool _] => pure (.bool P.disable)
    | "_[_]", [.hTab, .str t] => pure (.hand t)
    | "_[_]", [.hD, .str t] => pure (.hE t)
    | "_[_]", [.lD, .str t] => pure (.lE t)
    | "_[_]", [.tab, .str t] => pure (.log t)
    | "_[_]", [.exL, .int i] => fun s => (match s.ex[i.toNat]? with | some t => .ok (.str t) | Option.none => .error (.exc "IndexError"), s)
    | "iter(_)", [.hD] => fun s => (.ok .iter, { s with it := P.handlers })
    | "iter(_)", [.lD] => fun s => (.ok .iter, { s with it := P.loggers })
    | "iter(_)", [.noD] | "iter(_)", [.nil] => fun s => (.ok .iter, { s with it := [] })
    | "iter(_)", [.exL] => fun s => (.ok .iter, { s with it := s.ex })
    | "sorted(_)", [.hD] => if P.handlers = [] then pure .nil else no
    | "[]", [] => pure .nil
    | "_clearExistingHandlers()", [] => pure .none
    | "logging._handlers", [] => pure .hTab
    | "logging.root", [] => pure .root
    | "logging._checkLevel(_)", [.int l] => pure (.int l)
    | "_.setLevel(_)", [.hand t, .int l] => fun s => (.ok .none, { s with hlev := upd s.hlev t l })
    | "_.setLevel(_)", [.log t, .int l] => fun s => (.ok .none, { s with ls := upd s.ls t { s.ls t with level := l } })
    | "logging.getLogger(_)", [.str t] => fun s => (.ok (.log t), s.get t)
    | "_.keys()", [.tab] => pure .tab
    | "list(_)", [.tab] => fun s => (.ok .exL, { s with ex := s.names })
    | "_.sort()", [.exL] => fun s => (.ok .none, { s with ex := s.ex.mergeSort leT })
    | "_.index(_)", [.exL, .str t] => fun s => (.ok (.int (s.ex.idxOf t)), s)
    | "_.remove(_)", [.exL, .str t] => fun s => (.ok .none, { s with ex := s.ex.erase t })
    | "_.append(_)", [.nil, .str t] => fun s => (.ok .none, { s with ch := s.ch ++ [t] })
    | "_ + _", [.int a, .int b] | "_ += _", [.int a, .int b] => pure (.int (a + b))
    | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
    | "_[:_]", [.str a, .int k] => pure (.str (a.take k.toNat))
    | "_ % _", [_, _] => pure .none
    | _, _ => no
  num n a := match n, a with
    | "len(_)", [.str t] => pure t.length
    | "len(_)", [.exL] => fun s => (.ok s.ex.length, s)
    | _, _ => no
  test n a := match n, a with
    | "_ in _", [.str t, .hTab] => fun s => (.ok (decide (t ∈ s.hnames)), s)
    | "_ in _", [.str t, .exL] => fun s => (.ok (decide (t ∈ s.ex)), s)
    | "_ in _", [.str t, .nil] => fun s => (.ok (decide (t ∈ s.ch)), s)
    | "_ < _", [.int a, .int b] => pure (decide (a < b))
    | "_ == _", [.str a, .str b] => pure (decide (a = b))
    | "isinstance(_, logging.PlaceHolder)", [.log t] => fun s => (.ok (s.ls t).ph, s)
    | _, _ => no
  callKw _ _ _ := no
  truth v := match v with
    | .none => pure false
    | .bool b => pure b
    | .int i => pure (decide (i ≠ 0))
    | _ => pure true
  text _ := no
  repr _ := no
  items _ := no
  pair _ := no
  triple _ := no
  next v := match v with
    | .iter => fun s => match s.it with | [] => (.ok Option.none, s) | t :: l => (.ok (some (.str t)), { s with it := l })
    | _ => no
  out := .exc "out"
/-- With `common_logger_config`: for a true `incremental` the mirrored body, else what `common` of the configuration says -/
def setW1 (P : Conf) (n : Nat) : World S Z := { setW P with call := fun k a => match k, a with
  | "_.common_logger_config(_, _, _)", [h, .log t, e, .bool b] => if b = true then (do commonConfig (setW P) n (h, .log t, e, some (.bool true)); return .none) else fun s => (.ok .none, { s with ls := upd s.ls t (P.common t (s.ls t)) })
  | k, a => (setW P).call k a }
/-- With `configure_logger` and `_handle_existing_loggers`, the mirrored bodies. `configure_root` changes no logger but the root logger, which is not in the state. -/
def setW2 (P : Conf) (n : Nat) : World S Z := { setW1 P n with call := fun k a => match k, a with
  | "_.configure_logger(_, _, _)", [h, t, e, b] => do confLogger (setW1 P n) (h, t, e, some b); return .none
  | "_.configure_logger(_, _)", [h, t, e] => do confLogger (setW1 P n) (h, t, e, Option.none); return .none
  | "_.configure_root(_, _)", [_, .rE, _] | "_.configure_root(_)", [_, .rE] => pure .none
  | "_handle_existing_loggers(_, _, _)", [x, c, d] => do existingLoggers (setW1 P n) n (x, c, d); return .none
  | k, a => (setW1 P n).call k a }

theorem upd_same {α : Type} (f : T → α) (t : T) (v : α) : upd f t v t = v := if_pos rfl
theorem upd_other {α : Type} (f : T → α) {t x : T} (v : α) (h : x ≠ t) : upd f t v x = f x := if_neg h
theorem upd_upd {α : Type} (f : T → α) (t : T) (v w : α) : upd (upd f t v) t w = upd f t w := by funext x; unfold upd; split <;> rfl

theorem bind_ok {U O α β : Type} {m : M U O α} {f : α → M U O β} {s s' : U} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
theorem over_ok {U O β : Type} {W : World U O} {n : Nat} {o it : O} {b : β} {f : β → O → M U O β} {s s1 : U} (h : W.call "iter(_)" [o] s = (.ok it, s1)) : over W n o b f s = forX W f it n b s1 := bind_ok h
/-- A loop over a list of names, where each pass changes the state by `g` -/
theorem names_run (P : Conf) (W : World S Z) (g : S → T → S) (b : Unit → Z → M S Z Unit) (Q : S → Prop) (R : T → Prop) (hn : ∀ s, W.next .iter s = (setW P).next .iter s)
    (hi : ∀ s l, (g { s with it := l } = fun t => { g s t with it := l })) (hQ : ∀ s t, Q s → R t → Q (g s t)) (hQi : ∀ s l, Q s → Q { s with it := l }) (hb : ∀ s t, Q s → R t → b () (.str t) s = (.ok (), g s t)) :
    ∀ (l : List T) (n : Nat) (s : S), l.length < n → (∀ t ∈ l, R t) → Q s → forX W b .iter n () { s with it := l } = (.ok (), { l.foldl g s with it := [] })
  | [], n, s, h, _, _ => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : W.next .iter { s with it := [] } = (.ok Option.none, { s with it := [] }) := by rw [hn]; rfl
    unfold forX whileX; simp only [bind_run, nx, pure_run]; rfl
  | t :: l, n, s, h, hl, q => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : W.next .iter { s with it := t :: l } = (.ok (some (.str t)), { s with it := l }) := by rw [hn]; rfl
    have := names_run P W g b Q R hn hi hQ hQi hb l n (g s t) (by simp at h; omega) (fun t h => hl t (by simp [h])) (hQ s t q (hl t (by simp)))
    unfold forX at this
    unfold forX whileX; simp only [bind_run, nx, hb _ t (hQi s l q) (hl t (by simp)), pure_run, congrFun (hi s l) t, this]; rfl

/-! ### The incremental configuration -/

/-- The new level of a handler: that of the entry, if it is there and not 0 -/
def S.lev (P : Conf) (s : S) (t : T) : S := match (P.handler t).level with | some l => if l = 0 then s else { s with hlev := upd s.hlev t l } | Option.none => s
/-- A logger named in an incremental configuration: the level and `propagate` of the entry, and it is enabled -/
def Ent.on (e : Ent) (l : Log) : Log := { l with level := e.level.getD l.level, prop := e.prop.getD l.prop, off := false }
def S.inc (P : Conf) (s : S) (t : T) : S := { s.get t with ls := upd (s.get t).ls t ((P.logger t).on ((s.get t).ls t)) }
theorem newLevel_run (P : Conf) (n : Nat) (t : T) (s : S) : newLevel (setW2 P n) .hD (.str t) s = (.ok (), s.lev P t) := by
  have h1 : now (setW2 P n) "logging._handlers" s = (.ok .hTab, s) := rfl
  have h2 : (setW2 P n).call "_[_]" [.hTab, .str t] s = (.ok (.hand t), s) := rfl
  have h3 : (setW2 P n).call "_[_]" [.hD, .str t] s = (.ok (.hE t), s) := rfl
  have h4 : (setW2 P n).call "_.get(_, _)" [.hE t, (setW2 P n).s "level", (setW2 P n).none] s = (.ok (optInt (P.handler t).level), s) := rfl
  have t0 : (setW2 P n).truth .none s = (.ok false, s) := rfl
  have t1 (i : Int) : (setW2 P n).truth (.int i) s = (.ok (decide (i ≠ 0)), s) := rfl
  have h5 (i : Int) : (setW2 P n).call "logging._checkLevel(_)" [.int i] s = (.ok (.int i), s) := rfl
  have h6 (i : Int) : do_ (setW2 P n) "_.setLevel(_)" [.hand t, .int i] s = (.ok (), { s with hlev := upd s.hlev t i }) := rfl
  unfold newLevel orBad S.lev
  refine tryX_ok ?_
  unfold part idx
  simp only [bind_run, h1, h2, h3, h4]
  cases (P.handler t).level with
  | none => simp only [optInt, t0, Bool.false_eq_true, ite_false, ite_run, pure_run]
  | some l =>
    simp only [optInt, t1, ite_run, bind_run, h5, h6, pure_run, decide_eq_true_eq]
    by_cases h : l = 0 <;> simp [h]
theorem commonInc_run (P : Conf) (n : Nat) (t : T) (s : S) : commonConfig (setW P) n (.self, .log t, .lE t, some (.bool true)) s = (.ok (), { s with ls := upd s.ls t { s.ls t with level := (P.logger t).level.getD (s.ls t).level } }) := by
  have h1 : (setW P).call "_.get(_, _)" [.lE t, (setW P).s "level", (setW P).none] s = (.ok (optInt (P.logger t).level), s) := rfl
  have h2 (i : Int) : (setW P).call "logging._checkLevel(_)" [.int i] s = (.ok (.int i), s) := rfl
  have h3 (i : Int) : do_ (setW P) "_.setLevel(_)" [.log t, .int i] s = (.ok (), { s with ls := upd s.ls t { s.ls t with level := i } }) := rfl
  have t0 (s : S) : (setW P).truth (.bool true) s = (.ok true, s) := rfl
  unfold commonConfig part
  simp only [bind_run, h1, Option.getD_some, ite_run]
  cases (P.logger t).level with
  | none =>
    refine (if_neg fun h => Bool.noConfusion (show true = false from h)).trans ?_
    simp only [bind_run, ite_run, pure_run, t0, Bool.true_eq_false, ite_false, Option.getD_none]
    have : upd s.ls t (s.ls t) = s.ls := by funext x; unfold upd; split <;> simp_all
    show (Except.ok (), s) = (Except.ok (), { s with ls := upd s.ls t (s.ls t) })
    rw [this]
  | some l =>
    refine (if_pos rfl).trans ?_
    simp only [optInt, ite_run, bind_run, h2, h3, t0, Bool.true_eq_false, ite_false, pure_run, Option.getD_some]
/-- `configure_logger`, with what `common_logger_config` does as `f` -/
theorem confLogger_run (P : Conf) (n : Nat) (t : T) (s : S) (inc : Option Z) (f : Log → Log)
    (h : ∀ s, do_ (setW1 P n) "_.common_logger_config(_, _, _)" [.self, .log t, .lE t, inc.getD (.bool false)] s = (.ok (), { s with ls := upd s.ls t (f (s.ls t)) })) :
    confLogger (setW1 P n) (.self, .str t, .lE t, inc) s = (.ok (), { s.get t with ls := upd (s.get t).ls t { f ((s.get t).ls t) with off := false, prop := (P.logger t).prop.getD (f ((s.get t).ls t)).prop } }) := by
  have h1 : (setW1 P n).call "logging.getLogger(_)" [.str t] s = (.ok (.log t), s.get t) := rfl
  have h2 (s : S) : (setW1 P n).setattr "disabled" (.log t) ((setW1 P n).bool false) s = (.ok (), { s with ls := upd s.ls t { s.ls t with off := false } }) := rfl
  have h3 (s : S) : (setW1 P n).call "_.get(_, _)" [.lE t, (setW1 P n).s "propagate", (setW1 P n).none] s = (.ok (optBool (P.logger t).prop), s) := rfl
  have h4 (b : Bool) (s : S) : (setW1 P n).setattr "propagate" (.log t) (.bool b) s = (.ok (), { s with ls := upd s.ls t { s.ls t with prop := b } }) := rfl
  have h' (s : S) : do_ (setW1 P n) "_.common_logger_config(_, _, _)" [.self, .log t, .lE t, inc.getD ((setW1 P n).bool false)] s = (.ok (), { s with ls := upd s.ls t (f (s.ls t)) }) := h s
  unfold confLogger part
  simp only [bind_run, h1, h', h2, h3, upd_same, upd_upd, ite_run]
  cases (P.logger t).prop with
  | none => refine (if_neg fun h => Bool.noConfusion (show true = false from h)).trans ?_; simp only [pure_run, Option.getD_none]
  | some b => refine (if_pos rfl).trans ?_; simp only [optBool, h4, upd_same, upd_upd, Option.getD_some]
theorem incLogger_run (P : Conf) (n : Nat) (t : T) (s : S) : do_ (setW2 P n) "_.configure_logger(_, _, _)" [.self, .str t, .lE t, .bool true] s = (.ok (), s.inc P t) := by
  have := confLogger_run P n t s (some (.bool true)) (fun l => { l with level := (P.logger t).level.getD l.level }) (fun s => by
    show (do let _ ← (do commonConfig (setW P) n (.self, .log t, .lE t, some (.bool true)); return Z.none : M S Z Z) : M S Z Unit) s = _
    simp only [bind_run, commonInc_run, pure_run])
  show (do let _ ← (do confLogger (setW1 P n) (.self, .str t, .lE t, some (.bool true)); return Z.none : M S Z Z) : M S Z Unit) s = _
  simp only [bind_run, this, pure_run]; rfl
theorem rootPart_run (P : Conf) (n : Nat) (f : Z → M S Z Unit) (hf : ∀ s, f .rE s = (.ok (), s)) (s : S) : rootPart (setW2 P n) .conf f s = (.ok (), s) := by
  have h1 : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "root", (setW2 P n).none] s = (.ok (if P.root then .rE else .none), s) := rfl
  have t0 : (setW2 P n).truth .none s = (.ok false, s) := rfl
  have t1 : (setW2 P n).truth .rE s = (.ok true, s) := rfl
  unfold rootPart part
  simp only [bind_run, h1]
  cases P.root with
  | false => simp only [Bool.false_eq_true, ite_false, t0, ite_run, pure_run]
  | true => simp only [ite_true, t1, ite_run]; exact tryX_ok (hf s)
/-- The state after the incremental configuration -/
theorem incremental_run (P : Conf) (n : Nat) (s : S) (hh : ∀ t ∈ P.handlers, t ∈ s.hnames) (h1 : P.handlers.length < n) (h2 : P.loggers.length < n) :
    incremental (setW2 P n) n .self .conf .noD s = (.ok (), { P.loggers.foldl (S.inc P) (P.handlers.foldl (S.lev P) s) with it := [] }) := by
  have c1 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "handlers", .noD] s = (.ok .hD, s) := rfl
  have c2 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "loggers", .noD] s = (.ok .lD, s) := rfl
  have i1 (s : S) : (setW2 P n).call "iter(_)" [.hD] s = (.ok .iter, { s with it := P.handlers }) := rfl
  have i2 (s : S) : (setW2 P n).call "iter(_)" [.lD] s = (.ok .iter, { s with it := P.loggers }) := rfl
  have nh (s : S) : now (setW2 P n) "logging._handlers" s = (.ok .hTab, s) := rfl
  have ih (t : T) (s : S) : isIn (setW2 P n) (.str t) .hTab s = (.ok (decide (t ∈ s.hnames)), s) := rfl
  have lE (t : T) (s : S) : idx (setW2 P n) .lD (.str t) s = (.ok (.lE t), s) := rfl
  have keep (t : T) (s : S) : (s.lev P t).hnames = s.hnames := by unfold S.lev; split <;> (try split) <;> rfl
  have L1 := names_run P (setW2 P n) (S.lev P) (fun _ name => do if (← isIn (setW2 P n) name (← now (setW2 P n) "logging._handlers")) = false then Lg.failF (setW2 P n) "ValueError" "No handler found with name %r" name else newLevel (setW2 P n) .hD name)
    (fun s' => s'.hnames = s.hnames) (· ∈ s.hnames) (fun _ => rfl) (fun s l => by funext t; unfold S.lev; split <;> (try split) <;> rfl)
    (fun s' t h _ => (keep t s').trans h) (fun _ _ h => h) (fun s' t h r => by
      refine (bind_ok (nh s')).trans ((bind_ok (ih t s')).trans ?_)
      rw [h, decide_eq_true r]; exact newLevel_run P n t s') P.handlers n s h1 hh rfl
  have L2 := names_run P (setW2 P n) (S.inc P) (fun _ name => orBad (setW2 P n) (do do_ (setW2 P n) "_.configure_logger(_, _, _)" [.self, name, ← idx (setW2 P n) .lD name, (setW2 P n).bool true]) "Unable to configure logger %r" name)
    (fun _ => True) (fun _ => True) (fun _ => rfl) (fun s l => by funext t; unfold S.inc S.get; split <;> (try split) <;> rfl)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun s' t _ _ => by
      unfold orBad; exact tryX_ok ((bind_ok (lE t s')).trans (incLogger_run P n t s'))) P.loggers n { P.handlers.foldl (S.lev P) s with it := [] } h2 (fun _ _ => trivial) trivial
  have fi : ∀ (l : List T) (s : S), { l.foldl (S.inc P) { s with it := [] } with it := [] } = { l.foldl (S.inc P) s with it := [] } := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons t l ih =>
      intro s
      have : S.inc P { s with it := [] } t = { S.inc P s t with it := [] } := by unfold S.inc S.get; split <;> (try split) <;> rfl
      rw [List.foldl_cons, this, ih]; rfl
  unfold incremental
  refine (bind_ok (c1 s)).trans ((bind_ok ((over_ok (i1 s)).trans L1)).trans ((bind_ok (c2 _)).trans ((bind_ok ((over_ok (i2 _)).trans L2)).trans ?_)))
  rw [fi]
  exact rootPart_run P n _ (fun _ => rfl) _
theorem lev_fold (P : Conf) : ∀ (l : List T) (s : S), (l.foldl (S.lev P) s).names = s.names ∧ (l.foldl (S.lev P) s).ls = s.ls ∧ (l.foldl (S.lev P) s).hnames = s.hnames ∧
    ∀ t, (l.foldl (S.lev P) s).hlev t = if t ∈ l then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t
  | [], s => ⟨rfl, rfl, rfl, fun t => by simp⟩
  | x :: l, s => by
    obtain ⟨a, b, c, d⟩ := lev_fold P l (s.lev P x)
    have e : (s.lev P x).names = s.names ∧ (s.lev P x).ls = s.ls ∧ (s.lev P x).hnames = s.hnames := by unfold S.lev; split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨a.trans e.1, b.trans e.2.1, c.trans e.2.2, fun t => ?_⟩
    have f : (s.lev P x).hlev t = if t = x then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t := by
      unfold S.lev
      by_cases h : t = x
      · subst h; cases (P.handler t).level with
        | none => simp
        | some i => by_cases h : i = 0 <;> simp [h, upd]
      · cases (P.handler x).level with
        | none => simp [h]
        | some i => by_cases h' : i = 0 <;> simp [h, h', upd]
    rw [List.foldl_cons, d t, f]
    by_cases h : t = x
    · subst h; cases (P.handler t).level with
      | none => simp
      | some i => by_cases h : i = 0 <;> simp [h]
    · simp [h]
/-- What `getLogger` gives for the name -/
def S.old (s : S) (t : T) : Log := if t ∈ s.names ∧ (s.ls t).ph = false then s.ls t else {}
theorem get_ls (s : S) (t x : T) : (s.get t).ls x = if x = t then s.old t else s.ls x := by
  unfold S.get S.old upd
  by_cases h : t ∈ s.names <;> by_cases h' : (s.ls t).ph = true <;> by_cases e : x = t <;> simp_all
theorem get_names (s : S) (t x : T) : x ∈ (s.get t).names ↔ x ∈ s.names ∨ x = t := by
  unfold S.get
  by_cases h : t ∈ s.names <;> by_cases h' : (s.ls t).ph = true <;> simp [h, h'] <;> (intro e; subst e; exact h)
theorem get_rest (s : S) (t : T) : (s.get t).hnames = s.hnames ∧ (s.get t).hlev = s.hlev ∧ (s.get t).ex = s.ex ∧ (s.get t).ch = s.ch := by unfold S.get; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem on_on (e : Ent) (l : Log) : e.on (e.on l) = e.on l := by unfold Ent.on; cases e.level <;> cases e.prop <;> rfl
theorem inc_fold (P : Conf) : ∀ (l : List T) (s : S), (∀ t, t ∈ (l.foldl (S.inc P) s).names ↔ t ∈ s.names ∨ t ∈ l) ∧ (l.foldl (S.inc P) s).hnames = s.hnames ∧ (l.foldl (S.inc P) s).hlev = s.hlev ∧
    ∀ t, (l.foldl (S.inc P) s).ls t = if t ∈ l then (P.logger t).on (s.old t) else s.ls t
  | [], s => ⟨fun t => by simp, rfl, rfl, fun t => by simp⟩
  | x :: l, s => by
    obtain ⟨a, b, c, d⟩ := inc_fold P l (s.inc P x)
    have r := get_rest s x
    refine ⟨fun t => ?_, b.trans r.1, c.trans r.2.1, fun t => ?_⟩
    · rw [List.foldl_cons, a t]; show (t ∈ (s.get x).names ∨ _) ↔ _; rw [get_names]; simp [or_assoc]
    · have ls : (s.inc P x).ls t = if t = x then (P.logger t).on (s.old t) else s.ls t := by
        show upd _ _ _ t = _; unfold upd
        by_cases h : t = x
        · subst h; simp [get_ls]
        · simp [h, get_ls]
      rw [List.foldl_cons, d t]
      by_cases h : t = x
      · subst h
        have o : (s.inc P t).old t = (P.logger t).on (s.old t) := by
          have hn : t ∈ (s.inc P t).names := (get_names s t t).2 (.inr rfl)
          have hp : ((P.logger t).on (s.old t)).ph = false := by
            show (s.old t).ph = false
            unfold S.old; split
            · rename_i h; exact h.2
            · rfl
          have ls : (s.inc P t).ls t = (P.logger t).on (s.old t) := by rw [ls, if_pos rfl]
          unfold S.old; rw [if_pos ⟨hn, by rw [ls]; exact hp⟩]; exact ls
        by_cases hl : t ∈ l
        · rw [if_pos hl, if_pos (by simp), o, on_on]
        · rw [if_neg hl, if_pos (by simp), ls, if_pos rfl]
      · have o : (s.inc P x).old t = s.old t := by
          unfold S.old; rw [ls, if_neg h]
          have : t ∈ (s.inc P x).names ↔ t ∈ s.names := by show t ∈ (s.get x).names ↔ _; rw [get_names]; simp [h]
          simp only [this]
        by_cases hl : t ∈ l
        · rw [if_pos hl, if_pos (by simp [hl]), o]
        · rw [if_neg hl, if_neg (by simp [h, hl]), ls, if_neg h]
/-- For any loggers and handlers and any incremental configuration that names only known handlers: a handler that is named gets the level of its entry, if there is one and it is not 0, and each other handler keeps its level. A logger that is named (a new one if there was none) gets the level and `propagate` of its entry, if they are there, and is enabled;
its handlers and filters stay. Every other logger is as it was, and there are no other new ones. -/
def IncrementalLaw : Prop := ∀ (P : Conf) (n : Nat) (s : S), (∀ t ∈ P.handlers, t ∈ s.hnames) → P.handlers.length < n → P.loggers.length < n → ∃ s', incremental (setW2 P n) n .self .conf .noD s = (.ok (), s') ∧
  s'.hnames = s.hnames ∧ (∀ t, s'.hlev t = if t ∈ P.handlers then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t) ∧
  (∀ t, t ∈ s'.names ↔ t ∈ s.names ∨ t ∈ P.loggers) ∧
  ∀ t, s'.ls t = if t ∈ P.loggers then { s.old t with level := (P.logger t).level.getD (s.old t).level, prop := (P.logger t).prop.getD (s.old t).prop, off := false } else s.ls t
theorem incrementalLaw_proven : IncrementalLaw := fun P n s hh h1 h2 => by
  obtain ⟨a, b, c, d⟩ := lev_fold P P.handlers s
  obtain ⟨a', b', c', d'⟩ := inc_fold P P.loggers (P.handlers.foldl (S.lev P) s)
  refine ⟨_, incremental_run P n s hh h1 h2, b'.trans c, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · show (P.loggers.foldl (S.inc P) (P.handlers.foldl (S.lev P) s)).hlev t = _; rw [c', d t]
  · rw [a' t, a]
  · rw [d' t]; have : (P.handlers.foldl (S.lev P) s).old t = s.old t := by unfold S.old; rw [a, b]
    rw [this, b]; rfl
/-- What the documentation says: an incremental configuration changes nothing of a logger but its level and `propagate`. -/
def IncrementalOnly : Prop := ∀ (P : Conf) (n : Nat) (s s' : S), (∀ t ∈ P.handlers, t ∈ s.hnames) → P.handlers.length < n → P.loggers.length < n → incremental (setW2 P n) n .self .conf .noD s = (.ok (), s') →
  ∀ t ∈ s.names, (s.ls t).ph = false → s'.ls t = { s.ls t with level := (s'.ls t).level, prop := (s'.ls t).prop }
/-- A disabled logger that the incremental configuration names is enabled. -/
theorem incrementalOnly_refuted : ¬IncrementalOnly := fun H => by
  let P : Conf := ⟨[], fun _ => {}, [[97]], fun _ => {}, false, true, fun _ l => l⟩
  let s : S := { names := [[97]], ls := fun _ => { off := true } }
  obtain ⟨s', e, -, -, -, h⟩ := incrementalLaw_proven P 5 s (by simp [P]) (by simp [P]) (by simp [P])
  have := H P 5 s s' (by simp [P]) (by simp [P]) (by simp [P]) e [97] (by simp [s]) rfl
  rw [h] at this
  exact absurd (congrArg Log.off this) (by simp [P, s, S.old])
end PyLean.TextLibs.Lf
