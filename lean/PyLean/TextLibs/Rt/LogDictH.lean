import PyLean.TextLibs.Rt.LogErr

/-! `DictConfigurator.configure_handler` (Lib/logging/config.py:769-901) on an actual dict -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Dh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Rt.Li (E get_none Out1 out_bad out_bind keyE dput get_dput)

/-- A value: None, a text, or any other object by its number -/
inductive V
  | none
  | s (v : T)
  | o (n : Nat)
  deriving DecidableEq, Repr
abbrev D := List (T × V)
/-- Which of the classes with special arguments a class is under: MemoryHandler, QueueHandler, SMTPHandler, SysLogHandler or none of them -/
inductive Kind | mem | queue | smtp | syslog | other
  deriving DecidableEq, Repr
/-- The factory: a callable, or `functools.partial(self._configure_queue_handler, klass)` -/
inductive Fac
  | call (v : V)
  | queueH (v : V)
  deriving DecidableEq, Repr
/-- What is done to the new handler: `setFormatter`, `setLevel`, `add_filters`, `setattr` -/
inductive Act
  | fmt (v : V)
  | level (v : V)
  | filters (v : V)
  | attr (n : T) (v : V)
  deriving DecidableEq, Repr
/-- What is outside -/
structure W where
  /-- The dict is a ConvertingDict, as from dictConfig: its pop gives None for a key that is not there (:349-351) -/
  conv : Bool
  /-- bool(v) -/
  truth : V → Bool
  repr : V → T
  /-- The members of a tuple, also of a subclass; none for what is no tuple -/
  tup : V → Option (List V)
  /-- `self.config['formatters'][v]`, `self.config['handlers'][v]` -/
  fmtAt : V → Except E V
  handAt : V → Except E V
  isHandler : V → Bool
  /-- `self.resolve(v)`, `self.configure_custom(dict(v))`, `v()`, `self.as_tuple(v)`, `logging._checkLevel(v)` -/
  resolve : V → Except E V
  custom : V → Except E V
  call0 : V → Except E V
  tuple : V → V
  level : V → Except E V
  callable : V → Bool
  /-- none for what is no class -/
  kind : V → Option Kind
  isType : V → Bool
  isListener : V → Bool
  isDict : V → Bool
  /-- `'()' in v` -/
  parens : V → Bool
  queueLike : V → Bool
  /-- The members that an iterable gives, and what it, or `iter`, raises after them; and a list as a value -/
  items : V → List V × Option E
  list : List V → V
  /-- `v.items()` for the value of '.' -/
  props : V → List (T × V)
  ident : T → Bool
  make : Fac → D → Except E Nat
  act : Nat → Act → Except E Unit

def get (k : T) (d : D) : Option V := Li.get k d
def del (k : T) (d : D) : D := d.filter fun p => p.1 ≠ k
def err (c : String) (t : T) : E := ⟨c, t⟩
def noClass : E := err "TypeError" (cs "issubclass() arg 1 must be a class")
/-- `config.update(config_copy)` -/
def update (d : D) (e : D) : D := e.foldl (fun d p => dput p.1 p.2 d) d
abbrev R (α : Type) := Except E α × D
def bnd (r : R α) (f : α → D → R β) : R β := match r with | (.ok a, d) => f a d | (.error e, d) => (.error e, d)
@[simp] theorem bnd_ok (a : α) (d : D) (f : α → D → R β) : bnd (.ok a, d) f = f a d := rfl
@[simp] theorem bnd_err (e : E) (d : D) (f : α → D → R β) : bnd (.error e, d) f = (.error e, d) := rfl
/-- `raise c('p%r' % v)`: a tuple v is the row of the operands, so that one with one member shows the member, and any other is a TypeError of its own (Objects/unicode_format.c:105-114, 1089-1099) -/
def pct (w : W) (c : String) (p : T) (v : V) : E := match w.tup v with
  | none => err c (p ++ w.repr v)
  | some [x] => err c (p ++ w.repr x)
  | some [] => err "TypeError" (cs "not enough arguments for format string (got 0)")
  | some l => err "TypeError" (cs "not all arguments converted during string formatting (required 1, got " ++ cs (toString l.length) ++ cs ")")
def badF (w : W) (v : V) : E := pct w "ValueError" (cs "Unable to set formatter ") v
def badT (w : W) (v : V) : E := pct w "ValueError" (cs "Unable to set target handler ") v
def badQ (w : W) (v : V) : E := pct w "TypeError" (cs "Invalid queue specifier ") v
def badL (w : W) (v : V) : E := pct w "TypeError" (cs "Invalid listener specifier ") v
def badH (w : W) (v : V) : E := pct w "ValueError" (cs "Unable to set required handler ") v
/-- `valid_ident(k)` (:298-302) -/
def badI (w : W) (k : T) : E := err "ValueError" (cs "Not a valid Python identifier: " ++ w.repr (.s k))
def unbound : E := err "UnboundLocalError" (cs "cannot access local variable 'hn' where it is not associated with a value")

/-- `if 'flushLevel' in config` and `if 'target' in config` (:799-813) -/
def memPart (w : W) (copy d : D) : R Unit :=
  bnd (match get (cs "flushLevel") d with
    | some v => match w.level v with | .ok n => (.ok (), dput (cs "flushLevel") n d) | .error e => (.error e, d)
    | none => (.ok (), d)) fun _ d =>
  match get (cs "target") d with
  | none => (.ok (), d)
  | some tn => match w.handAt tn with
    | .error _ => (.error (badT w tn), d)
    | .ok th => if w.isHandler th = false then (.error (badT w tn), update d copy) else (.ok (), dput (cs "target") th d)
/-- `for hn in config['handlers']: ...` (:857-863) -/
def reqLoop (w : W) (copy d : D) : List V → List V → R (List V)
  | [], hl => (.ok hl, d)
  | hn :: r, hl => match w.handAt hn with
    | .error _ => (.error (badH w hn), d)
    | .ok h => if w.isHandler h = false then (.error (badH w hn), update d copy) else reqLoop w copy d r (hl ++ [h])
/-- `queue` (:819-833) -/
def queueA (w : W) (d : D) : R Unit := match get (cs "queue") d with
    | none => (.ok (), d)
    | some q => match q with
      | .s t => (match w.resolve q with
        | .error e => (.error e, d)
        | .ok c => if w.callable c = false then (.error (badQ w q), d) else match w.call0 c with | .error e => (.error e, d) | .ok v => (.ok (), dput (cs "queue") v d))
      | q => if w.isDict q = true then
          (if w.parens q = false then (.error (badQ w q), d) else match w.custom q with | .error e => (.error e, d) | .ok v => (.ok (), dput (cs "queue") v d))
        else if w.queueLike q = false then (.error (badQ w q), d) else (.ok (), d)
/-- `listener` (:835-854) -/
def queueB (w : W) (d : D) : R Unit := match get (cs "listener") d with
    | none => (.ok (), d)
    | some l => if w.isType l = true then (if w.isListener l = false then (.error (badL w l), d) else (.ok (), d)) else
      bnd (match l with
        | .s t => (match w.resolve l with
          | .error e => (.error e, d)
          | .ok c => if w.isType c = true ∧ w.isListener c = false then (.error (badL w l), d) else (.ok c, d))
        | l => if w.isDict l = true then
            (if w.parens l = false then (.error (badL w l), d) else match w.custom l with | .error e => (.error e, d) | .ok v => (.ok v, d))
          else (.error (badL w l), d)) fun c d =>
      if w.callable c = false then (.error (badL w l), d) else (.ok (), dput (cs "listener") c d)
/-- `handlers` (:855-866) -/
def queueC (w : W) (copy d : D) : R Unit := match get (cs "handlers") d with
  | none => (.ok (), d)
  | some v => bnd (reqLoop w copy d (w.items v).1 []) fun hl d => match (w.items v).2 with
    | some _ => (.error (match (w.items v).1.getLast? with | none => unbound | some hn => badH w hn), d)
    | none => (.ok (), dput (cs "handlers") (w.list hl) d)
def queuePart (w : W) (copy d : D) : R Unit := bnd (queueA w d) fun _ d => bnd (queueB w d) fun _ d => queueC w copy d
/-- `config.pop('class')`: its value, or none for the KeyError -/
def clsOf (w : W) (d : D) : Option V := match get (cs "class") d with | some v => some v | none => if w.conv = true then some .none else none
/-- The class and what its kind asks for (:792-876) -/
def classPart (w : W) (copy d : D) : R Fac := match clsOf w d with
  | none => (.error (keyE (cs "class")), d)
  | some cname =>
    let d := del (cs "class") d
    match (if w.callable cname = true then .ok cname else w.resolve cname) with
    | .error e => (.error e, d)
    | .ok klass => match w.kind klass with
      | none => (.error noClass, d)
      | some .mem => bnd (memPart w copy d) fun _ d => (.ok (.call klass), d)
      | some .queue => bnd (queuePart w copy d) fun _ d => (.ok (.queueH klass), d)
      | some .smtp => (match get (cs "mailhost") d with | some v => (.ok (.call klass), dput (cs "mailhost") (w.tuple v) d) | none => (.ok (.call klass), d))
      | some .syslog => (match get (cs "address") d with | some v => (.ok (.call klass), dput (cs "address") (w.tuple v) d) | none => (.ok (.call klass), d))
      | some .other => (.ok (.call klass), d)
/-- `s in t` -/
def isIn (s : T) : T → Bool
  | [] => s = []
  | c :: r => s.isPrefixOf (c :: r) || isIn s r
/-- `result = factory(**kwargs)` with the second try for `strm` (:878-896) -/
def build (w : W) (f : Fac) (kw : D) : Except E Nat := match w.make f kw with
  | .ok n => .ok n
  | .error e => if e.cls = "TypeError" then
      (if isIn (cs "'stream'") e.arg = false then .error e else match get (cs "stream") kw with
        | none => .error (keyE (cs "stream"))
        | some v => w.make f (dput (cs "strm") v (del (cs "stream") kw)))
    else .error e
def acts (w : W) (n : Nat) (d : D) : List Act → R Unit
  | [] => (.ok (), d)
  | a :: r => match w.act n a with | .error e => (.error e, d) | .ok () => acts w n d r
/-- `configure_handler(self, config)`: the number of the handler, and the dict as it is left -/
def configureHandler (w : W) (config : D) : R Nat :=
  let copy := config
  let f := (get (cs "formatter") config).getD .none
  let d := del (cs "formatter") config
  bnd (if w.truth f = true then (match w.fmtAt f with | .ok v => (.ok v, d) | .error _ => (.error (badF w f), d)) else (.ok f, d)) fun formatter d =>
  let level := (get (cs "level") d).getD .none
  let d := del (cs "level") d
  let filters := (get (cs "filters") d).getD .none
  let d := del (cs "filters") d
  bnd (match get (cs "()") d with
    | some c => let d := del (cs "()") d; if w.callable c = false then (match w.resolve c with | .ok c => (.ok (.call c), d) | .error e => (.error e, d)) else (.ok (.call c), d)
    | none => classPart w copy d) fun factory d =>
  bnd (match d.find? fun p => p.1 ≠ cs "." ∧ w.ident p.1 = false with
    | some p => (.error (badI w p.1), d)
    | none => (build w factory (d.filter fun p => p.1 ≠ cs "."), d)) fun n d =>
  bnd (if w.truth formatter = true then acts w n d [.fmt formatter] else (.ok (), d)) fun _ d =>
  bnd (if level ≠ .none then (match w.level level with | .ok v => acts w n d [.level v] | .error e => (.error e, d)) else (.ok (), d)) fun _ d =>
  bnd (if w.truth filters = true then acts w n d [.filters filters] else (.ok (), d)) fun _ d =>
  let props := (get (cs ".") d).getD .none
  let d := del (cs ".") d
  bnd (if w.truth props = true then acts w n d ((w.props props).map fun p => .attr p.1 p.2) else (.ok (), d)) fun _ d => (.ok n, d)

/-! ### What it does -/
/-- The factory that a dict asks for, and the kind of its class: '()' goes before class -/
def factoryOf (w : W) (c : D) : Except E (Fac × Kind) := match get (cs "()") c with
  | some v => (if w.callable v = true then .ok v else w.resolve v).map fun f => (.call f, .other)
  | none => match clsOf w c with
    | none => .error (keyE (cs "class"))
    | some v => match (if w.callable v = true then .ok v else w.resolve v) with
      | .error e => .error e
      | .ok k => match w.kind k with | none => .error noClass | some .queue => .ok (.queueH k, .queue) | some x => .ok (.call k, x)
/-- A handler that has been made already under this name -/
def ready (w : W) (v : V) : Option V := match w.handAt v with | .ok h => if w.isHandler h = true then some h else none | .error _ => none
def convQueue (w : W) (v : V) : Except E V := match v with
  | .s _ => w.resolve v >>= fun c => if w.callable c = true then w.call0 c else .error (badQ w v)
  | _ => if w.isDict v = true then (if w.parens v = true then w.custom v else .error (badQ w v)) else if w.queueLike v = true then .ok v else .error (badQ w v)
def isText : V → Bool | .s _ => true | _ => false
def convListener (w : W) (v : V) : Except E V :=
  if w.isType v = true then (if w.isListener v = true then .ok v else .error (badL w v)) else
  (match v with
    | .s _ => w.resolve v
    | _ => if w.isDict v = true ∧ w.parens v = true then w.custom v else .error (badL w v)) >>= fun c =>
  if w.callable c = true ∧ (isText v && w.isType c && !w.isListener c) = false then .ok c else .error (badL w v)
def convHands (w : W) (v : V) : Except E V := match (w.items v).1.find? fun h => ready w h = none with
  | some h => .error (badH w h)
  | none => match (w.items v).2, (w.items v).1.getLast? with
    | none, _ => .ok (w.list ((w.items v).1.filterMap (ready w)))
    | some _, none => .error unbound
    | some _, some h => .error (badH w h)
/-- The arguments that are looked at for a kind of class, in their order, with what the class gets for them -/
def special (w : W) : Kind → List (T × (V → Except E V))
  | .mem => [(cs "flushLevel", w.level), (cs "target", fun v => match ready w v with | some h => .ok h | none => .error (badT w v))]
  | .queue => [(cs "queue", convQueue w), (cs "listener", convListener w), (cs "handlers", convHands w)]
  | .smtp => [(cs "mailhost", fun v => .ok (w.tuple v))]
  | .syslog => [(cs "address", fun v => .ok (w.tuple v))]
  | .other => []
def bad (x : Except E α) : List E := match x with | .error e => [e] | .ok _ => []
/-- 1. The formatter, if one is asked for -/
def fmtV (c : D) : V := (get (cs "formatter") c).getD .none
def fmE (w : W) (c : D) : List E := if w.truth (fmtV c) = true then (match w.fmtAt (fmtV c) with | .ok _ => [] | .error _ => [badF w (fmtV c)]) else []
/-- 3. The special arguments of the kind of the class -/
def convE (sp : List (T × (V → Except E V))) (c : D) : List E := sp.flatMap fun p => match get p.1 c with | none => [] | some v => bad (p.2 v)
/-- An argument as the factory gets it -/
def conv (sp : List (T × (V → Except E V))) (p : T × V) : T × V := match sp.find? fun q => q.1 = p.1 with | some q => (match q.2 p.2 with | .ok v => (p.1, v) | .error _ => p) | none => p
def taken (c : D) : List T := [cs "formatter", cs "level", cs "filters", if (get (cs "()") c).isSome then cs "()" else cs "class"]
def kwOf (sp : List (T × (V → Except E V))) (c : D) : D := (c.filter fun p => p.1 ∉ taken c ∧ p.1 ≠ cs ".").map (conv sp)
/-- 4. Names of arguments that are no identifiers -/
def idE (w : W) (c : D) : List E := (c.filter fun p => p.1 ∉ taken c ∧ p.1 ≠ cs "." ∧ w.ident p.1 = false).map fun p => badI w p.1
/-- 5. What is done to the new handler, one after the other: the formatter, the level, the filters, the attributes under '.' -/
def actE (w : W) (n : Nat) (c : D) : List E :=
  let fm := if w.truth (fmtV c) = true then (w.fmtAt (fmtV c)).toOption.getD .none else fmtV c
  let lv := (get (cs "level") c).getD .none
  let fl := (get (cs "filters") c).getD .none
  let pr := (get (cs ".") c).getD .none
  (if w.truth fm = true then bad (w.act n (.fmt fm)) else []) ++ (if lv ≠ .none then bad (w.level lv >>= fun v => w.act n (.level v)) else []) ++
  (if w.truth fl = true then bad (w.act n (.filters fl)) else []) ++ (if w.truth pr = true then (w.props pr).flatMap fun p => bad (w.act n (.attr p.1 p.2)) else [])
/-- The first error of l, or the value -/
def first (l : List E) (x : Except E α) : Except E α := match l.head? with | some e => .error e | none => x
abbrev Fn := W → D → R Nat
/-- `configure_handler(config)`. The outcome: the formatter is looked up, the factory is found, the special arguments of its kind are looked at in their order, the names of the other arguments are checked, the factory is called with all of them ('.' is left out), and the new handler is set up; the first error of these is raised, else the handler is returned. And if a handler that is named as a target or in handlers is there but has not been made yet, config has all it had, so that the call can be made again. -/
def ConfigureHandlerLaw (f : Fn) : Prop := ∀ (w : W) (c : D), (c.map (·.1)).Nodup →
  (f w c).1 = first (fmE w c) (factoryOf w c >>= fun p => first (convE (special w p.2) c ++ idE w c) (build w p.1 (kwOf (special w p.2) c) >>= fun n => first (actE w n c) (.ok n))) ∧
  (fmE w c = [] → ∀ fac, factoryOf w c = .ok (fac, .mem) → (∀ v, get (cs "flushLevel") c = some v → bad (w.level v) = []) → ∀ v h, get (cs "target") c = some v → w.handAt v = .ok h → w.isHandler h = false → ∀ k, get k (f w c).2 = get k c) ∧
  (fmE w c = [] → ∀ fac, factoryOf w c = .ok (fac, .queue) → convE [(cs "queue", convQueue w), (cs "listener", convListener w)] c = [] → ∀ v x h, get (cs "handlers") c = some v → ((w.items v).1.find? fun h => ready w h = none) = some x → w.handAt x = .ok h → ∀ k, get k (f w c).2 = get k c)

/-! ### Proof -/
def step (p : T × (V → Except E V)) (d : D) : R Unit := match get p.1 d with
  | none => (.ok (), d)
  | some v => match p.2 v with | .ok x => (.ok (), dput p.1 x d) | .error e => (.error e, d)
def steps : List (T × (V → Except E V)) → D → R Unit
  | [], d => (.ok (), d)
  | p :: r, d => bnd (step p d) fun _ d => steps r d
def Same (a b : R α) : Prop := a.1 = b.1 ∧ ∀ x, a.1 = .ok x → a.2 = b.2
theorem Same.rfl' (a : R α) : Same a a := ⟨rfl, fun _ _ => rfl⟩
theorem Same.eq {a b : R α} (h : a = b) : Same a b := h ▸ Same.rfl' a
theorem Same.bnd {a b : R α} {f g : α → D → R β} (h : Same a b) (k : ∀ x d, Same (f x d) (g x d)) : Same (bnd a f) (bnd b g) := by
  obtain ⟨x, d⟩ := a; obtain ⟨y, e⟩ := b
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1; subst h1
  cases x with
  | ok a => have := h2 a rfl; dsimp only at this; subst this; exact k a d
  | error e => exact ⟨rfl, fun x h => by cases h⟩
theorem dput_same (k : T) (v : V) (d : D) (h : get k d = some v) : dput k v d = d := by
  induction d with
  | nil => cases h
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    unfold get at h ih
    by_cases e : m = k
    · simp [Li.get, e] at h; simp [dput, e, h]
    · simp [Li.get, e] at h; simp [dput, e, ih h]
theorem get_keys (k : T) (d : D) : get k d = none ↔ k ∉ d.map (·.1) := get_none k d
theorem get_mem {k : T} {v : V} {d : D} (nd : (d.map (·.1)).Nodup) (h : (k, v) ∈ d) : get k d = some v := by
  induction d with
  | nil => cases h
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    rw [List.map_cons, List.nodup_cons] at nd
    unfold get Li.get
    rcases List.mem_cons.1 h with e | h
    · cases e; rw [if_pos rfl]
    · rw [if_neg (fun e => nd.1 (by show m ∈ _; rw [e]; exact List.mem_map.2 ⟨_, h, rfl⟩))]; exact ih nd.2 h
/-- A key that is there gets another value in its place. -/
theorem dput_map (k : T) (v : V) (d : D) (nd : (d.map (·.1)).Nodup) (h : get k d ≠ none) : dput k v d = d.map fun p => if p.1 = k then (p.1, v) else p := by
  induction d with
  | nil => exact absurd rfl h
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    rw [List.map_cons, List.nodup_cons] at nd
    unfold get Li.get at h
    by_cases e : m = k
    · subst e
      have : r.map (fun p => if p.1 = m then (p.1, v) else p) = r := by
        conv => rhs; rw [← List.map_id r]
        apply List.map_congr_left; intro q hq
        rw [if_neg (fun e => nd.1 (by show m ∈ _; rw [← e]; exact List.mem_map.2 ⟨_, hq, rfl⟩))]; rfl
      simp only [dput, if_true, List.map_cons, this]
    · rw [if_neg e] at h; simp only [dput, if_neg e, List.map_cons]; rw [ih nd.2 h]
theorem dput_keys (k : T) (v : V) (d : D) (h : get k d ≠ none) : (dput k v d).map (·.1) = d.map (·.1) := by
  induction d with
  | nil => exact absurd rfl h
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    unfold get Li.get at h
    by_cases e : m = k
    · simp [dput, e]
    · rw [if_neg e] at h; simp only [dput, if_neg e, List.map_cons]; rw [ih h]
theorem conv_key (sp : List (T × (V → Except E V))) (p : T × V) : (conv sp p).1 = p.1 := by unfold conv; split <;> first | rfl | (split <;> rfl)
theorem steps_ok (sp : List (T × (V → Except E V))) (hs : (sp.map (·.1)).Nodup) (d : D) (nd : (d.map (·.1)).Nodup) :
    Out1 (steps sp d).1 (convE sp d) ∧ (convE sp d = [] → (steps sp d).2 = d.map (conv sp)) := by
  induction sp generalizing d with
  | nil => exact ⟨⟨_, rfl⟩, fun _ => by show d = _; conv => lhs; rw [← List.map_id d]
                                        apply List.map_congr_left; intro p _; rfl⟩
  | cons p r ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    unfold steps step
    have ce : convE (p :: r) d = (match get p.1 d with | none => [] | some v => bad (p.2 v)) ++ convE r d := by unfold convE; rw [List.flatMap_cons]
    rw [ce]
    have other : ∀ q ∈ d, q.1 ≠ p.1 → conv (p :: r) q = conv r q := fun q _ hq => by unfold conv; rw [List.find?_cons, show decide (p.1 = q.1) = false by simpa using Ne.symm hq]
    cases g : get p.1 d with
    | none =>
      obtain ⟨i1, i2⟩ := ih hs.2 d nd
      refine ⟨by simpa using i1, fun h => ?_⟩
      rw [List.nil_append] at h
      show (steps r d).2 = _
      rw [i2 h]; apply List.map_congr_left; intro q hq
      exact (other q hq fun e => (get_keys p.1 d).1 g (List.mem_map.2 ⟨q, hq, e⟩)).symm
    | some v =>
      dsimp only
      cases pv : p.2 v with
      | error e => exact ⟨rfl, fun h => by cases h⟩
      | ok x =>
        have gn : get p.1 d ≠ none := by rw [g]; simp
        obtain ⟨i1, i2⟩ := ih hs.2 (dput p.1 x d) (by rw [dput_keys _ _ _ gn]; exact nd)
        have cr : convE r (dput p.1 x d) = convE r d := by
          unfold convE; rw [List.flatMap_def, List.flatMap_def]; congr 1; apply List.map_congr_left; intro q hq
          have : get q.1 (dput p.1 x d) = get q.1 d := by unfold get; rw [get_dput, if_neg fun e => hs.1 (List.mem_map.2 ⟨q, hq, e.symm⟩)]
          rw [this]
        rw [cr] at i1 i2
        refine ⟨i1, fun h => ?_⟩
        show (steps r (dput p.1 x d)).2 = _
        rw [i2 h, dput_map _ _ _ nd gn, List.map_map]; apply List.map_congr_left; intro q hq
        show conv r (if q.1 = p.1 then (q.1, x) else q) = _
        by_cases e : q.1 = p.1
        · rw [if_pos e]
          have qv : q.2 = v := by have := get_mem nd (show (q.1, q.2) ∈ d from hq); rw [e, g] at this; exact (Option.some.inj this).symm
          have nr : r.find? (fun y => decide (y.1 = q.1)) = none := List.find?_eq_none.2 fun y hy => by simpa using fun h => hs.1 (List.mem_map.2 ⟨y, hy, h.trans e⟩)
          unfold conv; rw [List.find?_cons, show decide (p.1 = q.1) = true by simpa using e.symm]
          dsimp only; rw [nr, qv, pv]
        · rw [if_neg e]; exact (other q hq e).symm
theorem same_step_bnd {a : R Unit} {p : T × (V → Except E V)} {r : List (T × (V → Except E V))} {d : D} {f : Unit → D → R Unit} (h : Same a (step p d)) (k : ∀ d, Same (f () d) (steps r d)) : Same (bnd a f) (steps (p :: r) d) := Same.bnd h fun _ d => k d
theorem steps_one (p : T × (V → Except E V)) (d : D) : steps [p] d = step p d := by
  unfold steps; cases h : step p d with
  | mk r e => cases r with
    | ok _ => rfl
    | error _ => rfl
theorem mem_same (w : W) (copy d : D) : Same (memPart w copy d) (steps (special w .mem) d) := by
  unfold memPart special
  refine same_step_bnd ?_ fun d => ?_
  · unfold step; dsimp only
    cases get (cs "flushLevel") d with
    | none => exact Same.rfl' _
    | some v => dsimp only; cases w.level v <;> exact Same.rfl' _
  · rw [steps_one]; unfold step; dsimp only
    cases get (cs "target") d with
    | none => exact Same.rfl' _
    | some v =>
      unfold ready; dsimp only
      cases w.handAt v with
      | error e => exact Same.rfl' _
      | ok h => dsimp only; cases w.isHandler h
                · exact ⟨rfl, fun x h => by cases h⟩
                · exact Same.rfl' _
theorem req_eq (w : W) (copy d : D) (l hl : List V) : Same (reqLoop w copy d l hl) (match l.find? fun h => ready w h = none with | some h => .error (badH w h) | none => .ok (hl ++ l.filterMap (ready w)), d) := by
  induction l generalizing hl with
  | nil => unfold reqLoop; exact Same.eq (by simp)
  | cons a r ih =>
    unfold reqLoop
    cases h : w.handAt a with
    | error e => have : ready w a = none := by unfold ready; rw [h]
                 simp only [List.find?_cons, this, decide_true]; exact Same.rfl' _
    | ok x =>
      dsimp only
      cases hh : w.isHandler x with
      | false => have : ready w a = none := by unfold ready; rw [h]; dsimp only; rw [hh]; rfl
                 simp only [List.find?_cons, this, decide_true, if_true]; exact ⟨rfl, fun x h => by cases h⟩
      | true => have : ready w a = some x := by unfold ready; rw [h]; dsimp only; rw [hh]; rfl
                simp only [List.find?_cons, this, List.filterMap_cons, Bool.true_eq_false, if_false, reduceCtorEq, decide_false]
                have := ih (hl ++ [x]); rw [List.append_assoc] at this; exact this
theorem queueA_same (w : W) (d : D) : Same (queueA w d) (step (cs "queue", convQueue w) d) := by
  unfold queueA step; dsimp only
  cases g : get (cs "queue") d with
  | none => exact Same.rfl' _
  | some v =>
    have ds := dput_same _ _ _ g
    cases v with
    | s t =>
      simp only [convQueue]
      cases w.resolve (.s t) with
      | error e => exact Same.rfl' _
      | ok c => show Same (if w.callable c = false then _ else _) (match (if w.callable c = true then _ else _ : Except E V) with | .ok x => _ | .error e => _)
                cases w.callable c
                · exact Same.rfl' _
                · show Same (match w.call0 c with | .error e => _ | .ok v => _) (match w.call0 c with | .ok x => _ | .error e => _); cases w.call0 c <;> exact Same.rfl' _
    | none => simp only [convQueue]; cases w.isDict .none <;> cases w.parens .none <;> cases w.queueLike .none <;> cases w.custom .none <;> simp <;> first | exact Same.rfl' _ | exact Same.eq (by rw [ds])
    | o n => simp only [convQueue]; cases w.isDict (.o n) <;> cases w.parens (.o n) <;> cases w.queueLike (.o n) <;> cases w.custom (.o n) <;> simp <;> first | exact Same.rfl' _ | exact Same.eq (by rw [ds])
theorem queueB_same (w : W) (d : D) : Same (queueB w d) (step (cs "listener", convListener w) d) := by
  unfold queueB step; dsimp only
  cases g : get (cs "listener") d with
  | none => exact Same.rfl' _
  | some v =>
    have ds := dput_same _ _ _ g
    unfold convListener; dsimp only
    cases w.isType v with
    | true => cases w.isListener v
              · exact Same.rfl' _
              · exact Same.eq (by simp [ds])
    | false =>
      cases v with
      | s t =>
        simp only [Bool.false_eq_true, if_false]
        cases w.resolve (.s t) with
        | error e => exact Same.rfl' _
        | ok c => show Same (bnd (if w.isType c = true ∧ w.isListener c = false then _ else _) _) (match (if w.callable c = true ∧ (isText (.s t) && w.isType c && !w.isListener c) = false then _ else _ : Except E V) with | .ok x => _ | .error e => _)
                  cases w.isType c <;> cases w.isListener c <;> cases h : w.callable c <;> simp [isText, h] <;> exact Same.rfl' _
      | none => simp only [Bool.false_eq_true, if_false]; cases w.isDict .none <;> cases w.parens .none <;> simp <;> first | exact Same.rfl' _ | (cases h : w.custom .none <;> first | exact Same.rfl' _ | (next c => show Same (if w.callable c = false then _ else _) (match (if w.callable c = true ∧ _ then _ else _ : Except E V) with | .ok x => _ | .error e => _); cases w.callable c <;> simp [isText] <;> exact Same.rfl' _))
      | o n => simp only [Bool.false_eq_true, if_false]; cases w.isDict (.o n) <;> cases w.parens (.o n) <;> simp <;> first | exact Same.rfl' _ | (cases h : w.custom (.o n) <;> first | exact Same.rfl' _ | (next c => show Same (if w.callable c = false then _ else _) (match (if w.callable c = true ∧ _ then _ else _ : Except E V) with | .ok x => _ | .error e => _); cases w.callable c <;> simp [isText] <;> exact Same.rfl' _))
theorem queue_same (w : W) (copy d : D) : Same (queuePart w copy d) (steps (special w .queue) d) := by
  unfold queuePart special
  refine same_step_bnd ?_ fun d => same_step_bnd ?_ fun d => ?_
  · exact queueA_same w d
  · exact queueB_same w d
  · rw [steps_one]; unfold queueC step; dsimp only
    cases get (cs "handlers") d with
    | none => exact Same.rfl' _
    | some v =>
      unfold convHands; dsimp only
      generalize w.items v = l
      obtain ⟨l, e⟩ := l
      cases e with
      | none =>
        dsimp only
        have := Same.bnd (req_eq w copy d l []) (f := fun hl d => ((.ok (), dput (cs "handlers") (w.list hl) d) : R Unit)) (g := fun hl d => (.ok (), dput (cs "handlers") (w.list hl) d)) fun _ _ => Same.rfl' _
        refine ⟨this.1.trans ?_, fun x hx => (this.2 x hx).trans ?_⟩ <;> cases (l.find? fun h => ready w h = none) <;> rfl
      | some e =>
        dsimp only
        have := Same.bnd (req_eq w copy d l []) (f := fun hl d => ((.error (match l.getLast? with | none => unbound | some hn => badH w hn), d) : R Unit)) (g := fun hl d => (.error (match l.getLast? with | none => unbound | some hn => badH w hn), d)) fun _ _ => Same.rfl' _
        refine ⟨this.1.trans ?_, fun x hx => (this.2 x hx).trans ?_⟩ <;> cases (l.find? fun h => ready w h = none) <;> cases l.getLast? <;> rfl
theorem get_filter (k : T) (p : T → Bool) (l : D) : get k (l.filter fun x => p x.1) = if p k = true then get k l else none := by
  induction l with
  | nil => simp [get, Li.get]
  | cons x r ih =>
    obtain ⟨m, v⟩ := x
    unfold get at ih ⊢
    by_cases hp : p m = true
    · rw [List.filter_cons_of_pos (by simpa using hp)]; simp only [Li.get, ih]
      by_cases e : m = k
      · subst e; simp [hp]
      · simp [e]
    · rw [List.filter_cons_of_neg (by simpa using hp), ih]; simp only [Li.get]
      by_cases e : m = k
      · subst e; simp [hp]
      · simp [e]
theorem get_del (k k' : T) (l : D) : get k (del k' l) = if k = k' then none else get k l := by
  have := get_filter k (fun x => x ≠ k') l
  unfold del; rw [this]; by_cases e : k = k' <;> simp [e]
/-- The dict after formatter, level, filters and '()' or class were taken -/
def base (c : D) : D := c.filter fun p => p.1 ∉ taken c
theorem get_base (k : T) (c : D) (h : k ∉ taken c) : get k (base c) = get k c := by
  have := get_filter k (fun x => x ∉ taken c) c
  unfold base; rw [this, if_pos (by simpa using h)]
theorem base_none (k : T) (c : D) (h : get k c = none) : get k (base c) = none := by
  have := get_filter k (fun x => x ∉ taken c) c
  unfold base; rw [this, h]; split <;> rfl
theorem base_nodup (c : D) (nd : (c.map (·.1)).Nodup) : ((base c).map (·.1)).Nodup := (List.filter_sublist.map _).nodup nd
def three (c : D) : D := del (cs "filters") (del (cs "level") (del (cs "formatter") c))
theorem base_eq (c : D) (k : T) (h : taken c = [cs "formatter", cs "level", cs "filters", k]) : del k (three c) = base c := by
  unfold base three del; rw [h]; simp only [List.filter_filter]; apply List.filter_congr; intro p _
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self, ne_eq])
theorem get_three (k : T) (c : D) (h1 : k ≠ cs "formatter") (h2 : k ≠ cs "level") (h3 : k ≠ cs "filters") : get k (three c) = get k c := by
  unfold three; rw [get_del, if_neg h3, get_del, if_neg h2, get_del, if_neg h1]
theorem cls_three (w : W) (c : D) : clsOf w (three c) = clsOf w c := by unfold clsOf; rw [get_three _ _ (by decide) (by decide) (by decide)]
/-- The part that finds the factory, with the special arguments -/
def facPart (w : W) (copy d : D) : R Fac := match get (cs "()") d with
  | some c => let d := del (cs "()") d; if w.callable c = false then (match w.resolve c with | .ok c => (.ok (.call c), d) | .error e => (.error e, d)) else (.ok (.call c), d)
  | none => classPart w copy d
theorem steps_tup (w : W) (k : T) (d : D) (f : Fac) : (match get k d with | some v => ((.ok f, dput k (w.tuple v) d) : R Fac) | none => (.ok f, d)) = bnd (steps [(k, fun v => .ok (w.tuple v))] d) fun _ d => (.ok f, d) := by
  rw [steps_one]; unfold step; dsimp only; cases get k d <;> rfl
theorem fac_same (w : W) (c : D) : match factoryOf w c with
    | .error e => (facPart w c (three c)).1 = .error e
    | .ok (f, k) => Same (facPart w c (three c)) (bnd (steps (special w k) (base c)) fun _ d => (.ok f, d)) := by
  unfold facPart factoryOf
  rw [get_three _ _ (by decide) (by decide) (by decide)]
  cases g : get (cs "()") c with
  | some v =>
    have tk : taken c = [cs "formatter", cs "level", cs "filters", cs "()"] := by unfold taken; rw [g]; rfl
    have be := base_eq c _ tk
    dsimp only
    cases w.callable v with
    | true => simp only [Bool.true_eq_false, if_false, if_true]; show Same _ _; rw [be]; exact Same.rfl' _
    | false =>
      simp only [Bool.false_eq_true, if_false, if_true]
      cases w.resolve v with
      | error e => exact rfl
      | ok f => show Same _ _; rw [be]; exact Same.rfl' _
  | none =>
    have tk : taken c = [cs "formatter", cs "level", cs "filters", cs "class"] := by unfold taken; rw [g]; rfl
    have be := base_eq c _ tk
    unfold classPart
    rw [cls_three]
    cases clsOf w c with
    | none => exact rfl
    | some v =>
      dsimp only; rw [be]
      cases (if w.callable v = true then Except.ok v else w.resolve v) with
      | error e => exact rfl
      | ok k =>
        dsimp only
        cases w.kind k with
        | none => exact rfl
        | some x => cases x with
          | mem => exact Same.bnd (mem_same w c (base c)) fun _ _ => Same.rfl' _
          | queue => exact Same.bnd (queue_same w c (base c)) fun _ _ => Same.rfl' _
          | smtp => exact Same.eq (steps_tup w (cs "mailhost") (base c) (.call k))
          | syslog => exact Same.eq (steps_tup w (cs "address") (base c) (.call k))
          | other => exact Same.rfl' _
theorem special_keys (w : W) (k : Kind) : ((special w k).map (·.1)).Nodup ∧ ∀ q ∈ special w k, q.1 ∉ [cs "formatter", cs "level", cs "filters", cs "()", cs "class", cs "."] := by
  have a : (special w k).map (·.1) = match k with | .mem => [cs "flushLevel", cs "target"] | .queue => [cs "queue", cs "listener", cs "handlers"] | .smtp => [cs "mailhost"] | .syslog => [cs "address"] | .other => [] := by cases k <;> rfl
  constructor
  · rw [a]; cases k <;> decide
  · intro q hq
    have : q.1 ∈ (special w k).map (·.1) := List.mem_map.2 ⟨q, hq, rfl⟩
    rw [a] at this
    have all : ∀ x ∈ [cs "flushLevel", cs "target", cs "queue", cs "listener", cs "handlers", cs "mailhost", cs "address"], x ∉ [cs "formatter", cs "level", cs "filters", cs "()", cs "class", cs "."] := by decide
    refine all q.1 ?_
    cases k <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at this <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
    · rcases this with h | h <;> simp [h]
    · rcases this with h | h | h <;> simp [h]
    · simp [this]
    · simp [this]
theorem first_nil (x : Except E α) : first [] x = x := rfl
theorem first_cons (e : E) (l : List E) (x : Except E α) : first (e :: l) x = .error e := rfl
theorem first_app (a b : List E) (x : Except E α) : first (a ++ b) x = first a (first b x) := by cases a <;> rfl
theorem get_conv (sp : List (T × (V → Except E V))) (k : T) (d : D) (h : ∀ q ∈ sp, q.1 ≠ k) : get k (d.map (conv sp)) = get k d := by
  induction d with
  | nil => rfl
  | cons p r ih =>
    have ck := conv_key sp p
    unfold get at ih ⊢
    by_cases e : p.1 = k
    · have : conv sp p = p := by
        unfold conv; rw [List.find?_eq_none.2 fun q hq => by simpa using fun x => h q hq (x.trans e)]
      rw [List.map_cons, this]; obtain ⟨m, x⟩ := p; simp only [Li.get]; simp only at e; rw [if_pos e, if_pos e]
    · rw [List.map_cons]
      generalize conv sp p = y at ck; obtain ⟨m, x⟩ := p; obtain ⟨m', x'⟩ := y; dsimp only at ck e; subst ck
      simp only [Li.get, if_neg e]; exact ih
theorem filter_conv (sp : List (T × (V → Except E V))) (p : T → Bool) (d : D) : (d.map (conv sp)).filter (fun q => p q.1) = (d.filter fun q => p q.1).map (conv sp) := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro q _; simp [conv_key]
theorem acts_eq (w : W) (n : Nat) (d : D) (l : List Act) : acts w n d l = (first (l.flatMap fun a => bad (w.act n a)) (.ok ()), d) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    unfold acts; rw [List.flatMap_cons]
    cases w.act n a with
    | error e => rfl
    | ok u => dsimp only; rw [ih]; rfl
/-- From the factory on -/
def tail (w : W) (fm lv fl : V) (factory : Fac) (d : D) : R Nat :=
  bnd (match d.find? fun p => p.1 ≠ cs "." ∧ w.ident p.1 = false with
    | some p => (.error (badI w p.1), d)
    | none => (build w factory (d.filter fun p => p.1 ≠ cs "."), d)) fun n d =>
  bnd (if w.truth fm = true then acts w n d [.fmt fm] else (.ok (), d)) fun _ d =>
  bnd (if lv ≠ .none then (match w.level lv with | .ok v => acts w n d [.level v] | .error e => (.error e, d)) else (.ok (), d)) fun _ d =>
  bnd (if w.truth fl = true then acts w n d [.filters fl] else (.ok (), d)) fun _ d =>
  let props := (get (cs ".") d).getD .none
  let d := del (cs ".") d
  bnd (if w.truth props = true then acts w n d ((w.props props).map fun p => .attr p.1 p.2) else (.ok (), d)) fun _ d => (.ok n, d)
theorem bnd_fst (l : List E) (d : D) (f : Unit → D → R β) : (bnd (first l (.ok ()), d) f).1 = first l (f () d).1 := by cases l <;> rfl
theorem tail_eq (w : W) (fm lv fl pr : V) (factory : Fac) (d : D) (hp : (get (cs ".") d).getD .none = pr) : (tail w fm lv fl factory d).1 =
    first ((d.filter fun p => p.1 ≠ cs "." ∧ w.ident p.1 = false).map fun p => badI w p.1) (build w factory (d.filter fun p => p.1 ≠ cs ".") >>= fun n =>
      first ((if w.truth fm = true then bad (w.act n (.fmt fm)) else []) ++ (if lv ≠ .none then bad (w.level lv >>= fun v => w.act n (.level v)) else []) ++
        (if w.truth fl = true then bad (w.act n (.filters fl)) else []) ++ (if w.truth pr = true then (w.props pr).flatMap fun p => bad (w.act n (.attr p.1 p.2)) else [])) (.ok n)) := by
  unfold tail
  have hf : ((d.filter fun p => decide (p.1 ≠ cs "." ∧ w.ident p.1 = false)).map fun p => badI w p.1).head? = (d.find? fun p => decide (p.1 ≠ cs "." ∧ w.ident p.1 = false)).map fun p => badI w p.1 := by
    rw [List.head?_map, List.head?_filter]
  cases q : d.find? fun p => decide (p.1 ≠ cs "." ∧ w.ident p.1 = false) with
  | some p => rw [q] at hf; unfold first; rw [hf]; rfl
  | none =>
    rw [q] at hf; have e0 : ((d.filter fun p => decide (p.1 ≠ cs "." ∧ w.ident p.1 = false)).map fun p => badI w p.1) = [] := List.head?_eq_none_iff.1 hf
    rw [e0, first_nil]; dsimp only
    cases build w factory (d.filter fun p => p.1 ≠ cs ".") with
    | error e => rfl
    | ok n =>
      rw [bnd_ok]
      have a1 : (if w.truth fm = true then acts w n d [.fmt fm] else (.ok (), d)) = (first (if w.truth fm = true then bad (w.act n (.fmt fm)) else []) (.ok ()), d) := by
        split
        · rw [acts_eq]; simp
        · rfl
      have a2 : (if lv ≠ .none then (match w.level lv with | .ok v => acts w n d [.level v] | .error e => (.error e, d)) else (.ok (), d) : R Unit) = (first (if lv ≠ .none then bad (w.level lv >>= fun v => w.act n (.level v)) else []) (.ok ()), d) := by
        split
        · cases w.level lv with
          | error e => rfl
          | ok v => dsimp only; rw [acts_eq]; simp; rfl
        · rfl
      have a3 : (if w.truth fl = true then acts w n d [.filters fl] else (.ok (), d)) = (first (if w.truth fl = true then bad (w.act n (.filters fl)) else []) (.ok ()), d) := by
        split
        · rw [acts_eq]; simp
        · rfl
      have a4 : ∀ d, (if w.truth pr = true then acts w n d ((w.props pr).map fun p => .attr p.1 p.2) else (.ok (), d)) = (first (if w.truth pr = true then (w.props pr).flatMap fun p => bad (w.act n (.attr p.1 p.2)) else []) (.ok ()), d) := fun d => by
        split
        · rw [acts_eq, List.flatMap_map]
        · rfl
      show _ = first _ _
      rw [a1, bnd_fst, a2, bnd_fst, a3, bnd_fst, hp, a4, bnd_fst, first_app, first_app, first_app]
theorem body_eq (w : W) (c : D) : configureHandler w c =
    bnd (if w.truth (fmtV c) = true then (match w.fmtAt (fmtV c) with | .ok v => (.ok v, del (cs "formatter") c) | .error _ => (.error (badF w (fmtV c)), del (cs "formatter") c)) else (.ok (fmtV c), del (cs "formatter") c)) fun fm d =>
    bnd (facPart w c (del (cs "filters") (del (cs "level") d))) fun fac d' => tail w fm ((get (cs "level") d).getD .none) ((get (cs "filters") (del (cs "level") d)).getD .none) fac d' := rfl
/-- With the formatter found -/
theorem body_ok (w : W) (c : D) (h : fmE w c = []) : configureHandler w c =
    bnd (facPart w c (three c)) fun fac d => tail w (if w.truth (fmtV c) = true then (w.fmtAt (fmtV c)).toOption.getD .none else fmtV c) ((get (cs "level") c).getD .none) ((get (cs "filters") c).getD .none) fac d := by
  rw [body_eq]
  have l1 : get (cs "level") (del (cs "formatter") c) = get (cs "level") c := by rw [get_del, if_neg (by decide)]
  have l2 : get (cs "filters") (del (cs "level") (del (cs "formatter") c)) = get (cs "filters") c := by rw [get_del, if_neg (by decide), get_del, if_neg (by decide)]
  unfold fmE at h
  by_cases t : w.truth (fmtV c) = true
  · rw [if_pos t] at h
    simp only [if_pos t]
    cases g : w.fmtAt (fmtV c) with
    | error e => rw [g] at h; cases h
    | ok v => dsimp only; rw [bnd_ok, l1, l2]; rfl
  · simp only [if_neg t]; rw [bnd_ok, l1, l2]; rfl
theorem outcome (w : W) (c : D) (nd : (c.map (·.1)).Nodup) :
    (configureHandler w c).1 = first (fmE w c) (factoryOf w c >>= fun p => first (convE (special w p.2) c ++ idE w c) (build w p.1 (kwOf (special w p.2) c) >>= fun n => first (actE w n c) (.ok n))) := by
  cases hf : fmE w c with
  | cons e r =>
    rw [body_eq, first_cons]
    unfold fmE at hf
    by_cases t : w.truth (fmtV c) = true
    · rw [if_pos t] at hf ⊢
      cases g : w.fmtAt (fmtV c) with
      | error e' => rw [g] at hf; cases hf; rfl
      | ok v => rw [g] at hf; cases hf
    · rw [if_neg t] at hf; cases hf
  | nil =>
    rw [body_ok w c hf, first_nil]
    have fs := fac_same w c
    cases ho : factoryOf w c with
    | error e =>
      rw [ho] at fs; dsimp only at fs
      cases x : facPart w c (three c) with
      | mk a d => rw [x] at fs; dsimp only at fs; rw [fs]; rfl
    | ok p =>
      obtain ⟨fac, k⟩ := p
      rw [ho] at fs; dsimp only at fs
      show _ = first _ _
      obtain ⟨so, se⟩ := steps_ok (special w k) (special_keys w k).1 (base c) (base_nodup c nd)
      have ce : convE (special w k) (base c) = convE (special w k) c := by
        unfold convE; rw [List.flatMap_def, List.flatMap_def]; congr 1; apply List.map_congr_left; intro q hq
        rw [get_base]; have := (special_keys w k).2 q hq
        intro h; apply this; unfold taken at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · split at h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr (.inl h))))
      rw [ce] at so se
      have B := (Same.bnd fs (f := fun fac d => tail w (if w.truth (fmtV c) = true then (w.fmtAt (fmtV c)).toOption.getD .none else fmtV c) ((get (cs "level") c).getD .none) ((get (cs "filters") c).getD .none) fac d) fun _ _ => Same.rfl' _).1
      rw [B]
      cases hc : convE (special w k) c with
      | cons e r =>
        rw [hc] at so
        cases x : steps (special w k) (base c) with
        | mk a d => rw [x] at so; have : a = .error e := so; subst this; rfl
      | nil =>
        rw [hc] at so
        cases x : steps (special w k) (base c) with
        | mk a d =>
          rw [x] at so se; obtain ⟨u, hu⟩ := so; dsimp only at hu; subst hu
          have dd : d = (base c).map (conv (special w k)) := se hc
          rw [bnd_ok, bnd_ok, List.nil_append]
          have dot : get (cs ".") d = get (cs ".") c := by
            rw [dd, get_conv _ _ _ fun q hq h => (special_keys w k).2 q hq (by rw [h]; decide), get_base]
            unfold taken; split <;> decide
          rw [tail_eq w _ _ _ _ fac d rfl, dot]
          have f1 : ((d.filter fun p => decide (p.1 ≠ cs "." ∧ w.ident p.1 = false)).map fun p => badI w p.1) = idE w c := by
            rw [dd, filter_conv _ (fun t => decide (t ≠ cs "." ∧ w.ident t = false)), List.map_map]
            unfold idE base; rw [List.filter_filter]
            rw [show (fun p : T × V => decide (p.1 ∉ taken c ∧ p.1 ≠ cs "." ∧ w.ident p.1 = false)) = fun p => (decide (p.1 ≠ cs "." ∧ w.ident p.1 = false) && decide (p.1 ∉ taken c)) from funext fun p => by rw [Bool.eq_iff_iff]; simp [and_comm]]
            apply List.map_congr_left; intro p _; show badI w (conv _ p).1 = _; rw [conv_key]
          have f2 : (d.filter fun p => decide (p.1 ≠ cs ".")) = kwOf (special w k) c := by
            rw [dd, filter_conv _ (fun t => decide (t ≠ cs "."))]
            unfold kwOf base; rw [List.filter_filter]; congr 1; apply List.filter_congr; intro p _; rw [Bool.eq_iff_iff]; simp [and_comm]
          rw [f1, f2]; rfl
/-! The dict after a target or a handler that is not made yet -/
theorem get_update (k : T) (e d : D) (nd : (e.map (·.1)).Nodup) : get k (update d e) = (get k e).or (get k d) := by
  induction e generalizing d with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    rw [List.map_cons, List.nodup_cons] at nd
    show get k (update (dput m x d) r) = _
    have gd := get_dput m k x d
    rw [ih _ nd.2]; unfold get; simp only [Li.get]
    by_cases h : m = k
    · subst h; rw [(get_none m r).2 nd.1, gd]; simp
    · rw [if_neg h, gd, if_neg h]
theorem update_same (k : T) (d c : D) (nd : (c.map (·.1)).Nodup) (h : ∀ k, get k c = none → get k d = none) : get k (update d c) = get k c := by
  rw [get_update k c d nd]; cases g : get k c with
  | none => rw [h k g]; rfl
  | some v => rfl
theorem dput_none (k k' : T) (v : V) (d : D) (h : get k' d ≠ none) (hk : get k d = none) : get k (dput k' v d) = none := by
  unfold get at *; rw [get_dput]; split
  · next e => first | (rw [e] at hk; exact absurd hk h) | (rw [← e] at hk; exact absurd hk h)
  · exact hk
theorem req_restores (w : W) (copy d : D) (l hl : List V) (x h : V) (hx : (l.find? fun h => ready w h = none) = some x) (hh : w.handAt x = .ok h) : reqLoop w copy d l hl = (.error (badH w x), update d copy) := by
  induction l generalizing hl with
  | nil => cases hx
  | cons a r ih =>
    rw [List.find?_cons] at hx; unfold reqLoop
    cases g : w.handAt a with
    | error e =>
      have : ready w a = none := by unfold ready; rw [g]
      rw [this] at hx; cases hx; rw [g] at hh; cases hh
    | ok y =>
      dsimp only
      cases i : w.isHandler y with
      | false => have : ready w a = none := by unfold ready; rw [g]; dsimp only; rw [i]; rfl
                 rw [this] at hx; cases hx; rfl
      | true => have : ready w a = some y := by unfold ready; rw [g]; dsimp only; rw [i]; rfl
                rw [this] at hx; exact ih _ hx
theorem fac_mem (w : W) (c : D) (fac : Fac) (h : factoryOf w c = .ok (fac, .mem)) : ∃ g, facPart w c (three c) = bnd (memPart w c (base c)) g := by
  unfold factoryOf at h; unfold facPart
  rw [get_three _ _ (by decide) (by decide) (by decide)]
  cases g : get (cs "()") c with
  | some v => rw [g] at h; dsimp only at h; cases q : (if w.callable v = true then Except.ok v else w.resolve v) <;> rw [q] at h <;> cases h
  | none =>
    have be := base_eq c (cs "class") (by unfold taken; rw [g]; rfl)
    rw [g] at h; dsimp only at h ⊢; unfold classPart
    rw [cls_three]
    cases g2 : clsOf w c with
    | none => rw [g2] at h; cases h
    | some v =>
      rw [g2] at h; dsimp only at h ⊢; rw [be]
      cases r : (if w.callable v = true then Except.ok v else w.resolve v) with
      | error e => rw [r] at h; cases h
      | ok k =>
        rw [r] at h; dsimp only at h ⊢
        cases kk : w.kind k with
        | none => rw [kk] at h; cases h
        | some x => rw [kk] at h; cases x <;> first | exact ⟨_, rfl⟩ | cases h
theorem fac_queue (w : W) (c : D) (fac : Fac) (h : factoryOf w c = .ok (fac, .queue)) : ∃ g, facPart w c (three c) = bnd (queuePart w c (base c)) g := by
  unfold factoryOf at h; unfold facPart
  rw [get_three _ _ (by decide) (by decide) (by decide)]
  cases g : get (cs "()") c with
  | some v => rw [g] at h; dsimp only at h; cases q : (if w.callable v = true then Except.ok v else w.resolve v) <;> rw [q] at h <;> cases h
  | none =>
    have be := base_eq c (cs "class") (by unfold taken; rw [g]; rfl)
    rw [g] at h; dsimp only at h ⊢; unfold classPart
    rw [cls_three]
    cases g2 : clsOf w c with
    | none => rw [g2] at h; cases h
    | some v =>
      rw [g2] at h; dsimp only at h ⊢; rw [be]
      cases r : (if w.callable v = true then Except.ok v else w.resolve v) with
      | error e => rw [r] at h; cases h
      | ok k =>
        rw [r] at h; dsimp only at h ⊢
        cases kk : w.kind k with
        | none => rw [kk] at h; cases h
        | some x => rw [kk] at h; cases x <;> first | exact ⟨_, rfl⟩ | cases h
theorem base_get (c : D) (k : T) (h : k ∉ [cs "formatter", cs "level", cs "filters", cs "()", cs "class", cs "."]) : get k (base c) = get k c := by
  refine get_base k c fun x => h ?_
  unfold taken at x; simp only [List.mem_cons, List.not_mem_nil, or_false] at x ⊢
  split at x <;> rcases x with x | x | x | x <;> simp [x]
theorem configureHandlerLaw_proven : ConfigureHandlerLaw configureHandler := by
  intro w c nd
  refine ⟨outcome w c nd, ?_, ?_⟩
  · intro hf fac ho hl v h gv hv hi k
    obtain ⟨g, fe⟩ := fac_mem w c fac ho
    have : ∃ d e, memPart w c (base c) = (.error e, update d c) ∧ ∀ k, get k c = none → get k d = none := by
      unfold memPart
      rw [base_get c _ (by decide)]
      cases q : get (cs "flushLevel") c with
      | none =>
        dsimp only; rw [bnd_ok, base_get c _ (by decide), gv]; dsimp only; rw [hv]; dsimp only; rw [if_pos hi]
        exact ⟨_, _, rfl, fun k => base_none k c⟩
      | some l =>
        have := hl l q; dsimp only
        cases lv : w.level l with
        | error e => rw [lv] at this; cases this
        | ok n =>
          have gt : get (cs "target") (dput (cs "flushLevel") n (base c)) = some v := by
            unfold get; rw [get_dput, if_neg (by decide)]; exact (base_get c _ (by decide)).trans gv
          dsimp only; rw [bnd_ok, gt]; dsimp only; rw [hv]; dsimp only; rw [if_pos hi]
          exact ⟨_, _, rfl, fun k hk => dput_none _ _ _ _ (by rw [base_get c _ (by decide), q]; simp) (base_none k c hk)⟩
    obtain ⟨d, e, m, dn⟩ := this
    rw [body_ok w c hf, fe, m]; exact update_same k d c nd dn
  · intro hf fac ho hc v x h gv hx hh k
    obtain ⟨g, fe⟩ := fac_queue w c fac ho
    have : ∃ d e, queuePart w c (base c) = (.error e, update d c) ∧ ∀ k, get k c = none → get k d = none := by
      let sp : List (T × (V → Except E V)) := [(cs "queue", convQueue w), (cs "listener", convListener w)]
      have S : Same (bnd (queueA w (base c)) fun _ d => queueB w d) (steps sp (base c)) := same_step_bnd (queueA_same w _) fun d => by rw [steps_one]; exact queueB_same w d
      have ce : convE sp (base c) = [] := by
        rw [← hc]; show List.flatMap _ sp = List.flatMap _ sp; simp only [sp, List.flatMap_cons, List.flatMap_nil]; rw [base_get c _ (by decide), base_get c _ (by decide)]
      obtain ⟨so, se⟩ := steps_ok sp (show [cs "queue", cs "listener"].Nodup by decide) (base c) (base_nodup c nd)
      rw [ce] at so; obtain ⟨u, hu⟩ := so
      have h1 := S.1.trans hu; have h2 := (S.2 _ h1).trans (se ce)
      have ab : queuePart w c (base c) = bnd (bnd (queueA w (base c)) fun _ d => queueB w d) fun _ d => queueC w c d := by
        unfold queuePart; cases queueA w (base c) with
        | mk a d => cases a <;> rfl
      have e3 : (bnd (queueA w (base c)) fun _ d => queueB w d) = (.ok u, (base c).map (conv sp)) := Prod.ext h1 h2
      have gh : get (cs "handlers") ((base c).map (conv sp)) = some v := by
        rw [get_conv sp _ _ (show ∀ q ∈ sp, q.1 ≠ _ by intro q hq; simp only [sp, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with r | r <;> rw [r] <;> (dsimp only; decide)), base_get c _ (by decide), gv]
      rw [ab, e3, bnd_ok]; unfold queueC; rw [gh]; dsimp only
      rw [req_restores w c _ _ [] x h hx hh]
      refine ⟨_, _, rfl, fun k hk => ?_⟩
      rw [get_keys, List.map_map, show ((fun x => x.1) ∘ conv sp : T × V → T) = fun x => x.1 from funext fun p => conv_key sp p, ← get_keys]
      exact base_none k c hk
    obtain ⟨d, e, m, dn⟩ := this
    rw [body_ok w c hf, fe, m]; exact update_same k d c nd dn
end PyLean.TextLibs.Rt.Dh
