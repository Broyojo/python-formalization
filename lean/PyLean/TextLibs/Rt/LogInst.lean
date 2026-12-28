import PyLean.TextLibs.Rt.Frame
import PyLean.TextLibs.Zm.Put

/-! `_install_loggers` and `_handle_existing_loggers` (Lib/logging/config.py:180-285) on an actual registry of loggers -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Li

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Zm (splitAt)
open PyLean.TextLibs.Rt.Fr (strip)

/-- An exception: its class and its one argument -/
structure E where
  cls : String
  arg : T
  deriving DecidableEq, Repr

/-- The attributes of a logger that the functions touch. True and False are 1 and 0; a handler is its number. -/
structure Lgr where
  level : Int := 0
  handlers : List Nat := []
  propagate : Int := 1
  disabled : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- `logging.root` and `root.manager.loggerDict`, in its order; `none` is a PlaceHolder. -/
structure Reg where
  root : Lgr
  dict : List (T × Option Lgr)
  deriving DecidableEq, Repr

/-- What is outside: the sections of the parser with the texts of their options (the defaults and the interpolation done), the numbers of the names of levels, and `int(text)`. -/
structure Cfg where
  sect : T → Option (List (T × T))
  lvl : T → Option Int
  int : T → Option Int

def get (k : T) : List (T × α) → Option α
  | [] => none
  | (n, v) :: r => if n = k then some v else get k r
/-- `d[k] = v`: a key that is there keeps its place. -/
def dput (k : T) (v : α) : List (T × α) → List (T × α)
  | [] => [(k, v)]
  | (n, w) :: r => if n = k then (n, v) :: r else (n, w) :: dput k v r

/-- A run: a value or an exception, and the registry that it leaves -/
abbrev Rn (α : Type) := Except E α × Reg
def bnd (r : Rn α) (f : α → Reg → Rn β) : Rn β := match r with
  | (.ok a, s) => f a s
  | (.error e, s) => (.error e, s)
@[simp] theorem bnd_ok (a : α) (s : Reg) (f : α → Reg → Rn β) : bnd (.ok a, s) f = f a s := rfl
@[simp] theorem bnd_err (e : E) (s : Reg) (f : α → Reg → Rn β) : bnd (.error e, s) f = (.error e, s) := rfl
def lft (x : Except E α) (s : Reg) : Rn α := (x, s)

def key (k : T) (o : Option α) : Except E α := match o with | some v => .ok v | none => .error ⟨"KeyError", k⟩
/-- `_strip_spaces(text.split(","))` -/
def names (t : T) : List T := (splitAt 44 t).map strip
/-- `logging._checkLevel` for a text -/
def checkLevel (c : Cfg) (t : T) : Except E Int := match c.lvl t with
  | some n => .ok n
  | none => .error ⟨"ValueError", cs "Unknown level: " ++ UnicodeObj.unicodeRepr t⟩
def addH (h : Nat) (l : Lgr) : Lgr := if h ∈ l.handlers then l else { l with handlers := l.handlers ++ [h] }
def rmH (h : Nat) (l : Lgr) : Lgr := { l with handlers := l.handlers.erase h }

/-- A change of one logger: the root (`none`) or the logger of a name -/
def upd (q : Option T) (f : Lgr → Lgr) (s : Reg) : Reg := match q with
  | none => { s with root := f s.root }
  | some n => { s with dict := match get n s.dict with | some (some l) => dput n (some (f l)) s.dict | _ => s.dict }

/-- `for hand in hlist: log.addHandler(handlers[hand])` (:222-223, :270-271) -/
def addAll (hs : List (T × Nat)) (q : Option T) : List T → Reg → Rn Unit
  | [], s => (.ok (), s)
  | n :: r, s => match get n hs with
    | none => (.error ⟨"KeyError", n⟩, s)
    | some h => addAll hs q r (upd q (addH h) s)

/-- `if "level" in section: log.setLevel(section["level"])` (:212-214, :259-261) -/
def setLvl (c : Cfg) (q : Option T) (sec : List (T × T)) (s : Reg) : Rn Unit := match get (cs "level") sec with
  | none => (.ok (), s)
  | some t => bnd (lft (checkLevel c t) s) fun n s => (.ok (), upd q (fun l => { l with level := n }) s)
/-- `for h in log.handlers[:]: log.removeHandler(h)` (:216-217, :262-263) -/
def clear (q : Option T) (s : Reg) : Reg := upd q (fun l => l.handlers.foldl (fun l h => rmH h l) l) s
/-- `hlist = section["handlers"]; if len(hlist): ...` (:218-223, :266-271) -/
def setHs (hs : List (T × Nat)) (q : Option T) (sec : List (T × T)) (s : Reg) : Rn Unit :=
  bnd (lft (key (cs "handlers") (get (cs "handlers") sec)) s) fun t s =>
    if t.length ≠ 0 then addAll hs q (names t) s else (.ok (), s)

/-- The names above a dotted name, the longest first -/
def above : T → List T
  | [] => []
  | c :: r => (above r).map (c :: ·) ++ (if c = 46 then [[]] else [])
/-- Which of them the loop of `_fixupParents` takes: `name.rfind(".", 0, i - 1)` does not see a dot right before the last one. -/
def spaced (last : Nat) : List T → List T
  | [] => []
  | n :: r => if n.length + 1 = last then spaced last r else n :: spaced n.length r
/-- `Manager._fixupParents` (Lib/logging/__init__.py): a PlaceHolder for each name above that is not there, up to the first that is a logger -/
def fixup : List T → List (T × Option Lgr) → List (T × Option Lgr)
  | [], d => d
  | n :: r, d => if n = [] then d else match get n d with
    | some (some _) => d
    | some none => fixup r d
    | none => fixup r (dput n none d)
/-- The logger that `getLogger` gives for a name: the root for "" and "root" -/
def who (qn : T) : Option T := if qn = [] ∨ qn = cs "root" then none else some qn
/-- `logging.getLogger(qn)` -/
def getLogger (qn : T) (s : Reg) : Reg := if who qn = none then s else match get qn s.dict with
  | some (some _) => s
  | _ => { s with dict := fixup (spaced 0 (above qn)) (dput qn (some {}) s.dict) }

/-- `while i < num_existing: if existing[i][:pflen] == prefixed: ...` (:254-257) from the entry i on -/
def kidsFrom (p : T) : List T → List T
  | [] => []
  | n :: r => if n.take p.length = p then n :: kidsFrom p r else kidsFrom p r

/-- The body of the loop over the loggers (:244-271); the locals `existing` and `child_loggers` go through it. -/
def one (c : Cfg) (hs : List (T × Nat)) (log : T) (ex ch : List T) (s : Reg) : Rn (List T × List T) :=
  bnd (lft (key (cs "logger_" ++ log) (c.sect (cs "logger_" ++ log))) s) fun sec s =>
  bnd (lft (key (cs "qualname") (get (cs "qualname") sec)) s) fun qn s =>
  bnd (lft (match get (cs "propagate") sec with
    | none => .ok 1
    | some t => match c.int t with | some n => .ok n | none => .error ⟨"ValueError", cs "invalid literal for int() with base 10: " ++ UnicodeObj.unicodeRepr t⟩) s) fun propagate s =>
  let s := getLogger qn s
  let ch := if qn ∈ ex then ch ++ kidsFrom (qn ++ [46]) (ex.drop (ex.idxOf qn + 1)) else ch
  let ex := if qn ∈ ex then ex.erase qn else ex
  bnd (setLvl c (who qn) sec s) fun _ s =>
  let s := clear (who qn) s
  let s := upd (who qn) (fun l => { l with propagate := propagate }) s
  let s := upd (who qn) (fun l => { l with disabled := 0 }) s
  bnd (setHs hs (who qn) sec s) fun _ s => (.ok (ex, ch), s)

def each (c : Cfg) (hs : List (T × Nat)) : List T → List T → List T → Reg → Rn (List T × List T)
  | [], ex, ch, s => (.ok (ex, ch), s)
  | log :: r, ex, ch, s => bnd (one c hs log ex ch s) fun p s => each c hs r p.1 p.2 s

/-- `_handle_existing_loggers(existing, child_loggers, disable_existing)` (:180-200) -/
def handleExisting (ch : List T) (de : Int) : List T → Reg → Rn Unit
  | [], s => (.ok (), s)
  | log :: r, s => match get log s.dict with
    | none => (.error ⟨"KeyError", log⟩, s)
    | some _ => handleExisting ch de r
        (if log ∈ ch then upd (some log) (fun l => { l with level := 0, handlers := [], propagate := 1 }) s
         else upd (some log) (fun l => { l with disabled := de }) s)

/-- `existing = list(loggerDict.keys()); existing.sort()` (:234-239) -/
def sorted (l : List T) : List T := l.mergeSort (fun a b => decide (a ≤ b))

/-- `_install_loggers(cp, handlers, disable_existing)` (:202-285) -/
def installLoggers (c : Cfg) (hs : List (T × Nat)) (de : Int) (s : Reg) : Rn Unit :=
  bnd (lft (key (cs "loggers") (c.sect (cs "loggers"))) s) fun sec s =>
  bnd (lft (key (cs "keys") (get (cs "keys") sec)) s) fun t s =>
  let llist := names t
  if cs "root" ∉ llist then (.error ⟨"ValueError", cs "list.remove(x): x not in list"⟩, s) else
  let llist := llist.erase (cs "root")
  bnd (lft (key (cs "logger_root") (c.sect (cs "logger_root"))) s) fun sec s =>
  bnd (setLvl c none sec s) fun _ s =>
  let s := clear none s
  bnd (setHs hs none sec s) fun _ s =>
  let existing := sorted (s.dict.map (·.1))
  bnd (each c hs llist existing [] s) fun p s => handleExisting p.2 de p.1 s

/-! ### What the result is -/

/-- What a section says of its logger: the texts read, with the numbers of the handlers -/
structure Sec where
  qual : T
  level : Option Int
  prop : Int
  hands : List Nat
/-- Section `n` reads as `x`. -/
def Reads (c : Cfg) (hs : List (T × Nat)) (n : T) (x : Sec) : Prop :=
  ∃ sec h, c.sect (cs "logger_" ++ n) = some sec ∧ get (cs "qualname") sec = some x.qual ∧
    (match get (cs "level") sec with | none => x.level = none | some t => x.level = c.lvl t ∧ x.level ≠ none) ∧
    (match get (cs "propagate") sec with | none => x.prop = 1 | some t => c.int t = some x.prop) ∧
    get (cs "handlers") sec = some h ∧ (if h = [] then x.hands = [] else (names h).map (get · hs) = x.hands.map some)
/-- Each handler once, where it comes first -/
def once (l : List Nat) : List Nat := l.foldl (fun a h => if h ∈ a then a else a ++ [h]) []
/-- A logger after its section -/
def Sec.on (x : Sec) (l : Lgr) : Lgr := ⟨x.level.getD l.level, once x.hands, x.prop, 0⟩
/-- `n` is below `q` in the tree of dotted names. -/
def Below (q n : T) : Prop := (q ++ [46]) <+: n

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
open Classical in
/-- The loggers of the sections get what the sections say; of the others, the ones below a logger that was there and is configured are reset and not disabled, and the rest get `disabled = disable_existing`. -/
def InstallLoggersIs : Prop := ∀ (c : Cfg) (hs : List (T × Nat)) (de : Int) (s s' : Reg),
  (s.dict.map (·.1)).Nodup → installLoggers c hs de s = (.ok (), s') →
  ∃ (sec : List (T × T)) (t : T) (rt : Sec) (secs : List Sec), c.sect (cs "loggers") = some sec ∧ get (cs "keys") sec = some t ∧ cs "root" ∈ names t ∧
    (∃ rs h, c.sect (cs "logger_root") = some rs ∧ get (cs "handlers") rs = some h ∧
      (match get (cs "level") rs with | none => rt.level = none | some t => rt.level = c.lvl t ∧ rt.level ≠ none) ∧
      (if h = [] then rt.hands = [] else (names h).map (get · hs) = rt.hands.map some)) ∧
    All2 (Reads c hs) ((names t).erase (cs "root")) secs ∧
    ((∀ x ∈ secs, who x.qual = some x.qual) →
    s'.root = ⟨rt.level.getD s.root.level, once rt.hands, s.root.propagate, s.root.disabled⟩ ∧
    (∀ x ∈ secs, get x.qual s'.dict = some (some (((secs.filter fun y => y.qual = x.qual).foldl (fun l y => y.on l)) (((get x.qual s.dict).getD none).getD {})))) ∧
    (∀ n o, (∀ x ∈ secs, x.qual ≠ n) → get n s.dict = some o →
      get n s'.dict = some (o.map fun l =>
        if (∃ x ∈ secs, x.qual ∈ s.dict.map (·.1) ∧ Below x.qual n) then ⟨0, [], 1, l.disabled⟩ else { l with disabled := de })) ∧
    (∀ n, (∀ x ∈ secs, x.qual ≠ n) → n ∉ s.dict.map (·.1) → get n s'.dict = none ∨ (get n s'.dict = some none ∧ ∃ x ∈ secs, Below n x.qual)))

/-! ### Proof -/
theorem get_dput (k n : T) (v : α) (d : List (T × α)) : get n (dput k v d) = if k = n then some v else get n d := by
  induction d with
  | nil => simp [dput, get]
  | cons p r ih =>
    obtain ⟨m, w⟩ := p
    by_cases h : m = k
    · subst h; simp only [dput, get, if_true]; split <;> rfl
    · simp only [dput, get, if_neg h, ih]
      by_cases h2 : k = n
      · subst h2; simp [h]
      · simp [h2]
theorem dput_dput (k : T) (v w : α) (d : List (T × α)) : dput k w (dput k v d) = dput k w d := by
  induction d with
  | nil => simp [dput]
  | cons p r ih => obtain ⟨m, x⟩ := p; by_cases h : m = k <;> simp [dput, h, ih]
theorem get_none (n : T) (d : List (T × α)) : get n d = none ↔ n ∉ d.map (·.1) := by
  induction d with
  | nil => simp [get]
  | cons p r ih =>
    obtain ⟨m, x⟩ := p
    by_cases h : m = n
    · simp [get, h]
    · have h' : ¬ n = m := fun e => h e.symm
      simp only [get, if_neg h, ih, List.map_cons, List.mem_cons, h', false_or]
theorem get_some (n : T) (d : List (T × α)) : (∃ o, get n d = some o) ↔ n ∈ d.map (·.1) := by
  have := get_none n d
  cases h : get n d with
  | none => simp [h] at this ⊢; exact this
  | some o => simp [h] at this ⊢; exact this
theorem upd_upd (q : Option T) (f g : Lgr → Lgr) (s : Reg) : upd q g (upd q f s) = upd q (fun l => g (f l)) s := by
  cases q with
  | none => rfl
  | some n =>
    show Reg.mk _ _ = _
    simp only [upd]
    cases h : get n s.dict with
    | none => simp [h]
    | some o => cases o <;> simp [h, get_dput, dput_dput]
theorem upd_root (q : T) (f : Lgr → Lgr) (s : Reg) : (upd (some q) f s).root = s.root := rfl
theorem upd_get (q n : T) (f : Lgr → Lgr) (s : Reg) : get n (upd (some q) f s).dict = if q = n then (get n s.dict).map (·.map f) else get n s.dict := by
  simp only [upd]
  cases h : get q s.dict with
  | none => by_cases e : q = n <;> simp [e]; subst e; simp [h]
  | some o => cases o with
    | none => by_cases e : q = n <;> simp [e]; subst e; simp [h]
    | some l => simp only [get_dput]; by_cases e : q = n <;> simp [e]; subst e; simp [h]

theorem addAll_ok (hs : List (T × Nat)) (q : Option T) (ns : List T) (s s' : Reg) (h : addAll hs q ns s = (.ok (), s')) :
    ∃ hl : List Nat, ns.map (get · hs) = hl.map some ∧ s' = upd q (fun l => { l with handlers := hl.foldl (fun a h => if h ∈ a then a else a ++ [h]) l.handlers }) s := by
  induction ns generalizing s with
  | nil =>
    simp [addAll] at h; subst h
    refine ⟨[], rfl, ?_⟩
    cases q with
    | none => rfl
    | some n =>
      simp only [upd, List.foldl_nil]
      cases h : get n s.dict with
      | none => rfl
      | some o => cases o with
        | none => rfl
        | some l =>
          have : dput n (some l) s.dict = s.dict := by
            generalize s.dict = d at h
            induction d with
            | nil => cases h
            | cons p r ih => obtain ⟨m, x⟩ := p; by_cases e : m = n
                             · simp [get, e] at h; simp [dput, e, h]
                             · simp [get, e] at h; simp [dput, e, ih h]
          show s = Reg.mk s.root (dput n (some l) s.dict)
          rw [this]
  | cons n r ih =>
    simp only [addAll] at h
    cases e : get n hs with
    | none => simp [e] at h
    | some x =>
      simp only [e] at h
      obtain ⟨hl, h1, h2⟩ := ih _ h
      refine ⟨x :: hl, by simp [e, h1], ?_⟩
      rw [h2, upd_upd]
      congr 1; funext l
      simp only [addH, List.foldl_cons]
      split <;> rfl

theorem erase_all (l : Lgr) (hs : List Nat) (h : l.handlers = hs) : hs.foldl (fun l h => rmH h l) l = { l with handlers := [] } := by
  induction hs generalizing l with
  | nil => cases l; simp at h; simp [h]
  | cons a r ih =>
    rw [List.foldl_cons, ih (rmH a l) (by simp [rmH, h])]
    rfl
theorem clear_eq (q : Option T) (s : Reg) : clear q s = upd q (fun l => { l with handlers := [] }) s := by
  unfold clear; congr 1; funext l; exact erase_all l _ rfl

theorem setLvl_ok (c : Cfg) (q : Option T) (sec : List (T × T)) (s s' : Reg) (h : setLvl c q sec s = (.ok (), s')) :
    ∃ v : Option Int, (match get (cs "level") sec with | none => v = none | some t => v = c.lvl t ∧ v ≠ none) ∧
      ∀ f, upd q f s' = upd q (fun l => f { l with level := v.getD l.level }) s := by
  unfold setLvl at h
  cases e : get (cs "level") sec with
  | none => simp only [e] at h; cases h; exact ⟨none, rfl, fun f => rfl⟩
  | some t =>
    simp only [e, checkLevel] at h
    cases e2 : c.lvl t with
    | none => simp [e2, lft] at h
    | some n =>
      simp only [e2, lft, bnd_ok] at h
      cases h
      exact ⟨some n, ⟨by simp [e2], by simp⟩, fun f => by rw [upd_upd]; rfl⟩
theorem setHs_ok (hs : List (T × Nat)) (q : Option T) (sec : List (T × T)) (s s' : Reg) (h : setHs hs q sec s = (.ok (), s')) :
    ∃ (t : T) (hl : List Nat), get (cs "handlers") sec = some t ∧ (if t = [] then hl = [] else (names t).map (get · hs) = hl.map some) ∧
      ((t = [] ∧ s' = s) ∨ s' = upd q (fun l => { l with handlers := hl.foldl (fun a h => if h ∈ a then a else a ++ [h]) l.handlers }) s) := by
  unfold setHs at h
  cases e : get (cs "handlers") sec with
  | none => simp [e, key, lft] at h
  | some t =>
    simp only [e, key, lft, bnd_ok] at h
    by_cases ht : t = []
    · subst ht; simp at h; exact ⟨[], [], rfl, by simp, .inl ⟨rfl, h.symm⟩⟩
    · rw [if_pos (by cases t <;> simp_all)] at h
      obtain ⟨hl, h1, h2⟩ := addAll_ok _ _ _ _ _ h
      exact ⟨t, hl, rfl, by simp [ht, h1], .inr h2⟩

/-- The end of the work on one logger -/
theorem tail_ok (hs : List (T × Nat)) (q : Option T) (sec : List (T × T)) (g : Lgr → Lgr) (s s' : Reg)
    (h : setHs hs q sec (upd q g s) = (.ok (), s')) (hg : ∀ l, (g l).handlers = []) :
    ∃ (t : T) (hl : List Nat), get (cs "handlers") sec = some t ∧ (if t = [] then hl = [] else (names t).map (get · hs) = hl.map some) ∧
      s' = upd q (fun l => { g l with handlers := once hl }) s := by
  obtain ⟨t, hl, h1, h2, h3⟩ := setHs_ok _ _ _ _ _ h
  refine ⟨t, hl, h1, h2, ?_⟩
  rcases h3 with ⟨ht, h3⟩ | h3
  · subst ht; simp at h2; subst h2; rw [h3]; congr 1; funext l; have := hg l; rw [show once [] = [] from rfl, ← this]
  · rw [h3, upd_upd]; congr 1; funext l; rw [hg l]; rfl

theorem one_ok (c : Cfg) (hs : List (T × Nat)) (log : T) (ex ch : List T) (s s' : Reg) (p : List T × List T) (h : one c hs log ex ch s = (.ok p, s')) :
    ∃ x, Reads c hs log x ∧ s' = upd (who x.qual) x.on (getLogger x.qual s) ∧ p = (ex.erase x.qual, ch ++ if x.qual ∈ ex then kidsFrom (x.qual ++ [46]) (ex.drop (ex.idxOf x.qual + 1)) else []) := by
  unfold one at h
  cases e1 : c.sect (cs "logger_" ++ log) with
  | none => simp [e1, key, lft] at h
  | some sec =>
  simp only [e1, key, lft, bnd_ok] at h
  cases e2 : get (cs "qualname") sec with
  | none => simp [e2, key, lft] at h
  | some qn =>
  simp only [e2, key, lft, bnd_ok] at h
  have h3 : ∃ pr, (match get (cs "propagate") sec with | none => pr = 1 | some t => c.int t = some pr) ∧
      (match get (cs "propagate") sec with
        | none => Except.ok 1
        | some t => match c.int t with | some n => .ok n | none => .error ⟨"ValueError", cs "invalid literal for int() with base 10: " ++ UnicodeObj.unicodeRepr t⟩ : Except E Int) = .ok pr := by
    cases e3 : get (cs "propagate") sec with
    | none => exact ⟨1, rfl, rfl⟩
    | some t => cases e4 : c.int t with
      | none => simp [e3, e4] at h
      | some n => exact ⟨n, e4, by simp [e4]⟩
  obtain ⟨pr, hp1, hp2⟩ := h3
  simp only [hp2, bnd_ok] at h
  cases e5 : setLvl c (who qn) sec (getLogger qn s) with
  | mk r s1 =>
  cases r with
  | error e => simp [e5] at h
  | ok u =>
  obtain ⟨v, hv1, hv2⟩ := setLvl_ok _ _ _ _ _ e5
  simp only [e5, bnd_ok, clear_eq, upd_upd] at h
  cases e6 : setHs hs (who qn) sec (upd (who qn) (fun l => { l with handlers := [], propagate := pr, disabled := 0 }) s1) with
  | mk r s2 =>
  cases r with
  | error e => simp [e6] at h
  | ok u =>
  obtain ⟨t, hl, ht1, ht2, ht3⟩ := tail_ok _ _ _ _ _ _ e6 (fun l => rfl)
  simp only [e6, bnd_ok] at h
  refine ⟨⟨qn, v, pr, hl⟩, ⟨sec, t, e1, e2, hv1, hp1, ht1, ht2⟩, ?_, ?_⟩
  · cases h; rw [ht3, hv2]; rfl
  · cases h
    by_cases hq : qn ∈ ex <;> simp [hq, List.erase_of_not_mem]

/-- What a section does, given what it says -/
def act (p : (List T × List T) × Reg) (x : Sec) : (List T × List T) × Reg :=
  ((p.1.1.erase x.qual, p.1.2 ++ if x.qual ∈ p.1.1 then kidsFrom (x.qual ++ [46]) (p.1.1.drop (p.1.1.idxOf x.qual + 1)) else []), upd (who x.qual) x.on (getLogger x.qual p.2))
theorem each_ok (c : Cfg) (hs : List (T × Nat)) (ls : List T) (ex ch : List T) (s s' : Reg) (p : List T × List T) (h : each c hs ls ex ch s = (.ok p, s')) :
    ∃ secs, All2 (Reads c hs) ls secs ∧ (p, s') = secs.foldl act ((ex, ch), s) := by
  induction ls generalizing ex ch s with
  | nil => cases h; exact ⟨[], .nil, rfl⟩
  | cons l r ih =>
    simp only [each] at h
    cases e : one c hs l ex ch s with
    | mk q s1 =>
    cases q with
    | error e2 => simp [e] at h
    | ok q =>
    simp only [e, bnd_ok] at h
    obtain ⟨x, hx, h1, h2⟩ := one_ok _ _ _ _ _ _ _ _ e
    obtain ⟨secs, h3, h4⟩ := ih _ _ _ h
    exact ⟨x :: secs, .cons hx h3, by rw [h4, List.foldl_cons, act, h1, h2]⟩

/-! What the registry has for a name -/
theorem above_pre (q n : T) (h : n ∈ above q) : Below n q := by
  induction q generalizing n with
  | nil => cases h
  | cons c r ih =>
    simp only [above, List.mem_append, List.mem_map] at h
    rcases h with ⟨m, h1, rfl⟩ | h
    · obtain ⟨t, ht⟩ := ih m h1; exact ⟨t, by simp [← ht]⟩
    · by_cases hc : c = 46
      · simp [hc] at h; subst h; exact ⟨r, by simp [hc]⟩
      · simp [hc] at h
theorem spaced_sub (k : Nat) (l : List T) (n : T) (h : n ∈ spaced k l) : n ∈ l := by
  induction l generalizing k with
  | nil => cases h
  | cons a r ih =>
    simp only [spaced] at h
    split at h
    · exact .tail _ (ih _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (ih _ h)
theorem fixup_get (l : List T) (d : List (T × Option Lgr)) (n : T) :
    get n (fixup l d) = get n d ∨ (get n d = none ∧ get n (fixup l d) = some none ∧ n ∈ l) := by
  induction l generalizing d with
  | nil => exact .inl rfl
  | cons a r ih =>
    simp only [fixup]
    by_cases ha : a = []
    · simp [ha]
    simp only [if_neg ha]
    cases e : get a d with
    | none =>
      simp only
      have := ih (dput a none d)
      rw [get_dput] at this
      by_cases h : a = n
      · subst h; simp at this; exact .inr ⟨e, this, .head _⟩
      · simp only [if_neg h] at this
        rcases this with h1 | ⟨h1, h2, h3⟩
        · exact .inl h1
        · exact .inr ⟨h1, h2, .tail _ h3⟩
    | some o => cases o with
      | some l => exact .inl rfl
      | none => rcases ih d with h1 | ⟨h1, h2, h3⟩
                · exact .inl h1
                · exact .inr ⟨h1, h2, .tail _ h3⟩
theorem getLogger_get (q : T) (hq : who q = some q) (s : Reg) (n : T) :
    (q = n → get n (getLogger q s).dict = some (some (((get n s.dict).getD none).getD {}))) ∧
    (q ≠ n → get n (getLogger q s).dict = get n s.dict ∨ (get n s.dict = none ∧ get n (getLogger q s).dict = some none ∧ Below n q)) := by
  have hq' : ¬ who q = none := by simp [hq]
  unfold getLogger
  rw [if_neg hq']
  constructor
  · rintro rfl
    cases e : get q s.dict with
    | none =>
      simp only
      rcases fixup_get (spaced 0 (above q)) (dput q (some {}) s.dict) q with h | ⟨h, _⟩
      · rw [h, get_dput]; simp
      · rw [get_dput] at h; simp at h
    | some o => cases o with
      | some l => simp [e]
      | none =>
        simp only
        rcases fixup_get (spaced 0 (above q)) (dput q (some {}) s.dict) q with h | ⟨h, _⟩
        · rw [h, get_dput]; simp
        · rw [get_dput] at h; simp at h
  · intro hn
    have key : get n (fixup (spaced 0 (above q)) (dput q (some {}) s.dict)) = get n s.dict ∨ (get n s.dict = none ∧ get n (fixup (spaced 0 (above q)) (dput q (some {}) s.dict)) = some none ∧ Below n q) := by
      have := fixup_get (spaced 0 (above q)) (dput q (some {}) s.dict) n
      rw [get_dput, if_neg hn] at this
      rcases this with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, h2, above_pre _ _ (spaced_sub _ _ _ h3)⟩
    split
    · exact .inl rfl
    · exact key
theorem getLogger_root (q : T) (s : Reg) : (getLogger q s).root = s.root := by
  unfold getLogger; split; · rfl
  split <;> rfl

def val (n : T) (s : Reg) : Lgr := ((get n s.dict).getD none).getD {}
theorem acts_get (secs : List Sec) (hp : ∀ x ∈ secs, who x.qual = some x.qual) (p : (List T × List T) × Reg) (n : T) :
    val n (secs.foldl act p).2 = (secs.filter fun y => y.qual = n).foldl (fun l y => y.on l) (val n p.2) ∧
    (((∃ x ∈ secs, x.qual = n) ∨ ∃ l, get n p.2.dict = some (some l)) → ∃ l, get n (secs.foldl act p).2.dict = some (some l)) ∧
    ((∀ x ∈ secs, x.qual ≠ n) → get n (secs.foldl act p).2.dict = get n p.2.dict ∨ (get n p.2.dict = none ∧ get n (secs.foldl act p).2.dict = some none ∧ ∃ x ∈ secs, Below n x.qual)) ∧
    (secs.foldl act p).2.root = p.2.root := by
  induction secs generalizing p with
  | nil => exact ⟨rfl, by simp, fun _ => .inl rfl, rfl⟩
  | cons x r ih =>
    have hx := hp x (.head _)
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun y hy => hp y (.tail _ hy)) (act p x)
    have g := getLogger_get x.qual hx p.2 n
    have e2 : get n (act p x).2.dict = if x.qual = n then (get n (getLogger x.qual p.2).dict).map (·.map x.on) else get n (getLogger x.qual p.2).dict := by
      show get n (upd (who x.qual) x.on (getLogger x.qual p.2)).dict = _
      rw [hx, upd_get]
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [i1]
      by_cases h : x.qual = n
      · rw [List.filter_cons_of_pos (by simp [h]), List.foldl_cons]
        congr 1
        unfold val; rw [e2, if_pos h, g.1 h]; rfl
      · rw [List.filter_cons_of_neg (by simp [h])]
        congr 1
        unfold val; rw [e2, if_neg h]
        rcases g.2 h with h1 | ⟨h1, h2, _⟩
        · rw [h1]
        · rw [h1, h2]; rfl
    · intro h
      apply i2
      by_cases h' : x.qual = n
      · exact .inr ⟨_, by rw [e2, if_pos h', g.1 h']; rfl⟩
      · rcases h with ⟨y, hy, hn⟩ | ⟨l, hl⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hn h'
          · exact .inl ⟨y, hy, hn⟩
        · refine .inr ⟨l, ?_⟩
          rw [e2, if_neg h']
          rcases g.2 h' with h1 | ⟨h1, _⟩
          · rw [h1, hl]
          · rw [hl] at h1; cases h1
    · intro h
      have h' := h x (.head _)
      rw [e2, if_neg h'] at i3
      rcases g.2 h' with h1 | ⟨h1, h2, h3⟩
      · rcases i3 fun y hy => h y (.tail _ hy) with j | ⟨j1, j2, y, hy, j3⟩
        · exact .inl (j.trans h1)
        · exact .inr ⟨h1 ▸ j1, j2, y, .tail _ hy, j3⟩
      · rcases i3 fun y hy => h y (.tail _ hy) with j | ⟨j1, _⟩
        · exact .inr ⟨h1, j.trans h2, x, .head _, h3⟩
        · rw [h2] at j1; cases j1
    · rw [i4]
      show (upd (who x.qual) x.on (getLogger x.qual p.2)).root = _
      rw [hx, upd_root, getLogger_root]

/-! The children in the sorted list -/
theorem lt_below (q n : T) (h : Below q n) : q < n := by
  obtain ⟨t, rfl⟩ := h
  induction q with
  | nil => exact List.Lex.nil
  | cons a r ih => exact List.Lex.cons ih
theorem kidsFrom_mem (p : T) (l : List T) (n : T) : n ∈ kidsFrom p l ↔ n ∈ l ∧ p <+: n := by
  induction l with
  | nil => simp [kidsFrom]
  | cons a r ih =>
    have e : a.take p.length = p ↔ p <+: a := by rw [List.prefix_iff_eq_take, eq_comm]
    simp only [kidsFrom]
    by_cases h : a.take p.length = p
    · simp only [if_pos h, List.mem_cons, ih]
      constructor
      · rintro (rfl | h2)
        · exact ⟨.inl rfl, e.1 h⟩
        · exact ⟨.inr h2.1, h2.2⟩
      · rintro ⟨rfl | h2, h3⟩
        · exact .inl rfl
        · exact .inr ⟨h2, h3⟩
    · simp only [if_neg h, List.mem_cons, ih]
      constructor
      · exact fun h2 => ⟨.inr h2.1, h2.2⟩
      · rintro ⟨rfl | h2, h3⟩
        · exact absurd (e.2 h3) h
        · exact ⟨h2, h3⟩
theorem behind (l : List T) (hl : l.Pairwise (· < ·)) (q n : T) (hq : q ∈ l) (hn : n ∈ l) (h : q < n) : n ∈ l.drop (l.idxOf q + 1) := by
  induction l with
  | nil => cases hq
  | cons a r ih =>
    rw [List.pairwise_cons] at hl
    by_cases e : a = q
    · subst e
      simp only [List.idxOf_cons_self, List.drop_succ_cons, Nat.zero_add, List.drop_zero]
      rcases List.mem_cons.1 hn with rfl | hn
      · exact absurd h (List.lt_irrefl _)
      · exact hn
    · have hq' : q ∈ r := by rcases List.mem_cons.1 hq with rfl | h' <;> first | exact absurd rfl e | exact h'
      have hn' : n ∈ r := by
        rcases List.mem_cons.1 hn with rfl | h'
        · exact absurd (List.lt_trans h (hl.1 q hq')) (List.lt_irrefl _)
        · exact h'
      rw [List.idxOf_cons, show (a == q) = false by simp [e]]
      exact ih hl.2 hq' hn'
theorem acts_names (secs : List Sec) (p : (List T × List T) × Reg) (hs : p.1.1.Pairwise (· < ·)) (n : T) :
    (secs.foldl act p).1.1.Pairwise (· < ·) ∧
    (n ∈ (secs.foldl act p).1.1 ↔ n ∈ p.1.1 ∧ ∀ x ∈ secs, x.qual ≠ n) ∧
    (n ∈ (secs.foldl act p).1.1 → (n ∈ (secs.foldl act p).1.2 ↔ n ∈ p.1.2 ∨ ∃ x ∈ secs, x.qual ∈ p.1.1 ∧ Below x.qual n)) := by
  induction secs generalizing p with
  | nil => exact ⟨hs, by simp, by simp⟩
  | cons x r ih =>
    have nd : p.1.1.Nodup := hs.imp fun h e => by subst e; exact List.lt_irrefl _ h
    have hs' : (act p x).1.1.Pairwise (· < ·) := hs.sublist List.erase_sublist
    obtain ⟨i1, i2, i3⟩ := ih (act p x) hs'
    have m1 : ∀ m, m ∈ (act p x).1.1 ↔ m ≠ x.qual ∧ m ∈ p.1.1 := fun m => nd.mem_erase_iff
    simp only [List.foldl_cons]
    refine ⟨i1, ?_, ?_⟩
    · rw [i2, m1]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h2, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact fun e => h1 e.symm
        · exact h3 y hy
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun e => h2 x (.head _) e.symm, h1⟩, fun y hy => h2 y (.tail _ hy)⟩
    · intro h
      have h0 := (m1 n).1 (i2.1 h).1
      rw [i3 h]
      have hc : n ∈ (act p x).1.2 ↔ n ∈ p.1.2 ∨ (x.qual ∈ p.1.1 ∧ Below x.qual n) := by
        show n ∈ p.1.2 ++ (if x.qual ∈ p.1.1 then _ else []) ↔ _
        by_cases hq : x.qual ∈ p.1.1
        · rw [if_pos hq]; simp only [List.mem_append, kidsFrom_mem]
          constructor
          · rintro (h | h) <;> first | exact .inl h | exact .inr ⟨hq, h.2⟩
          · rintro (h | h) <;> first | exact .inl h | exact .inr ⟨behind _ hs _ _ hq h0.2 (lt_below _ _ h.2), h.2⟩
        · simp [hq]
      rw [hc]
      constructor
      · rintro ((h | h) | ⟨y, hy, h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨x, .head _, h⟩
        · exact .inr ⟨y, .tail _ hy, ((m1 _).1 h1).2, h2⟩
      · rintro (h | ⟨y, hy, h1, h2⟩)
        · exact .inl (.inl h)
        · by_cases e : y.qual = x.qual
          · exact .inl (.inr (e ▸ ⟨h1, h2⟩))
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact absurd rfl e
            · exact .inr ⟨y, hy, (m1 _).2 ⟨e, h1⟩, h2⟩

theorem handle_ok (ch : List T) (de : Int) (ex : List T) (nd : ex.Nodup) (s s' : Reg) (h : handleExisting ch de ex s = (.ok (), s')) (n : T) :
    s'.root = s.root ∧ get n s'.dict = if n ∈ ex then (get n s.dict).map (·.map fun l => if n ∈ ch then ⟨0, [], 1, l.disabled⟩ else { l with disabled := de }) else get n s.dict := by
  induction ex generalizing s with
  | nil => cases h; simp
  | cons a r ih =>
    rw [List.nodup_cons] at nd
    simp only [handleExisting] at h
    cases e : get a s.dict with
    | none => simp [e] at h
    | some o =>
      simp only [e] at h
      obtain ⟨h1, h2⟩ := ih nd.2 _ h
      refine ⟨h1.trans (by split <;> rfl), h2.trans ?_⟩
      by_cases hn : n = a
      · subst hn
        simp only [nd.1, if_false, List.mem_cons, true_or, if_true]
        by_cases hc : n ∈ ch <;> simp only [hc, if_true, if_false, upd_get]
      · have hn' : a ≠ n := fun e => hn e.symm
        have : ∀ f, get n (upd (some a) f s).dict = get n s.dict := fun f => by rw [upd_get, if_neg hn']
        simp only [List.mem_cons, hn, false_or]
        by_cases hc : a ∈ ch <;> simp only [hc, if_true, if_false, this]

theorem sorted_lt (l : List T) (nd : l.Nodup) : (sorted l).Pairwise (· < ·) := by
  have h1 : (sorted l).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; exact List.le_trans h1 h2) (fun a b => by simp; exact List.le_total a b) l
  have h2 : (sorted l).Nodup := (List.mergeSort_perm l _).nodup_iff.2 nd
  refine (h1.and h2).imp fun {a b} h => ?_
  have h3 : a ≤ b := by simpa using h.1
  exact Decidable.by_contra fun h4 => h.2 (List.le_antisymm h3 (List.not_lt.1 h4))

theorem installLoggersIs_proven : InstallLoggersIs := by
  intro c hs de s s' nd h
  unfold installLoggers at h
  cases e1 : c.sect (cs "loggers") with
  | none => simp [e1, key, lft] at h
  | some sec =>
  simp only [e1, key, lft, bnd_ok] at h
  cases e2 : get (cs "keys") sec with
  | none => simp [e2, key, lft] at h
  | some t =>
  simp only [e2, key, lft, bnd_ok] at h
  by_cases hr : cs "root" ∈ names t
  case neg => rw [if_pos hr] at h; cases h
  rw [if_neg (by simpa using hr)] at h
  cases e3 : c.sect (cs "logger_root") with
  | none => simp [e3, key, lft] at h
  | some rs =>
  simp only [e3, key, lft, bnd_ok] at h
  cases e4 : setLvl c none rs s with
  | mk r s1 =>
  cases r with
  | error e => simp [e4] at h
  | ok u =>
  obtain ⟨v, hv1, hv2⟩ := setLvl_ok _ _ _ _ _ e4
  simp only [e4, bnd_ok, clear_eq] at h
  cases e5 : setHs hs none rs (upd none (fun l => { l with handlers := [] }) s1) with
  | mk r s2 =>
  cases r with
  | error e => simp [e5] at h
  | ok u =>
  obtain ⟨t2, hl, ht1, ht2, ht3⟩ := tail_ok _ _ _ _ _ _ e5 (fun l => rfl)
  simp only [e5, bnd_ok] at h
  rw [hv2] at ht3
  have hd : s2.dict = s.dict := by rw [ht3]; rfl
  have hroot : s2.root = ⟨v.getD s.root.level, once hl, s.root.propagate, s.root.disabled⟩ := by rw [ht3]; rfl
  rw [hd] at h
  cases e6 : each c hs ((names t).erase (cs "root")) (sorted (s.dict.map (·.1))) [] s2 with
  | mk r s3 =>
  cases r with
  | error e => simp [e6] at h
  | ok p =>
  simp only [e6, bnd_ok] at h
  obtain ⟨secs, hs1, hs2⟩ := each_ok _ _ _ _ _ _ _ _ e6
  refine ⟨sec, t, ⟨[], v, 1, hl⟩, secs, rfl, e2, hr, ⟨rs, t2, rfl, ht1, hv1, ht2⟩, hs1, fun hp => ?_⟩
  have srt := sorted_lt _ nd
  have mem : ∀ n, n ∈ sorted (s.dict.map (·.1)) ↔ n ∈ s.dict.map (·.1) := fun n => (List.mergeSort_perm _ _).mem_iff
  have A := acts_get secs hp ((sorted (s.dict.map (·.1)), []), s2)
  have B := acts_names secs ((sorted (s.dict.map (·.1)), []), s2) srt
  rw [← hs2] at A B
  simp only [hd, val] at A B
  have nd2 : p.1.Nodup := (B []).1.imp fun h e => by subst e; exact List.lt_irrefl _ h
  have H := handle_ok _ _ _ nd2 _ _ h
  refine ⟨(H []).1.trans ((A []).2.2.2.trans hroot), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a1, a2, _⟩ := A x.qual
    obtain ⟨l, hl'⟩ := a2 (.inl ⟨x, hx, rfl⟩)
    rw [(H x.qual).2, if_neg fun hm => (((B x.qual).2.1.1 hm).2 x hx) rfl, hl']
    rw [hl'] at a1
    simp only [Option.getD_some] at a1
    rw [a1]
  · intro n o hn ho
    have hm : n ∈ s.dict.map (·.1) := (get_some n _).1 ⟨o, ho⟩
    have hx : n ∈ p.1 := (B n).2.1.2 ⟨(mem n).2 hm, hn⟩
    have hg : get n s3.dict = some o := by
      rcases (A n).2.2.1 hn with a | ⟨a, _⟩
      · rw [a, ho]
      · rw [ho] at a; cases a
    have hc := (B n).2.2 hx
    simp only [List.not_mem_nil, false_or, mem] at hc
    rw [(H n).2, if_pos hx, hg]
    refine congrArg some (congrArg (Option.map · o) (funext fun l => ?_))
    by_cases h' : n ∈ p.2
    · rw [if_pos h', if_pos (hc.1 h')]
    · rw [if_neg h', if_neg fun h2 => h' (hc.2 h2)]
  · intro n hn hm
    have hx : n ∉ p.1 := fun h' => hm ((mem n).1 ((B n).2.1.1 h').1)
    rw [(H n).2, if_neg hx]
    have hg : get n s.dict = none := (get_none n _).2 hm
    rcases (A n).2.2.1 hn with a | ⟨_, a, b⟩
    · exact .inl (a.trans hg)
    · exact .inr ⟨a, b⟩
end PyLean.TextLibs.Rt.Li
