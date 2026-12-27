import PyLean.CoreLibs.ArgMod.Build

/-! Exact statements for the containers: conflicts, adding and removing. Lib/argparse.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.ArgMod.Build

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod PyLean.CoreLibs.ArgMod.Small
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {E σ α β : Type}
def EachB (f : α → σ → Out E σ β → (σ → Prop) → Prop) : List α → σ → Out E σ β → (σ → Prop) → Prop
  | [], s, _, k => k s
  | x :: l, s, R, k => f x s R fun s => EachB f l s R k
theorem eachB_iff {f : α → σ → Out E σ β → (σ → Prop) → Prop} {m : α → XM E σ Unit} (h : ∀ x s R k, f x s R k ↔ Then (m x s) R fun _ s => k s) :
    ∀ l s R k, EachB f l s R k ↔ Then (eachX m l s) R fun _ s => k s
  | [], s, R, k => by unfold EachB eachX; exact (then_pure () s R fun _ s => k s).symm
  | x :: l, s, R, k => by
    unfold EachB eachX; rw [h, then_bind]
    exact then_congr fun _ s => eachB_iff h l s R k
end

section
variable {ω U α β : Type} [DecidableEq U] (W : World ω U) (S : Shop ω U)
theorem then_getB (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → BSt ω U → Prop) : Then ((getB : BM ω U (BSt ω U)) s) R k ↔ k s s := then_ok s s R k
theorem then_setB (f : BSt ω U → BSt ω U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Unit → BSt ω U → Prop) : Then ((setB f : BM ω U Unit) s) R k ↔ k () (f s) := then_ok () (f s) R k
theorem then_errB (c : String) (t : PStr) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : α → BSt ω U → Prop) : Then ((errB c t : BM ω U α) s) R k ↔ R = (.error (.py c t), s) := then_raise _ s R k
macro "stepsB" : tactic => `(tactic| simp only [then_bind, then_ite, then_pure, then_getB, then_setB, then_raise, then_errB])

/-! ### Conflicts -/

def HandlerIs (h : PStr) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Bool → BSt ω U → Prop) : Prop :=
  if h = cs "error" then k false s else if h = cs "resolve" then k true s else R = (.error (.py "ValueError" (cs "invalid conflict_resolution value: " ++ repr h)), s)
theorem handler_iff (h : PStr) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Bool → BSt ω U → Prop) : HandlerIs h s R k ↔ Then (getHandler h s) R k := by unfold HandlerIs getHandler; stepsB
def notIn (s : BSt ω U) : Out (Exc U) (BSt ω U) β := (.error (.py "ValueError" (cs "list.remove(x): x not in list")), s)
/-- The first `a` leaves `_actions`. -/
def RemBaseIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  if a ∈ (s.core c).acts then k (s.onCore c fun q => { q with acts := without a (s.core c).acts }) else R = notIn s
def DropIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  if a ∈ (s.cont c).gacts then k (s.onCont c fun q => { q with gacts := without a (s.cont c).gacts }) else R = notIn s
/-- A parser: `_actions` alone. An argument group: `_actions`, then its own list. -/
def RemPlainIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := match (s.cont c).sort with
  | .parser => RemBaseIs a c s R k
  | .group => RemBaseIs a c s R fun s => DropIs a c s R k
  | .mutex _ _ => k s
/-- An exclusive group: from the container that it is in, then its own list. -/
def RemoveIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := match (s.cont c).sort with
  | .mutex p _ => RemPlainIs a p s R fun s => DropIs a c s R k
  | _ => RemPlainIs a c s R k
theorem remBase_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : RemBaseIs a c s R k ↔ Then (removeBase a c s) R fun _ s => k s := by
  unfold RemBaseIs removeBase removeB; stepsB; rfl
theorem drop_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : DropIs a c s R k ↔ Then (dropGact a c s) R fun _ s => k s := by
  unfold DropIs dropGact removeB; stepsB; rfl
theorem remPlain_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : RemPlainIs a c s R k ↔ Then (removePlain a c s) R fun _ s => k s := by
  unfold RemPlainIs removePlain; stepsB
  cases (s.cont c).sort with
  | parser => exact remBase_iff a c s R k
  | group => dsimp only; stepsB; rw [remBase_iff]; exact then_congr fun _ s => drop_iff a c s R k
  | mutex p r => dsimp only; stepsB
theorem remove_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : RemoveIs a c s R k ↔ Then (removeAction a c s) R fun _ s => k s := by
  unfold RemoveIs removeAction; stepsB
  cases (s.cont c).sort with
  | mutex p r => dsimp only; stepsB; rw [remPlain_iff]; exact then_congr fun _ s => drop_iff a c s R k
  | _ => exact remPlain_iff a c s R k
/-- The option string leaves the old action and the dict; an action without any option string left is removed from the container that added it, which is an argument group also for an action of an exclusive group. -/
def ResolveIs (c : Nat) (q : PStr × Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  if q.1 ∈ (s.act q.2).opts then
    let s1 := s.onAct q.2 fun n => { n with opts := without q.1 (s.act q.2).opts }
    let s2 := s1.onCore c fun d => { d with optMap := d.optMap.filter fun r => decide (r.1 ≠ q.1) }
    if (s2.act q.2).opts = [] then RemoveIs q.2 (s2.act q.2).owner s2 R k else k s2
  else R = notIn s
theorem resolve_iff (c : Nat) (q : PStr × Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : ResolveIs c q s R k ↔ Then (resolveOne c q s) R fun _ s => k s := by
  unfold ResolveIs resolveOne removeB; stepsB
  by_cases h : q.1 ∈ (s.act q.2).opts
  · simp only [h, ite_true]
    rw [← remove_iff]
  · simp only [h, ite_false]; rfl
/-- No option string of the action is there: nothing happens. Else the handler: 'error' is an ArgumentError of the new action, with these option strings in its order; 'resolve' takes them one after the other from the old actions. -/
def ConflictIs (c a : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  let l := (s.act a).opts.filterMap fun o => ((s.core c).optMap.lookup o).map fun b => (o, b)
  if l = [] then k s
  else HandlerIs (s.cont c).handler s R fun resolve s0 =>
    if resolve then EachB (ResolveIs c) l s0 R k
    else R = (.error (.arg (nodeName (s.act a)) (cs (if l.length = 1 then "conflicting option string: " else "conflicting option strings: ") ++ join (cs ", ") (l.map (·.1)))), s0)
theorem conflict_iff (c a : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : ConflictIs c a s R k ↔ Then (checkConflict c a s) R fun _ s => k s := by
  unfold ConflictIs checkConflict conflictsOf conflictError; stepsB
  refine ite_iff Iff.rfl ?_
  rw [handler_iff]
  refine then_congr fun b s0 => ite_iff ?_ Iff.rfl
  exact eachB_iff (fun q s R k => resolve_iff c q s R k) _ s0 R k

/-! ### Adding -/

/-- The action is the last of `_actions`, its container is `c`, its option strings lead to it, and the flag is set if one of them looks like a negative number. -/
def joined (c a : Nat) (s : BSt ω U) : BSt ω U := { s with
  acts := s.acts.modify a fun n => { n with owner := c }
  cores := s.cores.modify (s.cont c).core fun q => { q with
    acts := q.acts ++ [a], optMap := (s.act a).opts.foldl (fun m o => put o a m) q.optMap, neg := q.neg || (s.act a).opts.any (negNumber W) } }
theorem act_modify (s : BSt ω U) (a b : Nat) (f : Node U → Node U) (hf : ∀ n, (f n).opts = n.opts) : ((s.onAct b f).act a).opts = (s.act a).opts := by
  unfold BSt.act BSt.onAct
  rw [List.getElem?_modify]
  cases s.acts[a]? with
  | none => rfl
  | some n => dsimp only [Option.map_eq_map, Option.map_some, Option.getD_some]; split <;> simp [hf]
theorem joined_eq (c a : Nat) (s : BSt ω U) : (let t := (s.onCore c fun k => { k with acts := k.acts ++ [a] }).onAct a fun n => { n with owner := c }
    t.onCore c fun k => { k with optMap := (t.act a).opts.foldl (fun m o => put o a m) k.optMap, neg := k.neg || (t.act a).opts.any (negNumber W) }) = joined W c a s := by
  dsimp only
  rw [act_modify _ a a (fun n => { n with owner := c }) fun _ => rfl]
  unfold joined BSt.onCore BSt.onAct BSt.act BSt.cont
  simp only [List.modify_modify_eq]
  rfl
def BaseAddIs (c a : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := ConflictIs c a s R fun s => k (joined W c a s)
theorem baseAdd_iff (c a : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : BaseAddIs W c a s R k ↔ Then (baseAdd W c a s) R fun _ s => k s := by
  unfold BaseAddIs baseAdd; stepsB
  rw [conflict_iff]
  exact then_congr fun _ s => by rw [← joined_eq]
/-- Last in the list of the group too. -/
def GroupAddIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := BaseAddIs W c a s R fun s => k (s.onCont c fun g => { g with gacts := g.gacts ++ [a] })
theorem groupAdd_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : GroupAddIs W a c s R k ↔ Then (groupAdd W a c s) R fun _ s => k s := by
  unfold GroupAddIs groupAdd; stepsB; exact baseAdd_iff ..
/-- A parser gives an option to `_optionals` and a positional to `_positionals`. -/
def PlainAddIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := match (s.cont c).sort with
  | .parser => GroupAddIs W a (if (s.act a).opts = [] then (s.cont c).pos else (s.cont c).opt) s R k
  | .group => GroupAddIs W a c s R k
  | .mutex _ _ => k s
theorem plainAdd_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : PlainAddIs W a c s R k ↔ Then (addPlain W a c s) R fun _ s => k s := by
  unfold PlainAddIs addPlain; stepsB
  cases (s.cont c).sort with
  | parser =>
    dsimp only
    rw [groupAdd_iff]
    by_cases h : (s.act a).opts = [] <;> simp [h]
  | group => exact groupAdd_iff ..
  | mutex p r => dsimp only; stepsB
/-- An exclusive group refuses a required action; else the action goes to the container that the group is in, then to its own list. -/
def AddIs (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop := match (s.cont c).sort with
  | .mutex p _ =>
    if truthy (attr (s.act a).attrs "required") then R = (.error (.py "ValueError" (cs "mutually exclusive arguments must be optional")), s)
    else PlainAddIs W a p s R fun s => k (s.onCont c fun g => { g with gacts := g.gacts ++ [a] })
  | _ => PlainAddIs W a c s R k
theorem add_iff (a c : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : AddIs W a c s R k ↔ Then (addAction W a c s) R fun _ s => k s := by
  unfold AddIs addAction; stepsB
  cases (s.cont c).sort with
  | mutex p r => dsimp only; stepsB; exact ite_iff Iff.rfl (plainAdd_iff ..)
  | _ => exact plainAdd_iff ..

/-! ### `add_argument` -/

def HelpCheckIs (c : Nat) (n : Node U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  if truthy (attr n.attrs "help") ∧ (s.cont c).sort = .parser then Tries (call (S.expand n) s) (fun _ s => k s) fun e s =>
    if isExc W e "ValueError" ∨ isExc W e "TypeError" ∨ isExc W e "KeyError" then R = (.error (.py "ValueError" (cs "badly formed help string")), s) else R = (.error e, s)
  else k s
def MetaCheckIs (c : Nat) (n : Node U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  if (s.cont c).sort = .parser then Tries (call (S.formatArgs n) s) (fun _ s => k s) fun e s =>
    if isExc W e "TypeError" then R = (.error (.py "ValueError" (cs "length of metavar tuple does not match nargs")), s) else R = (.error e, s)
  else k s
theorem tryB (m : BM ω U Unit) (h : Exc U → Option (BM ω U Unit)) (Q : Exc U → Prop) [∀ e, Decidable (Q e)] (t : PStr) (hh : ∀ e, h e = if Q e then some (errB "ValueError" t) else none)
    (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) :
    (Tries (m s) (fun _ s => k s) fun e s => if Q e then R = (.error (.py "ValueError" t), s) else R = (.error e, s)) ↔ Then (tryX m h s) R fun _ s => k s := by
  rw [then_try]
  refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  rw [hh]
  by_cases g : Q e
  · simp only [if_pos g]; stepsB
  · simp only [if_neg g]
theorem helpCheck_iff (c : Nat) (n : Node U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : HelpCheckIs W S c n s R k ↔ Then (checkHelp W S c n s) R fun _ s => k s := by
  unfold HelpCheckIs checkHelp; stepsB
  exact ite_iff (tryB _ _ _ _ (fun _ => rfl) s R k) Iff.rfl
theorem metaCheck_iff (c : Nat) (n : Node U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : MetaCheckIs W S c n s R k ↔ Then (checkMetavar W S c n s) R fun _ s => k s := by
  unfold MetaCheckIs checkMetavar; stepsB
  exact ite_iff (tryB _ _ _ _ (fun _ => rfl) s R k) Iff.rfl
/-- What stands for the type: what is registered for it, or itself. `_identity` passes; a callable passes if it is not the class `FileType`; anything else is a TypeError with its repr. A list cannot be looked up. -/
def TypeCheckIs (d : Core U) (t : Val U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  let no (r : PStr) (s : BSt ω U) := R = (.error (.py "TypeError" (r ++ cs " is not callable")), s)
  let obj : TVal U → Prop := fun
    | .ident => k s
    | .val (.other u) => if W.callable u ∧ ¬ S.fileType u then k s else Then (call (W.repr u) s) R fun r s =>
        if W.callable u then R = (.error (.py "TypeError" (r ++ cs " is a FileType class object, instance of it must be passed")), s) else no r s
    | .val v => Then (lift (reprM W v) s) R no
  match t with
  | .none => obj ((d.types.lookup .none).getD (.val t))
  | .bool b => obj ((d.types.lookup (.int (if b then 1 else 0))).getD (.val t))
  | .int n => obj ((d.types.lookup (.int n)).getD (.val t))
  | .str n => obj ((d.types.lookup (.str n)).getD (.val t))
  | .other u => obj ((d.types.lookup (.obj u)).getD (.val t))
  | .list _ => R = (.error (.py "TypeError" (cs "cannot use 'list' as a dict key (unhashable type: 'list')")), s)
theorem typeCheck_iff (d : Core U) (t : Val U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : TypeCheckIs W S d t s R k ↔ Then (checkType W S d t s) R fun _ s => k s := by
  unfold TypeCheckIs checkType
  have h : ∀ (key : TKey U) (t : Val U), (match (d.types.lookup key).getD (.val t) with
      | .ident => k s
      | .val (.other u) => if W.callable u ∧ ¬ S.fileType u then k s else Then (call (W.repr u) s) R fun r s =>
          if W.callable u then R = (.error (.py "TypeError" (r ++ cs " is a FileType class object, instance of it must be passed")), s) else R = (.error (.py "TypeError" (r ++ cs " is not callable")), s)
      | .val v => Then (lift (reprM W v) s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not callable")), s) : Prop) ↔
      Then ((match (d.types.lookup key).getD (.val t) with
        | .ident => pure ()
        | .val (.other u) => if ¬ W.callable u then (do
              let r ← call (W.repr u)
              errB "TypeError" (r ++ cs " is not callable"))
            else if S.fileType u then (do
              let r ← call (W.repr u)
              errB "TypeError" (r ++ cs " is a FileType class object, instance of it must be passed"))
            else pure ()
        | .val v => (do
              let r ← lift (reprM W v)
              errB "TypeError" (r ++ cs " is not callable")) : BM ω U Unit) s) R fun _ s => k s := by
    intro key t
    rcases (d.types.lookup key).getD (.val t) with _ | v
    · dsimp only; stepsB
    · cases v with
      | other u =>
        dsimp only; stepsB
        cases W.callable u <;> cases S.fileType u <;> simp
      | _ => dsimp only; stepsB
  cases t with
  | none => exact h .none _
  | bool b => cases b <;> exact h _ _
  | int n => exact h (.int n) _
  | str n => exact h (.str n) _
  | other u => exact h (.obj u) _
  | list l => dsimp only [keyOf]; stepsB; rfl
/-- What is there for `action`: a list is a TypeError; none for what is no class. -/
def ClassIs (d : Core U) (v : Val U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Option (Cls U) → BSt ω U → Prop) : Prop := match v with
  | .list _ => R = (.error (.py "TypeError" (cs "cannot use 'list' as a dict key (unhashable type: 'list')")), s)
  | v => k (findClass W S d v) s
theorem class_iff (d : Core U) (v : Val U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Option (Cls U) → BSt ω U → Prop) : ClassIs W S d v s R k ↔ Then (actionClass W S d v s) R k := by
  unfold ClassIs actionClass
  cases v <;> dsimp only <;> stepsB
  rfl
/-- The dest of option strings: that of the first with two prefix characters and more than two in all; else of the first with more than two; else of the first. The prefix characters go from its left end. -/
def destOf (chars : PStr) (args : List PStr) : Option PStr :=
  ((args.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars)).or ((args.find? fun o => decide (2 < o.length)).or args.head?)).map fun o => o.dropWhile fun c => decide (c ∈ chars)
theorem infer_eq (chars : PStr) (args : List PStr) : inferDest chars args 0 none = destOf chars args := by
  have h2 : ∀ (l : List PStr) (d : Option PStr), inferDest chars l 2 d = ((l.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars)).map (lstrip chars)).or d := by
    intro l
    induction l with
    | nil => intro d; rfl
    | cons o l ih =>
      intro d
      unfold inferDest
      by_cases h : o.length ≤ 2
      · have : ¬ 2 < o.length := by omega
        simp [h, this, ih]
      · have h' : 2 < o.length := by omega
        by_cases g : o[1]?.getD 0 ∈ chars <;> simp [h, h', g, ih]
  have h1 : ∀ (l : List PStr) (d : Option PStr), inferDest chars l 1 d = (((l.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars)).or (l.find? fun o => decide (2 < o.length))).map (lstrip chars)).or d := by
    intro l
    induction l with
    | nil => intro d; rfl
    | cons o l ih =>
      intro d
      unfold inferDest
      by_cases h : o.length ≤ 2
      · have : ¬ 2 < o.length := by omega
        simp [h, this, ih]
      · have h' : 2 < o.length := by omega
        by_cases g : o[1]?.getD 0 ∈ chars
        · simp [h, h', g]
        · simp only [h, h', g, h2, List.find?_cons, not_false_eq_true, ite_true, ite_false, decide_false, decide_true, and_false, Nat.lt_irrefl, show (1 : Nat) < 2 by omega]
          cases l.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars) <;> simp
  have e : (fun o : PStr => o.dropWhile fun c => decide (c ∈ chars)) = lstrip chars := rfl
  unfold destOf; rw [e]
  cases args with
  | nil => rfl
  | cons o l =>
    unfold inferDest
    by_cases h : o.length ≤ 2
    · have : ¬ 2 < o.length := by omega
      simp only [h, this, h1, List.find?_cons, false_and, decide_false, ite_true, List.head?_cons, show (0 : Nat) < 1 by omega]
      cases l.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars) <;> cases l.find? (fun o => decide (2 < o.length)) <;> simp
    · have h' : 2 < o.length := by omega
      by_cases g : o[1]?.getD 0 ∈ chars
      · simp [h, h', g]
      · simp only [h, h', g, h2, List.find?_cons, not_false_eq_true, ite_true, ite_false, decide_false, decide_true, and_false, show (0 : Nat) < 2 by omega]
        cases l.find? fun o => decide (2 < o.length ∧ o[1]?.getD 0 ∈ chars) <;> simp
end
end PyLean.CoreLibs.ArgMod.Build
