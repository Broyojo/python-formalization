import PyLean.CoreLibs.Ilz.Whole

/-! A world for Ilz with real dicts: what the calls do when none fails. The dicts are lists of names and objects, the modules are a list too, and importlib finds the modules of another list. The pending names of a parent are read from it in Ilz/Table.lean, and difftest/corelibs_ilz.py compares it with python3. -/

namespace PyLean.CoreLibs.Ilz.Small
open PyLean.CoreLibs.Flp (T cs)

abbrev Name := List Nat
def nm (t : T) : Name := t.map Char.toNat
inductive Obj
  | none | no | yes | set | str (t : Name) | dict (n : Nat)
  /-- a module, whose dict is `dict n`; one of a subclass of the module type; another object, with the name of its type -/
  | mod (n : Nat) | submod (n : Nat) | other (n : Nat) (type : Name)
  /-- a spec: `_initializing` is not there, or it is this -/
  | spec (i : Option Bool)
  /-- a tuple, of str and other objects with the names of their types -/
  | tuple (l : List (Name ⊕ Name))
  /-- a lazy import object: whether it is active, and the name and the fromlist that it has -/
  | lazy (active : Bool) (name : Name) (fromlist : List Name)
  | frame (top : Bool)
  | err (class' text : Name)
  deriving DecidableEq
abbrev Dict := List (Name × Obj)
def look (l : Dict) (k : Name) : Option Obj := (l.find? fun e => e.1 = k).map (·.2)
def put (l : Dict) (k : Name) (v : Obj) : Dict := if look l k = none then l ++ [(k, v)] else l.map fun e => if e.1 = k then (k, v) else e
def del (l : Dict) (k : Name) : Dict := l.filter fun e => e.1 ≠ k

/-- The first characters that fit in n bytes of UTF-8 -/
def cutBytes : Nat → Name → Name
  | _, [] => []
  | n, c :: l => let size := if c < 128 then 1 else if c < 2048 then 2 else if c < 65536 then 3 else 4; if size ≤ n then c :: cutBytes (n - size) l else []
structure Sd where
  /-- the dicts, and the first number that is free -/
  heap : Nat → Dict
  next : Nat
  modules : Dict
  /-- sys.lazy_modules; the modules that importlib finds -/
  lazySet : List Name
  finds : Dict
  top : Option Bool
  /-- what the filter answers, and the absolute name for a level above 0 -/
  decision : Obj
  absolute : Name ⊕ Obj
  /-- the calls of the filter and of PyImport_ImportModuleLevelObject() -/
  log : List (List Obj)
abbrev StD := St Obj Sd
def key : Obj → Name | .str t => t | _ => []
def num : Obj → Nat | .dict n => n | .mod n => n | .submod n => n | _ => 0
def words : Obj → List Name | .tuple l => l.map (fun x => match x with | .inl n => n | .inr n => n) | _ => []
def isMod : Obj → Bool | .mod _ => true | .submod _ => true | _ => false
def fail (s : StD) (c t : T) : Option Obj × StD := (none, { s with exc := some (.err (nm c) (nm t)) })
/-- importlib: None in sys.modules stops it; a module that it finds goes into sys.modules and is no longer in sys.lazy_modules; None when there is none -/
def find (s : StD) (name : Name) : Option Obj × StD := if look s.out.modules name = some .none then fail s (cs "ModuleNotFoundError") (cs "halted") else match look s.out.finds name with
  | some m => (some m, { s with out := { s.out with modules := put s.out.modules name m, lazySet := s.out.lazySet.filter fun x => x ≠ name } })
  | none => (some .none, s)
def D : World Obj Sd where
  nothing := .none
  no := .no
  id t := .str (nm t)
  call k s := match k with
    | .lookup n => (look s.out.modules (key n), s)
    | .getModule n => (look s.out.modules (key n), s)
    | .findWith n _ _ => find s (key n)
    | .loadChild _ n => match look s.out.modules (key n) with
      | some m => if m = .none then fail s (cs "ModuleNotFoundError") (cs "halted") else (some m, { s with out := { s.out with lazySet := s.out.lazySet.filter fun x => x ≠ key n } })
      | none => match find s (key n) with | (some .none, s) => fail s (cs "ModuleNotFoundError") (cs "no module") | r => r
    | .newDict => (some (.dict s.out.next), { s with out := { s.out with next := s.out.next + 1, heap := fun n => if n = s.out.next then [] else s.out.heap n } })
    | .join a b => (some (.str (key a ++ 46 :: key b)), s)
    | .pack o => (some (.tuple [.inl (key o)]), s)
    | .absName n _ l => if l = 0 then (if key n = [] then fail s (cs "ValueError") (cs "Empty module name") else (some (.str (key n)), s)) else match s.out.absolute with
      | .inl a => (some (.str a), s)
      | .inr e => (none, { s with exc := some e })
    | .vector _ args => match s.out.decision with
      | .err a b => (none, { s with exc := some (.err a b), out := { s.out with log := s.out.log ++ [args] } })
      | d => (some d, { s with out := { s.out with log := s.out.log ++ [args] } })
    | .importLevel n _ _ f _ => (some (.other 1 []), { s with out := { s.out with log := s.out.log ++ [[n, f]] } })
    | .newLazy _ _ n f => (some (.lazy false (key n) (words f)), s)
  num k s := match k with
    | .setAdd _ o => (0, { s with out := { s.out with lazySet := if key o ∈ s.out.lazySet then s.out.lazySet else s.out.lazySet ++ [key o] } })
    | .setItem d k v => (0, { s with out := { s.out with heap := fun n => if n = num d then put (s.out.heap n) (key k) v else s.out.heap n } })
    | .setDefault d k v => if look (s.out.heap (num d)) (key k) = none then (0, { s with out := { s.out with heap := fun n => if n = num d then put (s.out.heap n) (key k) v else s.out.heap n } }) else (1, s)
    | .contains d k => (if look (s.out.heap (num d)) (key k) = none then 0 else 1, s)
    | .pop d k => (if look (s.out.heap (num d)) (key k) = none then 0 else 1, { s with out := { s.out with heap := fun n => if n = num d then del (s.out.heap n) (key k) else s.out.heap n } })
    | .delItemIf d k test x => match look (s.out.heap (num d)) (key k) with
      | some v => if test v x ≠ 0 then (1, { s with out := { s.out with heap := fun n => if n = num d then del (s.out.heap n) (key k) else s.out.heap n } }) else (0, s)
      | none => (0, s)
    | .isInitializing o => (if o = .spec (some true) then 1 else 0, s)
    | .isTrue o => (if o = .yes then 1 else 0, s)
    | .discardLazy n => (if key n ∈ s.out.lazySet then 1 else 0, { s with out := { s.out with lazySet := s.out.lazySet.filter fun x => x ≠ key n } })
  get k s := match k with
    | .item d k => (match look (s.out.heap (num d)) (key k) with | some v => .found v | none => .missing, s)
    | .attr o k => (if isMod o = true then (match look (s.out.heap (num o)) (key k) with | some v => .found v | none => .missing) else .missing, s)
  eff k s := match k with
    | .error c t => { s with exc := some (.err (nm (match c with | .valueError => cs "ValueError" | .typeError => cs "TypeError" | .syntaxError => cs "SyntaxError")) (nm t)) }
    | .format _ t o => { s with exc := some (.err (nm (cs "TypeError")) ((nm t).dropLast.dropLast ++ (match o with | .other _ n => n | .none => nm (cs "NoneType") | _ => []))) }
    | .formatText _ t n => { s with exc := some (.err (nm (cs "TypeError")) ((nm t).take ((nm t).length - 6) ++ cutBytes 200 (nm n))) }
    | .trim => s
  isStr o := match o with | .str _ => true | _ => false
  text := key
  items o := match o with | .tuple l => some (l.map fun x => match x with | .inl n => .str n | .inr n => .other 2 n) | _ => none
  typeName o := match o with | .other _ n => n.map Char.ofNat | _ => []
  dict o := .dict (num o)
  isModule o _ := isMod o
  isExactModule o _ := match o with | .mod _ => true | _ => false
  size d s := (s.heap (num d)).length
  isActive o _ := match o with | .lazy a _ _ => a | _ => false
  inlineValues o _ := match o with | .spec _ => true | _ => false
  inlineAttr o _ _ := match o with | .spec i => some (i.map fun b => if b = true then .yes else .no) | _ => none
  isException _ := true
  frame s := s.top.map .frame
  globalsOf _ _ := some (.dict 1)
  localsOf o _ := some (.dict (if o = .frame true then 1 else 2))
  findFails _ _ _ := none
  sub o a b _ := .ok (.str (((key o).take b).drop a))

theorem look_cons (a : Name × Obj) (l : Dict) (k : Name) : look (a :: l) k = if a.1 = k then some a.2 else look l k := by
  unfold look
  rw [List.find?_cons]
  by_cases h : a.1 = k <;> simp [h]
theorem look_append (k : Name) (v : Obj) (k' : Name) : ∀ l : Dict, look l k = none → look (l ++ [(k, v)]) k' = if k' = k then some v else look l k'
  | [], _ => by
    rw [List.nil_append, look_cons]
    by_cases h : k' = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun e => h e.symm), if_neg h]
  | a :: l, h => by
    rw [look_cons] at h
    by_cases c : a.1 = k
    · rw [if_pos c] at h; cases h
    · rw [if_neg c] at h
      rw [List.cons_append, look_cons, look_cons, look_append k v k' l h]
      by_cases e : a.1 = k'
      · rw [if_pos e, if_neg (fun q => c (e.trans q)), if_pos e]
      · rw [if_neg e, if_neg e]
theorem look_map (k : Name) (v : Obj) (k' : Name) : ∀ l : Dict, look l k ≠ none → look (l.map fun e => if e.1 = k then (k, v) else e) k' = if k' = k then some v else look l k'
  | [], h => absurd rfl h
  | a :: l, h => by
    rw [List.map_cons, look_cons, look_cons]
    by_cases c : a.1 = k
    · rw [if_pos c]
      by_cases e : k' = k
      · rw [if_pos e.symm, if_pos e]
      · rw [if_neg (fun q => e q.symm), if_neg e, if_neg (fun q => e (q.symm.trans c))]
        by_cases z : look l k = none
        · have : l.map (fun e => if e.1 = k then (k, v) else e) = l := by
            clear h
            induction l with
            | nil => rfl
            | cons b l ih =>
              rw [look_cons] at z
              by_cases y : b.1 = k
              · rw [if_pos y] at z; cases z
              · rw [if_neg y] at z
                rw [List.map_cons, if_neg y, ih z]
          rw [this]
        · rw [look_map k v k' l z, if_neg e]
    · rw [look_cons, if_neg c] at h
      rw [if_neg c, look_map k v k' l h]
      by_cases e : a.1 = k'
      · rw [if_pos e, if_pos e, if_neg (fun q => c (e.trans q))]
      · rw [if_neg e, if_neg e]
theorem look_put (l : Dict) (k k' : Name) (v : Obj) : look (put l k v) k' = if k' = k then some v else look l k' := by
  unfold put
  by_cases c : look l k = none
  · rw [if_pos c]; exact look_append k v k' l c
  · rw [if_neg c]; exact look_map k v k' l c
theorem look_del (k k' : Name) : ∀ l : Dict, look (del l k) k' = if k' = k then none else look l k'
  | [] => by unfold del look; simp
  | a :: l => by
    have ih := look_del k k' l
    unfold del at ih ⊢
    by_cases h : a.1 = k
    · rw [List.filter_cons_of_neg (by simpa using h), ih, look_cons]
      by_cases e : k' = k
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e, if_neg (fun q => e (q.symm.trans h))]
    · rw [List.filter_cons_of_pos (by simpa using h), look_cons, look_cons, ih]
      by_cases e : a.1 = k'
      · rw [if_pos e, if_pos e, if_neg (fun q => h (e.trans q))]
      · rw [if_neg e, if_neg e]
end PyLean.CoreLibs.Ilz.Small
