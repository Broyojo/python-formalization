import PyLean.TextLibs.Sh.TreeLaw

/-! A world in which the assumptions of `copytree_equal` hold, so that the law speaks of something -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

inductive Obj where
  | none | yes | no | flag (b : Bool) | copy | other
  | src (t : Tree)
  | entry (n : Nat) (t : Tree)
  | name (n : Nat)
  | path (p : Path)
  | text (c : Nat)
  | names (l : List (Nat × Tree))
abbrev View := Path → Option Node
def keep (o : Obj) : M View Obj Obj := pure o
def treeOf : Obj → Tree | .src t => t | .entry _ t => t | _ => .file 0
def pathOf : Obj → Path | .path p => p | _ => []
def put (p : Path) (t : Tree) : M View Obj Obj := fun v => (.ok .none, graft v p t)
/-- The steps, with `ct` for a nested `copytree` and `inner` for `_copytree` -/
def objWorld (ct : List Obj → M View Obj Obj) (inner : List Obj → M View Obj Obj) : World View Obj where
  none := .none
  bool := .flag
  int _ := .other
  str _ := .other
  tup _ := .other
  lst _ := .other
  glob _ := .other
  clo _ _ := .other
  exc _ _ := .other
  isNone o := match o with | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc _ _ := false
  attr _ o := match o with | .entry n _ => keep (.name n) | _ => keep .other
  setattr _ _ _ := pure ()
  call n a :=
    if n = "copytree(_, _, _, _, _, _, _)" then ct a else
    if n = "_copytree(entries=_, src=_, dst=_, symlinks=_, ignore=_, copy_function=_, ignore_dangling_symlinks=_, dirs_exist_ok=_)" then inner a else
    if n = "os.path.join(_, _)" then (match a with
      | [.path p, .name m] => keep (.path (p ++ [m]))
      | [x, .name m] => keep (.src (match treeOf x with | .dir l => (l.lookup m).getD (.file 0) | _ => .file 0))
      | _ => keep .other) else
    if n = "os.scandir(_)" ∨ n = "_.__enter__()" ∨ n = "list(_)" then (match a with
      | [.names l] => keep (.names l)
      | [x] => keep (match treeOf x with | .dir l => .names l | _ => .other)
      | _ => keep .other) else
    if n = "_.is_symlink()" then (match a with | [x] => keep (.flag (treeOf x).isLink) | _ => keep .other) else
    if n = "_.is_dir()" then (match a with | [x] => keep (.flag (treeOf x).isDir) | _ => keep .other) else
    if n = "os.readlink(_)" then (match a with | [x] => keep (match treeOf x with | .link c => .text c | _ => .other) | _ => keep .other) else
    if n = "os.symlink(_, _)" then (match a with | [.text c, .path p] => put p (.link c) | _ => keep .other) else
    if n = "_(_, _)" then (match a with | [.copy, x, .path p] => put p (treeOf x) | _ => keep .other) else
    if n = "os.makedirs(_, exist_ok=_)" then (match a with | [.path p, _] => put p (.dir []) | _ => keep .other) else keep .other
  num _ _ := pure 0
  test _ _ := pure false
  callKw _ _ _ := keep .other
  truth o := match o with | .yes => pure true | .flag b => pure b | _ => pure false
  text _ := pure []
  repr _ := pure []
  items _ := pure []
  pair _ := pure (.other, .other)
  triple _ := pure (.other, .other, .other)
  next _ := pure .none
  out := .other
def entriesOf : Obj → List Obj | .names l => l.map fun y => .entry y.1 y.2 | _ => []
def innerOf (ct : List Obj → M View Obj Obj) (a : List Obj) : M View Obj Obj := match a with
  | [o, x, b, s, i, c, d, e] => copytree_ (objWorld ct fun _ => keep .other) (entriesOf o) x b ⟨s, i, c, d, e⟩
  | _ => keep .other
def world : Nat → World View Obj
  | 0 => objWorld (fun _ => keep .other) (innerOf fun _ => keep .other)
  | n + 1 =>
    let ct := fun a => match a with
      | [x, b, s, i, c, d, e] => copytree (world n) x b ⟨s, i, c, d, e⟩
      | _ => keep .other
    objWorld ct (innerOf ct)
def Src (o : Obj) (t : Tree) : Prop := (o = .src t ∨ ∃ n, o = .entry n t) ∧ ∃ k, Fits k t
theorem src_tree {o : Obj} {t : Tree} (h : Src o t) : treeOf o = t := by rcases h with ⟨rfl | ⟨n, rfl⟩, _⟩ <;> rfl
set_option maxRecDepth 4000 in
theorem inner_eq (ct : List Obj → M View Obj Obj) (i j : List Obj → M View Obj Obj) (l : List Obj) (x b : Obj) (p : Opts Obj) : copytree_ (objWorld ct i) l x b p = copytree_ (objWorld ct j) l x b p := rfl
theorem lookup_of {l : List (Nat × Tree)} (h : (l.map Prod.fst).Nodup) {n : Nat} {t : Tree} (m : (n, t) ∈ l) : l.lookup n = some t := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨a, b⟩ := y
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with e | m
    · cases e; simp [List.lookup_cons]
    · have : n ≠ a := fun e => h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
      simp [List.lookup_cons, beq_eq_false_iff_ne.2 this, ih h.2 m]
theorem objFiles (ct : List Obj → M View Obj Obj) : Files (objWorld ct (innerOf ct)) .copy .yes .no Src (fun e n t => e = .entry n t ∧ ∃ k, Fits k t) (fun o p => o = .path p) (fun o c => o = .text c) id where
  audit a s := ⟨_, _, rfl, rfl⟩
  list x l s h := by
    refine ⟨.names l, .names l, .names l, .other, s, s, s, s, fun y => .entry y.1 y.2, ?_, rfl, rfl, rfl, rfl, fun y hy => ⟨rfl, ?_⟩, fun b p s => ?_⟩
    · rcases h with ⟨rfl | ⟨n, rfl⟩, _⟩ <;> rfl
    · obtain ⟨_, k, hk⟩ := h
      cases hk with | dir n _ _ c => exact ⟨n, c y hy⟩
    · exact congrFun (inner_eq ct (fun _ => keep .other) (innerOf ct) _ x b p) s
  entry e n t h := ⟨.inr ⟨n, h.1⟩, h.2⟩
  name e n t s h := by
    obtain ⟨rfl, _⟩ := h
    refine ⟨.name n, rfl, fun x l hx hm => ⟨.src t, ?_, .inl rfl, ‹_›⟩, fun b p hb => ⟨.path (p ++ [n]), by subst hb; rfl, rfl⟩⟩
    obtain ⟨hx, k, hk⟩ := hx
    cases hk with | dir _ _ nd c =>
    have := lookup_of nd hm
    rcases hx with rfl | ⟨m, rfl⟩ <;> · show (Except.ok (Obj.src ((l.lookup n).getD (.file 0))), s) = _; rw [this]; rfl
  yes _ := rfl
  nt _ := rfl
  islink e m t s h := by obtain ⟨rfl, _⟩ := h; exact ⟨_, rfl, rfl⟩
  isdir e m t s h := by obtain ⟨rfl, _⟩ := h; exact ⟨_, rfl, rfl⟩
  readlink x c s h := by rcases h with ⟨rfl | ⟨n, rfl⟩, _⟩ <;> exact ⟨_, rfl, rfl⟩
  symlink o c b p s h h' := by subst h h'; exact ⟨_, _, rfl, rfl⟩
  copy x c b p s h h' := by subst h'; rcases h with ⟨rfl | ⟨n, rfl⟩, _⟩ <;> exact ⟨_, _, rfl, rfl⟩
  stat a s := ⟨_, _, rfl, rfl⟩
  statLink a s := ⟨_, _, rfl, rfl⟩
  mkdir b p s h _ := by subst h; exact ⟨_, _, rfl, rfl⟩
/-- In this world a copy of any tree to an empty place gives the tree there. -/
theorem world_copies (n : Nat) (l : List (Nat × Tree)) (h : Fits (n + 1) (.dir l)) (p : Path) (v : View) (free : ∀ q, p <+: q → v q = none) :
    copytree (world n) (.src (.dir l)) (.path p) ⟨.yes, .none, .copy, .no, .no⟩ v = (.ok (.path p), graft v p (.dir l)) := by
  obtain ⟨s', e, rfl⟩ := copytree_equal (S := Src) (E := fun e n t => e = .entry n t ∧ ∃ k, Fits k t) (D := fun o p => o = .path p) (L := fun o c => o = .text c) (view := id) world .none .no (fun n => by cases n <;> exact objFiles _) (fun n => by cases n <;> rfl) (fun n a b s => rfl) n l h (.src (.dir l)) (.path p) p v ⟨.inl rfl, _, h⟩ rfl free
  exact e
end PyLean.TextLibs.Sh
