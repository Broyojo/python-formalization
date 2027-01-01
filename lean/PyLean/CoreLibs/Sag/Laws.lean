import PyLean.CoreLibs.Sag.Model

/-! What the functions of Sag do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Sag
open PyLean.CoreLibs.Flp (T cs)

/-- The texts with delim between them -/
def join (delim : Nat) : List Wide → Wide
  | [] => []
  | [p] => p
  | p :: q :: l => p ++ delim :: join delim (q :: l)

section
variable {O Q S : Type} (W : World O Q S)
/-- The entries are freed in order, the text of each before the entry. -/
def freed (entries : List Wide) (s : S) : S := entries.foldl (fun s v => W.freeNode (W.freeValue v s)) s
/-- The texts are appended in order; the first that fails ends it with its status. -/
inductive Copied (to : Target) : List Wide → S → Option Q → S → Prop
  | over {s} : Copied to [] s none s
  | fails {v l s q t} : W.append to v s = (some q, t) → Copied to (v :: l) s (some q) t
  | next {v l s t q u} : W.append to v s = (none, t) → Copied to l t q u → Copied to (v :: l) s q u
/-- A str is made of each text and comes into the list v, from number i on; the first that cannot be made ends it with NULL. At the end the answer is v. -/
inductive Fills (v : O) : Nat → List Wide → St O S → Option O × St O S → Prop
  | over {i s} : Fills v i [] s (some v, s)
  | fails {i x l s t} : W.str x s = (none, t) → Fills v i (x :: l) s (none, t)
  | next {i x l s w t r} : W.str x s = (some w, t) → Fills v (i + 1) l (W.setItem v i w t) r → Fills v i (x :: l) s r
/-- A new list with a str for each text -/
def Listed (n : Int) (l : List Wide) (s : St O S) (r : Option O × St O S) : Prop :=
  let m := W.newList n s
  (m.1 = none → r = (none, m.2)) ∧ ∀ v, m.1 = some v → Fills W v 0 l m.2 r
end

structure Fns where
  alloc : ∀ {O Q S : Type}, World O Q S → Wide → S → Option Wide × S
  append : ∀ {O Q S : Type}, World O Q S → List Wide → Wide → S → Int × List Wide × S
  clear : ∀ {O Q S : Type}, World O Q S → List Wide → S → List Wide × S
  readWarn : ∀ {O Q S : Type}, World O Q S → Kept → S → Option Q × Kept × S
  readX : ∀ {O Q S : Type}, World O Q S → Kept → S → Option Q × Kept × S
  makepath : ∀ {O Q S : Type}, World O Q S → Wide → Nat → St O S → Option O × St O S
  setPath : ∀ {O Q S : Type}, World O Q S → Wide → St O S → End O S
  makeArgv : ∀ {O Q S : Type}, World O Q S → Int → (Nat → Wide) → St O S → Option O × St O S
  setArgvEx : ∀ {O Q S : Type}, World O Q S → Int → Option (Nat → Wide) → Int → St O S → End O S
  setArgv : ∀ {O Q S : Type}, World O Q S → Int → Option (Nat → Wide) → St O S → End O S
def fns : Fns := ⟨fun W => alloc_ W, fun W => append_ W, fun W => clear_ W, fun W => readWarn_ W, fun W => readX_ W, fun W => makepath_ W, fun W => setPath_ W, fun W => makeArgv_ W, fun W => setArgvEx_ W, fun W => setArgv_ W⟩

structure Law (F : Fns) : Prop where
  alloc : ∀ {O Q S : Type} (W : World O Q S) v s, let c := W.calloc (W.runtime s); let d := W.wcsdup v c.2
    (c.1 = false → F.alloc W v s = (none, c.2)) ∧ (c.1 = true → (d.1 = false → F.alloc W v s = (none, W.freeNode d.2)) ∧ (d.1 = true → F.alloc W v s = (some v, d.2)))
  append : ∀ {O Q S : Type} (W : World O Q S) l v s, let e := F.alloc W v s
    (e.1 = none → F.append W l v s = (-1, l, e.2)) ∧ ∀ x, e.1 = some x → F.append W l v s = (0, l ++ [x], e.2)
  clear : ∀ {O Q S : Type} (W : World O Q S) l s, F.clear W l s = ([], freed W l s)
  readWarn : ∀ {O Q S : Type} (W : World O Q S) warn xopt s q t, Copied W .options warn s q t → (q = none → F.readWarn W ⟨warn, xopt⟩ s = (none, ⟨[], xopt⟩, freed W warn t)) ∧ (q ≠ none → F.readWarn W ⟨warn, xopt⟩ s = (q, ⟨warn, xopt⟩, t))
  readX : ∀ {O Q S : Type} (W : World O Q S) warn xopt s q t, Copied W .xoptions xopt s q t → (q = none → F.readX W ⟨warn, xopt⟩ s = (none, ⟨warn, []⟩, freed W xopt t)) ∧ (q ≠ none → F.readX W ⟨warn, xopt⟩ s = (q, ⟨warn, xopt⟩, t))
  makepath : ∀ {O Q S : Type} (W : World O Q S) parts delim s, delim ≠ 0 → parts ≠ [] → (∀ p ∈ parts, delim ∉ p) → Listed W parts.length parts s (F.makepath W (join delim parts) delim s)
  setPath : ∀ {O Q S : Type} (W : World O Q S) path s, let m := F.makepath W path 58 s
    (m.1 = none → F.setPath W path s = .fatal (cs "PySys_SetPath") (cs "can't create sys.path") m.2) ∧
    ∀ v, m.1 = some v → let c := W.setObject (cs "path") v m.2
      (c.1 ≠ 0 → F.setPath W path s = .fatal (cs "PySys_SetPath") (cs "can't assign sys.path") c.2) ∧ (c.1 = 0 → F.setPath W path s = .done c.2)
  makeArgv : ∀ {O Q S : Type} (W : World O Q S) argc argv s, Listed W argc ((List.range argc.toNat).map argv) s (F.makeArgv W argc argv s)
  setArgvEx : ∀ {O Q S : Type} (W : World O Q S) argc argv update s n a, (argc < 1 ∨ argv = none → n = 1 ∧ a = fun _ => []) → (∀ b, 1 ≤ argc → argv = some b → n = argc ∧ a = b) →
    let r := F.setArgvEx W argc argv update s
    let fatal (t : String) (s : St O S) : Prop := r = .fatal (cs "PySys_SetArgvEx") (cs t) s
    let m := F.makeArgv W n a s
    (m.1 = none → fatal "no mem for sys.argv" m.2) ∧
    ∀ av, m.1 = some av → let c := W.setObjectStr (cs "argv") av m.2
      (c.1 ≠ 0 → fatal "can't assign sys.argv" c.2) ∧
      (c.1 = 0 → (update = 0 → r = .done c.2) ∧
        (update ≠ 0 → let p := W.path0 ((List.range n.toNat).map a) c.2
          (p.1 = 0 → r = .done p.2.2) ∧
          (p.1 ≠ 0 → (p.2.1 = none → fatal "can't compute path0 from argv" p.2.2) ∧
            ∀ path0, p.2.1 = some path0 → let g := W.getAttr (cs "path") p.2.2
              (g.1 < 0 → fatal "can't get sys.path" g.2.2) ∧
              (0 ≤ g.1 → (g.2.1 = none → r = .done g.2.2) ∧
                ∀ l, g.2.1 = some l → let i := W.insert l 0 path0 g.2.2
                  (i.1 < 0 → fatal "can't prepend path0 to sys.path" i.2) ∧ (0 ≤ i.1 → r = .done i.2)))))
  setArgv : ∀ {O Q S : Type} (W : World O Q S) argc argv s, (W.isolated s.out = 0 → F.setArgv W argc argv s = F.setArgvEx W argc argv 1 s) ∧ (W.isolated s.out ≠ 0 → F.setArgv W argc argv s = F.setArgvEx W argc argv 0 s)
end PyLean.CoreLibs.Sag
