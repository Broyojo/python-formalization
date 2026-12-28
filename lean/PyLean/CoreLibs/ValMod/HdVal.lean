import PyLean.CoreLibs.ValMod.CsVal
import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.EmailRest.Header

/-!
`_normalize`, `__str__` and `__eq__` of a Header with actual chunks, and `_ascii_split` of an actual text: Lib/email/header.py:232-260, 264-268, 398-414, 490-510

A chunk is a text and a charset, of which only the name is looked at: two charsets are equal if their names are in lower case (Charset.__eq__, Lib/email/charset.py:283-287), and so is a charset and a text.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ValMod.Hd

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailRest
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open Csv (escB ofB low8 back8 isEnc)

abbrev Chunk := T × T
def csV (n : T) : V := .obj "Charset" [("input_charset", .str n)]
def Chunk.v (p : Chunk) : V := .tup [.str p.1, csV p.2]
def nameV (v : V) : T := match v with | .obj "Charset" [("input_charset", .str n)] => lower n | _ => []
def joinT (d : T) : List T → T | [] => [] | [a] => a | a :: r => a ++ d ++ joinT d r
/-- A character by which no blank has to be put: white space, a parenthesis or a backslash -/
def ctext (c : Nat) : Bool := isSpace c || c == 40 || c == 41 || c == 92
def repl (t : T) : T := t.map fun c => if c < 128 then c else 0xFFFD
def hdCall (n : String) (a : List V) : M V V V := match n, a with
  | "_.join(_)", [.str d, .lst l] => pure (.str (joinT d (l.filterMap fun v => match v with | .str t => some t | _ => none)))
  | "_._nonctext(_)", [_, .str [c]] => pure (.bool (ctext c))
  | "_.encode(_, _)", [.str t, .str _, .str _] => match escB t with | .ok b => pure (.byt b) | .error e => raise e
  | "_.decode(_, _)", [.byt b, .str _, .str _] => pure (.str (repl b))
  | n, a => (txt n a).getD unmodelled
/-- The state is the list `_chunks`. -/
def Bh0 : World V V := { vW (fun _ _ => none) cmps with
  call := hdCall
  attr := fun n v => match n, v with | "_chunks", .name "self" => fun s => (.ok s, s) | _, _ => unmodelled
  setattr := fun n o v => match n, o with | "_chunks", .name "self" => fun _ => (.ok (), v) | _, _ => unmodelled
  test := fun n a => match n, a with
    | "_ == _", [.obj c l, .obj d k] => pure (nameV (.obj c l) == nameV (.obj d k))
    | "_ == _", [.obj c l, .str t] => pure (nameV (.obj c l) == lower t)
    | "_ == _", [.obj c l, .none] => pure (nameV (.obj c l) == cs "none")
    | n, a => match cmps n a with | some b => pure b | none => unmodelled
  pair := fun v => match v with | .tup [a, b] => pure (a, b) | _ => unmodelled }
def self' : V := .name "self"
def normM (n : Nat) : M V V V := fun s => match runG (normalize (gW Bh0) n self') s with | (.ok _, s) => (.ok .none, s) | (.error e, s) => (.error e, s)
/-- With `_normalize()`, the body above -/
def Bh1 (n : Nat) : World V V := { Bh0 with call := fun m a => if m = "_._normalize()" then normM n else hdCall m a }
def chunksV (l : List Chunk) : V := .lst (l.map Chunk.v)
def normF (l : List Chunk) : Except V V := match runG (normalize (gW Bh0) (l.length + 1) self') (chunksV l) with | (.ok _, s) => .ok s | (.error e, _) => .error e
def strF (l : List Chunk) : Except V V := (runG (headerStr (gW (Bh1 (l.length + 1))) (l.length + 1) self') (chunksV l)).1
/-- With `str(self)`, the body above -/
def Bh2 (l : List Chunk) : World V V := { Bh0 with text := fun _ => match strF l with | .ok (.str t) => pure t | .ok _ => unmodelled | .error e => raise e }
def eqF (l : List Chunk) (o : T) : Except V V := (runG (headerEq (gW { Bh2 l with call := fun n a => match n, a with | "_ == _", [.str a, .str b] => pure (.bool (a == b)) | _, _ => unmodelled }) (self', .str o)) (chunksV l)).1

/-! ### The statement -/

/-- `r` holds for neighbours. -/
def Neigh {α : Type} (r : α → α → Prop) : List α → Prop | a :: b :: l => r a b ∧ Neigh r (b :: l) | _ => True
theorem neigh_cons {α : Type} {r : α → α → Prop} {a b : α} {l : List α} : Neigh r (a :: b :: l) ↔ r a b ∧ Neigh r (b :: l) := Iff.rfl
/-- `gs` are the runs of the chunks: put together they are the chunks, none is empty, all chunks of a run have equal charsets, and those of neighbours differ. -/
def Runs (l : List Chunk) (gs : List (List Chunk)) : Prop := gs.flatten = l ∧ (∀ g ∈ gs, g ≠ [] ∧ ∀ p ∈ g, ∀ q ∈ g, lower p.2 = lower q.2) ∧ Neigh (fun g h => ∀ p ∈ g, ∀ q ∈ h, lower p.2 ≠ lower q.2) gs
/-- A run as one chunk: its texts joined with a blank, and its first charset -/
def one (g : List Chunk) : Chunk := (joinT (cs " ") (g.map (·.1)), (g.head?.map (·.2)).getD [])
/-- No charset is called none (Header.append refuses it, as there is no codec of that name). -/
def Named (l : List Chunk) : Prop := ∀ p ∈ l, lower p.2 ≠ cs "none"
def NormLaw (f : List Chunk → Except V V) : Prop := ∀ l, Named l → (∃ gs, Runs l gs) ∧ ∀ gs, Runs l gs → f l = .ok (chunksV (gs.map one))
/-- Text of us-ascii -/
def Plain (p : Chunk) : Prop := lower p.2 = cs "us-ascii"
/-- `g` stands between the texts of two chunks that follow each other: a blank exactly if one of the two is us-ascii, the other is not, and the text of the one that is has no white space, parenthesis or backslash where they meet. -/
def Gap (a b : Chunk) (g : T) : Prop := (g = cs " " ∨ g = []) ∧ (g = cs " " ↔ (¬Plain a ∧ Plain b ∧ ∀ c, b.1.head? = some c → ctext c = false) ∨ (Plain a ∧ ¬Plain b ∧ ∀ c, a.1.getLast? = some c → ctext c = false))
def Unknown (p : Chunk) : Prop := lower p.2 = cs "unknown-8bit"
/-- The text that is shown for a chunk: for unknown-8bit U+FFFD stands for each byte that is not ASCII. -/
def Piece (p : Chunk) (t : T) : Prop := (¬Unknown p ∧ t = p.1) ∨ (Unknown p ∧ t.length = p.1.length ∧ ∀ i : Nat, ∀ c, p.1[i]? = some c → (c < 128 ∧ t[i]? = some c) ∨ (0xDC80 ≤ c ∧ c ≤ 0xDCFF ∧ t[i]? = some 0xFFFD))
/-- The whole text -/
inductive Shown : List Chunk → T → Prop
  | nil : Shown [] []
  | one (p : Chunk) (t : T) (h : Piece p t) : Shown [p] t
  | cons (p q : Chunk) (r : List Chunk) (t g u : T) (h : Piece p t) (hg : Gap p q g) (hr : Shown (q :: r) u) : Shown (p :: q :: r) (t ++ g ++ u)
/-- A chunk of unknown-8bit with a character that stands for no byte -/
def Bad (p : Chunk) : Prop := Unknown p ∧ ∃ c ∈ p.1, ¬(c < 128) ∧ ¬(0xDC80 ≤ c ∧ c ≤ 0xDCFF)
def StrLaw (f : List Chunk → Except V V) : Prop := ∀ l, Named l → ∀ gs, Runs l gs →
  ((∀ p ∈ l, ¬Bad p) → ∃ t, Shown (gs.map one) t ∧ f l = .ok (.str t)) ∧ ((∃ p ∈ l, Bad p) → ∃ x, f l = .error x ∧ isEnc x = true)
def EqLaw (str : List Chunk → Except V V) (f : List Chunk → T → Except V V) : Prop := ∀ l o t, str l = .ok (.str t) → f l o = .ok (.bool (decide (o = t)))

/-! ### _normalize -/

theorem eq_test (a b : T) (s : V) : Bh0.test "_ == _" [csV a, csV b] s = (.ok (lower a == lower b), s) := rfl
theorem eq_none (a : T) (s : V) : Bh0.test "_ == _" [csV a, .none] s = (.ok (lower a == cs "none"), s) := rfl
/-- The variables of the loop after a run `g` of the last charset -/
def nvars (done : List Chunk) (g : List Chunk) : List V × V × List V := match g with
  | [] => (done.map Chunk.v, .none, [])
  | p :: r => (done.map Chunk.v, csV p.2, (p :: r).map fun q => .str q.1)
theorem join_strs (d : T) (g : List Chunk) (s : V) : Bh0.call "_.join(_)" [.str d, .lst (g.map fun q => .str q.1)] s = (.ok (.str (joinT d (g.map (·.1)))), s) := by
  show ((Except.ok (V.str (joinT d ((g.map fun q : Chunk => V.str q.1).filterMap fun v => match v with | .str t => some t | _ => none))), s) : Except V V × V) = _
  rw [List.filterMap_map]
  congr 5
  induction g with
  | nil => rfl
  | cons p r ih => rw [List.filterMap_cons, List.map_cons, ← ih]; rfl
def nstep := fun (b : List V × V × List V) (x : V) => (do normalizeChunk Bh0 b (← Bh0.pair x) : M V V _)
theorem nstep_same (done g : List Chunk) (hg : g ≠ []) (p : Chunk) (h : ∀ q ∈ g, lower p.2 = lower q.2) (s : V) : nstep (nvars done g) p.v s = (.ok (nvars done (g ++ [p])), s) := by
  cases g with
  | nil => exact absurd rfl hg
  | cons q r =>
    have a1 := eq_test p.2 q.2 s
    rw [show (lower p.2 == lower q.2) = true by simpa using h q (by simp)] at a1
    unfold nstep normalizeChunk
    rw [bind_run, show Bh0.pair p.v s = (.ok (.str p.1, csV p.2), s) from rfl]
    dsimp only [nvars]
    rw [bind_run, a1]
    simp [pure_run, nvars]
theorem nstep_new (done g : List Chunk) (p : Chunk) (hn : lower p.2 ≠ cs "none") (h : ∀ q ∈ g, lower p.2 ≠ lower q.2) (s : V) : nstep (nvars done g) p.v s = (.ok (nvars (if g = [] then done else done ++ [one g]) [p]), s) := by
  unfold nstep normalizeChunk
  rw [bind_run, show Bh0.pair p.v s = (.ok (.str p.1, csV p.2), s) from rfl]
  cases g with
  | nil =>
    have a1 := eq_none p.2 s
    rw [show (lower p.2 == cs "none") = false by simpa using hn] at a1
    dsimp only [nvars]
    rw [bind_run, a1]
    rfl
  | cons q r =>
    have a1 := eq_test p.2 q.2 s
    rw [show (lower p.2 == lower q.2) = false by simpa using h q (by simp)] at a1
    dsimp only [nvars]
    rw [bind_run, a1]
    have a2 := join_strs (cs " ") (q :: r) s
    dsimp only
    simp only [Bool.false_eq_true, ite_false, bind_run, show Bh0.isNone (csV q.2) = false from rfl, TextLibs.Op.join, show Bh0.s " " = V.str (cs " ") from rfl, show Bh0.lst = V.lst from rfl, a2, pure_run]
    simp [nvars, one, Chunk.v, show Bh0.tup = V.tup from rfl]
theorem nrun (gs : List (List Chunk)) : ∀ (done g : List Chunk) (s : V), (∀ g ∈ gs, g ≠ [] ∧ (∀ p ∈ g, ∀ q ∈ g, lower p.2 = lower q.2) ∧ ∀ p ∈ g, lower p.2 ≠ cs "none") → Neigh (fun g h => ∀ p ∈ g, ∀ q ∈ h, lower p.2 ≠ lower q.2) (g :: gs) →
    ∃ done' g', listF nstep (gs.flatten.map Chunk.v) (nvars done g) s = (.ok (nvars done' g'), s) ∧ done' ++ (if g' = [] then [] else [one g']) = done ++ (if g = [] then [] else [one g]) ++ gs.map one := by
  induction gs with
  | nil => intro done g s _ _; exact ⟨done, g, rfl, by simp⟩
  | cons h gs ih =>
    intro done g s hs hc
    obtain ⟨h1, h2, h3⟩ := hs h (by simp)
    rw [neigh_cons] at hc
    have run : ∀ (r pre : List Chunk) (d : List Chunk), pre ≠ [] → pre ++ r = h → listF nstep (r.map Chunk.v) (nvars d pre) s = (.ok (nvars d h), s) := by
      intro r; induction r with
      | nil => intro pre d _ e; rw [List.append_nil] at e; subst e; rfl
      | cons p r ih =>
        intro pre d hp e
        rw [List.map_cons, listF_cons, nstep_same d pre hp p (fun q hq => h2 p (by rw [← e]; simp) q (by rw [← e]; simp [hq]))]
        exact ih (pre ++ [p]) d (by simp) (by simpa using e)
    cases h with
    | nil => exact absurd rfl h1
    | cons p r =>
      obtain ⟨d, g', e1, e2⟩ := ih (if g = [] then done else done ++ [one g]) (p :: r) s (fun g hg => hs g (by simp [hg])) hc.2
      refine ⟨d, g', ?_, ?_⟩
      · rw [List.flatten_cons, List.map_append, listF_append, List.map_cons, listF_cons, nstep_new done g p (h3 p (by simp)) (fun q hq => Ne.symm (hc.1 q hq p (by simp)))]
        dsimp only
        rw [run r [p] _ (by simp) rfl]
        exact e1
      · rw [e2]; by_cases hg : g = [] <;> simp [hg]
theorem runs_ex : ∀ l : List Chunk, ∃ gs, Runs l gs
  | [] => ⟨[], rfl, by simp, trivial⟩
  | p :: l => by
    obtain ⟨gs, h1, h2, h3⟩ := runs_ex l
    cases gs with
    | nil => simp at h1; subst h1; exact ⟨[[p]], by simp, by intro g hg; simp at hg; subst hg; exact ⟨by simp, by intro x hx y hy; simp at hx hy; rw [hx, hy]⟩, trivial⟩
    | cons g gs =>
      obtain ⟨q, r, rfl⟩ := List.exists_cons_of_ne_nil (h2 g (by simp)).1
      by_cases h : lower p.2 = lower q.2
      · refine ⟨(p :: q :: r) :: gs, by simp [← h1], ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · refine ⟨by simp, ?_⟩
            have key : ∀ x ∈ p :: q :: r, lower x.2 = lower q.2 := by
              intro x hx; rcases List.mem_cons.1 hx with rfl | hx
              · exact h
              · exact (h2 _ (by simp)).2 x hx q (by simp)
            exact fun x hx y hy => (key x hx).trans (key y hy).symm
          · exact h2 g (by simp [hg])
        · cases gs with
          | nil => trivial
          | cons g gs =>
            rw [neigh_cons] at h3 ⊢
            refine ⟨fun x hx y hy => ?_, h3.2⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · rw [h]; exact h3.1 q (by simp) y hy
            · exact h3.1 x hx y hy
      · refine ⟨[p] :: (q :: r) :: gs, by simp [← h1], ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨by simp, by intro x hx y hy; simp at hx hy; rw [hx, hy]⟩
          · exact h2 g hg
        · rw [neigh_cons]
          refine ⟨fun x hx y hy => ?_, h3⟩
          simp at hx; subst hx
          rw [(h2 (q :: r) (by simp)).2 y hy q (by simp)]; exact h
/-- `_normalize` with the loop as a recursion -/
def norm2 (l : List Chunk) : M V V Unit := do
  let _ ← Bh0.attr "_chunks" self'
  let v ← listF nstep (l.map Chunk.v) ([], .none, [])
  let chunks ← if v.2.2.isEmpty = true then pure v.1 else pure (v.1 ++ [Bh0.tup [← TextLibs.Op.join Bh0 " " (Bh0.lst v.2.2), v.2.1]])
  Bh0.setattr "_chunks" self' (Bh0.lst chunks)
theorem norm_run (n : Nat) (l : List Chunk) (hn : l.length < n) (hl : Named l) (gs : List (List Chunk)) (h : Runs l gs) : runG (normalize (gW Bh0) n self') (chunksV l) = (.ok (), chunksV (gs.map one)) := by
  have sm : SimAt (normalize (gW Bh0) n self') (norm2 l) (chunksV l) := by
    unfold normalize norm2
    refine SimAt.bind (Sim.up _ _) fun x a2 hx => ?_
    have : x = chunksV l := by injection hx with h1 h2; injection h1 with h1; exact h1.symm
    subst this
    refine SimAt.bind (Sim.at (sim_overP Bh0 n (chunksV l) (l.map Chunk.v) rfl (by simpa using hn) _ fun b p => ?_) _) fun x a3 _ => ?_
    · unfold normalizeChunk
      sim
    · obtain ⟨x1, x2, x3⟩ := x
      dsimp only
      refine Sim.at ?_ _
      sim
  rw [runG_at sm]
  obtain ⟨hf, hg, hc⟩ := h
  obtain ⟨d, g, e1, e2⟩ := nrun gs [] [] (chunksV l) (fun g hx => ⟨(hg g hx).1, (hg g hx).2, fun p hp => hl p (by rw [← hf]; exact List.mem_flatten.2 ⟨g, hx, hp⟩)⟩) (by cases gs with | nil => trivial | cons g gs => exact ⟨by simp, hc⟩)
  rw [hf] at e1
  simp only [ite_true, List.append_nil, List.nil_append] at e2
  unfold norm2
  rw [bind_run, show Bh0.attr "_chunks" self' (chunksV l) = (.ok (chunksV l), chunksV l) from rfl]
  dsimp only
  rw [bind_run, show (([], .none, []) : List V × V × List V) = nvars [] [] from rfl, e1]
  dsimp only
  cases g with
  | nil =>
    simp at e2; subst e2; rfl
  | cons p r =>
    have a2 := join_strs (cs " ") (p :: r) (chunksV l)
    simp only [nvars, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, bind_run, TextLibs.Op.join, show Bh0.s " " = V.str (cs " ") from rfl, show Bh0.lst = V.lst from rfl]
    rw [List.map_cons] at a2
    simp only [a2, pure_run]
    rw [← e2]
    simp only [List.cons_ne_nil, ite_false, chunksV, List.map_append]
    rfl
theorem normLaw_proven : NormLaw normF := fun l hl => ⟨runs_ex l, fun gs h => by unfold normF; rw [norm_run _ l (Nat.lt_succ_self _) hl gs h]⟩

/-! ### __str__ -/

theorem mem_join {d : T} {c : Nat} : ∀ {l : List T}, c ∈ joinT d l → c ∈ d ∨ ∃ t ∈ l, c ∈ t
  | [], h => by cases h
  | [a], h => .inr ⟨a, by simp, h⟩
  | a :: b :: r, h => by
    simp only [joinT, List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inr ⟨a, by simp, h⟩
    · exact .inl h
    · rcases mem_join (l := b :: r) h with h | ⟨t, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨t, by simp [h1], h2⟩
theorem join_mem {d : T} {c : Nat} : ∀ {l : List T}, (∃ t ∈ l, c ∈ t) → c ∈ joinT d l
  | [], ⟨_, h, _⟩ => by cases h
  | [a], ⟨t, h1, h2⟩ => by simp at h1; subst h1; exact h2
  | a :: b :: r, ⟨t, h1, h2⟩ => by
    simp only [joinT, List.mem_append]
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact .inl (.inl h2)
    · exact .inr (join_mem (l := b :: r) ⟨t, h1, h2⟩)
theorem join_empty : ∀ l : List T, joinT [] l = l.flatten
  | [] => rfl
  | [a] => by simp [joinT]
  | a :: b :: r => by simp [joinT, join_empty (b :: r)]
def headC (t : T) : Bool := match t.head? with | some c => ctext c | none => false
def lastC (t : T) : Bool := match t.getLast? with | some c => ctext c | none => false
theorem edge0 (n : Nat) (t : T) (s : V) : ∃ v, edgeSpace (Bh1 n) self' (.str t) 0 s = (.ok v, s) ∧ truthV v = headC t := by
  cases t with
  | nil => exact ⟨.str [], rfl, rfl⟩
  | cons c r => exact ⟨.bool (ctext c), rfl, rfl⟩
theorem edge1 (n : Nat) (t : T) (s : V) : ∃ v, edgeSpace (Bh1 n) self' (.str t) (-1) s = (.ok v, s) ∧ truthV v = lastC t := by
  rcases List.eq_nil_or_concat t with rfl | ⟨r, c, rfl⟩
  · exact ⟨.str [], rfl, rfl⟩
  · refine ⟨.bool (ctext c), ?_, by simp [truthV, lastC]⟩
    have e1 : (Bh1 n).truth (.str (r.concat c)) s = (.ok true, s) := by
      show (Except.ok (truthV (.str (r.concat c))), s) = _
      simp [truthV]
    have e2 : EmailMod.idx (Bh1 n) (.str (r.concat c)) ((Bh1 n).int (-1)) s = (.ok (.str [c]), s) := by
      show itemV (.str (r.concat c)) (-1) s = _
      unfold itemV
      simp only [show ¬((0 : Int) ≤ -1) by decide, ite_false, List.concat_eq_append, List.length_append, List.length_cons, List.length_nil]
      rw [if_pos (by omega), show (((r.length + (0 + 1) : Nat) : Int) + -1).toNat = r.length by omega]
      simp; rfl
    unfold edgeSpace andV
    simp only [bind_run, e1, ite_true, e2]
    rfl
def plainB (p : Chunk) : Bool := lower p.2 == cs "us-ascii"
theorem plain_iff {p : Chunk} : plainB p = true ↔ Plain p := by simp [plainB, Plain]
theorem noCharset_run (n : Nat) (p : Chunk) (hn : lower p.2 ≠ cs "none") (s : V) : noCharset (Bh1 n) (csV p.2) s = (.ok (plainB p), s) := by
  have a1 : (Bh1 n).test "_ == _" [csV p.2, (Bh1 n).none] s = (.ok (lower p.2 == cs "none"), s) := rfl
  have a2 : (Bh1 n).test "_ == _" [csV p.2, (Bh1 n).s "us-ascii"] s = (.ok (lower p.2 == lower (cs "us-ascii")), s) := rfl
  have a3 : lower (cs "us-ascii") = cs "us-ascii" := by decide +kernel
  rw [show (lower p.2 == cs "none") = false by simpa using hn] at a1
  rw [a3] at a2
  unfold noCharset
  rw [show (Bh1 n).isNone (csV p.2) = false from rfl]
  simp only [Bool.false_eq_true, ite_false, bind_run, a1, a2]; rfl
/-- The text of a chunk, or the exception -/
def pieceF (p : Chunk) : Except V T := if lower p.2 = cs "unknown-8bit" then (match escB p.1 with | .ok b => .ok (repl b) | .error e => .error e) else .ok p.1
/-- `__str__` finds the text of the chunk first. -/
def afterC (n : Nat) (v : List V × V × V) (c string : V) : M V V (List V × V × V) := do
  let (u, lastcs, lastspace) := v
  let (u, next) ← if u.isEmpty = true then pure (u, c) else do
    let hasspace ← edgeSpace (Bh1 n) self' string 0
    if (← noCharset (Bh1 n) lastcs) = false then
      if (← noCharset (Bh1 n) c) = false then pure (u, c) else
      if (← (Bh1 n).truth hasspace) = true then pure (u, c) else pure (u ++ [(Bh1 n).s " "], (Bh1 n).none)
    else if (← noCharset (Bh1 n) c) = true then pure (u, c) else
      if (← (Bh1 n).truth lastspace) = true then pure (u, c) else pure (u ++ [(Bh1 n).s " "], c)
  return (u ++ [string], next, ← edgeSpace (Bh1 n) self' string (-1))
def sstep (n : Nat) := fun (b : List V × V × V) (x : V) => (do strChunk (Bh1 n) self' b (← (Bh1 n).pair x) : M V V _)
theorem sstep_is (n : Nat) (b : List V × V × V) (p : Chunk) (s : V) : sstep n b p.v s = match pieceF p with | .ok t => afterC n b (csV p.2) (.str t) s | .error e => (.error e, s) := by
  obtain ⟨u, lc, ls⟩ := b
  have a1 : (Bh1 n).test "_ == _" [csV p.2, (Bh1 n).s "unknown-8bit"] s = (.ok (lower p.2 == lower (cs "unknown-8bit")), s) := rfl
  rw [show lower (cs "unknown-8bit") = cs "unknown-8bit" by decide +kernel] at a1
  unfold sstep strChunk pieceF
  rw [bind_run, show (Bh1 n).pair p.v s = (.ok (.str p.1, csV p.2), s) from rfl]
  dsimp only
  rw [bind_run, a1]
  dsimp only
  by_cases h : lower p.2 = cs "unknown-8bit"
  · rw [h]
    simp only [beq_self_eq_true, ite_true]
    rw [bind_run, show (Bh1 n).call "_.encode(_, _)" [.str p.1, (Bh1 n).s "ascii", (Bh1 n).s "surrogateescape"] s = (match escB p.1 with | .ok b => pure (.byt b) | .error e => raise e : M V V V) s from rfl]
    cases escB p.1 with
    | error e => rfl
    | ok b =>
      dsimp only
      rw [pure_run]; dsimp only
      rw [bind_run, show (Bh1 n).call "_.decode(_, _)" [.byt b, (Bh1 n).s "ascii", (Bh1 n).s "replace"] s = (.ok (.str (repl b)), s) from rfl]
      rfl
  · rw [show (lower p.2 == cs "unknown-8bit") = false by simpa using h]
    simp only [Bool.false_eq_true, ite_false, h, bind_run, pure_run]
    rfl
/-- What the variables say of the chunk before -/
def Rel (n : Nat) (p : Chunk) (lc ls : V) : Prop := (∀ s, noCharset (Bh1 n) lc s = (.ok (plainB p), s)) ∧ (Plain p → truthV ls = lastC p.1)
theorem piece_plain {p : Chunk} {t : T} (h : pieceF p = .ok t) (hp : Plain p) : t = p.1 := by
  unfold pieceF at h
  rw [ite_eq_right (by rw [show lower p.2 = _ from hp]; decide)] at h
  injection h with h; exact h.symm
def gapB (p q : Chunk) : Bool := (!plainB p && plainB q && !headC q.1) || (plainB p && !plainB q && !lastC p.1)
theorem gap_ok (p q : Chunk) : Gap p q (if gapB p q = true then cs " " else []) := by
  have e : gapB p q = true ↔ (¬Plain p ∧ Plain q ∧ ∀ c, q.1.head? = some c → ctext c = false) ∨ (Plain p ∧ ¬Plain q ∧ ∀ c, p.1.getLast? = some c → ctext c = false) := by
    have h1 : headC q.1 = false ↔ ∀ c, q.1.head? = some c → ctext c = false := by unfold headC; cases q.1.head? <;> simp
    have h2 : lastC p.1 = false ↔ ∀ c, p.1.getLast? = some c → ctext c = false := by unfold lastC; cases p.1.getLast? <;> simp
    rw [← h1, ← h2, ← plain_iff, ← plain_iff]
    unfold gapB; cases plainB p <;> cases plainB q <;> simp
  constructor
  · split <;> simp
  · rw [← e]; by_cases h : gapB p q = true <;> simp [h, cs]
theorem afterC_run (n : Nat) (p q : Chunk) (hq : lower q.2 ≠ cs "none") (u : List V) (hu : u ≠ []) (lc ls : V) (h : Rel n p lc ls) (t : T) (ht : pieceF q = .ok t) (s : V) :
    ∃ lc' ls', afterC n (u, lc, ls) (csV q.2) (.str t) s = (.ok (u ++ (if gapB p q = true then [.str (cs " ")] else []) ++ [.str t], lc', ls'), s) ∧ Rel n q lc' ls' := by
  obtain ⟨v0, e0, f0⟩ := edge0 n t s
  obtain ⟨v1, e1, f1⟩ := edge1 n t s
  have nq := noCharset_run n q hq
  have r1 : Rel n q (csV q.2) v1 := ⟨nq, fun hp => by rw [f1, piece_plain ht hp]⟩
  have ue : u.isEmpty = false := by cases u <;> simp at hu ⊢
  have tr : ∀ v, (Bh1 n).truth v s = (.ok (truthV v), s) := fun _ => rfl
  unfold afterC gapB
  simp only [ue, Bool.false_eq_true, ite_false, bind_run, e0, h.1 s]
  cases hp : plainB p
  · simp only [ite_true, bind_run, nq s]
    cases hq2 : plainB q
    · refine ⟨csV q.2, v1, ?_, r1⟩
      simp only [ite_true, bind_run, pure_run, e1]; simp
    · have : t = q.1 := piece_plain ht (plain_iff.1 hq2)
      simp only [Bool.true_eq_false, ite_false, bind_run, tr, f0, this]
      cases headC q.1
      · refine ⟨.none, v1, ?_, ⟨fun s => by rw [hq2]; rfl, r1.2⟩⟩
        rw [this] at e1
        simp only [Bool.false_eq_true, ite_false, bind_run, pure_run, e1]; simp; exact ⟨rfl, rfl⟩
      · refine ⟨csV q.2, v1, ?_, r1⟩
        rw [this] at e1
        simp only [ite_true, bind_run, pure_run, e1]; simp
  · simp only [Bool.true_eq_false, ite_false, bind_run, nq s]
    cases hq2 : plainB q
    · simp only [Bool.false_eq_true, ite_false, bind_run, tr, h.2 (plain_iff.1 hp)]
      cases lastC p.1
      · refine ⟨csV q.2, v1, ?_, r1⟩
        simp only [Bool.false_eq_true, ite_false, bind_run, pure_run, e1]; simp; rfl
      · refine ⟨csV q.2, v1, ?_, r1⟩
        simp only [ite_true, bind_run, pure_run, e1]; simp
    · refine ⟨csV q.2, v1, ?_, r1⟩
      simp only [ite_true, bind_run, pure_run, e1]; simp
theorem piece_ok {p : Chunk} : (¬Bad p → ∃ t, pieceF p = .ok t ∧ Piece p t) ∧ (Bad p → ∃ x, pieceF p = .error x ∧ isEnc x = true) := by
  have key : (∃ c ∈ p.1, ¬(c < 128) ∧ ¬(0xDC80 ≤ c ∧ c ≤ 0xDCFF)) ↔ ¬p.1.all back8 = true := by
    rw [List.all_eq_true]
    constructor
    · rintro ⟨c, h1, h2, h3⟩ h; have := h c h1; simp [back8] at this; omega
    · intro h; apply Classical.byContradiction; intro h2; apply h; intro c hc
      apply Classical.byContradiction; intro h3; exact h2 ⟨c, hc, by simp [back8] at h3; omega, by simp [back8] at h3; omega⟩
  unfold pieceF Bad Unknown Piece
  by_cases h : lower p.2 = cs "unknown-8bit"
  · rw [key, ite_eq_left h]; unfold escB
    by_cases h2 : p.1.all back8 = true
    · refine ⟨fun _ => ?_, fun h3 => absurd h2 h3.2⟩
      rw [ite_eq_left h2]
      refine ⟨_, rfl, .inr ⟨h, by simp [repl], fun i c hc => ?_⟩⟩
      have := List.all_eq_true.1 h2 c (List.mem_of_getElem? hc)
      simp only [back8, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [repl, List.getElem?_map, hc, Option.map_some, low8]
      rcases this with h3 | h3
      · left; exact ⟨h3, by simp [h3]⟩
      · right; refine ⟨h3.1, h3.2, ?_⟩
        rw [if_neg (show ¬c < 128 by omega), if_neg (by omega)]
    · refine ⟨fun h3 => absurd ⟨h, h2⟩ h3, fun _ => ?_⟩
      rw [ite_eq_right h2]; exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => ⟨_, rfl, .inl ⟨h, rfl⟩⟩, fun h2 => absurd h2.1 h⟩
theorem srun (n : Nat) (s : V) : ∀ (qs : List Chunk) (p : Chunk) (us : List T) (lc ls : V), us ≠ [] → Named qs → Rel n p lc ls →
    ((∀ q ∈ qs, ¬Bad q) → ∃ w lc' ls', listF (sstep n) (qs.map Chunk.v) (us.map .str, lc, ls) s = (.ok ((us ++ w).map .str, lc', ls'), s) ∧ ∀ t, Piece p t → Shown (p :: qs) (t ++ w.flatten)) ∧
    ((∃ q ∈ qs, Bad q) → ∃ x, (listF (sstep n) (qs.map Chunk.v) (us.map .str, lc, ls) s).1 = .error x ∧ isEnc x = true)
  | [], p, us, lc, ls, _, _, _ => ⟨fun _ => ⟨[], lc, ls, by simp [listF_nil, pure_run], fun t h => by simpa using Shown.one p t h⟩, fun h => by obtain ⟨_, h, _⟩ := h; cases h⟩
  | q :: qs, p, us, lc, ls, hu, hn, hr => by
    rw [List.map_cons, listF_cons, sstep_is]
    by_cases hb : Bad q
    · obtain ⟨x, h1, h2⟩ := piece_ok.2 hb
      exact ⟨fun h => absurd hb (h q (by simp)), fun _ => ⟨x, by rw [h1], h2⟩⟩
    · obtain ⟨t, h1, h2⟩ := piece_ok.1 hb
      obtain ⟨lc', ls', h3, h4⟩ := afterC_run n p q (hn q (by simp)) (us.map V.str) (by simpa using hu) lc ls hr t h1 s
      rw [h1]; dsimp only; rw [h3]; dsimp only
      have e : us.map V.str ++ (if gapB p q = true then [V.str (cs " ")] else []) ++ [.str t] = (us ++ (if gapB p q = true then [cs " "] else []) ++ [t]).map .str := by split <;> simp
      rw [e]
      obtain ⟨i1, i2⟩ := srun n s qs q (us ++ (if gapB p q = true then [cs " "] else []) ++ [t]) lc' ls' (by simp) (fun x hx => hn x (by simp [hx])) h4
      refine ⟨fun h => ?_, fun ⟨x, hx, hx2⟩ => ?_⟩
      · obtain ⟨w, a, b, h5, h6⟩ := i1 fun x hx => h x (by simp [hx])
        refine ⟨(if gapB p q = true then [cs " "] else []) ++ [t] ++ w, a, b, by rw [h5]; simp, fun tp hp => ?_⟩
        have := Shown.cons p q qs tp _ _ hp (gap_ok p q) (h6 t h2)
        have e2 : tp ++ ((if gapB p q = true then [cs " "] else []) ++ [t] ++ w).flatten = tp ++ (if gapB p q = true then cs " " else []) ++ (t ++ w.flatten) := by split <;> simp
        rw [e2]; exact this
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hx2 hb
        · exact i2 ⟨x, hx, hx2⟩
theorem one_bad {l : List Chunk} {gs : List (List Chunk)} (h : Runs l gs) : (∃ p ∈ l, Bad p) ↔ ∃ p ∈ gs.map one, Bad p := by
  obtain ⟨hf, hg, _⟩ := h
  subst hf
  have cs' : ∀ g ∈ gs, ∀ p ∈ g, lower (one g).2 = lower p.2 := by
    intro g hgs p hp
    cases g with
    | nil => cases hp
    | cons q r => exact (hg _ hgs).2 q (by simp) p hp
  constructor
  · rintro ⟨p, hp, h1, c, h2, h3⟩
    obtain ⟨g, h4, h5⟩ := List.mem_flatten.1 hp
    exact ⟨one g, List.mem_map_of_mem h4, by unfold Unknown; rw [cs' g h4 p h5]; exact h1, c, join_mem ⟨p.1, List.mem_map_of_mem h5, h2⟩, h3⟩
  · rintro ⟨_, hp, h1, c, h2, h3⟩
    obtain ⟨g, h4, rfl⟩ := List.mem_map.1 hp
    rcases mem_join h2 with h2 | ⟨t, h5, h6⟩
    · have : c = 32 := by simpa [cs] using h2
      omega
    · obtain ⟨p, h7, rfl⟩ := List.mem_map.1 h5
      exact ⟨p, List.mem_flatten.2 ⟨g, h4, h7⟩, by unfold Unknown; rw [← cs' g h4 p h7]; exact h1, c, h6, h3⟩
theorem one_named {l : List Chunk} {gs : List (List Chunk)} (h : Runs l gs) (hn : Named l) : Named (gs.map one) := by
  obtain ⟨hf, hg, _⟩ := h
  subst hf
  intro p hp
  obtain ⟨g, h4, rfl⟩ := List.mem_map.1 hp
  cases g with
  | nil => exact absurd rfl (hg _ h4).1
  | cons q r => exact hn q (List.mem_flatten.2 ⟨_, h4, by simp⟩)
theorem runs_len {l : List Chunk} {gs : List (List Chunk)} (h : Runs l gs) : gs.length ≤ l.length := by
  obtain ⟨hf, hg, hc⟩ := h
  subst hf; clear hc
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have ih' : gs.length ≤ gs.flatten.length := ih fun g h => hg g (by simp [h])
    have h1 := (hg g (by simp)).1
    have h2 : 0 < g.length := by cases g <;> simp at h1 ⊢
    rw [List.flatten_cons, List.length_append, List.length_cons]; omega
def str2 (n : Nat) (xs : List V) : M V V V := do
  do_ (Bh1 n) "_._normalize()" [self']
  let _ ← (Bh1 n).attr "_chunks" self'
  let v ← listF (sstep n) xs ([], .none, .none)
  TextLibs.Op.join (Bh1 n) "" ((Bh1 n).lst v.1)
theorem str_run (l : List Chunk) (hn : Named l) (gs : List (List Chunk)) (h : Runs l gs) : strF l = ((do
    let v ← listF (sstep (l.length + 1)) ((gs.map one).map Chunk.v) ([], .none, .none)
    TextLibs.Op.join (Bh1 (l.length + 1)) "" ((Bh1 (l.length + 1)).lst v.1) : M V V V) (chunksV (gs.map one))).1 := by
  have nr : do_ (Bh1 (l.length + 1)) "_._normalize()" [self'] (chunksV l) = (.ok (), chunksV (gs.map one)) := by
    unfold do_
    have : (Bh1 (l.length + 1)).call "_._normalize()" [self'] (chunksV l) = (.ok .none, chunksV (gs.map one)) := by
      show normM _ _ = _
      unfold normM; rw [norm_run _ l (Nat.lt_succ_self _) hn gs h]
    rw [bind_run, this]; rfl
  have sm : SimAt (headerStr (gW (Bh1 (l.length + 1))) (l.length + 1) self') (str2 (l.length + 1) ((gs.map one).map Chunk.v)) (chunksV l) := by
    unfold headerStr str2
    refine SimAt.bind (Sim.do_ _ _ _ (by decide) _) fun x a2 hx => ?_
    rw [nr] at hx
    have ha : chunksV (gs.map one) = a2 := by injection hx
    subst ha
    refine SimAt.bind (Sim.up _ _) fun x a2 hx => ?_
    have : x = chunksV (gs.map one) := by injection hx with h1 h2; injection h1 with h1; exact h1.symm
    subst this
    refine SimAt.bind (Sim.at (sim_overP _ _ _ _ rfl (by have := runs_len h; simp; omega) _ fun b p => ?_) _) fun x a3 _ => ?_
    · obtain ⟨u, lc, ls⟩ := b
      obtain ⟨t, c⟩ := p
      unfold strChunk edgeSpace andV noCharset
      sim
    · obtain ⟨x1, x2, x3⟩ := x
      exact Sim.up _ _
  unfold strF
  rw [runG_at sm]
  unfold str2
  rw [bind_run, nr]; dsimp only
  rw [bind_run, show (Bh1 (l.length + 1)).attr "_chunks" self' (chunksV (gs.map one)) = (.ok (chunksV (gs.map one)), chunksV (gs.map one)) from rfl]
theorem join_nil (n : Nat) (us : List T) (s : V) : TextLibs.Op.join (Bh1 n) "" ((Bh1 n).lst (us.map .str)) s = (.ok (.str us.flatten), s) := by
  show ((Except.ok (V.str (joinT [] ((us.map V.str).filterMap fun v => match v with | .str t => some t | _ => none))), s) : Except V V × V) = _
  rw [List.filterMap_map, join_empty]
  congr 4
  induction us with
  | nil => rfl
  | cons p r ih => rw [List.filterMap_cons]; exact congrArg (p :: ·) ih
theorem strLaw_proven : StrLaw strF := by
  intro l hl gs h
  have nn := one_named h hl
  have bb := one_bad h
  rw [str_run l hl gs h]
  generalize l.length + 1 = n
  have b1 : (∀ p ∈ l, ¬Bad p) ↔ ∀ p ∈ gs.map one, ¬Bad p := by
    constructor
    · intro h1 p hp hb; obtain ⟨q, h2, h3⟩ := bb.2 ⟨p, hp, hb⟩; exact h1 q h2 h3
    · intro h1 p hp hb; obtain ⟨q, h2, h3⟩ := bb.1 ⟨p, hp, hb⟩; exact h1 q h2 h3
  rw [b1, bb]
  generalize gs.map one = ps at nn ⊢
  generalize hs : chunksV ps = s
  clear hs
  rw [bind_run]
  cases ps with
  | nil => exact ⟨fun _ => ⟨[], .nil, congrArg Prod.fst (join_nil n [] s)⟩, fun ⟨_, h, _⟩ => by cases h⟩
  | cons p qs =>
    rw [List.map_cons, listF_cons, sstep_is]
    by_cases hb : Bad p
    · obtain ⟨x, h1, h2⟩ := piece_ok.2 hb
      exact ⟨fun h => absurd hb (h p (by simp)), fun _ => ⟨x, by rw [h1], h2⟩⟩
    · obtain ⟨t, h1, h2⟩ := piece_ok.1 hb
      obtain ⟨v1, e1, f1⟩ := edge1 n t s
      have h3 : afterC n ([], .none, .none) (csV p.2) (.str t) s = (.ok ([t].map .str, csV p.2, v1), s) := by
        unfold afterC
        simp only [List.isEmpty_nil, ite_true, bind_run, pure_run, e1]; rfl
      rw [h1]; dsimp only; rw [h3]; dsimp only
      obtain ⟨i1, i2⟩ := srun n s qs p [t] (csV p.2) v1 (by simp) (fun x hx => nn x (by simp [hx])) ⟨noCharset_run n p (nn p (by simp)), fun hp => by rw [f1, piece_plain h1 hp]⟩
      refine ⟨fun h => ?_, fun ⟨x, hx, hx2⟩ => ?_⟩
      · obtain ⟨w, a, b, h5, h6⟩ := i1 fun x hx => h x (by simp [hx])
        rw [h5]; dsimp only
        exact ⟨t ++ w.flatten, h6 t h2, by rw [join_nil]; simp⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hx2 hb
        · obtain ⟨y, h5, h6⟩ := i2 ⟨x, hx, hx2⟩
          refine ⟨y, ?_, h6⟩
          rcases h7 : listF (sstep n) (qs.map Chunk.v) ([t].map V.str, csV p.2, v1) s with ⟨_ | _, _⟩ <;> rw [h7] at h5
          · injection h5 with h5; subst h5; rfl
          · cases h5
def Beq (l : List Chunk) : World V V := { Bh2 l with call := fun n a => match n, a with | "_ == _", [.str a, .str b] => pure (.bool (a == b)) | _, _ => unmodelled }
theorem eqLaw_proven : EqLaw strF eqF := by
  intro l o t h
  have h1 : (Beq l).text self' (chunksV l) = (.ok t, chunksV l) := by
    show (match strF l with | .ok (.str t) => pure t | .ok _ => unmodelled | .error e => raise e : M V V T) (chunksV l) = _
    rw [h]; rfl
  show (runG (headerEq (gW (Beq l)) (self', .str o)) (chunksV l)).1 = _
  have sm : Sim (headerEq (gW (Beq l)) (self', .str o)) (headerEq (Beq l) (self', .str o)) := by unfold headerEq; exact Sim.bind (Sim.up _) fun _ => Sim.up _
  rw [runG_sim sm]
  unfold headerEq
  dsimp only
  rw [bind_run, h1]
  show Except.ok (V.bool (o == t)) = _
  by_cases h : o = t <;> simp [h]

/-! ### _ascii_split -/

def blank (c : Nat) : Bool := c == 32 || c == 9
/-- `re.split('([ \t]+)', t)`: what stands between the blanks, and the blanks -/
def reSplit : Nat → T → List T
  | 0, _ => []
  | n + 1, t =>
    let r := t.dropWhile fun c => !blank c
    if r = [] then [t.takeWhile fun c => !blank c] else (t.takeWhile fun c => !blank c) :: r.takeWhile blank :: reSplit n (r.dropWhile blank)
/-- `parts`, what is left of its iterator, and the calls of `_append_chunk` -/
structure Sp where
  parts : List T
  left : List T
  out : List (T × T)
def Bsp : World Sp V := { vW (fun _ _ => none) cmps with
  call := fun n a => match n, a with
    | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
    | "re.split(_, _)", [.str _, .str t] => fun s => (.ok (.name "parts"), { s with parts := reSplit (t.length + 1) t })
    | "_[_]", [.name "parts", .int 0] => fun s => match s.parts with | p :: _ => (.ok (.str p), s) | [] => (.error (bad "IndexError" "list index out of range"), s)
    | "_[:_] = _", [.name "parts", .int 0, .lst [.str t]] => fun s => (.ok .none, { s with parts := t :: s.parts })
    | "_.pop(_)", [.name "parts", .int 0] => fun s => match s.parts with | p :: r => (.ok (.str p), { s with parts := r }) | [] => (.error (bad "IndexError" "pop from empty list"), s)
    | "iter(_)", [.name "parts"] => fun s => (.ok (.name "it"), { s with left := s.parts })
    | "_._append_chunk(_, _)", [_, .str a, .str b] => fun s => (.ok .none, { s with out := s.out ++ [(a, b)] })
    | _, _ => unmodelled
  next := fun v => match v with | .name "it" => fun s => (match s.left with | p :: r => (.ok (some (.str p)), { s with left := r }) | [] => (.ok none, s)) | _ => unmodelled }
def splitF (fws t : T) : Except V (List (T × T)) := match asciiSplit Bsp ((fws ++ t).length + 2) (self', .str fws, .str t, .none) ⟨[], [], []⟩ with | (.ok _, s) => .ok s.out | (.error e, _) => .error e
/-- The pairs of white space and text: put together they are the text; the first of a pair has only blanks and tabs, the second has none; only the first pair can be without white space, and only the last without text. -/
def Pairs : Bool → List (T × T) → T → Prop
  | _, [], t => t = []
  | first, (w, p) :: r, t => ∃ u, t = w ++ p ++ u ∧ (∀ c ∈ w, blank c = true) ∧ (∀ c ∈ p, blank c = false) ∧ (w = [] → first = true ∧ p ≠ []) ∧ (p = [] → r = []) ∧ Pairs false r u
def SplitLaw (f : T → T → Except V (List (T × T))) : Prop := ∀ fws t, ∃ ps, f fws t = .ok ps ∧ Pairs true ps (fws ++ t)
def pairsOf : List T → List (T × T) | w :: p :: r => (w, p) :: pairsOf r | _ => []
theorem split_loop (f : Unit → M Sp V (Unit ⊕ Unit)) (h0 : ∀ P o, f () ⟨P, [], o⟩ = (.ok (.inr ()), ⟨P, [], o⟩)) (h1 : ∀ P o w, f () ⟨P, [w], o⟩ = (.ok (.inr ()), ⟨P, [], o⟩))
    (h2 : ∀ P o w p r, f () ⟨P, w :: p :: r, o⟩ = (.ok (.inl ()), ⟨P, r, o ++ [(w, p)]⟩)) : ∀ (n : Nat) (L P : List T) (o : List (T × T)), L.length < 2 * n → whileX Bsp f n () ⟨P, L, o⟩ = (.ok (), ⟨P, [], o ++ pairsOf L⟩)
  | 0, _, _, _, h => by omega
  | n + 1, [], P, o, _ => by unfold whileX; rw [bind_run, h0]; simp [pairsOf, pure_run]
  | n + 1, [w], P, o, _ => by unfold whileX; rw [bind_run, h1]; simp [pairsOf, pure_run]
  | n + 1, w :: p :: r, P, o, h => by
    unfold whileX; rw [bind_run, h2]; dsimp only
    rw [split_loop f h0 h1 h2 n r P (o ++ [(w, p)]) (by simp at h; omega)]
    simp [pairsOf]
theorem resplit_pairs : ∀ (n : Nat) (t : T), t.length < n → ∀ (w : T), (∀ c ∈ w, blank c = true) → (∀ c, t.head? = some c → blank c = false) → ∀ first : Bool, (w = [] → first = true ∧ t ≠ []) → Pairs first (pairsOf (w :: reSplit n t)) (w ++ t)
  | 0, t, h => by omega
  | n + 1, t, hn => by
    intro w hw ht first hf
    obtain ⟨p, r, rfl, hp, hr⟩ : ∃ p r, t = p ++ r ∧ (∀ c ∈ p, (!blank c) = true) ∧ ∀ c, r.head? = some c → blank c = true := by
      refine ⟨t.takeWhile fun c => !blank c, t.dropWhile fun c => !blank c, List.takeWhile_append_dropWhile.symm, fun c hc => ?_, fun c hc => ?_⟩
      · exact Wo.takeW_all _ _ c hc
      · have := Wo.dropW_head _ _ c hc; simpa using this
    have e1 : (p ++ r).takeWhile (fun c => !blank c) = p ∧ (p ++ r).dropWhile (fun c => !blank c) = r := by
      have h1 : ∀ p : T, (∀ c ∈ p, (!blank c) = true) → (p ++ r).takeWhile (fun c => !blank c) = p ∧ (p ++ r).dropWhile (fun c => !blank c) = r := by
        intro p; induction p with
        | nil => intro _; cases r with
          | nil => exact ⟨rfl, rfl⟩
          | cons c r => simp [List.takeWhile_cons, List.dropWhile_cons, hr c rfl]
        | cons c p ih => intro hp; have h2 := ih fun x hx => hp x (by simp [hx]); have h3 := hp c (by simp); simp [List.takeWhile_cons, List.dropWhile_cons, h3, h2.1, h2.2]
      exact h1 p hp
    unfold reSplit; dsimp only; rw [e1.1, e1.2]
    have hp' : ∀ c ∈ p, blank c = false := fun c hc => by simpa using hp c hc
    by_cases h : r = []
    · subst h
      rw [ite_eq_left rfl]
      exact ⟨[], by simp, hw, hp', fun h => ⟨(hf h).1, by simpa using (hf h).2⟩, fun _ => rfl, rfl⟩
    · rw [ite_eq_right h]
      obtain ⟨c, r', rfl⟩ := List.exists_cons_of_ne_nil h
      have hc := hr c rfl
      have hwne : (c :: r').takeWhile blank ≠ [] := by simp [List.takeWhile_cons, hc]
      have pne : p ≠ [] ∨ (p = [] ∧ False) := by
        by_cases h : p = []
        · subst h; have := ht c rfl; rw [hc] at this; cases this
        · exact .inl h
      have pn : p ≠ [] := by rcases pne with h | h; exact h; exact h.2.elim
      have ih := resplit_pairs n ((c :: r').dropWhile blank) (by
          have : ((c :: r').dropWhile blank).length ≤ r'.length := by rw [List.dropWhile_cons, if_pos hc]; exact (List.dropWhile_sublist _).length_le
          simp at hn ⊢; omega) ((c :: r').takeWhile blank) (fun c hc => Wo.takeW_all _ _ c hc) (fun c hc => by have := Wo.dropW_head _ _ c hc; simpa using this) false (fun h => absurd h hwne)
      rw [List.takeWhile_append_dropWhile] at ih
      exact ⟨c :: r', by simp, hw, hp', fun h => ⟨(hf h).1, pn⟩, fun h => absurd h pn, ih⟩
theorem resplit_len : ∀ (n : Nat) (t : T), (reSplit n t).length ≤ 2 * t.length + 1
  | 0, _ => by simp [reSplit]
  | n + 1, t => by
    unfold reSplit; dsimp only
    split
    · simp
    · rename_i h
      obtain ⟨c, r, hr⟩ := List.exists_cons_of_ne_nil h
      have h1 := Wo.dropW_head _ _ c (show (t.dropWhile fun c => !blank c).head? = some c by rw [hr]; rfl)
      have h2 : blank c = true := by simpa using h1
      have h3 := resplit_len n ((t.dropWhile fun c => !blank c).dropWhile blank)
      have h4 : ((t.dropWhile fun c => !blank c).dropWhile blank).length ≤ r.length := by rw [hr, List.dropWhile_cons, if_pos h2]; exact (List.dropWhile_sublist _).length_le
      have h5 : r.length + 1 ≤ t.length := by have := (List.dropWhile_sublist (l := t) fun c => !blank c).length_le; rw [hr] at this; simpa using this
      simp only [List.length_cons]; omega
/-- What the calls are for the parts -/
theorem split_run (fws t : T) (p : T) (ps : List T) (h : reSplit ((fws ++ t).length + 1) (fws ++ t) = p :: ps) : splitF fws t = .ok (pairsOf (if p = [] then ps else [] :: p :: ps)) := by
  have hl := resplit_len ((fws ++ t).length + 1) (fws ++ t)
  rw [h] at hl; simp only [List.length_cons] at hl
  unfold splitF asciiSplit
  dsimp only
  have a1 : EmailMod.add Bsp (.str fws) (.str t) ⟨[], [], []⟩ = (.ok (.str (fws ++ t)), ⟨[], [], []⟩) := rfl
  have a2 : Bsp.call "re.split(_, _)" [Bsp.s "([ \t]+)", .str (fws ++ t)] ⟨[], [], []⟩ = (.ok (.name "parts"), ⟨p :: ps, [], []⟩) := by rw [← h]; rfl
  have a3 : EmailMod.idx Bsp (.name "parts") (Bsp.int 0) ⟨p :: ps, [], []⟩ = (.ok (.str p), ⟨p :: ps, [], []⟩) := rfl
  have a4 : Bsp.truth (.str p) ⟨p :: ps, [], []⟩ = (.ok (!p.isEmpty), ⟨p :: ps, [], []⟩) := rfl
  have a5 : ∀ L, Bsp.call "iter(_)" [.name "parts"] ⟨L, [], []⟩ = (.ok (.name "it"), ⟨L, L, []⟩) := fun _ => rfl
  rw [bind_run, a1]; try dsimp only
  rw [bind_run, a2]; try dsimp only
  rw [bind_run, a3]; try dsimp only
  rw [bind_run, a4]; try dsimp only
  by_cases hp : p = []
  · subst hp
    have a6 : do_ Bsp "_.pop(_)" [.name "parts", Bsp.int 0] ⟨[] :: ps, [], []⟩ = (.ok (), ⟨ps, [], []⟩) := rfl
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [bind_run, a6]; try dsimp only
    rw [bind_run, a5]; try dsimp only
    rw [split_loop _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) _ _ _ _ (by omega)]; rfl
  · have a6 : do_ Bsp "_[:_] = _" [.name "parts", Bsp.int 0, Bsp.lst [Bsp.s ""]] ⟨p :: ps, [], []⟩ = (.ok (), ⟨[] :: p :: ps, [], []⟩) := rfl
    have : (!p.isEmpty) = true := by cases p <;> simp at hp ⊢
    simp only [this, ite_true, hp, ite_false]
    rw [bind_run, a6]; try dsimp only
    rw [bind_run, a5]; try dsimp only
    rw [split_loop _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) _ _ _ _ (by simp only [List.length_cons]; omega)]; rfl
theorem splitLaw_proven : SplitLaw splitF := by
  intro fws t
  generalize hu : fws ++ t = u
  have key : ∀ p ps, reSplit (u.length + 1) u = p :: ps → splitF fws t = .ok (pairsOf (if p = [] then ps else [] :: p :: ps)) := fun p ps h => split_run fws t p ps (by rw [hu]; exact h)
  cases u with
  | nil => exact ⟨[], key [] [] rfl, rfl⟩
  | cons c r =>
    cases hc : blank c
    · have e : reSplit ((c :: r).length + 1) (c :: r) = (c :: r.takeWhile fun c => !blank c) :: (reSplit ((c :: r).length + 1) (c :: r)).tail := by
        unfold reSplit; dsimp only
        rw [List.takeWhile_cons]; simp only [hc, Bool.not_false, ite_true]
        split <;> rfl
      have h := key _ _ e
      rw [ite_eq_right (by simp), ← e] at h
      refine ⟨_, h, ?_⟩
      exact resplit_pairs _ (c :: r) (Nat.lt_succ_self _) [] (by simp) (fun d hd => by injection hd with hd; subst hd; exact hc) true (fun _ => ⟨rfl, by simp⟩)
    · have e : reSplit ((c :: r).length + 1) (c :: r) = [] :: (c :: r).takeWhile blank :: reSplit (c :: r).length ((c :: r).dropWhile blank) := by
        rw [reSplit]
        rw [List.takeWhile_cons, List.dropWhile_cons]; simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [ite_eq_right (by simp)]
      have h := key _ _ e
      rw [ite_eq_left rfl] at h
      refine ⟨_, h, ?_⟩
      have := resplit_pairs (c :: r).length ((c :: r).dropWhile blank) (by
          rw [List.dropWhile_cons, if_pos hc]; have := (List.dropWhile_sublist (l := r) blank).length_le; simp; omega) ((c :: r).takeWhile blank) (fun c hc => Wo.takeW_all _ _ c hc) (fun c hc => Wo.dropW_head _ _ c hc) true (fun h => by simp [List.takeWhile_cons, hc] at h)
      rw [List.takeWhile_append_dropWhile] at this
      exact this

/-! ### What the statements speak of is there once. -/

theorem piece_unique {p : Chunk} {t t' : T} (h : Piece p t) (h' : Piece p t') : t = t' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h4, rfl⟩ | ⟨h4, h5, h6⟩
  · rfl
  · exact absurd h4 h1
  · exact absurd h1 h4
  · apply List.ext_getElem? ; intro i
    cases hi : p.1[i]? with
    | none => rw [List.getElem?_eq_none_iff] at hi; rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)]
    | some c => rcases h3 i c hi with ⟨a, b⟩ | ⟨a, a', b⟩ <;> rcases h6 i c hi with ⟨d, e⟩ | ⟨d, d', e⟩ <;> first | omega | (rw [b, e])
theorem gap_unique {a b : Chunk} {g g' : T} (h : Gap a b g) (h' : Gap a b g') : g = g' := by
  have h1 := h.2.trans h'.2.symm
  rcases h.1 with e | e <;> rcases h'.1 with e' | e' <;> subst e <;> subst e' <;> first | rfl | (simp [cs] at h1)
theorem shown_unique : ∀ {l : List Chunk} {t t' : T}, Shown l t → Shown l t' → t = t'
  | [], _, _, .nil, .nil => rfl
  | [_], _, _, .one _ _ h, .one _ _ h' => piece_unique h h'
  | _ :: _ :: _, _, _, .cons _ _ _ _ _ _ h hg hr, .cons _ _ _ _ _ _ h' hg' hr' => by rw [piece_unique h h', gap_unique hg hg', shown_unique hr hr']
theorem pairs_first {b : Bool} {w p : T} {r : List (T × T)} {t : T} (h : Pairs b ((w, p) :: r) t) :
    w = t.takeWhile blank ∧ p = (t.dropWhile blank).takeWhile (fun c => !blank c) ∧ Pairs false r ((t.dropWhile blank).dropWhile fun c => !blank c) := by
  obtain ⟨u, rfl, hw, hp, h1, h2, h3⟩ := h
  have hu : ∀ c, u.head? = some c → (!blank c) = false := by
    intro c hc
    cases r with
    | nil => rw [show u = [] from h3] at hc; cases hc
    | cons q r =>
      obtain ⟨v, rfl, hw', _, h4, _⟩ := h3
      cases hq : q.1 with
      | nil => exact absurd (h4 hq).1 (by simp)
      | cons d e => rw [hq] at hc; simp at hc; subst hc; rw [hw' d (by rw [hq]; simp)]; rfl
  have h5 : ∀ c, (p ++ u).head? = some c → blank c = false := by
    intro c hc
    cases p with
    | nil => rw [h2 rfl] at h3; rw [show u = [] from h3] at hc; cases hc
    | cons d e => simp at hc; subst hc; exact hp d (by simp)
  obtain ⟨a1, a2⟩ := Wo.dropW_split blank w (p ++ u) hw h5
  obtain ⟨a3, a4⟩ := Wo.dropW_split (fun c => !blank c) p u (fun c hc => by simp [hp c hc]) hu
  rw [List.append_assoc, a1, a2, a3, a4]; exact ⟨rfl, rfl, h3⟩
theorem pairs_empty {b : Bool} {w p : T} {r : List (T × T)} (h : Pairs b ((w, p) :: r) []) : False := by
  obtain ⟨u, h1, _, _, h2, _⟩ := h
  have : w = [] ∧ p = [] := by cases w <;> cases p <;> simp at h1 ⊢
  exact (h2 this.1).2 this.2
theorem pairs_unique : ∀ {ps qs : List (T × T)} {b : Bool} {t : T}, Pairs b ps t → Pairs b qs t → ps = qs
  | [], [], _, _, _, _ => rfl
  | [], (_, _) :: _, _, _, h, h' => by rw [show _ = [] from h] at h'; exact (pairs_empty h').elim
  | (_, _) :: _, [], _, _, h, h' => by rw [show _ = [] from h'] at h; exact (pairs_empty h).elim
  | (w, p) :: r, (w', p') :: r', _, _, h, h' => by
    obtain ⟨a, b, c⟩ := pairs_first h
    obtain ⟨a', b', c'⟩ := pairs_first h'
    rw [a, b, a', b', pairs_unique c c']
/-- The four functions; the text and the pairs that the statements speak of are there once. -/
def HeaderValues : Prop := NormLaw normF ∧ StrLaw strF ∧ EqLaw strF eqF ∧ SplitLaw splitF ∧ (∀ l t t', Shown l t → Shown l t' → t = t') ∧ ∀ b ps qs t, Pairs b ps t → Pairs b qs t → ps = qs
theorem headerValues_proven : HeaderValues := ⟨normLaw_proven, strLaw_proven, eqLaw_proven, splitLaw_proven, fun _ _ _ => shown_unique, fun _ _ _ _ => pairs_unique⟩

/-! ### Wrong functions -/

def flatV : Except V V → List T | .ok (.lst l) => l.filterMap (fun v => match v with | .tup [.str t, _] => some t | _ => none) | .ok (.str t) => [t] | _ => [[0]]
def u8 : T := cs "utf-8"
def asc : T := cs "us-ascii"
theorem low_u8 : lower u8 = u8 := by decide +kernel
theorem low_asc : lower asc = asc := by decide +kernel
theorem low_unk : lower (cs "unknown-8bit") = cs "unknown-8bit" := by decide +kernel
/-- joins the texts of a run without the blank -/
def norm_w1 (l : List Chunk) : Except V V := match l with | [(a, c), (b, d)] => if lower c = lower d then .ok (chunksV [(a ++ b, c)]) else normF l | l => normF l
/-- leaves the chunks as they are -/
def norm_w2 (l : List Chunk) : Except V V := .ok (chunksV l)
/-- looks at the first and the last chunk only -/
def norm_w3 (l : List Chunk) : Except V V := match l with | [(a, c), (b, d), (e, f)] => if lower c = lower f then .ok (chunksV [(a ++ cs " " ++ e, c), (b, d)]) else normF l | l => normF l
theorem norm_no (f : List Chunk → Except V V) (l : List Chunk) (gs : List (List Chunk)) (h1 : Named l) (h2 : Runs l gs) (h : flatV (f l) ≠ (gs.map one).map (·.1)) : ¬NormLaw f := by
  intro hf
  rw [(hf l h1).2 gs h2] at h; apply h
  show ((gs.map one).map Chunk.v).filterMap (fun v => match v with | .tup [.str t, _] => some t | _ => none) = _
  rw [List.filterMap_map]
  generalize gs.map one = ps; induction ps with
  | nil => rfl
  | cons p r ih => rw [List.filterMap_cons, List.map_cons, ← ih]; rfl
theorem runs2 (a b : T) : Runs [(a, u8), (b, u8)] [[(a, u8), (b, u8)]] := ⟨rfl, by intro g hg; simp at hg; subst hg; exact ⟨by simp, by intro p hp q hq; simp at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl⟩, trivial⟩
theorem runsS : ∀ l : List Chunk, Neigh (fun p q => lower p.2 ≠ lower q.2) l → Runs l (l.map fun p => [p]) := by
  intro l h
  refine ⟨by induction l with
    | nil => rfl
    | cons p r ih => cases r with
      | nil => rfl
      | cons q r => have := ih h.2; rw [List.map_cons, List.flatten_cons, this]; rfl, fun g hg => ?_, ?_⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; exact ⟨by simp, by intro x hx y hy; simp at hx hy; rw [hx, hy]⟩
  · induction l with
    | nil => trivial
    | cons p r ih => cases r with
      | nil => trivial
      | cons q r => exact ⟨by intro x hx y hy; simp at hx hy; subst hx; subst hy; exact h.1, ih h.2⟩
theorem named_of {l : List Chunk} (h : ∀ p ∈ l, p.2 = u8 ∨ p.2 = asc ∨ p.2 = cs "unknown-8bit") : Named l := by
  intro p hp; rcases h p hp with h | h | h <;> rw [h] <;> decide +kernel
theorem ne_ua : lower u8 ≠ lower asc := by rw [low_u8, low_asc]; decide
theorem norm_w1_no : ¬NormLaw norm_w1 := norm_no _ [(cs "a", u8), (cs "b", u8)] _ (named_of (by simp)) (runs2 _ _) (by decide +kernel)
theorem norm_w2_no : ¬NormLaw norm_w2 := norm_no _ [(cs "a", u8), (cs "b", u8)] _ (named_of (by simp)) (runs2 _ _) (by decide +kernel)
theorem norm_w3_no : ¬NormLaw norm_w3 := norm_no _ [(cs "a", u8), (cs "b", asc), (cs "c", u8)] _ (named_of (by simp)) (runsS _ ⟨ne_ua, ne_ua.symm, trivial⟩) (by decide +kernel)

/-- puts no blank between two chunks -/
def str_w1 (l : List Chunk) : Except V V := match l with | [(a, _), (b, _)] => .ok (.str (a ++ b)) | l => strF l
/-- puts a blank between any two -/
def str_w2 (l : List Chunk) : Except V V := match l with | [(a, _), (b, _)] => .ok (.str (a ++ cs " " ++ b)) | l => strF l
/-- looks at the wrong end of the text of us-ascii -/
def str_w3 (l : List Chunk) : Except V V := match l with | [(a, _), (b, _)] => .ok (.str (if headC a = true then a ++ b else a ++ cs " " ++ b)) | l => strF l
/-- shows the bytes of unknown-8bit as surrogates -/
def str_w4 (l : List Chunk) : Except V V := match l with | [(a, _)] => .ok (.str a) | l => strF l
theorem str_no (f : List Chunk → Except V V) (l : List Chunk) (hs : Neigh (fun p q => lower p.2 ≠ lower q.2) l) (h1 : Named l) (h2 : ∀ p ∈ l, ¬Bad p) (h : flatV (f l) ≠ flatV (strF l)) : ¬StrLaw f := by
  intro hf
  obtain ⟨t, a, b⟩ := (hf l h1 _ (runsS l hs)).1 h2
  obtain ⟨t', a', b'⟩ := (strLaw_proven l h1 _ (runsS l hs)).1 h2
  rw [b, b', shown_unique a a'] at h; exact h rfl
theorem good_ua {p : Chunk} (h : p.2 = u8 ∨ p.2 = asc) : ¬Bad p := fun hb => by
  have := hb.1; unfold Unknown at this
  rcases h with h | h <;> rw [h] at this
  · rw [low_u8] at this; exact absurd this (by decide)
  · rw [low_asc] at this; exact absurd this (by decide)
theorem str_w1_no : ¬StrLaw str_w1 := str_no _ [(cs "a", u8), (cs "b", asc)] ⟨ne_ua, trivial⟩ (named_of (by simp)) (by intro p hp; simp at hp; exact good_ua (by rcases hp with rfl | rfl <;> simp)) (by decide +kernel)
theorem str_w2_no : ¬StrLaw str_w2 := str_no _ [(cs "a", u8), (cs "(b", asc)] ⟨ne_ua, trivial⟩ (named_of (by simp)) (by intro p hp; simp at hp; exact good_ua (by rcases hp with rfl | rfl <;> simp)) (by decide +kernel)
theorem str_w3_no : ¬StrLaw str_w3 := str_no _ [(cs "a ", asc), (cs "b", u8)] ⟨ne_ua.symm, trivial⟩ (named_of (by simp)) (by intro p hp; simp at hp; exact good_ua (by rcases hp with rfl | rfl <;> simp)) (by decide +kernel)
theorem str_w4_no : ¬StrLaw str_w4 := str_no _ [([0xDCFF], cs "unknown-8bit")] trivial (named_of (by simp)) (by
  intro p hp; simp at hp; subst hp; rintro ⟨_, c, hc, h⟩; simp at hc; omega) (by decide +kernel)

/-- compares in lower case -/
def eq_w1 (l : List Chunk) (o : T) : Except V V := match strF l with | .ok (.str t) => .ok (.bool (lower o == lower t)) | r => r
/-- compares with the text of the first chunk -/
def eq_w2 (l : List Chunk) (o : T) : Except V V := .ok (.bool (o == (l.head?.map (·.1)).getD []))
/-- does not look at white space at the ends -/
def eq_w3 (l : List Chunk) (o : T) : Except V V := match strF l with | .ok (.str t) => .ok (.bool (strip o == strip t)) | r => r
def strT : Except V V → Option T | .ok (.str t) => some t | _ => none
def boolV : Except V V → Option Bool | .ok (.bool b) => some b | _ => none
theorem eq_no (f : List Chunk → T → Except V V) (l : List Chunk) (o t : T) (h1 : strT (strF l) = some t) (h : boolV (f l o) ≠ some (decide (o = t))): ¬EqLaw strF f := by
  intro hf
  have : strF l = .ok (.str t) := by
    unfold strF at h1 ⊢
    generalize (runG (headerStr (gW (Bh1 (l.length + 1))) (l.length + 1) self') (chunksV l)).1 = r at h1
    unfold strT at h1; split at h1
    · injection h1 with h1; subst h1; rfl
    · cases h1
  rw [hf l o t this] at h; exact h rfl
theorem eq_w1_no : ¬EqLaw strF eq_w1 := eq_no _ [(cs "a", asc)] (cs "A") (cs "a") (by decide +kernel) (by decide +kernel)
theorem eq_w2_no : ¬EqLaw strF eq_w2 := eq_no _ [(cs "a", u8), (cs "b", u8)] (cs "a") (cs "a b") (by decide +kernel) (by decide +kernel)
theorem eq_w3_no : ¬EqLaw strF eq_w3 := eq_no _ [(cs "a", asc)] (cs "a ") (cs "a") (by decide +kernel) (by decide +kernel)

/-- splits at every single blank -/
def split_w1 (fws t : T) : Except V (List (T × T)) := .ok ((ValMod.fields 32 (fws ++ t)).map fun p => (cs " ", p))
/-- puts the white space after the text that it follows -/
def split_w2 (fws t : T) : Except V (List (T × T)) := (splitF fws t).map fun l => l.map fun p => (p.2, p.1)
/-- leaves white space at the end out -/
def split_w3 (fws t : T) : Except V (List (T × T)) := (splitF fws t).map fun l => l.filter fun p => !p.2.isEmpty
/-- forgets the first white space -/
def split_w4 (_ t : T) : Except V (List (T × T)) := splitF [] t
theorem split_no (f : T → T → Except V (List (T × T))) (a t : T) (h : (match f a t with | .ok l => l | _ => []) ≠ match splitF a t with | .ok l => l | _ => []) : ¬SplitLaw f := by
  intro hf
  obtain ⟨p, h1, h2⟩ := hf a t
  obtain ⟨q, h3, h4⟩ := splitLaw_proven a t
  rw [h1, h3] at h; exact h (pairs_unique h2 h4)
theorem split_w1_no : ¬SplitLaw split_w1 := split_no _ [] (cs "a  b") (by decide +kernel)
theorem split_w2_no : ¬SplitLaw split_w2 := split_no _ (cs " ") (cs "a") (by decide +kernel)
theorem split_w3_no : ¬SplitLaw split_w3 := split_no _ [] (cs "a ") (by decide +kernel)
theorem split_w4_no : ¬SplitLaw split_w4 := split_no _ (cs " ") (cs "a") (by decide +kernel)
end PyLean.CoreLibs.ValMod.Hd
