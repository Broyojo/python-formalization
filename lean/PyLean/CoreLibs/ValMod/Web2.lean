import PyLean.CoreLibs.ValMod.WebLaws
import PyLean.CoreLibs.ValMod.Big
import PyLean.CoreLibs.NetMod.RpFile
import PyLean.CoreLibs.NetMod.CjCookie

/-! More functions of urllib.robotparser and http.cookiejar, and `Request._parse`, on actual values -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open Sm (Law law_of law_no law_gives ofE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### The entry for an agent -/

abbrev Groups := List (T × Ent)
def groupsV (g : Groups) : V := .dct (g.map fun p => (.str p.1, p.2.v))
def fileV (time : Int) (g : Groups) : V := .obj "RobotFileParser" [("groups", groupsV g), ("last_checked", .int time)]
section
variable (n : Nat)
def fiT (m : String) (a : List V) : Option M1 := match m, a with
  | "_.get(_)", [.dct d, k] => some (pure ((getV k d).getD .none))
  | "_.values()", [.dct d] => some (pure (.lst (d.map Prod.snd)))
  | "_.applies_to(_)", [e, u] => some (entryAppliesTo Wen n (e, u))
  | _, _ => none
table fiT
abbrev Wfi : World St V := vX (also (fiT n) txt) cmps
def fdT (m : String) (a : List V) : Option M1 := match m, a with
  | "_.mtime()", [f] => some (attrV "last_checked" f)
  | "_._find_entry(_)", [f, u] => some (rpFindEntry (Wfi n) n (f, u))
  | _, _ => none
table fdT
abbrev Wfd : World St V := vX (also (fdT n) txt) cmps
end
/-- The entry of the name itself, else the first that names the agent, else that of `*` -/
def entryFor (g : Groups) (u : T) : Option Ent := (g.lookup (lower u)).orElse fun _ => ((g.map Prod.snd).find? (named · (some u))).orElse fun _ => g.lookup [42]
def entO : Option Ent → V | some e => e.v | none => .none
theorem getE_v (k : T) (g : Groups) : getV (.str k) (g.map fun p => (.str p.1, p.2.v)) = (g.lookup k).map Ent.v := by
  induction g with
  | nil => rfl
  | cons p h ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, getV, List.lookup_cons, ih]
    by_cases h : a = k
    · subst h; simp
    · have : (k == a) = false := by simp [Ne.symm h]
      simp [h, this]
def entHit (u : T) : V → Bool | .obj _ ((_, .lst l) :: _) => l.any (hit (lower (product u))) | _ => false
theorem entHit_v (u : T) (e : Ent) : entHit u e.v = named e (some u) := by show (e.agents.map V.str).any _ = _; rw [List.any_map]; rfl
def findStep (u : T) (_ : V) (Q : Cells) (x : V) : (V ⊕ (V ⊕ V)) × Cells := (if entHit u x = true then .inr (.inr x) else .inl x, Q)
theorem run_find (u : T) (P : Cells) (l : List Ent) : ∀ b : V, ∃ b', runP (findStep u) (fun st => .inl st) (l.map Ent.v) b P = (match l.find? (named · (some u)) with | some e => .inr e.v | none => .inl b', P) := by
  induction l with
  | nil => intro b; exact ⟨b, rfl⟩
  | cons a l ih =>
    intro b
    by_cases h : named a (some u) = true
    · refine ⟨b, ?_⟩; simp [runP, findStep, entHit_v, h]
    · obtain ⟨b', h'⟩ := ih a.v
      refine ⟨b', ?_⟩
      rw [List.map_cons, runP]
      simp only [findStep, entHit_v, h, Bool.false_eq_true, ite_false, List.find?_cons]
      exact h'
theorem find_v (n : Nat) (time : Int) (g : Groups) (u : T) (hg : g.length < n) (hn : ∀ p ∈ g, p.2.agents.length < n) : Gives (rpFindEntry (Wfi n) n (fileV time g, .str u)) (entO (entryFor g u)) := fun s => by
  unfold rpFindEntry fileV groupsV entryFor
  run2 [getE_v]
  cases h : g.lookup (lower u) with
  | some e => exact ⟨[], by simp [entO, Ent.v, isNoneV, pure_run]⟩
  | none =>
    simp only [Option.map_none, Option.getD_none, isNoneV, Option.orElse_none]
    obtain ⟨A, P⟩ := s
    obtain ⟨c, hc⟩ := over_big (l := also (fiT n) txt) (t := cmps) (g := []) (e := {}) n (.lst (g.map fun p => p.2.v)) ((g.map Prod.snd).map Ent.v) A P (by rw [List.map_map]; rfl) (by simpa using hg) .none
      (fun (st : V) i6 => do
        let x12 ← entryAppliesTo Wen n (i6, .str u)
        let c13 ← pure (truthV x12)
        if c13 = true then return (.inr (.inr i6)) else return (.inl i6)) (fun st => (.inl st : V ⊕ V)) (findStep u) (fun b x hx Q hQ => ⟨hQ, fun r c => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        obtain ⟨c', h1⟩ := entryApplies_v n p.2 u (hn p hp) ⟨A, Q ++ r :: c⟩
        refine ⟨c ++ c', ?_⟩
        run [h1]
        unfold findStep
        rw [entHit_v]
        have : (p.2.agents.any fun a => a != [42] && hasSub (lower a) (lower (product u))) = named p.2 (some u) := rfl
        rw [this]
        by_cases h2 : named p.2 (some u) = true <;> simp [h2, pure_run]⟩)
    obtain ⟨b', h3⟩ := run_find u P (g.map Prod.snd) .none
    rw [h3] at hc
    refine ⟨c, ?_⟩
    run2 []
    rw [show List.map Prod.snd (List.map (fun p : T × Ent => (V.str p.1, p.2.v)) g) = g.map fun p => p.2.v by rw [List.map_map]; rfl, hc]
    cases h4 : (g.map Prod.snd).find? (named · (some u)) with
    | some e => simp [sumE, pure_run, entO]
    | none =>
      run2 [show cs "*" = [42] from rfl, getE_v]
      cases g.lookup [42] <;> rfl
/-- The attribute of the entry, or None; None too if no file was read -/
def ofEntry (at' : Ent → V) (a : Int × Groups × T) : V := if a.1 = 0 then .none else match entryFor a.2.1 a.2.2 with | some e => at' e | none => .none
theorem delay_v (n : Nat) (a : Int × Groups × T) (hg : a.2.1.length < n) (hn : ∀ p ∈ a.2.1, p.2.agents.length < n) : Gives (rpCrawlDelay (Wfd n) (fileV a.1 a.2.1, .str a.2.2)) (ofEntry Ent.delay a) := fun s => by
  obtain ⟨time, g, u⟩ := a
  obtain ⟨c, h⟩ := find_v n time g u hg hn s
  have h0 : attrV "last_checked" (fileV time g) = (pure (.int time) : M1) := rfl
  have h1 : ∀ e : Ent, isNoneV e.v = false := fun _ => rfl
  have h2 : ∀ e : Ent, attrI "delay" e.v = pure e.delay := fun _ => rfl
  unfold rpCrawlDelay ofEntry
  dsimp only
  generalize fileV time g = f at h h0
  by_cases ht : time = 0
  · exact ⟨[], by run2 [ht, h0]; simp⟩
  · refine ⟨c, ?_⟩
    have ht' : (time != 0) = true := by simp [ht]
    rw [ite_eq_right ht]
    run2 [h0, ht', h]
    cases entryFor g u with
    | none => rfl
    | some e => run2 [entO, h1, h2]
theorem rate_v (n : Nat) (a : Int × Groups × T) (hg : a.2.1.length < n) (hn : ∀ p ∈ a.2.1, p.2.agents.length < n) : Gives (rpRequestRate (Wfd n) (fileV a.1 a.2.1, .str a.2.2)) (ofEntry Ent.rate a) := fun s => by
  obtain ⟨time, g, u⟩ := a
  obtain ⟨c, h⟩ := find_v n time g u hg hn s
  have h0 : attrV "last_checked" (fileV time g) = (pure (.int time) : M1) := rfl
  have h1 : ∀ e : Ent, isNoneV e.v = false := fun _ => rfl
  have h2 : ∀ e : Ent, attrI "req_rate" e.v = pure e.rate := fun _ => rfl
  unfold rpRequestRate ofEntry
  dsimp only
  generalize fileV time g = f at h h0
  by_cases ht : time = 0
  · exact ⟨[], by run2 [ht, h0]; simp⟩
  · refine ⟨c, ?_⟩
    have ht' : (time != 0) = true := by simp [ht]
    rw [ite_eq_right ht]
    run2 [h0, ht', h]
    cases entryFor g u with
    | none => rfl
    | some e => run2 [entO, h1, h2]

/-! ### `str(cookie)` -/

structure Ck where
  name : T
  value : Option T
  domain : T
  path : T
  port : Option T
def Ck.v (c : Ck) : V := .obj "Cookie" [("name", .str c.name), ("value", optT c.value), ("domain", .str c.domain), ("path", .str c.path), ("port", optT c.port)]
def ckT (n : String) (a : List V) : Option M1 := match n, a with
  | "'%s=%s' % (_, _)", [.str a, .str b] => some (pure (.str (a ++ 61 :: b)))
  | "'<Cookie %s for %s>' % (_, _)", [.str a, .str b] => some (pure (.str (cs "<Cookie " ++ a ++ cs " for " ++ b ++ cs ">")))
  | _, _ => none
table ckT
abbrev Wck : World St V := vX (also ckT txt) cmps
/-- An empty value has its `=`, an empty port its colon; None has neither -/
def cookieText (c : Ck) : T := cs "<Cookie " ++ c.name ++ (match c.value with | some v => 61 :: v | none => []) ++ cs " for " ++ c.domain ++ (match c.port with | some p => 58 :: p | none => []) ++ c.path ++ cs ">"
theorem cookieStr_v (s : St) (c : Ck) : cookieStr Wck c.v s = (.ok (.str (cookieText c)), s) := by
  obtain ⟨n, v, d, p, q⟩ := c
  unfold cookieStr Ck.v cookieText
  cases v <;> cases q <;> run2 [optT] <;> simp [show cs ":" = [58] from rfl, show cs "" = [] from rfl]

end PyLean.CoreLibs.ValMod.Web
