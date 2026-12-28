import PyLean.CoreLibs.ValMod.Web2
import PyLean.CoreLibs.ValMod.HttpList

/-! Statements about parse_http_list, the entry for an agent and `str(cookie)`, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open Sm (Law law_of law_no law_gives ofE)
open PyLean.CoreLibs.Cli (cs)

theorem le_sum (l : List Nat) (n : Nat) (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih => rw [List.sum_cons]; rcases List.mem_cons.1 h with rfl | h
                   · omega
                   · have := ih h; omega
/-- More than all the lists of the groups are long -/
def size (g : Groups) : Nat := g.length + (g.map fun p => p.2.agents.length).sum + 1
theorem size_big (g : Groups) : g.length < size g ∧ ∀ p ∈ g, p.2.agents.length < size g := by
  refine ⟨by unfold size; omega, fun p hp => ?_⟩
  have : p.2.agents.length ≤ (g.map fun p => p.2.agents.length).sum := le_sum _ _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  unfold size; omega
abbrev FindLaw := Law fun a : Int × Groups × T => .ok (entO (entryFor a.2.1 a.2.2))
abbrev DelayLaw := Law fun a : Int × Groups × T => .ok (ofEntry Ent.delay a)
abbrev RateLaw := Law fun a : Int × Groups × T => .ok (ofEntry Ent.rate a)
/-- The entry for an agent, its delay and its rate -/
def AgentValues : Prop :=
  FindLaw (fun a => rpFindEntry (Wfi (size a.2.1)) (size a.2.1) (fileV a.1 a.2.1, .str a.2.2)) ∧ DelayLaw (fun a => rpCrawlDelay (Wfd (size a.2.1)) (fileV a.1 a.2.1, .str a.2.2)) ∧
  RateLaw (fun a => rpRequestRate (Wfd (size a.2.1)) (fileV a.1 a.2.1, .str a.2.2)) ∧
  ∀ e u, named e (some u) = true ↔ ∃ a ∈ e.agents, a ≠ cs "*" ∧ ∃ x y, lower (product u) = x ++ lower a ++ y
theorem agentValues_proven : AgentValues :=
  ⟨law_gives (spec := fun a : Int × Groups × T => entO (entryFor a.2.1 a.2.2)) fun a => find_v _ _ _ _ (size_big a.2.1).1 (size_big a.2.1).2, law_gives (spec := ofEntry Ent.delay) fun a => delay_v _ a (size_big a.2.1).1 (size_big a.2.1).2,
   law_gives (spec := ofEntry Ent.rate) fun a => rate_v _ a (size_big a.2.1).1 (size_big a.2.1).2, robotValues_proven.2.2.2.1⟩
def en2 (l : List String) (d : Int) : Ent := { agents := l.map cs, delay := .int d, rate := .int d }
/-- The groups `*`, `bot` and `mybot`; the second agents tell which is found, by the attributes too -/
def gr : Groups := [(cs "*", en2 ["*"] 1), (cs "bot", en2 ["bot"] 2), (cs "mybot", en2 ["mybot"] 3)]
/-- What is not the entry: the numbers of the agents of the one that is found -/
def agentsOf : V → List Nat | .obj _ ((_, .lst (.str t :: _)) :: _) => 1 :: t | _ => []
theorem find_no (g : Groups → T → Option Ent) (a : Groups) (u : T) (h : agentsOf (entO (g a u)) ≠ agentsOf (entO (entryFor a u))) : ¬FindLaw fun a => pure (entO (g a.2.1 a.2.2)) := by
  intro hl
  obtain ⟨c, h1⟩ := hl (1, a, u) ⟨[], []⟩
  have : (Except.ok (entO (g a u)) : Except V V) = .ok (entO (entryFor a u)) := congrArg Prod.fst h1
  injection this with this
  exact h (by rw [this])
def byName (g : Groups) (u : T) : Option Ent := (g.map Prod.snd).find? (named · (some u))
/-- The first that names it, before the entry of the name itself; never that of `*`; the name only -/
theorem find_w1 : ¬FindLaw fun a => pure (entO ((byName a.2.1 a.2.2).orElse fun _ => a.2.1.lookup [42])) := find_no (fun g u => (byName g u).orElse fun _ => g.lookup [42]) gr (cs "MyBot") (by decide)
theorem find_w2 : ¬FindLaw fun a => pure (entO ((a.2.1.lookup (lower a.2.2)).orElse fun _ => byName a.2.1 a.2.2)) := find_no (fun g u => (g.lookup (lower u)).orElse fun _ => byName g u) gr (cs "x") (by decide)
theorem find_w3 : ¬FindLaw fun a => pure (entO ((a.2.1.lookup (lower a.2.2)).orElse fun _ => a.2.1.lookup [42])) := find_no (fun g u => (g.lookup (lower u)).orElse fun _ => g.lookup [42]) gr (cs "abot/1") (by decide)
def attrOr (at' : Ent → V) (o : Option Ent) : V := match o with | some e => at' e | none => .none
/-- Also if no file was read; that of `*` always; 0 for none -/
theorem delay_w1 : ¬DelayLaw fun a => ofE (.ok (attrOr Ent.delay (entryFor a.2.1 a.2.2))) := law_no _ (0, gr, cs "bot") (by decide)
theorem delay_w2 : ¬DelayLaw fun a => ofE (.ok (if a.1 = 0 then .none else attrOr Ent.delay (a.2.1.lookup [42]))) := law_no _ (1, gr, cs "bot") (by decide)
theorem delay_w3 : ¬DelayLaw fun a => ofE (.ok (if a.1 = 0 then .none else match entryFor a.2.1 a.2.2 with | some e => e.delay | none => .int 0)) := law_no _ (1, [], cs "bot") (by decide)
theorem rate_w1 : ¬RateLaw fun a => ofE (.ok (attrOr Ent.rate (entryFor a.2.1 a.2.2))) := law_no _ (0, gr, cs "bot") (by decide)
theorem rate_w2 : ¬RateLaw fun a => ofE (.ok (if a.1 = 0 then .none else attrOr Ent.rate (a.2.1.lookup [42]))) := law_no _ (1, gr, cs "bot") (by decide)
theorem rate_w3 : ¬RateLaw fun a => ofE (.ok (ofEntry Ent.delay a)) := law_no _ (1, [([42], { agents := [], delay := .int 5 })], cs "bot") (by decide)

abbrev CookieLaw := Law fun c : Ck => .ok (.str (cookieText c))
def CookieText : Prop := CookieLaw fun c => cookieStr Wck c.v
theorem cookieText_proven : CookieText := law_of fun c s => cookieStr_v s c
def ck (v p : Option String) : Ck := ⟨cs "n", v.map cs, cs "d", cs "/", p.map cs⟩
/-- None as the empty value; the empty value as None; without the port -/
theorem cookie_w1 : ¬CookieLaw fun c => ofE (.ok (.str (cookieText { c with value := some (c.value.getD []) }))) := law_no _ (ck none none) (by decide)
theorem cookie_w2 : ¬CookieLaw fun c => ofE (.ok (.str (cookieText { c with value := if c.value = some [] then none else c.value }))) := law_no _ (ck (some "") none) (by decide)
theorem cookie_w3 : ¬CookieLaw fun c => ofE (.ok (.str (cookieText { c with port := none }))) := law_no _ (ck none (some "80")) (by decide)

/-- For every text there are items by the grammar, and they are what the function gives, each without the white space around it. -/
def ItemsLaw' (f : Nat → T → M1) : Prop := ∀ n t, t.length + 1 < n → (∃ l, Items t l) ∧ ∀ l, Items t l → Gives (f n t) (.lst ((l.map strip).map .str))
def HttpListValues : Prop := ItemsLaw' fun n t => rqHttpList Whl n (.str t)
theorem httpListValues_proven : HttpListValues := httpList_is
def texts1 : List T → List Nat := fun l => l.flatMap fun t => t.length :: t
theorem list_no (g : T → List T) (t : T) (l : List T) (hl : Items t l) (h : texts1 (g t) ≠ texts1 (l.map strip)) : ¬ItemsLaw' fun _ t => pure (.lst ((g t).map .str)) := by
  intro hf
  obtain ⟨c, h1⟩ := (hf (t.length + 2) t (by omega)).2 l hl ⟨[], []⟩
  have h2 : (Except.ok (.lst ((g t).map .str)) : Except V V) = .ok (.lst ((l.map strip).map .str)) := congrArg Prod.fst h1
  injection h2 with h2
  injection h2 with h2
  have inj : ∀ a b : List T, a.map V.str = b.map V.str → a = b := fun a b h => (List.map_inj_right (fun x y h => by injection h)).1 h
  exact h (by rw [inj _ _ h2])
/-- `"a,b"` is one item. -/
theorem quoted_item : Items (cs "\"a,b\"") [cs "\"a,b\""] := .last _ _ (.quoted (cs "a,b") (cs "a,b") [] [] (.char _ _ _ (by decide) (.char _ _ _ (by decide) (.char _ _ _ (by decide) .nil))) .nil)
theorem escaped_item : Items (cs "\"\\a\"") [cs "\"a\""] := .last _ _ (.quoted (cs "\\a") (cs "a") [] [] (.pair _ _ _ .nil) .nil)
theorem empty_item : Items (cs ",a") [[], cs "a"] := .cons [] [] (cs "a") [cs "a"] .nil (.last _ _ (.char _ _ _ (by decide) .nil))
def run' (t : T) : List T := (t.foldl HL.step ⟨[], false, false, []⟩).out
def dropE (l : List T) : List T := if l.getLast? = some [] then l.dropLast else l
/-- Every comma divides; the backslash stays; empty items are left out everywhere -/
theorem list_w1 : ¬ItemsLaw' fun _ t => pure (.lst (((dropE (fields 44 t)).map strip).map .str)) := list_no (fun t => (dropE (fields 44 t)).map strip) _ _ quoted_item (by decide)
theorem list_w2 : ¬ItemsLaw' fun _ t => pure (.lst ((if 92 ∈ t then [t] else run' t).map .str)) := list_no (fun t => if 92 ∈ t then [t] else run' t) _ _ escaped_item (by decide)
theorem list_w3 : ¬ItemsLaw' fun _ t => pure (.lst (((run' t).filter (· ≠ [])).map .str)) := list_no (fun t => (run' t).filter (· ≠ [])) _ _ empty_item (by decide)
end PyLean.CoreLibs.ValMod.Web
