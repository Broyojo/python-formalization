import PyLean.CoreLibs.ValMod.Web
import PyLean.CoreLibs.ValMod.SmallLaws

/-! Statements about small functions of urllib.request and urllib.robotparser, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open Sm (Law law_of law_no law_gives ofE)
open PyLean.CoreLibs.Cli (cs)

theorem hasSub_iff (a t : T) : hasSub a t = true ↔ ∃ x y, t = x ++ a ++ y := by
  unfold hasSub
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨y, hy⟩ := List.isPrefixOf_iff_prefix.1 h
    exact ⟨t.take i, y, by rw [List.append_assoc, hy, List.take_append_drop]⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨x.length, by simp; omega, List.isPrefixOf_iff_prefix.2 ⟨y, by simp⟩⟩

abbrev SubLaw := Law fun p : Red × Red => .ok (.bool (underB p.1 p.2))
abbrev SubSLaw := Law fun p : (Option T × Red) × (Option T × Red) => .ok (.bool (agreeB p.1.1 p.2.1 && underB p.1.2 p.2.2))
/-- What `unicodedata` and `ipaddress` say, a URL and `default_port` -/
abbrev Url := (T → T) × (T → Option Bool) × T × Bool
def onUrl (g : Bool → T → V) (a : Url) : Except V V := match refused a.1 a.2.1 a.2.2.1 with | some e => .error (excOf e) | none => .ok (g a.2.2.2 a.2.2.1)
abbrev ReduceLaw := Law (onUrl fun d u => redV (reduced d u))
abbrev ReduceSLaw := Law (onUrl fun d u => redS (reducedS d u))
/-- The passwords: what `underB`, `agreeB` and `withPort` say, and the four methods -/
def PasswordValues : Prop :=
  (∀ b t, underB b t = true ↔ b.1 = t.1 ∧ Under b.2 t.2) ∧ (∀ x y, agreeB x y = true ↔ Agree x y) ∧
  (∀ a p, (HasPort a → withPort a p = a) ∧ (¬HasPort a → withPort a p = if a.getLast? = some 58 then a ++ p else a ++ 58 :: p)) ∧
  SubLaw (fun p => pmIsSub Wis (.name "self", redV p.1, redV p.2)) ∧ SubSLaw (fun p => pmIsSubScheme Wis2 (.name "self", redS p.1, redS p.2)) ∧
  ReduceLaw (fun a => pmReduce (Wrd a.1 a.2.1) (.name "self", .str a.2.2.1, some (.bool a.2.2.2))) ∧ ReduceSLaw (fun a => pmReduceScheme (Wrd2 a.1 a.2.1) (.name "self", .str a.2.2.1, some (.bool a.2.2.2)))
theorem passwordValues_proven : PasswordValues :=
  ⟨underB_iff, agree_iff, withPort_is, law_of fun p s => isSub_v s _ _, law_of fun p s => isSubScheme_v s _ _,
   law_of fun a s => by rw [reduce_v]; unfold onUrl; cases refused a.1 a.2.1 a.2.2.1 <;> rfl,
   law_of fun a s => by rw [reduceScheme_v]; unfold onUrl; cases refused a.1 a.2.1 a.2.2.1 <;> rfl⟩

def rd (a p : String) : Red := (cs a, cs p)
/-- `/ab` is not below `/a`; the hosts count; a path below counts, not only the same -/
theorem sub_w1 : ¬SubLaw fun p => ofE (.ok (.bool (p.1.1 == p.2.1 && p.1.2.isPrefixOf p.2.2))) := law_no _ (rd "h" "/a", rd "h" "/ab") (by decide)
theorem sub_w2 : ¬SubLaw fun p => ofE (.ok (.bool (p.2.2 == p.1.2 || (slashed p.1.2).isPrefixOf p.2.2))) := law_no _ (rd "h" "/a", rd "g" "/a") (by decide)
theorem sub_w3 : ¬SubLaw fun p => ofE (.ok (.bool (p.1.1 == p.2.1 && p.1.2 == p.2.2))) := law_no _ (rd "h" "/a", rd "h" "/a/b") (by decide)
/-- Any schemes; an unknown scheme is like no other; the schemes only -/
theorem subS_w1 : ¬SubSLaw fun p => ofE (.ok (.bool (underB p.1.2 p.2.2))) := law_no _ ((some (cs "http"), rd "h" "/"), (some (cs "https"), rd "h" "/")) (by decide)
theorem subS_w2 : ¬SubSLaw fun p => ofE (.ok (.bool (p.1.1 == p.2.1 && underB p.1.2 p.2.2))) := law_no _ ((none, rd "h" "/"), (some (cs "https"), rd "h" "/")) (by decide)
theorem subS_w3 : ¬SubSLaw fun p => ofE (.ok (.bool (agreeB p.1.1 p.2.1))) := law_no _ ((none, rd "h" "/"), (none, rd "g" "/")) (by decide)
def at' (u : String) (d : Bool) : Url := (id, fun _ => none, cs u, d)
/-- No port is put in; one also without `default_port`; an empty path stays -/
theorem reduce_w1 : ¬ReduceLaw fun a => ofE (onUrl (fun _ u => redV (reduced false u)) a) := law_no _ (at' "http://h/p" true) (by decide)
theorem reduce_w2 : ¬ReduceLaw fun a => ofE (onUrl (fun _ u => redV (reduced true u)) a) := law_no _ (at' "http://h/p" false) (by decide)
theorem reduce_w3 : ¬ReduceLaw fun a => ofE (onUrl (fun d u => redV ((reduced d u).1, pathOf u)) a) := law_no _ (at' "http://h" false) (by decide)
/-- An empty scheme as a text; a scheme without an authority; without the default port -/
theorem reduceS_w1 : ¬ReduceSLaw fun a => ofE (onUrl (fun d u => redS (if netlocOf u = [] then none else some (schemeOf u), reduced d u)) a) := law_no _ (at' "//h/p" false) (by decide)
theorem reduceS_w2 : ¬ReduceSLaw fun a => ofE (onUrl (fun d u => redS (if schemeOf u = [] then none else some (schemeOf u), reduced d u)) a) := law_no _ (at' "http:p" false) (by decide)
theorem reduceS_w3 : ¬ReduceSLaw fun a => ofE (onUrl (fun _ u => redS (reducedS false u)) a) := law_no _ (at' "https://h/p" true) (by decide)

abbrev HasLaw := Law fun a : Hds × T => .ok (.bool ((a.1.headers.lookup a.2).isSome || (a.1.unred.lookup a.2).isSome))
abbrev GetLaw := Law fun a : Hds × T × Option V => .ok (((a.1.headers.lookup a.2.1).orElse fun _ => a.1.unred.lookup a.2.1).elim (a.2.2.getD .none) .str)
def itemsOut (h : Hdrs) : Except V V := .ok (.lst (h.map fun p => .tup [.str p.1, .str p.2]))
abbrev ItemsLaw := Law fun r : Hds => itemsOut (merged r)
def HeaderValues : Prop :=
  HasLaw (fun a => rqHasHeader Whd (a.1.v, .str a.2)) ∧ GetLaw (fun a => rqGetHeader Whd (a.1.v, .str a.2.1, a.2.2)) ∧ ItemsLaw (fun r => rqHeaderItems Whd r.v) ∧
  ∀ r : Hds, (r.headers.map Prod.fst).Nodup → (r.unred.map Prod.fst).Nodup → ((merged r).map Prod.fst).Nodup ∧ ∀ k, (merged r).lookup k = (r.headers.lookup k).orElse fun _ => r.unred.lookup k
theorem headerValues_proven : HeaderValues := ⟨law_of fun a s => hasHeader_v s _ _, law_of fun a s => getHeader_v s _ _ _, law_of fun r s => items_v s r, merged_is⟩
def ex1 : Hds := ⟨[(cs "A", cs "1")], [(cs "A", cs "23"), (cs "B", cs "2")]⟩
/-- One dict only, two ways; whatever the case of the letters -/
theorem has_w1 : ¬HasLaw fun a => ofE (.ok (.bool (a.1.headers.lookup a.2).isSome)) := law_no _ (ex1, cs "B") (by decide)
theorem has_w2 : ¬HasLaw fun a => ofE (.ok (.bool (a.1.unred.lookup a.2).isSome)) := law_no _ (⟨[(cs "A", [])], []⟩, cs "A") (by decide)
theorem has_w3 : ¬HasLaw fun a => ofE (.ok (.bool ((a.1.headers ++ a.1.unred).any fun p => lower p.1 == lower a.2))) := law_no _ (ex1, cs "a") (by decide)
/-- One dict only; the other dict first; None in place of the default -/
theorem get_w1 : ¬GetLaw fun a => ofE (.ok ((a.1.headers.lookup a.2.1).elim (a.2.2.getD .none) .str)) := law_no _ (ex1, cs "B", none) (by decide)
theorem get_w2 : ¬GetLaw fun a => ofE (.ok (((a.1.unred.lookup a.2.1).orElse fun _ => a.1.headers.lookup a.2.1).elim (a.2.2.getD .none) .str)) := law_no _ (ex1, cs "A", none) (by decide)
theorem get_w3 : ¬GetLaw fun a => ofE (.ok (((a.1.headers.lookup a.2.1).orElse fun _ => a.1.unred.lookup a.2.1).elim .none .str)) := law_no _ (ex1, cs "C", some (.int 1)) (by decide)
/-- Numbers for a list of pairs, as `code` looks only one level deep -/
def pairs : Except V V → List (List Nat) | .ok (.lst l) => l.map (fun v => match v with | .tup [.str a, .str b] => [a.length] ++ a ++ b | _ => []) | _ => []
theorem items_no (g : Hds → Hdrs) (r : Hds) (h : pairs (itemsOut (g r)) ≠ pairs (itemsOut (merged r))) : ¬ItemsLaw fun r => ofE (itemsOut (g r)) := by
  intro hl
  obtain ⟨c, h1⟩ := hl r ⟨[], []⟩
  have : itemsOut (g r) = itemsOut (merged r) := congrArg Prod.fst h1
  exact h (by rw [this])
/-- A name twice; the value of the other dict; the names of `headers` only -/
theorem items_w1 : ¬ItemsLaw fun r => ofE (itemsOut (r.unred ++ r.headers)) := items_no _ ex1 (by decide)
theorem items_w2 : ¬ItemsLaw fun r => ofE (itemsOut (merged ⟨r.unred, r.headers⟩)) := items_no (fun r => merged ⟨r.unred, r.headers⟩) ex1 (by decide)
theorem items_w3 : ¬ItemsLaw fun r => ofE (itemsOut r.headers) := items_no _ ex1 (by decide)

abbrev AppliesLaw := Law fun a : Rule × T => .ok (endV (matchEnd a.1.full a.1.path a.2))
abbrev RuleTextLaw := Law fun r : Rule => .ok (.str ((if r.allow = true then cs "Allow: " else cs "Disallow: ") ++ r.path ++ (if r.full = true then [36] else [])))
def named (e : Ent) : Option T → Bool
  | none => decide ([42] ∈ e.agents)
  | some u => e.agents.any fun a => a != [42] && hasSub (lower a) (lower (product u))
abbrev EntryLaw := Law fun a : Ent × Option T => .ok (.bool (named a.1 a.2))
/-- The longest match: `matchEnd` is the length of the longest text at the start of the path that fits the pattern, of the whole path for a rule with `$`, and none if there is none. -/
def RobotValues : Prop :=
  (∀ full p t, Best (Fits p) full t (matchEnd full p t)) ∧ AppliesLaw (fun a => ruleAppliesTo Wru (a.1.v, .str a.2)) ∧ RuleTextLaw (fun r => ruleStr Whd r.v) ∧
  (∀ e u, named e (some u) = true ↔ ∃ a ∈ e.agents, a ≠ cs "*" ∧ ∃ x y, lower (product u) = x ++ lower a ++ y) ∧
  EntryLaw (fun a => entryAppliesTo Wen (a.1.agents.length + 1) (a.1.v, optT a.2))
theorem robotValues_proven : RobotValues :=
  ⟨match_best, law_of fun a s => applies_v s _ _, law_of fun r s => ruleStr_v s r, fun e u => by unfold named; simp [hasSub_iff, show cs "*" = [42] from rfl],
   law_gives (spec := fun a : Ent × Option T => .bool (named a.1 a.2)) fun a s => match a with
    | (e, none) => ⟨[], by rw [show optT none = .none from rfl, entryNone_v]; simp [named]⟩
    | (e, some u) => entryApplies_v _ e u (Nat.lt_succ_self _) s⟩
def rl (p : String) (f : Bool) : Rule := ⟨cs p, f, false⟩
/-- The length of the pattern; the length of the match without the 1; a rule with `$` like one without it -/
theorem applies_w1 : ¬AppliesLaw fun a => ofE (.ok (match matchEnd a.1.full a.1.path a.2 with | some _ => .int (a.1.path.length + 1) | none => .int 0)) := law_no _ (rl "/*b" false, cs "/aab") (by decide)
theorem applies_w2 : ¬AppliesLaw fun a => ofE (.ok (match matchEnd a.1.full a.1.path a.2 with | some k => .int k | none => .int 0)) := law_no _ (rl "/" false, cs "/a") (by decide)
theorem applies_w3 : ¬AppliesLaw fun a => ofE (.ok (endV (matchEnd false a.1.path a.2))) := law_no _ (rl "/a" true, cs "/ab") (by decide)
/-- `*` as a character of the path -/
theorem applies_w4 : ¬AppliesLaw fun a => ofE (.ok (if a.1.path.isPrefixOf a.2 then .int (a.1.path.length + 1) else .int 0)) := law_no _ (rl "/*b" false, cs "/ab") (by decide)
/-- Without the `$`; the two words exchanged; no blank -/
theorem ruleText_w1 : ¬RuleTextLaw fun r => ofE (.ok (.str ((if r.allow = true then cs "Allow: " else cs "Disallow: ") ++ r.path))) := law_no _ (rl "/" true) (by decide)
theorem ruleText_w2 : ¬RuleTextLaw fun r => ofE (.ok (.str ((if r.allow = true then cs "Disallow: " else cs "Allow: ") ++ r.path ++ (if r.full = true then [36] else [])))) := law_no _ (rl "/" true) (by decide)
theorem ruleText_w3 : ¬RuleTextLaw fun r => ofE (.ok (.str ((if r.allow = true then cs "Allow:" else cs "Disallow:") ++ r.path ++ (if r.full = true then [36] else [])))) := law_no _ (rl "/" true) (by decide)
def en (l : List String) : Ent := { agents := l.map cs }
/-- `*` is every agent, also for a name; the version too; the start of the name only -/
theorem entry_w1 : ¬EntryLaw fun a => ofE (.ok (.bool (named a.1 a.2 || decide ([42] ∈ a.1.agents)))) := law_no _ (en ["*"], some (cs "bot")) (by decide)
theorem entry_w2 : ¬EntryLaw fun a => ofE (.ok (.bool (match a.2 with | none => named a.1 none | some u => a.1.agents.any fun a => a != [42] && hasSub (lower a) (lower u)))) := law_no _ (en ["bot"], some (cs "x/bot")) (by decide)
theorem entry_w3 : ¬EntryLaw fun a => ofE (.ok (.bool (match a.2 with | none => named a.1 none | some u => a.1.agents.any fun a => a != [42] && (lower a).isPrefixOf (lower (product u))))) := law_no _ (en ["bot"], some (cs "mybot")) (by decide)
end PyLean.CoreLibs.ValMod.Web
