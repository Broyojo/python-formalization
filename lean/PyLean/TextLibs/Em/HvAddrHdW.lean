import PyLean.TextLibs.Em.HvAddrHd

/-! Wrong versions of `AddressHeader.parse`, and its values for some texts and objects -/

namespace PyLean.TextLibs.Email.Ah

/-! ### Wrong functions -/
/-- What is compared: the name of the entry, defects, text, groups -/
structure AkE where
  key : String
  defs : List Defect
  text : Str
  grps : List (Option Str × List (Str × Str × Str))
deriving DecidableEq
def akView (k : AKw) : List AkE × Bool :=
  (k.1.map fun x => match x.2 with | .kv y => ⟨x.1, (kvView y).1, (kvView y).2, []⟩ | .groups l => ⟨x.1, [], [], l.map fun g => (g.name, g.addrs.map fun a => (a.name, a.user, a.domain))⟩, k.2.isSome)
theorem ahRefute {f : AF} (v : Str) (d0 : List Defect) (h3 : (ahParse cfgCaught 60 (.text v) d0).2 = none) (hn : akView (f cfgCaught 60 (.text v) d0) ≠ akView (ahParse cfgCaught 60 (.text v) d0)) : ¬ AddrHeadLaw f :=
  fun h => hn (congrArg akView (ah_eq h cfgCaught 60 v d0 h3))
theorem ahRefute2 {f : AF} (l : List Item) (d0 : List Defect) (hn : akView (f cfgCaught 60 (.many l) d0) ≠ akView (ahParse cfgCaught 60 (.many l) d0)) : ¬ AddrHeadLaw f :=
  fun h => hn (congrArg akView (ah_eq2 h cfgCaught 60 l d0))
def onKv (g : String → AKV → AKV) (k : AKw) : AKw := (k.1.map fun x => (x.1, g x.1 x.2), k.2)
/-- The defects that were there stay, as in the other headers -/
theorem ah_wrong1 : ¬ AddrHeadLaw (fun cfg n a d0 => onKv (fun _ x => match x with | .kv (.defs l) => .kv (.defs (d0 ++ l)) | x => x) (ahParse cfg n a d0)) := ahRefute2 [] [excess] (by decide +kernel)
/-- An address outside of a group gives no group -/
theorem ah_wrong2 : ¬ AddrHeadLaw (fun cfg n a d0 => onKv (fun _ x => match x with | .groups l => .groups (l.filter fun g => g.name.isSome) | x => x) (ahParse cfg n a d0)) := ahRefute (S "a@b") [] (by decide +kernel) (by decide +kernel)
/-- decoded is the text that was given -/
theorem ah_wrong3 : ¬ AddrHeadLaw (fun cfg n a d0 => match a with | .text v => onKv (fun _ x => match x with | .kv (.text _) => .kv (.text v) | x => x) (ahParse cfg n a d0) | _ => ahParse cfg n a d0) := ahRefute (S "a@b,c@d") [] (by decide +kernel) (by decide +kernel)
def valid (g : Grp) : Grp := { g with addrs := g.addrs.filter fun a => !a.user.isEmpty }
/-- Only the valid mailboxes stand in the groups -/
theorem ah_wrong4 : ¬ AddrHeadLaw (fun cfg n a d0 => onKv (fun _ x => match x with | .groups l => .groups (l.map valid) | x => x) (ahParse cfg n a d0)) := ahRefute (S "@x") [] (by decide +kernel) (by decide +kernel)
/-- The tree is not made for objects -/
theorem ah_wrong5 : ¬ AddrHeadLaw (fun cfg n a d0 => match a with | .text _ => ahParse cfg n a d0 | _ => ((ahParse cfg n a d0).1.take 3, none)) := ahRefute2 [.addr ⟨[], [97], [98]⟩] [] (by decide +kernel)

/-! ### Values -/
/-- `Foo <a@b>, g: c@d, "e.f"@h;` gives a group without a name of one address and the group g of two; decoded reads the same, without the needless quotes. An Address object with a period in its name gives the text with the name quoted. -/
def AddrHeadLawAll (f : AF) : Prop := AddrHeadLaw f ∧
  akView (f cfgCaught 60 (.text (S "Foo <a@b>,g:c@d,  \"e.f\"@h;")) [excess]) = akView ([("defects", .kv (.defs [])), ("parse_tree", .kv (.tree default)),
    ("groups", .groups [⟨none, [⟨S "Foo", S "a", S "b"⟩]⟩, ⟨some (S "g"), [⟨[], S "c", S "d"⟩, ⟨[], S "e.f", S "h"⟩]⟩]), ("decoded", .kv (.text (S "Foo <a@b>, g: c@d, e.f@h;")))], none) ∧
  akView (f cfgCaught 60 (.one (.addr ⟨S "J. X", S "a", S "b"⟩)) []) = akView ([("defects", .kv (.defs [])), ("groups", .groups [⟨none, [⟨S "J. X", S "a", S "b"⟩]⟩]), ("decoded", .kv (.text (S "\"J. X\" <a@b>"))), ("parse_tree", .kv (.tree default))], none)
def AddrHeadLawHere : Prop := AddrHeadLawAll ahParse
theorem addrHeadLawHere : AddrHeadLawHere := ⟨addrHeadLaw_proven, by decide +kernel, by decide +kernel⟩
end PyLean.TextLibs.Email.Ah
