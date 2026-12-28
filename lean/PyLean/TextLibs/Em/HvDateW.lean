import PyLean.TextLibs.Em.HvDate

/-! Wrong versions of `DateHeader.parse`, and its values for some texts -/

namespace PyLean.TextLibs.Email.Dh

/-- What is compared: the name of the entry, defects, text, datetime -/
structure DkE where
  key : String
  defs : List Defect
  text : Str
  date : Option Dt
deriving DecidableEq
def dkView (k : DKw) : List DkE × Bool :=
  (k.1.map fun x => match x.2 with | .kv y => ⟨x.1, (kvView y).1, (kvView y).2, none⟩ | .dt t => ⟨x.1, [], [], some t⟩, k.2.isSome)
theorem dhRefute {f : DF} (v : DVal) (d0 : List Defect) (hv : ∀ t, v = .dt t → t.Ok) (hn : dkView (f cfgCaught 60 v d0) ≠ dkView (dhParse cfgCaught 60 v d0)) : ¬ DateHeadLaw f :=
  fun h => hn (congrArg dkView (dh_eq h cfgCaught 60 v hv d0))
def onDate (g : DKV → DKV) (k : DKw) : DKw := (k.1.map fun x => (x.1, g x.2), k.2)
def gmt : Str := S "Fri, 9 Nov 2001 01:08 GMT"
/-- decoded stays the text that was given -/
theorem dh_wrong1 : ¬ DateHeadLaw (fun cfg n v d0 => match v with | .text v => onDate (fun x => match x with | .kv (.text _) => .kv (.text v) | x => x) (dhParse cfg n (.text v) d0) | v => dhParse cfg n v d0) :=
  dhRefute (.text gmt) [] (fun _ h => by cases h) (by decide +kernel)
/-- An unknown zone, -0000, is taken as UTC -/
theorem dh_wrong2 : ¬ DateHeadLaw (fun cfg n v d0 => onDate (fun x => match x with | .dt t => .dt { t with off := some (t.off.getD 0) } | x => x) (dhParse cfg n v d0)) :=
  dhRefute (.text (S "9 Nov 2001 01:08:47 -0000")) [] (fun _ h => by cases h) (by decide +kernel)
/-- A date that is no date has a decoded text without anything -/
theorem dh_wrong3 : ¬ DateHeadLaw (fun cfg n v d0 => let k := dhParse cfg n v d0; if k.1.any (fun x => match x.2 with | .dt _ => true | _ => false) then k else onDate (fun x => match x with | .kv (.text _) => .kv (.text []) | x => x) k) :=
  dhRefute (.text (S "31 Feb 2001 01:08:47 +0000")) [] (fun _ h => by cases h) (by decide +kernel)
/-- The defects that were there are lost -/
theorem dh_wrong4 : ¬ DateHeadLaw (fun cfg n v _ => dhParse cfg n v []) := dhRefute .none [excess] (fun _ h => by cases h) (by decide +kernel)
/-- An empty text is an invalid date, not a missing one -/
theorem dh_wrong5 : ¬ DateHeadLaw (fun cfg n v d0 => onDate (fun x => match x with | .kv (.defs l) => .kv (.defs (l.map fun d => if d = missing then badDate else d)) | x => x) (dhParse cfg n v d0)) :=
  dhRefute (.text []) [] (fun _ h => by cases h) (by decide +kernel)

/-! ### Values -/
/-- `Mon, 9 Nov 2001 01:08 EST`, with the wrong day, no seconds and a named zone, gives that time five hours west of UTC and decoded `Fri, 09 Nov 2001 01:08:00 -0500`. -/
def DateHeadLawAll (f : DF) : Prop := DateHeadLaw f ∧
  dkView (f cfgCaught 60 (.text (S "Mon, 9 Nov 2001 01:08 EST")) []) = dkView ([("defects", .kv (.defs [])), ("decoded", .kv (.text (S "Fri, 09 Nov 2001 01:08:00 -0500"))), ("datetime", .dt ⟨2001, 11, 9, 1, 8, 0, some (-18000)⟩),
    ("parse_tree", .kv (.tree default))], none)
def DateHeadLawHere : Prop := DateHeadLawAll dhParse
theorem dateHeadLawHere : DateHeadLawHere := ⟨dateHeadLaw_proven, by decide +kernel⟩
end PyLean.TextLibs.Email.Dh
