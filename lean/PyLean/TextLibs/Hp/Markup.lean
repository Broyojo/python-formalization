import PyLean.TextLibs.Hp.Base

/-!
The bodies of Lib/_markupbase.py, CPython 3.15.2. `S` is `self`: its methods are any code. The positions are any `int`.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

def isAlpha (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)
def isDig (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def quoteCh (c : Nat) : Bool := c == 39 || c == 34

/-- `[a-zA-Z][-_.a-zA-Z0-9]*\s*`, :10 -/
def declnameRx : Rx := rx [.set isAlpha, .star (.set fun c => c == 45 || c == 95 || c == 46 || isAlpha c || isDig c), .star (.set isWs)]
/-- `('[^']*'|"[^"]*")\s*`, :11 -/
def declstringRx : Rx := rx [.grp 1 (.alt (rx [ch '\'', .star (.set (· != 39)), ch '\'']) (rx [ch '"', .star (.set (· != 34)), ch '"'])), .star (.set isWs)]
/-- `--\s*>`, :12 -/
def commentcloseRx : Rx := rx [ch '-', ch '-', .star (.set isWs), ch '>']
/-- `]\s*]\s*>`, :13 -/
def markedcloseRx : Rx := rx [ch ']', .star (.set isWs), ch ']', .star (.set isWs), ch '>']
/-- `]\s*>`, :18 -/
def msmarkedcloseRx : Rx := rx [ch ']', .star (.set isWs), ch '>']

section
variable {U : Type}

/-- `__init__`, :27-30; `exact` is `self.__class__ is ParserBase`. -/
def baseInit (exact : Bool) : M U Unit :=
  if exact then raise (.named "RuntimeError" "_markupbase.ParserBase must be subclassed") else pure ()

/-- `reset`, :32-34 -/
def baseReset : M U Unit := do
  put fun s => { s with lineno := 1 }
  put fun s => { s with offset := 0 }

/-- `getpos`, :36-38 -/
def getpos : M U (Int × Int) := do
  let l ← get (·.lineno)
  let o ← get (·.offset)
  return (l, o)

/-- `updatepos`, :44-55 -/
def updateposB (i j : Int) : M U Int := do
  if i ≥ j then return j
  else
    let raw ← get (·.rawdata)
    let nlines := (sl raw i j).count 10
    if nlines ≠ 0 then
      let l ← get (·.lineno)
      put fun s => { s with lineno := l + nlines }
      match rfind raw 10 i j with
      | none => raise (.valueError "substring not found")
      | some pos =>
        put fun s => { s with offset := j - (pos + 1) }
        return j
    else
      let o ← get (·.offset)
      put fun s => { s with offset := o + j - i }
      return j

/-- `_scan_name`, :376-392 -/
def scanNameB (S : Meths U) (i declstartpos : Int) : M U (Option T × Int) := do
  let raw ← get (·.rawdata)
  let n : Int := raw.length
  if i = n then return (none, -1)
  else match rmatch declnameRx raw i with
    | some m =>
      let s := sl raw m.start m.stop
      let name := strip s
      if i + s.length = n then return (none, -1)
      else return (some (lower name), m.stop)
    | none =>
      let _ ← S.updatepos declstartpos i
      assertErr (msg (cs "expected name token at " ++ repr (sl raw declstartpos (declstartpos + 20))))

/-- The loop of `parse_declaration`, :94-136; `j` is its variable. -/
def declPass (S : Meths U) (raw : T) (decltype : Option T) (i j : Int) : M U (Int ⊕ Int) := do
  if j < raw.length then
    match at? raw j with
    | none => raise (.indexError "string index out of range")
    | some c =>
      if c = 62 then
        let data := sl raw (i + 2) j
        if decltype = some (cs "doctype") then S.handleDecl data else S.unknownDecl data
        return .inr (j + 1)
      else
        let next (j : Int) : M U (Int ⊕ Int) := if j < 0 then return .inr j else return .inl j
        if quoteCh c then
          match rmatch declstringRx raw j with
          | none => return .inr (-1)
          | some m => next m.stop
        else if isAlpha c then
          let r ← S.scanName j i
          next r.2
        else if (← get (·.otherchars)).contains c then next (j + 1)
        else if c = 91 then
          if decltype = some (cs "doctype") then
            let j ← S.doctypeSubset (j + 1) i
            next j
          else if decltype = some (cs "attlist") ∨ decltype = some (cs "linktype") ∨ decltype = some (cs "link") ∨ decltype = some (cs "element") then
            assertErr (msg (cs "unsupported '[' char in " ++ decltype.getD [] ++ cs " declaration"))
          else assertErr "unexpected '[' char in declaration"
        else assertErr (msg (cs "unexpected " ++ repr [c] ++ cs " char in declaration"))
  else return .inr (-1)

/-- `parse_declaration`, :60-137 -/
def parseDeclaration (S : Meths U) (fuel : Nat) (i : Int) : M U Int := do
  let raw ← get (·.rawdata)
  let j := i + 2
  if sl raw i j ≠ cs "<!" then assertErr "unexpected call to parse_declaration"
  else if sl raw j (j + 1) = cs ">" then return j + 1
  else if sl raw j (j + 1) = cs "-" ∨ sl raw j (j + 1) = [] then return -1
  else if sl raw j (j + 2) = cs "--" then S.parseComment i true
  else match at? raw j with
    | none => raise (.indexError "string index out of range")
    | some c =>
      if c = 91 then S.parseMarkedSection i
      else
        let r ← S.scanName j i
        if r.2 < 0 then return r.2
        else
          if r.1 = some (cs "doctype") then put fun s => { s with otherchars := [] }
          whileX (declPass S raw r.1 i) fuel r.2

def inWords (name : Option T) (l : List String) : Bool := l.any fun w => name == some (cs w)

/-- `parse_marked_section`, :141-162 -/
def parseMarkedSectionB (S : Meths U) (i : Int) (report : Bool) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 3) ≠ cs "<![" then assertErr "unexpected call to parse_marked_section()"
  else
    let r ← S.scanName (i + 3) i
    if r.2 < 0 then return r.2
    else
      let fin (m : Option Mt) : M U Int := match m with
        | none => return -1
        | some m => do
          if report then S.unknownDecl (sl raw (i + 3) m.start)
          return m.stop
      if inWords r.1 ["temp", "cdata", "ignore", "include", "rcdata"] then fin (rsearch markedcloseRx raw (i + 3))
      else if inWords r.1 ["if", "else", "endif"] then fin (rsearch msmarkedcloseRx raw (i + 3))
      else assertErr (msg (cs "unknown status keyword " ++ repr (sl raw (i + 3) r.2) ++ cs " in marked section"))

/-- `parse_comment`, :165-175 -/
def parseCommentB (S : Meths U) (i : Int) (report : Bool) : M U Int := do
  let raw ← get (·.rawdata)
  if sl raw i (i + 4) ≠ cs "<!--" then assertErr "unexpected call to parse_comment()"
  else match rsearch commentcloseRx raw (i + 4) with
    | none => return -1
    | some m =>
      if report then S.handleComment (sl raw (i + 4) m.start)
      return m.stop

/-- `while j < n and rawdata[j].isspace(): j = j + 1` -/
def skipWs (raw : T) : Nat → Int → Int
  | 0, j => j
  | n + 1, j => if j < raw.length ∧ (at? raw j).any isWs = true then skipWs raw n (j + 1) else j

/-- The loop of `_parse_doctype_subset`, :183-244 -/
def subsetPass (S : Meths U) (raw : T) (declstartpos j : Int) : M U (Int ⊕ Int) := do
  let n : Int := raw.length
  if j < n then
    match at? raw j with
    | none => raise (.indexError "string index out of range")
    | some c =>
      if c = 60 then
        let s := sl raw j (j + 2)
        if s = cs "<" then return .inr (-1)
        else if s ≠ cs "<!" then
          let _ ← S.updatepos declstartpos (j + 1)
          assertErr (msg (cs "unexpected char in internal subset (in " ++ repr s ++ cs ")"))
        else if j + 2 = n then return .inr (-1)
        else if j + 4 > n then return .inr (-1)
        else if sl raw j (j + 4) = cs "<!--" then
          let j ← S.parseComment j false
          if j < 0 then return .inr j else return .inl j
        else
          let r ← S.scanName (j + 2) declstartpos
          if r.2 = -1 then return .inr (-1)
          else
            let after (j : Int) : M U (Int ⊕ Int) := if j < 0 then return .inr j else return .inl j
            if r.1 = some (cs "attlist") then S.doctypeAttlist r.2 declstartpos >>= after
            else if r.1 = some (cs "element") then S.doctypeElement r.2 declstartpos >>= after
            else if r.1 = some (cs "entity") then S.doctypeEntity r.2 declstartpos >>= after
            else if r.1 = some (cs "notation") then S.doctypeNotation r.2 declstartpos >>= after
            else
              let _ ← S.updatepos declstartpos (r.2 + 2)
              assertErr (msg (cs "unknown declaration " ++ (match r.1 with | some t => repr t | none => cs "None") ++ cs " in internal subset"))
      else if c = 37 then
        if j + 1 = n then return .inr (-1)
        else
          let r ← S.scanName (j + 1) declstartpos
          if r.2 < 0 then return .inr r.2
          else match at? raw r.2 with
            | none => raise (.indexError "string index out of range")
            | some c => if c = 59 then return .inl (r.2 + 1) else return .inl r.2
      else if c = 93 then
        let j := skipWs raw (2 * raw.length + 1) (j + 1)
        if j < n then
          if at? raw j = some 62 then return .inr j
          else
            let _ ← S.updatepos declstartpos j
            assertErr "unexpected char after internal subset"
        else return .inr (-1)
      else if isWs c then return .inl (j + 1)
      else
        let _ ← S.updatepos declstartpos j
        assertErr (msg (cs "unexpected char " ++ repr [c] ++ cs " in internal subset"))
  else return .inr (-1)

/-- `_parse_doctype_subset`, :179-246 -/
def doctypeSubsetB (S : Meths U) (fuel : Nat) (i declstartpos : Int) : M U Int := do
  let raw ← get (·.rawdata)
  whileX (subsetPass S raw declstartpos) fuel i

/-- `_parse_doctype_element`, :249-257 -/
def doctypeElementB (S : Meths U) (i declstartpos : Int) : M U Int := do
  let r ← S.scanName i declstartpos
  if r.2 = -1 then return -1
  else
    let raw ← get (·.rawdata)
    if (slFrom raw r.2).contains 62 then return find raw [62] r.2 + 1
    else return -1

/-- `while rawdata[j:j+1].isspace(): j = j + 1` -/
def skipSlice (raw : T) : Nat → Int → Int
  | 0, j => j
  | n + 1, j => if isspace (sl raw j (j + 1)) then skipSlice raw n (j + 1) else j

/-- The loop of `_parse_doctype_attlist`, :268-314 -/
def attlistPass (S : Meths U) (raw : T) (declstartpos j : Int) : M U (Int ⊕ Int) := do
  let r ← S.scanName j declstartpos
  if r.2 < 0 then return .inr r.2
  else
    let last (j : Int) (c : T) : M U (Int ⊕ Int) := if c = cs ">" then return .inr (j + 1) else return .inl j
    let hash (j : Int) (c : T) : M U (Int ⊕ Int) := do
      if c = cs "#" then
        if slFrom raw j = cs "#" then return .inr (-1)
        else
          let r ← S.scanName (j + 1) declstartpos
          if r.2 < 0 then return .inr r.2
          else if sl raw r.2 (r.2 + 1) = [] then return .inr (-1)
          else last r.2 (sl raw r.2 (r.2 + 1))
      else last j c
    let value (j : Int) : M U (Int ⊕ Int) := do
      let c := sl raw j (j + 1)
      if c = [] then return .inr (-1)
      else if c = cs "'" ∨ c = cs "\"" then
        match rmatch declstringRx raw j with
        | none => return .inr (-1)
        | some m =>
          if sl raw m.stop (m.stop + 1) = [] then return .inr (-1)
          else hash m.stop (sl raw m.stop (m.stop + 1))
      else hash j c
    let j := r.2
    let c := sl raw j (j + 1)
    if c = [] then return .inr (-1)
    else if c = cs "(" then
      if (slFrom raw j).contains 41 then
        let j := skipSlice raw (raw.length + 1) (find raw [41] j + 1)
        if slFrom raw j = [] then return .inr (-1)
        else value j
      else return .inr (-1)
    else
      let r ← S.scanName j declstartpos
      value r.2

/-- `_parse_doctype_attlist`, :260-314 -/
def doctypeAttlistB (S : Meths U) (fuel : Nat) (i declstartpos : Int) : M U Int := do
  let raw ← get (·.rawdata)
  let r ← S.scanName i declstartpos
  let c := sl raw r.2 (r.2 + 1)
  if c = [] then return -1
  else if c = cs ">" then return r.2 + 1
  else whileX (attlistPass S raw declstartpos) fuel r.2

/-- The loop of `_parse_doctype_notation`, :322-337, and of `_parse_doctype_entity`, :357-372; `raw c` is the text of this pass, which
`_parse_doctype_entity` reads again from `self` for the first line only. -/
def tokenPass (S : Meths U) (raw c : T) (declstartpos j : Int) : M U (Int ⊕ Int) := do
  if c = [] then return .inr (-1)
  else if c = cs ">" then return .inr (j + 1)
  else if c = cs "'" ∨ c = cs "\"" then
    match rmatch declstringRx raw j with
    | none => return .inr (-1)
    | some m => return .inl m.stop
  else
    let r ← S.scanName j declstartpos
    if r.2 < 0 then return .inr r.2 else return .inl r.2

/-- `_parse_doctype_notation`, :317-337 -/
def doctypeNotationB (S : Meths U) (fuel : Nat) (i declstartpos : Int) : M U Int := do
  let r ← S.scanName i declstartpos
  if r.2 < 0 then return r.2
  else
    let raw ← get (·.rawdata)
    whileX (fun j => tokenPass S raw (sl raw j (j + 1)) declstartpos j) fuel r.2

/-- `_parse_doctype_entity`, :340-372 -/
def doctypeEntityB (S : Meths U) (fuel : Nat) (i declstartpos : Int) : M U Int := do
  let raw ← get (·.rawdata)
  let rest (j : Int) : M U Int := do
    let r ← S.scanName j declstartpos
    if r.2 < 0 then return r.2
    else whileX (fun j => do let now ← get (·.rawdata); tokenPass S raw (sl now j (j + 1)) declstartpos j) fuel r.2
  if sl raw i (i + 1) = cs "%" then
    let j := skipSlice raw (raw.length + 1) (i + 1)
    if sl raw j (j + 1) = [] then return -1 else rest j
  else rest i
end

end PyLean.TextLibs.Hp
