import PyLean.CoreLibs.UuidMod.GenLaws
import PyLean.CoreLibs.UuidMod.ObjLaws

/-! The functions of Lib/uuid.py that look for a MAC address in the output of a command, :424-629, CPython 3.15.2. A `bytes` of the output is a list of numbers below 256. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-! ### Model -/

/-- What `_get_command_stdout` and `_arp_getnode` call. `H` is a process. -/
structure Sys (ω H : Type) where
  /-- `os.environ` as a list of pairs, read at each use. -/
  environ : M ω (List (PStr × PStr))
  defpath : PStr
  /-- One character, `os.pathsep`. -/
  pathsep : Nat
  /-- `shutil.which(command, path=path)`. -/
  which : PStr → PStr → M ω (Option PStr)
  /-- `subprocess.Popen(command, stdout=PIPE, stderr=DEVNULL, env=env)`; None is a process that is false. -/
  popen : List PStr → List (PStr × PStr) → M ω (Option H)
  /-- `proc.communicate()[0]`. -/
  communicate : H → M ω PStr
  /-- The exception is an OSError; it is a SubprocessError. -/
  isOs : PyExc → Bool
  isSub : PyExc → Bool
  /-- `hasattr(socket, "gethostbyname")`. -/
  hasGethostbyname : Bool
  gethostname : M ω PStr
  gethostbyname : PStr → M ω PStr
  fsencode : PStr → M ω PStr
  /-- `_MAC_DELIM`, one byte, and `_MAC_OMITS_LEADING_ZEROES`, :80-84. -/
  delim : Nat
  short : Bool

/-- `s.split(c)`. -/
def splitOn (c : Nat) : PStr → List PStr
  | [] => [[]]
  | x :: s => if x = c then [] :: splitOn c s else match splitOn c s with | [] => [[x]] | w :: l => (x :: w) :: l
def joinWith (c : Nat) : List PStr → PStr | [] => [] | [w] => w | w :: l => w ++ c :: joinWith c l
/-- `d[k] = v`. -/
def setEnv (k v : PStr) (d : List (PStr × PStr)) : List (PStr × PStr) := if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
def isSpace (c : Nat) : Bool := c = 32 || (9 ≤ c && c ≤ 13)
/-- `s.split()`; the first argument is the word that has been begun, from its end. -/
def splitGo : PStr → PStr → List PStr
  | cur, [] => if cur = [] then [] else [cur.reverse]
  | cur, c :: s => if isSpace c then (if cur = [] then splitGo [] s else cur.reverse :: splitGo [] s) else splitGo (c :: cur) s
def splitWords (s : PStr) : List PStr := splitGo [] s
def rstrip (s : PStr) : PStr := (s.reverse.dropWhile isSpace).reverse
def lower (s : PStr) : PStr := s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- The lines of a BytesIO, each with its newline. -/
def lines : PStr → List PStr
  | [] => []
  | c :: s => if c = 10 then [10] :: lines s else match lines s with | [] => [[c]] | l :: r => (c :: l) :: r
/-- `int(w, 16)`, None for a ValueError. -/
def hexBytes (w : PStr) : Option Int := match LongObj.intOfBytes 4300 w 16 with | .ok n => some n.toInt | .error _ => none
/-- `l[i]`, None for an IndexError. -/
def index {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none

section
variable {ω H : Type} (Y : Sys ω H)
/-- The try of :427-450. -/
def stdoutBody (command : PStr) (args : List PStr) : M ω (Option PStr) := do
  let e ← Y.environ
  let dirs := splitOn Y.pathsep ((e.lookup (cs "PATH")).getD Y.defpath) ++ [cs "/sbin", cs "/usr/sbin"]
  match ← Y.which command (joinWith Y.pathsep dirs) with
  | none => return none
  | some exe =>
    let e ← Y.environ
    let env := setEnv (cs "LC_ALL") (cs "C") e
    let command := if args ≠ [[]] then exe :: args else [exe]
    match ← Y.popen command env with
    | none => return none
    | some p => do let out ← Y.communicate p; return some out
/-- `except (OSError, SubprocessError): return None`. -/
def caught {α : Type} (r : Out PyExc (St ω) (Option α)) : Out PyExc (St ω) (Option α) := match r with
  | (.error e, s) => if Y.isOs e || Y.isSub e then (.ok none, s) else (.error e, s)
  | r => r
/-- `_get_command_stdout`, :424-452. -/
def getStdout (command : PStr) (args : List PStr) : M ω (Option PStr) := fun s => caught Y (stdoutBody Y command args s)
/-- :470-471. -/
def isUniversal (mac : Int) : Bool := band mac (1 <<< 41) = 0
/-- `x or y`, where None is false like 0. -/
def orInt (x : Option Int) (y : Int) : Int := match x with | some x => if x ≠ 0 then x else y | none => y
/-- The inner loop of :490-505 from the index `i` on: a value to return, or `first_local_mac`. -/
def nearLine (keywords : List PStr) (idx : Int → Int) (words : List PStr) : List Nat → Option Int → Except Int (Option Int)
  | [], f => .ok f
  | i :: l, f =>
    match words[i]? with
    | none => nearLine keywords idx words l f
    | some w =>
      if w ∈ keywords then
        match (index words (idx i)).bind fun w => hexBytes (remove [Y.delim] w) with
        | none => nearLine keywords idx words l f
        | some mac => if isUniversal mac then .error mac else nearLine keywords idx words l (some (orInt f mac))
      else nearLine keywords idx words l f
def nearLines (keywords : List PStr) (idx : Int → Int) : List PStr → Option Int → Except Int (Option Int)
  | [], f => .ok f
  | line :: r, f =>
    let words := splitWords (rstrip (lower line))
    match nearLine Y keywords idx words (List.range words.length) f with
    | .error m => .error m
    | .ok f => nearLines keywords idx r f
/-- `_find_mac_near_keyword`, :474-506. -/
def findNear (command arg : PStr) (keywords : List PStr) (idx : Int → Int) : M ω (Option Int) := do
  match ← getStdout Y command [arg] with
  | none => return none
  | some out => match nearLines Y keywords idx (lines out) none with
    | .error m => return some m
    | .ok f => return (match f with | some f => if f ≠ 0 then some f else none | none => none)
/-- `_parse_mac`, :509-534. -/
def parseMac (word : PStr) : Option Int :=
  let parts := splitOn Y.delim word
  if parts.length ≠ 6 then none
  else if Y.short then
    if ¬ (parts.all fun p => 1 ≤ p.length && p.length ≤ 2) then none
    else hexBytes (parts.flatMap fun p => List.replicate (2 - p.length) 48 ++ p)
  else if ¬ (parts.all fun p => p.length = 2) then none
  else hexBytes parts.flatten
def underLines (col : Nat) : List PStr → Option Int → Option Int
  | [], f => f
  | line :: r, f => match (splitWords (rstrip line))[col]? with
    | none => underLines col r f
    | some w => match parseMac Y w with
      | none => underLines col r f
      | some mac => if isUniversal mac then some mac else underLines col r (if f = none then some mac else f)
/-- `_find_mac_under_heading`, :537-570. -/
def findUnder (command arg heading : PStr) : M ω (Option Int) := do
  match ← getStdout Y command [arg] with
  | none => return none
  | some out =>
    let l := lines out
    match (splitWords (rstrip (l.headD []))).idxOf? heading with
    | none => return none
    | some col => return underLines Y col l.tail none
/-- `if mac: return mac`, for each call in turn; None at the end. -/
def firstTrue : List (M ω (Option Int)) → M ω (Option Int)
  | [] => return none
  | c :: l => do match ← c with | some m => if m ≠ 0 then return some m else firstTrue l | none => firstTrue l
/-- :575-583. -/
def ifconfigGetnode : M ω (Option Int) :=
  let keywords := [cs "hwaddr", cs "ether", cs "address:", cs "lladdr"]
  firstTrue ([cs "", cs "-a", cs "-av"].map fun a => findNear Y (cs "ifconfig") a keywords (· + 1))
/-- :585-591. -/
def ipGetnode : M ω (Option Int) := firstTrue [findNear Y (cs "ip") (cs "link") [cs "link/ether"] (· + 1)]
/-- :598-601, None for an OSError. -/
def arpAddress : M ω (Option PStr) := fun s =>
  match (Y.gethostname >>= Y.gethostbyname) s with
  | (.error e, s) => if Y.isOs e then (.ok none, s) else (.error e, s)
  | (.ok ip, s) => (.ok (some ip), s)
/-- :593-619. -/
def arpGetnode : M ω (Option Int) :=
  if Y.hasGethostbyname then do
    match ← arpAddress Y with
    | none => return none
    | some ip => firstTrue [
        do let k ← Y.fsencode ip; findNear Y (cs "arp") (cs "-an") [k] (fun _ => -1),
        do let k ← Y.fsencode ip; findNear Y (cs "arp") (cs "-an") [k] (· + 1),
        do let k ← Y.fsencode (cs "(" ++ ip ++ cs ")"); findNear Y (cs "arp") (cs "-an") [k] (· + 2)]
  else return none
/-- :621-624. -/
def lanscanGetnode : M ω (Option Int) := findNear Y (cs "lanscan") (cs "-ai") [cs "lan0"] fun _ => 0
/-- :626-629. -/
def netstatGetnode : M ω (Option Int) := findUnder Y (cs "netstat") (cs "-ian") (cs "Address")

/-! ### What they return -/

variable {α : Type}
/-- An exception of a step: OSError and SubprocessError give None. -/
def Fails (R : Out PyExc (St ω) (Option α)) (e : PyExc) (s : St ω) : Prop :=
  (Y.isOs e = true ∨ Y.isSub e = true → R = (.ok none, s)) ∧ (Y.isOs e = false → Y.isSub e = false → R = (.error e, s))
/-- A step inside the try: its exception ends the function. -/
def Step {β : Type} (r : Out PyExc (St ω) β) (R : Out PyExc (St ω) (Option α)) (k : β → St ω → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → Fails Y R e s) ∧ ∀ v s, r = (.ok v, s) → k v s
/-- `_get_command_stdout`: the command is looked for in the directories of PATH (`os.defpath` without one), then /sbin and /usr/sbin; it is run with the environment as it is then, but
LC_ALL is C, and with the arguments, without a single empty one; the result is all it writes. None if it is not found, or for an OSError or SubprocessError of any step. -/
def StdoutIs (command : PStr) (args : List PStr) (s : St ω) (R : Out PyExc (St ω) (Option PStr)) : Prop :=
  Step Y (Y.environ s) R fun e s =>
    let path := joinWith Y.pathsep (splitOn Y.pathsep (match e.lookup (cs "PATH") with | some p => p | none => Y.defpath) ++ [cs "/sbin", cs "/usr/sbin"])
    Step Y (Y.which command path s) R fun x s => (x = none → R = (.ok none, s)) ∧ ∀ exe, x = some exe →
      Step Y (Y.environ s) R fun e s => Step Y (Y.popen (exe :: if args = [[]] then [] else args) (setEnv (cs "LC_ALL") (cs "C") e) s) R fun p s =>
        (p = none → R = (.ok none, s)) ∧ ∀ h, p = some h → Step Y (Y.communicate h s) R fun out s => R = (.ok (some out), s)
theorem step_iff {β : Type} (m : M ω β) (k : β → M ω (Option α)) (s : St ω) (R : Out PyExc (St ω) (Option α)) :
    Step Y (m s) R (fun v s => R = caught Y (k v s)) ↔ R = caught Y ((m >>= k) s) := by
  rw [bind_run]
  unfold Step
  rcases m s with ⟨e | v, s1⟩
  · simp only [Prod.mk.injEq, Except.error.injEq, and_imp, reduceCtorEq, false_and, false_implies, implies_true, and_true]
    unfold caught Fails
    dsimp only
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h e s1 rfl rfl
      cases a : Y.isOs e <;> cases b : Y.isSub e <;> simp_all
    · rintro h _ _ rfl rfl
      cases a : Y.isOs e <;> cases b : Y.isSub e <;> simp_all
  · simp
theorem step_congr {β : Type} {r : Out PyExc (St ω) β} {R : Out PyExc (St ω) (Option α)} {k k' : β → St ω → Prop} (h : ∀ v s, k v s ↔ k' v s) : Step Y r R k ↔ Step Y r R k' := by
  unfold Step; simp only [h]
theorem stdout_iff (command : PStr) (args : List PStr) (s : St ω) (R : Out PyExc (St ω) (Option PStr)) : StdoutIs Y command args s R ↔ R = getStdout Y command args s := by
  unfold getStdout stdoutBody
  rw [← step_iff]
  unfold StdoutIs
  refine step_congr Y fun e s => ?_
  dsimp only
  rw [show (match e.lookup (cs "PATH") with | some p => p | none => Y.defpath) = (e.lookup (cs "PATH")).getD Y.defpath by cases e.lookup (cs "PATH") <;> rfl, ← step_iff]
  refine step_congr Y fun x s => ?_
  cases x with
  | none => simp [caught, pure_run]
  | some exe =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    rw [← step_iff]
    refine step_congr Y fun e s => ?_
    rw [show (exe :: if args = [[]] then [] else args) = (if args ≠ [[]] then exe :: args else [exe]) by by_cases h : args = [[]] <;> simp [h], ← step_iff]
    refine step_congr Y fun p s => ?_
    cases p with
    | none => simp [caught, pure_run]
    | some h =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      rw [← step_iff]
      exact step_congr Y fun out s => Iff.rfl

/-- Bit 41 is clear. -/
def UniversalRow : Prop := ∀ mac : Int, isUniversal mac = true ↔ ibits mac 41 1 = 0
theorem universalRow_proven : UniversalRow := by
  intro mac
  unfold isUniversal ibits
  rw [decide_eq_true_iff, show (1 <<< 41 : Nat) = 2 ^ 41 from rfl, band_bit mac 41]; rfl
/-- The first number with bit 41 clear; without one, the first number. -/
def best (l : List Int) : Option Int := match l.find? isUniversal with | some m => some m | none => l.head?
/-- The numbers that are looked at in a line: for each word that is a keyword the word at `idx` of its position, without the delimiters, if there is one and it is a number to base 16. -/
def nearOf (keywords : List PStr) (idx : Int → Int) (line : PStr) : List Int :=
  let words := splitWords (lower line)
  (List.range words.length).filterMap fun (i : Nat) => (words[i]?).bind fun k => if k ∈ keywords then (index words (idx i)).bind fun w => hexBytes (w.filter (· ≠ Y.delim)) else none
theorem split_all : ∀ (s cur : PStr), (∀ c ∈ s, isSpace c = true) → splitGo cur s = splitGo cur []
  | [], _, _ => rfl
  | c :: s, cur, h => by
    have ih := split_all s [] fun x hx => h x (by simp [hx])
    simp only [splitGo, h c (by simp), ite_true, ih]
theorem split_append : ∀ (s t cur : PStr), (∀ c ∈ t, isSpace c = true) → splitGo cur (s ++ t) = splitGo cur s
  | [], t, cur, h => split_all t cur h
  | c :: s, t, cur, h => by
    rw [List.cons_append, splitGo, splitGo, split_append s t [] h, split_append s t (c :: cur) h]
/-- `rstrip()` before `split()` changes nothing. -/
theorem split_rstrip (s : PStr) : splitWords (rstrip s) = splitWords s := by
  have e : s = rstrip s ++ (s.reverse.takeWhile isSpace).reverse := by
    unfold rstrip
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  conv => rhs; rw [e]
  unfold splitWords
  rw [split_append]
  intro c hc
  rw [List.mem_reverse] at hc
  exact List.all_eq_true.1 (List.all_takeWhile) c hc
/-- The loop, over the numbers. -/
def pick : List Int → Option Int → Except Int (Option Int)
  | [], f => .ok f
  | m :: l, f => if isUniversal m then .error m else pick l (some (orInt f m))
theorem pick_append : ∀ (a b : List Int) (f : Option Int), pick (a ++ b) f = match pick a f with | .error m => .error m | .ok f => pick b f
  | [], b, f => rfl
  | m :: a, b, f => by
    rw [List.cons_append, pick, pick]
    by_cases h : isUniversal m = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact pick_append a b _
theorem near_line (keywords : List PStr) (idx : Int → Int) (words : List PStr) : ∀ (l : List Nat) (f : Option Int), nearLine Y keywords idx words l f =
    pick (l.filterMap fun (i : Nat) => (words[i]?).bind fun k => if k ∈ keywords then (index words (idx i)).bind fun w => hexBytes (w.filter (· ≠ Y.delim)) else none) f
  | [], f => rfl
  | i :: l, f => by
    have ih := near_line keywords idx words l
    rw [nearLine, List.filterMap_cons]
    simp only [remove_one]
    cases hw : words[i]? with
    | none => exact ih f
    | some w =>
      dsimp only [Option.bind_some]
      by_cases hk : w ∈ keywords
      · rw [if_pos hk, if_pos hk]
        cases (index words (idx i)).bind fun w => hexBytes (w.filter (· ≠ Y.delim)) with
        | none => exact ih f
        | some m => dsimp only; rw [pick]; split <;> simp_all
      · rw [if_neg hk, if_neg hk]; exact ih f
theorem near_lines (keywords : List PStr) (idx : Int → Int) : ∀ (l : List PStr) (f : Option Int), nearLines Y keywords idx l f = pick (l.flatMap (nearOf Y keywords idx)) f
  | [], f => rfl
  | line :: r, f => by
    rw [nearLines, List.flatMap_cons, pick_append]
    rw [split_rstrip, near_line]
    unfold nearOf
    split <;> rename_i h <;> simp only [h]
    exact near_lines keywords idx r _
theorem local_ne (m : Int) (h : isUniversal m ≠ true) : m ≠ 0 := by rintro rfl; exact h (by decide)
theorem pick_some : ∀ (l : List Int) (f : Int), f ≠ 0 → pick l (some f) = match l.find? isUniversal with | some m => .error m | none => .ok (some f)
  | [], f, _ => rfl
  | m :: l, f, h => by
    rw [pick, List.find?_cons]
    by_cases hm : isUniversal m = true
    · rw [if_pos hm, hm]
    · rw [if_neg hm, (Bool.not_eq_true _).mp hm, show orInt (some f) m = f from if_pos h]; exact pick_some l f h
theorem pick_none (l : List Int) : (match pick l none with | .error m => some m | .ok f => (match f with | some f => if f ≠ 0 then some f else none | none => none)) = best l := by
  cases l with
  | nil => rfl
  | cons m l =>
    unfold best
    rw [pick, List.find?_cons]
    by_cases hm : isUniversal m = true
    · rw [if_pos hm, hm]
    · have h0 := local_ne m hm
      rw [if_neg hm, (Bool.not_eq_true _).mp hm, show orInt none m = m from rfl, pick_some l m h0]
      cases l.find? isUniversal with
      | none => simp [h0]
      | some x => rfl
/-- `_find_mac_near_keyword`: among the numbers of all lines the first universal one, else the first one; None without output. -/
def NearIs (command arg : PStr) (keywords : List PStr) (idx : Int → Int) (s : St ω) (R : Out PyExc (St ω) (Option Int)) : Prop :=
  Then (getStdout Y command [arg] s) R fun o s => R = (.ok (match o with | none => none | some out => best ((lines out).flatMap (nearOf Y keywords idx))), s)
theorem near_iff (command arg : PStr) (keywords : List PStr) (idx : Int → Int) (s : St ω) (R : Out PyExc (St ω) (Option Int)) :
    NearIs Y command arg keywords idx s R ↔ R = findNear Y command arg keywords idx s := by
  rw [← then_last]
  unfold NearIs findNear
  rw [then_bind]
  refine then_congr fun o s => ?_
  cases o with
  | none => simp [then_pure]
  | some out =>
    dsimp only
    rw [near_lines, ← pick_none]
    cases pick ((lines out).flatMap (nearOf Y keywords idx)) none with
    | error m => simp [then_pure]
    | ok f => simp [then_pure]
/-- The numbers under a heading: the word at its column in each later line, if there is one and it is a MAC address. -/
def underOf (col : Nat) (line : PStr) : Option Int := ((splitWords line)[col]?).bind (parseMac Y)
theorem under_lines (col : Nat) : ∀ (l : List PStr) (f : Option Int), underLines Y col l f =
    match (l.filterMap (underOf Y col)).find? isUniversal with | some m => some m | none => match f with | some f => some f | none => (l.filterMap (underOf Y col)).head?
  | [], f => by cases f <;> rfl
  | line :: r, f => by
    have ih := under_lines col r
    rw [underLines, split_rstrip, List.filterMap_cons]
    unfold underOf at ih ⊢
    cases (splitWords line)[col]? with
    | none => exact ih f
    | some w =>
      dsimp only [Option.bind_some]
      cases parseMac Y w with
      | none => exact ih f
      | some m =>
        dsimp only
        rw [List.find?_cons]
        by_cases hm : isUniversal m = true
        · rw [if_pos hm, hm]
        · rw [if_neg hm, (Bool.not_eq_true _).mp hm, ih]
          cases f <;> simp
/-- `_find_mac_under_heading`: the heading is a word of the first line, as it is written; of the MAC addresses at its position in the later lines the first universal one, else the
first one. -/
def UnderIs (command arg heading : PStr) (s : St ω) (R : Out PyExc (St ω) (Option Int)) : Prop :=
  Then (getStdout Y command [arg] s) R fun o s => R = (.ok (match o with
    | none => none
    | some out => ((splitWords ((lines out).headD [])).idxOf? heading).bind fun col => best ((lines out).tail.filterMap (underOf Y col))), s)
theorem under_iff (command arg heading : PStr) (s : St ω) (R : Out PyExc (St ω) (Option Int)) : UnderIs Y command arg heading s R ↔ R = findUnder Y command arg heading s := by
  rw [← then_last]
  unfold UnderIs findUnder
  rw [then_bind]
  refine then_congr fun o s => ?_
  cases o with
  | none => simp [then_pure]
  | some out =>
    dsimp only
    rw [split_rstrip]
    cases (splitWords ((lines out).headD [])).idxOf? heading with
    | none => simp [then_pure]
    | some col => dsimp only [Option.bind_some]; rw [then_pure, under_lines]; rfl
/-- The calls in turn, up to the first that gives a number other than 0. -/
def FirstIs (R : Out PyExc (St ω) (Option Int)) : List (M ω (Option Int)) → St ω → Prop
  | [], s => R = (.ok none, s)
  | c :: l, s => Then (c s) R fun v s => (∀ m, v = some m → m ≠ 0 → R = (.ok (some m), s)) ∧ (v = none ∨ v = some 0 → FirstIs R l s)
theorem first_iff (R : Out PyExc (St ω) (Option Int)) : ∀ l (s : St ω), FirstIs R l s ↔ R = firstTrue l s
  | [], s => Iff.rfl
  | c :: l, s => by
    rw [← then_last]
    unfold FirstIs firstTrue
    rw [then_bind]
    refine then_congr fun v s => ?_
    cases v with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_or, true_implies]; rw [first_iff R l s, then_last]
    | some m =>
      by_cases h : m = 0
      · subst h; simp only [Option.some.injEq, or_true, true_implies, ne_eq, not_true_eq_false, ite_false]
        rw [first_iff R l s, then_last]
        exact ⟨fun h => h.2, fun h => ⟨fun m e h => absurd e.symm h, h⟩⟩
      · simp [h, then_pure]
/-- The getters. `ifconfig` is run up to three times, `ip` once, `arp` up to three times after the address of this host has been asked for; 0 is as good as None there. `lanscan` and
`netstat` are run once, and their result is given as it is. -/
def GetnodeRow : Prop := ∀ {ω H : Type} (Y : Sys ω H) (s : St ω) (R : Out PyExc (St ω) (Option Int)),
  (R = ifconfigGetnode Y s ↔ FirstIs R [findNear Y (cs "ifconfig") [] [cs "hwaddr", cs "ether", cs "address:", cs "lladdr"] (· + 1),
    findNear Y (cs "ifconfig") (cs "-a") [cs "hwaddr", cs "ether", cs "address:", cs "lladdr"] (· + 1),
    findNear Y (cs "ifconfig") (cs "-av") [cs "hwaddr", cs "ether", cs "address:", cs "lladdr"] (· + 1)] s) ∧
  (R = ipGetnode Y s ↔ FirstIs R [findNear Y (cs "ip") (cs "link") [cs "link/ether"] (· + 1)] s) ∧
  (Y.hasGethostbyname = false → (R = arpGetnode Y s ↔ R = (.ok none, s))) ∧
  (Y.hasGethostbyname = true → (R = arpGetnode Y s ↔
    let r := (Y.gethostname >>= Y.gethostbyname) s
    (∀ e s, r = (.error e, s) → R = (if Y.isOs e then .ok none else .error e, s)) ∧
    ∀ ip s, r = (.ok ip, s) → FirstIs R [Y.fsencode ip >>= fun k => findNear Y (cs "arp") (cs "-an") [k] (fun _ => -1),
      Y.fsencode ip >>= fun k => findNear Y (cs "arp") (cs "-an") [k] (· + 1),
      Y.fsencode (40 :: ip ++ [41]) >>= fun k => findNear Y (cs "arp") (cs "-an") [k] (· + 2)] s)) ∧
  (R = lanscanGetnode Y s ↔ NearIs Y (cs "lanscan") (cs "-ai") [cs "lan0"] (fun _ => 0) s R) ∧
  (R = netstatGetnode Y s ↔ UnderIs Y (cs "netstat") (cs "-ian") (cs "Address") s R)
theorem getnodeRow_proven : GetnodeRow := by
  intro ω H Y s R
  refine ⟨(first_iff R _ s).symm, (first_iff R _ s).symm, fun h => ?_, fun h => ?_, (near_iff Y _ _ _ _ s R).symm, (under_iff Y _ _ _ s R).symm⟩
  · unfold arpGetnode; rw [h]; exact Iff.rfl
  · unfold arpGetnode
    rw [h]
    simp only [ite_true]
    rw [bind_run]
    unfold arpAddress
    rcases (Y.gethostname >>= Y.gethostbyname) s with ⟨e | ip, s1⟩
    · simp only [Prod.mk.injEq, Except.error.injEq, and_imp, reduceCtorEq, false_and, false_implies, implies_true, and_true]
      constructor
      · rintro h _ _ rfl rfl; rw [h]; cases Y.isOs e <;> rfl
      · intro h; rw [h e s1 rfl rfl]; cases Y.isOs e <;> rfl
    · simp only [Prod.mk.injEq, Except.ok.injEq, and_imp, reduceCtorEq, false_and, false_implies, implies_true, true_and]
      constructor
      · rintro h _ _ rfl rfl; exact (first_iff R _ _).2 h
      · intro h; exact (first_iff R _ _).1 (h ip s1 rfl rfl)

/-! ### `_parse_mac` -/

/-- A word is a MAC address if the delimiter splits it into six parts of two characters each (of one or two, where leading zeros are left out), and these, one after the other,
the short ones with a zero before them, are a number to base 16 for `int`. -/
def MacRow : Prop := ∀ {ω H : Type} (Y : Sys ω H) (w : PStr) (v : Int), parseMac Y w = some v ↔
  ∃ a b c d e f : PStr, splitOn Y.delim w = [a, b, c, d, e, f] ∧ (∀ p ∈ [a, b, c, d, e, f], p.length = 2 ∨ (Y.short = true ∧ p.length = 1)) ∧
    hexBytes ([a, b, c, d, e, f].flatMap fun p => if p.length = 1 then 48 :: p else p) = some v
theorem macRow_proven : MacRow := by
  intro ω H Y w v
  unfold parseMac
  dsimp only
  by_cases hl : (splitOn Y.delim w).length = 6
  · rw [if_neg (by simpa using hl)]
    match hs : splitOn Y.delim w, hl with
    | [a, b, c, d, e, f], _ =>
      have ex : ∀ P : PStr → PStr → PStr → PStr → PStr → PStr → Prop, (∃ a' b' c' d' e' f', [a, b, c, d, e, f] = [a', b', c', d', e', f'] ∧ P a' b' c' d' e' f') ↔ P a b c d e f := by
        intro P; constructor
        · rintro ⟨_, _, _, _, _, _, h, p⟩; simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact p
        · intro p; exact ⟨_, _, _, _, _, _, rfl, p⟩
      rw [ex]
      cases hz : Y.short with
      | true =>
        rw [if_pos rfl]
        by_cases h : ∀ p ∈ [a, b, c, d, e, f], p.length = 2 ∨ (true = true ∧ p.length = 1)
        · rw [if_neg (by rw [Classical.not_not, List.all_eq_true]; intro p hp; rcases h p hp with g | ⟨_, g⟩ <;> simp [g])]
          have : ([a, b, c, d, e, f].flatMap fun p => List.replicate (2 - p.length) 48 ++ p) = [a, b, c, d, e, f].flatMap fun p => if p.length = 1 then 48 :: p else p := by
            simp only [List.flatMap]
            congr 1
            refine List.map_congr_left fun p hp => ?_
            rcases h p hp with h | ⟨_, h⟩ <;> simp [h]
          rw [this]; exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
        · rw [if_pos (by intro g; refine h fun p hp => ?_; have := List.all_eq_true.1 g p hp; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at this; rcases (by omega : p.length = 2 ∨ p.length = 1) with k | k; exact .inl k; exact .inr ⟨rfl, k⟩)]
          simp only [reduceCtorEq, false_iff]; exact fun g => h fun p hp => by rcases g.1 p hp with k | k; exact .inl k; exact .inr ⟨rfl, k.2⟩
      | false =>
        rw [if_neg (by decide)]
        by_cases h : ∀ p ∈ [a, b, c, d, e, f], p.length = 2
        · rw [if_neg (by rw [Classical.not_not, List.all_eq_true]; intro p hp; simpa using h p hp)]
          have : [a, b, c, d, e, f].flatten = [a, b, c, d, e, f].flatMap fun p => if p.length = 1 then 48 :: p else p := by
            simp only [List.flatMap]
            congr 1
            conv => lhs; rw [← List.map_id [a, b, c, d, e, f]]
            refine List.map_congr_left fun p hp => ?_
            simp [h p hp]
          rw [this]; exact ⟨fun e => ⟨fun p hp => .inl (h p hp), e⟩, fun e => e.2⟩
        · rw [if_pos (by intro g; refine h fun p hp => ?_; simpa using List.all_eq_true.1 g p hp)]
          simp only [reduceCtorEq, false_iff]
          exact fun g => h fun p hp => by rcases g.1 p hp with h | h; exact h; exact absurd h.1 (by decide)
  · rw [if_pos (by simpa using hl)]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, _, _, _, _, _, h, _⟩; rw [h] at hl; exact hl rfl

/-- The usual texts of an address: six bytes in two hexadecimal digits each with the delimiter between them, and, where leading zeros are left out, those with one digit for a byte
below 16. Every one is read back as the number of the six bytes; it is universal exactly if the second lowest bit of the first byte is clear. -/
def shortHex (c : UInt8) : PStr := if c.toNat < 16 then [hexDigit c.toNat] else hexText [c]
def MacLaw : Prop := ∀ {ω H : Type} (Y : Sys ω H) (b : Bytes), b.length = 6 → (Y.delim = 58 ∨ Y.delim = 46) →
  parseMac Y (joinWith Y.delim (b.map fun c => hexText [c])) = some (fromBytes b : Int) ∧
  (Y.short = true → parseMac Y (joinWith Y.delim (b.map shortHex)) = some (fromBytes b : Int)) ∧
  (isUniversal (fromBytes b) = true ↔ (b.headD 0).toNat / 2 % 2 = 0)
theorem split_end (c : Nat) : ∀ w : PStr, c ∉ w → splitOn c w = [w]
  | [], _ => rfl
  | x :: w, h => by
    simp only [List.mem_cons, not_or] at h
    rw [splitOn, if_neg (fun e => h.1 e.symm), split_end c w h.2]
theorem split_word (c : Nat) : ∀ (w s : PStr), c ∉ w → splitOn c (w ++ c :: s) = w :: splitOn c s
  | [], s, _ => by rw [List.nil_append, splitOn, if_pos rfl]
  | x :: w, s, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, splitOn, if_neg (fun e => h.1 e.symm), split_word c w s h.2]
theorem split_join (c : Nat) : ∀ l : List PStr, l ≠ [] → (∀ w ∈ l, c ∉ w) → splitOn c (joinWith c l) = l
  | [], h, _ => absurd rfl h
  | [w], _, h => split_end c w (h w (by simp))
  | w :: v :: l, _, h => by
    rw [joinWith, split_word c w _ (h w (by simp)), split_join c (v :: l) (by simp) fun x hx => h x (by simp [hx])]
    simp
theorem hexBytes_text (b : Bytes) (h : b.length = 6) : hexBytes (hexText b) = some (fromBytes b : Int) := by
  have hl : (hexText b).length = 12 := by rw [hexText_length, h]
  have hd : ∀ c ∈ hexText b, ∃ n, n < 16 ∧ c = hexDigit n := fun c hc => by obtain ⟨n, hn, e⟩ := mem_hexText hc; exact ⟨n, hn, e⟩
  obtain ⟨g1, _⟩ := LongObj.intBytesGrammar_proven 4300 16 (hexText b) (by decide)
    (fun c hc => by obtain ⟨n, hn, rfl⟩ := hd c hc; have := (hexDigit_facts n hn).2.1; omega) (by omega)
  have lit : LongObj.IsLit 16 (hexText b) false 16 (hexText b) := by
    refine ⟨[], [], [], [], by simp, by simp [LongObj.Spaces], by simp [LongObj.Spaces], .inl ⟨rfl, rfl⟩, .plain (by decide), ?_⟩
    refine LongObj.digitPart_of_all _ (fun e => by rw [e] at hl; simp at hl) fun c hc => ?_
    obtain ⟨n, hn, rfl⟩ := hd c hc
    rw [(hexDigit_facts n hn).1]; exact hn
  unfold hexBytes
  rw [show ((16 : Int)) = ((16 : Nat) : Int) from rfl, g1 false 16 _ lit, if_neg (fun h => h.1 (by decide))]
  simp only [LongObj.Long.toInt_ofInt, LongObj.litValue, Bool.false_eq_true, ite_false]
  rw [digitsHv]; simp
theorem no_delim (d : Nat) (hd : d = 58 ∨ d = 46) (n : Nat) (h : n < 16) : d ≠ hexDigit n := by
  have : ∀ n, n < 16 → hexDigit n ≠ 58 ∧ hexDigit n ≠ 46 := by decide
  have := this n h
  omega
theorem macLaw_proven : MacLaw := by
  intro ω H Y b hb hd
  have two : ∀ c : UInt8, hexText [c] = [hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] := fun c => by simp [hexText]
  have nd : ∀ c : UInt8, Y.delim ∉ hexText [c] := fun c h => by
    have := c.toNat_lt
    rw [two] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact no_delim _ hd _ (by omega) h
    · exact no_delim _ hd _ (by omega) h
  have ns : ∀ c : UInt8, Y.delim ∉ shortHex c := fun c h => by
    unfold shortHex at h
    split at h
    · rename_i hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact no_delim _ hd _ hc h
    · exact nd c h
  have pad : ∀ c : UInt8, (if (shortHex c).length = 1 then 48 :: shortHex c else shortHex c) = hexText [c] := fun c => by
    unfold shortHex
    split
    · rename_i hc; rw [if_pos (show [hexDigit c.toNat].length = 1 from rfl), two, show c.toNat / 16 = 0 by omega, show c.toNat % 16 = c.toNat by omega]; rfl
    · rw [two, if_neg (by simp)]
  have sl : ∀ c : UInt8, (shortHex c).length = 2 ∨ (shortHex c).length = 1 := fun c => by unfold shortHex; split; exact .inr rfl; rw [two]; exact .inl rfl
  match b, hb with
  | [b0, b1, b2, b3, b4, b5], _ =>
    have ht := hexBytes_text [b0, b1, b2, b3, b4, b5] rfl
    have cat : hexText [b0, b1, b2, b3, b4, b5] = hexText [b0] ++ (hexText [b1] ++ (hexText [b2] ++ (hexText [b3] ++ (hexText [b4] ++ (hexText [b5] ++ []))))) := by simp [hexText]
    rw [cat] at ht
    refine ⟨(macRow_proven Y _ _).2 ⟨hexText [b0], hexText [b1], hexText [b2], hexText [b3], hexText [b4], hexText [b5], ?_, ?_, ?_⟩,
      fun hs => (macRow_proven Y _ _).2 ⟨shortHex b0, shortHex b1, shortHex b2, shortHex b3, shortHex b4, shortHex b5, ?_, ?_, ?_⟩, ?_⟩
    · exact split_join _ _ (by simp) fun w hw => by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nd _
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl (by rw [two]; rfl)
    · simp only [List.flatMap_cons, List.flatMap_nil, two, List.length_cons, List.length_nil, show ¬ (0 + 1 + 1 = 1) by decide, ite_false] at ht ⊢; exact ht
    · exact split_join _ _ (by simp) fun w hw => by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ns _
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (sl _).imp id fun h => ⟨hs, h⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, pad]; exact ht
    · rw [universalRow_proven]
      have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt; have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
      have e := fromBytes_append [b0] [b1, b2, b3, b4, b5]
      have l := fromBytes_lt [b1, b2, b3, b4, b5]
      have o : fromBytes [b0] = b0.toNat := by simp [fromBytes]
      rw [o] at e
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e l
      simp only [List.headD_cons]
      unfold ibits
      omega
end
end PyLean.CoreLibs.UuidMod
