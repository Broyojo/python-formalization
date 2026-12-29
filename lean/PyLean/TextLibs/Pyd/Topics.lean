import PyLean.TextLibs.Pyd.HelperWrong

/-! Lib/pydoc.py: Helper.help and what is behind it (:2058-2077, 2082-2210), with the laws. The tables symbols, keywords and topics are attributes. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Tables -/
/-- `d.get(k)`: the names of a table are texts. -/
def look1 (l : Names) (k : V) : Option V := match k with | .str t => l.lookup t | _ => none
/-- K holds of the names and values of a table. -/
def IsTable (v : V) (s : S) (y : R V) (K : Names → Prop) : Prop := (∀ l, Pdb.Out.namesOf v = some l → K l) ∧ (Pdb.Out.namesOf v = none → y = (.error badShape, s))
theorem isTable_iff {v} {s : S} {y : R V} {K} {k : Names → S → R V} {w} (h : ∀ l, K l ↔ y = k l s) : IsTable v s y K ↔ y = Then (Pdb.Out.namesM v w s) k := by
  unfold IsTable Pdb.Out.namesM
  cases Pdb.Out.namesOf v with
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some l => exact ⟨fun q => (h l).1 (q.1 l rfl), fun q => ⟨fun _ e => (by cases e; exact (h _).2 q), fun e => by cases e⟩⟩
def keysV (l : Names) : V := V.list (l.map fun x => .str x.1)

/-! ### help (:2058-2077) -/
def helpOn (thing cli : V) : M V := do call "doc" [thing, st "Help on %s:"] [(cs "output", ← hp "_output"), (cs "is_cli", cli)]
def constant (t : T) : Option V := if t = cs "True" then some (.bool true) else if t = cs "False" then some (.bool false) else if t = cs "None" then some .none else none
def helpText (t : T) (cli : V) : M V := do
  if t = cs "keywords" then call "self.listkeywords" else
  if t = cs "symbols" then call "self.listsymbols" else
  if t = cs "topics" then call "self.listtopics" else
  if t = cs "modules" then call "self.listmodules" else
  if t.take 8 = cs "modules " then call "self.listmodules" [.str ((wordsOf (t.length + 1) t).getD 1 [])] else
  if ((← Pdb.Out.namesM (← hp "symbols")).lookup t).isSome = true then call "self.showsymbol" [.str t] else
  if (constant t).isSome = true then helpOn ((constant t).getD .none) cli else
  if ((← Pdb.Out.namesM (← hp "keywords")).lookup t).isSome = true then call "self.showtopic" [.str t] else
  if ((← Pdb.Out.namesM (← hp "topics")).lookup t).isSome = true then call "self.showtopic" [.str t] else
  if t ≠ [] then helpOn (.str t) cli else helpOn (.meth (cs "str")) cli
def helpBody (request cli : V) : M V := if isStr request = true then do helpText (Bd.strip (← text request)) cli else do
  if (← call "isinstance" [request, .meth (cs "Helper")]).truth = true then call "self()" else helpOn request cli
def helperHelp (request cli : V) : M V := do
  let _ ← helpBody request cli
  let _ ← say [10]
  return .none
def helperHelpA (request : V) (cli : Option V) : M V := helperHelp request (dflt cli (.bool false))
def HelpOn (thing cli : V) (w : World) (s : S) (y : R V) : Prop := HP s "_output" y fun out => y = w.ask "doc" [thing, .str (cs "Help on %s:")] s [(cs "output", out), (cs "is_cli", cli)]
theorem helpOn_iff {t c w s y} : HelpOn t c w s y ↔ y = helpOn t c w s := by unfold helpOn; simp only [bind_run]; exact hp_iff fun _ => Iff.rfl
/-- A list for four words; the modules with a word for modules and this word; a symbol; the objects True, False and None; a keyword or a topic; and else what has this name, or str for the empty text -/
def HelpText (t : T) (cli : V) (w : World) (s : S) (y : R V) : Prop :=
  let In (n : String) (s : S) (A N : Prop) : Prop := HP s n y fun v => IsTable v s y fun l => ((l.lookup t).isSome = true → A) ∧ (¬(l.lookup t).isSome = true → N)
  (t = cs "keywords" → y = w.ask "self.listkeywords" [] s) ∧ (¬t = cs "keywords" → (t = cs "symbols" → y = w.ask "self.listsymbols" [] s) ∧ (¬t = cs "symbols" →
  (t = cs "topics" → y = w.ask "self.listtopics" [] s) ∧ (¬t = cs "topics" → (t = cs "modules" → y = w.ask "self.listmodules" [] s) ∧ (¬t = cs "modules" →
  (t.take 8 = cs "modules " → ∀ l, Words l t → y = w.ask "self.listmodules" [.str (l.getD 1 [])] s) ∧ (¬t.take 8 = cs "modules " → In "symbols" s (y = w.ask "self.showsymbol" [.str t] s) (
  ((constant t).isSome = true → (t = cs "True" → HelpOn (.bool true) cli w s y) ∧ (t = cs "False" → HelpOn (.bool false) cli w s y) ∧ (t = cs "None" → HelpOn .none cli w s y)) ∧ (¬(constant t).isSome = true →
  In "keywords" s (y = w.ask "self.showtopic" [.str t] s) (In "topics" s (y = w.ask "self.showtopic" [.str t] s) ((t ≠ [] → HelpOn (.str t) cli w s y) ∧ (¬t ≠ [] → HelpOn (.meth (cs "str")) cli w s y))))))))))
theorem helpText_iff {t c w s y} : HelpText t c w s y ↔ y = helpText t c w s := by
  have three : ((constant t).isSome = true → (t = cs "True" → HelpOn (.bool true) c w s y) ∧ (t = cs "False" → HelpOn (.bool false) c w s y) ∧ (t = cs "None" → HelpOn .none c w s y)) ↔ ((constant t).isSome = true → HelpOn ((constant t).getD .none) c w s y) := by
    by_cases h1 : t = cs "True"
    · subst h1; exact ⟨fun h _ => (h rfl).1 rfl, fun h _ => ⟨fun _ => h rfl, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
    · by_cases h2 : t = cs "False"
      · subst h2; exact ⟨fun h _ => (h rfl).2.1 rfl, fun h _ => ⟨fun e => absurd e (by decide), fun _ => h rfl, fun e => absurd e (by decide)⟩⟩
      · by_cases h3 : t = cs "None"
        · subst h3; exact ⟨fun h _ => (h rfl).2.2 rfl, fun h _ => ⟨fun e => absurd e (by decide), fun e => absurd e (by decide), fun _ => h rfl⟩⟩
        · have : constant t = none := by unfold constant; rw [if_neg h1, if_neg h2, if_neg h3]
          rw [this]; simp
  unfold HelpText helpText; simp only [three, bind_run, ite_run, the_iff (words_iff _ _ (Nat.lt_succ_self _))]
  exact if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl (if_iff Iff.rfl (hp_iff fun _ => isTable_iff fun _ => if_iff Iff.rfl (if_iff helpOn_iff
    (hp_iff fun _ => isTable_iff fun _ => if_iff Iff.rfl (hp_iff fun _ => isTable_iff fun _ => if_iff Iff.rfl (if_iff helpOn_iff helpOn_iff)))))))))
/-- A text without the white space around it; a Helper begins to ask; any other object is documented. A line end comes behind each. -/
def HelperHelpAt (request cli : V) (w : World) (s : S) (y : R V) : Prop := Step (fun x =>
    (∀ t, request = .str t → ∀ u, Inner t u → HelpText u cli w s x) ∧ ((∀ t, request ≠ .str t) → On (w.ask "isinstance" [request, .meth (cs "Helper")] s) x fun b s => (b.truth = true → x = w.ask "self()" [] s) ∧ (¬b.truth = true → HelpOn request cli w s x)))
  y fun _ s => Says (cs "\n") w s y fun s => y = (.ok .none, s)
theorem helperHelp_iff {r c w s y} : HelperHelpAt r c w s y ↔ y = helperHelp r c w s := by
  unfold helperHelp; simp only [bind_run]
  refine step_iff (fun x => ?_) fun _ _ => says_iff fun _ => Iff.rfl
  unfold helpBody; simp only [bind_run, ite_run, ask_run, the_iff fun _ => inner_iff]
  exact isStr_iff (fun _ => helpText_iff) (on_iff fun _ _ => if_iff Iff.rfl helpOn_iff)

/-! ### list, listkeywords, listsymbols, listtopics (:2082-2115) -/
/-- `' ' * n` -/
def blanksN (n : Int) : M T := if n < -2 ^ 63 ∨ 2 ^ 63 ≤ n then fun _ s => (.error (tooBig s), s) else return List.replicate n.toNat 32
def cell (l : List T) (rows columns colw : Int) (row col : Nat) : M V := do
  match l[((col : Int) * rows + row).toNat]? with
  | none => return .none
  | some x =>
    let _ ← say x
    if (col : Int) < columns - 1 then sayM (do return .str (32 :: (← blanksN (colw - 1 - x.length)))) else return .none
def listRows (l : List T) (columns width : Int) : M V := do
  if columns = 0 then raise (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")) else
  let colw := width.fdiv columns
  let rows := ((l.length : Int) + columns - 1).fdiv columns
  eachP (fun row => do let _ ← eachP (cell l rows columns colw row) (List.range columns.toNat); let _ ← say [10]; return .none) (List.range rows.toNat)
def helperList (items : V) (columns width : Int) : M V := do listRows (Op.sortT (← textsM items)) columns width
def helperListA (items : V) (columns width : Option Int) : M V := helperList items (dflt columns 4) (dflt width 80)
def BlanksN (n : Int) (s : S) (y : R V) (K : T → Prop) : Prop := (n < -2 ^ 63 ∨ 2 ^ 63 ≤ n → y = (.error (tooBig s), s)) ∧ (¬(n < -2 ^ 63 ∨ 2 ^ 63 ≤ n) → K (List.replicate n.toNat 32))
theorem blanksN_iff {n s w} {y : R V} {K : T → Prop} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : BlanksN n s y K ↔ y = Then (blanksN n w s) k := by
  unfold BlanksN blanksN; rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _)
/-- The names in order, down the columns: at a place of the row stands the name col * rows + row, if there is one, and behind it, but not in the last column, one blank and more up to the width of a column. -/
def CellAt (l : List T) (rows columns colw : Int) (row col : Nat) (w : World) (s : S) (y : R V) : Prop :=
  (l[((col : Int) * rows + row).toNat]? = none → y = (.ok .none, s)) ∧ ∀ x, l[((col : Int) * rows + row).toNat]? = some x → Says x w s y fun s =>
    ((col : Int) < columns - 1 → Writes w s y fun f s => BlanksN (colw - 1 - x.length) s y fun b => y = w.ask "call" [f, .str (cs " " ++ b)] s) ∧ (¬(col : Int) < columns - 1 → y = (.ok .none, s))
theorem cell_iff {l rows columns colw row col w s y} : CellAt l rows columns colw row col w s y ↔ y = cell l rows columns colw row col w s := by
  unfold CellAt cell sayM
  cases l[((col : Int) * rows + row).toNat]? with
  | none => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  | some x =>
    simp only [bind_run, ite_run, ask_run, then_assoc, pure_run, then_ok]
    have k := says_iff (t := x) (w := w) (s := s) (y := y) fun s => if_iff (c := (col : Int) < columns - 1) (writes_iff (w := w) (s := s) (y := y) fun f s => blanksN_iff (n := colw - 1 - x.length) (w := w) fun b => (Iff.rfl : y = w.ask "call" [f, .str (cs " " ++ b)] s ↔ _)) (Iff.rfl : y = (.ok .none, s) ↔ _)
    exact ⟨fun h => k.1 (h.2 x rfl), fun h => ⟨fun q => (by cases q), fun _ q => (by cases q; exact k.2 h)⟩⟩
def HelperListAt (items : V) (columns width : Int) (w : World) (s : S) (y : R V) : Prop := IsTexts items s y fun l => ∀ r, Ordered l r →
  (columns = 0 → y = (.error (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")), s)) ∧
  (¬columns = 0 → let rows := ((r.length : Int) + columns - 1).fdiv columns
    Every (fun row s z => Step (Every (fun col s z => CellAt r rows columns (width.fdiv columns) row col w s z) · (List.range columns.toNat) s) z fun _ s => Says (cs "\n") w s z fun s => z = (.ok .none, s)) y (List.range rows.toNat) s)
theorem helperList_iff {i c d w s y} : HelperListAt i c d w s y ↔ y = helperList i c d w s := by
  unfold helperList listRows HelperListAt; simp only [bind_run, ite_run, the_iff fun _ => ordered_iff]
  refine isTexts_iff fun l => if_iff Iff.rfl (every_iff (fun row s z => ?_) _ _)
  exact step_iff (fun _ => by exact every_iff (f := cell _ _ _ _ row) (fun _ _ _ => cell_iff) _ _) fun _ _ => says_iff fun _ => Iff.rfl

def keywordsText : T := cs "\nHere is a list of the Python keywords.  Enter any keyword to get more help.\n\n"
def symbolsText : T := cs "\nHere is a list of the punctuation symbols which Python assigns special meaning\nto. Enter any symbol to get more help.\n\n"
def topicsText : T := cs "\nHere is a list of available topics.  Enter any topic name to get more help.\n\n"
def listNames (t : T) (n : String) (kw : List (T × V)) : M V := do
  let _ ← say t
  let _ ← call "self.list" [keysV (← Pdb.Out.namesM (← hp n))] kw
  return .none
def listKeywords : M V := listNames keywordsText "keywords" []
def listSymbols : M V := listNames symbolsText "symbols" []
def listTopics : M V := listNames topicsText "topics" [(cs "columns", .int 3)]
/-- The text, and then the names of the table, for the list -/
def ListNames (t : String) (n : String) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := Says (cs t) w s y fun s => HP s n y fun v => IsTable v s y fun l =>
  On (w.ask "self.list" [V.list (l.map fun x => .str x.1)] s kw) y fun _ s => y = (.ok .none, s)
theorem listNames_iff {t : String} {n kw w s y} : ListNames t n kw w s y ↔ y = listNames (cs t) n kw w s := by
  unfold listNames; simp only [bind_run]; exact says_iff fun _ => hp_iff fun _ => isTable_iff fun _ => on_iff fun _ _ => Iff.rfl

/-! ### showtopic, _gettopic, showsymbol (:2117-2182) -/
def sorry_ : T := cs "\nSorry, topic and keyword documentation is not available because the\nmodule \"pydoc_data.topics\" could not be found.\n"
/-- `self.topics.get(topic, self.keywords.get(topic))` -/
def targetOf (topic : V) : M V := do
  let t ← Pdb.Out.namesM (← hp "topics")
  let k ← Pdb.Out.namesM (← hp "keywords")
  return (look1 t topic).getD ((look1 k topic).getD .none)
def noTopic (topic : V) : M V := do let _ ← sayM (do return .str (cs "no documentation found for " ++ ((← reprM topic) ++ [10]))); return .none
/-- The other topics of the table with more in front of a blank -/
def withMore (xrefs more : V) : M V := if more.truth = true then do return .str ((← text (if xrefs.truth = true then xrefs else st "")) ++ (32 :: (← textOr more concatX))) else return xrefs
def topicText (m label : V) : M V := do call "getitem" [← readP (← readP m "topics") "topics", label]
def related (xrefs : V) (doc : T) : M T := if xrefs.truth = true then do
    let t ← text xrefs
    let l ← textsM (← call "textwrap.wrap" [.str (cs "Related help topics: " ++ (List.intercalate (cs ", ") (wordsOf (t.length + 1) t) ++ [10])), .int 72])
    return doc ++ (10 :: (List.intercalate [10] l ++ [10]))
  else return doc
def giveTopic (topic : V) (doc : T) : M V := do
  if (← hp "_output") = .none then
    let _ ← call "pager" [.str doc, .str (cs "Help on " ++ (← shown topic))]
    return .none
  else
    let _ ← say doc
    return .none
def showTopic (topic more : V) : M V := fun w s => Else (w.ask "import pydoc_data.topics" [] s) ["ImportError"] (fun _ s => Then (say sorry_ w s) fun _ s => (.ok .none, s)) fun m s => (do
  let target ← targetOf topic
  if target.truth = true then
    if isStr target = true then do let t ← text target; call "self.showtopic" [.str t, more] else
    let (label, xrefs) ← pair target
    fun w s => Else (topicText m label w s) ["KeyError"] (fun _ s => noTopic topic w s) fun doc s => (do
      let doc ← asText doc "strip"
      let xrefs ← withMore xrefs more
      let doc ← related xrefs (Bd.strip doc ++ [10])
      giveTopic topic doc : M V) w s
  else noTopic topic : M V) w s
def showTopicA (topic : V) (more : Option V) : M V := showTopic topic (dflt more (st ""))
def Target (topic : V) (s : S) (y : R V) (K : V → Prop) : Prop := HP s "topics" y fun v => IsTable v s y fun t => HP s "keywords" y fun v => IsTable v s y fun k =>
  ∀ r, (∀ n v, topic = .str n → t.lookup n = some v → r = v) → (∀ n v, topic = .str n → t.lookup n = none → k.lookup n = some v → r = v) → ((∀ n, topic = .str n → t.lookup n = none ∧ k.lookup n = none) → r = .none) → K r
theorem target_iff {topic w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : Target topic s y K ↔ y = Then (targetOf topic w s) k := by
  unfold Target targetOf; simp only [bind_run, then_assoc]
  refine hp_iff fun _ => isTable_iff fun t => hp_iff fun _ => isTable_iff fun q => ?_
  simp only [pure_run, then_ok]
  have one : ∀ r, ((∀ n v, topic = .str n → t.lookup n = some v → r = v) ∧ (∀ n v, topic = .str n → t.lookup n = none → q.lookup n = some v → r = v) ∧ ((∀ n, topic = .str n → t.lookup n = none ∧ q.lookup n = none) → r = .none)) ↔
      r = (look1 t topic).getD ((look1 q topic).getD .none) := fun r => by
    by_cases c : ∃ n, topic = .str n
    · obtain ⟨n, rfl⟩ := c
      show _ ↔ r = (t.lookup n).getD ((q.lookup n).getD .none)
      cases h1 : t.lookup n with
      | some v => exact ⟨fun g => g.1 n v rfl h1, fun g => ⟨fun _ _ e k => (by cases e; rw [h1] at k; cases k; exact g), fun _ _ e k => (by cases e; rw [h1] at k; cases k), fun k => by have := (k n rfl).1; rw [h1] at this; cases this⟩⟩
      | none => cases h2 : q.lookup n with
        | some v => exact ⟨fun g => g.2.1 n v rfl h1 h2, fun g => ⟨fun _ _ e k => (by cases e; rw [h1] at k; cases k), fun _ _ e _ k => (by cases e; rw [h2] at k; cases k; exact g), fun k => by have := (k n rfl).2; rw [h2] at this; cases this⟩⟩
        | none => exact ⟨fun g => g.2.2 fun _ e => (by cases e; exact ⟨h1, h2⟩), fun g => ⟨fun _ _ e k => (by cases e; rw [h1] at k; cases k), fun _ _ e _ k => (by cases e; rw [h2] at k; cases k), fun _ => g⟩⟩
    · have e : ∀ l, look1 l topic = none := fun l => by unfold look1; split; exact absurd ⟨_, rfl⟩ c; rfl
      have f : ∀ n, topic ≠ .str n := fun n q => c ⟨n, q⟩
      simp [e, f]
  constructor
  · intro g; obtain ⟨a, b, c⟩ := (one _).2 rfl; exact (h _).1 (g _ a b c)
  · intro g r a b c; rw [(one r).1 ⟨a, b, c⟩]; exact (h _).2 g
def NoTopic (topic : V) (w : World) (s : S) (y : R V) : Prop := Writes w s y fun f s => Repr topic w s y fun t s => On (w.ask "call" [f, .str (cs "no documentation found for " ++ (t ++ cs "\n"))] s) y fun _ s => y = (.ok .none, s)
theorem noTopic_iff {t w s y} : NoTopic t w s y ↔ y = noTopic t w s := by
  unfold noTopic sayM; simp only [bind_run, ask_run, then_assoc, pure_run, then_ok]; exact writes_iff fun _ _ => repr_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def WithMore (xrefs more : V) (s : S) (y : R V) (K : V → Prop) : Prop :=
  (more.truth = true → ∀ x, (xrefs.truth = true → x = xrefs) → (¬xrefs.truth = true → x = .str []) → IsText x s y fun x => TextOr more concatX s y fun m => K (.str (x ++ (cs " " ++ m)))) ∧ (¬more.truth = true → K xrefs)
theorem withMore_iff {x m w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : WithMore x m s y K ↔ y = Then (withMore x m w s) k := by
  unfold WithMore withMore; rw [or_other]; simp only [ite_run, bind_run, then_ite, then_assoc, pure_run, then_ok]
  exact if_iff (isText_iff fun _ => textOr_iff fun _ => h _) (h _)
def Item (m label : V) (w : World) (s : S) (y : R V) : Prop := ReadP m "topics" w s y fun t s => ReadP t "topics" w s y fun t s => y = w.ask "getitem" [t, label] s
theorem item_iff {m l w s y} : Item m l w s y ↔ y = topicText m l w s := by unfold topicText; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
/-- The names of the other topics, in lines of at most 72 characters behind an empty line -/
def Related (xrefs : V) (doc : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (xrefs.truth = true → IsText xrefs s y fun t => ∀ l, Words l t →
    On (w.ask "textwrap.wrap" [.str (cs "Related help topics: " ++ (List.intercalate (cs ", ") l ++ cs "\n")), .int 72] s) y fun v s => IsTexts v s y fun l => K (doc ++ (cs "\n" ++ (List.intercalate (cs "\n") l ++ cs "\n"))) s) ∧ (¬xrefs.truth = true → K doc s)
theorem related_iff {x d w s} {y : R V} {K} {k : T → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Related x d w s y K ↔ y = Then (related x d w s) k := by
  unfold Related related; simp only [the_iff (words_iff _ _ (Nat.lt_succ_self _)), ite_run, bind_run, then_ite, then_assoc, ask_run, pure_run, then_ok]
  exact if_iff (isText_iff fun _ => on_iff fun _ _ => isTexts_iff fun _ => h _ _) (h _ _)
def GiveTopic (topic : V) (doc : T) (w : World) (s : S) (y : R V) : Prop := HP s "_output" y fun out =>
  (out = .none → Shown topic w s y fun t s => On (w.ask "pager" [.str doc, .str (cs "Help on " ++ t)] s) y fun _ s => y = (.ok .none, s)) ∧ (¬out = .none → Says doc w s y fun s => y = (.ok .none, s))
theorem giveTopic_iff {t d w s y} : GiveTopic t d w s y ↔ y = giveTopic t d w s := by
  unfold giveTopic; simp only [bind_run, ite_run, ask_run]; exact hp_iff fun _ => if_iff (Dt.shown_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (says_iff fun _ => Iff.rfl)
/-- Without the module a notice; a topic is looked for in the topics, then in the keywords; an alias is shown as the topic that it names, by the same function; a label without a text is as a missing topic. The text goes to the pager or to the output of the object. -/
def ShowTopicAt (topic more : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import pydoc_data.topics" [] s) ["ImportError"] y
  (fun _ s => Says (cs "\nSorry, topic and keyword documentation is not available because the\nmodule \"pydoc_data.topics\" could not be found.\n") w s y fun s => y = (.ok .none, s)) fun m s =>
  Target topic s y fun target => (target.truth = true → (∀ t, target = .str t → y = w.ask "self.showtopic" [.str t, more] s) ∧ ((∀ t, target ≠ .str t) → IsPair target s y fun label xrefs =>
      Tried (Item m label w s) ["KeyError"] y (fun _ s => NoTopic topic w s y) fun doc s => AsText doc "strip" s y fun doc => ∀ d, Inner doc d → WithMore xrefs more s y fun xrefs => Related xrefs (d ++ cs "\n") w s y fun doc s => GiveTopic topic doc w s y)) ∧
    (¬target.truth = true → NoTopic topic w s y)
theorem showTopic_iff {t m w s y} : ShowTopicAt t m w s y ↔ y = showTopic t m w s := by
  unfold showTopic ShowTopicAt; simp only [bind_run, ite_run, the_iff fun _ => inner_iff]
  exact or_iff (fun _ _ => says_iff fun _ => Iff.rfl) fun _ _ => target_iff fun _ => if_iff (isStr_iff (fun _ => Iff.rfl) (isPair_iff fun _ _ => tried_iff (fun _ => item_iff) (fun _ _ => noTopic_iff) fun _ _ =>
    asText_iff fun _ => withMore_iff fun _ => related_iff fun _ _ => giveTopic_iff)) noTopic_iff
def noneFound : X := valueX (cs "could not find topic")
def getTopic (topic more : V) : M V := fun w s => Else (w.ask "import pydoc_data.topics" [] s) ["ImportError"] (fun _ s => (.ok (V.list [.str sorry_, st ""]), s)) fun m s => (do
  let target ← targetOf topic
  if target.truth = true then
    if isStr target = true then do let t ← text target; call "self._gettopic" [.str t, more] else
    let (label, xrefs) ← pair target
    let doc ← topicText m label
    let xrefs ← withMore xrefs more
    return V.list [doc, xrefs]
  else raise noneFound : M V) w s
def getTopicA (topic : V) (more : Option V) : M V := getTopic topic (dflt more (st ""))
/-- The same as a pair of the text, as it is, and the other topics; a missing topic is a ValueError, and a label without a text the KeyError of the table. -/
def GetTopicAt (topic more : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import pydoc_data.topics" [] s) ["ImportError"] y
  (fun _ s => y = (.ok (V.list [.str (cs "\nSorry, topic and keyword documentation is not available because the\nmodule \"pydoc_data.topics\" could not be found.\n"), .str []]), s)) fun m s =>
  Target topic s y fun target => (target.truth = true → (∀ t, target = .str t → y = w.ask "self._gettopic" [.str t, more] s) ∧ ((∀ t, target ≠ .str t) → IsPair target s y fun label xrefs =>
      Step (Item m label w s) y fun doc s => WithMore xrefs more s y fun xrefs => y = (.ok (V.list [doc, xrefs]), s))) ∧
    (¬target.truth = true → y = (.error (builtinX "ValueError" [] (cs "could not find topic")), s))
theorem getTopic_iff {t m w s y} : GetTopicAt t m w s y ↔ y = getTopic t m w s := by
  unfold getTopic GetTopicAt; simp only [bind_run, ite_run]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => target_iff fun _ => if_iff (isStr_iff (fun _ => Iff.rfl) (isPair_iff fun _ _ => step_iff (fun _ => item_iff) fun _ _ => withMore_iff fun _ => Iff.rfl)) Iff.rfl
/-- The text of a KeyError, for a key that is a text, None, a bool or an int that can be written -/
def keyText (k : V) : T := match k with
  | .str t => UnicodeObj.unicodeRepr t
  | .none => cs "None"
  | .bool b => boolText b
  | .int i => if Long i then cs "<key>" else Bd.num i
  | _ => cs "<key>"
def keyX (k : V) : M V := raise (builtinX "KeyError" ["LookupError"] (keyText k))
def topicPart (t : T) : T := t.takeWhile (· ≠ 32)
def showSymbol (symbol : V) : M V := do
  match look1 (← Pdb.Out.namesM (← hp "symbols")) symbol with
  | none => keyX symbol
  | some v =>
    let t ← asText v "partition"
    let _ ← call "self.showtopic" [.str (topicPart t), .str ((t.drop (topicPart t).length).tail)]
    return .none
theorem drop_while (p : Nat → Bool) : ∀ t : T, t.drop (t.takeWhile p).length = t.dropWhile p
  | [] => rfl
  | c :: t => by
    cases h : p c with
    | true => rw [List.takeWhile_cons_of_pos h, List.dropWhile_cons_of_pos h]; exact drop_while p t
    | false => rw [List.takeWhile_cons_of_neg (by simp [h]), List.dropWhile_cons_of_neg (by simp [h])]; rfl
/-- a is what stands before the first blank, and b what stands behind it. -/
def Parted (t a b : T) : Prop := (¬32 ∈ a) ∧ (t = a ++ 32 :: b ∨ t = a ∧ b = [])
theorem parted_iff {t a b} : Parted t a b ↔ a = topicPart t ∧ b = (t.drop (topicPart t).length).tail := by
  unfold Parted topicPart
  have go : ∀ {a r : T}, ¬32 ∈ a → (∀ c, r.head? = some c → c = 32) → (a ++ r).takeWhile (· ≠ 32) = a := fun {a r} h k =>
    (takeWhile_stop (fun c hc => by simp; rintro rfl; exact h hc) fun c hc => by simp [k c hc]).1
  constructor
  · rintro ⟨h, rfl | ⟨rfl, rfl⟩⟩
    · rw [go h (by simp)]; simp
    · have := go (a := t) (r := []) h (by simp); rw [List.append_nil] at this; rw [this]; simp
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun h => by simpa using Pdb.mem_takeWhile h, ?_⟩
    have e : t.drop (t.takeWhile (· ≠ 32)).length = t.dropWhile (· ≠ 32) := drop_while _ t
    rw [e]
    have k := List.takeWhile_append_dropWhile (p := fun c : Nat => decide (c ≠ 32)) (l := t)
    cases d : t.dropWhile (· ≠ 32) with
    | nil => right; rw [d] at k; simp only [List.append_nil] at k; exact ⟨k.symm, rfl⟩
    | cons c l =>
      have := List.head?_dropWhile_not (p := fun c : Nat => decide (c ≠ 32)) (l := t); rw [d] at this
      left; have q : c = 32 := by simpa using this
      rw [d, q] at k; exact k.symm
/-- The topic of a symbol, and behind a blank more of them; a symbol that is not in the table is a KeyError. -/
def ShowSymbolAt (symbol : V) (w : World) (s : S) (y : R V) : Prop := HP s "symbols" y fun v => IsTable v s y fun l =>
  (∀ v, look1 l symbol = some v → AsText v "partition" s y fun t => ∀ a b, Parted t a b → On (w.ask "self.showtopic" [.str a, .str b] s) y fun _ s => y = (.ok .none, s)) ∧
  (look1 l symbol = none → y = (.error (builtinX "KeyError" ["LookupError"] (keyText symbol)), s))
theorem showSymbol_iff {q w s y} : ShowSymbolAt q w s y ↔ y = showSymbol q w s := by
  have two : ∀ t (P : T → T → Prop), (∀ a b, Parted t a b → P a b) ↔ P (topicPart t) ((t.drop (topicPart t).length).tail) := fun t P => ⟨fun h => h _ _ (parted_iff.2 ⟨rfl, rfl⟩), fun h a b k => by obtain ⟨rfl, rfl⟩ := parted_iff.1 k; exact h⟩
  unfold showSymbol ShowSymbolAt; simp only [bind_run, two]
  refine hp_iff fun _ => isTable_iff fun l => ?_
  cases look1 l q with
  | none => exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ e => (by cases e), fun _ => h⟩⟩
  | some v => exact ⟨fun h => (asText_iff fun _ => on_iff fun _ _ => Iff.rfl).1 (h.1 v rfl), fun h => ⟨fun _ e => (by cases e; exact (asText_iff fun _ => on_iff fun _ _ => Iff.rfl).2 h), fun e => by cases e⟩⟩

/-! ### listmodules (:2184-2210) -/
/-- The name of a package without `.__init__` at its end -/
def packaged (t : T) : T := if ends (cs ".__init__") t = true then t.take (t.length - 9) ++ cs " (package)" else t
def Packaged (t r : T) : Prop := (∀ a, t = a ++ cs ".__init__" → r = a ++ cs " (package)") ∧ ((¬∃ a, t = a ++ cs ".__init__") → r = t)
theorem packaged_iff {t r} : Packaged t r ↔ r = packaged t := by
  unfold Packaged packaged
  by_cases h : ∃ a, t = a ++ cs ".__init__"
  · obtain ⟨a, rfl⟩ := h
    have e : ends (cs ".__init__") (a ++ cs ".__init__") = true := by unfold ends; simp
    have l : (cs ".__init__").length = 9 := by decide
    rw [if_pos e]; simp only [List.length_append, l, Nat.add_sub_cancel, List.take_left']
    exact ⟨fun k => k.1 a rfl, fun k => ⟨fun b q => by rw [← List.append_cancel_right q]; exact k, fun n => absurd ⟨a, rfl⟩ n⟩⟩
  · have e : ¬ends (cs ".__init__") t = true := fun q => h ⟨t.take (t.length - 9), by
      unfold ends at q; have q := eq_of_beq q
      conv => lhs; rw [← List.take_append_drop (t.length - 9) t]
      rw [← q]; rfl⟩
    rw [if_neg e]; exact ⟨fun k => k.2 h, fun k => ⟨fun a q => absurd ⟨a, q⟩ h, fun _ => k⟩⟩
/-- What the scanner calls: callback(path, name, description) or onerror(name) -/
def eventName (x : V) : M V := match x with
  | .cons (.meth c) (.cons _ (.cons n (.cons _ .nil))) => if c = cs "callback" then return n else raise badShape
  | .cons (.meth c) (.cons n .nil) => if c = cs "onerror" then return n else raise badShape
  | _ => raise badShape
def EventName (x : V) (s : S) (y : R V) (K : V → Prop) : Prop := (∀ p n d, x = V.list [.meth (cs "callback"), p, n, d] → K n) ∧ (∀ n, x = V.list [.meth (cs "onerror"), n] → K n) ∧
  ((∀ p n d, x ≠ V.list [.meth (cs "callback"), p, n, d]) → (∀ n, x ≠ V.list [.meth (cs "onerror"), n]) → y = (.error badShape, s))
theorem eventName_iff {x w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : EventName x s y K ↔ y = Then (eventName x w s) k := by
  by_cases a : ∃ p n d, x = V.list [.meth (cs "callback"), p, n, d]
  · obtain ⟨p, n, d, rfl⟩ := a
    exact ⟨fun q => (h n).1 (q.1 p n d rfl), fun q => ⟨fun _ _ _ e => (by cases e; exact (h _).2 q), fun _ e => (by cases e), fun e => absurd rfl (e p n d)⟩⟩
  · by_cases b : ∃ n, x = V.list [.meth (cs "onerror"), n]
    · obtain ⟨n, rfl⟩ := b
      exact ⟨fun q => (h n).1 (q.2.1 n rfl), fun q => ⟨fun _ _ _ e => (by cases e), fun _ e => (by cases e; exact (h _).2 q), fun _ e => absurd rfl (e n)⟩⟩
    · have a : ∀ p n d, x ≠ V.list [.meth (cs "callback"), p, n, d] := fun p n d e => a ⟨p, n, d, e⟩
      have b : ∀ n, x ≠ V.list [.meth (cs "onerror"), n] := fun n e => b ⟨n, e⟩
      have e : eventName x = raise badShape := by
        unfold eventName; split
        · split
          · rename_i c; subst c; exact absurd rfl (a _ _ _)
          · rfl
        · split
          · rename_i c; subst c; exact absurd rfl (b _)
          · rfl
        · rfl
      rw [e]
      exact ⟨fun q => q.2.2 a b, fun q => ⟨fun p n d e => absurd e (a p n d), fun n e => absurd e (b n), fun _ _ => q⟩⟩
/-- `if modname and modname[-9:] == ...` and then `modname.find`: a number that is not 0 cannot be sliced; None, 0 and False come to the second. -/
def counts (v : V) : Bool := match numOf v with | some i => decide (i ≠ 0) | none => false
def scanName (v : V) : M T := if counts v = true then raise (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))) else asText v "find"
def ScanName (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (counts v = true → y = (.error (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))), s)) ∧ (¬counts v = true → AsText v "find" s y K)
theorem scanName_iff {v} {s : S} {y : R V} {K} {k : T → S → R V} {w} (h : ∀ t, K t ↔ y = k t s) : ScanName v s y K ↔ y = Then (scanName v w s) k := by
  unfold scanName; rw [ite_run, then_ite]; exact if_iff Iff.rfl (asText_iff h)
/-- The names without a dot, each once, in the order in which they come -/
def gatherNames (last : V) : List V → List T → M (List T)
  | [], a => if last = .none then return a else do let _ ← raiseV last; return a
  | x :: l, a => do
    let t ← scanName (← eventName x)
    let t := packaged t
    gatherNames last l (if 46 ∈ t ∨ t ∈ a then a else a ++ [t])
def GatherNames (last : V) (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], a, s => (last = .none → K a s) ∧ (¬last = .none → Raised last s y)
  | x :: l, a, s => EventName x s y fun n => ScanName n s y fun t => ∀ u, Packaged t u → (46 ∈ u ∨ u ∈ a → GatherNames last y K l a s) ∧ (¬(46 ∈ u ∨ u ∈ a) → GatherNames last y K l (a ++ [u]) s)
theorem raiseV_err (v : V) (w s) : ∃ e u, (raiseV v : M V) w s = (.error e, u) := by
  unfold raiseV; split
  · rename_i m t
    rw [bind_run]; unfold textsM
    cases textsOf m with
    | none => exact ⟨_, _, rfl⟩
    | some l => exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
theorem gatherNames_iff {last w} {y : R V} {K} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, GatherNames last y K l a s ↔ y = Then (gatherNames last l a w s) k
  | [], a, s => by
    unfold GatherNames gatherNames; rw [ite_run, then_ite]
    refine if_iff2 (fun _ => h _ _) fun _ => (raised_v (w := w)).trans ?_
    obtain ⟨e, u, q⟩ := raiseV_err last w s
    rw [bind_run, q]; exact Iff.rfl
  | x :: l, a, s => by
    unfold GatherNames gatherNames; simp only [bind_run, then_assoc, the_iff fun _ => packaged_iff]
    refine eventName_iff fun _ => scanName_iff fun t => ?_
    by_cases c : 46 ∈ packaged t ∨ packaged t ∈ a
    · rw [if_pos c]; exact ⟨fun q => (gatherNames_iff h l a s).1 (q.1 c), fun q => ⟨fun _ => (gatherNames_iff h l a s).2 q, fun n => absurd c n⟩⟩
    · rw [if_neg c]; exact ⟨fun q => (gatherNames_iff h l _ s).1 (q.2 c), fun q => ⟨fun n => absurd n c, fun _ => (gatherNames_iff h l _ s).2 q⟩⟩
def searchText (k : T) : T := cs "\nHere is a list of modules whose name or summary contains '" ++ (k ++ cs "'.\nIf there are any, enter a module name to get more help.\n\n")
def waitText : T := cs "\nPlease wait a moment while I gather a list of all available modules...\n\n"
def doneText : T := cs "\nEnter any module name to get more help.  Or, type \"modules spam\" to search\nfor modules whose name or summary contain the string \"spam\".\n"
def listModules (key : V) : M V := do
  if key.truth = true then
    let _ ← sayM (do return .str (searchText (← shown key)))
    let _ ← call "apropos" [key]
    return .none
  else
    let _ ← say waitText
    let f ← readP (← call "ModuleScanner") "run"
    let (l, last) ← pair (← call "call" [f, .meth (cs "callback")] [(cs "onerror", .meth (cs "onerror"))])
    let names ← gatherNames last (← listM l) []
    let _ ← call "self.list" [V.list (names.map .str)]
    let _ ← say doneText
    return .none
def listModulesA (key : Option V) : M V := listModules (dflt key (st ""))
/-- With a word a head line that has it and what apropos finds; without one all names without a dot that the scanner gives, a package by its name and (package), between two texts -/
def ListModulesAt (key : V) (w : World) (s : S) (y : R V) : Prop :=
  (key.truth = true → Writes w s y fun f s => Shown key w s y fun k s => On (w.ask "call" [f, .str (cs "\nHere is a list of modules whose name or summary contains '" ++ (k ++ cs "'.\nIf there are any, enter a module name to get more help.\n\n"))] s) y fun _ s =>
    On (w.ask "apropos" [key] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬key.truth = true → Says (cs "\nPlease wait a moment while I gather a list of all available modules...\n\n") w s y fun s => On (w.ask "ModuleScanner" [] s) y fun m s => ReadP m "run" w s y fun f s =>
    On (w.ask "call" [f, .meth (cs "callback")] s [(cs "onerror", .meth (cs "onerror"))]) y fun p s => IsPair p s y fun l last => IsList l s y fun l => GatherNames last y (fun names s =>
      On (w.ask "self.list" [V.list (names.map .str)] s) y fun _ s => Says (cs "\nEnter any module name to get more help.  Or, type \"modules spam\" to search\nfor modules whose name or summary contain the string \"spam\".\n") w s y fun s => y = (.ok .none, s)) l [] s)
theorem listModules_iff {k w s y} : ListModulesAt k w s y ↔ y = listModules k w s := by
  unfold listModules sayM; simp only [bind_run, ite_run, ask_run, then_assoc, pure_run, then_ok]
  exact if_iff (writes_iff fun _ _ => Dt.shown_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
    (says_iff fun _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => gatherNames_iff (fun _ _ => on_iff fun _ _ => says_iff fun _ => Iff.rfl) _ _ _)
end PyLean.TextLibs.Pdb.Out.Dt.Pd
