import PyLean.TextLibs.Pyd.ScanWrong

/-! Lib/pydoc.py: _url_handler (:2442-2675), with the law. html is the HTMLDoc of the function: its methods are calls, but page is the one that is written here. A function that is handed to multicolumn stands there by what it gives for each name. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Links and lists of names -/
def moduleRef (n : T) : V := .str (cs "<a href=\"" ++ (n ++ (cs ".html\">" ++ (n ++ cs "</a>"))))
def topicRef (n : T) : V := .str (cs "<a href=\"topic?key=" ++ (n ++ (cs "\">" ++ (n ++ cs "</a>"))))
def strong (t : T) : V := .str (cs "<strong class=\"title\">" ++ (t ++ cs "</strong>"))
/-- `html.multicolumn(l, link)` -/
def columnsM (link : T → V) (l : List T) : M T := told "html.multicolumn" [V.list (l.map .str), V.list (l.map link)]
def Columns (link : T → V) (l : List T) : World → S → R V → (T → S → Prop) → Prop := Told "html.multicolumn" [V.list (l.map .str), V.list (l.map link)]
def footText : T := cs "<p align=right class=\"heading-text grey\"><strong>pydoc</strong> by Ka-Ping Yee&lt;ping@lfw.org&gt;</p>"

/-! ### html_index, html_search, html_topics, html_keywords (:2503-2585) -/
def urlIndex : M V := do
  let h ← told "html.heading" [strong (cs "Index of Modules")]
  let names ← textsM (← modA "sys" "builtin_module_names")
  let c ← columnsM moduleRef (names.filter (· ≠ cs "__main__"))
  let b ← told "html.bigsection" [st "Built-in Modules", st "index", .str c]
  let dirs ← listM (← modA "sys" "path")
  let l ← tellAll "html.index" [.meth (cs "seen")] dirs []
  return V.list [st "Index of Modules", .str (h ++ (cs "<p>" ++ (b ++ (l.flatten ++ footText))))]
/-- The modules of the interpreter without __main__, in columns, and then the index of each directory of the path; one dictionary goes to all of these. -/
def UrlIndex (w : World) (s : S) (y : R V) : Prop := Told "html.heading" [strong (cs "Index of Modules")] w s y fun h s => OfMod s "sys" "builtin_module_names" y fun v => IsTexts v s y fun names =>
  Columns moduleRef (names.filter (· ≠ cs "__main__")) w s y fun c s => Told "html.bigsection" [.str (cs "Built-in Modules"), .str (cs "index"), .str c] w s y fun b s => OfMod s "sys" "path" y fun v => IsList v s y fun dirs =>
  TellAll "html.index" [.meth (cs "seen")] w y (fun l s => y = (.ok (V.list [.str (cs "Index of Modules"), .str (h ++ (cs "<p>" ++ (b ++ (l.flatten ++ cs "<p align=right class=\"heading-text grey\"><strong>pydoc</strong> by Ka-Ping Yee&lt;ping@lfw.org&gt;</p>"))))]), s)) dirs [] s
theorem urlIndex_iff {w s y} : UrlIndex w s y ↔ y = urlIndex w s := by
  unfold urlIndex; simp only [bind_run]
  exact told_iff_ fun _ _ => ofMod_iff fun _ => isTexts_iff fun _ => told_iff_ fun _ _ => told_iff_ fun _ _ => ofMod_iff fun _ => isList_iff fun _ => tellAll_iff (fun _ _ => Iff.rfl) _ _ _
/-- The lines of what was found: a link, and the description behind it -/
def rowsOf : List V → List T → M (List T)
  | [], a => return a
  | x :: l, a => if x = .none then rowsOf l a else do
    let (n, d) ← pair x
    let n ← text n
    let d ← textOr d concatX
    rowsOf l (a ++ [(cs "<a href=\"" ++ (n ++ (cs ".html\">" ++ (n ++ cs "</a>")))) ++ d])
def RowsOf (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], a, s => K a s
  | x :: l, a, s => (x = .none → RowsOf y K l a s) ∧ (¬x = .none → IsPair x s y fun n d => IsText n s y fun n => TextOr d concatX s y fun d => RowsOf y K l (a ++ [(cs "<a href=\"" ++ (n ++ (cs ".html\">" ++ (n ++ cs "</a>")))) ++ d]) s)
theorem rowsOf_iff {w} {y : R V} {K} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, RowsOf y K l a s ↔ y = Then (rowsOf l a w s) k
  | [], a, s => h a s
  | x :: l, a, s => by
    unfold RowsOf rowsOf; simp only [ite_run, bind_run, then_ite, then_then]
    exact if_iff (rowsOf_iff h l _ _) (isPair_iff (k := fun p s => Then (text p.1 w s) fun n s => Then (textOr p.2 concatX w s) fun d s => Then (rowsOf l _ w s) k) fun _ _ => isText_iff fun _ => textOr_iff fun _ => rowsOf_iff h l _ _)
/-- What the scanner finds: pairs of name and description, None for an error -/
def findAll (key : V) : M V := do
  let _ ← call "warnings.filterwarnings" [st "ignore"]
  let f ← readP (← call "ModuleScanner") "run"
  let (l, last) ← pair (← call "call" [f, .meth (cs "callback"), key] [(cs "onerror", .meth (cs "onerror"))])
  let l ← gather (foundStep fun t d => return V.list [.str t, d]) (← listM l) []
  if last = .none then return V.list l else raiseV last
def FindAll (key : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.filterwarnings" [.str (cs "ignore")] s) y fun _ s => On (w.ask "ModuleScanner" [] s) y fun m s => ReadP m "run" w s y fun f s =>
  On (w.ask "call" [f, .meth (cs "callback"), key] s [(cs "onerror", .meth (cs "onerror"))]) y fun p s => IsPair p s y fun l last => IsList l s y fun l => Gather (FoundStep fun t d s z => z = (.ok (V.list [.str t, d]), s)) y
    (fun l s => (last = .none → y = (.ok (V.list l), s)) ∧ (¬last = .none → Raised last s y)) l [] s
theorem findAll_iff {k w s y} : FindAll k w s y ↔ y = findAll k w s := by
  unfold findAll; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => gather_iff (f := foundStep fun t d => return V.list [.str t, d]) (fun x _ _ => foundStep_iff (x := x) fun _ _ _ => Iff.rfl) (fun _ _ => if_iff Iff.rfl raised_v) _ _ _
def urlSearch (key : T) : M V := do
  let found ← withM (← call "warnings.catch_warnings") fun _ => findAll (.str key)
  let h ← told "html.heading" [strong (cs "Search Results")]
  let l ← rowsOf (← listM found) []
  let b ← told "html.bigsection" [.str (cs "key = " ++ key), st "index", .str (joinS (cs "<br>") l)]
  return V.list [st "Search Results", .str (h ++ b)]
def UrlSearch (key : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.catch_warnings" [] s) y fun c s => Step (Within c (fun _ s z => FindAll (.str key) w s z) w s) y fun found s =>
  Told "html.heading" [strong (cs "Search Results")] w s y fun h s => IsList found s y fun l => RowsOf y (fun l s => Told "html.bigsection" [.str (cs "key = " ++ key), .str (cs "index"), .str (joinS (cs "<br>") l)] w s y fun b s =>
    y = (.ok (V.list [.str (cs "Search Results"), .str (h ++ b)]), s)) l [] s
theorem urlSearch_iff {k w s y} : UrlSearch k w s y ↔ y = urlSearch k w s := by
  unfold urlSearch; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => step_iff (fun _ => within_iff fun _ _ _ => findAll_iff) fun _ _ => told_iff_ fun _ _ => isList_iff fun _ => rowsOf_iff (fun _ _ => told_iff_ fun _ _ => Iff.rfl) _ _ _
def helperTable (n : String) : M Names := do Pdb.Out.namesM (← getA (cs ("Helper." ++ n)) "Helper")
/-- The table n of the class Helper -/
def HelperTable (n : String) (s : S) (y : R V) (K : Names → Prop) : Prop := Get s ("Helper." ++ n) "Helper" y fun v => IsTable v s y K
theorem helperTable_iff {n s w} {y : R V} {K} {k : Names → S → R V} (h : ∀ l, K l ↔ y = k l s) : HelperTable n s y K ↔ y = Then (helperTable n w s) k := by
  unfold helperTable; simp only [bind_run, then_then]; exact get_iff fun _ => isTable_iff h
def urlNames (title n : String) : M V := do
  let h ← told "html.heading" [strong (cs "INDEX")]
  let l ← helperTable n
  let c ← columnsM topicRef (Op.sortT (l.map (·.1)))
  let b ← told "html.bigsection" [st title, st "index", .str c]
  return V.list [st title, .str (h ++ b)]
/-- The names of a table in order, in columns, each a link to its topic -/
def UrlNames (title n : String) (w : World) (s : S) (y : R V) : Prop := Told "html.heading" [strong (cs "INDEX")] w s y fun h s => HelperTable n s y fun l => ∀ r, Ordered (l.map (·.1)) r →
  Columns topicRef r w s y fun c s => Told "html.bigsection" [st title, .str (cs "index"), .str c] w s y fun b s => y = (.ok (V.list [st title, .str (h ++ b)]), s)
theorem urlNames_iff {t n w s y} : UrlNames t n w s y ↔ y = urlNames t n w s := by
  unfold urlNames UrlNames; simp only [bind_run, the_iff fun _ => ordered_iff]
  exact told_iff_ fun _ _ => helperTable_iff fun _ => told_iff_ fun _ _ => told_iff_ fun _ _ => Iff.rfl

/-! ### html_topicpage, html_getobj, html_error (:2587-2628) -/
def noPart (v : V) : X := typeX (cs "sequence item 2: expected str instance, " ++ ((if v = .none then cs "NoneType" else typeName v) ++ cs " found"))
def moreTopics (xrefs : V) : M T := if xrefs.truth = true then do
    let t ← asText xrefs "split"
    let c ← columnsM topicRef (Op.sortT (wordsOf (t.length + 1) t))
    told "html.section" [st "Related help topics: ", st "index", .str c]
  else textOr xrefs noPart
/-- The words of the other topics in order, in columns and in a section; nothing for the empty text -/
def MoreTopics (xrefs : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (xrefs.truth = true → AsText xrefs "split" s y fun t => ∀ l, Words l t → ∀ r, Ordered l r → Columns topicRef r w s y fun c s =>
    Told "html.section" [.str (cs "Related help topics: "), .str (cs "index"), .str c] w s y K) ∧ (¬xrefs.truth = true → TextOr xrefs noPart s y fun t => K t s)
theorem moreTopics_iff {x w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : MoreTopics x w s y K ↔ y = Then (moreTopics x w s) k := by
  unfold MoreTopics moreTopics; simp only [the_iff (words_iff _ _ (Nat.lt_succ_self _)), the_iff fun _ => ordered_iff, ite_run, bind_run, then_ite, then_then]
  exact if_iff (asText_iff fun _ => told_iff_ fun _ _ => told_iff_ h) (textOr_iff fun _ => h _ _)
def urlTopic (topic : T) : M V := do
  let buf ← call "io.StringIO"
  let helper ← call "Helper" [buf, buf]
  let (contents, xrefs) ← pair (← call "call" [← readP helper "_gettopic", .str topic])
  let k ← Pdb.Out.namesM (← readP helper "keywords")
  let title := if (k.lookup topic).isSome = true then cs "KEYWORD" else cs "TOPIC"
  let h ← told "html.heading" [strong title]
  let c ← told "html.markup" [contents]
  let b ← told "html.bigsection" [.str topic, st "index", .str (cs "<pre>" ++ (c ++ cs "</pre>"))]
  let x ← moreTopics xrefs
  return V.list [.str (title ++ (32 :: topic)), .str (h ++ (b ++ x))]
def UrlTopic (topic : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "io.StringIO" [] s) y fun buf s => On (w.ask "Helper" [buf, buf] s) y fun h s => ReadP h "_gettopic" w s y fun f s => On (w.ask "call" [f, .str topic] s) y fun p s =>
  IsPair p s y fun contents xrefs => ReadP h "keywords" w s y fun k s => IsTable k s y fun k => ∀ title, ((k.lookup topic).isSome = true → title = cs "KEYWORD") → (¬(k.lookup topic).isSome = true → title = cs "TOPIC") →
    Told "html.heading" [strong title] w s y fun h s => Told "html.markup" [contents] w s y fun c s => Told "html.bigsection" [.str topic, .str (cs "index"), .str (cs "<pre>" ++ (c ++ cs "</pre>"))] w s y fun b s => MoreTopics xrefs w s y fun x s =>
      y = (.ok (V.list [.str (title ++ (cs " " ++ topic)), .str (h ++ (b ++ x))]), s)
theorem chooseT {P : T → Prop} {c : Prop} [Decidable c] {a b : T} : (∀ x, (c → x = a) → (¬c → x = b) → P x) ↔ P (if c then a else b) := by by_cases h : c <;> simp [h]
theorem urlTopic_iff {t w s y} : UrlTopic t w s y ↔ y = urlTopic t w s := by
  unfold urlTopic UrlTopic; simp only [bind_run, ask_run, chooseT]
  exact on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => readP_iff fun _ _ => isTable_iff fun _ => told_iff_ fun _ _ => told_iff_ fun _ _ => told_iff_ fun _ _ => moreTopics_iff fun _ _ => Iff.rfl
def noObject : X := valueX (cs "could not find object")
def urlObject (url : T) : M V := do
  let o ← call "locate" [.str url] [(cs "forceload", .int 1)]
  if o = .none ∧ url ≠ cs "None" then raise noObject else
  let t ← call "describe" [o]
  return V.list [t, ← call "html.document" [o, .str url]]
def UrlObject (url : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "locate" [.str url] s [(cs "forceload", .int 1)]) y fun o s => (o = .none ∧ url ≠ cs "None" → y = (.error (builtinX "ValueError" [] (cs "could not find object")), s)) ∧
  (¬(o = .none ∧ url ≠ cs "None") → On (w.ask "describe" [o] s) y fun t s => On (w.ask "html.document" [o, .str url] s) y fun c s => y = (.ok (V.list [t, c]), s))
theorem urlObject_iff {u w s y} : UrlObject u w s y ↔ y = urlObject u w s := by
  unfold urlObject; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def urlError (url : T) (e : X) : M V := do
  let h ← told "html.heading" [strong (cs "Error")]
  let lines ← textsM (← call "format_exception_only" [.meth (cs "type"), excObj e])
  let l ← genTexts (tellAll "html.escape" [] (lines.map .str) [])
  let b ← told "html.bigsection" [.str url, st "error", .str (joinS (cs "<br>") l)]
  return V.list [.str (cs "Error - " ++ url), .str (h ++ b)]
/-- The lines of the exception, each escaped, below the request; a StopIteration of escape is a RuntimeError, as it comes from a generator. -/
def UrlError (url : T) (e : X) (w : World) (s : S) (y : R V) : Prop := Told "html.heading" [strong (cs "Error")] w s y fun h s => On (w.ask "format_exception_only" [.meth (cs "type"), excObj e] s) y fun v s => IsTexts v s y fun lines =>
  GenTexts (fun x K => TellAll "html.escape" [] w x K (lines.map .str) [] s) y fun l s => Told "html.bigsection" [.str url, .str (cs "error"), .str (joinS (cs "<br>") l)] w s y fun b s => y = (.ok (V.list [.str (cs "Error - " ++ url), .str (h ++ b)]), s)
theorem urlError_iff {u e w s y} : UrlError u e w s y ↔ y = urlError u e w s := by
  unfold urlError; simp only [bind_run, ask_run]
  exact told_iff_ fun _ _ => on_iff fun _ _ => isTexts_iff fun _ => genTexts_iff (fun _ _ _ h => tellAll_iff h _ _ _) fun _ _ => told_iff_ fun _ _ => Iff.rfl

/-! ### page, html_navbar (:2453-2501) -/
def navText (v p : T) : T := cs "\n            <div style='float:left'>\n                Python " ++ (v ++ (cs "<br>" ++ (p ++ cs "\n            </div>\n            <div style='float:right'>\n                <div style='text-align:center'>\n                  <a href=\"index.html\">Module Index</a>\n                  : <a href=\"topics.html\">Topics</a>\n                  : <a href=\"keywords.html\">Keywords</a>\n                </div>\n                <div>\n                    <form action=\"get\" style='display:inline;'>\n                      <input type=text name=key size=15>\n                      <input type=submit value=\"Get\">\n                    </form>&nbsp;\n                    <form action=\"search\" style='display:inline;'>\n                      <input type=text name=key size=15>\n                      <input type=submit value=\"Search\">\n                    </form>\n                </div>\n            </div>\n            ")))
def urlPage (title contents : V) : M V := do
  let t ← strM title
  let a ← strM (← call "platform.python_version")
  let b ← strM (← nth (← listM (← call "platform.python_build")) 0 "tuple")
  let c ← strM (← call "platform.python_compiler")
  let v ← told "html.escape" [.str (a ++ (cs " [" ++ (b ++ (cs ", " ++ (c ++ cs "]")))))]
  let p ← told "html.escape" [← call "platform.platform" [] [(cs "terse", .bool true)]]
  let c ← strM contents
  return .str (cs "<!DOCTYPE>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Pydoc: " ++ (t ++ (cs "</title>\n<link rel=\"stylesheet\" type=\"text/css\" href=\"pydoc_data/_pydoc.css\"></head><body>" ++ (navText v p ++ (cs "<div style=\"clear:both;padding-top:.5em;\">" ++ (c ++ cs "</div>\n</body></html>"))))))
/-- Each value is a text as soon as it is there: the compiler makes such a % of a constant text and a tuple into its parts. The version of Python and the platform, both escaped, stand in the bar above the contents. -/
def UrlPage (title contents : V) (w : World) (s : S) (y : R V) : Prop := Str title w s y fun t s => On (w.ask "platform.python_version" [] s) y fun a s => Str a w s y fun a s =>
  On (w.ask "platform.python_build" [] s) y fun b s => IsList b s y fun b => Nth b 0 "tuple" s y fun b => Str b w s y fun b s => On (w.ask "platform.python_compiler" [] s) y fun c s => Str c w s y fun c s => Told "html.escape" [.str (a ++ (cs " [" ++ (b ++ (cs ", " ++ (c ++ cs "]")))))] w s y fun v s =>
  On (w.ask "platform.platform" [] s [(cs "terse", .bool true)]) y fun p s => Told "html.escape" [p] w s y fun p s => Str contents w s y fun c s =>
  y = (.ok (.str (cs "<!DOCTYPE>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Pydoc: " ++ (t ++ (cs "</title>\n<link rel=\"stylesheet\" type=\"text/css\" href=\"pydoc_data/_pydoc.css\"></head><body>" ++ (navText v p ++ (cs "<div style=\"clear:both;padding-top:.5em;\">" ++ (c ++ cs "</div>\n</body></html>"))))))), s)
theorem urlPage_iff {t c w s y} : UrlPage t c w s y ↔ y = urlPage t c w s := by
  unfold urlPage; simp only [bind_run, ask_run]
  exact str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => nth_iff fun _ => str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => told_iff_ fun _ _ => on_iff fun _ _ => told_iff_ fun _ _ => str_iff fun _ _ => Iff.rfl

/-! ### get_html_page and the handler (:2630-2675) -/
/-- r is t without e at its end. -/
def Cut (e t r : T) : Prop := (∀ a, t = a ++ e → r = a) ∧ ((¬∃ a, t = a ++ e) → r = t)
def cut (e t : T) : T := if e <:+ t then t.take (t.length - e.length) else t
theorem cut_iff {e t r} : Cut e t r ↔ r = cut e t := by
  unfold Cut cut
  by_cases h : ∃ a, t = a ++ e
  · obtain ⟨a, rfl⟩ := h
    rw [if_pos ⟨a, rfl⟩]; simp only [List.length_append, Nat.add_sub_cancel, List.take_left']
    exact ⟨fun k => k.1 a rfl, fun k => ⟨fun b q => by rw [← List.append_cancel_right q]; exact k, fun n => absurd ⟨a, rfl⟩ n⟩⟩
  · rw [if_neg fun ⟨a, q⟩ => h ⟨a, q.symm⟩]; exact ⟨fun k => k.2 h, fun k => ⟨fun a q => absurd ⟨a, q⟩ h, fun _ => k⟩⟩
/-- op and rest are what stands before and behind the first =. -/
def AtSign (t op rest : T) : Prop := ¬61 ∈ op ∧ t = op ++ 61 :: rest
theorem atSign_iff {t op rest} (h : 61 ∈ t) : AtSign t op rest ↔ op = t.takeWhile (· ≠ 61) ∧ rest = (t.dropWhile (· ≠ 61)).tail := by
  have go : ∀ {op rest : T}, ¬61 ∈ op → (op ++ 61 :: rest).takeWhile (· ≠ 61) = op ∧ ((op ++ 61 :: rest).dropWhile (· ≠ 61)).tail = rest := fun {op rest} n => by
    induction op with
    | nil => simp
    | cons a l ih =>
      have a1 : a ≠ 61 := fun q => n (by rw [q]; exact List.mem_cons_self ..)
      have := ih fun q => n (List.mem_cons_of_mem _ q)
      simp only [ne_eq, decide_not] at this
      simp [a1, this]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨(go n).1.symm, (go n).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q => by simpa using Pdb.mem_takeWhile q, ?_⟩
    have e := (List.takeWhile_append_dropWhile (p := (· ≠ 61)) (l := t)).symm
    cases d : t.dropWhile (· ≠ 61) with
    | nil => rw [d, List.append_nil] at e; rw [e] at h; exact absurd (Pdb.mem_takeWhile h) (by simp)
    | cons c r =>
      have : c = 61 := by have := List.head?_dropWhile_not (p := (· ≠ 61)) (l := t); rw [d] at this; simpa using this
      rw [d, this] at e; exact e
def badUrl : X := valueX (cs "bad pydoc url")
def urlKey (op key : T) : M V :=
  if op = cs "search?key" then urlSearch key else
  if op = cs "topic?key" then tryX (urlTopic key) ["ValueError"] fun _ => urlObject key else
  if op = cs "get?key" then (if key = [] ∨ key = cs "index" then urlIndex else tryX (urlObject key) ["ValueError"] fun _ => urlTopic key) else
  raise badUrl
def urlBody (url : T) : M V :=
  if url = [] ∨ url = cs "index" then urlIndex else
  if url = cs "topics" then urlNames "Topics" "topics" else
  if url = cs "keywords" then urlNames "Keywords" "keywords" else
  if 61 ∈ url then urlKey (url.takeWhile (· ≠ 61)) (url.dropWhile (· ≠ 61)).tail else urlObject url
/-- P, and Q when it is a ValueError -/
def Instead (P Q : S → R V → Prop) (s : S) (y : R V) : Prop := Tried (P s) ["ValueError"] y (fun _ s => Q s y) fun v s => y = (.ok v, s)
theorem instead_iff {P Q : S → R V → Prop} {f g : M V} {w s y} (h1 : ∀ s y, P s y ↔ y = f w s) (h2 : ∀ s y, Q s y ↔ y = g w s) : Instead P Q s y ↔ y = tryX f ["ValueError"] (fun _ => g) w s := by
  rw [try_else]; exact tried_iff (fun _ => h1 _ _) (fun _ _ => h2 _ _) fun _ _ => Iff.rfl
def UrlKey (op key : T) (w : World) (s : S) (y : R V) : Prop := (op = cs "search?key" → UrlSearch key w s y) ∧ (¬op = cs "search?key" → (op = cs "topic?key" → Instead (UrlTopic key w) (UrlObject key w) s y) ∧ (¬op = cs "topic?key" →
  (op = cs "get?key" → (key = [] ∨ key = cs "index" → UrlIndex w s y) ∧ (¬(key = [] ∨ key = cs "index") → Instead (UrlObject key w) (UrlTopic key w) s y)) ∧ (¬op = cs "get?key" → y = (.error (builtinX "ValueError" [] (cs "bad pydoc url")), s))))
/-- The page of a request without .html: the index; the topics; the keywords; behind a =, a search, a topic or else an object, an object or else a topic; and an object by its name -/
def UrlBody (url : T) (w : World) (s : S) (y : R V) : Prop := (url = [] ∨ url = cs "index" → UrlIndex w s y) ∧ (¬(url = [] ∨ url = cs "index") → (url = cs "topics" → UrlNames "Topics" "topics" w s y) ∧ (¬url = cs "topics" →
  (url = cs "keywords" → UrlNames "Keywords" "keywords" w s y) ∧ (¬url = cs "keywords" → (61 ∈ url → ∀ op key, AtSign url op key → UrlKey op key w s y) ∧ (¬61 ∈ url → UrlObject url w s y))))
theorem urlBody_iff {u w s y} : UrlBody u w s y ↔ y = urlBody u w s := by
  have k : 61 ∈ u → ((∀ op key, AtSign u op key → UrlKey op key w s y) ↔ y = urlKey (u.takeWhile (· ≠ 61)) (u.dropWhile (· ≠ 61)).tail w s) := fun h => by
    have e : ∀ op key, UrlKey op key w s y ↔ y = urlKey op key w s := fun op key => by
      unfold urlKey UrlKey; simp only [ite_run]
      exact if_iff urlSearch_iff (if_iff (instead_iff (fun _ _ => urlTopic_iff) fun _ _ => urlObject_iff) (if_iff (if_iff urlIndex_iff (instead_iff (fun _ _ => urlObject_iff) fun _ _ => urlTopic_iff)) Iff.rfl))
    constructor
    · intro q; exact (e _ _).1 (q _ _ ((atSign_iff h).2 ⟨rfl, rfl⟩))
    · intro q op key a; obtain ⟨rfl, rfl⟩ := (atSign_iff h).1 a; exact (e _ _).2 q
  unfold urlBody UrlBody; simp only [ite_run]
  exact if_iff urlIndex_iff (if_iff urlNames_iff (if_iff urlNames_iff (if_iff2 k fun _ => urlObject_iff)))
def urlHtml (url : T) : M V := do
  let (t, c) ← pair (← tryX (urlBody (cut (cs ".html") url)) ["Exception"] (urlError url))
  urlPage t c
/-- An Exception gives the page of the error, with the whole request. -/
def UrlHtml (url : T) (w : World) (s : S) (y : R V) : Prop := ∀ u, Cut (cs ".html") url u → Step (fun z => Tried (UrlBody u w s) ["Exception"] z (fun e s => UrlError url e w s z) fun v s => z = (.ok v, s)) y fun p s => IsPair p s y fun t c => UrlPage t c w s y
theorem urlHtml_iff {u w s y} : UrlHtml u w s y ↔ y = urlHtml u w s := by
  unfold urlHtml UrlHtml; simp only [bind_run, the_iff fun _ => cut_iff]
  exact step_iff (fun _ => by rw [try_else]; exact tried_iff (fun _ => urlBody_iff) (fun _ _ => urlError_iff) fun _ _ => Iff.rfl) fun _ _ => isPair_iff fun _ _ => urlPage_iff
def urlCss (url : T) : M V := do
  let d ← call "os.path.realpath" [← modA "pydoc" "__file__"]
  let d ← call "os.path.dirname" [d]
  let p ← call "os.path.join" [d, .str url]
  withM (← call "open" [p]) fun fp => do return .str (← textsM (← call "call" [← readP fp "readlines"])).flatten
def UrlCss (url : T) (w : World) (s : S) (y : R V) : Prop := OfMod s "pydoc" "__file__" y fun f => On (w.ask "os.path.realpath" [f] s) y fun d s => On (w.ask "os.path.dirname" [d] s) y fun d s => On (w.ask "os.path.join" [d, .str url] s) y fun p s =>
  On (w.ask "open" [p] s) y fun f s => Within f (fun fp s z => ReadP fp "readlines" w s z fun m s => On (w.ask "call" [m] s) z fun v s => IsTexts v s z fun l => z = (.ok (.str l.flatten), s)) w s y
theorem urlCss_iff {u w s y} : UrlCss u w s y ↔ y = urlCss u w s := by
  unfold urlCss; simp only [bind_run, ask_run]
  exact ofMod_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => within_iff fun _ _ _ => by simp only [bind_run, ask_run]; exact readP_iff fun _ _ => on_iff fun _ _ => isTexts_iff fun _ => Iff.rfl
def urlHandler (url ct : V) : M V := do
  let u ← asText url "startswith"
  let u := if u.head? = some 47 then u.tail else u
  if ct = st "text/css" then urlCss u else
  if ct = st "text/html" then urlHtml u else
  let c ← reprM ct
  raise (typeX (cs "unknown content type " ++ (c ++ (cs " for url " ++ u))))
def urlHandlerA (url : V) (ct : Option V) : M V := urlHandler url (dflt ct (st "text/html"))
/-- One slash at the beginning is dropped. Style sheets are read, pages made, and any other type is an error. -/
def UrlHandlerAt (url ct : V) (w : World) (s : S) (y : R V) : Prop := AsText url "startswith" s y fun t => ∀ u, (t.head? = some 47 → t = 47 :: u) → (¬t.head? = some 47 → u = t) → (ct = .str (cs "text/css") → UrlCss u w s y) ∧ (¬ct = .str (cs "text/css") →
  (ct = .str (cs "text/html") → UrlHtml u w s y) ∧ (¬ct = .str (cs "text/html") → Repr ct w s y fun c s => y = (.error (builtinX "TypeError" [] (cs "unknown content type " ++ (c ++ (cs " for url " ++ u)))), s)))
theorem urlHandler_iff {u c w s y} : UrlHandlerAt u c w s y ↔ y = urlHandler u c w s := by
  have k : ∀ (t : T) (P : T → Prop), (∀ u, (t.head? = some 47 → t = 47 :: u) → (¬t.head? = some 47 → u = t) → P u) ↔ P (if t.head? = some 47 then t.tail else t) := fun t P => by
    rcases t with _ | ⟨a, t⟩
    · simp
    · by_cases h : a = 47 <;> simp [h]
  unfold urlHandler UrlHandlerAt; simp only [k, bind_run, ite_run]
  exact asText_iff fun _ => if_iff urlCss_iff (if_iff urlHtml_iff (repr_iff fun _ _ => Iff.rfl))
end PyLean.TextLibs.Pdb.Out.Dt.Pd
