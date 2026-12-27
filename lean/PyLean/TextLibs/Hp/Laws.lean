import PyLean.TextLibs.Hp.Chunk
import PyLean.TextLibs.Hp.DeclEnds

/-!
The statements about Lib/_markupbase.py and Lib/html/parser.py that are registered in Entries.lean: of the bodies, for any methods of `self`, and
laws of the whole parser.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-! ### Lib/_markupbase.py -/

/-- `__init__`: RuntimeError for the class itself, else nothing. -/
def BaseInitSteps {U : Type} (exact : Bool) (s : PS U) (R : Res U Unit) : Prop :=
  if exact = true then Err R (.named "RuntimeError" "_markupbase.ParserBase must be subclassed") s else Ret R () s
def BaseInit : Prop := ∀ U : Type, Only (BaseInitSteps (U := U)) baseInit
theorem baseInit_proven : BaseInit := by
  intro U a s R
  unfold BaseInitSteps baseInit
  cases a <;> exact Iff.rfl

/-- `reset()`, the only function that puts the parser at the beginning and changes nothing else, puts it at the position of the empty text. For a
text of which `rawdata` holds a last part, `updatepos(i, j)` takes the position of the text up to `i` to that of the text up to `j`, whatever was
before; `getpos()` tells it. -/
def Positions : Prop := ∀ (U : Type) (s : PS U),
  (∃ s1, baseReset s = (.ok (), s1) ∧ getpos s1 = (.ok (posOf []), s1) ∧ s1 = { s with lineno := (posOf []).1, offset := (posOf []).2 }) ∧
  ∀ (before : T) (i j : Nat), i ≤ j → j ≤ s.rawdata.length → getpos s = (.ok (posOf (before ++ s.rawdata.take i)), s) →
    ∃ s1, updateposB i j s = (.ok (j : Int), s1) ∧ getpos s1 = (.ok (posOf (before ++ s.rawdata.take j)), s1) ∧
      s1 = { s with lineno := (posOf (before ++ s.rawdata.take j)).1, offset := (posOf (before ++ s.rawdata.take j)).2 }

theorem positions_proven : Positions := by
  refine fun U s => ⟨⟨_, rfl, rfl, rfl⟩, fun before i j hij hj hp => ?_⟩
  have e : getpos s = (.ok (s.lineno, s.offset), s) := rfl
  rw [e] at hp
  have h9 : (s.lineno, s.offset) = posOf (before ++ s.rawdata.take i) := by simpa using hp
  suffices h : updateposB i j s = (.ok (j : Int), { s with lineno := (posOf (before ++ s.rawdata.take j)).1, offset := (posOf (before ++ s.rawdata.take j)).2 }) from
    ⟨_, h, rfl, rfl⟩
  have h1 : s.lineno = (posOf (before ++ s.rawdata.take i)).1 := by rw [← h9]
  have h2 : s.offset = (posOf (before ++ s.rawdata.take i)).2 := by rw [← h9]
  have ht : before ++ s.rawdata.take j = (before ++ s.rawdata.take i) ++ (s.rawdata.drop i).take (j - i) := by
    rw [List.append_assoc]; congr 1
    rw [show s.rawdata.take j = s.rawdata.take (i + (j - i)) by congr 1; omega, List.take_add]
  have hp := posOf_append (before ++ s.rawdata.take i) ((s.rawdata.drop i).take (j - i))
  rw [← ht] at hp
  have hl : ((s.rawdata.drop i).take (j - i)).length = j - i := by rw [List.length_take, List.length_drop]; omega
  symm
  refine (updatepos_only ((i : Int), (j : Int)) s _).1 ?_
  unfold UpdateposSteps
  simp only [sl_nat s.rawdata i j hj hij, Ret, Err]
  by_cases h0 : (i : Int) ≥ j
  · have : j = i := by omega
    subst this
    rw [if_pos h0, ← h1, ← h2]
  · rw [if_neg h0]
    by_cases hm : 10 ∈ (s.rawdata.drop i).take (j - i)
    · have hc : ((s.rawdata.drop i).take (j - i)).count 10 ≠ 0 := by have := List.count_pos_iff.2 hm; omega
      rw [if_pos hm] at hp
      have hr : rfind s.rawdata 10 i j = some (j - 1 - tailLen 10 ((s.rawdata.drop i).take (j - i))) := by
        unfold rfind
        rw [sl_nat s.rawdata i j hj hij, rfindGo_eq, if_pos hm, hl, clamp_of (by omega)]
        congr 2; omega
      rw [if_neg hc, hr, hp]
      have := (tailLen_some hm []).2
      simp only [Prod.mk.injEq, true_and, ← h1]
      congr 1; omega
    · have hc : ((s.rawdata.drop i).take (j - i)).count 10 = 0 := List.count_eq_zero.2 hm
      rw [if_neg hm] at hp
      rw [if_pos hc, hp]
      simp only [Prod.mk.injEq, true_and, ← h1, ← h2]
      congr 1; omega

def UpdateposBody : Prop := ∀ U : Type, Only (UpdateposSteps (U := U)) (fun a => updateposB a.1 a.2)
theorem updateposBody_proven : UpdateposBody := fun _ => updatepos_only
def ScanNameBody : Prop := ∀ (U : Type) (S : Meths U), Only (ScanNameSteps S) (fun a => scanNameB S a.1 a.2)
theorem scanNameBody_proven : ScanNameBody := fun _ => scanName_only
def DeclarationBody : Prop := ∀ (U : Type) (S : Meths U) (n : Nat), Only (DeclarationSteps S n) (parseDeclaration S n)
theorem declarationBody_proven : DeclarationBody := fun _ => declaration_only
def MarkedBody : Prop := ∀ (U : Type) (S : Meths U), Only (MarkedSteps S) (fun a => parseMarkedSectionB S a.1 a.2) ∧ Only (CommentSteps S) (fun a => parseCommentB S a.1 a.2)
theorem markedBody_proven : MarkedBody := fun _ S => ⟨marked_only S, comment_only S⟩
def SubsetBody : Prop := ∀ (U : Type) (S : Meths U) (n : Nat), Only (SubsetSteps S n) (fun a => doctypeSubsetB S n a.1 a.2)
theorem subsetBody_proven : SubsetBody := fun _ => subset_only
def SubsetPartsBody : Prop := ∀ (U : Type) (S : Meths U) (n : Nat),
  Only (ElementSteps S) (fun a => doctypeElementB S a.1 a.2) ∧ Only (AttlistSteps S n) (fun a => doctypeAttlistB S n a.1 a.2) ∧
  Only (NotationSteps S n) (fun a => doctypeNotationB S n a.1 a.2) ∧ Only (EntitySteps S n) (fun a => doctypeEntityB S n a.1 a.2)
theorem subsetPartsBody_proven : SubsetPartsBody := fun _ S n => ⟨element_only S, attlist_only S n, notation_only S n, entity_only S n⟩

/-- `parse_declaration(i)`, for `i >= 0`, of a class with the methods of the two modules, `HTMLParser` or a direct subclass of `ParserBase`, and any
handlers: it ends within as many passes as there are characters, by an exception or with `-1` or a position behind `i`. -/
def DeclarationEnds : Prop := ∀ (U : Type) (H : Handlers U), H.Fair → ∀ (i : Int) (s : PS U), 0 ≤ i →
  Post (parseDeclaration (html H) (enough s) i) s (fun k _ => Behind i k) ∧ Post (parseDeclaration (base H) (enough s) i) s (fun k _ => Behind i k)
theorem declarationEnds_proven : DeclarationEnds := fun _ _ hf i s h => ⟨declaration_post hf (whole_html hf) i s h, declaration_post hf (whole_base hf) i s h⟩

/-- `ParserBase.unknown_decl(data)` returns None, for any object, and changes nothing. -/
def BaseUnknownDecl : Prop := ∀ (U A : Type) (x : A) (s : PS U), baseUnknownDeclB x s = (.ok (), s)
theorem baseUnknownDecl_proven : BaseUnknownDecl := fun _ _ _ _ => rfl

/-! ### Lib/html/parser.py -/

/-- Each of the nine empty handlers returns None, for any objects, and changes nothing. -/
def EmptyHandlers : Prop := ∀ (U A B : Type) (x : A) (y : B) (s : PS U),
  handleStarttagB x y s = (.ok (), s) ∧ handleEndtagB x s = (.ok (), s) ∧ handleCharrefB x s = (.ok (), s) ∧ handleEntityrefB x s = (.ok (), s) ∧
  handleDataB x s = (.ok (), s) ∧ handleCommentB x s = (.ok (), s) ∧ handleDeclB x s = (.ok (), s) ∧ handlePiB x s = (.ok (), s) ∧ unknownDeclB x s = (.ok (), s)
theorem emptyHandlers_proven : EmptyHandlers := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- `get_starttag_text()` returns the attribute, None or a text, and changes nothing. -/
def StarttagText : Prop := ∀ (U : Type) (s : PS U), getStarttagText s = (.ok s.starttagText, s)
theorem starttagText_proven : StarttagText := fun _ _ => rfl

def AttrValueBody : Prop := (∀ ref, replaceAttrCharref ref = attrRef ref) ∧
  SubSteps attrCharrefRx attrRef unescapeAttrvalue ∧ ∀ g, SubSteps attrCharrefRx attrRef g → g = unescapeAttrvalue
theorem attrValueBody_proven : AttrValueBody := ⟨replaceAttr_eq, unescapeAttr_only⟩
def InitBody : Prop := ∀ (U : Type), (∀ S : Meths U, Only (InitSteps S) (fun a => initB S a.1 a.2)) ∧ Only (fun (_ : Unit) s R => Ret R () (fresh (U := U) s)) (fun _ => resetB)
theorem initBody_proven : InitBody := fun _ => ⟨init_only, fun _ _ _ => Iff.rfl⟩
def FeedBody : Prop := ∀ (U : Type) (S : Meths U), Only (FeedSteps S) (feedB S) ∧ Only (CloseSteps S) (fun _ => closeB S)
theorem feedBody_proven : FeedBody := fun _ S => ⟨feed_only S, close_only S⟩
def CdataBody : Prop := ∀ (U : Type), Only (SetCdataSteps (U := U)) (fun a => setCdataModeB a.1 a.2) ∧ Only (ClearCdataSteps (U := U)) (fun _ => clearCdataModeB) ∧
  Only (SupportSteps (U := U)) setSupportCdata
theorem cdataBody_proven : CdataBody := fun _ => ⟨setCdata_only, clearCdata_only, support_only⟩
def GoaheadBody : Prop := ∀ (U : Type) (S : Meths U) (n : Nat), Only (GoaheadSteps S n) (goaheadB S n)
theorem goaheadBody_proven : GoaheadBody := fun _ => goahead_only
def ConstructBody : Prop := ∀ (U : Type) (S : Meths U), Only (HtmlDeclSteps S) (parseHtmlDeclarationB S) ∧ Only (HtmlCommentSteps S) (fun a => parseCommentH S a.1 a.2) ∧
  Only (BogusSteps S) (fun a => parseBogusCommentB S a.1 a.2) ∧ Only (PiSteps S) (parsePiB S)
theorem constructBody_proven : ConstructBody := fun _ S => ⟨htmlDecl_only S, htmlComment_only S, bogus_only S, pi_only S⟩
/-- The attributes are those of `AttrRun`, which has one outcome. -/
def StarttagBody : Prop := (∀ (U : Type) (S : Meths U), Only (StarttagSteps S) (parseStarttagB S) ∧ Only (StartendSteps S) (fun a => handleStartendtagB S a.1 a.2)) ∧
  ∀ (raw : T) (endpos : Int) (n : Nat) (k : Int) (a : Attrs), attrLoop raw endpos n k a ≠ .error .modelFuel →
    ∀ r, AttrRun raw endpos k a r ↔ r = attrLoop raw endpos n k a
theorem starttagBody_proven : StarttagBody :=
  ⟨fun _ S => ⟨starttag_only S, startend_only S⟩, fun raw e n k a h _ =>
    ⟨fun h' => attrRun_det h' (attrLoop_run raw e n k a _ rfl h), fun h' => h' ▸ attrLoop_run raw e n k a _ rfl h⟩⟩
def EndtagBody : Prop := ∀ (U : Type) (S : Meths U), Only (EndtagSteps S) (parseEndtagB S)
theorem endtagBody_proven : EndtagBody := fun _ => endtag_only

/-- `check_for_whole_start_tag(i)` is its steps; and in the words of the pattern alone: a result other than `-1` is the end of a way to read
`locatetagend` from `i + 1` on, behind a `>`; an AssertionError says that there is no way to read it. -/
def WholeBody : Prop := ∀ U : Type, Only (WholeSteps (U := U)) checkWholeB ∧ ∀ (i : Int) (s : PS U),
  (∀ k s', checkWholeB i s = (.ok k, s') → k ≠ -1 → at? s.rawdata (k - 1) = some 62 ∧ ∃ e, Reads locatetagendRx (atPos s.rawdata (i + 1)) e ∧ k = e.pos) ∧
  (∀ e s', checkWholeB i s = (.error e, s') → ¬∃ e, Reads locatetagendRx (atPos s.rawdata (i + 1)) e)
theorem wholeBody_proven : WholeBody := by
  refine fun U => ⟨whole_only, fun i s => ?_⟩
  have h := (whole_only (U := U) i s _).2 rfl
  have hl := rmatch_law locatetagendRx s.rawdata (i + 1)
  unfold WholeSteps at h
  cases hm : rmatch locatetagendRx s.rawdata (i + 1) with
  | none =>
    rw [hm] at h hl; simp only [Assert] at h
    refine ⟨fun k s' h' => ?_, fun e s' _ h2 => ?_⟩
    · rw [h] at h'; cases h'
    · have := hl.1.2 h2; cases this
  | some m =>
    rw [hm] at h; simp only [Ret] at h
    obtain ⟨e, he, rfl⟩ := hl.2 m hm
    refine ⟨fun k s' h' hk => ?_, fun x s' h' => ?_⟩
    · split at h
      · rename_i h3; rw [h] at h'; cases h'; exact ⟨h3, e, he, rfl⟩
      · rw [h] at h'; cases h'; exact absurd rfl hk
    · split at h <;> (rw [h] at h'; cases h')

/-- `feed` and `close` of an `HTMLParser` in any state, with any handlers, which can raise, change the parser and call it: they end, if the handlers do. -/
def FeedEnds : Prop := ∀ (U : Type) (H : Handlers U), H.Fair → ∀ s : PS U, (∀ t, Post (feedB (html H) t) s fun _ _ => True) ∧ Post (closeB (html H)) s fun _ _ => True
theorem feedEnds_proven : FeedEnds := fun _ _ hf s => ⟨fun t => feed_post hf t s, close_post hf s⟩

/-- A parser whose handlers record their calls and `getpos()`, whatever state it was in, initialised, fed with the texts and closed: there is a way to
cut the text into pieces so that each piece is the text of the one call that is made for it (`Says`), at the position where it begins; only `</>` and
a tag that is not finished at the end have none (`Pieces`). Or it raises. -/
def Accounted : Prop := ∀ (C : Cfg) (ds : List T) (s : PS Log), s.cdataElements = ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs →
  s.rcdataElements = ["textarea", "title"].map cs →
  Does (record C ds) s (fun _ s' => ∃ segs, Pieces C true segs ∧ ds.flatten = (segs.map (·.text)).flatten ∧ s'.u = s.u ++ calls [] segs) (fun x => feedAll C {} ds = .error x)
theorem accounted_proven : Accounted := fun C ds s h1 h2 => (record_does C ds s h1 h2).mono fun _ _ ⟨segs, a, b, c⟩ => ⟨segs, feedAll_says ds {} segs a, b, c⟩

/-! ### Feeding in pieces -/

/-- The calls of such a parser without their positions, data cut into characters; or the exception. -/
def heard (C : Cfg) (ds : List T) : Py (List (Nat ⊕ Ev)) := match record C ds { u := [] } with
  | (.ok _, s) => .ok (flat (s.u.map (·.2)))
  | (.error e, _) => .error e

theorem calls_snd : ∀ (l : List Seg) (d : T), (calls d l).map (·.2) = l.flatMap (·.evs)
  | [], _ => rfl
  | s :: r, d => by
    have e : ((posOf d, ·) : Ev → (Int × Int) × Ev) = fun x => (posOf d, x) := rfl
    rw [calls, List.map_append, calls_snd r, List.map_map, List.flatMap_cons]
    congr 1
    exact List.map_id _

theorem heard_eq (C : Cfg) (ds : List T) : heard C ds = (feedAll C {} ds).map segEvs := by
  have h := record_does C ds { u := [] } rfl rfl
  unfold Does at h; unfold heard
  rcases hr : record C ds { u := [] } with ⟨e | _, s⟩
  · rw [hr] at h; simp only [] at h ⊢; rw [h]; rfl
  · rw [hr] at h
    obtain ⟨segs, h1, _, h3⟩ := h
    simp only [h1]
    have h3 : s.u = calls [] segs := by simpa using h3
    show _ = Except.ok (segEvs segs)
    rw [h3, calls_snd]; rfl

/-- Two ways to cut a text give the same calls, but for how data is cut, and the same exception. -/
def SameHeard (C : Cfg) (t : T) : Prop := ∀ ds ds' : List T, ds.flatten = t → ds'.flatten = t → heard C ds = heard C ds'

/-- For every setting and every text without `&` and quotes. -/
def PlainPieces : Prop := ∀ (C : Cfg) (t : T), (∀ x ∈ t, x ≠ 38 ∧ x ≠ 39 ∧ x ≠ 34) → SameHeard C t
theorem plainPieces_proven : PlainPieces := fun C t ht ds ds' h h' => by
  rw [heard_eq, heard_eq]; exact feed_pieces ds ds' (h.trans h'.symm) (by rw [h]; exact ht)

/-- For every text without `&`. -/
def QuotePieces : Prop := ∀ (C : Cfg) (t : T), 38 ∉ t → SameHeard C t
theorem quotePieces_refuted : ¬QuotePieces := fun h => by
  have := h {} (cs "<a b= 'x>y'>z") (by decide +kernel) [cs "<a b= 'x>", cs "y'>z"] [cs "<a b= 'x>y'>z"] (by decide +kernel) (by decide +kernel)
  rw [heard_eq, heard_eq] at this
  revert this; decide +kernel
/-- With `convert_charrefs`, for every text without quotes. -/
def ReferencePieces : Prop := ∀ (C : Cfg) (t : T), C.convert = true → 39 ∉ t ∧ 34 ∉ t → SameHeard C t
def zeros : T := cs "&#" ++ List.replicate 40 48
theorem referencePieces_refuted : ¬ReferencePieces := fun h => by
  have := h {} (zeros ++ cs "65;") rfl (by decide +kernel) [zeros, cs "65;"] [zeros ++ cs "65;"] (by decide +kernel) (by decide +kernel)
  rw [heard_eq, heard_eq] at this
  revert this; decide +kernel
/-- Without `convert_charrefs`, for every text without quotes. -/
def EntityPieces : Prop := ∀ (C : Cfg) (t : T), C.convert = false → 39 ∉ t ∧ 34 ∉ t → SameHeard C t
theorem entityPieces_refuted : ¬EntityPieces := fun h => by
  have := h { convert := false } (cs "&amp-->") rfl (by decide +kernel) [cs "&amp--", cs ">"] [cs "&amp-->"] (by decide +kernel) (by decide +kernel)
  rw [heard_eq, heard_eq] at this
  revert this; decide +kernel

/-- What `handle_charref` gets is a number: digits, or an `x` and hexadecimal digits. -/
def numeral (n : T) : Bool := match n with
  | c :: r => (isDig c && r.all isDig) || ((c == 120 || c == 88) && !r.isEmpty && r.all isHexC)
  | [] => false
def CharrefNumbers : Prop := ∀ (C : Cfg) (t : T) (l : List (Nat ⊕ Ev)) (n : T), heard C [t] = .ok l → .inr (.charref n) ∈ l → numeral n = true
theorem charrefNumbers_refuted : ¬CharrefNumbers := fun h => by
  have e : heard { convert := false } [cs "&#12a <b>c</b>"] = .ok [.inr (.charref (cs "12a <b>c</b>"))] := by
    rw [heard_eq]; decide +kernel
  have := h _ _ _ (cs "12a <b>c</b>") e (List.mem_singleton.2 rfl)
  revert this; decide +kernel

/-! The texts that are left, not proved: where the difftest finds no difference. -/

/-- `=` behind white space, a quote or `/`, or before white space, and then a quoted value with a `>` in it. -/
def looseQuoteRx : Rx :=
  let q (c : Nat) : Rx := rx [.set (· == c), .star (.set fun x => x != c && x != 62), ch '>']
  let v : Rx := .alt (q 39) (q 34)
  .alt (rx [.set fun c => quoteCh c || sp c || slash c, ch '=', .star (.set sp), v]) (rx [ch '=', Rx.plus (.set sp), v])
/-- `&#`, perhaps an `x`, and 30 hexadecimal digits. -/
def longRefRx : Rx := rx ([ch '&', ch '#', Rx.opt (.set fun c => c == 120 || c == 88)] ++ List.replicate 30 (.set isHexC))
/-- `&`, a name and `-` or `.`. -/
def dottedRx : Rx := rx [ch '&', .set isAlpha, .star (.set fun c => isAlpha c || isDig c), .set fun c => c == 45 || c == 46]
def MostPieces : Prop := ∀ (C : Cfg) (t : T), rsearch looseQuoteRx t 0 = none → (if C.convert = true then rsearch longRefRx t 0 else rsearch dottedRx t 0) = none → SameHeard C t

end PyLean.TextLibs.Hp
