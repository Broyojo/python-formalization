import PyLean.PyGrammar.Unparse.Vis.Expr

/-! The small methods of `Unparser`, Lib/_ast_unparse.py:38-184, each with the whole effect of a call on the state. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

/-- The members of `_Precedence` are 1 (`NAMED_EXPR`) to 18 (`ATOM`): the next one is one more, and `ATOM` stays. -/
def NextExact : Prop := ∀ p, 1 ≤ p → p ≤ pAtom → next p = if p = pAtom then pAtom else p + 1
theorem nextExact_proven : NextExact := by
  intro p _ h
  rw [next_eq]; unfold pNext
  by_cases e : p = pAtom
  · subst e; rfl
  · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- Whatever attributes there were, the six are new: a new empty list, two empty dicts, 0, False and False. -/
def InitExact : Prop := ∀ (σ O : Type) (s : US σ O),
  init s = (.ok (), { bufs := s.bufs ++ [[]], cur := s.bufs.length, prec := [], ign := [], indent := 0, star := false, inter := false, ext := s.ext })
theorem initExact_proven : InitExact := fun _ _ _ => rfl

/-- The parts are added in order after those of `self._source`; no other list and no other attribute changes. -/
def WriteExact : Prop := ∀ (σ O : Type) (xs : List O) (s : US σ O), s.cur < s.bufs.length →
  ∃ s', write xs s = (.ok (), s') ∧ s'.source = s.source ++ xs ∧ (∀ i, i ≠ s.cur → s'.bufs[i]? = s.bufs[i]?) ∧
    s' = { s with bufs := s'.bufs } ∧ s'.bufs.length = s.bufs.length
theorem writeExact_proven : WriteExact := by
  intro σ O xs s h
  refine ⟨s.put xs, rfl, ?_, ?_, rfl, by simp [US.put]⟩
  · simp [US.source, US.put, List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem h]
  · intro i hi
    simp [US.put, List.getElem?_modify, Ne.symm hi]

/-- One part, a newline or `"; "`, if the source has any part (an empty one too), and else nothing. -/
def MaybeExact : Prop := ∀ (σ O : Type) (W : World σ O) (s : US σ O),
  maybeNewline W s = (.ok (), if s.source = [] then s else s.put [W.str (cs "\n")]) ∧
  maybeSemicolon W s = (.ok (), if s.source = [] then s else s.put [W.str (cs "; ")])
theorem maybeExact_proven : MaybeExact := by
  intro σ O W s
  constructor <;> cases h : s.source <;> simp [maybeNewline, maybeSemicolon, getS, bind, JM.bind, h, wr, wrP, write, modS, pure, JM.pure]

/-- With `sep t` for no part or the part `t`, by whether the source is empty: in the interactive mode at indentation 0, unless
`allow_semicolon=False`, `sep "; "` and the text; else `sep "\n"` and one part, four spaces a level and then the text. -/
def FillExact : Prop := ∀ (σ O : Type) (W : World σ O) (text : PStr) (semi : Bool) (s : US σ O),
  let sep (x : String) : List O := if s.source = [] then [] else [W.str (cs x)]
  fillP W text semi s = (.ok (), if s.inter = true ∧ s.indent = 0 ∧ semi = true then s.put (sep "; " ++ [W.str text])
    else s.put (sep "\n" ++ [W.str (List.replicate (4 * s.indent.toNat) 32 ++ text)]))
theorem fillExact_proven : FillExact := by
  intro σ O W text semi s
  have := (then_fillP W text semi s (fillP W text semi s) (fun _ s' => Done (fillP W text semi s) s')).1 ((then_last _ _).2 rfl)
  exact this

/-- `with self.buffered() as b: body`: the body writes to a new list, which `b` is, and then `_source` is the old list again; an
exception of the body goes out, and `_source` stays the new list. -/
def BufferedExact : Prop := ∀ (σ O : Type) (body : M σ O Unit) (s : US σ O),
  buffered body s = match body { s with bufs := s.bufs ++ [[]], cur := s.bufs.length } with
    | (.ok _, s') => (.ok (s'.bufs.getD s.bufs.length []), { s' with cur := s.cur })
    | (.error e, s') => (.error e, s')
theorem run_of {σ O α β : Type} {m : M σ O α} {f : α → US σ O → Out (US σ O) O β} {R : Out (US σ O) O β} {s : US σ O}
    (h : Then (m s) R (fun a s' => R = f a s')) {R' : Out (US σ O) O β} (h1 : ∀ a s', m s = (.ok a, s') → R' = f a s')
    (h2 : ∀ e s', m s = (.error e, s') → R' = (.error e, s')) : R = R' := by
  rcases hm : m s with ⟨e | a, s1⟩ <;> rw [hm] at h
  · exact ((then_error ..).1 h).trans (h2 _ _ hm).symm
  · exact ((then_ok ..).1 h).trans (h1 _ _ hm).symm
theorem bufferedExact_proven : BufferedExact := by
  intro σ O body s
  have h : Then (body s.newBuf) (buffered body s) _ := (then_buffered body s (buffered body s) fun a s' => buffered body s = (.ok a, s')).1 ((then_last _ _).2 rfl)
  refine run_of (f := (fun _ s' => (.ok (s'.bufs.getD s.bufs.length []), { s' with cur := s.cur }))) h (fun a s' e => ?_) fun e s' h => ?_
  · simp only [US.newBuf, US.opened, US.txt] at e ⊢; simp only [e]
  · simp only [US.newBuf, US.opened, US.txt] at h ⊢; simp only [h]

/-- `with self.block(extra=extra): body`: `:`, `extra` as a part of its own if it is not `None` or empty, and the body one level
deeper. The level goes back only if the body does not raise. -/
def BlockExact : Prop := ∀ (σ O : Type) (W : World σ O) (extra : Option PStr) (body : M σ O Unit) (s : US σ O),
  block W extra body s =
    let s1 := if extra.getD [] = [] then s.put [W.str (cs ":")] else (s.put [W.str (cs ":")]).put [W.str (extra.getD [])]
    match body { s1 with indent := s1.indent + 1 } with
    | (.ok _, s') => (.ok (), { s' with indent := s'.indent - 1 })
    | (.error e, s') => (.error e, s')
theorem blockExact_proven : BlockExact := by
  intro σ O W extra body s
  have h : Then (body (s.opened W extra)) (block W extra body s) _ := (then_block W extra body s (block W extra body s) fun _ s' => block W extra body s = (.ok (), s')).1 ((then_last _ _).2 rfl)
  refine run_of (f := (fun _ s' => (.ok (), { s' with indent := s'.indent - 1 }))) h (fun a s' e => ?_) fun e s' h => ?_
  · simp only [US.newBuf, US.opened, US.txt] at e ⊢; simp only [e]
  · simp only [US.newBuf, US.opened, US.txt] at h ⊢; simp only [h]

/-- `with self.delimit(start, end): body`, and `delimit_if` that is the body alone if the condition is false. The end is written
only if the body does not raise. -/
def DelimitExact : Prop := ∀ (σ O : Type) (W : World σ O) (a b : String) (body : M σ O Unit) (s : US σ O),
  delimit W a b body s = (match body (s.put [W.str (cs a)]) with
    | (.ok _, s') => (.ok (), s'.put [W.str (cs b)])
    | (.error e, s') => (.error e, s')) ∧
  delimitIf W a b true body s = delimit W a b body s ∧ delimitIf W a b false body s = body s
theorem delimitExact_proven : DelimitExact := by
  intro σ O W a b body s
  refine ⟨?_, rfl, rfl⟩
  have h : Then (body (s.txt W a)) (delimit W a b body s) _ := (then_delimit W a b body s (delimit W a b body s) fun _ s' => delimit W a b body s = (.ok (), s')).1 ((then_last _ _).2 rfl)
  refine run_of (f := (fun _ s' => (.ok (), s'.put [W.str (cs b)]))) h (fun a s' e => ?_) fun e s' h => ?_
  · simp only [US.newBuf, US.opened, US.txt] at e ⊢; simp only [e]
  · simp only [US.newBuf, US.opened, US.txt] at h ⊢; simp only [h]

/-- `get_precedence(node)`: the dict entry, or `TEST`; an exception of `hash` or `==` goes out. -/
def GetPrecExact : Prop := ∀ (σ O : Type) (W : World σ O) (node : O) (s : US σ O) (R : Out (US σ O) O Nat),
  (Then (W.dget s.prec node s) R fun p s => R = (.ok (match p with | some p => p | none => pTest), s)) ↔ R = getPrecedence W node s
theorem getPrecExact_proven : GetPrecExact := by
  intro σ O W node s R
  rw [show (R = getPrecedence W node s ↔ Then (getPrecedence W node s) R fun a s => R = (.ok a, s)) from (then_last _ _).symm,
    then_getPrecedence]
  exact then_congr fun p s => by cases p <;> rfl

/-- `with self.require_parens(precedence, node): body`: `(` and `)` around it if `get_precedence(node)`, asked once and first, is
above `precedence`; at the same one there are none. -/
def ParensExact : Prop := ∀ (σ O : Type) (W : World σ O) (p : Nat) (node : O) (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O Unit),
  (Then (W.dget s.prec node s) R fun q s =>
    if q.getD pTest > p then Then (body (s.put [W.str (cs "(")])) R fun _ s => R = (.ok (), s.put [W.str (cs ")")])
    else R = body s) ↔ R = requireParens W p node body s
theorem parensExact_proven : ParensExact := by
  intro σ O W p node body s R
  rw [done_iff, then_requireParens]
  refine then_congr fun q s => ?_
  by_cases h : q.getD pTest > p
  · simp only [h, ite_true, US.txtIf, US.txt, Done]
  · simp only [h, ite_false, US.txtIf]; exact (then_last _ _).symm

/-- `set_precedence(p, *nodes)`: the entries are set in turn, and an exception of `hash` or `==` keeps those before it. -/
def SetPrecExact : Prop := ∀ (σ O : Type) (W : World σ O) (p : Nat) (nodes : List O) (s : US σ O) (R : Out (US σ O) O Unit),
  SetPrec W p R (Done R) nodes s ↔ R = setPrecedence W p nodes s
theorem setPrecExact_proven : SetPrecExact := by
  intro σ O W p nodes s R
  rw [done_iff, then_setPrecedence]

/-- `interleave(inter, f, seq)` for any `inter`, any `f` with variables of its closure, and any `seq`. -/
def InterleaveExact : Prop := ∀ (σ O β : Type) (W : World σ O) (inter : M σ O Unit) (f : β → O → M σ O β) (seq : O) (b : β) (s : US σ O)
    (R : Out (US σ O) O Unit),
  Sep W seq s R (fun s k => Then (inter s) R fun _ s => k s) (fun b x s r => r = f b x s) b (Done R) ↔ R = interleave W inter f seq b s
theorem interleaveExact_proven : InterleaveExact := by
  intro σ O β W inter f seq b s R
  rw [done_iff, then_interleave]

/-- `items_view(traverser, items)` for any traverser and any items. -/
def ItemsExact : Prop := ∀ (σ O : Type) (W : World σ O) (f : O → M σ O Unit) (items : O) (s : US σ O) (R : Out (US σ O) O Unit),
  Items W items s R (fun x s r => r = f x s) (Done R) ↔ R = itemsView W f items s
theorem itemsExact_proven : ItemsExact := by
  intro σ O W f items s R
  rw [done_iff, then_itemsView]

theorem visit_is : ExactlyV (fun _ => PStr) visit SVisit := by
  intro σ O W node s R
  rw [show (R = visit W node s ↔ Then (visit W node s) R fun a s => R = (.ok a, s)) from (then_last _ _).symm]
  simp only [visit, SVisit, vis]
  exact then_congr fun _ s => (then_last _ _).symm
theorem unparseValue_is : ExactlyV (fun _ => PStr) unparseValue SUnparseValue := by
  intro σ O W v s R
  have h (r : Out (US σ O) O PStr) : SetPrec W pOr r (fun s => SVisit W v s r) [v] (US.fresh s.ext) ↔
      r = (do
        init
        setPrecedence W (next pTest) [v]
        visit W v : M σ O PStr) (US.blank s.ext) := by
    simp only [init, visit, SVisit, vis, SetPrec]; rfl
  simp only [SUnparseValue, h, exists_eq_left]; rfl
theorem writeInterpolation_is (b : Bool) : Exactly (fun W => writeInterpolation W b) (fun W => SInterpolation W b) :=
  fun _ _ W node s R => interpolation_iff W b node s R
theorem writeFt_is (p : String) : Exactly (fun W => writeFt W p) (fun W => SWriteFt W p) :=
  fun _ _ W v s R => writeFt_iff W p v s R

end PyLean.PyGrammar.Unparse.Vis
