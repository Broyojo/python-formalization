import PyLean.CoreLibs.InspectMod.Block

/-! What the registry names for Files.lean, Comments.lean and Block.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- 400 is a module with the file 450, 401 one without; 402 a class of the module 400, 403 one of `__main__`, which has no file; 404 a function with the code 405 of the file 450; 406 a function with the code 407 of the file 451, `x.pyc`; 408 a code of the file 452, `<s>`; 409 a method of 404; 410 a frame with the code
405, 411 a traceback with the frame 410; 412 is nothing of these; 413 a frame of a module; 414 a code of the file 453, `e.so`; 415 a function that wraps 404. The first line of 402 has the number 1, and that of 403 the number 9. -/
def fattrs : List ((Nat × String) × Nat) := [((400, "__file__"), 450), ((402, "__module__"), 420), ((417, "__module__"), 420), ((403, "__module__"), 421), ((404, "__code__"), 405), ((405, "co_filename"), 450), ((405, "co_firstlineno"), 2), ((406, "__code__"), 407), ((407, "co_filename"), 451), ((408, "co_filename"), 452),
  ((408, "co_firstlineno"), 1), ((409, "__func__"), 404), ((410, "f_code"), 405), ((411, "tb_frame"), 410), ((405, "co_name"), 430), ((413, "f_code"), 416), ((416, "co_name"), 431), ((416, "co_filename"), 450), ((416, "co_firstlineno"), 1), ((414, "co_filename"), 453), ((415, "__wrapped__"), 404), ((415, "__code__"), 408),
  ((400, "__dict__"), 440), ((400, "__loader__"), 441)]
def Fv : F Sm Nat := { V with
  get := fun o n => look 11 [o, nameNum n] (fattrs.lookup (o, n))
  isinst := fun o c => op 10 [o, c.num] (if c = .module then o = 400 ∨ o = 401 else if c = .type then o = 402 ∨ o = 403 ∨ o = 417 else if c = .function then o = 404 ∨ o = 406 ∨ o = 415 else if c = .code then o ∈ [405, 407, 408, 414, 416] else if c = .method then o = 409
    else if c = .frame then o = 410 ∨ o = 413 else if c = .traceback then o = 411 else false)
  modGet := fun m => op 30 [m] (if m = 420 then 400 else 0)
  isMain := fun o => op 31 [o] (o = 421)
  isModule := fun o => op 32 [o] (o = 431)
  typeName := fun o => [o]
  text := fun o => if o = 450 then cs "m.py" else if o = 451 then cs "x.pyc" else if o = 452 then cs "<s>" else if o = 453 then cs "e.so" else []
  root := fun p => p.take 1
  bytecode := [cs ".pyc"]
  source0 := cs ".py"
  extension := [cs ".so"]
  inCache := fun p => op 33 p false
  exist := fun p => op 34 p (p = cs "m.py")
  module := fun o p => op 35 (o :: p) (if p = cs "<s>" ∨ p = cs "n" then 0 else 400)
  normal := fun p => op 36 p (47 :: p)
  check := fun p => op 37 p ()
  getlines := fun p d => op 38 (d.getD 0 :: p) [cs "# c\n", cs "def f():\n", cs "  pass\n"]
  codeLines := fun c => op 39 [c] []
  first := fun o => op 40 [o] (if o = 402 then 1 else 9)
  less := fun o => op 41 [o] ((o : Int) - 1)
  isTK := fun e => match e with | .py "TypeError" _ | .py "KeyError" _ => true | _ => false
  isOT := fun e => match e with | .py "TypeError" _ | .py "OSError" _ => true | _ => false
  block := fun l => op 42 [l.length] (l.take 2)
  space := fun c => decide (c = 32 ∨ 9 ≤ c ∧ c ≤ 13) }

def GetfileE {ω U : Type} [DecidableEq U] (W : F ω U) : Only (GetfileIs W) (getfile W) := only (getfile_iff W)
def SourcefileE {ω U : Type} [DecidableEq U] (W : F ω U) : Only (SourcefileIs W) (getsourcefile W) := only (sourcefile_iff W)
def AbsfileE {ω U : Type} [DecidableEq U] (W : F ω U) : Only (AbsfileIs W) (getabsfile W) := only (absfile_iff W)
def FindE {ω U : Type} [DecidableEq U] (W : F ω U) : Only (FindIs W) (findsource W) := only (find_iff W)
def SourcelinesE {ω U : Type} [DecidableEq U] (W : F ω U) (n : Nat) : Only (SourcelinesIs W n) (getsourcelines W n) := only (sourcelines_iff W n)
def SourceE {ω U : Type} [DecidableEq U] (W : F ω U) (n : Nat) : Only (SourceIs W n) (getsource W n) := only (source_iff W n)

/-- Wrong `getfile`: every class is built in; the function of a method is not looked at; a class of `__main__` is a TypeError; None instead of an error. -/
theorem getfileWrong : ¬ Only (GetfileIs Fv) (fun o => do if ← isA Fv.toI .type o then err "TypeError" ((← Fv.repr o) ++ cs " is a built-in class") else getfile Fv o) ∧
    ¬ Only (GetfileIs Fv) (fun o => do if ← isA Fv.toI .code o then Fv.get o "co_filename" else err "TypeError" (cs "module, class, method, function, traceback, frame, or code object was expected, got " ++ Fv.typeName o)) ∧
    ¬ Only (GetfileIs Fv) (getfile { Fv with isMain := fun o => op 31 [o] false }) ∧ ¬ Only (GetfileIs Fv) (fun o => tryX (getfile Fv o) fun _ => some (pure 0)) :=
  ⟨notOnly (GetfileE Fv) 402 s0 (by decide +kernel), notOnly (GetfileE Fv) 409 s0 (by decide +kernel), notOnly (GetfileE Fv) 403 s0 (by decide +kernel), notOnly (GetfileE Fv) 412 s0 (by decide +kernel)⟩
/-- Wrong `getsourcefile`: the name as `getfile` gives it; an extension passes; a file that does not exist is None in any case; it is never None. -/
theorem sourcefileWrong : ¬ Only (SourcefileIs Fv) (fun o => do pure (some (Fv.text (← getfile Fv o)))) ∧ ¬ Only (SourcefileIs Fv) (getsourcefile { Fv with extension := [] }) ∧
    ¬ Only (SourcefileIs Fv) (fun o => do match sourceName Fv (Fv.text (← getfile Fv o)) with | none => pure none | some p => if ← Fv.inCache p then pure (some p) else if ← Fv.exist p then pure (some p) else pure none) ∧
    ¬ Only (SourcefileIs Fv) (fun o => do pure (some ((← getsourcefile Fv o).getD []))) :=
  ⟨notOnly (SourcefileE Fv) 406 s0 (by decide +kernel), notOnly (SourcefileE Fv) 414 s0 (by decide +kernel), notOnly (SourcefileE Fv) 406 s0 (by decide +kernel), notOnly (SourcefileE Fv) 414 s0 (by decide +kernel)⟩
/-- Wrong `getabsfile`: the given name does not matter; the file is not asked if there is no source file; the name is not made absolute. -/
theorem absfileWrong : ¬ Only (AbsfileIs Fv) (fun i => getabsfile Fv (i.1, none)) ∧ ¬ Only (AbsfileIs Fv) (fun i => do match i.2 with | some p => Fv.normal p | none => Fv.normal ((← getsourcefile Fv i.1).getD [])) ∧
    ¬ Only (AbsfileIs Fv) (getabsfile { Fv with normal := pure }) :=
  ⟨notOnly (AbsfileE Fv) (404, some [1]) s0 (by decide +kernel), notOnly (AbsfileE Fv) (414, none) s0 (by decide +kernel), notOnly (AbsfileE Fv) (404, none) s0 (by decide +kernel)⟩
/-- Wrong `findsource`: the number of the line starts at 1; linecache is not checked; a name like `<s>` is an error. -/
theorem findWrong : ¬ Only (FindIs Fv) (fun o => do let r ← findsource Fv o; pure (r.1, r.2 + 1)) ∧
    ¬ Only (FindIs Fv) (findsource { Fv with check := fun _ => pure () }) ∧ ¬ Only (FindIs Fv) (fun o => do if (cs "<").isPrefixOf (Fv.text (← getfile Fv o)) then err "OSError" (cs "source code not available") else findsource Fv o) :=
  ⟨notOnly (FindE Fv) 404 s0 (by decide +kernel), notOnly (FindE Fv) 404 s0 (by decide +kernel), notOnly (FindE Fv) 408 s0 (by decide +kernel)⟩
/-- The class 402 with a first line behind the end, and 417 without one. Wrong `findsource`: such a line passes; a missing one is a KeyError. -/
def Gv : F Sm Nat := { Fv with first := fun o => if o = 402 then op 40 [o] 9 else err "KeyError" [] }
theorem findWrong2 : ¬ Only (FindIs Gv) (fun o => tryX (findsource Gv o) fun e => match e with | .py "OSError" _ => some (pure ([], 9)) | _ => none) ∧ ¬ Only (FindIs Gv) (findsource { Gv with isTK := fun _ => false }) :=
  ⟨notOnly (FindE Gv) 402 s0 (by decide +kernel), notOnly (FindE Gv) 417 s0 (by decide +kernel)⟩
/-- Wrong `getsourcelines`: a wrapper is not followed; the block for the frame of a module; the number of the line starts at 0; all lines for a function. -/
theorem sourcelinesWrong : ¬ Only (SourcelinesIs Fv 9) (fun o => do let r ← findsource Fv o; pure (← Fv.block (from_ r.1 r.2), r.2 + 1)) ∧ ¬ Only (SourcelinesIs Fv 9) (getsourcelines { Fv with isModule := fun o => op 32 [o] false } 9) ∧
    ¬ Only (SourcelinesIs Fv 9) (fun o => do let r ← getsourcelines Fv 9 o; pure (r.1, r.2 - 1)) ∧ ¬ Only (SourcelinesIs Fv 9) (fun o => do let o ← unwrap Fv.toI 9 (o, none); findsource Fv o) :=
  ⟨notOnly (SourcelinesE Fv 9) 415 s0 (by decide +kernel), notOnly (SourcelinesE Fv 9) 413 s0 (by decide +kernel), notOnly (SourcelinesE Fv 9) 404 s0 (by decide +kernel), notOnly (SourcelinesE Fv 9) 404 s0 (by decide +kernel)⟩
/-- Wrong `getsource`: only the first line; line feeds between the lines; the whole file. -/
theorem sourceWrong : ¬ Only (SourceIs Fv 9) (fun o => do pure ((← getsourcelines Fv 9 o).1.headD [])) ∧ ¬ Only (SourceIs Fv 9) (fun o => do pure (join [10] (← getsourcelines Fv 9 o).1)) ∧ ¬ Only (SourceIs Fv 9) (fun o => do pure (← findsource Fv o).1.flatten) :=
  ⟨notOnly (SourceE Fv 9) 404 s0 (by decide +kernel), notOnly (SourceE Fv 9) 404 s0 (by decide +kernel), notOnly (SourceE Fv 9) 404 s0 (by decide +kernel)⟩
def FilesRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : F ω U), Only (GetfileIs W) (getfile W) ∧ Only (SourcefileIs W) (getsourcefile W) ∧ Only (AbsfileIs W) (getabsfile W)) ∧ (type_of% getfileWrong) ∧ (type_of% sourcefileWrong) ∧ (type_of% absfileWrong)
theorem filesRow_proven : FilesRow := ⟨fun _ _ _ W => ⟨GetfileE W, SourcefileE W, AbsfileE W⟩, getfileWrong, sourcefileWrong, absfileWrong⟩
def FindRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : F ω U), Only (FindIs W) (findsource W)) ∧ (type_of% findWrong) ∧ (type_of% findWrong2)
theorem findRow_proven : FindRow := ⟨fun _ _ _ W => FindE W, findWrong, findWrong2⟩
def SourceRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : F ω U) (n : Nat), Only (SourcelinesIs W n) (getsourcelines W n) ∧ Only (SourceIs W n) (getsource W n)) ∧ (type_of% sourcelinesWrong) ∧ (type_of% sourceWrong)
theorem sourceRow_proven : SourceRow := ⟨fun _ _ _ W n => ⟨SourcelinesE W n, SourceE W n⟩, sourcelinesWrong, sourceWrong⟩

/-! ### Comments -/

def wsp (c : Nat) : Bool := decide (c = 32 ∨ 9 ≤ c ∧ c ≤ 13)
def IsComments (f : Bool → List PStr → Int → Except (Exc Nat) (Option PStr)) : Prop := ∀ m l n r, CommentsIs wsp (m, l, n) r ↔ r = f m l n
/-- Wrong: the line `#!` counts; the indent of the comment does not matter; bare lines stay; only the nearest line; an exception passes. -/
theorem commentsWrong : ¬ IsComments (fun m l n => if m then .ok (some (l.takeWhile sharp).flatten) else commentsOf wsp m l n) ∧
    ¬ IsComments (fun m l n => if m then commentsOf wsp m l n else match (l.take n.toNat).reverse with | a :: _ => .ok (if sharp (lws wsp a) then some (lws wsp a) else none) | [] => .ok none) ∧
    ¬ IsComments (fun m l n => if m then commentsOf wsp m l n else .ok (some ((above wsp 0 (l.take n.toNat).reverse []).flatten))) ∧ ¬ IsComments (fun _ _ _ => .ok none) := by
  have k : ∀ (f : Bool → List PStr → Int → Except (Exc Nat) (Option PStr)) m l n, f m l n ≠ commentsOf wsp m l n → ¬ IsComments f := fun f m l n hn h => hn ((h m l n _).1 ((comments_is wsp (m, l, n) _).2 rfl)).symm
  exact ⟨k _ true [cs "#!x", cs "# a"] 0 (by decide +kernel), k _ false [cs " # a", cs "x"] 1 (by decide +kernel), k _ false [cs "#", cs "# a", cs "x"] 2 (by decide +kernel), k _ false [cs "# a", cs "x"] 1 (by decide +kernel)⟩
theorem getcommentsWrong : ¬ Only (GetcommentsIs Fv) (fun o => do let r ← findsource Fv o; let m ← isA Fv.toI .module o; giveE (commentsOf Fv.space m r.1 r.2)) ∧ ¬ Only (GetcommentsIs Fv) (fun o => do let _ ← getcomments Fv o; pure none) ∧
    ¬ Only (GetcommentsIs Fv) (fun o => tryX (getcomments Fv o) fun _ => some (pure none)) :=
  ⟨notOnly (getcommentsE Fv) 412 s0 (by decide +kernel), notOnly (getcommentsE Fv) 404 s0 (by decide +kernel), notOnly (getcommentsE Fv) 404 { fail := [34] } (by decide +kernel)⟩
def CommentsRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : F ω U), Only (GetcommentsIs W) (getcomments W)) ∧ (∀ (U : Type) (space : Nat → Bool) (i : Bool × List PStr × Int) (r : Except (Exc U) (Option PStr)), CommentsIs space i r ↔ r = commentsOf space i.1 i.2.1 i.2.2) ∧
  (type_of% commentsWrong) ∧ (type_of% getcommentsWrong)
theorem commentsRow_proven : CommentsRow := ⟨fun _ _ _ W => getcommentsE W, fun _ s => comments_is s, commentsWrong, getcommentsWrong⟩

/-! ### Blocks -/

def Eats (f : BF → Tok → BF × Bool) : Prop := ∀ b t r, EatIs b t r ↔ r = f b t
def tk (k : Tk) (s : String) (r : Nat) : Tok := ⟨k, cs s, r, 4, 4⟩
/-- Wrong `tokeneater`: a comment always counts; a decorator starts the block; the first DEDENT ends it; it never ends. -/
theorem eatWrong : ¬ Eats (fun b t => if t.kind = .comment then ({ b with last := t.row }, false) else eat b t) ∧ ¬ Eats (fun b t => if t.text = cs "@" then ({ b with started := true, singleline := true, passline := true }, false) else eat b t) ∧
    ¬ Eats (fun b t => if t.kind = .dedent then ((eat b t).1, true) else eat b t) ∧ ¬ Eats (fun b t => ((eat b t).1, false)) := by
  have k : ∀ (f : BF → Tok → BF × Bool) b t, f b t ≠ eat b t → ¬ Eats f := fun f b t hn h => hn ((h b t _).1 ((eatE b t _).2 rfl)).symm
  exact ⟨k _ {} (tk .comment "#" 3) (by decide), k _ {} (tk .other "@" 3) (by decide), k _ { started := true, indent := 2 } (tk .dedent "" 3) (by decide), k _ { started := true, indent := 1 } (tk .dedent "" 3) (by decide)⟩
/-- Wrong `BlockFinder.__init__`: with the block started; in a line that is passed; with the last line 0. The state is seen in what the next token does and in `last`. -/
def FreshIs (b : BF) : Prop := b.last = 1 ∧ b.body = none ∧ b.indent = 0 ∧ b.singleline = false ∧ b.passline = false ∧ b.started = false ∧ b.indecorator = false
theorem fresh_is (b : BF) : FreshIs b ↔ b = {} := by
  rcases b with ⟨a1, a2, a3, a4, a5, a6, a7⟩
  simp only [FreshIs, BF.mk.injEq]
  constructor
  · rintro ⟨a, b, c, d, e, f, g⟩; exact ⟨c, d, f, e, g, a, b⟩
  · rintro ⟨c, d, f, e, g, a, b⟩; exact ⟨a, b, c, d, e, f, g⟩
theorem freshWrong : (¬ ∀ b, FreshIs b ↔ b = { started := true }) ∧ (¬ ∀ b, FreshIs b ↔ b = { passline := true }) ∧ ¬ ∀ b, FreshIs b ↔ b = { last := 0 } := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd ((h {}).1 ((fresh_is {}).2 rfl)) (by decide)
def Blocks (f : List PStr → List Tok → End → Except PStr (List PStr)) : Prop := ∀ l t e r, BlockIs l t e r ↔ r = f l t e
/-- Wrong `getblock`: all lines; the first line; every exception of the tokens passes; none does. -/
theorem blockWrong : ¬ Blocks (fun l _ _ => .ok l) ∧ ¬ Blocks (fun l _ _ => .ok (l.take 1)) ∧ ¬ Blocks (fun l t e => match e with | .done => getblock l t e | _ => .error []) ∧ ¬ Blocks (fun l t e => match e with | .other _ => getblock l t .done | _ => getblock l t e) := by
  have k : ∀ (f : List PStr → List Tok → End → Except PStr (List PStr)) l t e, f l t e ≠ getblock l t e → ¬ Blocks f := fun f l t e hn h => hn ((h l t e _).1 ((block_is l t e _).2 rfl)).symm
  exact ⟨k _ [cs "a", cs "b"] [tk .other "a" 1, tk .newline "" 1] .done (by decide +kernel), k _ [cs "a", cs "b"] [tk .other "a" 1, tk .newline "" 2] .done (by decide +kernel), k _ [cs "a"] [] .indentation (by decide +kernel), k _ [cs "a"] [] (.other []) (by decide +kernel)⟩
def BlockRow : Prop := Eats eat ∧ (∀ b, FreshIs b ↔ b = {}) ∧ Blocks getblock ∧ (type_of% eatWrong) ∧ (type_of% freshWrong) ∧ (type_of% blockWrong)
theorem blockRow_proven : BlockRow := ⟨eatE, fresh_is, block_is, eatWrong, freshWrong, blockWrong⟩
/-- What `getblock` gives for the tokens of a definition, see `getblock_def`, `getblock_line` and `getblock_other`. -/
def BlockLaw : Prop :=
  (∀ (L : List PStr) (e : End) (fr l f s rest : List Tok) (k n i d : Tok), Front fr → (k.kind = .other ∧ (k.text = cs "def" ∨ k.text = cs "class")) → Plain_ l → n.kind = .newline → Filler f → i.kind = .indent → Body s → d.kind = .dedent →
    getblock L (fr ++ k :: (l ++ n :: f) ++ i :: (s ++ d :: rest)) e = .ok (L.take (lastRow i.ecol s n.row))) ∧
  (∀ (L : List PStr) (e : End) (fr l f rest : List Tok) (k n : Tok), Front fr → (k.kind = .other ∧ (k.text = cs "def" ∨ k.text = cs "class")) → Plain_ l → n.kind = .newline → Filler f →
    ((∃ t r, rest = t :: r ∧ (t.kind = .other ∨ t.kind = .dedent)) ∨ rest = [] ∧ (e = .done ∨ e = .indentation)) → getblock L (fr ++ k :: (l ++ n :: f) ++ rest) e = .ok (L.take n.row)) ∧
  ∀ (L : List PStr) (e : End) (fr l rest : List Tok) (k n : Tok), Front fr → (k.kind = .other ∧ k.text ≠ cs "def" ∧ k.text ≠ cs "class" ∧ k.text ≠ cs "async" ∧ k.text ≠ cs "@") → Plain_ l → n.kind = .newline →
    getblock L (fr ++ k :: (l ++ n :: rest)) e = .ok (L.take n.row)
theorem blockLaw_proven : BlockLaw := ⟨fun L e _ _ _ _ _ _ _ _ _ a b c d f g h i => getblock_def L e a b c d f g h i, fun L e _ _ _ _ _ _ a b c d f g => getblock_line L e a b c d f g, fun L e _ _ _ _ _ a b c d => getblock_other L e a b c d⟩
end PyLean.CoreLibs.InspectMod
