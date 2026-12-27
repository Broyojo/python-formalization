import PyLean.TextLibs.Tb.Init

/-! What `TracebackException.__init__` does, on every path. The statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α : Type} (W : World U O)

/-- What the parts of an f-string give, one after the other: `{o!a}` and `{o!r}` are the texts of `ascii(o)` and `repr(o)`. -/
def TextThen (R : Res U α) (l : List (Piece O)) (s : U) (k : T → U → Prop) : Prop :=
  Every (fun a p s k => match p with
    | .lit t => k (a ++ t) s
    | .obj o => Then (W.text o s) R fun t s => k (a ++ t) s
    | .asc o => Then (W.call "ascii(_)" [o] s) R fun x s => Then (W.text x s) R fun t s => k (a ++ t) s
    | .rep o => Then (W.call "repr(_)" [o] s) R fun x s => Then (W.text x s) R fun t s => k (a ++ t) s) l [] s k
theorem text_iff (R : Res U α) (l : List (Piece O)) (s : U) (k : T → U → Prop) : TextThen W R l s k ↔ Then (fstr W l s) R k := by
  unfold TextThen fstr
  refine every_iff R (fun a p s k => ?_) l [] s k
  unfold piece; cases p <;> steps []
/-- The text goes behind `_str`. -/
def AddThen (R : Res U α) (stk : O) (l : List (Piece O)) (s : U) (k : U → Prop) : Prop :=
  Then (W.attr "_str" stk s) R fun a s => TextThen W R l s fun t s => Then (W.call "_ += _" [a, W.str t] s) R fun x s => Then (W.setattr "_str" stk x s) R fun _ s => k s
theorem add_iff (R : Res U α) (stk : O) (l : List (Piece O)) (s : U) (k : U → Prop) : AddThen W R stk l s k ↔ Then (addStr W stk l s) R fun _ s => k s := by
  unfold AddThen addStr; steps [text_iff]
/-- Is it a class with this base? A false one is not looked at. -/
def SubThen (R : Res U α) (ty : O) (c : String) (s : U) (yes no : U → Prop) : Prop :=
  Then (W.truth ty s) R fun t s => if t = true then Then (W.test s!"issubclass(_, {c})" [ty] s) R fun b s => if b = true then yes s else no s else no s
/-- That, and the exception has the attribute, not None. -/
def SubWith (R : Res U α) (ty e : O) (c a : String) (s : U) (yes no : U → Prop) : Prop :=
  SubThen W R ty c s (fun s => Then (W.call s!"getattr(_, '{a}', None)" [e] s) R fun x s => if W.isNone x = true then no s else yes s) no
theorem sub_iff (R : Res U α) (ty : O) (c : String) (s : U) (yes no : U → Prop) : SubThen W R ty c s yes no ↔ Then (isSub W ty c s) R fun b s => if b = true then yes s else no s := by
  unfold SubThen isSub; steps [Bool.false_eq_true, if_false]
theorem subWith_iff (R : Res U α) (ty e : O) (c a : String) (s : U) (yes no : U → Prop) :
    SubWith W R ty e c a s yes no ↔ Then (isSubWith W ty e c a s) R fun b s => if b = true then yes s else no s := by
  unfold SubWith isSubWith; steps [sub_iff, Bool.false_eq_true, if_false]
  refine then_congr fun t s => ite_iff (then_congr fun x s => ?_) Iff.rfl
  cases W.isNone x <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, if_false, if_true]
/-- A suggestion that is true is added, in one form if it is ASCII and else in the other. -/
def SuggestThen (R : Res U α) (stk e tb wrong : O) (plain other : O → List (Piece O)) (s : U) (k : O → U → Prop) : Prop :=
  Then (W.call "_compute_suggestion_error(_, _, _)" [e, tb, wrong] s) R fun x s => Then (W.truth x s) R fun t s => if t = true then
      Then (W.call "_.isascii()" [x] s) R fun a s => Then (W.truth a s) R fun a s => AddThen W R stk (if a = true then plain x else other x) s (k x)
    else k x s
theorem suggest_iff (R : Res U α) (stk e tb wrong : O) (plain other : O → List (Piece O)) (s : U) (k : O → U → Prop) :
    SuggestThen W R stk e tb wrong plain other s k ↔ Then (initSuggest W stk e tb wrong plain other s) R k := by
  unfold SuggestThen initSuggest suggest; steps [add_iff]
  refine then_congr fun x s => then_congr fun t s => ite_iff (then_congr fun a s => then_congr fun a s => ?_) Iff.rfl
  cases a <;> simp only [Bool.false_eq_true, if_false, if_true]
/-- The attributes of a SyntaxError, in this order; the line numbers as texts, unless None. -/
def SyntaxThen (R : Res U α) (stk e : O) (s : U) (k : U → Prop) : Prop :=
  let copy (a : String) (s : U) (k : U → Prop) : Prop := Then (W.attr a e s) R fun x s => Then (W.setattr a stk x s) R fun _ s => k s
  let line (a : String) (s : U) (k : U → Prop) : Prop := Then (W.attr a e s) R fun x s => if W.isNone x = true then Then (W.setattr a stk W.none s) R fun _ s => k s else
    Then (W.call "str(_)" [x] s) R fun t s => Then (W.setattr a stk t s) R fun _ s => k s
  copy "filename" s fun s => line "lineno" s fun s => line "end_lineno" s fun s => copy "text" s fun s => copy "offset" s fun s => copy "end_offset" s fun s => copy "msg" s fun s =>
    Then (W.setattr "_is_syntax_error" stk (W.bool true) s) R fun _ s => Then (W.call "getattr(_, '_metadata', None)" [e] s) R fun m s => Then (W.setattr "_exc_metadata" stk m s) R fun _ s => k s
theorem syntax_iff (R : Res U α) (stk e : O) (s : U) (k : U → Prop) : SyntaxThen W R stk e s k ↔ Then (initSyntax W stk e s) R fun _ s => k s := by
  unfold SyntaxThen initSyntax copyAttr lineText; steps [eachX]
/-- What `_str` gets behind it, or is replaced by, for each kind of exception; the first kind that fits. -/
def KindThen (R : Res U α) (stk ty e tb : O) (s : U) (k : U → Prop) : Prop :=
  let get (a : String) (s : U) (k : O → U → Prop) : Prop := Then (W.call a [e] s) R k
  let std (name : O) (s : U) (k : Bool → U → Prop) : Prop := Then (W.call "sys.stdlib_module_names" [] s) R fun l s => Then (W.test "_ in _" [name, l] s) R k
  SubThen W R ty "SyntaxError" s (fun s => SyntaxThen W R stk e s k) fun s =>
  SubWith W R ty e "ImportError" "name_from" s (fun s => get "getattr(_, 'name_from', None)" s fun x s => SuggestThen W R stk e tb x meant meant' s fun _ s => k s) fun s =>
  SubThen W R ty "ModuleNotFoundError" s (fun s => get "getattr(_, 'name', None)" s fun name s => std name s fun b s =>
    if b = true then TextThen W R [lit "Standard library module ", .rep name, lit " was not found"] s fun d s =>
      Then (W.call "_MISSING_STDLIB_MODULE_MESSAGES.get(_, _)" [name, W.str d] s) R fun m s => Then (W.setattr "_str" stk m s) R fun _ s => k s
    else Then (W.call "sys.flags.no_site" [] s) R fun f s => Then (W.truth f s) R fun f s =>
      if f = true then AddThen W R stk [lit ". Site initialization is disabled, did you forget to add the site-packages directory to sys.path or to enable your virtual environment?"] s k
      else Then (W.call "_find_incompatible_extension_module(_)" [name] s) R fun x s => Then (W.truth x s) R fun t s =>
        if t = true then AddThen W R stk [lit ". Although a module with this name was found for a different Python version (", .obj x, lit ")."] s k
        else Then (W.call "_compute_suggestion_error(_, _, _)" [e, tb, name] s) R fun x s => Then (W.truth x s) R fun t s => if t = true then AddThen W R stk (meant x) s k else k s) fun s =>
  SubWith W R ty e "AttributeError" "name" s (fun s => get "getattr(_, 'name', None)" s fun name s => Then (W.test "hasattr(_, 'obj')" [e] s) R fun h s =>
    let go (hint : O) (s : U) : Prop := Then (W.truth hint s) R fun t s => if t = true then AddThen W R stk [lit ". ", .obj hint] s k else
      SuggestThen W R stk e tb name (fun x => [lit ". Did you mean '.", .obj x, lit "' instead of '.", .obj name, lit "'?"])
        (fun x => [lit ". Did you mean '.", .obj x, lit "' (", .asc x, lit ") instead of '.", .obj name, lit "' (", .asc name, lit ")?"]) s fun _ s => k s
    if h = true then Then (W.attr "obj" e s) R fun o s => Then (W.call "_get_cross_language_hint(_, _)" [o, name] s) R go else go W.none s) fun s =>
  SubWith W R ty e "NameError" "name" s (fun s => get "getattr(_, 'name', None)" s fun name s => SuggestThen W R stk e tb name meant meant' s fun x s =>
    if W.isNone name = true then k s else std name s fun b s => if b = false then k s else Then (W.truth x s) R fun t s =>
      AddThen W R stk (if t = true then [lit " Or did you forget to import '", .obj name, lit "'?"] else [lit ". Did you forget to import '", .obj name, lit "'?"]) s k) k
theorem kind_iff (R : Res U α) (stk ty e tb : O) (s : U) (k : U → Prop) : KindThen W R stk ty e tb s k ↔ Then (initKind W stk ty e tb s) R fun _ s => k s := by
  unfold KindThen initKind initImport initModule initAttribute initName; dsimp only
  simp only [sub_iff, subWith_iff, syntax_iff, add_iff, suggest_iff, text_iff]
  steps []
  walk

/-! ### Causes, contexts and groups -/

/-- A new object for the exception `e.name`: none if `e` is None, the attribute is None, `need` is false, or its id is in `_seen`. The attribute is read again for each use. -/
def LinkThen (R : Res U α) (a : InitArgs O) (seen e : O) (name : String) (need : Bool) (s : U) (k : O → U → Prop) : Prop :=
  let get (s : U) (k : O → U → Prop) : Prop := Then (W.attr name e s) R k
  if W.isNone e = true then k W.none s else get s fun x s => if W.isNone x = true then k W.none s else if need = false then k W.none s else
    get s fun x s => Then (W.call "id(_)" [x] s) R fun i s => Then (W.test "_ in _" [i, seen] s) R fun b s => if b = true then k W.none s else
      get s fun ty s => get s fun x s => get s fun y s => Then (W.attr "__traceback__" y s) R fun t s => Then (make W a seen (W.typ ty) x t s) R k
theorem link_iff (R : Res U α) (a : InitArgs O) (seen e : O) (name : String) (need : Bool) (s : U) (k : O → U → Prop) :
    LinkThen W R a seen e name need s k ↔ Then (link W a seen e name need s) R k := by
  unfold LinkThen link; steps []
  refine ite_iff Iff.rfl (then_congr fun x s => ?_)
  cases W.isNone x <;> cases need <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, or_false, or_true, false_or, true_or, or_self]
/-- Without `compact` the context is always asked for; with it, if there is an exception with no cause made that does not suppress it. -/
def NeedThen (R : Res U α) (a : InitArgs O) (e cause : O) (s : U) (k : Bool → U → Prop) : Prop :=
  Then (W.truth (a.compact.getD (W.bool false)) s) R fun c s => if c = false then k true s else if W.isNone cause = false then k false s else if W.isNone e = true then k false s else
    Then (W.attr "__suppress_context__" e s) R fun x s => Then (W.truth x s) R fun b s => k (!b) s
theorem need_iff (R : Res U α) (a : InitArgs O) (e cause : O) (s : U) (k : Bool → U → Prop) : NeedThen W R a e cause s k ↔ Then (needContext W a e cause s) R k := by
  unfold NeedThen needContext; steps []
  refine then_congr fun c s => ite_iff Iff.rfl ?_
  cases W.isNone cause <;> cases W.isNone e <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, and_false, and_true, and_self]
/-- The pair of the new object and the exception goes to the end of the queue, if there is one; both are read from the attributes. -/
def PushThen (R : Res U α) (te e x : O) (name : String) (q : List (O × O)) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  Then (W.truth x s) R fun t s => if t = true then Then (W.attr name te s) R fun a s => Then (W.attr name e s) R fun b s => k (q ++ [(a, b)]) s else k q s
theorem push_iff (R : Res U α) (te e x : O) (name : String) (q : List (O × O)) (s : U) (k : List (O × O) → U → Prop) :
    PushThen W R te e x name q s k ↔ Then (push W te e x name q s) R k := by unfold PushThen push; steps []
/-- One pair: the objects for the cause, the context and all members of a group are made, stored, and put in the queue with their exceptions. -/
def PairThen (n : Nat) (R : Res U α) (a : InitArgs O) (seen te e : O) (q : List (O × O)) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  LinkThen W R a seen e "__cause__" true s fun cause s => NeedThen W R a e cause s fun need s => LinkThen W R a seen e "__context__" need s fun context s =>
    let store (l : Option (List O)) (s : U) : Prop := Stores W te R [("__cause__", cause), ("__context__", context), ("exceptions", (l.map W.lst).getD W.none)] s fun s =>
      PushThen W R te e cause "__cause__" q s fun q s => PushThen W R te e context "__context__" q s fun q s =>
        if l.getD [] = [] then k q s else Then (W.attr "exceptions" te s) R fun x s => Then (W.attr "exceptions" e s) R fun y s => Then (W.call "zip(_, _)" [x, y] s) R fun z s =>
          Each W n R z (fun q x s k => Then (W.pair x s) R fun p s => k (q ++ [p]) s) q s k
    if W.isNone e = true then store none s else Then (W.test "isinstance(_, BaseExceptionGroup)" [e] s) R fun g s => if g = false then store none s else
      Then (W.attr "exceptions" e s) R fun l s => Each W n R l (fun l x s k => Then (W.attr "__traceback__" x s) R fun t s => Then (make W a seen (W.typ x) x t s) R fun y s => k (l ++ [y]) s) [] s
        fun l s => store (some l) s
theorem pair_iff (n : Nat) (R : Res U α) (a : InitArgs O) (seen te e : O) (q : List (O × O)) (s : U) (k : List (O × O) → U → Prop) :
    PairThen W n R a seen te e q s k ↔ Then (linkPass W n a seen te e q s) R k := by
  unfold PairThen linkPass mapX; dsimp only
  have h1 := fun o s k => each_iff W n R o (body := fun l x => do return l ++ [← (do make W a seen (W.typ x) x (← W.attr "__traceback__" x) : M U O)])
    (step := fun l x s k => Then (W.attr "__traceback__" x s) R fun t s => Then (make W a seen (W.typ x) x t s) R fun y s => k (l ++ [y]) s) (fun l x s k => by steps []) [] s k
  have h2 := fun q o s k => each_iff W n R o (body := fun q x => do return q ++ [← W.pair x]) (step := fun q x s k => Then (W.pair x s) R fun p s => k (q ++ [p]) s) (fun l x s k => by steps []) q s k
  simp only [h1, h2, link_iff, need_iff, push_iff, Stores]
  steps []
  refine then_congr fun c s => then_congr fun nd s => then_congr fun x s => ?_
  cases W.isNone e <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, List.isEmpty_nil, List.isEmpty_iff]
  refine then_congr fun g s => ?_
  cases g <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, List.isEmpty_nil]
/-- The queue starts with the new object and its exception; the last pair is always the next. -/
def QueueThen (n : Nat) (R : Res U α) (a : InitArgs O) (seen : O) (s : U) (k : U → Prop) : Prop :=
  WhileThen R (fun (q : List (O × O)) s k => match q.reverse with
    | [] => k (.inr ()) s
    | (te, e) :: r => PairThen W n R a seen te e r.reverse s fun q s => k (.inl q) s) (fun _ s => k s) n [(a.stk, a.value)] s
theorem queue_iff (n : Nat) (R : Res U α) (a : InitArgs O) (seen : O) (s : U) (k : U → Prop) : QueueThen W n R a seen s k ↔ Then (linkAll W n a seen s) R fun _ s => k s := by
  unfold QueueThen linkAll
  refine (while_iff R (fun q s k => ?_) _ n _ s).symm
  unfold linkStep; rcases q.reverse with _ | ⟨⟨te, e⟩, r⟩ <;> steps [pair_iff]
/-- The notes; an Exception of the getattr or of the storing gives a list with one text that says so. -/
def NotesInit (repr : O) (R : Res U α) (stk e : O) (s : U) (k : U → Prop) : Prop :=
  Tries (W.call "getattr(_, '__notes__', None)" [e] s) (fun x s => Tries (W.setattr "__notes__" stk x s) (fun _ s => k s) bad) bad
where bad (x : PyExc) (s : U) : Prop := if W.isExc "Exception" x = true then Then (W.call "_safe_string(e, _, _)" [W.str (cs "__notes__"), repr] s) R fun t s => Then (W.text t s) R fun t s =>
    Then (W.setattr "__notes__" stk (W.lst [W.str (cs "Ignored error getting __notes__: " ++ t)]) s) R fun _ s => k s
  else Err R x s
theorem notesInit_iff (repr : O) (R : Res U α) (stk e : O) (s : U) (k : U → Prop) : NotesInit W repr R stk e s k ↔ Then (initNotes W repr stk e s) R fun _ s => k s := by
  unfold NotesInit initNotes; rw [then_try, tries_bind]
  refine tries_congr (fun x s => tries_congr (fun _ _ => Iff.rfl) fun e s => ?_) fun e s => ?_ <;>
    (unfold NotesInit.bad; split <;> steps [])
/-- `__init__`: the id of the exception goes to `_seen`, a new set if there was none; the limits; the stack; the class, if it is to be kept; the text, the notes and the name of the
class; what the kind of the exception adds; the source lines, if asked for; and, only without `_seen`, all causes, contexts and members of groups. -/
def InitSteps (repr : O) (n : Nat) (a : InitArgs O) (s : U) (R : Res U Unit) : Prop :=
  let old := W.isNone (a.seen.getD W.none) = false
  let put (l : List (String × O)) (s : U) (k : U → Prop) : Prop := Stores W a.stk R l s k
  let go (seen : O) (s : U) : Prop := Then (W.call "id(_)" [a.value] s) R fun i s => Then (W.call "_.add(_)" [seen, i] s) R fun _ s =>
    put [("max_group_width", a.width_ W), ("max_group_depth", a.depth_ W)] s fun s => Then (W.call "_walk_tb_with_full_positions(_)" [a.tb] s) R fun g s =>
      Then (W.call "StackSummary._extract_from_extended_frame_gen(_, limit=_, lookup_lines=_, capture_locals=_)" [g, a.limit_ W, a.lookup_ W, a.capture_ W] s) R fun st s =>
      put [("stack", st)] s fun s => Then (W.truth (a.save.getD (W.bool true)) s) R fun save s => put [("_exc_type", if save = true then a.ty else W.none)] s fun s =>
      Then (W.call "_safe_string(_, _)" [a.value, W.str (cs "exception")] s) R fun t s => put [("_str", t)] s fun s => NotesInit W repr R a.stk a.value s fun s =>
      let after (s : U) : Prop := KindThen W R a.stk a.ty a.value a.tb s fun s => Then (W.truth (a.lookup_ W) s) R fun look s =>
        let last (s : U) : Prop :=
          let fin (x : O) (s : U) : Prop := put [("__suppress_context__", x)] s fun s => if old then Ret R () s else QueueThen W n R a seen s (Ret R ())
          if W.isNone a.value = true then fin (W.bool false) s else Then (W.attr "__suppress_context__" a.value s) R fin
        if look = true then Then (W.call "_._load_lines()" [a.stk] s) R fun _ s => last s else last s
      put [("_is_syntax_error", W.bool false), ("_have_exc_type", W.bool !(W.isNone a.ty))] s fun s =>
        if W.isNone a.ty = true then put [("exc_type_qualname", W.none), ("exc_type_module", W.none)] s after
        else Then (W.attr "__qualname__" a.ty s) R fun q s => put [("exc_type_qualname", q)] s fun s => Then (W.attr "__module__" a.ty s) R fun m s => put [("exc_type_module", m)] s after
  if old then go (a.seen.getD W.none) s else Then (W.call "set()" [] s) R go
theorem init_only (repr : O) (n : Nat) : Only (InitSteps W repr n) (teInit W repr n) := by
  intro a s R; rw [then_run]; unfold InitSteps teInit; dsimp only
  simp only [Stores, kind_iff, queue_iff, notesInit_iff]
  steps []
  cases W.isNone (a.seen.getD W.none) <;> cases W.isNone a.ty <;> cases W.isNone a.value <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Bool.not_true, Bool.not_false] <;> walk
end
end PyLean.TextLibs.Tb
