import PyLean.PyGrammar.Peg.HelperProps

/-!
The sequence and record helpers of `Parser/action_helpers.c` (lines 13-930): what each returns,
stated as the parser reads it back, through `callHelper` (the dispatch the grammar actions use).

An `asdl_seq *` argument is `optSeqA` of an `Option (List Ast)` (`NULL` or a sequence), the type
invariant of the C pointer. Allocation failures (`_PyArena_Malloc`, `_Py_asdl_*_seq_new` returning
`NULL` with `MemoryError` set) are out of scope, as in `Peg/HelperProps.lean`.

The C loops index with `int` in places (`flattened_seq_idx`, `k` in `_PyPegen_join_sequences`,
`number_of_dots`, `_seq_number_of_starred_exprs`); they overflow only past 2^31 elements or dots,
which no source reaches before the parser runs out of memory (each element is a token of at least
one byte plus an arena node), so the model's counts are unbounded.
-/

namespace PyLean.PyGrammar.Peg

open Lexer

/-! ### `_PyPegen_singleton_seq`, `_PyPegen_seq_insert_in_front`, `_PyPegen_seq_append_to_end` -/

/-- `_PyPegen_singleton_seq(p, a)` (`Parser/action_helpers.c:20-29`) is the one-element sequence
`[a]`. `_PyPegen_seq_insert_in_front(p, a, seq)` (`:33-50`) and `_PyPegen_seq_append_to_end(p, seq,
a)` (`:54-71`) give `_PyPegen_singleton_seq(p, a)` on a `NULL` sequence; otherwise a sequence one
longer than `seq`, with `a` at index 0 and `seq[i]` at `i + 1` (insert), or `seq[i]` at `i` and `a`
at index `len(seq)` (append), as their copy loops index it. State unchanged throughout. -/
def SeqInsertAppend : Prop := ∀ (a : Ast) (s : Option (List Ast)) (p : PS),
  callHelper .singleton_seq [a] p = (.seq [a], p) ∧
  (s = none → callHelper .seq_insert_in_front [a, optSeqA s] p = callHelper .singleton_seq [a] p ∧
    callHelper .seq_append_to_end [optSeqA s, a] p = callHelper .singleton_seq [a] p) ∧
  (∃ L, callHelper .seq_insert_in_front [a, optSeqA s] p = (.seq L, p) ∧
    L.length = (s.getD []).length + 1 ∧ L[0]? = some a ∧
    ∀ i, L[i + 1]? = (s.getD [])[i]?) ∧
  (∃ L, callHelper .seq_append_to_end [optSeqA s, a] p = (.seq L, p) ∧
    L.length = (s.getD []).length + 1 ∧ L[(s.getD []).length]? = some a ∧
    ∀ i, i < (s.getD []).length → L[i]? = (s.getD [])[i]?)

theorem seqOf_optSeqA (s : Option (List Ast)) : seqOf (optSeqA s) = s.getD [] := by
  cases s <;> rfl

theorem seqInsertAppend_proven : SeqInsertAppend := by
  intro a s p
  have hi : callHelper .seq_insert_in_front [a, optSeqA s] p = (.seq (a :: seqOf (optSeqA s)), p) := rfl
  have ha : callHelper .seq_append_to_end [optSeqA s, a] p = (.seq (seqOf (optSeqA s) ++ [a]), p) := rfl
  rw [seqOf_optSeqA] at hi ha
  refine ⟨rfl, fun h => ?_, ⟨_, hi, by simp, by simp, fun i => by simp⟩,
    ⟨_, ha, by simp, by simp, fun i h => by simp [List.getElem?_append_left h]⟩⟩
  subst h
  exact ⟨hi, ha⟩

/-! ### `_get_flattened_seq_size` and `_PyPegen_seq_flatten` -/

/-- `_get_flattened_seq_size(seqs)` (`Parser/action_helpers.c:74-82`) is the sum of the inner
lengths, a `NULL` inner sequence counting 0; `_PyPegen_seq_flatten(p, seqs)` (`:86-106`, the action
of `statements: a=statement+`) is the inner sequences concatenated in order, and fills exactly the
`_get_flattened_seq_size` slots it allocated (its `assert(flattened_seq_idx ==
flattened_seq_size)`). State unchanged. -/
def SeqFlatten : Prop := ∀ (xss : List (Option (List Ast))) (p : PS),
  flattenedSeqSize (.seq (xss.map optSeqA)) = (xss.map fun o => (o.getD []).length).sum ∧
  callHelper .seq_flatten [.seq (xss.map optSeqA)] p = (.seq (xss.map (·.getD [])).flatten, p) ∧
  (xss.map (·.getD [])).flatten.length = flattenedSeqSize (.seq (xss.map optSeqA))

theorem foldl_size (xs : List Ast) (acc : Nat) :
    xs.foldl (fun size inner => size + (seqOf inner).length) acc =
      acc + (xs.map fun x => (seqOf x).length).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih]; omega

theorem seqFlatten_proven : SeqFlatten := by
  intro xss p
  have hs : flattenedSeqSize (.seq (xss.map optSeqA)) =
      (xss.map fun o => (o.getD []).length).sum := by
    show (xss.map optSeqA).foldl (fun size inner => size + (seqOf inner).length) 0 = _
    rw [foldl_size, List.map_map, Nat.zero_add]
    simp [Function.comp_def, seqOf_optSeqA]
  refine ⟨hs, ?_, ?_⟩
  · show (Ast.seq ((xss.map optSeqA).flatMap seqOf), p) = _
    simp only [List.flatMap, List.map_map]
    congr 3
    apply List.map_congr_left
    intro o _
    simp [seqOf_optSeqA]
  · rw [hs, List.length_flatten, List.map_map]
    rfl

/-! ### `_PyPegen_seq_last_item` -/

/-- `_PyPegen_seq_last_item(seq)` (`Parser/action_helpers.c:109-113`) is `seq[len - 1]`, the last
element. Precondition (unchecked in C, where an empty or `NULL` sequence reads index -1): the
sequence is non-empty; every call site passes a `+` loop (`for_if_clauses`, `positional_patterns`,
`star_named_expressions`, `(fstring|string)+`, `tstring+`, `Grammar/python.gram:1221-1635`). -/
def SeqLastItem : Prop := ∀ (xs : List Ast) (x : Ast) (p : PS),
  callHelper .seq_last_item [.seq (xs ++ [x])] p = (x, p)

theorem seqLastItem_proven : SeqLastItem := by
  intro xs x p
  show ((xs ++ [x]).getLastD .null, p) = _
  simp

/-! ### `_PyPegen_seq_count_dots` -/

/-- `_PyPegen_seq_count_dots(seq)` (`Parser/action_helpers.c:143-161`, the `level` of `from ...
import`): each `.` token counts 1 and each `...` token 3. Precondition: every token is `DOT` or
`ELLIPSIS` (the grammar's `('.' | '...')`; other types hit `Py_UNREACHABLE()`). -/
def SeqCountDots : Prop := ∀ (ts : List Token) (p : PS),
  (∀ t ∈ ts, t.type = TokKind.DOT.num ∨ t.type = TokKind.ELLIPSIS.num) →
  callHelper .seq_count_dots [.seq (ts.map .tok)] p =
    (.int ((ts.filter (·.type = TokKind.DOT.num)).length +
      3 * (ts.filter (·.type = TokKind.ELLIPSIS.num)).length), p)

theorem countDots_foldl (ts : List Token) (acc : Int)
    (h : ∀ t ∈ ts, t.type = TokKind.DOT.num ∨ t.type = TokKind.ELLIPSIS.num) :
    (ts.map Ast.tok).foldl (fun acc t => acc + dotWeight t) acc =
      acc + (ts.filter (·.type = TokKind.DOT.num)).length +
        3 * (ts.filter (·.type = TokKind.ELLIPSIS.num)).length := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    have hne : TokKind.DOT.num ≠ TokKind.ELLIPSIS.num := by decide
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rcases h t List.mem_cons_self with ht | ht
    · simp [dotWeight, ht, hne]
      omega
    · simp [dotWeight, ht, hne.symm]
      omega

theorem seqCountDots_proven : SeqCountDots := by
  intro ts p h
  show (Ast.int (countDots (.seq (ts.map .tok))), p) = _
  simp only [countDots, seqOf, countDots_foldl ts 0 h, Int.zero_add]

/-! ### `_PyPegen_map_names_to_ids` -/

/-- `_PyPegen_map_names_to_ids(p, seq)` (`Parser/action_helpers.c:180-194`, `global`, `nonlocal`
and `type` statement names) is the `id` of each `Name`, in order. Precondition: the elements are
`Name` nodes (`asdl_expr_seq` of `NAME`s). -/
def MapNamesToIds : Prop := ∀ (ns : List (List Nat × Ast × Option Loc)) (p : PS),
  callHelper .map_names_to_ids [.seq (ns.map fun n => .node .Name [.ident n.1, n.2.1] n.2.2)] p =
    (.seq (ns.map fun n => .ident n.1), p)

theorem mapNamesToIds_proven : MapNamesToIds := by
  intro ns p
  show (Ast.seq ((ns.map fun n => Ast.node .Name [.ident n.1, n.2.1] n.2.2).map
    (fieldOf · "id")), p) = _
  rw [List.map_map]
  rfl

/-! ### Pair records and their projections -/

theorem proj_pairs (c : Ctor) (ps : List (Ast × Ast)) :
    (ps.map fun q => rec_ c [q.1, q.2]).map (recField · 0) = ps.map Prod.fst ∧
    (ps.map fun q => rec_ c [q.1, q.2]).map (recField · 1) = ps.map Prod.snd := by
  simp [recField_pair0, recField_pair1]

/-- `_PyPegen_cmpop_expr_pair(p, cmpop, expr)` (`Parser/action_helpers.c:198-208`) records the
operator and the operand; over a sequence of such pairs `_PyPegen_get_cmpops` (`:211-225`) is the
operators and `_PyPegen_get_exprs` (`:228-242`) the operands, both in order and as long as the
sequence (the `ops` and `comparators` of `Compare`, `Grammar/python.gram:786-789`). -/
def CmpopPairs : Prop := ∀ (ps : List (Ast × Ast)) (p : PS),
  (∀ q ∈ ps, (callHelper .cmpop_expr_pair [q.1, q.2] p).2 = p) ∧
  callHelper .get_cmpops [.seq (ps.map fun q => (callHelper .cmpop_expr_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.fst), p) ∧
  callHelper .get_exprs [.seq (ps.map fun q => (callHelper .cmpop_expr_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.snd), p)

theorem cmpopPairs_proven : CmpopPairs := by
  intro ps p
  refine ⟨fun q _ => rfl, ?_, ?_⟩
  · show (Ast.seq ((ps.map fun q => rec_ .PCmpopExprPair [q.1, q.2]).map (recField · 0)), p) = _
    rw [(proj_pairs _ ps).1]
  · show (Ast.seq ((ps.map fun q => rec_ .PCmpopExprPair [q.1, q.2]).map (recField · 1)), p) = _
    rw [(proj_pairs _ ps).2]

/-- `_PyPegen_key_value_pair(p, key, value)` (`Parser/action_helpers.c:352-361`) records both;
over a sequence of such pairs `_PyPegen_get_keys` (`:365-377`) is the keys and
`_PyPegen_get_values` (`:381-393`) the values, both in order and as long as the sequence (the
`keys` and `values` of `Dict`, a `NULL` key standing for `**d`). -/
def KeyValuePairs : Prop := ∀ (ps : List (Ast × Ast)) (p : PS),
  (∀ q ∈ ps, (callHelper .key_value_pair [q.1, q.2] p).2 = p) ∧
  callHelper .get_keys [.seq (ps.map fun q => (callHelper .key_value_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.fst), p) ∧
  callHelper .get_values [.seq (ps.map fun q => (callHelper .key_value_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.snd), p)

theorem keyValuePairs_proven : KeyValuePairs := by
  intro ps p
  refine ⟨fun q _ => rfl, ?_, ?_⟩
  · show (Ast.seq ((ps.map fun q => rec_ .PKeyValuePair [q.1, q.2]).map (recField · 0)), p) = _
    rw [(proj_pairs _ ps).1]
  · show (Ast.seq ((ps.map fun q => rec_ .PKeyValuePair [q.1, q.2]).map (recField · 1)), p) = _
    rw [(proj_pairs _ ps).2]

/-- `_PyPegen_key_pattern_pair(p, key, pattern)` (`Parser/action_helpers.c:397-406`) records both;
over a sequence of such pairs `_PyPegen_get_pattern_keys` (`:410-422`) is the keys and
`_PyPegen_get_patterns` (`:426-438`) the patterns, in order (the `keys` and `patterns` of
`MatchMapping`, the `kwd_attrs` and `kwd_patterns` of `MatchClass`). -/
def KeyPatternPairs : Prop := ∀ (ps : List (Ast × Ast)) (p : PS),
  (∀ q ∈ ps, (callHelper .key_pattern_pair [q.1, q.2] p).2 = p) ∧
  callHelper .get_pattern_keys
      [.seq (ps.map fun q => (callHelper .key_pattern_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.fst), p) ∧
  callHelper .get_patterns
      [.seq (ps.map fun q => (callHelper .key_pattern_pair [q.1, q.2] p).1)] p =
    (.seq (ps.map Prod.snd), p)

theorem keyPatternPairs_proven : KeyPatternPairs := by
  intro ps p
  refine ⟨fun q _ => rfl, ?_, ?_⟩
  · show (Ast.seq ((ps.map fun q => rec_ .PKeyPatternPair [q.1, q.2]).map (recField · 0)), p) = _
    rw [(proj_pairs _ ps).1]
  · show (Ast.seq ((ps.map fun q => rec_ .PKeyPatternPair [q.1, q.2]).map (recField · 1)), p) = _
    rw [(proj_pairs _ ps).2]

/-! ### `_PyPegen_join_sequences` -/

/-- `_PyPegen_join_sequences(p, a, b)` (`Parser/action_helpers.c:484-502`): a sequence of
`len(a) + len(b)` elements, `a[i]` at `i` and `b[i]` at `len(a) + i` (its running index `k`),
`NULL` counting as empty. State unchanged. -/
def JoinSequences : Prop := ∀ (a b : Option (List Ast)) (p : PS),
  ∃ L, callHelper .join_sequences [optSeqA a, optSeqA b] p = (.seq L, p) ∧
    L.length = (a.getD []).length + (b.getD []).length ∧
    (∀ i, i < (a.getD []).length → L[i]? = (a.getD [])[i]?) ∧
    ∀ i, L[(a.getD []).length + i]? = (b.getD [])[i]?

theorem joinSequences_proven : JoinSequences := by
  intro a b p
  have h : callHelper .join_sequences [optSeqA a, optSeqA b] p =
      (.seq (seqOf (optSeqA a) ++ seqOf (optSeqA b)), p) := rfl
  rw [seqOf_optSeqA, seqOf_optSeqA] at h
  exact ⟨_, h, by simp, fun i hi => by simp [List.getElem?_append_left hi],
    fun i => by simp [List.getElem?_append_right]⟩

/-! ### The parameter records: `_PyPegen_name_default_pair`, `_PyPegen_add_type_comment_to_arg`,
`_PyPegen_new_type_comment`, `_PyPegen_slash_with_default`, `_PyPegen_star_etc` -/

/-- A `Token *` argument that may be `NULL`. -/
def tokOpt : Option Token → Ast
  | none => .null
  | some t => .tok t

/-- The records the parameter rules build, read back by `_PyPegen_make_arguments`:
* `_PyPegen_add_type_comment_to_arg(p, a, tc)` (`Parser/action_helpers.c:914-930`) on an `arg`
  node is `a` itself without a `TYPE_COMMENT` token, and otherwise the same `arg` (name,
  annotation, location) with `type_comment` the token's text decoded from UTF-8
  (`_PyPegen_new_type_comment`, `:900-911`);
* `_PyPegen_name_default_pair(p, arg, value, tc)` (`:442-454`) pairs that `arg` with the default,
  `_PyPegen_slash_with_default(p, plain, pairs)` (`:458-467`) keeps plain names then pairs, and
  `_PyPegen_star_etc(p, vararg, kwonly, kwarg)` (`:471-481`) the three in order, so
  `_PyPegen_make_arguments(p, NULL, slash_with_default, NULL, NULL, star_etc)` gets positional-only
  parameters `plain ++ args`, positional defaults the pairs' defaults, `vararg`, the keyword-only
  `arg`s and their defaults, and `kwarg`, each where `ast.arguments` has it. State unchanged.
Type invariant: `a` is an `arg` node (`arg_ty`). The `strlen` of `_PyPegen_new_type_comment` sees
the whole comment: source text cannot contain a NUL byte (the tokenizer refuses it). -/
def ParamRecords : Prop := ∀ (pn : List Ast) (nd kw : List (Ast × Ast × Option Token)) (va kwa : Ast)
    (p : PS),
  (∀ (x y z : Ast) (l : Option Loc) (tc : Option Token),
    callHelper .add_type_comment_to_arg [.node .arg_ [x, y, z] l, tokOpt tc] p =
      ((match tc with
        | none => .node .arg_ [x, y, z] l
        | some t => .node .arg_ [x, y, .str (utf8Decode t.bytes)] l), p)) ∧
  let tcd := fun (q : Ast × Ast × Option Token) =>
    (callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1
  let ndp := fun (q : Ast × Ast × Option Token) =>
    callHelper .name_default_pair [q.1, q.2.1, tokOpt q.2.2] p
  (∀ q, (ndp q).2 = p) ∧
  (callHelper .slash_with_default [.seq pn, .seq (nd.map (ndp · |>.1))] p).2 = p ∧
  (callHelper .star_etc [va, .seq (kw.map (ndp · |>.1)), kwa] p).2 = p ∧
  callHelper .make_arguments [.null,
      (callHelper .slash_with_default [.seq pn, .seq (nd.map (ndp · |>.1))] p).1, .null, .null,
      (callHelper .star_etc [va, .seq (kw.map (ndp · |>.1)), kwa] p).1] p =
    (.node .arguments_ [.seq (pn ++ nd.map tcd), .seq [], va, .seq (kw.map tcd),
      .seq (kw.map (·.2.1)), kwa, .seq (nd.map (·.2.1))] none, p)

theorem paramRecords_proven : ParamRecords := by
  intro pn nd kw va kwa p
  refine ⟨fun x y z l tc => ?_, ?_⟩
  · cases tc <;> rfl
  intro tcd ndp
  refine ⟨fun q => rfl, rfl, rfl, ?_⟩
  · have hnd : ∀ l : List (Ast × Ast × Option Token),
        l.map (fun q => (callHelper .name_default_pair [q.1, q.2.1, tokOpt q.2.2] p).1) =
          ndPairs (l.map fun q => ((callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1,
            q.2.1)) := by
      intro l
      simp only [ndPairs, List.map_map]
      rfl
    have hsw : (callHelper .slash_with_default [.seq pn, .seq (nd.map fun q =>
        (callHelper .name_default_pair [q.1, q.2.1, tokOpt q.2.2] p).1)] p).1 =
        slashWithA (some (pn, nd.map fun q =>
          ((callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1, q.2.1))) := by
      rw [hnd]; rfl
    have hse : (callHelper .star_etc [va, .seq (kw.map fun q =>
        (callHelper .name_default_pair [q.1, q.2.1, tokOpt q.2.2] p).1), kwa] p).1 =
        starEtcA (some (va, some (kw.map fun q =>
          ((callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1, q.2.1)), kwa)) := by
      rw [hnd]; rfl
    simp only [ndp, tcd]
    rw [hsw, hse]
    have hm := makeArgumentsExact_proven none
      (some (pn, nd.map fun q => ((callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1,
        q.2.1))) none none
      (some (va, some (kw.map fun q =>
        ((callHelper .add_type_comment_to_arg [q.1, tokOpt q.2.2] p).1, q.2.1)), kwa))
    simp only [optSeqA, optPairsA] at hm
    have hc : ∀ a0 a1 a2 a3 a4 : Ast, callHelper .make_arguments [a0, a1, a2, a3, a4] p =
        (makeArguments a0 a1 a2 a3 a4, p) := fun _ _ _ _ _ => rfl
    rw [hc, hm]
    simp [List.map_map, Function.comp_def]

/-! ### `_PyPegen_empty_arguments` -/

/-- `_PyPegen_empty_arguments(p)` (`Parser/action_helpers.c:698-723`, `def f():` and `lambda:`)
is `arguments` with all five sequences empty and no `vararg` or `kwarg`, and agrees with what
`_PyPegen_make_arguments` builds from five `NULL`s (`:655-692`, its empty `_make_*` defaults).
State unchanged. -/
def EmptyArguments : Prop := ∀ p : PS,
  callHelper .empty_arguments [] p =
    (.node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [], .null, .seq []] none, p) ∧
  callHelper .empty_arguments [] p =
    callHelper .make_arguments [.null, .null, .null, .null, .null] p

theorem emptyArguments_proven : EmptyArguments := by
  intro p
  refine ⟨rfl, ?_⟩
  show (emptyArguments, p) = (makeArguments .null .null .null .null .null, p)
  have h := makeArgumentsExact_proven none none none none none
  simp only [optSeqA, slashWithA, optPairsA, starEtcA] at h
  rw [h]
  rfl

/-! ### `_PyPegen_augoperator` -/

/-- `_PyPegen_augoperator(p, kind)` (`Parser/action_helpers.c:727-735`) records `kind`, and the
`AugAssign` action's `b->kind` (`Grammar/python.gram:166`, `.kind` in the action language) reads
back exactly that value, whatever it is. State unchanged. -/
def AugOperatorKind : Prop := ∀ (v : Ast) (ex : Extra) (p : PS),
  evalA #[v] ex (.kind (.call .augoperator [.var 0])) p = (v, p)

theorem augOperatorKind_proven : AugOperatorKind := by
  intro v ex p
  rfl

/-! ### `_PyPegen_function_def_decorators`, `_PyPegen_class_def_decorators` -/

/-- `_PyPegen_function_def_decorators(p, decorators, function_def)` (`Parser/action_helpers.c:739-763`)
is the same `FunctionDef` or `AsyncFunctionDef` (kept apart) with every field and the location
copied and `decorator_list` replaced by `decorators`; `_PyPegen_class_def_decorators`
(`:767-777`) does the same for a `ClassDef`. Type invariant: the statement is the kind the
grammar passes (`function_def_raw`, `class_def_raw`). State unchanged. -/
def DefDecorators : Prop := ∀ (decs n ar b d r tc tp bs kws : Ast) (l : Option Loc) (p : PS),
  callHelper .function_def_decorators [decs, .node .FunctionDef [n, ar, b, d, r, tc, tp] l] p =
    (.node .FunctionDef [n, ar, b, decs, r, tc, tp] l, p) ∧
  callHelper .function_def_decorators [decs, .node .AsyncFunctionDef [n, ar, b, d, r, tc, tp] l] p =
    (.node .AsyncFunctionDef [n, ar, b, decs, r, tc, tp] l, p) ∧
  callHelper .class_def_decorators [decs, .node .ClassDef [n, bs, kws, b, d, tp] l] p =
    (.node .ClassDef [n, bs, kws, b, decs, tp] l, p)

theorem defDecorators_proven : DefDecorators := by
  intro decs n ar b d r tc tp bs kws l p
  exact ⟨rfl, rfl, rfl⟩

/-! ### `_PyPegen_keyword_or_starred`, `_seq_number_of_starred_exprs`,
`_PyPegen_seq_extract_starred_exprs`, `_PyPegen_seq_delete_starred_exprs` -/

/-- Over call arguments built by `_PyPegen_keyword_or_starred(p, element, is_keyword)`
(`Parser/action_helpers.c:781-790`) from `(element, is_keyword)` pairs (any C `int`, nonzero
meaning a keyword):
* `_seq_number_of_starred_exprs` (`:794-804`) counts the pairs with `is_keyword == 0`;
* `_PyPegen_seq_extract_starred_exprs` (`:808-827`) is those elements in order, `NULL` when there
  are none;
* `_PyPegen_seq_delete_starred_exprs` (`:831-851`) is the other elements in order, `NULL` when
  there are none (its `len - starred == 0`);
so the two split the arguments, every element going to exactly one side, order kept (the `args`
and `keywords` of `f(*a, k=1, *b)`). State unchanged. -/
def StarredPartition : Prop := ∀ (es : List (Ast × Int)) (p : PS),
  let ks := es.map fun e => (callHelper .keyword_or_starred [e.1, .int e.2] p).1
  let st := (es.filter (·.2 = 0)).map (·.1)
  let kw := (es.filter (·.2 ≠ 0)).map (·.1)
  numStarred (.seq ks) = st.length ∧
  st.length + kw.length = es.length ∧
  callHelper .seq_extract_starred_exprs [.seq ks] p = (if st = [] then .null else .seq st, p) ∧
  callHelper .seq_delete_starred_exprs [.seq ks] p = (if kw = [] then .null else .seq kw, p)

theorem isKeywordRec_ks (x : Ast) (i : Int) :
    isKeywordRec (rec_ .PKeywordOrStarred [x, .int i]) = decide (i ≠ 0) := by
  by_cases h : i = 0
  · subst h; rfl
  · simp only [isKeywordRec, recField, rec_, List.getD_cons_succ, List.getD_cons_zero, ne_eq, h,
      not_false_eq_true, decide_true]
    split
    · rename_i h'
      exact absurd (Ast.int.inj h') h
    · rfl

theorem numStarred_foldl (es : List (Ast × Int)) (acc : Nat) :
    (es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2]).foldl
        (fun n k => if !isKeywordRec k then n + 1 else n) acc =
      acc + (es.filter (·.2 = 0)).length := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.foldl_cons, isKeywordRec_ks, ih, List.filter_cons]
    by_cases h : e.2 = 0 <;> simp [h] <;> omega

theorem extract_eq (x : Ast) (p : PS) : callHelper .seq_extract_starred_exprs [x] p =
    (if numStarred x = 0 then .null
      else .seq (((seqOf x).filter (fun k => !isKeywordRec k)).map (recField · 0)), p) := by
  by_cases h : numStarred x = 0 <;> simp [callHelper, seqExtractStarred, h, pure, StateT.pure]

theorem delete_eq (x : Ast) (p : PS) : callHelper .seq_delete_starred_exprs [x] p =
    (if (seqOf x).length - numStarred x = 0 then .null
      else .seq (((seqOf x).filter isKeywordRec).map (recField · 0)), p) := by
  by_cases h : (seqOf x).length - numStarred x = 0 <;>
    simp [callHelper, seqDeleteStarred, h, pure, StateT.pure]

theorem starred_split (es : List (Ast × Int)) :
    ((es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2]).filter
      (fun k => !isKeywordRec k)).map (recField · 0) = (es.filter (·.2 = 0)).map (·.1) ∧
    ((es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2]).filter
      isKeywordRec).map (recField · 0) = (es.filter (·.2 ≠ 0)).map (·.1) ∧
    (es.filter (·.2 = 0)).length + (es.filter (·.2 ≠ 0)).length = es.length := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases h : e.2 = 0
    · simp [isKeywordRec_ks, h] at ih1 ih2 ih3 ⊢
      exact ⟨⟨rfl, ih1⟩, ih2, by omega⟩
    · simp [isKeywordRec_ks, h] at ih1 ih2 ih3 ⊢
      exact ⟨ih1, ⟨rfl, ih2⟩, by omega⟩

theorem starredPartition_proven : StarredPartition := by
  intro es p
  have hks : (es.map fun e => (callHelper .keyword_or_starred [e.1, .int e.2] p).1) =
      es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2] := rfl
  simp only [hks]
  have hn : numStarred (.seq (es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2])) =
      (es.filter (·.2 = 0)).length := by
    show (es.map fun e => rec_ .PKeywordOrStarred [e.1, .int e.2]).foldl _ 0 = _
    rw [numStarred_foldl, Nat.zero_add]
  obtain ⟨hst, hkw, hlen⟩ := starred_split es
  refine ⟨by rw [hn, List.length_map], by simpa using hlen, ?_, ?_⟩
  · rw [extract_eq, hn, seqOf_seq, hst]
    by_cases h : (es.filter (·.2 = 0)) = []
    · rw [if_pos (by rw [h]; rfl), if_pos (by rw [h]; rfl)]
    · have : (es.filter (·.2 = 0)).length ≠ 0 := fun e => h (List.length_eq_zero_iff.mp e)
      rw [if_neg this, if_neg (fun hh => h (List.map_eq_nil_iff.mp hh))]
  · rw [delete_eq, hn, seqOf_seq, hkw, List.length_map]
    by_cases h : (es.filter (·.2 ≠ 0)) = []
    · have : es.length - (es.filter (·.2 = 0)).length = 0 := by
        have := hlen; simp only [h, List.length_nil] at this; omega
      rw [if_pos this, if_pos (by rw [h]; rfl)]
    · have h1 : (es.filter (·.2 ≠ 0)).length ≠ 0 := fun e => h (List.length_eq_zero_iff.mp e)
      have : es.length - (es.filter (·.2 = 0)).length ≠ 0 := by omega
      rw [if_neg this, if_neg (fun hh => h (List.map_eq_nil_iff.mp hh))]

/-! ### `_PyPegen_make_module` -/

/-- `_PyPegen_make_module(p, a)` (`Parser/action_helpers.c:874-897`, the action of `file`) is a
`Module` whose body is `a` (`NULL`, an empty file, read back as `[]`) and whose `type_ignores` are
one `TypeIgnore(lineno, tag)` per `# type: ignore` comment the tokenizer recorded, in order, the
tag decoded from UTF-8 (`_PyPegen_new_type_comment`); none recorded gives `NULL`, read back as
`[]`. State unchanged. -/
def MakeModule : Prop := ∀ (a : Option (List Ast)) (p : PS),
  callHelper .make_module [optSeqA a] p =
    (.node .Module [.seq (a.getD []), .seq (p.typeIgnores.map fun ti =>
      .node .TypeIgnore [.int ti.1, .str (utf8Decode ti.2)] none)] none, p)

theorem makeModule_proven : MakeModule := by
  intro a p
  cases a <;> rfl

end PyLean.PyGrammar.Peg
