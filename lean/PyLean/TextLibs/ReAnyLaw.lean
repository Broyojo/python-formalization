import PyLean.TextLibs.ReAnyObj
import PyLean.TextLibs.ReApi
import PyLean.JsonMod.DecObjLaws

/-!
What the bodies of ReAnyObj.lean give for real values: the position of a `PatternError` in a `str` or `bytes` pattern, the
pattern that `re.Scanner` compiles for a list of phrases, and `scan` on real matches with actions that can fail and keep state.
-/

namespace PyLean.TextLibs.ReAny

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.LongObj
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run decText dec decText_small LastNl upto
  countTo rfindTo rfindTo_last countTo_eq lastNl_bounds)

section
variable {σ O : Type}

/-! ### `PatternError` -/

/-- A `str` or a `bytes`. -/
def textObj (W : OWorld σ O) (b : Bool) (t : PStr) : O := if b then W.str t else W.bytes t

/-- The operations of the body on `None`, a `str`, a `bytes`, an `int` and a `bool` are those of the built-in types. -/
structure PeOps (W : PeWorld σ O) (lim : Nat) : Prop where
  none_none : W.isNone W.none = true
  text_none : ∀ b t, W.isNone (textObj W.toOWorld b t) = false
  int_none : ∀ i, W.isNone (W.int i) = false
  text_str : ∀ t s, W.text (W.str t) s = (.ok t, s)
  decimal : ∀ n i s, W.decimal n (W.int i) s = lift (decText lim i) s
  isinst : ∀ b t s, W.isinst (textObj W.toOWorld b t) "str" s = (.ok b, s)
  count : ∀ b t i s, W.op (.meth "count") [textObj W.toOWorld b t, textObj W.toOWorld b [10], W.int 0, W.int i] s =
    (.ok (W.int (countTo t (some i))), s)
  rfind : ∀ b t i s, W.op (.meth "rfind") [textObj W.toOWorld b t, textObj W.toOWorld b [10], W.int 0, W.int i] s =
    (.ok (W.int (rfindTo t (some i))), s)
  contains : ∀ b t s, W.op .contains [textObj W.toOWorld b t, textObj W.toOWorld b [10]] s = (.ok (W.bool (t.contains 10)), s)
  truth : ∀ b s, W.truth (W.bool b) s = (.ok b, s)
  add : ∀ a b s, W.op .add [W.int a, W.int b] s = (.ok (W.int (a + b)), s)
  sub : ∀ a b s, W.op .sub [W.int a, W.int b] s = (.ok (W.int (a - b)), s)

/-- `self` has plain attributes: a store changes that attribute only, and a read gives what was stored. -/
structure Plain (W : OWorld σ O) (me : O) (get : String → σ → O) (set : String → O → σ → σ) : Prop where
  read : ∀ k s, W.getattr me k s = (.ok (get k s), s)
  store : ∀ k v s, W.setattr me k v s = (.ok (), set k v s)
  same : ∀ k v s, get k (set k v s) = v
  other : ∀ k k' v s, k ≠ k' → get k (set k' v s) = get k s

/-- `PatternError(msg, pattern, pos)` for a `str` `msg`, a `str` or `bytes` pattern and an int position, negative and past the
end included: with `t` the part `pattern[:pos]` and `j` the index of its last newline (-1 without one), `lineno` is 1 and the newlines in
`t`, `colno` is `pos - j`, and the text is `msg at position pos`, with ` (line lineno, column colno)` when the pattern has a
newline anywhere. Without a pattern or a position the text is `msg` and `lineno` and `colno` are `None`. -/
def PeText : Prop :=
  ∀ (σ O : Type) (W : PeWorld σ O) (lim : Nat) (self : O) (get : String → σ → O) (set : String → O → σ → σ),
    PeOps W lim → Plain W.toOWorld self get set → ValidLimit lim → ∀ (msg : PStr) (s : σ),
    (∀ (b : Bool) (p : PStr) (pos : Int), (p.length : Int) ≤ ssizeMax → pos.natAbs ≤ 2 ^ 64 →
      let t := p.take (upto p (some pos))
      let lineno : Int := 1 + t.count 10
      ∃ j, LastNl t j ∧
        let text := msg ++ cs " at position " ++ dec pos ++
          if 10 ∈ p then cs " (line " ++ dec lineno ++ cs ", column " ++ dec (pos - j) ++ cs ")" else []
        peInitP W self (W.str msg) (textObj W.toOWorld b p) (W.int pos) s =
          W.superInit self (W.str text) (set "colno" (W.int (pos - j)) (set "lineno" (W.int lineno)
            (set "pos" (W.int pos) (set "pattern" (textObj W.toOWorld b p) (set "msg" (W.str msg) s)))))) ∧
    ∀ pattern pos : O, W.isNone pattern = true ∨ W.isNone pos = true →
      peInitP W self (W.str msg) pattern pos s =
        W.superInit self (W.str msg) (set "colno" W.none (set "lineno" W.none
          (set "pos" pos (set "pattern" pattern (set "msg" (W.str msg) s)))))

theorem peText_proven : PeText := by
  intro σ O W lim self get set h hp hl msg s
  constructor
  · intro b p pos hlen hpos
    dsimp only
    refine ⟨_, rfindTo_last p (some pos), ?_⟩
    have hb := lastNl_bounds (rfindTo_last p (some pos))
    have hm : ssizeMax = 2 ^ 63 - 1 := rfl
    have ht : (p.take (upto p (some pos))).length ≤ p.length := by rw [List.length_take]; omega
    have hc : (p.take (upto p (some pos))).count 10 ≤ p.length := Nat.le_trans List.count_le_length ht
    have e1 := decText_small hl (v := 1 + ((p.take (upto p (some pos))).count 10 : Nat)) (by omega)
    have e2 := decText_small hl (v := pos - rfindTo p (some pos)) (by omega)
    have e3 := decText_small hl (v := pos) (by omega)
    have nl : (if b = true then W.str [10] else W.bytes [10]) = textObj W.toOWorld b [10] := rfl
    unfold peInitP
    simp only [bind_run, hp.store, h.text_none, h.int_none, and_self, ite_true, h.text_str, h.decimal, e3, lift, pure_run,
      h.isinst, nl, h.count, h.add, h.rfind, h.sub, h.contains, h.truth, countTo_eq]
    by_cases hn : 10 ∈ p
    · simp only [List.contains_iff_mem.2 hn, hn, ite_true, bind_run, hp.read, hp.same, hp.other "lineno" "colno" _ _ (by decide),
        h.decimal, e1, e2, lift, pure_run, List.append_assoc]
    · have hn' : p.contains 10 = false := by
        cases hq : p.contains 10
        · rfl
        · exact absurd (List.contains_iff_mem.1 hq) hn
      simp only [hn', hn, Bool.false_eq_true, ite_false, List.append_nil]
  · intro pattern pos hN
    unfold peInitP
    have : ¬(W.isNone pattern = false ∧ W.isNone pos = false) := by rcases hN with h | h <;> simp [h]
    simp only [bind_run, hp.store, this, ite_false]

/-! ### `Scanner.__init__` -/

/-- The objects of `Scanner(lexicon, flags)` with a list of pairs as the lexicon. -/
inductive LV where
  | none
  | int (i : Int)
  | flag (n : Nat)
  | str (t : PStr)
  | bytes (t : PStr)
  | me
  | lexicon
  | pair (ph : Bool × PStr)
  | iter
  | pat (p : Re.Pat)
  | other

/-- The items the iterator has left, and what is stored. -/
structure LSt where
  rest : List (Bool × PStr) := []
  lexicon : Option LV := .none
  scanner : Option LV := .none

/-- The world of a list of pairs of a phrase and anything, with the parser and the compiler of lean/PyLean/TextLibs/Re*.lean. -/
def lexWorld (phrases : List (Bool × PStr)) : ReWorld LSt LV Re.Parsed where
  none := .none
  bool b := .int (if b then 1 else 0)
  int := .int
  str := .str
  bytes := .bytes
  tuple _ := .other
  list _ := .other
  glob _ := .other
  isNone _ := false
  getattr o k := match o, k with
    | .flag n, "value" => pure (.int n)
    | _, _ => raise .fuel
  setattr o k v := fun s => match o, k with
    | .me, "lexicon" => (.ok (), { s with lexicon := some v })
    | .me, "scanner" => (.ok (), { s with scanner := some v })
    | _, _ => (.error .fuel, s)
  call _ _ := raise .fuel
  op o l := fun s => match o, l with
    | .iter, [.lexicon] => (.ok .iter, { s with rest := phrases })
    | _, _ => (.error .fuel, s)
  next _ := fun s => match s.rest with
    | [] => (.ok Option.none, s)
    | x :: l => (.ok (some (.pair x)), { s with rest := l })
  unpack2 o := match o with
    | .pair (true, t) => pure (.str t, .other)
    | .pair (false, t) => pure (.bytes t, .other)
    | _ => raise .fuel
  truth _ := raise .fuel
  isinst o c := match o, c with
    | .flag _, "RegexFlag" => pure true
    | _, _ => pure false
  callable _ _ := false
  text _ := raise .fuel
  decimal _ _ := raise .fuel
  format _ := raise .fuel
  excIs _ _ := false
  parse ph flags := match ph, flags with
    | .str t, .int (.ofNat f) => lift (Re.parse true t f)
    | .bytes t, .int (.ofNat f) => lift (Re.parse false t f)
    | _, _ => raise .fuel
  groups x := x.groups
  width x := Re.getwidth x.groupwidths x.p
  compile c := match c.flags with
    | .int (.ofNat f) => do return .pat (← lift (Re.combine f c.widths c.alts))
    | _ => raise .fuel

/-- `Scanner(lexicon, flags)` for a list of pairs, each phrase a `str` or `bytes`, mixed or not, and flags as an int or as a
`RegexFlag`: `self.lexicon` is that list, and `self.scanner` is the pattern `scannerPat phrases flags`; when a phrase does
not parse, has a group, or does not compile, its exception, the first of them, goes out and no scanner is stored. -/
def InitText : Prop :=
  ∀ (phrases : List (Bool × PStr)) (flags : Nat) (asFlag : Bool) (n : Nat), phrases.length < n →
    phrases.length < Re.MAXGROUPS →
    let r := scannerInitP (lexWorld phrases) n .me .lexicon (if asFlag then .flag flags else .int flags) {}
    r.2.lexicon = some .lexicon ∧
    match Re.scannerPat phrases flags with
    | .ok p => r.1 = .ok () ∧ r.2.scanner = some (.pat p)
    | .error e => r.1 = .error (.py e) ∧ r.2.scanner = none

theorem pass_cons (phrases : List (Bool × PStr)) (flags : Nat) (x : Bool × PStr) (rest : List (Bool × PStr)) (lx sc : Option LV)
    (subs : List Re.Parsed) (h : subs.length + 1 < Re.MAXGROUPS) :
    phrasePass (lexWorld phrases) (.int flags) .iter (numbered subs) ⟨x :: rest, lx, sc⟩ =
      (match Re.scannerPhrase flags x with
        | .ok p => .ok (.inl (numbered (subs ++ [p])))
        | .error e => .error (.py e), ⟨rest, lx, sc⟩) := by
  have h' : ¬(subs.length + 1 + 1 > Re.MAXGROUPS) := by omega
  have key (r : Py Re.Parsed) : ((do
      let sub ← (lift r : JM LSt LV Re.Parsed)
      if (lexWorld phrases).groups sub ≠ 1 then raise (.py (.valueError "Cannot use capturing groups in re.Scanner")) else
      if (numbered subs).length + 1 + 1 > Re.MAXGROUPS then raise (.py (.named "PatternError" "too many groups")) else
      return .inl (numbered subs ++ [((numbered subs).length + 1, sub)]) :
        JM LSt LV (List (Nat × Re.Parsed) ⊕ List (Nat × Re.Parsed))) ⟨rest, lx, sc⟩) =
      (match (match r with
          | .error e => .error e
          | .ok x => if x.groups ≠ 1 then .error (.valueError "Cannot use capturing groups in re.Scanner") else .ok x :
            Py Re.Parsed) with
        | .ok p => .ok (.inl (numbered (subs ++ [p])))
        | .error e => .error (.py e), ⟨rest, lx, sc⟩) := by
    cases r with
    | error e => rfl
    | ok p =>
      simp only [lift, bind_run, pure_run, numbered_length, h', ite_false, numbered_snoc]
      show (if p.groups ≠ 1 then _ else _ : JM LSt LV _) _ = _
      by_cases hg : p.groups = 1
      · simp only [hg, ne_eq, not_true, ite_false]; rfl
      · simp only [hg, ne_eq, not_false_iff, ite_true]; rfl
  obtain ⟨b, t⟩ := x
  cases b
  · exact key (Re.parse false t flags)
  · exact key (Re.parse true t flags)

theorem phrases_loop (phrases : List (Bool × PStr)) (flags : Nat) (sc : Option LV) : ∀ (rest : List (Bool × PStr)) (n : Nat)
    (subs : List Re.Parsed), rest.length < n → subs.length + rest.length < Re.MAXGROUPS →
    ∃ rest', whileX (phrasePass (lexWorld phrases) (.int flags) .iter) n (numbered subs) ⟨rest, some .lexicon, sc⟩ =
      ((match rest.mapM (Re.scannerPhrase flags) with
        | .ok l => .ok (numbered (subs ++ l))
        | .error e => .error (.py e)), ⟨rest', some .lexicon, sc⟩)
  | [], n + 1, subs, _, _ => by
    refine ⟨[], ?_⟩
    rw [List.mapM_nil]
    show (.ok (numbered subs), _) = (Except.ok (numbered (subs ++ [])), _)
    rw [List.append_nil]
  | x :: rest, n + 1, subs, hn, hg => by
    simp only [List.length_cons] at hn hg
    rw [whileX, bind_run, pass_cons _ _ _ _ _ _ _ (by omega), List.mapM_cons]
    cases hx : Re.scannerPhrase flags x with
    | error e => exact ⟨rest, rfl⟩
    | ok p =>
      obtain ⟨rest', h⟩ := phrases_loop phrases flags sc rest n (subs ++ [p]) (by omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      refine ⟨rest', ?_⟩
      show whileX _ n (numbered (subs ++ [p])) _ = _
      rw [h]
      cases rest.mapM (Re.scannerPhrase flags) with
      | error e => rfl
      | ok l =>
        show (Except.ok (numbered (subs ++ [p] ++ l)), _) = (Except.ok (numbered (subs ++ p :: l)), _)
        rw [List.append_assoc]; rfl
  | _, 0, _, h, _ => by omega

theorem initText_proven : InitText := by
  intro phrases flags asFlag n hn hg
  have run : scannerInitP (lexWorld phrases) n .me .lexicon (if asFlag then .flag flags else .int flags) {} =
      (do
        let ps ← whileX (phrasePass (lexWorld phrases) (.int flags) .iter) n (numbered [])
        let c ← (lexWorld phrases).compile { flags := .int flags, widths := ps.map fun p => (lexWorld phrases).width p.2, alts := ps }
        (lexWorld phrases).setattr .me "scanner" c : JM LSt LV Unit) ⟨phrases, some .lexicon, none⟩ := by
    cases asFlag <;> rfl
  obtain ⟨rest', h⟩ := phrases_loop phrases flags none phrases n [] hn (by simpa using hg)
  dsimp only
  rw [run, bind_run, h]
  unfold Re.scannerPat
  cases phrases.mapM (Re.scannerPhrase flags) with
  | error e => exact ⟨rfl, rfl, rfl⟩
  | ok l =>
    simp only [List.nil_append]
    have e1 : (numbered l).map (fun p => (lexWorld phrases).width p.2) = l.map fun x => Re.getwidth x.groupwidths x.p := by
      simp only [numbered, List.map_map]
      show l.zipIdx.map ((fun x : Re.Parsed => Re.getwidth x.groupwidths x.p) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]
    rw [e1]
    have e2 (w a) (s : LSt) : (lexWorld phrases).compile { flags := .int flags, widths := w, alts := a } s =
        match Re.combine flags w a with
        | .ok p => (.ok (.pat p), s)
        | .error e => (.error (.py e), s) := by
      show ((lift (Re.combine flags w a) : JM LSt LV Re.Pat) >>= fun p => pure (LV.pat p) : JM LSt LV LV) s = _
      cases Re.combine flags w a <;> rfl
    rw [bind_run, e2]
    show _ ∧ (match Re.combine flags (l.map fun x => Re.getwidth x.groupwidths x.p) (numbered l) with
      | .ok p => _ | .error e => _)
    cases Re.combine flags (l.map fun x => Re.getwidth x.groupwidths x.p) (numbered l) with
    | error e => exact ⟨rfl, rfl, rfl⟩
    | ok p => exact ⟨rfl, rfl, rfl⟩

/-! ### `Scanner.scan` -/

/-- The action of a pair of the lexicon: `None`, a value that is not callable, or a function of the match and the text it was
given, which can raise, give `None`, and change the state `τ` of the caller. -/
inductive Action (τ α ε : Type) where
  | none
  | value (a : α)
  | run (f : Re.MatchR → PStr → τ → Except ε (Option α) × τ)

/-- `m.end()`. -/
def matchEnd (m : Re.MatchR) : Nat := match m.spans.head? with | some (some (_, b)) => b | _ => 0

/-- `m.group()` of a match in `t`. -/
def matchText (t : PStr) (m : Re.MatchR) : PStr := match m.spans.head? with
  | some (some (a, b)) => (t.take b).drop a
  | _ => []

/-- `scan(t)` on the matches `ms`: `i` is the end of the last one, `r` the results so far. -/
def runScan {τ α ε : Type} (acts : List (Action τ α ε)) (t : PStr) : List Re.MatchR → Nat → List α → τ →
    Except ε (List α × PStr) × τ
  | [], i, r, s => (.ok (r, t.drop i), s)
  | m :: ms, i, r, s =>
    if matchEnd m = i then (.ok (r, t.drop i), s) else
    match acts[m.lastindex.getD 0 - 1]? with
    | some (.value a) => runScan acts t ms (matchEnd m) (r ++ [a]) s
    | some (.run f) => match f m (matchText t m) s with
      | (.error e, s) => (.error e, s)
      | (.ok a, s) => runScan acts t ms (matchEnd m) (r ++ a.toList) s
    | _ => runScan acts t ms (matchEnd m) r s

/-- The objects of a `scan`. -/
inductive SV (α : Type) where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (t : PStr)
  | me | pat | scanner | next | lexicon
  | item (k : Nat)
  | act (k : Nat)
  | found (m : Re.MatchR)
  | user (a : α)
  | list (l : List (SV α))
  | tuple (l : List (SV α))

/-- The caller's state, the matches the scanner still has, and `self.match`. -/
structure SSt (τ : Type) where
  own : τ
  rest : List Re.MatchR
  current : Option Re.MatchR

/-- The world of a `Scanner` whose pattern gives the matches `ms` in `t`. -/
def scanWorld {τ α : Type} (acts : List (Action τ α (Exn (SV α)))) (t : PStr) (ms : List Re.MatchR) : OWorld (SSt τ) (SV α) where
  none := .none
  bool := .bool
  int := .int
  str := .str
  bytes := .str
  tuple := .tuple
  list := .list
  glob _ := .none
  isNone o := match o with | .none => true | _ => false
  getattr o k := match o, k with
    | .me, "scanner" => pure .pat
    | .me, "lexicon" => pure .lexicon
    | .scanner, "prefixmatch" => pure .next
    | .found m, "lastindex" => pure (match m.lastindex with | some l => .int l | Option.none => .none)
    | _, _ => raise .fuel
  setattr o k v := fun s => match o, k, v with
    | .me, "match", .found m => (.ok (), { s with current := some m })
    | _, _, _ => (.error .fuel, s)
  call f args := fun s => match f, args with
    | .next, [] => match s.rest with
      | [] => (.ok .none, s)
      | m :: l => (.ok (.found m), { s with rest := l })
    | .act k, [.me, .str g] => match acts[k]?, s.current with
      | some (.run f), some m => match f m g s.own with
        | (.error e, o) => (.error e, { s with own := o })
        | (.ok a, o) => (.ok (match a with | some a => .user a | Option.none => .none), { s with own := o })
      | _, _ => (.error .fuel, s)
    | _, _ => (.error .fuel, s)
  op o l := fun s => match o, l with
    | .meth "scanner", [.pat, .str _] => (.ok .scanner, { s with rest := ms })
    | .meth "end", [.found m] => (.ok (.int (matchEnd m)), s)
    | .meth "group", [.found m] => (.ok (.str (matchText t m)), s)
    | .eq, [.int a, .int b] => (.ok (.bool (a = b)), s)
    | .sub, [.int a, .int b] => (.ok (.int (a - b)), s)
    | .sub, _ => (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), s)
    | .item, [.lexicon, .int k] =>
      let j := if k < 0 then k + acts.length else k
      if 0 ≤ j ∧ j < acts.length then (.ok (.item j.toNat), s) else (.error (.py (.indexError "list index out of range")), s)
    | .item, [.item k, .int 1] => match acts[k]? with
      | some (.value a) => (.ok (.user a), s)
      | some (.run _) => (.ok (.act k), s)
      | _ => (.ok .none, s)
    | .slice, [.str t, .int i, .none] => (.ok (.str (t.drop i.toNat)), s)
    | _, _ => (.error .fuel, s)
  next _ := raise .fuel
  unpack2 _ := raise .fuel
  truth o := match o with
    | .none => pure false
    | .bool b => pure b
    | _ => pure true
  isinst _ _ := pure false
  callable o _ := match o with | .act _ => true | _ => false
  text _ := raise .fuel
  decimal _ _ := raise .fuel
  format _ := raise .fuel
  excIs _ _ := false

/-- `scan(t)` for any matches the scanner gives, and any actions, which can raise and keep state: `runScan`. A match with an
end equal to the last one ends the scan; the action of a match is that of the phrase `lastindex`; the results that are not
`None` are in order; the rest is the text after the last match. An exception of an action goes out, with the state as the
action left it. That each match has a `lastindex` in the lexicon is an invariant of the pattern of `Scanner.__init__`: each
alternative is a group, the `i`th for the phrase `i`. -/
def ScanText : Prop :=
  ∀ (τ α : Type) (acts : List (Action τ α (Exn (SV α)))) (t : PStr) (ms : List Re.MatchR) (n : Nat) (s : τ), ms.length < n →
    (∀ m ∈ ms, ∃ l, m.lastindex = some l ∧ 1 ≤ l ∧ l ≤ acts.length) →
    let W := scanWorld acts t ms
    let r := scanP W n .me (.str t) ⟨s, [], .none⟩
    r.2.own = (runScan acts t ms 0 [] s).2 ∧
    r.1 = match (runScan acts t ms 0 [] s).1 with
      | .ok (l, rest) => .ok (.tuple [.list (l.map .user), .str rest])
      | .error e => .error e

theorem scan_pass {τ α : Type} (acts : List (Action τ α (Exn (SV α)))) (t : PStr) (ms0 : List Re.MatchR) (m : Re.MatchR)
    (ms : List Re.MatchR) (i : Nat) (r : List (SV α)) (s : τ) (c : Option Re.MatchR) (l : Nat) (hl : m.lastindex = some l)
    (h1 : 1 ≤ l) (h2 : l ≤ acts.length) :
    scanPass (scanWorld acts t ms0) .me .next (.int i, r) ⟨s, m :: ms, c⟩ =
      if matchEnd m = i then (.ok (.inr (.int i, r)), ⟨s, ms, c⟩) else
      match acts[l - 1]? with
      | some (.value a) => (.ok (.inl (.int (matchEnd m), r ++ [.user a])), ⟨s, ms, c⟩)
      | some (.run f) => match f m (matchText t m) s with
        | (.error e, s) => (.error e, ⟨s, ms, some m⟩)
        | (.ok a, s) => (.ok (.inl (.int (matchEnd m), r ++ (a.toList.map .user))), ⟨s, ms, some m⟩)
      | _ => (.ok (.inl (.int (matchEnd m), r)), ⟨s, ms, c⟩) := by
  have hlt : l - 1 < acts.length := by omega
  have e1 : (scanWorld acts t ms0).call .next [] ⟨s, m :: ms, c⟩ = (.ok (.found m), ⟨s, ms, c⟩) := rfl
  have e2 (x : SSt τ) : (scanWorld acts t ms0).truth (.found m) x = (.ok true, x) := rfl
  have e3 (x : SSt τ) : (scanWorld acts t ms0).op (.meth "end") [.found m] x = (.ok (.int (matchEnd m)), x) := rfl
  have e4 (a b : Int) (x : SSt τ) : eqB (scanWorld acts t ms0) (.int a) (.int b) x = (.ok (decide (a = b)), x) := rfl
  have e5 (x : SSt τ) : (scanWorld acts t ms0).getattr .me "lexicon" x = (.ok .lexicon, x) := rfl
  have e6 (x : SSt τ) : (scanWorld acts t ms0).getattr (.found m) "lastindex" x = (.ok (.int l), x) := by
    show ((pure (match m.lastindex with | some l => .int l | none => .none) : JM (SSt τ) (SV α) (SV α)) x) = _
    rw [hl]; rfl
  have e7 (x : SSt τ) : (scanWorld acts t ms0).op .sub [.int l, (scanWorld acts t ms0).int 1] x = (.ok (.int ((l : Int) - 1)), x) := rfl
  have e8 (x : SSt τ) : (scanWorld acts t ms0).op .item [.lexicon, .int ((l : Int) - 1)] x = (.ok (.item (l - 1)), x) := by
    show (if 0 ≤ (if (l : Int) - 1 < 0 then (l : Int) - 1 + acts.length else (l : Int) - 1) ∧
        (if (l : Int) - 1 < 0 then (l : Int) - 1 + acts.length else (l : Int) - 1) < acts.length then _ else _) = _
    rw [if_neg (show ¬((l : Int) - 1 < 0) by omega), if_pos (by omega), show ((l : Int) - 1).toNat = l - 1 by omega]
  have e9 (x : SSt τ) : (scanWorld acts t ms0).op .item [.item (l - 1), (scanWorld acts t ms0).int 1] x =
      match acts[l - 1]? with
      | some (.value a) => (.ok (.user a), x)
      | some (.run _) => (.ok (.act (l - 1)), x)
      | _ => (.ok .none, x) := rfl
  unfold scanPass
  simp only [bind_run, e1, e2, ite_true, e3, e4]
  by_cases he : matchEnd m = i
  · simp only [he, decide_true, ite_true, pure_run]
  · have he' : ¬((i : Int) = matchEnd m) := by omega
    simp only [he, he', decide_false, Bool.false_eq_true, ite_false, bind_run, e5, e6, e7, e8, e9]
    rw [List.getElem?_eq_getElem hlt]
    cases ha : acts[l - 1] with
    | none => rfl
    | value a => rfl
    | run f =>
      have e10 : (scanWorld acts t ms0).call (.act (l - 1)) [.me, .str (matchText t m)] ⟨s, ms, some m⟩ =
          match f m (matchText t m) s with
          | (.error e, o) => (.error e, ⟨o, ms, some m⟩)
          | (.ok a, o) => (.ok (match a with | some a => .user a | Option.none => .none), ⟨o, ms, some m⟩) := by
        show (match acts[l - 1]?, some m with
          | some (.run f), some m => _ | _, _ => _) = _
        rw [List.getElem?_eq_getElem hlt, ha]
      dsimp only
      simp only [ask, bind_run, show (scanWorld acts t ms0).callable (.act (l - 1)) ⟨s, ms, c⟩ = true from rfl, ite_true,
        show (scanWorld acts t ms0).setattr .me "match" (.found m) ⟨s, ms, c⟩ = (.ok (), ⟨s, ms, some m⟩) from rfl,
        show ∀ x : SSt τ, (scanWorld acts t ms0).op (.meth "group") [.found m] x = (.ok (.str (matchText t m)), x) from
          fun _ => rfl, e10]
      rcases f m (matchText t m) s with ⟨e | a, s'⟩
      · rfl
      · cases a with
        | none => simp only [Option.toList, List.map_nil, List.append_nil]; rfl
        | some a => rfl

theorem scan_loop {τ α : Type} (acts : List (Action τ α (Exn (SV α)))) (t : PStr) (ms0 : List Re.MatchR) :
    ∀ (ms : List Re.MatchR) (n : Nat) (i : Nat) (r : List α) (s : τ) (c : Option Re.MatchR), ms.length < n →
    (∀ m ∈ ms, ∃ l, m.lastindex = some l ∧ 1 ≤ l ∧ l ≤ acts.length) →
    ∃ rest c' i' r', whileX (scanPass (scanWorld acts t ms0) .me .next) n (.int i, r.map .user) ⟨s, ms, c⟩ =
      (match (runScan acts t ms i r s).1 with
        | .ok _ => .ok (.int (i' : Nat), r'.map .user)
        | .error e => .error e, ⟨(runScan acts t ms i r s).2, rest, c'⟩) ∧
      ∀ x, (runScan acts t ms i r s).1 = .ok x → x = (r', t.drop i')
  | [], n + 1, i, r, s, c, _, _ => ⟨[], c, i, r, rfl, fun x h => by simp only [runScan, Except.ok.injEq] at h; exact h.symm⟩
  | m :: ms, n + 1, i, r, s, c, hn, hm => by
    simp only [List.length_cons] at hn
    obtain ⟨l, hl, h1, h2⟩ := hm m (List.mem_cons_self ..)
    have hm' := fun m h => hm m (List.mem_cons_of_mem _ h)
    have ih := fun i r s c => scan_loop acts t ms0 ms n i r s c (by omega) hm'
    rw [whileX, bind_run, scan_pass acts t ms0 m ms i _ s c l hl h1 h2]
    unfold runScan
    rw [hl]
    by_cases he : matchEnd m = i
    · simp only [he, ite_true]
      exact ⟨ms, c, i, r, rfl, fun x h => by simp only [Except.ok.injEq] at h; exact h.symm⟩
    · simp only [he, ite_false, Option.getD_some]
      cases ha : acts[l - 1]? with
      | none => exact ih _ r s c
      | some a =>
        cases a with
        | none => exact ih _ r s c
        | value a =>
          have := ih (matchEnd m) (r ++ [a]) s c
          rw [List.map_append] at this
          exact this
        | run f =>
          dsimp only
          rcases f m (matchText t m) s with ⟨e | a, s'⟩
          · exact ⟨ms, some m, i, r, rfl, fun x h => by cases h⟩
          · have := ih (matchEnd m) (r ++ a.toList) s' (some m)
            rw [List.map_append] at this
            exact this
  | _, 0, _, _, _, _, h, _ => by omega

theorem scanText_proven : ScanText := by
  intro τ α acts t ms n s hn hm
  obtain ⟨rest, c, i, r, h, h'⟩ := scan_loop acts t ms ms n 0 [] s none hn hm
  dsimp only
  have run : scanP (scanWorld acts t ms) n .me (.str t) ⟨s, [], .none⟩ =
      (whileX (scanPass (scanWorld acts t ms) .me .next) n (.int (0 : Nat), ([] : List α).map .user) >>= fun v => do
        let rest ← (scanWorld acts t ms).op .slice [.str t, v.1, .none]
        return (scanWorld acts t ms).tuple [(scanWorld acts t ms).list v.2, rest] : JM (SSt τ) (SV α) (SV α)) ⟨s, ms, .none⟩ := rfl
  rw [run, bind_run, h]
  cases hr : (runScan acts t ms 0 [] s).1 with
  | error e => exact ⟨rfl, rfl⟩
  | ok x =>
    rw [h' x hr]
    exact ⟨rfl, rfl⟩

end
end PyLean.TextLibs.ReAny
