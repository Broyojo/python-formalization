import PyLean.TextLibs.Im.Pattern

/-! Lib/imaplib.py: what _get_response (:1274-1378) gives for the bytes that the server sends: its law of Im/Answer.lean in a world where _match finds what the patterns of Im/Pattern.lean find, and _get_line and read take their bytes from one stream -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### The world -/
def tagreSrc (pre : T) : T := cs "(?P<tag>" ++ (pre ++ cs "\\d+) (?P<type>[A-Z]+) (?P<data>.*)")
/-- The pattern of the tags that _connect makes, and the two that _mode_ascii makes; 256 is re.ASCII. -/
def tagreV (pre : T) : V := V.list [cls "re.compile", bytesV (tagreSrc pre), .int 256]
def literalV : V := patV ".*{(?P<size>\\d+)}$" 256
def statusV : V := patV "\\* (?P<data>\\d+) (?P<type>[A-Z-]+)( (?P<data2>.*))?" 256
/-- `cre.match(t)` -/
def found (pre : T) (cre : V) (t : T) : Option Groups :=
  if cre = tagreV pre then taggedR pre t else if cre = untaggedresponseP then untaggedR t else if cre = statusV then statusR t else if cre = continuationP then goOnR t
  else if cre = responsecodeP then codeR t else if cre = literalV then (literalR t).map fun d => [("size", some d)] else none
def upd (a : T → Option V) (n : T) (v : V) : T → Option V := fun m => if m = n then some v else a m
def optV (o : Option T) : V := match o with | some t => bytesV t | none => .none
def rawA (s : S) (n : String) : T := ((s.attrs (cs n)).bind rawOf).getD []
def listA' (s : S) (n : String) : List V := ((s.attrs (cs n)).bind V.members).getD []
/-- The line up to CR LF, and what follows -/
def cutLine (t : T) : Option (T × T) := match beyond Dot t with | _ :: r => if (upTo Dot t).getLast? = some 13 then some ((upTo Dot t).dropLast, r) else none | [] => none
/-- _match keeps what it finds in self.mo; _get_line and read take what they give from the stream; _append_untagged is told by its arguments in the order of the calls; _paren_depth is that of the module. -/
def wire (pre : T) : World := ⟨fun c s =>
  if c.fn = cs "self._match" then (match c.args with
    | [cre, d] => (match found pre cre ((rawOf d).getD []) with
      | some g => (.ok (.bool true), upd (upd s.attrs (cs "the groups") (dictV (g.map fun p => (st p.1, optV p.2)))) (cs ("self." ++ "mo")) (.obj 0))
      | none => (.ok (.bool false), upd s.attrs (cs ("self." ++ "mo")) .none))
    | _ => (.ok .none, s.attrs))
  else if c.fn = cs "group" then (match c.args with
    | [_, k] => (.ok ((((s.attrs (cs "the groups")).bind pairsOf).getD []).lookup k |>.getD .none), s.attrs)
    | _ => (.ok .none, s.attrs))
  else if c.fn = cs "self._get_line" then (match cutLine (rawA s "the stream") with
    | some (l, r) => (.ok (bytesV l), upd s.attrs (cs "the stream") (bytesV r))
    | none => (.error (abortX (if rawA s "the stream" = [] then cs "socket error: EOF" else cs "socket error: unterminated line: " ++ PyLean.TextLibs.Re.bytesRepr (upTo Dot (rawA s "the stream") ++ (beyond Dot (rawA s "the stream")).take 1))), s.attrs))
  else if c.fn = cs "self.read" then (match c.args with
    | [.int n] => (.ok (bytesV ((rawA s "the stream").take n.toNat)), upd s.attrs (cs "the stream") (bytesV ((rawA s "the stream").drop n.toNat)))
    | _ => (.ok .none, s.attrs))
  else if c.fn = cs "self._append_untagged" then (.ok .none, upd s.attrs (cs "the answers") (V.list (listA' s "the answers" ++ [Dt.tupleV c.args])))
  else if c.fn = cs "_paren_depth" then (match c.args with | [d, p] => ((parenDepth d p ⟨fun _ _ => (.ok .none, fun _ => none), fun _ _ => ([], none)⟩ s).1, s.attrs) | _ => (.ok .none, s.attrs))
  else (.ok .none, s.attrs), fun _ _ => ([], none)⟩

/-- The state of a connection with debug 0, whose server sends the stream -/
structure Wired (pre : T) (waits : List (V × V)) (stream : T) (told : List V) (s : S) : Prop where
  debug : s.attrs (cs ("self." ++ "debug")) = some (.int 0)
  enc : s.attrs (cs ("self." ++ "_encoding")) = some (st "ascii")
  tagre : s.attrs (cs ("self." ++ "tagre")) = some (tagreV pre)
  literal : s.attrs (cs ("self." ++ "Literal")) = some literalV
  status : s.attrs (cs ("self." ++ "Untagged_status")) = some statusV
  waits : s.attrs (cs ("self." ++ "tagged_commands")) = some (dictV waits)
  stream : s.attrs (cs "the stream") = some (bytesV stream)
  told : s.attrs (cs "the answers") = some (V.list told)
/-- What self.mo is after a search that found o -/
def Kept (o : Option Groups) (s : S) : Prop := match o with | none => s.attrs (cs ("self." ++ "mo")) = some .none | some g => s.attrs (cs ("self." ++ "mo")) = some (.obj 0) ∧ s.attrs (cs "the groups") = some (dictV (g.map fun p => (st p.1, optV p.2)))

theorem upd_ne {a n v m} (h : m ≠ n) : upd a n v m = a m := if_neg h
theorem upd_eq {a n v} : upd a n v n = some v := if_pos rfl
theorem upd_at {s : S} {a n v} (e : s.attrs = upd a n v) : s.attrs n = some v := by rw [e]; exact upd_eq
theorem put_attrs {s : S} {n v} : (s.put [(n, v)]).attrs = upd s.attrs n v := rfl
theorem upd_off {s : S} {a n v m} (e : s.attrs = upd a n v) (h : decide (m ≠ n) = true) : s.attrs m = a m := by rw [e]; exact upd_ne (of_decide_eq_true h)
theorem mapM_pairs : ∀ l : List (V × V), (l.map fun p => V.list [p.1, p.2]).mapM (fun p => match p with | .cons k (.cons v .nil) => some (k, v) | _ => none) = some l
  | [] => rfl
  | p :: l => by rw [List.map_cons, List.mapM_cons, mapM_pairs l]; rfl
theorem pairs_dict (l : List (V × V)) : pairsOf (dictV l) = some l := by
  unfold pairsOf dictV; dsimp only; rw [members_list]; exact mapM_pairs l

theorem im_eq {n v w} {s : S} (h : s.attrs (cs ("self." ++ n)) = some v) : im n w s = (.ok v, s) := by unfold im; rw [h]
theorem ifTrue {β : Type} {a b : M β} : ifV (.bool true) a b = a := by unfold ifV; rw [if_neg (by decide +kernel)]; rfl
theorem ifFalse {β : Type} {a b : M β} : ifV (.bool false) a b = b := by unfold ifV; rw [if_neg (by decide +kernel)]; rfl

section steps
variable {pre : T} {tc : List (V × V)} {str : T} {told : List V} {s : S}

/-- self._match(cre, d) -/
theorem step_match (h : Wired pre tc str told s) (cre : V) (d : T) : ∃ s', call "self._match" [cre, bytesV d] [] (wire pre) s = (.ok (.bool (found pre cre d).isSome), s') ∧ Wired pre tc str told s' ∧ Kept (found pre cre d) s' := by
  have key : ∀ x : Except X V × (T → Option V), x = (match found pre cre d with
      | some g => (.ok (.bool true), upd (upd s.attrs (cs "the groups") (dictV (g.map fun p => (st p.1, optV p.2)))) (cs ("self." ++ "mo")) (.obj 0))
      | none => (.ok (.bool false), upd s.attrs (cs ("self." ++ "mo")) .none)) →
      call "self._match" [cre, bytesV d] [] (wire pre) s = (x.1, ⟨x.2, s.log ++ [⟨cs "self._match", [cre, bytesV d], []⟩]⟩) := fun x e => by
    subst e; show World.call (wire pre) _ s = _; unfold World.call wire; dsimp only; rw [if_pos rfl]; rfl
  cases e : found pre cre d with
  | none =>
    rw [e] at key; rw [key (.ok (.bool false), upd s.attrs (cs ("self." ++ "mo")) .none) rfl]
    exact ⟨_, rfl, ⟨(upd_off rfl (by decide +kernel)).trans h.1, (upd_off rfl (by decide +kernel)).trans h.2, (upd_off rfl (by decide +kernel)).trans h.3, (upd_off rfl (by decide +kernel)).trans h.4, (upd_off rfl (by decide +kernel)).trans h.5, (upd_off rfl (by decide +kernel)).trans h.6, (upd_off rfl (by decide +kernel)).trans h.7, (upd_off rfl (by decide +kernel)).trans h.8⟩, (upd_at rfl : S.attrs _ _ = _)⟩
  | some g =>
    rw [e] at key; rw [key (.ok (.bool true), upd (upd s.attrs (cs "the groups") (dictV (g.map fun p => (st p.1, optV p.2)))) (cs ("self." ++ "mo")) (.obj 0)) rfl]
    exact ⟨_, rfl, ⟨(upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.1), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.2), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.3), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.4), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.5), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.6), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.7), (upd_off rfl (by decide +kernel)).trans ((upd_ne (by decide +kernel)).trans h.8)⟩, (upd_at rfl : S.attrs _ _ = _), (upd_off rfl (by decide +kernel) : S.attrs _ _ = _).trans upd_eq⟩
/-- self.mo.group(k) -/
theorem step_group (h : Wired pre tc str told s) {g : Groups} (m : Kept (some g) s) (k : String) :
    ∃ s', group k (wire pre) s = (.ok (((g.map fun p => (st p.1, optV p.2)).lookup (st k)).getD .none), s') ∧ Wired pre tc str told s' ∧ Kept (some g) s' := by
  unfold group; rw [bind_run, im_eq m.1, then_ok]
  refine ⟨⟨s.attrs, s.log ++ [⟨cs "group", [.obj 0, st k], []⟩]⟩, ?_, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, m⟩
  show World.call (wire pre) _ s = _
  unfold World.call wire; dsimp only; rw [if_neg (by decide +kernel), if_pos rfl, m.2]
  show ((.ok (((((some _).bind pairsOf).getD []).lookup _).getD _), _) : R V) = _
  rw [Option.bind_some, pairs_dict]; rfl
theorem cut_line {l r : T} (n : 10 ∉ l) : cutLine (l ++ 13 :: 10 :: r) = some (l, r) := by
  have q := (run_law Dot (l ++ 13 :: 10 :: r) (l ++ [13]) (10 :: r)).1 ⟨by simp, fun c m e => by subst e; simp at m; exact n m, fun c r' e => by cases e; exact fun z => z rfl⟩
  unfold cutLine; rw [show beyond Dot (l ++ 13 :: 10 :: r) = 10 :: r from q.2.symm, show upTo Dot (l ++ 13 :: 10 :: r) = l ++ [13] from q.1.symm]; simp
/-- self._get_line() -/
theorem step_line {l r : T} (n : 10 ∉ l) (h : Wired pre tc (l ++ 13 :: 10 :: r) told s) : ∃ s', call "self._get_line" [] [] (wire pre) s = (.ok (bytesV l), s') ∧ Wired pre tc r told s' := by
  have e : rawA s "the stream" = l ++ 13 :: 10 :: r := by unfold rawA; rw [h.7]; rfl
  refine ⟨⟨upd s.attrs (cs "the stream") (bytesV r), s.log ++ [⟨cs "self._get_line", [], []⟩]⟩, ?_, ?_⟩
  · show World.call (wire pre) _ s = _
    unfold World.call wire; dsimp only; rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl, e, cut_line n]
  · exact ⟨(upd_off rfl (by decide +kernel)).trans h.1, (upd_off rfl (by decide +kernel)).trans h.2, (upd_off rfl (by decide +kernel)).trans h.3, (upd_off rfl (by decide +kernel)).trans h.4, (upd_off rfl (by decide +kernel)).trans h.5, (upd_off rfl (by decide +kernel)).trans h.6, upd_at rfl, (upd_off rfl (by decide +kernel)).trans h.8⟩
/-- self.read(n) -/
theorem step_read {a r : T} (h : Wired pre tc (a ++ r) told s) : ∃ s', call "self.read" [.int a.length] [] (wire pre) s = (.ok (bytesV a), s') ∧ Wired pre tc r told s' := by
  have e : rawA s "the stream" = a ++ r := by unfold rawA; rw [h.7]; rfl
  refine ⟨⟨upd s.attrs (cs "the stream") (bytesV r), s.log ++ [⟨cs "self.read", [.int a.length], []⟩]⟩, ?_, ?_⟩
  · show World.call (wire pre) _ s = _
    unfold World.call wire; dsimp only; rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]; dsimp only; rw [e, Int.toNat_natCast, List.take_left, List.drop_left]
  · exact ⟨(upd_off rfl (by decide +kernel)).trans h.1, (upd_off rfl (by decide +kernel)).trans h.2, (upd_off rfl (by decide +kernel)).trans h.3, (upd_off rfl (by decide +kernel)).trans h.4, (upd_off rfl (by decide +kernel)).trans h.5, (upd_off rfl (by decide +kernel)).trans h.6, upd_at rfl, (upd_off rfl (by decide +kernel)).trans h.8⟩
/-- self._append_untagged(typ, dat) -/
theorem step_tell (h : Wired pre tc str told s) (a b : V) : ∃ s', call "self._append_untagged" [a, b] [] (wire pre) s = (.ok .none, s') ∧ Wired pre tc str (told ++ [Dt.tupleV [a, b]]) s' := by
  have e : listA' s "the answers" = told := by unfold listA'; rw [h.8, Option.bind_some, members_list]; rfl
  refine ⟨⟨upd s.attrs (cs "the answers") (V.list (told ++ [Dt.tupleV [a, b]])), s.log ++ [⟨cs "self._append_untagged", [a, b], []⟩]⟩, ?_, ?_⟩
  · show World.call (wire pre) _ s = _
    unfold World.call wire; dsimp only
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl, e]
  · exact ⟨(upd_off rfl (by decide +kernel)).trans h.1, (upd_off rfl (by decide +kernel)).trans h.2, (upd_off rfl (by decide +kernel)).trans h.3, (upd_off rfl (by decide +kernel)).trans h.4, (upd_off rfl (by decide +kernel)).trans h.5, (upd_off rfl (by decide +kernel)).trans h.6, (upd_off rfl (by decide +kernel)).trans h.7, upd_at rfl⟩
/-- The depth behind a line: that before it, and the ( less the ) outside of quoted strings -/
def DepthIs (t : T) (p p' : Int) : Prop := ∀ u, NoQuotes t u → p' = p + u.count 40 - u.count 41
theorem depth_run {t p p' w} {s : S} (d : DepthIs t p p') : parenDepth (bytesV t) (.int p) w s = (.ok (.int p'), s) := by
  have := d _ (noQuotes_iff.2 rfl)
  subst this; rfl
theorem step_depth (h : Wired pre tc str told s) {t p p'} (d : DepthIs t p p') : ∃ s', call "_paren_depth" [bytesV t, .int p] [] (wire pre) s = (.ok (.int p'), s') ∧ Wired pre tc str told s' := by
  refine ⟨⟨s.attrs, s.log ++ [⟨cs "_paren_depth", [bytesV t, .int p], []⟩]⟩, ?_, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩
  show World.call (wire pre) _ s = _
  unfold World.call wire; dsimp only
  rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]; dsimp only; rw [depth_run d]
end steps

/-! ### Values -/
theorem ifBytes {β : Type} {t : T} {a b : M β} : ifV (bytesV t) a b = if t = [] then b else a := by
  unfold ifV; rw [if_neg fun h => by rcases h with h | h <;> (injection h with h1 _; exact absurd h1 (by decide +kernel))]
  cases t <;> rfl
theorem eq_bytes {t u : T} {w} {s : S} : eqRaw (bytesV t) (bytesV u) w s = (.ok (.bool (decide (t = u))), s) := rfl
theorem ifNone {β : Type} {a b : M β} : ifV .none a b = b := by unfold ifV; rw [if_neg (by decide +kernel)]; rfl
theorem look1 {k : String} {v : V} {l} : ((st k, v) :: l).lookup (st k) = some v := by rw [List.lookup_cons]; simp
theorem look2 {k k' : String} {v : V} {l} (h : (st k' == st k) = false) : ((st k, v) :: l).lookup (st k') = l.lookup (st k') := by rw [List.lookup_cons, h]
theorem dataType : (st "data" == st "type") = false := by decide +kernel
theorem typeTag : (st "type" == st "tag") = false := by decide +kernel
theorem dataTag : (st "data" == st "tag") = false := by decide +kernel
theorem typeData : (st "type" == st "data") = false := by decide +kernel
theorem data2Data : (st "data2" == st "data") = false := by decide +kernel
theorem data2Type : (st "data2" == st "type") = false := by decide +kernel
macro "groups!" : tactic => `(tactic| simp only [List.map_cons, List.map_nil, look1, look2 dataType, look2 typeTag, look2 dataTag, look2 typeData, look2 data2Data, look2 data2Type, Option.getD_some, optV])
def blanks (k : Nat) : T := (List.replicate k [13, 10]).flatten

section runs
variable {pre : T} {tc : List (V × V)} {str : T} {told : List V} {s : S}
theorem dbg_off {β : Type} (h : Wired pre tc str told s) {n : Nat} (k : 0 < n) {a b : M β} : dbg n a b (wire pre) s = b (wire pre) s := by
  unfold dbg; rw [bind_run, im_eq h.1, then_ok, bind_run]
  have : cmpM .ge (V.int 0) (.int n) (wire pre) s = (.ok (.bool false), s) := by
    show ((.ok (.bool (decide ((0 : Int) ≥ (n : Int)))), s) : R V) = _
    rw [decide_eq_false (by omega)]
  rw [this, then_ok, ifFalse]
theorem say_off (h : Wired pre tc str told s) {n : Nat} (k : 0 < n) {m : M V} : say n m (wire pre) s = (.ok .none, s) := dbg_off h k
/-- str(self.mo.group(k), self._encoding) -/
theorem step_word (h : Wired pre tc str told s) {g : Groups} (m : Kept (some g) s) (k : String) {t : T} (e : ((g.map fun p => (st p.1, optV p.2)).lookup (st k)).getD .none = bytesV t) (q : ∀ c ∈ t, c < 128) :
    ∃ s', word k (wire pre) s = (.ok t, s') ∧ Wired pre tc str told s' ∧ Kept (some g) s' := by
  obtain ⟨s1, r1, h1, m1⟩ := step_group h m k
  refine ⟨s1, ?_, h1, m1⟩
  unfold word; rw [bind_run, r1, then_ok, bind_run, im_eq h1.2, then_ok, bind_run, e]
  have : strIn (bytesV t) (st "ascii") (wire pre) s1 = (.ok (.str t), s1) := (strIn_iff.1 ⟨fun u e => ⟨fun t' e' => ⟨fun _ => (by rcases raw_iff.1 e' with e' | e' <;> cases e'; rfl), fun n => absurd ⟨.inl rfl, by rcases raw_iff.1 e' with e' | e' <;> cases e'; exact q⟩ n⟩, fun e' => by cases e'⟩, fun e => by cases e⟩).symm
  rw [this, then_ok]; rfl
theorem skip_run {l r : T} {p : Int} (n10 : 10 ∉ l) (e : l = [] → p ≤ 0) : ∀ k n d (s : S), (k = 0 → d = l) → (0 < k → d = []) → (k = 0 ∨ 0 < p) → k < n →
    (0 < k → Wired pre tc (blanks (k - 1) ++ (l ++ 13 :: 10 :: r)) told s) → (k = 0 → Wired pre tc r told s) →
    ∃ s', skipIn (.int p) n (bytesV d) (wire pre) s = (.ok (bytesV l), s') ∧ Wired pre tc r told s'
  | 0, n + 1, d, s, h0, _, _, _, _, w0 => by
    cases h0 rfl
    refine ⟨s, ?_, w0 rfl⟩
    unfold skipIn; rw [bind_run, eq_bytes, then_ok]
    by_cases z : l = []
    · rw [decide_eq_true z, ifTrue, bind_run]
      have : cmpM .gt (V.int p) (.int 0) (wire pre) s = (.ok (.bool false), s) := by
        show ((.ok (.bool (decide (p > 0))), s) : R V) = _
        rw [decide_eq_false (by have := e z; omega)]
      rw [this, then_ok, ifFalse]; rfl
    · rw [decide_eq_false z, ifFalse]; rfl
  | k + 1, n + 1, d, s, _, h1, hp, hn, w1, _ => by
    cases h1 (by omega)
    have pp : 0 < p := hp.resolve_left (by omega)
    unfold skipIn; rw [bind_run, eq_bytes, then_ok, decide_eq_true rfl, ifTrue, bind_run]
    have : cmpM .gt (V.int p) (.int 0) (wire pre) s = (.ok (.bool true), s) := by
      show ((.ok (.bool (decide (p > 0))), s) : R V) = _
      rw [decide_eq_true pp]
    rw [this, then_ok, ifTrue, bind_run]
    have w := w1 (by omega)
    cases k with
    | zero =>
      obtain ⟨s1, r1, h⟩ := step_line n10 (show Wired pre tc (l ++ 13 :: 10 :: r) told s from w)
      rw [show readLine (wire pre) s = _ from r1, then_ok]
      exact skip_run n10 e 0 n l s1 (fun _ => rfl) (fun h => absurd h (by omega)) (.inl rfl) (by omega) (fun h => absurd h (by omega)) fun _ => h
    | succ k =>
      obtain ⟨s1, r1, h⟩ := step_line (l := []) (by simp) (show Wired pre tc ([] ++ 13 :: 10 :: (blanks k ++ (l ++ 13 :: 10 :: r))) told s from w)
      rw [show readLine (wire pre) s = _ from r1, then_ok]
      exact skip_run n10 e (k + 1) n [] s1 (fun h => absurd h (by omega)) (fun _ => rfl) (.inr pp) (by omega) (fun _ => h) fun h => absurd h (by omega)

/-- What a line that ends with the length of a literal brings with it: the bytes of this length, then blank lines (only while a parenthesis is open), then the next line, which goes on in the same way. pairs are the lines with their literals, last is the line without one. -/
inductive Chain : T → Int → T → List (T × T) → T → T → Prop
  | stop {dat p str} : LiteralIs dat none → Chain dat p str [] dat str
  | step {dat p p' d data k line str pairs last str'} : LiteralIs dat (some [("size", some d)]) → d.length ≤ 4300 → data.length = valueOf d → DepthIs dat p p' → 10 ∉ line → (k = 0 ∨ 0 < p') → (line = [] → p' ≤ 0) →
      Chain line p' str pairs last str' → Chain dat p (data ++ (blanks k ++ (line ++ 13 :: 10 :: str))) ((dat, data) :: pairs) last str'
def toldAs (ty : T) (d : V) : V := Dt.tupleV [.str ty, d]
def pairV (p : T × T) : V := Dt.tupleV [bytesV p.1, bytesV p.2]
theorem blanks_len (k : Nat) : (blanks k).length = 2 * k := by unfold blanks; induction k with | zero => rfl | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega
theorem chain_run {ty dat : T} {p : Int} {str str' : T} {pairs : List (T × T)} {last : T} (c : Chain dat p str pairs last str') : ∀ (n : Nat) (told : List V) (s : S), Wired pre tc str told s → str.length < n →
    ∃ s', pieces2 ty n (bytesV dat) (.int p) (wire pre) s = (.ok (bytesV last), s') ∧ Wired pre tc str' (told ++ pairs.map fun q => toldAs ty (pairV q)) s' := by
  have look : ∀ t, found pre literalV t = (literalR t).map fun d => [("size", some d)] := fun t => by
    unfold found
    rw [if_neg fun h => ?_, if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
    have : (rawOf (bytesV (cs ".*{(?P<size>\\d+)}$"))) = rawOf (bytesV (tagreSrc pre)) := by injection h with _ h; injection h with h _; rw [h]
    injection this with this
    injection this with h1 _; exact absurd h1 (by decide +kernel)
  induction c with
  | @stop dat p str l =>
    intro n told s w hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s1, r1, h1, _⟩ := step_match w literalV dat
    refine ⟨s1, ?_, by simpa using h1⟩
    unfold pieces2; rw [bind_run, im_eq w.4, then_ok, bind_run, r1, then_ok, look, ← literal_is.1 l]; exact congrFun (congrFun ifFalse _) _
  | @step dat p p' d data k line str pairs last str' l hd hv dp n10 k0 e0 _ ih =>
    intro n told s w hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s1, r1, h1, m1⟩ := step_match w literalV dat
    rw [look, ← literal_is.1 l] at r1 m1
    obtain ⟨s2, r2, h2, m2⟩ := step_group h1 m1 "size"
    have dig : d ≠ [] ∧ ∀ c ∈ d, Digit c := by
      have q := literal_is.1 l
      cases z : literalR dat with
      | none => rw [z] at q; cases q
      | some x => rw [z] at q; cases q; obtain ⟨_, _, _, _, a, b, _⟩ := literalR_iff.1 z; exact ⟨a, b⟩
    have int : intOf (bytesV d) (wire pre) s2 = (.ok (.int data.length), s2) := by
      refine (intOf_iff.1 ⟨fun t e => ?_, fun e => ?_⟩).symm
      · obtain ⟨e, _⟩ := Option.filter_eq_some_iff.1 e
        cases e
        exact ⟨fun h => absurd h (by omega), fun _ => by rw [hv]⟩
      · rw [show rawOf (bytesV d) = some d from rfl, Option.filter_some, if_pos (decide_eq_true ⟨dig.1, fun c q => dig.2 c q⟩)] at e; cases e
    obtain ⟨s3, r3, h3⟩ := step_read h2
    obtain ⟨s4, r4, h4⟩ := step_tell h3 (.str ty) (Dt.tupleV [bytesV dat, bytesV data])
    obtain ⟨s5, r5, h5⟩ := step_depth h4 dp
    have len : (blanks k).length = 2 * k := blanks_len k
    simp only [List.length_append, List.length_cons] at hn
    have next : ∃ s6 d1, readLine (wire pre) s5 = (.ok (bytesV d1), s6) ∧ (k = 0 → d1 = line) ∧ (0 < k → d1 = []) ∧ (0 < k → Wired pre tc (blanks (k - 1) ++ (line ++ 13 :: 10 :: str)) (told ++ [toldAs ty (pairV (dat, data))]) s6) ∧ (k = 0 → Wired pre tc str (told ++ [toldAs ty (pairV (dat, data))]) s6) := by
      cases k with
      | zero => obtain ⟨s6, r6, h6⟩ := step_line n10 (show Wired pre tc (line ++ 13 :: 10 :: str) _ s5 from h5); exact ⟨s6, line, r6, fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => h6⟩
      | succ k => obtain ⟨s6, r6, h6⟩ := step_line (l := []) (by simp) (show Wired pre tc ([] ++ 13 :: 10 :: (blanks k ++ (line ++ 13 :: 10 :: str))) _ s5 from h5); exact ⟨s6, [], r6, fun h => absurd h (by omega), fun _ => rfl, fun _ => h6, fun h => absurd h (by omega)⟩
    obtain ⟨s6, d1, r6, a1, a2, a3, a4⟩ := next
    obtain ⟨s7, r7, h7⟩ := skip_run (pre := pre) (tc := tc) n10 e0 k n d1 s6 a1 a2 k0 (by omega) a3 a4
    obtain ⟨s8, r8, h8⟩ := ih n _ s7 h7 (by omega)
    refine ⟨s8, ?_, by simpa [List.append_assoc] using h8⟩
    unfold pieces2; rw [bind_run, im_eq w.4, then_ok, bind_run, r1, then_ok, show (some [("size", some d)] : Option Groups).isSome = true from rfl, ifTrue]
    rw [bind_run, r2, then_ok, bind_run]
    rw [show ((([("size", some d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "size")).getD .none = bytesV d by groups!, int, then_ok]
    rw [bind_run, say_off h2 (by omega), then_ok, bind_run, r3, then_ok, bind_run, r4, then_ok, bind_run, r5, then_ok, bind_run, r6, then_ok, bind_run, r7, then_ok]
    exact r8
end runs

/-! ### _get_response -/
section response
variable {pre : T} {tc : List (V × V)} {str : T} {told : List V} {s : S}
theorem found_tag (t : T) : found pre (tagreV pre) t = taggedR pre t := if_pos rfl
theorem not_tag {src : String} {f : Int} (h : decide ((cs src).take 2 = cs "(?") = false) : patV src f ≠ tagreV pre := fun q => by
  injection q with _ q; injection q with q _
  have : rawOf (bytesV (cs src)) = rawOf (bytesV (tagreSrc pre)) := by rw [q]
  replace this : cs src = tagreSrc pre := Option.some.inj this
  rw [this] at h; exact absurd rfl (of_decide_eq_false h)
theorem found_untagged (t : T) : found pre untaggedresponseP t = untaggedR t := by
  have h : untaggedresponseP ≠ tagreV pre := not_tag (by decide +kernel)
  unfold found; rw [if_neg h, if_pos rfl]
theorem found_status (t : T) : found pre statusV t = statusR t := by
  have h : statusV ≠ tagreV pre := not_tag (by decide +kernel)
  unfold found; rw [if_neg h, if_neg (by decide +kernel), if_pos rfl]
theorem found_goOn (t : T) : found pre continuationP t = goOnR t := by
  have h : continuationP ≠ tagreV pre := not_tag (by decide +kernel)
  unfold found; rw [if_neg h, if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
theorem found_code (t : T) : found pre responsecodeP t = codeR t := by
  have h : responsecodeP ≠ tagreV pre := not_tag (by decide +kernel)
  unfold found; rw [if_neg h, if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
theorem upTo_mem {P : Nat → Prop} [DecidablePred P] {t : T} : ∀ c ∈ upTo P t, P c := ((run_law P t _ _).2 ⟨rfl, rfl⟩).2.1
theorem small {ty : T} (h : ∀ c ∈ ty, TypeC c) : ∀ c ∈ ty, c < 128 := fun c m => by have := h c m; unfold TypeC at this; omega

/-- For OK, NO and BAD a code in brackets at the start of the data is a response of its own. -/
def Codes (ty dat : T) (l : List V) : Prop := (ty = cs "OK" ∨ ty = cs "NO" ∨ ty = cs "BAD" → (∀ t d, CodeIs dat (some [("type", some t), ("data", d)]) → l = [toldAs t (optV d)]) ∧ (CodeIs dat none → l = [])) ∧
  (¬(ty = cs "OK" ∨ ty = cs "NO" ∨ ty = cs "BAD") → l = [])
/-- The answer is v, and then these tags wait, this is left of the stream, and these responses were kept. -/
def Gives (y : R V) (pre : T) (v : V) (tc : List (V × V)) (str : T) (told : List V) : Prop := ∃ s', y = (.ok v, s') ∧ Wired pre tc str told s'
theorem code_shape {t g} (h : codeR t = some g) : ∃ ty d, g = [("type", some ty), ("data", d)] ∧ ∀ c ∈ ty, TypeC c := by
  unfold codeR behind some1 at h; split at h
  · dsimp only at h; split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, _, rfl, upTo_mem⟩
      · split at h
        · cases z : lastClose (upTo Dot ((beyond TypeC (List.drop (cs "[").length t)).drop [32].length)) with
          | none => rw [z] at h; cases h
          | some u => rw [z] at h; cases h; exact ⟨_, _, rfl, upTo_mem⟩
        · cases h
  · cases h
/-- What follows the first match: the code, the debug line that is not written, and the answer -/
theorem tail_run (h : Wired pre tc str told s) {ty dat resp : T} {l : List V} (c : Codes ty dat l) :
    Gives ((do let typ ← bracket ty (bytesV dat); let _ ← badNews typ (bytesV dat); return bytesV resp : M V) (wire pre) s) pre (bytesV resp) tc str (told ++ l) := by
  have fin : ∀ {t : T} {l' : List V} {s1 : S}, Wired pre tc str (told ++ l') s1 → (do let _ ← badNews t (bytesV dat); return bytesV resp : M V) (wire pre) s1 = (.ok (bytesV resp), s1) := fun w => by
    rw [bind_run]; unfold badNews; rw [dbg_off w (by omega)]; rfl
  rw [bind_run]; unfold bracket
  by_cases q : ty = cs "OK" ∨ ty = cs "NO" ∨ ty = cs "BAD"
  · rw [if_pos q, bind_run]
    obtain ⟨s1, r1, h1, m1⟩ := step_match h responsecodeP dat
    rw [r1, then_ok, found_code]; rw [found_code] at m1
    cases z : codeR dat with
    | none =>
      cases (c.1 q).2 (code_is.2 z.symm)
      rw [show (none : Option Groups).isSome = false from rfl, ifFalse, pure_run, then_ok]
      exact ⟨s1, fin (l' := []) (by simpa using h1), by simpa using h1⟩
    | some g =>
      obtain ⟨t, d, rfl, tt⟩ := code_shape z
      cases (c.1 q).1 t d (code_is.2 z.symm)
      rw [z] at m1
      rw [show ((some [("type", some t), ("data", d)] : Option Groups)).isSome = true from rfl, ifTrue]
      obtain ⟨s2, r2, h2, m2⟩ := step_word h1 m1 "type" (t := t) (by groups!) (small tt)
      obtain ⟨s3, r3, h3, _⟩ := step_group h2 m2 "data"
      obtain ⟨s4, r4, h4⟩ := step_tell h3 (.str t) (optV d)
      refine ⟨s4, ?_, h4⟩
      rw [bind_run, r2, then_ok, bind_run, r3, then_ok, bind_run]
      rw [show ((([("type", some t), ("data", d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data")).getD .none = optV d by groups!, r4, then_ok, pure_run, then_ok]
      exact fin h4
  · rw [if_neg q, pure_run, then_ok, c.2 q]
    exact ⟨s, fin (l' := []) (by simpa using h), by simpa using h⟩

/-- pre are the letters of the connection, from A to P as Int2AP gives them; line is the first line that is not blank, after k blank ones, and rest is what the server sends behind it. -/
def ReadsLaw (p : Nat → Option V → M V) : Prop := ∀ (pre : T) (tc : List (V × V)) (told : List V) (s : S) (k : Nat) (line rest : T) (n : Nat), (∀ c ∈ pre, 65 ≤ c ∧ c ≤ 80) → line ≠ [] → 10 ∉ line →
  Wired pre tc (blanks k ++ (line ++ 13 :: 10 :: rest)) told s → k + rest.length + 1 < n → ∀ y, y = p n none (wire pre) s →
  -- the end of a command
  (∀ tag ty d, TaggedIs pre line (some [("tag", some tag), ("type", some ty), ("data", some d)]) →
    (∀ a old b l, tc = a ++ (bytesV tag, old) :: b → (∀ q ∈ a, q.1 ≠ bytesV tag) → Codes ty d l → Gives y pre (bytesV line) (a ++ (bytesV tag, Dt.tupleV [.str ty, V.list [bytesV d]]) :: b) rest (told ++ l)) ∧
    ((∀ q ∈ tc, q.1 ≠ bytesV tag) → y.1 = .error (abortX (cs "unexpected tagged response: " ++ PyLean.TextLibs.Re.bytesRepr line)))) ∧
  (TaggedIs pre line none →
    -- an untagged response
    (∀ ty d pairs last rest' l, UntaggedIs line (some [("type", some ty), ("data", d)]) → Chain (d.getD []) 0 rest pairs last rest' → Codes ty last l →
      Gives y pre (bytesV line) tc rest' (told ++ (pairs.map (fun q => toldAs ty (pairV q)) ++ [toldAs ty (bytesV last)]) ++ l)) ∧
    (UntaggedIs line none →
      -- a status response: a number, the type, more data
      (∀ num ty d2 dat pairs last rest' l, StatusIs line (some [("data", some num), ("type", some ty), ("data2", d2)]) → (d2.getD [] = [] → dat = num) → (d2.getD [] ≠ [] → dat = num ++ 32 :: d2.getD []) → Chain dat 0 rest pairs last rest' → Codes ty last l →
        Gives y pre (bytesV line) tc rest' (told ++ (pairs.map (fun q => toldAs ty (pairV q)) ++ [toldAs ty (bytesV last)]) ++ l)) ∧
      (StatusIs line none →
        -- the server is ready for more
        (∀ d, GoOnIs line (some [("data", d)]) → Gives y pre .none tc rest told ∧ y.2.attrs (cs "self.continuation_response") = some (optV d)) ∧
        (GoOnIs line none → y.1 = .error (abortX (cs "unexpected response: " ++ PyLean.TextLibs.Re.bytesRepr line))))))

theorem first_run {k n : Nat} {line rest : T} (n0 : line ≠ []) (n10 : 10 ∉ line) (w : Wired pre tc (blanks k ++ (line ++ 13 :: 10 :: rest)) told s) (hn : k < n) :
    ∃ s', (do skipBlank n (← firstLine (.bool false)) : M V) (wire pre) s = (.ok (bytesV line), s') ∧ Wired pre tc rest told s' := by
  have next : ∀ k (s : S), Wired pre tc (blanks k ++ (line ++ 13 :: 10 :: rest)) told s → ∃ s1 d, readLine (wire pre) s = (.ok (bytesV d), s1) ∧
      ((k = 0 ∧ d = line ∧ Wired pre tc rest told s1) ∨ ∃ j, k = j + 1 ∧ d = [] ∧ Wired pre tc (blanks j ++ (line ++ 13 :: 10 :: rest)) told s1) := fun k s w => by
    cases k with
    | zero => obtain ⟨s1, r, h⟩ := step_line n10 (show Wired pre tc (line ++ 13 :: 10 :: rest) told s from w); exact ⟨s1, line, r, .inl ⟨rfl, rfl, h⟩⟩
    | succ j => obtain ⟨s1, r, h⟩ := step_line (l := []) (by simp) (show Wired pre tc ([] ++ 13 :: 10 :: (blanks j ++ (line ++ 13 :: 10 :: rest))) told s from w); exact ⟨s1, [], r, .inr ⟨j, rfl, rfl, h⟩⟩
  have go : ∀ n k d (s : S), k < n + 1 → ((k = 0 ∧ d = line ∧ Wired pre tc rest told s) ∨ ∃ j, k = j + 1 ∧ d = [] ∧ Wired pre tc (blanks j ++ (line ++ 13 :: 10 :: rest)) told s) →
      ∃ s', skipBlank (n + 1) (bytesV d) (wire pre) s = (.ok (bytesV line), s') ∧ Wired pre tc rest told s' := by
    intro n
    induction n with
    | zero =>
      intro k d s hk q
      rcases q with ⟨_, rfl, h⟩ | ⟨j, e, _⟩
      · refine ⟨s, ?_, h⟩; unfold skipBlank; rw [bind_run, eq_bytes, then_ok, decide_eq_false n0, ifFalse]; rfl
      · omega
    | succ n ih =>
      intro k d s hk q
      rcases q with ⟨_, rfl, h⟩ | ⟨j, e, rfl, h⟩
      · refine ⟨s, ?_, h⟩; unfold skipBlank; rw [bind_run, eq_bytes, then_ok, decide_eq_false n0, ifFalse]; rfl
      · obtain ⟨s1, d1, r, q⟩ := next j s h
        obtain ⟨s2, r2, h2⟩ := ih j d1 s1 (by omega) q
        refine ⟨s2, ?_, h2⟩
        unfold skipBlank; rw [bind_run, eq_bytes, then_ok, decide_eq_true rfl, ifTrue, bind_run, r, then_ok, r2]
  obtain ⟨s1, d1, r, q⟩ := next k s w
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s2, r2, h2⟩ := go m k d1 s1 hn q
  refine ⟨s2, ?_, h2⟩
  rw [bind_run]; unfold firstLine; rw [if_pos rfl, r, then_ok, r2]
theorem leaf_eq {a b : V} (h : Dt.Ut.numQ b = none) (hb : ∀ c m, b ≠ .cons c m) : Dt.Ut.KeyEq a b → a = b := by
  unfold Dt.Ut.KeyEq; split
  · exact absurd rfl (hb _ _)
  · rintro (e | ⟨q, _, e⟩); exact e; rw [h] at e; cases e
theorem key_refl : ∀ v : V, Dt.Ut.KeyEq v v
  | .cons a l => by unfold Dt.Ut.KeyEq; exact ⟨key_refl a, key_refl l⟩
  | .none | .bool _ | .int _ | .str _ | .obj _ | .meth _ | .nil | .dict _ => by unfold Dt.Ut.KeyEq; exact .inl rfl
theorem same_bytes {s : S} {q : V} {t : T} : Dt.Ut.KeyEq (keyText s q) (keyText s (bytesV t)) ↔ q = bytesV t := by
  have key : ∀ x : V, Dt.Ut.KeyEq x (bytesV t) → x = bytesV t := fun x h => by
    replace h : Dt.Ut.KeyEq x (.cons (.meth (cs "bytes")) (.cons (.str t) .nil)) := h
    show x = .cons (.meth (cs "bytes")) (.cons (.str t) .nil)
    cases x with
    | cons a l =>
      unfold Dt.Ut.KeyEq at h; obtain ⟨h1, h2⟩ := h
      rw [leaf_eq rfl (by intro _ _ e; cases e) h1]
      cases l with
      | cons b m => unfold Dt.Ut.KeyEq at h2; obtain ⟨h2, h3⟩ := h2; rw [leaf_eq rfl (by intro _ _ e; cases e) h2, leaf_eq rfl (by intro _ _ e; cases e) h3]
      | _ => unfold Dt.Ut.KeyEq at h2; rcases h2 with e | ⟨q, _, e⟩; cases e; replace e : (Option.none : Option Rat) = some q := e; cases e
    | _ => unfold Dt.Ut.KeyEq at h; rcases h with e | ⟨q, _, e⟩; exact e; replace e : (Option.none : Option Rat) = some q := e; cases e
  constructor
  · intro h; replace h : keyText s q = bytesV t := key _ h
    unfold keyText at h; split at h
    · split at h
      · cases h
      · exact h
    · exact h
  · rintro rfl; exact key_refl _
theorem hashed_run (w : Wired pre tc str told s) (t : T) : hashedD ("self." ++ "tagged_commands") (whichD ("self." ++ "tagged_commands") s) (bytesV t) (wire pre) s = (.ok tc, s) := by
  unfold hashedD; rw [bind_run, show hashAs "dict key" (bytesV t) (wire pre) s = (.ok .none, s) from rfl, then_ok]
  unfold pairsD placeD; rw [if_pos rfl, w.6]; show (match pairsOf (dictV tc) with | some l => _ | none => _) = _; rw [pairs_dict]
theorem loaded_run (w : Wired pre tc str told s) : loaded "tagged_commands" (wire pre) s = (.ok (whichD ("self." ++ "tagged_commands") s), s) := by unfold loaded; rw [bind_run, im_eq w.6, then_ok]; rfl
theorem write_run {p l w s} : writeD p (whichD p s) l w s = (.ok .none, s.put [(cs p, dictV l)]) := by unfold writeD placeD; rw [if_pos rfl]
theorem abort_run {lead : String} {t : T} {w} : abortWith lead (bytesV t) w s = (.error (abortX (cs lead ++ PyLean.TextLibs.Re.bytesRepr t)), s) := by
  have r : reprV (bytesV t) w s = (.ok (PyLean.TextLibs.Re.bytesRepr t), s) := by
    unfold reprV reprN; rw [show rawOf (bytesV t) = some t from rfl]; show ((pure (if bytesV t = bytesV t then _ else _) : M T) w s) = _; rw [if_pos rfl]; rfl
  have p : Dt.pctM reprV (bytesV t) = reprV (bytesV t) := by funext w s; show Dt.pctOne reprV (bytesV t) w s = _; unfold Dt.pctOne; rw [show Dt.tupleOf (bytesV t) = none from if_neg (by decide +kernel)]
  unfold abortWith; rw [bind_run, p, r]; rfl
theorem tagged_shape {t g} (h : taggedR pre t = some g) : ∃ tag ty d, g = [("tag", some tag), ("type", some ty), ("data", some d)] ∧ ∀ c ∈ ty, Upper c := by
  unfold taggedR behind some1 at h; split at h
  · dsimp only at h; split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h; exact ⟨_, _, _, rfl, upTo_mem⟩
          · cases h
      · cases h
  · cases h
theorem untagged_shape {t g} (h : untaggedR t = some g) : ∃ ty d, g = [("type", some ty), ("data", d)] ∧ ∀ c ∈ ty, TypeC c := by
  unfold untaggedR behind some1 at h; split at h
  · dsimp only at h; split at h
    · cases h
    · cases h; exact ⟨_, _, rfl, upTo_mem⟩
  · cases h
theorem status_shape {t g} (h : statusR t = some g) : ∃ num ty d, g = [("data", some num), ("type", some ty), ("data2", d)] ∧ ∀ c ∈ ty, TypeC c := by
  unfold statusR behind some1 at h; split at h
  · dsimp only at h; split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨_, _, _, rfl, upTo_mem⟩
      · cases h
  · cases h
theorem goOn_shape {t g} (h : goOnR t = some g) : ∃ d, g = [("data", d)] := by
  unfold goOnR behind at h; split at h <;> cases h; exact ⟨_, rfl⟩
theorem none_empty {d : Option T} : noneToEmpty (optV d) = bytesV (d.getD []) := by cases d <;> rfl
/-- The part of untaggedLine behind the choice of the data -/
theorem pieces_run (w : Wired pre tc str told s) {ty dat last rest' : T} {pairs : List (T × T)} {n : Nat} (c : Chain dat 0 str pairs last rest') (hn : str.length < n) :
    ∃ s', (do let dat ← pieces2 ty n (bytesV dat) (.int 0); let _ ← call "self._append_untagged" [.str ty, dat]; return some (ty, dat) : M (Option (T × V))) (wire pre) s = (.ok (some (ty, bytesV last)), s') ∧
      Wired pre tc rest' (told ++ (pairs.map (fun q => toldAs ty (pairV q)) ++ [toldAs ty (bytesV last)])) s' := by
  obtain ⟨s1, r1, h1⟩ := chain_run (ty := ty) c n told s w hn
  obtain ⟨s2, r2, h2⟩ := step_tell h1 (.str ty) (bytesV last)
  refine ⟨s2, ?_, by simpa [List.append_assoc, toldAs] using h2⟩
  rw [bind_run, r1, then_ok, bind_run, r2]; rfl
theorem add_bytes {a b : T} {w} : addM (bytesV a) (bytesV b) w s = (.ok (bytesV (a ++ b)), s) := rfl

theorem reads : ReadsLaw fun n t => getResponse n (dflt t (.bool false)) := by
  intro pre tc told s k line rest n _ n0 n10 w hn y hy
  obtain ⟨s1, r1, h1⟩ := first_run (n := n) n0 n10 w (by omega)
  obtain ⟨s2, r2, h2, m2⟩ := step_match h1 (tagreV pre) line
  have start : y = Then (ifV (.bool (found pre (tagreV pre) line).isSome) (taggedLine (bytesV line)) (untaggedLine n (bytesV line)) (wire pre) s2)
      fun r s => onSome r (fun p => do let typ ← bracket p.1 p.2; let _ ← badNews typ p.2; return bytesV line) (return .none) (wire pre) s := by
    rw [hy]; show getResponse n (.bool false) (wire pre) s = _
    unfold getResponse
    have : ∀ {β : Type} (m : V → M β), (do let resp ← skipBlank n (← firstLine (.bool false)); m resp : M β) (wire pre) s = m (bytesV line) (wire pre) s1 := fun m => by
      rw [bind_run] at r1 ⊢
      rw [← then_ok (bytesV line) s1 (fun a s => m a (wire pre) s), ← r1, then_then]; rfl
    rw [this, bind_run, im_eq h1.3, then_ok, bind_run, r2, then_ok, bind_run]
  rw [found_tag] at start m2
  refine ⟨fun tag ty d e => ?_, fun e => ?_⟩
  · have e := (tagged_is.1 e).symm
    obtain ⟨_, _, _, z, up⟩ := tagged_shape e
    cases z
    rw [e] at start m2
    rw [show (some [("tag", some tag), ("type", some ty), ("data", some d)] : Option Groups).isSome = true from rfl, ifTrue] at start
    obtain ⟨s3, r3, h3, m3⟩ := step_group h2 m2 "tag"
    rw [show ((([("tag", some tag), ("type", some ty), ("data", some d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "tag")).getD .none = bytesV tag by groups!] at r3
    unfold taggedLine at start; rw [bind_run, r3, then_ok, bind_run] at start
    unfold getK at start; rw [bind_run, loaded_run h3, then_ok] at start; unfold getD at start; rw [bind_run, hashed_run h3, then_ok, then_ok] at start
    refine ⟨fun a old b l e' na c => ?_, fun no => ?_⟩
    · have hit : findIn s3 (bytesV tag) tc = some old := by
        have := (findIn_iff (s := s3) (k := bytesV tag) (l := tc) (y := (Except.ok old, s3)) (Yes := fun v => (Except.ok old, s3) = ((.ok v, s3) : R V)) (No := False) (p := fun v => (.ok v, s3)) (q := (.error (errX []), s3)) (fun _ => Iff.rfl) ⟨fun h => h.elim, fun h => by cases h⟩).1
          ⟨fun a' p' b' e2 na' m => by
            rw [same_bytes] at m
            have : ∀ {a a' : List (V × V)} {p p' : V × V} {b b'}, a ++ p :: b = a' ++ p' :: b' → (∀ q ∈ a, q.1 ≠ bytesV tag) → (∀ q ∈ a', q.1 ≠ bytesV tag) → p.1 = bytesV tag → p'.1 = bytesV tag → p = p' := by
              intro a; induction a with
              | nil => intro a' p p' b b' e _ n' h _; cases a' with | nil => cases e; rfl | cons c a' => cases e; exact absurd h (n' _ (by simp))
              | cons c a ih => intro a' p p' b b' e n1 n' h h'; cases a' with | nil => cases e; exact absurd h' (n1 _ (by simp)) | cons c' a' => injection e with _ e; exact ih e (fun q m => n1 q (by simp [m])) (fun q m => n' q (by simp [m])) h h'
            rw [← this (e'.symm.trans e2) na (fun q m => fun z => na' q m (same_bytes.2 z)) rfl m], fun n => absurd (same_bytes.2 rfl) (n (bytesV tag, old) (by rw [e']; simp))⟩
        cases z : findIn s3 (bytesV tag) tc with
        | none => rw [z] at this; cases this
        | some v => rw [z] at this; cases this; rfl
      rw [hit] at start
      obtain ⟨s4, r4, h4, m4⟩ := step_word h3 m3 "type" (t := ty) (by groups!) (fun c m => by have := up c m; unfold Upper at this; omega)
      obtain ⟨s5, r5, h5, m5⟩ := step_group h4 m4 "data"
      rw [show ((([("tag", some tag), ("type", some ty), ("data", some d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data")).getD .none = bytesV d by groups!] at r5
      have put : putK "tagged_commands" (bytesV tag) (Dt.tupleV [.str ty, V.list [bytesV d]]) (wire pre) s5 = (.ok .none, s5.put [(cs ("self." ++ "tagged_commands"), dictV (a ++ (bytesV tag, Dt.tupleV [.str ty, V.list [bytesV d]]) :: b))]) := by
        unfold putK; rw [bind_run, loaded_run h5, then_ok]; unfold putD; rw [bind_run, hashed_run h5, then_ok, write_run]
        have : store (keyText s5) (bytesV tag) (Dt.tupleV [.str ty, V.list [bytesV d]]) tc = a ++ (bytesV tag, Dt.tupleV [.str ty, V.list [bytesV d]]) :: b := by
          rw [e']; clear start e' hit
          induction a with
          | nil => exact if_pos (same_k.1 (same_bytes.2 rfl))
          | cons c a ih => exact (if_neg fun h => na c (by simp) (same_bytes.1 (same_k.2 h))).trans (congrArg (c :: ·) (ih fun q m => na q (by simp [m])))
        rw [this]
      show Gives _ _ _ _ _ _
      rw [start]; unfold onSome; dsimp only
      rw [bind_run, r4, then_ok, bind_run, r5, then_ok, bind_run, put, then_ok, pure_run, then_ok]
      exact tail_run (told := told) ⟨(upd_off put_attrs (by decide +kernel)).trans h5.1, (upd_off put_attrs (by decide +kernel)).trans h5.2, (upd_off put_attrs (by decide +kernel)).trans h5.3, (upd_off put_attrs (by decide +kernel)).trans h5.4, (upd_off put_attrs (by decide +kernel)).trans h5.5, upd_at put_attrs, (upd_off put_attrs (by decide +kernel)).trans h5.7, (upd_off put_attrs (by decide +kernel)).trans h5.8⟩ c
    · have mis : findIn s3 (bytesV tag) tc = none := by
        unfold findIn; rw [List.find?_eq_none.2 fun q hq => by rw [← same_k]; exact fun z => no q hq (same_bytes.1 z)]; rfl
      rw [mis] at start; rw [start]; unfold onSome; dsimp only
      rw [bind_run, abort_run]; rfl
  · rw [(tagged_is.1 e).symm] at start
    rw [show (none : Option Groups).isSome = false from rfl, ifFalse] at start
    unfold untaggedLine second at start
    obtain ⟨s3, r3, h3, m3⟩ := step_match h2 untaggedresponseP line
    rw [found_untagged] at r3 m3
    rw [bind_run, bind_run, r3, then_ok] at start
    refine ⟨fun ty d pairs last rest' l u c cd => ?_, fun u => ?_⟩
    · have u := (untagged_is.1 u).symm
      obtain ⟨_, _, z, tt⟩ := untagged_shape u
      cases z
      rw [u] at start m3
      rw [show (some [("type", some ty), ("data", d)] : Option Groups).isSome = true from rfl, ifTrue, pure_run, then_ok, bind_run, im_eq m3.1, then_ok, if_neg (by decide +kernel)] at start
      obtain ⟨s4, r4, h4, m4⟩ := step_word h3 m3 "type" (t := ty) (by groups!) (small tt)
      obtain ⟨s5, r5, h5, m5⟩ := step_group h4 m4 "data"
      rw [show ((([("type", some ty), ("data", d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data")).getD .none = optV d by groups!] at r5
      obtain ⟨s6, r6, h6⟩ := pieces_run (ty := ty) h5 c (n := n) (by omega)
      rw [bind_run, r4, then_ok, bind_run, r5, then_ok, bind_run, ifNone, pure_run, then_ok, none_empty, r6, then_ok] at start
      show Gives _ _ _ _ _ _
      rw [start]; exact tail_run h6 cd
    · have u := (untagged_is.1 u).symm
      rw [u] at start m3
      obtain ⟨s4, r4, h4, m4⟩ := step_match h3 statusV line
      rw [found_status] at r4 m4
      rw [show (none : Option Groups).isSome = false from rfl, ifFalse, bind_run, im_eq h3.5, then_ok, bind_run, r4, then_ok] at start
      refine ⟨fun num ty d2 dat pairs last rest' l u e1 e2 c cd => ?_, fun u => ?_⟩
      · have u := (status_is.1 u).symm
        obtain ⟨_, _, _, z, tt⟩ := status_shape u
        cases z
        rw [u] at start m4
        obtain ⟨s5, r5, h5, m5⟩ := step_group h4 m4 "data2"
        rw [show ((([("data", some num), ("type", some ty), ("data2", d2)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data2")).getD .none = optV d2 by groups!] at r5
        rw [show (some [("data", some num), ("type", some ty), ("data2", d2)] : Option Groups).isSome = true from rfl, ifTrue, r5, then_ok, bind_run, im_eq m5.1, then_ok, if_neg (by decide +kernel)] at start
        obtain ⟨s6, r6, h6, m6⟩ := step_word h5 m5 "type" (t := ty) (by groups!) (small tt)
        obtain ⟨s7, r7, h7, m7⟩ := step_group h6 m6 "data"
        rw [show ((([("data", some num), ("type", some ty), ("data2", d2)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data")).getD .none = bytesV num by groups!] at r7
        have whole : (ifV (optV d2) (do addM (← addM (noneToEmpty (bytesV num)) (bytesV [32])) (optV d2)) (return noneToEmpty (bytesV num)) : M V) (wire pre) s7 = (.ok (bytesV dat), s7) := by
          cases d2 with
          | none => rw [show optV none = .none from rfl, ifNone, e1 rfl]; rfl
          | some x =>
            rw [show optV (some x) = bytesV x from rfl, ifBytes]
            by_cases z : x = []
            · rw [if_pos z, e1 z]; rfl
            · rw [if_neg z, e2 z, bind_run, show noneToEmpty (bytesV num) = bytesV num from rfl, add_bytes, then_ok, add_bytes, List.append_assoc]; rfl
        obtain ⟨s8, r8, h8⟩ := pieces_run (ty := ty) h7 c (n := n) (by omega)
        rw [bind_run, r6, then_ok, bind_run, r7, then_ok, bind_run, whole, then_ok, r8, then_ok] at start
        show Gives _ _ _ _ _ _
        rw [start]; exact tail_run h8 cd
      · have u := (status_is.1 u).symm
        rw [u] at start m4
        rw [show (none : Option Groups).isSome = false from rfl, ifFalse, pure_run, then_ok, bind_run, im_eq m4, then_ok, if_pos rfl] at start
        obtain ⟨s5, r5, h5, m5⟩ := step_match h4 continuationP line
        rw [found_goOn] at r5 m5
        unfold goOnLine at start; rw [bind_run, r5, then_ok] at start
        refine ⟨fun d g => ?_, fun g => ?_⟩
        · have g := (goOn_is.1 g).symm
          rw [g] at start m5
          obtain ⟨s6, r6, h6, m6⟩ := step_group h5 m5 "data"
          rw [show ((([("data", d)] : Groups).map fun p => (st p.1, optV p.2)).lookup (st "data")).getD .none = optV d by groups!] at r6
          rw [show (some [("data", d)] : Option Groups).isSome = true from rfl, ifTrue, bind_run, r6, then_ok, bind_run, set_run, then_ok] at start
          rw [start]
          refine ⟨⟨_, rfl, ?_⟩, upd_at put_attrs⟩
          exact ⟨(upd_off put_attrs (by decide +kernel)).trans h6.1, (upd_off put_attrs (by decide +kernel)).trans h6.2, (upd_off put_attrs (by decide +kernel)).trans h6.3, (upd_off put_attrs (by decide +kernel)).trans h6.4, (upd_off put_attrs (by decide +kernel)).trans h6.5, (upd_off put_attrs (by decide +kernel)).trans h6.6, (upd_off put_attrs (by decide +kernel)).trans h6.7, (upd_off put_attrs (by decide +kernel)).trans h6.8⟩
        · rw [(goOn_is.1 g).symm] at start
          rw [show (none : Option Groups).isSome = false from rfl, ifFalse, bind_run, abort_run] at start
          rw [start]; rfl
end response
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
