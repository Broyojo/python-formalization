import PyLean.CoreLibs.ValMod.Robots3

/-! `RobotFileParser.parse` on actual lines, Lib/urllib/robotparser.py:93-164: the body as a fold over the lines -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### The world of the parser -/

/-- The lines that the loop has left, the list `line` with the two parts of a line, the entry that is being read, and what the parser has got: the entries given to `_add_entry` in their order, the site maps, and whether `modified()` was called -/
structure Ps where
  todo : List V := []
  line : List T := []
  cur : Ent := ⟨[], [], .none, .none⟩
  added : List Ent := []
  maps : List T := []
  stamped : Bool := false
abbrev MP := M Ps V V
/-- `RuleLine(path, allowance)`: `__init__` runs on a new object. -/
def newRule (t : T) (b : Bool) : Except V V :=
  match ruleInit Wri (.name "self", .str t, .bool b) ⟨[], []⟩ with
  | (.ok _, s) => match look "path" s.attrs, look "fullmatch" s.attrs, look "allowance" s.attrs, look "matcher" s.attrs with
    | some p, some f, some a, some m => .ok (.obj "RuleLine" [("path", p), ("fullmatch", f), ("allowance", a), ("matcher", if isNoneV m = true then .none else .name "matcher")])
    | _, _, _, _ => .error (.exc "unmodelled" [])
  | (.error e, _) => .error e
/-- `t.split(':', 1)` -/
def halves (t : T) : List T := if 58 ∈ t then [t.takeWhile (· != 58), (t.dropWhile (· != 58)).drop 1] else [t]
def isDec (t : T) : Bool := UnicodeObj.unicodeIsDecimal t
def psT (n : String) (a : List V) : Option MP := match n, a with
  | "[]", [] => some (pure (.name "a list"))
  | "Entry()", [] => some fun s => (.ok (.name "entry"), { s with cur := ⟨[], [], .none, .none⟩ })
  | "_.modified()", [.name "self"] => some fun s => (.ok .none, { s with stamped := true })
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "lines"), { s with todo := l })
  | "_._add_entry(_)", [.name "self", .name "entry"] => some fun s => (.ok .none, { s with added := s.added ++ [s.cur] })
  | "_.append(_)", [.name "useragents", .str t] => some fun s => (.ok .none, { s with cur := { s.cur with agents := s.cur.agents ++ [t] } })
  | "_.append(_)", [.name "rulelines", v] => some fun s => (.ok .none, { s with cur := { s.cur with rules := s.cur.rules ++ [v] } })
  | "_.append(_)", [.name "sitemaps", .str t] => some fun s => (.ok .none, { s with maps := s.maps ++ [t] })
  | _, _ => none
def psL (n : String) (a : List V) : Option MP := match n, a with
  | "_.split(_, _)", [.str t, .str [58], .int 1] => some fun s => (.ok (.name "line"), { s with line := halves t })
  | "len(_)", [.name "line"] => some fun s => (.ok (.int s.line.length), s)
  | "_[_]", [.name "line", .int i] => some fun s => match s.line[i.toNat]? with | some t => (.ok (.str t), s) | none => unmodelled s
  | "_[_] = _", [.name "line", .int i, .str t] => some fun s => (.ok .none, { s with line := s.line.set i.toNat t })
  | _, _ => none
def psU (n : String) (a : List V) : Option MP := match n, a with
  | "RuleLine(_, _)", [.str t, .bool b] => some fun s => (newRule t b, s)
  | "_.isdecimal()", [.str t] => some (pure (.bool (isDec t)))
  | "int(_)", [.str t] => some (match HttpMod.intOfStr t with | some i => pure (.int i) | none => raise (intErr t))
  | "_.split(_)", [.str t, .str [c]] => some (pure (.lst ((TextLibs.Url.splitOn [c] t).map .str)))
  | "RequestRate(_, _)", [a, b] => some (pure (.tup [a, b]))
  | _, _ => none
def psA (n : String) (v : V) : MP := match n, v with
  | "useragents", .name "entry" => pure (.name "useragents")
  | "rulelines", .name "entry" => pure (.name "rulelines")
  | "sitemaps", .name "self" => pure (.name "sitemaps")
  | _, _ => unmodelled
table psA
def psS (n : String) (o v : V) : M Ps V Unit := match n, o with
  | "delay", .name "entry" => fun s => (.ok (), { s with cur := { s.cur with delay := v } })
  | "req_rate", .name "entry" => fun s => (.ok (), { s with cur := { s.cur with rate := v } })
  | _, _ => unmodelled
@[vrun] theorem ps_delay (v : V) (s : Ps) : psS "delay" (.name "entry") v s = (.ok (), { s with cur := { s.cur with delay := v } }) := rfl
@[vrun] theorem ps_rate (v : V) (s : Ps) : psS "req_rate" (.name "entry") v s = (.ok (), { s with cur := { s.cur with rate := v } }) := rfl
def Wps : World Ps V := { vW (also psT (also psL (also psU txt))) cmps with
  attr := psA, setattr := psS
  next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
section
variable (s : Ps) (t u : T) (i : Int) (v w : V)
@[vrun] theorem c_list : Wps.call "[]" [] s = (.ok (.name "a list"), s) := rfl
@[vrun] theorem c_entry : Wps.call "Entry()" [] s = (.ok (.name "entry"), { s with cur := ⟨[], [], .none, .none⟩ }) := rfl
@[vrun] theorem c_mod : Wps.call "_.modified()" [.name "self"] s = (.ok .none, { s with stamped := true }) := rfl
@[vrun] theorem c_add : Wps.call "_._add_entry(_)" [.name "self", .name "entry"] s = (.ok .none, { s with added := s.added ++ [s.cur] }) := rfl
@[vrun] theorem c_agent : Wps.call "_.append(_)" [.name "useragents", .str t] s = (.ok .none, { s with cur := { s.cur with agents := s.cur.agents ++ [t] } }) := rfl
@[vrun] theorem c_rules : Wps.call "_.append(_)" [.name "rulelines", v] s = (.ok .none, { s with cur := { s.cur with rules := s.cur.rules ++ [v] } }) := rfl
@[vrun] theorem c_maps : Wps.call "_.append(_)" [.name "sitemaps", .str t] s = (.ok .none, { s with maps := s.maps ++ [t] }) := rfl
@[vrun] theorem c_split : Wps.call "_.split(_, _)" [.str t, .str [58], .int 1] s = (.ok (.name "line"), { s with line := halves t }) := rfl
@[vrun] theorem c_len : Wps.call "len(_)" [.name "line"] s = (.ok (.int s.line.length), s) := rfl
@[vrun] theorem c_lens (l : List V) : Wps.call "len(_)" [.lst l] s = (.ok (.int l.length), s) := rfl
@[vrun] theorem c_get : Wps.call "_[_]" [.name "line", .int i] s = match s.line[i.toNat]? with | some t => (.ok (.str t), s) | none => unmodelled s := rfl
@[vrun] theorem c_gets (l : List V) : Wps.call "_[_]" [.lst l, .int i] s = itemV (.lst l) i s := rfl
@[vrun] theorem c_set : Wps.call "_[_] = _" [.name "line", .int i, .str t] s = (.ok .none, { s with line := s.line.set i.toNat t }) := rfl
@[vrun] theorem c_rule (b : Bool) : Wps.call "RuleLine(_, _)" [.str t, .bool b] s = (newRule t b, s) := rfl
@[vrun] theorem c_dec : Wps.call "_.isdecimal()" [.str t] s = (.ok (.bool (isDec t)), s) := rfl
@[vrun] theorem c_int : Wps.call "int(_)" [.str t] s = (match HttpMod.intOfStr t with | some i => (pure (.int i) : MP) | none => raise (intErr t)) s := rfl
@[vrun] theorem c_slash : Wps.call "_.split(_)" [.str t, .str [47]] s = (.ok (.lst ((TextLibs.Url.splitOn [47] t).map .str)), s) := rfl
@[vrun] theorem c_rate : Wps.call "RequestRate(_, _)" [v, w] s = (.ok (.tup [v, w]), s) := rfl
@[vrun] theorem c_find : Wps.call "_.find(_)" [.str t, .str u] s = (.ok (.int (find t u)), s) := rfl
@[vrun] theorem c_upto : Wps.call "_[:_]" [.str t, .int i] s = (.ok (.str (t.take (bound t.length i))), s) := rfl
@[vrun] theorem c_strip : Wps.call "_.strip()" [.str t] s = (.ok (.str (strip t)), s) := rfl
@[vrun] theorem c_lower : Wps.call "_.lower()" [.str t] s = (.ok (.str (lower t)), s) := rfl
end
@[vrun] theorem p_test (n : String) (a : List V) : Wps.test n a = match cmps n a with | some b => pure b | none => unmodelled := rfl
@[vrun] theorem p_attr (n : String) (v : V) : Wps.attr n v = psA n v := rfl
@[vrun] theorem p_setattr (n : String) (o v : V) : Wps.setattr n o v = psS n o v := rfl
@[vrun] theorem p_truth (v : V) : Wps.truth v = pure (truthV v) := rfl
@[vrun] theorem p_none : Wps.none = .none := rfl
@[vrun] theorem p_bool (b : Bool) : Wps.bool b = .bool b := rfl
@[vrun] theorem p_int (b : Int) : Wps.int b = .int b := rfl
@[vrun] theorem p_str (b : T) : Wps.str b = .str b := rfl
@[vrun] theorem p_s (n : String) : World.s Wps n = .str (cs n) := rfl
@[vrun] theorem p_isExc (n : String) (v : V) : Wps.isExc n v = isExcV n v := rfl

/-- Equal but for the lines that are left and the list `line` -/
structure Same (a b : Ps) : Prop where
  cur : a.cur = b.cur
  added : a.added = b.added
  maps : a.maps = b.maps
  stamped : a.stamped = b.stamped
theorem Same.rfl (a : Ps) : Same a a := ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩
theorem Same.trans {a b c : Ps} (h : Same a b) (h' : Same b c) : Same a c := ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4⟩
theorem same_ex {α : Type} {r : α × Ps} {v : α} {a b : Ps} (h : Same a b) (h1 : ∃ s', r = (v, s') ∧ Same s' a) : ∃ s', r = (v, s') ∧ Same s' b := by
  obtain ⟨s', h2, h3⟩ := h1; exact ⟨s', h2, h3.trans h⟩
theorem fold_same {β : Type} (step : β × Ps → V → β × Ps) (hs2 : ∀ b s s' x, Same s s' → (step (b, s) x).1 = (step (b, s') x).1 ∧ Same (step (b, s) x).2 (step (b, s') x).2) :
    ∀ (xs : List V) (p q : β × Ps), p.1 = q.1 → Same p.2 q.2 → (xs.foldl step p).1 = (xs.foldl step q).1 ∧ Same (xs.foldl step p).2 (xs.foldl step q).2 := by
  intro xs
  induction xs with
  | nil => intro p q h1 h2; exact ⟨h1, h2⟩
  | cons x xs ih =>
    rintro ⟨b, s⟩ ⟨_, s'⟩ rfl h2
    obtain ⟨h3, h4⟩ := hs2 b s s' x h2
    exact ih _ _ h3 h4
/-- A loop over the lines whose passes give values is a fold. `I` is kept from pass to pass. -/
theorem over_lines {β : Type} (J : β → Prop) (body : β → V → M Ps V (β ⊕ β)) (step : β × Ps → V → β × Ps) (hj : ∀ b s x, J b → J (step (b, s) x).1) (hs : ∀ b s x, (step (b, s) x).2.todo = s.todo)
    (hs2 : ∀ b s s' x, Same s s' → (step (b, s) x).1 = (step (b, s') x).1 ∧ Same (step (b, s) x).2 (step (b, s') x).2) :
    ∀ (xs : List V) (n : Nat) (b : β) (s : Ps), J b → (∀ b s, ∀ x ∈ xs, J b → body b x s = (.ok (.inl (step (b, s) x).1), (step (b, s) x).2)) → xs.length < n →
      ∃ s', overE Wps n (.lst xs) b body (fun st => st) s = (.ok (xs.foldl step (b, s)).1, s') ∧ Same s' (xs.foldl step (b, s)).2 := by
  intro xs n b s hJ hb hn
  have key : ∀ (f : β → M Ps V (β ⊕ β)), (∀ b s0 x s', Wps.next (.name "lines") s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', Wps.next (.name "lines") s0 = (.ok none, s') → f b s0 = (.ok (.inr b), s')) →
      ∀ (n : Nat) (xs : List V) (b : β) (s : Ps), J b → (∀ b s, ∀ x ∈ xs, J b → body b x s = (.ok (.inl (step (b, s) x).1), (step (b, s) x).2)) → xs.length < n → s.todo = xs →
      ∃ s', whileX Wps f n b s = (.ok (xs.foldl step (b, s)).1, s') ∧ Same s' (xs.foldl step (b, s)).2 := by
    intro f f1 f2 n
    induction n with
    | zero => intro xs b s _ _ h; omega
    | succ n ih =>
      intro xs b s hJ hb hn ht
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil =>
        have : Wps.next (.name "lines") s = (.ok none, s) := by show (match s.todo with | x :: r => (Except.ok (some x), { s with todo := r }) | [] => (.ok none, s)) = _; rw [ht]
        rw [f2 b s s this]; exact ⟨s, rfl, Same.rfl _⟩
      | cons x r =>
        have : Wps.next (.name "lines") s = (.ok (some x), { s with todo := r }) := by show (match s.todo with | x :: r => (Except.ok (some x), { s with todo := r }) | [] => (.ok none, s)) = _; rw [ht]
        rw [f1 b s x _ this, hb b _ x (by simp) hJ]
        dsimp only
        have h1 := hs2 b { s with todo := r } s x ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨s', h2, h3⟩ := ih r _ (step (b, { s with todo := r }) x).2 (hj b _ x hJ) (fun b s x hx => hb b s x (by simp [hx])) (by simp at hn; omega) (hs b _ x)
        refine ⟨s', h2.trans ?_, h3.trans ?_⟩
        · rw [List.foldl_cons, (fold_same step hs2 r _ _ h1.1 h1.2).1]
        · rw [List.foldl_cons]; exact (fold_same step hs2 r _ _ h1.1 h1.2).2
  have h3 := fold_same step hs2 xs (b, { s with todo := xs }) (b, s) rfl ⟨rfl, rfl, rfl, rfl⟩
  unfold overE
  rw [bind_run, show Wps.call "iter(_)" [.lst xs] s = (.ok (.name "lines"), { s with todo := xs }) from rfl]
  dsimp only
  rw [← h3.1]
  refine same_ex h3.2 ?_
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs b { s with todo := xs } hJ hb hn rfl
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl

/-! ### A line -/

/-- What a line says -/
inductive Dir where
  | agent (t : T)
  | rule (allow : Bool) (path : T)
  | delay (t : T)
  | rate (t : T)
  | map (t : T)
  | skip
def dirKV (k v : T) : Dir :=
  if k = cs "user-agent" then .agent v else if k = cs "disallow" then .rule false v else if k = cs "allow" then .rule true v
  else if k = cs "crawl-delay" then .delay v else if k = cs "request-rate" then .rate v else if k = cs "sitemap" then .map v else .skip
def noComment (t : T) : T := t.takeWhile (· != 35)
def dirOf (t : T) : Dir := match halves (strip (noComment t)) with | [k, v] => dirKV (lower (strip k)) (strip v) | _ => .skip
def lineOf (t : T) (old : List T) : List T := if strip (noComment t) = [] then old else match halves (strip (noComment t)) with | [k, v] => [lower (strip k), strip v] | l => l
/-- The number that `int()` reads -/
def numV' (t : T) : V := match HttpMod.intOfStr t with | some i => .int i | none => .none
def addRule (s : Ps) (p : T) (b : Bool) : Ps := match newRule p b with | .ok r => { s with cur := { s.cur with rules := s.cur.rules ++ [r] } } | .error _ => s
def addDelay (s : Ps) (t : T) : Ps := if isDec (strip t) = true then { s with cur := { s.cur with delay := numV' t } } else s
def rateOf (t : T) : Option V := match TextLibs.Url.splitOn [47] t with | [a, b] => if isDec (strip a) = true ∧ isDec (strip b) = true then some (.tup [numV' a, numV' b]) else none | _ => none
def addRate (s : Ps) (t : T) : Ps := match rateOf t with | some r => { s with cur := { s.cur with rate := r } } | none => s
def act (st : Int) (s : Ps) : Dir → Int × Ps
  | .agent t => if st = 2 then (1, { s with added := s.added ++ [s.cur], cur := ⟨[t], [], .none, .none⟩ }) else (1, { s with cur := { s.cur with agents := s.cur.agents ++ [t] } })
  | .rule b p => if st = 0 then (0, s) else (2, addRule s p b)
  | .delay t => if st = 0 then (0, s) else (2, addDelay s t)
  | .rate t => if st = 0 then (0, s) else (2, addRate s t)
  | .map t => (st, { s with maps := s.maps ++ [t] })
  | .skip => (st, s)
/-- A line that the parser gets through: no surrogates but those of `read`, and numerals that `int()` takes (not more than 4300 digits) -/
def Sane (t : T) : Prop := Esc t ∧ (∀ v, dirOf t = .delay v → isDec (strip v) = true → HttpMod.intOfStr v ≠ none) ∧
  ∀ v a b, dirOf t = .rate v → TextLibs.Url.splitOn [47] v = [a, b] → isDec (strip a) = true → isDec (strip b) = true → HttpMod.intOfStr a ≠ none ∧ HttpMod.intOfStr b ≠ none
def stOf : V → Int | .int i => i | _ => 0
def stepL (p : (V × V) × Ps) (x : V) : (V × V) × Ps := match x with
  | .str t => let r := act (stOf p.1.2) { p.2 with line := lineOf t p.2.line } (dirOf t); ((.name "entry", .int r.1), r.2)
  | _ => p
theorem comment_v (t : T) : (find t [35] ≥ 0 → t.take (bound t.length (find t [35])) = noComment t) ∧ (¬find t [35] ≥ 0 → t = noComment t) := by
  unfold noComment
  rcases find_chr 35 (s := t) with ⟨h1, h2⟩ | ⟨a, b, h1, rfl, h2⟩
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rename_i h3; clear h2 h3; induction t with
    | nil => rfl
    | cons c t ih => rw [List.takeWhile_cons, ite_eq_left (by simp only [bne_iff_ne]; rintro rfl; exact h1 (by simp)), ← ih (fun h => h1 (by simp [h]))]
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    have h3 : ∀ x ∈ a, (x != 35) = true := fun x hx => by simp only [bne_iff_ne]; rintro rfl; exact h1 hx
    rw [h2, List.takeWhile_append_of_pos h3]
    unfold bound; simp
theorem newRule_err {t : T} {b : Bool} (h : Esc t) {e : V} (he : newRule t b = .error e) : isExcV "ValueError" e = true := by
  obtain ⟨h1, h2, h3⟩ := ruleInit_law t b ⟨[], []⟩ h
  have ok : ∀ s' r f a, ruleInit Wri (.name "self", .str t, .bool b) ⟨[], []⟩ = (.ok .none, s') → Made s' r f a → False := by
    intro s' r f a h4 h5
    obtain ⟨h6, h7, h8, h9, h10⟩ := h5
    unfold newRule at he
    rw [h4] at he; dsimp only at he
    rw [h6, h7, h8] at he
    by_cases h11 : 42 ∈ r
    · obtain ⟨_, _, h12⟩ := h10 h11; rw [h12] at he; cases he
    · rw [h9 h11] at he; cases he
  rcases cut_first 36 t with h4 | ⟨a, w, h4, h5⟩
  · obtain ⟨r, s', _, h6, h7⟩ := h1 h4; exact (ok _ _ _ _ h6 h7).elim
  · by_cases h6 : ∃ c ∈ w, c ≠ 36 ∧ c ≠ 42
    · obtain ⟨s', h7⟩ := h3 a w h4 h5 h6
      dsimp only at h7; unfold newRule at he; rw [h7] at he; cases he; rfl
    · obtain ⟨r, s', _, h7, h8⟩ := h2 a w h4 h5 fun c hc => by
        apply Classical.byContradiction; intro h9; exact h6 ⟨c, hc, by omega⟩
      exact (ok _ _ _ _ h7 h8).elim
theorem halves_two (t : T) : (∃ a b, halves t = [a, b]) ∨ halves t = [t] := by unfold halves; split <;> simp
theorem act_same (st : Int) (s s' : Ps) (d : Dir) (h : Same s s') : (act st s d).1 = (act st s' d).1 ∧ Same (act st s d).2 (act st s' d).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases d <;> unfold act <;> dsimp only
  · split <;> exact ⟨rfl, by simp only [h1], by simp only [h1, h2], by simp only [h3], by simp only [h4]⟩
  · split
    · exact ⟨rfl, h1, h2, h3, h4⟩
    · unfold addRule; split <;> exact ⟨rfl, by simp only [h1], by simp only [h2], by simp only [h3], by simp only [h4]⟩
  · split
    · exact ⟨rfl, h1, h2, h3, h4⟩
    · unfold addDelay; split <;> exact ⟨rfl, by simp only [h1], by simp only [h2], by simp only [h3], by simp only [h4]⟩
  · split
    · exact ⟨rfl, h1, h2, h3, h4⟩
    · unfold addRate; split <;> exact ⟨rfl, by simp only [h1], by simp only [h2], by simp only [h3], by simp only [h4]⟩
  · exact ⟨rfl, h1, h2, by simp only [h3], h4⟩
  · exact ⟨rfl, h1, h2, h3, h4⟩
theorem act_todo (st : Int) (s : Ps) (d : Dir) : (act st s d).2.todo = s.todo := by
  cases d <;> unfold act <;> dsimp only
  · split <;> rfl
  · split
    · rfl
    · unfold addRule; split <;> rfl
  · split
    · rfl
    · unfold addDelay; split <;> rfl
  · split
    · rfl
    · unfold addRate; split <;> rfl
theorem step_same (b : V × V) {s s' : Ps} (h : Same s s') (t : T) : (stepL (b, s) (.str t)).1 = (stepL (b, s') (.str t)).1 ∧ Same (stepL (b, s) (.str t)).2 (stepL (b, s') (.str t)).2 := by
  have := act_same (stOf b.2) _ _ (dirOf t) (Same.mk (a := { s with line := lineOf t s.line }) (b := { s' with line := lineOf t s'.line }) h.1 h.2 h.3 h.4)
  unfold stepL
  exact ⟨by dsimp only; rw [this.1], this.2⟩
theorem mem_strip {x : Nat} {t : T} (h : x ∈ strip t) : x ∈ t := by
  have dw : ∀ l : T, x ∈ l.dropWhile isSpace → x ∈ l := fun l h => (List.dropWhile_suffix _).subset h
  unfold strip rstrip lstrip at h
  exact dw _ (List.mem_reverse.1 (dw _ (List.mem_reverse.1 h)))
theorem dirKV_rule {k v p : T} {b : Bool} (h : dirKV k v = .rule b p) : p = v := by
  unfold dirKV at h
  repeat' split at h
  all_goals first | cases h; rfl | cases h
theorem dir_esc {t : T} (ht : Esc t) {b : Bool} {p : T} (h : dirOf t = .rule b p) : Esc p := by
  unfold dirOf at h
  split at h
  · rename_i k v h1
    rw [dirKV_rule h]
    refine esc_sub ht fun c hc => ?_
    have h2 := mem_strip hc
    unfold halves at h1
    split at h1
    · cases h1
      have h3 := mem_strip (List.mem_of_mem_drop h2 |> (List.dropWhile_suffix _).subset)
      exact (List.takeWhile_prefix _).subset h3
    · cases h1
  · cases h
theorem fold_J (xs : List V) : ∀ p : (V × V) × Ps, (p.1.1 = .name "entry" ∧ ∃ k : Int, p.1.2 = .int k) → (xs.foldl stepL p).1.1 = .name "entry" ∧ ∃ k : Int, (xs.foldl stepL p).1.2 = .int k := by
  induction xs with
  | nil => intro p h; exact h
  | cons x xs ih => intro p h; refine ih _ ?_; unfold stepL; split; exacts [⟨rfl, _, rfl⟩, h]
set_option maxHeartbeats 4000000 in
theorem parse_v (n : Nat) (lines : List T) (hl : ∀ t ∈ lines, Sane t) (hn : lines.length < n) (s : Ps) :
    ∃ s', rpParse Wps n (.name "self", .lst (lines.map .str)) s = (.ok .none, s') ∧
      (let r := (lines.map V.str).foldl stepL ((.name "entry", .int 0), { s with cur := ⟨[], [], .none, .none⟩, stamped := true })
       Same s' (if stOf r.1.2 = 0 then r.2 else { r.2 with added := r.2.added ++ [r.2.cur] })) := by
  have H := fun body => over_lines (fun b : V × V => b.1 = .name "entry" ∧ ∃ k : Int, b.2 = .int k) body stepL (by
      rintro b s x ⟨h1, k, h2⟩; unfold stepL; cases x <;> first | exact ⟨h1, k, h2⟩ | exact ⟨rfl, _, rfl⟩) (by
      intro b s x; unfold stepL; cases x <;> first | rfl | exact act_todo _ _ _) (by
      intro b s s' x h; unfold stepL; cases x <;> first | exact ⟨rfl, h⟩ | exact step_same b h _)
      (lines.map .str) n (.name "entry", .int 0) { s with cur := ⟨[], [], .none, .none⟩, stamped := true } ⟨rfl, 0, rfl⟩
  unfold rpParse
  run []
  generalize hR : overE Wps n _ _ _ _ _ = R
  have key : ∃ s', R = (.ok ((lines.map V.str).foldl stepL ((.name "entry", .int 0), { s with cur := ⟨[], [], .none, .none⟩, stamped := true })).1, s') ∧ Same s' ((lines.map V.str).foldl stepL ((.name "entry", .int 0), { s with cur := ⟨[], [], .none, .none⟩, stamped := true })).2 := by
    rw [← hR]
    refine H _ ?_ (by simpa using hn)
    rintro ⟨_, _⟩ s x hx ⟨rfl, k, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hs, hd, hr⟩ := hl t ht
    have e0 : (if decide (find t [35] ≥ 0) = true then ((Except.ok (V.str (t.take (bound t.length (find t [35])))) : Except V V), s) else (.ok (.str t), s)) = (.ok (.str (noComment t)), s) := by
      obtain ⟨h1, h2⟩ := comment_v t
      by_cases h3 : find t [35] ≥ 0
      · rw [ite_eq_left (by simpa using h3), h1 h3]
      · rw [ite_eq_right (by simpa using h3), ← h2 h3]
    simp only [stepL, stOf]
    have hesc : ∀ b v, dirOf t = .rule b v → Esc v := fun b v h => dir_esc hs h
    unfold lineOf
    unfold dirOf at hd hr hesc ⊢
    run [e0, show cs "#" = [35] from rfl, show cs ":" = [58] from rfl, show cs "/" = [47] from rfl, List.map_nil]
    generalize strip (noComment t) = u at *
    cases u with
    | nil => simp [halves, act, List.isEmpty]
    | cons c u =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, reduceCtorEq]
      rcases halves_two (c :: u) with ⟨a, b, h2⟩ | h2
      · rw [h2] at hd hr hesc ⊢
        dsimp only at hd hr hesc ⊢
        generalize hk : lower (strip a) = k0 at *
        generalize hv : strip b = v at *
        have g0 : (((0 + 1 + 1 : Nat) : Int) == 2) = true := rfl
        have g1 : (0 : Int).toNat = 0 := rfl
        have g2 : (1 : Int).toNat = 1 := rfl
        by_cases h3 : k0 = cs "user-agent"
        · have q0 : (k0 == cs "user-agent") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .agent v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          by_cases h4 : k = 2
          · subst h4; run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0]; simp [act]
          · have q : (k == 2) = false := by simp [h4]
            run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q]; simp [act, h4]
        by_cases h3 : k0 = cs "disallow"
        · have q0 : (k0 == cs "user-agent") = false := by rw [h3]; decide
          have q1 : (k0 == cs "disallow") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .rule false v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          by_cases h4 : k = 0
          · subst h4; have q : ((0 : Int) != 0) = false := rfl
            run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q]; simp [act]
          · have q : (k != 0) = true := by simp [h4]
            cases h5 : newRule v false with
            | ok r => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q, h5]; simp [act, h4, addRule, h5]
            | error e => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q, h5, newRule_err (hesc _ _ rfl) h5]; simp [act, h4, addRule, h5]
        by_cases h3 : k0 = cs "allow"
        · have q0 : (k0 == cs "user-agent") = false := by rw [h3]; decide
          have q1 : (k0 == cs "disallow") = false := by rw [h3]; decide
          have q2 : (k0 == cs "allow") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .rule true v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          by_cases h4 : k = 0
          · subst h4; have q : ((0 : Int) != 0) = false := rfl
            run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q]; simp [act]
          · have q : (k != 0) = true := by simp [h4]
            cases h5 : newRule v true with
            | ok r => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q, h5]; simp [act, h4, addRule, h5]
            | error e => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q, h5, newRule_err (hesc _ _ rfl) h5]; simp [act, h4, addRule, h5]
        by_cases h3 : k0 = cs "crawl-delay"
        · have q0 : (k0 == cs "user-agent") = false := by rw [h3]; decide
          have q1 : (k0 == cs "disallow") = false := by rw [h3]; decide
          have q2 : (k0 == cs "allow") = false := by rw [h3]; decide
          have q3 : (k0 == cs "crawl-delay") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .delay v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          by_cases h4 : k = 0
          · subst h4; have q : ((0 : Int) != 0) = false := rfl
            run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q]; simp [act]
          · have q : (k != 0) = true := by simp [h4]
            cases h5 : isDec (strip v) with
            | false => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q, h5]; simp [act, h4, addDelay, h5]
            | true =>
              cases h6 : HttpMod.intOfStr v with
              | none => exact absurd h6 (hd v rfl h5)
              | some i => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q, h5, h6]; simp [act, h4, addDelay, h5, numV', h6]
        by_cases h3 : k0 = cs "request-rate"
        · have q0 : (k0 == cs "user-agent") = false := by rw [h3]; decide
          have q1 : (k0 == cs "disallow") = false := by rw [h3]; decide
          have q2 : (k0 == cs "allow") = false := by rw [h3]; decide
          have q3 : (k0 == cs "crawl-delay") = false := by rw [h3]; decide
          have q4 : (k0 == cs "request-rate") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .rate v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          by_cases h4 : k = 0
          · subst h4; have q : ((0 : Int) != 0) = false := rfl
            run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q]; simp [act]
          · have q : (k != 0) = true := by simp [h4]
            have other : ∀ L, TextLibs.Url.splitOn [47] v = L → L.length ≠ 2 → rateOf v = none := fun L h h2 => by
              unfold rateOf; rw [h]; split
              · exact absurd rfl h2
              · rfl
            generalize h5 : TextLibs.Url.splitOn [47] v = L at *
            by_cases h6 : L.length = 2
            · obtain ⟨x, y, rfl⟩ : ∃ x y, L = [x, y] := by
                match L, h6 with | [x, y], _ => exact ⟨x, y, rfl⟩
              have h9 := hr v x y rfl h5
              cases h7 : isDec (strip x) with
              | false => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q, h5, h7, List.map_cons, List.map_nil, Int.reduceLE, Int.reduceToNat]; simp [act, h4, addRate, rateOf, h5, h7]
              | true =>
                cases h8 : isDec (strip y) with
                | false => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q, h5, h7, h8, List.map_cons, List.map_nil, Int.reduceLE, Int.reduceToNat]; simp [act, h4, addRate, rateOf, h5, h7, h8]
                | true =>
                  cases h10 : HttpMod.intOfStr x with
                  | none => exact absurd h10 (h9 h7 h8).1
                  | some i =>
                    cases h11 : HttpMod.intOfStr y with
                    | none => exact absurd h11 (h9 h7 h8).2
                    | some j => run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q, h5, h7, h8, h10, h11, List.map_cons, List.map_nil, Int.reduceLE, Int.reduceToNat]; simp [act, h4, addRate, rateOf, h5, h7, h8, numV', h10, h11]
            · have h7 : ((L.length : Int) == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
              run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q, h5, h7, List.length_map]; simp [act, h4, addRate, other L rfl h6]
        by_cases h3 : k0 = cs "sitemap"
        · have q0 : (k0 == cs "user-agent") = false := by rw [h3]; decide
          have q1 : (k0 == cs "disallow") = false := by rw [h3]; decide
          have q2 : (k0 == cs "allow") = false := by rw [h3]; decide
          have q3 : (k0 == cs "crawl-delay") = false := by rw [h3]; decide
          have q4 : (k0 == cs "request-rate") = false := by rw [h3]; decide
          have q5 : (k0 == cs "sitemap") = true := by rw [h3]; exact beq_self_eq_true _
          have hD : dirKV k0 v = .map v := by rw [h3]; rfl
          rw [hD] at hd hr hesc ⊢
          run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q5]; simp [act]
        have hD : dirKV k0 v = .skip := by unfold dirKV; simp only [ite_eq_right, *, ite_false]
        rw [hD] at hd hr hesc ⊢
        have q0 : (k0 == cs "user-agent") = false := by simp only [beq_eq_false_iff_ne]; assumption
        have q1 : (k0 == cs "disallow") = false := by simp only [beq_eq_false_iff_ne]; assumption
        have q2 : (k0 == cs "allow") = false := by simp only [beq_eq_false_iff_ne]; assumption
        have q3 : (k0 == cs "crawl-delay") = false := by simp only [beq_eq_false_iff_ne]; assumption
        have q4 : (k0 == cs "request-rate") = false := by simp only [beq_eq_false_iff_ne]; assumption
        have q5 : (k0 == cs "sitemap") = false := by simp only [beq_eq_false_iff_ne]; assumption
        run2 [g0, g1, g2, List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, hk, hv, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, q0, q1, q2, q3, q4, q5]; simp [act]
      · rw [h2]; run2 [act, show (((0 + 1 : Nat) : Int) == 2) = false from rfl, Bool.false_eq_true, ite_false]
  clear hR H
  obtain ⟨s1, rfl, h2⟩ := key
  obtain ⟨h3, k, h4⟩ := fold_J (lines.map .str) ((.name "entry", .int 0), { s with cur := ⟨[], [], .none, .none⟩, stamped := true }) ⟨rfl, 0, rfl⟩
  generalize (lines.map V.str).foldl stepL ((.name "entry", .int 0), { s with cur := ⟨[], [], .none, .none⟩, stamped := true }) = r at *
  obtain ⟨⟨r1, r2⟩, r3⟩ := r
  dsimp only at h2 h3 h4 ⊢
  subst h3 h4
  by_cases h5 : k = 0
  · subst h5; run2 [show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, h2⟩
  · have q : (k != 0) = true := by simp [h5]
    run2 [q, stOf, h5, ite_true, ite_false]
    exact ⟨_, rfl, h2.1, by simp only [h2.1, h2.2], h2.3, h2.4⟩
end PyLean.CoreLibs.ValMod.Web
