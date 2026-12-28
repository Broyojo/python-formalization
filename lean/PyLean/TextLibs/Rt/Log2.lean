import PyLean.TextLibs.Rt.Log

/-! More of Lib/logging and Lib/shutil.py on actual values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### `SysLogHandler.encodePriority` -/

/-- `m & ~n` of numbers that are not negative -/
def andNot (m n : Nat) : Nat := m ^^^ (m &&& n)
/-- `a | b` of Python's ints: the bits of a negative one are those of `~a`, the other way round. -/
def orI : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (andNot n m)
  | .negSucc m, .ofNat n => .negSucc (andNot m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)
def getItem (l : List (V × V)) (t : T) : Mv V := match dictGetT t l with | some v => pure v | none => raise (.exc "KeyError" [.str t])
def prioT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_[_]", [.dct l, .str t] => some (getItem l t)
  | "_ << _", [.int a, .int b] => some (pure (.int (a * 2 ^ b.toNat)))
  | "_ | _", [.int a, .int b] => some (pure (.int (orI a b)))
  | _, _ => none
rtable prioT
def strT (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, str)", [.str _] => some true
  | "isinstance(_, str)", [.int _] => some false
  | _, _ => none
rtable strT
abbrev Wy : World St V := vW (also prioT base) (alsoT strT cmps)
/-- What a name or a number stands for in a table of numbers: a number is itself, a name is what the table has for it. -/
def Means (tab : List (T × Int)) (v : V) (n : Int) : Prop := v = .int n ∨ ∃ t, v = .str t ∧ tab.lookup t = some n
abbrev F3 := V × V × V → Mv V
def tabV (tab : List (T × Int)) : V := .dct (tab.map fun p => (.str p.1, .int p.2))
/-- `encodePriority(f, p)` for a facility and a priority that are numbers or names of the tables. For numbers that are not negative its bits are those of the priority, and those of the facility three places further up; so for a priority below 8 it is `8 * f + p`. A name that is not in its table is a KeyError, of the facility first. Nothing changes. -/
def PriorityLaw (g : F3) : Prop := ∀ (s : St) (k : Nat) (tf tp : List (T × Int)) (f p : V), s.heap k "facility_names" = some (tabV tf) → s.heap k "priority_names" = some (tabV tp) →
  (∀ nf np : Nat, Means tf f nf → Means tp p np → ∃ r : Nat, g (.obj k, f, p) s = (.ok (.int r), s) ∧ (∀ i, r.testBit i = ((decide (3 ≤ i) && nf.testBit (i - 3)) || np.testBit i)) ∧ (np < 8 → r = 8 * nf + np)) ∧
  (∀ t, f = .str t → tf.lookup t = none → g (.obj k, f, p) s = (.error (.exc "KeyError" [.str t]), s)) ∧
  (∀ t nf, Means tf f nf → p = .str t → tp.lookup t = none → g (.obj k, f, p) s = (.error (.exc "KeyError" [.str t]), s))
def PriorityReal : Prop := PriorityLaw (Lh.encodePriority Wy)
theorem lookup_tab (t : T) : ∀ tab : List (T × Int), dictGetT t (tab.map fun p => (V.str p.1, V.int p.2)) = (tab.lookup t).map .int
  | [] => rfl
  | (a, n) :: l => by
    simp only [List.map_cons, dictGetT, List.lookup_cons]
    by_cases h : a = t
    · subst h; simp
    · rw [if_neg h, lookup_tab t l]; have : (t == a) = false := by simpa using Ne.symm h
      rw [this]
theorem getItem_run (tab : List (T × Int)) (t : T) (s : St) : getItem (tab.map fun p => (V.str p.1, V.int p.2)) t s = (match tab.lookup t with | some n => (.ok (.int n), s) | none => (.error (.exc "KeyError" [.str t]), s)) := by
  unfold getItem; rw [lookup_tab]; cases tab.lookup t <;> rfl
theorem priorityReal_proven : PriorityReal := by
  intro s k tf tp f p h1 h2
  unfold tabV at h1 h2
  refine ⟨fun nf np hf hp => ?_, ?_, ?_⟩
  · refine ⟨nf * 8 ||| np, ?_, fun i => ?_, fun h => ?_⟩
    · have : ((nf : Int) * 2 ^ (3 : Int).toNat) = ((nf * 8 : Nat) : Int) := by simp
      rcases hf with rfl | ⟨a, rfl, e1⟩ <;> rcases hp with rfl | ⟨b, rfl, e2⟩
      · unfold Lh.encodePriority; run [h1, h2, this]; rfl
      · unfold Lh.encodePriority; run [h1, h2, getItem_run, e2, this]; rfl
      · unfold Lh.encodePriority; run [h1, h2, getItem_run, e1, this]; rfl
      · unfold Lh.encodePriority; run [h1, h2, getItem_run, e1, e2, this]; rfl
    · rw [Nat.testBit_or, show nf * 8 = nf <<< 3 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
    · rw [show nf * 8 = 2 ^ 3 * nf by omega, ← Nat.two_pow_add_eq_or_of_lt (by simpa using h)]
  · rintro t rfl e
    unfold Lh.encodePriority; run [h1, getItem_run, e]
  · rintro t nf hf rfl e
    rcases hf with rfl | ⟨a, rfl, e1⟩
    · unfold Lh.encodePriority; run [h1, h2, getItem_run, e]
    · unfold Lh.encodePriority; run [h1, h2, getItem_run, e, e1]

/-! ### `BufferingFormatter.format` -/

/-- A loop that puts a text behind the one it has, for each item -/
theorem for_text {W : World St V} (hW : W.next = nextV) {body : V → V → Mv V} {F : V → T} (H : Heap) (hb : ∀ r x s, s.heap = H → body (.str r) x s = (.ok (.str (r ++ F x)), s)) (k : Nat) :
    ∀ (l : List V) (n : Nat) (r : T) (s : St), l.length < n → s.heap = H → s.its k = l → ∃ s', forX W body (.it k) n (.str r) s = (.ok (.str (r ++ l.flatMap F)), s') ∧ s'.heap = H
  | [], n + 1, r, s, _, hs, h => ⟨s, by rw [for_nil hW h]; simp, hs⟩
  | x :: l, n + 1, r, s, hn, hs, h => by
    rw [for_cons hW h, hb _ _ _ (by simpa using hs)]; dsimp only
    obtain ⟨s', e, e2⟩ := for_text hW H hb k l n (r ++ F x) (pop s k l) (by simp at hn; omega) (by simpa using hs) (by simp)
    exact ⟨s', by rw [e]; simp, e2⟩
  | l, 0, _, _, hn, _, _ => absurd hn (by omega)
/-- `linefmt.format(record)` is a text `F` of the record; `hd` and `ft` are what formatHeader and formatFooter do. -/
def buffT (F : V → T) (hd ft : V × V → Mv V) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.formatHeader(_)", [x, l] => some (hd (x, l))
  | "_.formatFooter(_)", [x, l] => some (ft (x, l))
  | "_.format(_)", [.name "linefmt", x] => some (pure (.str (F x)))
  | _, _ => none
rtable buffT
abbrev Wb (F : V → T) (hd ft : V × V → Mv V) : World St V := vW (also (buffT F hd ft) base) cmps
/-- `format(records)` for a list of records whose texts `linefmt.format` gives (`F`): the texts one after the other, with what formatHeader gives for the list before them and what formatFooter gives behind; for no records it is `''`, and header and footer are not asked for. With the two methods of the class itself, which give `''`, it is the texts only. -/
def BuffLaw (f : (V → T) → (V × V → Mv V) → (V × V → Mv V) → Nat → V × V → Mv V) : Prop := ∀ (F : V → T) (s : St) (k n : Nat) (l : List V), l.length < n → s.heap k "linefmt" = some (.name "linefmt") →
  (∀ h t : T, see (f F (fun _ => pure (.str h)) (fun _ => pure (.str t)) n (.obj k, .lst l) s) = (.ok (.str (if l = [] then [] else h ++ l.flatMap F ++ t)), s.heap)) ∧
  see (f F (Lg.noText (vW base cmps)) (Lg.noText (vW base cmps)) n (.obj k, .lst l) s) = (.ok (.str (l.flatMap F)), s.heap)
def BuffReal : Prop := BuffLaw fun F hd ft => Lg.buffFormat (Wb F hd ft)
theorem buff_run (F : V → T) (s : St) (k n : Nat) (l : List V) (hn : l.length < n) (h1 : s.heap k "linefmt" = some (.name "linefmt")) (h t : T) :
    see (Lg.buffFormat (Wb F (fun _ => pure (.str h)) (fun _ => pure (.str t))) n (.obj k, .lst l) s) = (.ok (.str (if l = [] then [] else h ++ l.flatMap F ++ t)), s.heap) := by
  cases l with
  | nil => unfold Lg.buffFormat; run [List.length_nil]; rfl
  | cons x l =>
    let W := Wb F (fun _ => pure (.str h)) (fun _ => pure (.str t))
    obtain ⟨s', e, e2⟩ := for_text (W := W) rfl (body := fun r x => do W.call "_ + _" [r, ← W.call "_.format(_)" [← W.attr "linefmt" (.obj k), x]]) (F := F) s.heap (fun r x s1 hs => by run [W, hs, h1]) s.top (x :: l) n h (begun s (x :: l)) hn rfl (by simp)
    have ho : over W n (.lst (x :: l)) (V.str h) (fun r x => do W.call "_ + _" [r, ← W.call "_.format(_)" [← W.attr "linefmt" (.obj k), x]]) s = _ := e
    unfold Lg.buffFormat; dsimp only
    have h0 : (0 : Int) < ((x :: l).length : Int) := by rw [List.length_cons]; omega
    have hl : W.num "len(_)" [.lst (x :: l)] s = (.ok ((x :: l).length : Int), s) := rfl
    rw [bind_run, hl]; dsimp only; rw [if_pos h0, bind_run]
    rw [show W.call "_.formatHeader(_)" [.obj k, .lst (x :: l)] s = (.ok (.str h), s) from rfl]; dsimp only
    rw [bind_run, show W.call "_ + _" [W.s "", .str h] s = (.ok (.str h), s) from rfl]; dsimp only
    rw [bind_run, ho]; dsimp only
    rw [if_neg (by simp)]; show (Except.ok (V.str ((h ++ (x :: l).flatMap F) ++ t)), s'.heap) = _; rw [e2]
theorem buffReal_proven : BuffReal := by
  intro F s k n l hn h1
  refine ⟨buff_run F s k n l hn h1, ?_⟩
  have := buff_run F s k n l hn h1 [] []
  have e : (if l = [] then [] else [] ++ l.flatMap F ++ []) = l.flatMap F := by split <;> simp_all
  rw [e] at this; exact this

/-! ### `Formatter.formatException` -/

/-- `io.StringIO()` is a new object with a text; `print_exception` writes the text `X` of the three values to it. -/
def newIO : Mv V := fun s => (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.str []), top := s.top + 1 })
def writeM (k : Nat) (t : T) : Mv V := fun s => match s.heap k "[]" with | some (.str r) => (.ok .none, { s with heap := s.heap.set k "[]" (.str (r ++ t)) }) | _ => (.error (.exc "ValueError" [.str (cs "I/O operation on closed file")]), s)
def closeM (k : Nat) : Mv V := fun s => (.ok .none, { s with heap := s.heap.set k "[]" .none })
@[rrun] theorem newIO_run (s : St) : newIO s = (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.str []), top := s.top + 1 }) := rfl
@[rrun] theorem closeM_run (k : Nat) (s : St) : closeM k s = (.ok .none, { s with heap := s.heap.set k "[]" .none }) := rfl
@[rrun] theorem writeM_run (k : Nat) (t : T) (s : St) : writeM k t s = match s.heap k "[]" with | some (.str r) => (.ok .none, { s with heap := s.heap.set k "[]" (.str (r ++ t)) }) | _ => (.error (.exc "ValueError" [.str (cs "I/O operation on closed file")]), s) := rfl
def excT (X : V → V → V → T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "io.StringIO()", [] => some newIO
  | "traceback.print_exception(_, _, _, limit=_, file=_)", [t, v, tb, .none, .obj k] => some (writeM k (X t v tb))
  | "_.getvalue()", [.obj k] => some (inside k)
  | "_.close()", [.obj k] => some (closeM k)
  | _, _ => none
rtable excT
abbrev Wq (X : V → V → V → T) : World St V := vW (also (excT X) base) cmps
/-- `formatException((type, value, tb))` is the text `X` that `traceback.print_exception(type, value, tb)` writes, without the one line end at its end; if it does not end with one, it is that text. No object that was there changes. -/
def ExceptionLaw (f : (V → V → V → T) → V × V → Mv V) : Prop := ∀ (X : V → V → V → T) (s : St) (self a b c : V),
  let r := f X (self, .tup [a, b, c]) s
  (∀ y, X a b c = y ++ [10] → r.1 = .ok (.str y)) ∧ ((¬∃ y, X a b c = y ++ [10]) → r.1 = .ok (.str (X a b c))) ∧ ∀ n x, n ≠ s.top → r.2.heap n x = s.heap n x
def ExceptionReal : Prop := ExceptionLaw fun X => Lg.formatException (Wq X)
theorem last_line (t : T) : (t.drop (bound t.length (-1)) == [10]) = true ↔ ∃ y, t = y ++ [10] := by
  rw [beq_iff_eq]; constructor
  · intro h; exact ⟨t.take (bound t.length (-1)), by rw [← h, List.take_append_drop]⟩
  · rintro ⟨y, rfl⟩; have : bound (y ++ [10]).length (-1) = y.length := by unfold bound; simp; omega
    rw [this, List.drop_left]
theorem exceptionReal_proven : ExceptionReal := by
  intro X s self a b c
  have c1 : (cs "\n" : T) = [10] := rfl
  have e : Lg.formatException (Wq X) (self, .tup [a, b, c]) s = (.ok (.str (if ((X a b c).drop (bound (X a b c).length (-1)) == [10]) = true then (X a b c).take (bound (X a b c).length (-1)) else X a b c)), { s with heap := ((s.heap.set s.top "[]" (.str [])).set s.top "[]" (.str (X a b c))).set s.top "[]" .none, top := s.top + 1 }) := by
    unfold Lg.formatException; run [inside, List.nil_append, c1]
    split <;> rfl
  dsimp only; rw [e]
  refine ⟨fun y hy => ?_, fun h => ?_, fun n x hn => ?_⟩
  · rw [if_pos ((last_line _).2 ⟨y, hy⟩), hy]
    have : bound (y ++ [10]).length (-1) = y.length := by unfold bound; simp; omega
    rw [this, List.take_left]
  · rw [if_neg (fun h' => h ((last_line _).1 h'))]
  · simp [Heap.set, hn]

/-! ### `shutil._basename` and `shutil._destinsrc` -/

theorem snoc {α : Type} (l : List α) : l = [] ∨ ∃ q x, l = q ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨q, x, h⟩
  · exact .inl h
  · exact .inr ⟨q, x, by rw [h, List.concat_eq_append]⟩
def baseName (t : T) : T := (t.reverse.takeWhile (· != 47)).reverse
def pathT (real : T → T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "os.fspath(_)", [.str t] => some (pure (.str t))
  | "os.path.sep", [] => some (pure (.str [47]))
  | "os.path.altsep", [] => some (pure .none)
  | "_.rstrip(_)", [.str t, .str c] => some (pure (.str (t.reverse.dropWhile (c.contains ·)).reverse))
  | "os.path.basename(_)", [.str t] => some (pure (.str (baseName t)))
  | "os.path.realpath(_)", [.str t] => some (pure (.str (real t)))
  | "_.endswith(_)", [.str t, .str u] => some (pure (.bool (u.isSuffixOf t)))
  | _, _ => none
rtable pathT
abbrev Wz (real : T → T) : World St V := vW (also (pathT real) base) cmps
/-- `_basename(p)` for a text on POSIX: the last name of the path, without the separators behind it. `p` is a part `a` that ends with a separator or is empty, the name `r` without a separator, and separators only; if there is no name, there is nothing before the separators. -/
def BaseLaw (f : V → Mv V) : Prop := ∀ (s : St) (a r z : T), (a = [] ∨ a.getLast? = some 47) → 47 ∉ r → (∀ c ∈ z, c = 47) → (r = [] → a = []) → f (.str (a ++ r ++ z)) s = (.ok (.str r), s)
def BaseReal : Prop := BaseLaw (Sh.basename (Wz id))
theorem baseReal_proven : BaseReal := by
  intro s a r z ha hr hz he
  have c : (cs "/" : T) = [47] := rfl
  unfold Sh.basename; run [List.append_nil, List.isEmpty_nil]
  have h1 : ((a ++ r ++ z).reverse.dropWhile (([47] : T).contains ·)).reverse = a ++ r := by
    have h2 : ∀ (z x : T), (∀ c ∈ z, c = 47) → (z ++ x).dropWhile (([47] : T).contains ·) = x.dropWhile (([47] : T).contains ·) := by
      intro z; induction z with
      | nil => intro x _; rfl
      | cons c z ih => intro x h; rw [List.cons_append, List.dropWhile_cons, if_pos (by simp [h c (by simp)])]; exact ih x fun c hc => h c (by simp [hc])
    rw [List.reverse_append, h2 _ _ (fun c hc => hz c (by simpa using hc))]
    rcases snoc r with rfl | ⟨q, x, rfl⟩
    · rw [he rfl]; rfl
    · rw [List.reverse_append, List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rw [List.dropWhile_cons, if_neg (by simp; rintro rfl; exact hr (by simp))]; simp
  rw [h1]
  have h3 : baseName (a ++ r) = r := by
    unfold baseName; rw [List.reverse_append]
    have h4 : ∀ (l x : T), 47 ∉ l → (x = [] ∨ x.head? = some 47) → (l ++ x).takeWhile (· != 47) = l := by
      intro l; induction l with
      | nil => rintro x _ (rfl | h); rfl; cases x <;> simp_all
      | cons c l ih => intro x h h'; simp at h; rw [List.cons_append, List.takeWhile_cons, if_pos (by simpa using Ne.symm h.1), ih x h.2 h']
    rw [h4 _ _ (by simpa using hr) (by rw [List.head?_reverse]; exact ha.imp (by rintro rfl; rfl) id), List.reverse_reverse]
  rw [h3]
/-- Each text is such a one. -/
theorem base_all (p : T) : ∃ a r z, p = a ++ r ++ z ∧ (a = [] ∨ a.getLast? = some 47) ∧ 47 ∉ r ∧ (∀ c ∈ z, c = 47) ∧ (r = [] → a = []) := by
  obtain ⟨z, e1, h1⟩ := split_while (· == 47) p.reverse
  obtain ⟨r, e2, h2⟩ := split_while (· != 47) (p.reverse.dropWhile (· == 47))
  have e : p = ((p.reverse.dropWhile (· == 47)).dropWhile (· != 47)).reverse ++ r.reverse ++ z.reverse := by
    have := congrArg List.reverse e1; rw [List.reverse_reverse, e2] at this; simpa using this
  have hd : ∀ (q : Nat → Bool) (l : T), l.dropWhile q = [] ∨ ∃ c, (l.dropWhile q).head? = some c ∧ q c = false := by
    intro q l; cases h : l.dropWhile q with
    | nil => exact .inl rfl
    | cons c m => refine .inr ⟨c, rfl, ?_⟩; have := List.head?_dropWhile_not q l; rw [h] at this; simpa using this
  refine ⟨_, _, _, e, ?_, by simpa using fun h => by simpa using h2 47 h, fun c hc => by simpa using h1 c (by simpa using hc), fun hr => ?_⟩
  · rcases hd (· != 47) (p.reverse.dropWhile (· == 47)) with h | ⟨c, h, hc⟩
    · rw [h]; exact .inl rfl
    · right; rw [List.getLast?_reverse, h]; simp at hc; rw [hc]
  · have hr : r = [] := by simpa using hr
    subst hr; rw [List.nil_append] at e2
    rcases hd (· == 47) p.reverse with h | ⟨c, h, hc⟩
    · rw [h]; rfl
    · exfalso; rw [e2] at h
      rcases hd (· != 47) (p.reverse.dropWhile (· == 47)) with h' | ⟨c', h', hc'⟩
      · rw [h'] at h; simp at h
      · rw [h'] at h; simp at h hc hc'; exact hc (h ▸ hc')
/-- The absolute path of these names, as `realpath` writes it: `/` for none -/
def absOf (l : List T) : T := if l = [] then [47] else l.flatMap (47 :: ·)
def Names (l : List T) : Prop := ∀ c ∈ l, c ≠ [] ∧ 47 ∉ c
/-- `_destinsrc(src, dst)` is whether the real place of `dst` is that of `src` or lies under it: the names of the real path of `src` are the first ones of that of `dst`. `realpath` gives an absolute path of names; which links there are is not looked at. So `/a/bc` is not in `/a/b`. -/
def InsideLaw (f : (T → T) → V → V → Mv V) : Prop := ∀ (real : T → T) (s : St) (src dst : T) (l m : List T), Names l → Names m → real src = absOf l → real dst = absOf m →
  ∃ b, f real (.str src) (.str dst) s = (.ok (.bool b), s) ∧ (b = true ↔ ∃ more, m = l ++ more)
def InsideReal : Prop := InsideLaw fun real => Sh.destinsrc (Wz real)
theorem withSep_run (real : T → T) (s : St) (l : List T) (hl : Names l) : Sh.withSep (Wz real) (.str (absOf l)) s = (.ok (.str (l.flatMap (47 :: ·) ++ [47])), s) := by
  unfold Sh.withSep; run []
  rcases snoc l with rfl | ⟨q, x, rfl⟩
  · rfl
  · have h : absOf (q ++ [x]) = (q ++ [x]).flatMap (47 :: ·) := by unfold absOf; rw [if_neg (by simp)]
    obtain ⟨hx, hx2⟩ := hl x (by simp)
    have : ([47] : T).isSuffixOf (absOf (q ++ [x])) = false := by
      rw [h, Bool.eq_false_iff]; intro hs
      rw [List.isSuffixOf_iff_suffix] at hs
      obtain ⟨y, c, rfl⟩ := (snoc x).resolve_left hx
      obtain ⟨t, ht⟩ := hs
      have e : (q ++ [y ++ [c]]).flatMap (47 :: ·) = (q.flatMap (47 :: ·) ++ 47 :: y) ++ [c] := by simp
      rw [e] at ht
      have := List.append_inj_right' ht rfl
      exact hx2 (by simp at this; simp [← this])
    rw [this]; simp [h]
theorem names_prefix : ∀ (l m : List T), Names l → Names m → ((l.flatMap (47 :: ·) ++ [47]) <+: (m.flatMap (47 :: ·) ++ [47]) ↔ ∃ more, m = l ++ more)
  | [], m, _, _ => ⟨fun _ => ⟨m, rfl⟩, fun _ => by cases m <;> simp⟩
  | c :: l, [], hl, _ => by
    constructor
    · intro h; have := h.length_le; have hc := List.length_pos_iff.2 (hl c (by simp)).1; simp at this
    · rintro ⟨x, h⟩; simp at h
  | c :: l, d :: m, hl, hm => by
    have ih := names_prefix l m (fun x hx => hl x (by simp [hx])) (fun x hx => hm x (by simp [hx]))
    have hd : ∀ l : List T, ∃ r, l.flatMap (47 :: ·) ++ [47] = 47 :: r := fun l => by cases l <;> simp
    obtain ⟨r1, e1⟩ := hd l; obtain ⟨r2, e2⟩ := hd m
    have key : ∀ (c d x y : T), 47 ∉ c → 47 ∉ d → ((c ++ 47 :: x) <+: (d ++ 47 :: y) ↔ c = d ∧ x <+: y) := by
      intro c; induction c with
      | nil => intro d x y _ hd; cases d with
        | nil => simp [List.cons_prefix_cons]
        | cons a d => simp at hd; simp [List.cons_prefix_cons, hd.1]
      | cons a c ih => intro d x y hc hd; cases d with
        | nil => simp at hc; simp [List.cons_prefix_cons, Ne.symm hc.1]
        | cons b d =>
          simp at hc hd; simp only [List.cons_append, List.cons_prefix_cons, ih d x y hc.2 hd.2, List.cons.injEq, and_assoc]
    simp only [List.flatMap_cons, List.cons_append, List.cons_prefix_cons, true_and, List.append_assoc]
    rw [e1, e2, key c d r1 r2 (hl c (by simp)).2 (hm d (by simp)).2]
    have : r1 <+: r2 ↔ (l.flatMap (47 :: ·) ++ [47]) <+: (m.flatMap (47 :: ·) ++ [47]) := by rw [e1, e2, List.cons_prefix_cons]; simp
    rw [this, ih]; constructor
    · rintro ⟨rfl, x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, h⟩; simp at h; exact ⟨h.1.symm, x, h.2⟩
theorem insideReal_proven : InsideReal := by
  intro real s src dst l m hl hm h1 h2
  refine ⟨(l.flatMap (47 :: ·) ++ [47]).isPrefixOf (m.flatMap (47 :: ·) ++ [47]), ?_, by rw [List.isPrefixOf_iff_prefix]; exact names_prefix l m hl hm⟩
  unfold Sh.destinsrc; dsimp only
  rw [bind_run, show (Wz real).call "os.path.realpath(_)" [.str src] s = (.ok (.str (absOf l)), s) by rw [← h1]; rfl]; dsimp only
  rw [bind_run, show (Wz real).call "os.path.realpath(_)" [.str dst] s = (.ok (.str (absOf m)), s) by rw [← h2]; rfl]; dsimp only
  rw [bind_run, withSep_run real s l hl]; dsimp only
  rw [bind_run, withSep_run real s m hm]; rfl
end PyLean.TextLibs.Rt
