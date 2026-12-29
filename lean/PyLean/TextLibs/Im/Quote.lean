import PyLean.TextLibs.Xs.Doc
import PyLean.UnicodeObj.Ctype

/-! Lib/imaplib.py: the helpers that make the arguments of a command (:128-143, :1453-1499), with their laws, in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### `bytes(text, encoding)` -/
def runsOf (c i n : Nat) (codec why : String) : X := builtinX "UnicodeEncodeError" ["UnicodeError", "ValueError"] (cs ("'" ++ codec ++ "' codec can't encode character") ++ ((if n = 1 then cs " '" ++ (escaped c ++ (cs "' in position " ++ Bd.num i)) else cs "s in position " ++ (Bd.num i ++ (cs "-" ++ Bd.num (i + n - 1 : Nat)))) ++ cs (": " ++ why)))
/-- The characters that the codec has not, as one run after the other: the first run is named. -/
def codedBy (codec why : String) (ok : Nat → Bool) (f : T → T) (t : T) : M V := match t.dropWhile ok with
  | [] => return bytesV (f t)
  | c :: r => raise (runsOf c (t.takeWhile ok).length (1 + (r.takeWhile (!ok ·)).length) codec why)
def CodedBy (codec why : String) (ok : Nat → Bool) (f : T → T) (t : T) (s : S) (y : R V) : Prop := ((∀ c ∈ t, ok c = true) → y = (.ok (bytesV (f t)), s)) ∧
  ∀ a c m b, t = a ++ c :: (m ++ b) → (∀ d ∈ a, ok d = true) → ok c = false → (∀ d ∈ m, ok d = false) → (∀ d, b.head? = some d → ok d = true) → y = (.error (runsOf c a.length (1 + m.length) codec why), s)
theorem codedBy_iff {codec why ok f t w s y} : CodedBy codec why ok f t s y ↔ y = codedBy codec why ok f t w s := by
  unfold CodedBy codedBy
  obtain ⟨a, b, rfl, ha, hb⟩ := run_has ok t
  have e := run_split _ ha hb
  rw [e.1, e.2]
  cases b with
  | nil =>
    simp only [List.append_nil]
    refine ⟨fun q => q.1 ha, fun q => ⟨fun _ => q, fun a' c m b e _ h => ?_⟩⟩
    have := ha c (by rw [e]; simp); rw [h] at this; cases this
  | cons c r =>
    have hc : ok c = false := hb c rfl
    obtain ⟨m, b, rfl, hm, hb'⟩ := run_has (!ok ·) r
    dsimp only; rw [(run_split _ hm hb').1]
    refine ⟨fun q => q.2 a c m b rfl ha hc (by simpa using hm) (by simpa using hb'), fun q => ⟨fun h => absurd (h c (by simp)) (by rw [hc]; decide), fun a' c' m' b' f' h1 h2 h3 h4 => ?_⟩⟩
    have e2 := run_split ok (a := a') (b := c' :: (m' ++ b')) h1 (fun d e => by cases e; exact h2)
    rw [← f', e.1, e.2] at e2
    obtain ⟨h5, e3⟩ := e2
    obtain ⟨h6, e4⟩ := List.cons.inj e3
    subst h5; subst h6
    have e5 := (run_split (!ok ·) hm hb').1; rw [e4, (run_split (!ok ·) (by simpa using h3) (by simpa using h4)).1] at e5
    rw [e5]; exact q
def noSur (c : Nat) : Bool := !(decide (0xd800 ≤ c) && decide (c ≤ 0xdfff))
def toAscii (t : T) : M V := codedBy "ascii" "ordinal not in range(128)" (· < 128) id t
def toUtf8 (t : T) : M V := codedBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t
/-- A text of characters under 128 is their bytes. -/
def ToAscii (t : T) (s : S) (y : R V) : Prop := CodedBy "ascii" "ordinal not in range(128)" (· < 128) id t s y
def ToUtf8 (t : T) (s : S) (y : R V) : Prop := CodedBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t s y
/-- `bytes(v, enc)`: a text in ascii or utf-8; for all else the builtin is asked. -/
def bytesIn (v enc : V) : M V := match textOf v with
  | some t => if enc = st "ascii" then toAscii t else if enc = st "utf-8" then toUtf8 t else call "bytes" [v, enc]
  | none => call "bytes" [v, enc]
def BytesIn (v enc : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → (enc = st "ascii" → ToAscii t s y) ∧ (¬enc = st "ascii" → (enc = st "utf-8" → ToUtf8 t s y) ∧ (¬enc = st "utf-8" → y = w.ask "bytes" [v, enc] s))) ∧ (textOf v = none → y = w.ask "bytes" [v, enc] s)
theorem bytesIn_iff {v e w s y} : BytesIn v e w s y ↔ y = bytesIn v e w s := by
  refine (optR_iff (p := fun t => (if e = st "ascii" then toAscii t else if e = st "utf-8" then toUtf8 t else call "bytes" [v, e] : M V) w s) (fun t => ?_) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  · simp only [ite_run]; exact if_iff codedBy_iff (if_iff codedBy_iff Iff.rfl)
  · unfold bytesIn; cases textOf v <;> rfl
/-- `self.x`; IMAP4.__getattr__ (:288-292) has its own text for one that is missing. -/
def im (n : String) : M V := fun _ s => match s.attrs (cs ("self." ++ n)) with | some v => (.ok v, s) | none => (.error (builtinX "AttributeError" [] (cs ("Unknown IMAP4 command: '" ++ n ++ "'"))), s)
def Im {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (∀ v, s.attrs (cs ("self." ++ n)) = some v → K v) ∧ (s.attrs (cs ("self." ++ n)) = none → y = (.error (builtinX "AttributeError" [] (cs ("Unknown IMAP4 command: '" ++ n ++ "'"))), s))
theorem im_iff {β : Type} {n w s} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Im s n y K ↔ y = Then (im n w s) k := by
  refine (optR_iff (p := fun v => k v s) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold im; cases s.attrs (cs ("self." ++ n)) <;> rfl
/-- `if isinstance(arg, str): arg = bytes(arg, self._encoding)` -/
def asBytes (arg : V) : M V := isA (isStr arg) arg (cls "str") (do bytesIn arg (← im "_encoding")) (return arg)
def AsBytes (arg : V) (w : World) (s : S) (y : R V) : Prop := IsA (isStr arg) arg (cls "str") w s y (fun s => Im s "_encoding" y fun e => BytesIn arg e w s y) fun s => y = (.ok arg, s)
theorem asBytes_iff {a w s y} : AsBytes a w s y ↔ y = asBytes a w s := isA_iff (fun _ => by rw [bind_run]; exact im_iff fun _ => bytesIn_iff) fun _ => Iff.rfl

/-! ### What a pattern of bytes reads -/
def wantBytes (v : V) : X := if (textOf v).isSome = true then typeX (cs "cannot use a bytes pattern on a string-like object") else typeX (cs "expected string or bytes-like object, got '" ++ (kindOf v ++ cs "'"))
/-- Py_TYPE(v)->tp_name of an object is in the state, cut at 200 bytes in the text. -/
def objClass (v : V) (s : S) : T := match v with
  | .obj n => (match s.attrs (cs "type of " ++ Bd.num n) with | some (.str t) => (UnicodeObj.CodecsPy.cutUtf8 200 (t.map Char.ofNat)).map Char.toNat | _ => cs "object")
  | v => kindOf v
/-- An instance of a subclass of str: its text is in the state. -/
def subText (v : V) (s : S) : Bool := match v with | .obj n => (s.attrs (cs "text of " ++ Bd.num n)).isSome | _ => false
def stringLike : X := typeX (cs "cannot use a bytes pattern on a string-like object")
def noBuffer (c : T) : X := typeX (cs "expected string or bytes-like object, got '" ++ (c ++ cs "'"))
/-- getstring, Modules/_sre/sre.c:502-537: an object is asked for its buffer, and an error of this, whatever it is, becomes a TypeError. -/
def octets (v : V) : M T := match rawOf v with
  | some t => return t
  | none => if known v = true then raise (wantBytes v) else fun w s => if subText v s = true then (.error stringLike, s) else match w.ask "__buffer__" [v] s with
    | (.ok b, s) => (match rawOf b with | some t => (.ok t, s) | none => (.error badShape, s))
    | (.error _, s) => (.error (noBuffer (objClass v s)), s)
def Octets {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ t, rawOf v = some t → K t s) ∧ (rawOf v = none → (known v = true → y = (.error (wantBytes v), s)) ∧ (¬known v = true →
  (subText v s = true → y = (.error stringLike, s)) ∧ (¬subText v s = true → (∀ b s', w.ask "__buffer__" [v] s = (.ok b, s') → (∀ t, rawOf b = some t → K t s') ∧ (rawOf b = none → y = (.error badShape, s'))) ∧
    ∀ e s', w.ask "__buffer__" [v] s = (.error e, s') → y = (.error (noBuffer (objClass v s')), s'))))
theorem octets_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Octets v w s y K ↔ y = Then (octets v w s) k := by
  refine (optR_iff (p := fun t => k t s) (q := if known v = true then (.error (wantBytes v), s) else if subText v s = true then (.error stringLike, s) else match w.ask "__buffer__" [v] s with
    | (.ok b, s) => (match rawOf b with | some t => k t s | none => (.error badShape, s))
    | (.error _, s) => (.error (noBuffer (objClass v s)), s)) (fun t => h t s) (if_iff Iff.rfl (if_iff Iff.rfl ?_))).trans (iff_of_eq (congrArg (y = ·) ?_))
  · rcases w.ask "__buffer__" [v] s with ⟨e | b, s'⟩
    · exact ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩
    · refine Iff.trans ⟨fun q => q.1 b s' rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩ ((optR_iff (p := fun t => k t s') (fun t => h t s') Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_)))
      show _ = match rawOf b with | some t => k t s' | none => (.error badShape, s')
      cases rawOf b <;> rfl
  · unfold octets; cases rawOf v with
    | some t => rfl
    | none =>
      dsimp only; by_cases a : known v = true
      · rw [if_pos a, if_pos a]; rfl
      · rw [if_neg a, if_neg a]; by_cases b : subText v s = true
        · rw [if_pos b]; simp only [b, if_true]; rfl
        · rw [if_neg b]; simp only [b]; rcases w.ask "__buffer__" [v] s with ⟨e | b, s'⟩
          · rfl
          · dsimp only; cases rawOf b <;> rfl

/-! ### The pattern of a quoted string -/
/-- One step inside the quotes: a byte that is no quote and no backslash, or a backslash with the byte behind it, which is no line feed -/
def Piece (u : T) : Prop := (∃ c, u = [c] ∧ c ≠ 34 ∧ c ≠ 92) ∨ ∃ c, u = [92, c] ∧ c ≠ 10
/-- `"(?:[^"\\]|\\.)*+"` -/
def Quoted (t : T) : Prop := ∃ us : List T, t = 34 :: (us.flatten ++ [34]) ∧ ∀ u ∈ us, Piece u
def close : T → Option (T × T)
  | [] => none
  | c :: r => if c = 34 then some ([34], r) else if c = 92 then (match r with | [] => none | d :: r => if d = 10 then none else (close r).map fun x => (92 :: d :: x.1, x.2)) else (close r).map fun x => (c :: x.1, x.2)
theorem close_of {r : T} : ∀ us : List T, (∀ u ∈ us, Piece u) → close (us.flatten ++ 34 :: r) = some (us.flatten ++ [34], r)
  | [], _ => by show close (34 :: r) = _; unfold close; rw [if_pos rfl]; rfl
  | u :: us, h => by
    have ih := close_of (r := r) us fun u m => h u (List.mem_cons_of_mem _ m)
    rcases h u (List.mem_cons_self ..) with ⟨c, rfl, h1, h2⟩ | ⟨c, rfl, h1⟩
    · show close (c :: (us.flatten ++ 34 :: r)) = _; unfold close; rw [if_neg h1, if_neg h2, ih]; rfl
    · show close (92 :: c :: (us.flatten ++ 34 :: r)) = _; unfold close; rw [if_neg (by decide), if_pos rfl]; dsimp only; rw [if_neg h1, ih]; rfl
theorem close_has : ∀ {t a r : T}, close t = some (a, r) → t = a ++ r ∧ ∃ us : List T, a = us.flatten ++ [34] ∧ ∀ u ∈ us, Piece u
  | [], _, _, h => by cases h
  | [c], a, r, h => by
    unfold close at h; split at h
    · rename_i e; cases h; subst e; exact ⟨rfl, [], rfl, by simp⟩
    · split at h
      · cases h
      · cases h
  | c :: d :: t, a, r, h => by
    unfold close at h; split at h
    · rename_i e; cases h; subst e; exact ⟨rfl, [], rfl, by simp⟩
    · rename_i n1; split at h
      · rename_i e; subst e; dsimp only at h; split at h
        · cases h
        · rename_i n2
          obtain ⟨⟨a', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
          obtain ⟨rfl, us, rfl, hu⟩ := close_has h1
          exact ⟨rfl, [92, d] :: us, rfl, fun u m => (List.mem_cons.1 m).elim (fun e => e ▸ .inr ⟨d, rfl, n2⟩) (hu u)⟩
      · rename_i n2
        obtain ⟨⟨a', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
        obtain ⟨e, us, rfl, hu⟩ := close_has h1
        exact ⟨by rw [e]; rfl, [c] :: us, rfl, fun u m => (List.mem_cons.1 m).elim (fun e => e ▸ .inl ⟨c, rfl, n1, n2⟩) (hu u)⟩
/-- The quoted string at the head of t, and the rest -/
def quotedAt : T → Option (T × T) | [] => none | c :: r => if c = 34 then (close r).map fun x => (34 :: x.1, x.2) else none
theorem quotedAt_iff {t q r : T} : (t = q ++ r ∧ Quoted q) ↔ quotedAt t = some (q, r) := by
  constructor
  · rintro ⟨rfl, us, rfl, h⟩
    show quotedAt (34 :: ((us.flatten ++ [34]) ++ r)) = _
    unfold quotedAt; dsimp only; rw [if_pos rfl, List.append_assoc]; show Option.map _ (close (us.flatten ++ 34 :: r)) = _; rw [close_of us h]; rfl
  · intro h; cases t with
    | nil => cases h
    | cons c t =>
      unfold quotedAt at h; dsimp only at h; split at h
      · rename_i e; subst e
        obtain ⟨⟨a, r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h; cases h2
        obtain ⟨rfl, us, rfl, hu⟩ := close_has h1; exact ⟨rfl, us, rfl, hu⟩
      · cases h
def isQuoted (t : T) : Bool := match quotedAt t with | some (_, []) => true | _ => false
theorem isQuoted_iff {t} : isQuoted t = true ↔ Quoted t := by
  constructor
  · intro h; unfold isQuoted at h; split at h
    · rename_i q e; obtain ⟨rfl, k⟩ := quotedAt_iff.2 e; simpa using k
    · cases h
  · intro h; unfold isQuoted; rw [quotedAt_iff.1 ⟨(List.append_nil t).symm, h⟩]
/-- The text without its quoted strings: from left to right each one that begins where the last one has ended or behind a byte that is kept is left out. -/
inductive NoQuotes : T → T → Prop
  | done : NoQuotes [] []
  | quote {q r u : T} : Quoted q → NoQuotes r u → NoQuotes (q ++ r) u
  | keep {c : Nat} {r u : T} : (¬∃ q z, Quoted q ∧ c :: r = q ++ z) → NoQuotes r u → NoQuotes (c :: r) (c :: u)
def unquoted : Nat → T → T
  | 0, _ => []
  | n + 1, t => match quotedAt t with | some (_, r) => unquoted n r | none => match t with | [] => [] | c :: r => c :: unquoted n r
theorem quoted_ne {q : T} (h : Quoted q) : 0 < q.length := by obtain ⟨us, rfl, _⟩ := h; simp
theorem unquoted_law : ∀ n (t : T), t.length < n → NoQuotes t (unquoted n t)
  | 0, _, h => by omega
  | n + 1, t, h => by
    unfold unquoted
    cases e : quotedAt t with
    | some x =>
      obtain ⟨q, r⟩ := x; obtain ⟨rfl, k⟩ := quotedAt_iff.2 e
      have := quoted_ne k; rw [List.length_append] at h
      exact .quote k (unquoted_law n r (by omega))
    | none => cases t with
      | nil => exact .done
      | cons c r => exact .keep (fun ⟨q, z, k, e'⟩ => by rw [quotedAt_iff.1 ⟨e', k⟩] at e; cases e) (unquoted_law n r (by simpa using h))
theorem noQuotes_one {t u v : T} (h : NoQuotes t u) (k : NoQuotes t v) : u = v := by
  induction h generalizing v with
  | done => 
    generalize e : ([] : T) = t at k
    cases k with
    | done => rfl
    | quote q _ => have h1 := quoted_ne q; have h2 := congrArg List.length e; rw [List.length_append] at h2; simp only [List.length_nil] at h2; omega
    | keep => cases e
  | @quote q r u hq _ ih =>
    generalize e : q ++ r = t at k
    cases k with
    | done => have h1 := quoted_ne hq; have h2 := congrArg List.length e; rw [List.length_append] at h2; simp only [List.length_nil] at h2; omega
    | @quote q' r' _ hq' k => have := (quotedAt_iff.1 ⟨rfl, hq⟩).symm.trans (e ▸ quotedAt_iff.1 ⟨rfl, hq'⟩); cases this; exact ih k
    | keep n _ => exact absurd ⟨q, r, hq, e.symm⟩ n
  | @keep c r u n _ ih =>
    generalize e : c :: r = t at k
    cases k with
    | done => cases e
    | quote hq _ => exact absurd ⟨_, _, hq, e⟩ n
    | keep _ k => cases e; rw [ih k]
theorem noQuotes_iff {t u} : NoQuotes t u ↔ u = unquoted (t.length + 1) t := ⟨fun h => noQuotes_one h (unquoted_law _ _ (Nat.lt_succ_self _)), fun h => h ▸ unquoted_law _ _ (Nat.lt_succ_self _)⟩

/-! ### _paren_depth -/
/-- `a - b` for a number b -/
def minus (a : V) (n : Int) : M V := match numOf a with | some i => return .int (i - n) | none => if known a = true then raise (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ cs "' and 'int'"))) else call "-" [a, .int n]
def Minus (a : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf a = some i → y = (.ok (.int (i - n)), s)) ∧ (numOf a = none → (known a = true → y = (.error (typeX (cs "unsupported operand type(s) for -: '" ++ (kindOf a ++ cs "' and 'int'"))), s)) ∧ (¬known a = true → y = w.ask "-" [a, .int n] s))
theorem minus_iff {a n w s y} : Minus a n w s y ↔ y = minus a n w s := by
  refine (optR_iff (p := fun i => (.ok (.int (i - n)), s)) (fun _ => Iff.rfl) (if_iff (c := known a = true) Iff.rfl Iff.rfl)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold minus; cases numOf a with
  | some i => rfl
  | none => dsimp only; rw [ite_run]; rfl
def parenDepth (data depth : V) : M V := do
  let t ← octets data
  let u := unquoted (t.length + 1) t
  minus (← addM depth (.int (u.count 40))) (u.count 41)
/-- depth and the number of ( and less that of ), where a byte inside a quoted string does not count -/
def ParenAt (data depth : V) (w : World) (s : S) (y : R V) : Prop := Octets data w s y fun t s => ∀ u, NoQuotes t u → Got (AddAt depth (.int (u.count 40)) w s) y fun a s => Minus a (u.count 41) w s y
theorem paren_iff {d n w s y} : ParenAt d n w s y ↔ y = parenDepth d n w s := by
  unfold parenDepth; rw [bind_run]
  exact octets_iff fun t s => by simp only [noQuotes_iff, forall_eq, bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => minus_iff

/-! ### _set_quote and _fetch_parts -/
/-- `v[0]`, or `v[-1]` -/
def endOf (v : V) (last : Bool) : M V := match pairsOf v with
  | some l => getD (.int (if last = true then -1 else 0)) l
  | none => match seqOf v with
    | some l => match (if last = true then l.getLast? else l.head?) with | some x => return x | none => raise (rangeX "string")
    | none => if known v = true then raise (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))) else call "[]" [v, .int (if last = true then -1 else 0)]
def EndOf (v : V) (last : Bool) (w : World) (s : S) (y : R V) : Prop := (∀ l, pairsOf v = some l → GetD (.int (if last = true then -1 else 0)) l w s y) ∧ (pairsOf v = none →
  (∀ l, seqOf v = some l → (∀ x, (last = false ∧ ∃ r, l = x :: r) ∨ (last = true ∧ ∃ r, l = r ++ [x]) → y = (.ok x, s)) ∧ (l = [] → y = (.error (rangeX "string"), s))) ∧
  (seqOf v = none → (known v = true → y = (.error (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))), s)) ∧ (¬known v = true → y = w.ask "[]" [v, .int (if last = true then -1 else 0)] s)))
theorem endOf_iff {v b w s y} : EndOf v b w s y ↔ y = endOf v b w s := by
  have inner : ∀ l : List V, ((∀ x, (b = false ∧ ∃ r, l = x :: r) ∨ (b = true ∧ ∃ r, l = r ++ [x]) → y = (.ok x, s)) ∧ (l = [] → y = (.error (rangeX "string"), s))) ↔
      y = (match (if b = true then l.getLast? else l.head?) with | some x => return x | none => raise (rangeX "string") : M V) w s := fun l => by
    cases b with
    | false => cases l with
      | nil => simp; rfl
      | cons x r => simp; rfl
    | true =>
      rcases List.eq_nil_or_concat l with rfl | ⟨r, x, rfl⟩
      · simp; rfl
      · simp; rfl
  refine (optR_iff (p := fun l => getD (.int (if b = true then -1 else 0)) l w s) (fun _ => getD_iff) (optR_iff inner (if_iff Iff.rfl Iff.rfl))).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold endOf; cases pairsOf v with
  | some l => rfl
  | none => dsimp only; cases seqOf v with
    | some l => rfl
    | none => dsimp only; rw [ite_run]; rfl
/-- `'(' + arg + ')'` -/
def inParens (arg : V) : M V := do addM (← addM (st "(") arg) (st ")")
def InParens (arg : V) (w : World) (s : S) (y : R V) : Prop := Got (AddAt (st "(") arg w s) y fun a s => AddAt a (st ")") w s y
theorem inParens_iff {a w s y} : InParens a w s y ↔ y = inParens a w s := by unfold inParens; rw [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => add_iff
def setQuote (arg : V) : M V := do ifV arg (do ifV (← cmpM .eq (← endOf arg false) (st "(")) (do ifV (← cmpM .eq (← endOf arg true) (st ")")) (return arg) (inParens arg)) (inParens arg)) (inParens arg)
/-- A true arg that begins with ( and ends with ) is the answer itself; the end is only looked at when the beginning is right. -/
def SetQuoteAt (arg : V) (w : World) (s : S) (y : R V) : Prop := IfV arg w s y (fun s => Got (EndOf arg false w s) y fun a s => Got (CmpAt .eq a (st "(") w s) y fun r s => IfV r w s y
  (fun s => Got (EndOf arg true w s) y fun a s => Got (CmpAt .eq a (st ")") w s) y fun r s => IfV r w s y (fun s => y = (.ok arg, s)) (InParens arg w · y)) (InParens arg w · y)) (InParens arg w · y)
theorem setQuote_iff {a w s y} : SetQuoteAt a w s y ↔ y = setQuote a w s := ifV_iff (fun _ => by
  simp only [bind_run]; exact got_iff (fun _ => endOf_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => endOf_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => inParens_iff) fun _ => inParens_iff) fun _ => inParens_iff
def upB (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
/-- `v.upper()`: a character may become more than one. -/
def upperM (v : V) : M V := match textOf v with
  | some t => return .str (t.flatMap UnicodeObj.toUpperFull)
  | none => match rawOf v with
    | some t => return (if v = bytesV t then bytesV (t.map upB) else arrayV (t.map upB))
    | none => method "upper" v []
def UpperAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → y = (.ok (.str (t.flatMap UnicodeObj.toUpperFull)), s)) ∧ (textOf v = none →
  (∀ t, rawOf v = some t → y = (.ok (if v = bytesV t then bytesV (t.map upB) else arrayV (t.map upB)), s)) ∧ (rawOf v = none → Method "upper" v [] [] w s y))
theorem upper_iff {v w s y} : UpperAt v w s y ↔ y = upperM v w s := by
  refine (optR_iff (p := fun (t : T) => (.ok (.str (t.flatMap UnicodeObj.toUpperFull)), s)) (fun _ => Iff.rfl) (optR_iff (p := fun t => (.ok (if v = bytesV t then bytesV (t.map upB) else arrayV (t.map upB)), s)) (fun _ => Iff.rfl) method_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold upperM; cases textOf v with
  | some t => rfl
  | none => dsimp only; cases rawOf v <;> rfl
def fetchParts (arg : V) : M V := do ifV (← anyEq (← upperM arg) [st "ALL", st "FULL", st "FAST"]) (return arg) (call "self._set_quote" [arg])
/-- One of the three macros, in any case, is the answer as it was given; all else is that of _set_quote. -/
def FetchPartsAt (arg : V) (w : World) (s : S) (y : R V) : Prop := Got (UpperAt arg w s) y fun u s => Got (AnyEq u w · [st "ALL", st "FULL", st "FAST"] s) y fun r s => IfV r w s y (fun s => y = (.ok arg, s)) fun s => y = w.ask "self._set_quote" [arg] s
theorem fetchParts_iff {a w s y} : FetchPartsAt a w s y ↔ y = fetchParts a w s := by
  unfold fetchParts; simp only [bind_run]
  exact got_iff (fun _ => upper_iff) fun _ _ => got_iff (fun _ => anyEq_iff _ _) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### _quote, _astring and _list_mailbox -/
/-- `v.replace(b, b'\\' + b)` for one byte b -/
def slashed (c : Nat) (v : V) : M V := match rawOf v with
  | some t => let u := t.flatMap fun d => if d = c then [92, c] else [d]; return (if v = bytesV t then bytesV u else arrayV u)
  | none => if (textOf v).isSome = true then raise (typeX (cs "replace() argument 1 must be str, not bytes")) else method "replace" v [bytesV [c], bytesV [92, c]]
def Slashed (c : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, rawOf v = some t → ∀ u, u = (t.flatMap fun d => if d = c then [92, c] else [d]) → y = (.ok (if v = bytesV t then bytesV u else arrayV u), s)) ∧ (rawOf v = none →
  ((textOf v).isSome = true → y = (.error (typeX (cs "replace() argument 1 must be str, not bytes")), s)) ∧ (¬(textOf v).isSome = true → Method "replace" v [bytesV [c], bytesV [92, c]] [] w s y))
theorem slashed_iff {c v w s y} : Slashed c v w s y ↔ y = slashed c v w s := by
  simp only [Slashed, forall_eq]
  refine (optR_iff (p := fun (t : T) => (.ok (if v = bytesV t then bytesV (t.flatMap fun d => if d = c then [92, c] else [d]) else arrayV (t.flatMap fun d => if d = c then [92, c] else [d])), s)) (fun _ => Iff.rfl) (if_iff (c := (textOf v).isSome = true) Iff.rfl method_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold slashed; cases rawOf v with
  | some t => rfl
  | none => dsimp only; rw [ite_run]; rfl
def quote (arg : V) : M V := do
  let a ← slashed 34 (← slashed 92 (← asBytes arg))
  addM (← addM (bytesV [34]) a) (bytesV [34])
/-- The bytes of a text, or the argument itself; each backslash, and then each quote, gets a backslash before it, and quotes stand around the whole. -/
def QuoteAt (arg : V) (w : World) (s : S) (y : R V) : Prop := Got (AsBytes arg w s) y fun a s => Got (Slashed 92 a w s) y fun a s => Got (Slashed 34 a w s) y fun a s => Got (AddAt (bytesV [34]) a w s) y fun a s => AddAt a (bytesV [34]) w s y
theorem quote_iff {a w s y} : QuoteAt a w s y ↔ y = quote a w s := by
  unfold quote; simp only [bind_run]
  exact got_iff (fun _ => asBytes_iff) fun _ _ => got_iff (fun _ => slashed_iff) fun _ _ => got_iff (fun _ => slashed_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => add_iff
/-- `[(){ \x00-\x1f\x7f-\xff%*\\"]` -/
def noAstring (c : Nat) : Bool := decide (c ≤ 32) || decide (127 ≤ c) || [40, 41, 123, 37, 42, 92, 34].contains c
/-- `[(){ \x00-\x1f\x7f-\xff\\"]`: % and * may stand in the pattern of a list. -/
def noList (c : Nat) : Bool := decide (c ≤ 32) || decide (127 ≤ c) || [40, 41, 123, 92, 34].contains c
/-- What is quoted already is the answer; so is what is not empty and has no byte of the class bad. -/
def asIs (bad : Nat → Bool) (arg : V) : M V := do
  let a ← asBytes arg
  let t ← octets a
  if isQuoted t = true then return a else ifV a (do if (← octets a).any bad = true then call "self._quote" [a] else return a) (call "self._quote" [a])
/-- An object is asked for its bytes twice, and in between if it is true. -/
def AsIs (Bad : Nat → Prop) (arg : V) (w : World) (s : S) (y : R V) : Prop := Got (AsBytes arg w s) y fun a s => Octets a w s y fun t s => (Quoted t → y = (.ok a, s)) ∧ (¬Quoted t →
  IfV a w s y (fun s => Octets a w s y fun t s => ((∃ c ∈ t, Bad c) → y = w.ask "self._quote" [a] s) ∧ (¬(∃ c ∈ t, Bad c) → y = (.ok a, s))) fun s => y = w.ask "self._quote" [a] s)
theorem asIs_iff {bad Bad a w s y} (h : ∀ c, bad c = true ↔ Bad c) : AsIs Bad a w s y ↔ y = asIs bad a w s := by
  unfold asIs; simp only [bind_run]
  refine got_iff (fun _ => asBytes_iff) fun a s => octets_iff fun t s => ?_
  have e : ∀ t : T, (∃ c ∈ t, Bad c) ↔ t.any bad = true := fun t => by simp [List.any_eq_true, ← h]
  simp only [← isQuoted_iff, e, ite_run]
  exact if_iff Iff.rfl (ifV_iff (fun _ => by rw [bind_run]; exact octets_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ => Iff.rfl)
def astring (arg : V) : M V := asIs noAstring arg
def listMailbox (arg : V) : M V := asIs noList arg
def AstringAt : V → World → S → R V → Prop := AsIs fun c => c ≤ 32 ∨ 127 ≤ c ∨ c ∈ cs "(){%*\\\""
def ListMailboxAt : V → World → S → R V → Prop := AsIs fun c => c ≤ 32 ∨ 127 ≤ c ∨ c ∈ cs "(){\\\""
theorem astring_iff {a w s y} : AstringAt a w s y ↔ y = astring a w s := asIs_iff fun c => by simp [noAstring, cs, or_assoc]
theorem listMailbox_iff {a w s y} : ListMailboxAt a w s y ↔ y = listMailbox a w s := asIs_iff fun c => by simp [noList, cs, or_assoc]
/-- _atom and _sequence_set: the argument itself -/
def same (arg : V) : M V := return arg
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
