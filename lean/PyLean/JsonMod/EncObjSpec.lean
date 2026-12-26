import PyLean.JsonMod.EncObj

/-!
The exact outcomes of the functions of `EncObj.lean`, on every object and in every world. `Then r R k`
(CoreLibs/Functools/Eff.lean) says that an exception of the operation `r` is the outcome `R`, in the state it leaves, and that `k`
holds after a value. The relations `...Is ... r` say that `r` is the outcome of a step. `EncObjWrong.lean` proves that each
statement leaves one function.
-/

namespace PyLean.JsonMod.EncObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run ite_run)

section
variable {σ α β : Type}

/-! ### `a, b = v` -/

def UnpackIs (W : World σ) (v : Obj) (s : σ) (r : Py (Obj × Obj) × σ) : Prop :=
  (W.iterable v = false → r = (.error (notIterableErr W v), s)) ∧
  (W.iterable v = true → Then (W.iter v s) r fun it s => Then (W.next it s) r fun a s =>
    (a = none → r = (.error (tooFewErr 0), s)) ∧
    ∀ a', a = some a' → Then (W.next it s) r fun b s =>
      (b = none → r = (.error (tooFewErr 1), s)) ∧
      ∀ b', b = some b' → Then (W.next it s) r fun c s =>
        (c = none → r = (.ok (a', b'), s)) ∧ (c ≠ none → r = (.error (tooManyErr (W.size v s)), s)))

theorem unpack_is (W : World σ) (v : Obj) (s : σ) : UnpackIs W v s (unpackE W v s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [unpackE, h, if_true]; rfl
  · have hR : unpackE W v s = (W.iter v >>= fun it => W.next it >>= fun a => match a with
        | none => raise (tooFewErr 0)
        | some a => W.next it >>= fun b => match b with
          | none => raise (tooFewErr 1)
          | some b => W.next it >>= fun c => match c with
            | none => pure (a, b)
            | some _ => fun s => (.error (tooManyErr (W.size v s)), s)) s := by
      simp only [unpackE, h, Bool.true_eq_false, if_false]
      rfl
    refine then_run hR fun it s _ h => then_run h fun a s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact h
    · rintro a' rfl
      refine then_run h fun b s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact h
      · rintro b' rfl
        refine then_run h fun c s _ h => ⟨?_, fun hc => ?_⟩
        · rintro rfl; exact h
        · cases c with
          | none => exact absurd rfl hc
          | some c => exact h

/-! ### `JSONEncoder.__init__` -/

/-- The six options are stored as they are given, in this order. Then, when `separators` is not `None`, it is unpacked, and its two
items are stored; else, when `indent` is not `None`, `item_separator` is `','`; `default` comes last, when it is not `None`. -/
def InitIs (f : {σ : Type} → World σ → Obj → Opts → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (self : Obj) (a : Opts) (s : σ),
    let R := f W self a s
    let last (s : σ) : Prop := (a.default = none' → R = (.ok (), s)) ∧ (a.default ≠ none' → R = W.setattr self "default" a.default s)
    Then (W.setattr self "skipkeys" a.skipkeys s) R fun _ s =>
    Then (W.setattr self "ensure_ascii" a.ensureAscii s) R fun _ s =>
    Then (W.setattr self "check_circular" a.checkCircular s) R fun _ s =>
    Then (W.setattr self "allow_nan" a.allowNan s) R fun _ s =>
    Then (W.setattr self "sort_keys" a.sortKeys s) R fun _ s =>
    Then (W.setattr self "indent" a.indent s) R fun _ s =>
      (a.separators ≠ none' → ∃ q, UnpackIs W a.separators s q ∧ Then q R fun p s =>
        Then (W.setattr self "item_separator" p.1 s) R fun _ s =>
        Then (W.setattr self "key_separator" p.2 s) R fun _ s => last s) ∧
      (a.separators = none' → a.indent ≠ none' →
        Then (W.setattr self "item_separator" (.str ",") s) R fun _ s => last s) ∧
      (a.separators = none' → a.indent = none' → last s)

def InitBody : Prop := InitIs initE

theorem initBody_proven : InitBody := by
  intro σ W self a s
  have last : ∀ s' : σ, ∀ R, R = (if a.default ≠ none' then W.setattr self "default" a.default else pure ()) s' →
      (a.default = none' → R = (.ok (), s')) ∧ (a.default ≠ none' → R = W.setattr self "default" a.default s') := by
    rintro s' R rfl
    exact ⟨fun h => by rw [if_neg (not_not_intro h)]; rfl, fun h => by rw [if_pos h]⟩
  refine then_run (m := W.setattr self "skipkeys" a.skipkeys) rfl fun _ s _ h => ?_
  refine then_run h fun _ s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h =>
    then_run h fun _ s _ h => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [if_pos h1] at h
    exact ⟨_, unpack_is W _ s, then_run h fun p s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h => last s _ h⟩
  · rw [if_neg (not_not_intro h1), if_pos h2] at h
    exact then_run h fun _ s _ h => last s _ h
  · rw [if_neg (not_not_intro h1), if_neg (not_not_intro h2)] at h
    exact last s _ h

/-! ### `JSONEncoder.default` -/

/-- `r` is the outcome of `f'{o.__class__.__name__}'`. -/
def ClassNameIs (W : World σ) (o : Obj) (s : σ) (r : Py String × σ) : Prop :=
  Then (W.getattr o "__class__" s) r fun c s => Then (W.getattr c "__name__" s) r fun n s => r = W.format n s

theorem className_is (W : World σ) (o : Obj) (s : σ) : ClassNameIs W o s (classNameE W o s) :=
  then_run (m := W.getattr o "__class__") rfl fun _ _ _ h => then_run h fun _ _ _ h => h

/-- `default(o)` looks `o.__class__`, then its `__name__` up, and raises a `TypeError` with that name; it never returns. -/
def DefaultIs (f : {σ : Type} → World σ → Obj → EM σ Obj) : Prop :=
  ∀ (σ : Type) (W : World σ) (o : Obj) (s : σ), ∃ q, ClassNameIs W o s q ∧
    Then q (f W o s) fun n s' => f W o s = (.error (.typeError ("Object of type " ++ n ++ " is not JSON serializable")), s')

def DefaultBody : Prop := DefaultIs defaultE

theorem defaultBody_proven : DefaultBody := by
  intro σ W o s
  refine ⟨_, className_is W o s, then_run (m := classNameE W o) rfl fun n s _ h => h⟩

/-! ### `JSONEncoder.encode` -/

/-- `r` is the outcome of `''.join` of these items: a first one that is not a `str` is a `TypeError` with its index and type;
else their concatenation. -/
def JoinIs (W : World σ) (l : List Obj) (r : Py Obj) : Prop :=
  let isStr (o : Obj) : Prop := ∀ x, o = .ref x → W.isStr x = true
  (∀ (i : Nat) (o : Obj), l[i]? = some o → ¬isStr o → (∀ (j : Nat) (a : Obj), j < i → l[j]? = some a → isStr a) →
    r = .error (.typeError ("sequence item " ++ toString i ++ ": expected str instance, " ++
      String.ofList ((W.tpName o).toList.take 80) ++ " found"))) ∧
  ((∀ o ∈ l, isStr o) →
    (∀ ts : List String, l = ts.map .str → r = .ok (.str (ts.foldr (· ++ ·) ""))) ∧
    ((∃ x, Obj.ref x ∈ l) → r = .ok (W.concat l)))

/-- `r` is the outcome of taking the items of `v` for `''.join(v)`. -/
def FastIs (W : World σ) (v : Obj) (s : σ) (r : Py (List Obj) × σ) : Prop :=
  (W.exact v = true → r = (.ok (W.itemsOf v s), s)) ∧
  (W.exact v = false →
    (∀ e t, W.iter v s = (.error e, t) → W.isTypeErr e = true → r = (.error (.typeError "can only join an iterable"), t)) ∧
    (∀ e t, W.iter v s = (.error e, t) → W.isTypeErr e = false → r = (.error e, t)) ∧
    (∀ it t, W.iter v s = (.ok it, t) → r = W.listOf it t))

theorem fast_is (W : World σ) (v : Obj) (s : σ) : FastIs W v s (fastE W v s) := by
  refine ⟨fun h => by simp only [fastE, h, if_true], fun h => ⟨fun e t he hk => ?_, fun e t he hk => ?_, fun it t he => ?_⟩⟩ <;>
    simp only [fastE, h, he, Bool.false_eq_true, if_false]
  · rw [if_pos hk]
  · rw [if_neg (by simp [hk])]

/-- A `str` is encoded by the function that `ensure_ascii` picks. For anything else `self.iterencode(o, _one_shot=True)` is called;
a list or tuple is joined as it is, one of a subclass through its iterator, and of any other object `list(...)` is taken first. -/
def EncodeIs (f : {σ : Type} → World σ → Obj → Obj → EM σ Obj) : Prop :=
  ∀ (σ : Type) (W : World σ) (self o : Obj) (s : σ),
    let R := f W self o s
    Then (isinstE W o .str s) R fun isText s =>
      (isText = true → Then (W.getattr self "ensure_ascii" s) R fun a s => Then (truthE W a s) R fun ascii s =>
        R = W.encodeStr ascii o s) ∧
      (isText = false → Then (W.iterencode self o s) R fun chunks s => Then (isinstE W chunks .seq s) R fun direct s =>
        (direct = true → ∃ q, FastIs W chunks s q ∧ Then q R fun l s => ∃ r, JoinIs W l r ∧ R = (r, s)) ∧
        (direct = false → Then (W.listOf chunks s) R fun l s => ∃ r, JoinIs W l r ∧ R = (r, s)))

def EncodeBody : Prop := EncodeIs encodeE

theorem firstNonStr_some (W : World σ) : ∀ (l : List Obj) (n i : Nat) (o : Obj), l[i]? = some o →
    (¬∀ x, o = .ref x → W.isStr x = true) → (∀ (j : Nat) (a : Obj), j < i → l[j]? = some a → ∀ x, a = .ref x → W.isStr x = true) →
      firstNonStr W n l = some (n + i, o)
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, n, 0, o, h, hn, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases a with
    | str s => exact absurd (fun x hx => nomatch hx) hn
    | ref x =>
      have : W.isStr x = false := by
        cases hx : W.isStr x
        · rfl
        · exact absurd (by rintro y hy; cases hy; exact hx) hn
      simp [firstNonStr, this]
  | a :: l, n, i + 1, o, h, hn, hl => by
    have ih := firstNonStr_some W l (n + 1) i o (by simpa using h) hn
      (fun j b hj hb => hl (j + 1) b (by omega) (by simpa using hb))
    have ha := hl 0 a (by omega) (by simp)
    have e : n + 1 + i = n + (i + 1) := by omega
    rw [e] at ih
    cases a with
    | str s => exact ih
    | ref x => simp only [firstNonStr, ha x rfl, if_true]; exact ih

theorem firstNonStr_none (W : World σ) : ∀ (l : List Obj) (n : Nat), (∀ o ∈ l, ∀ x, o = .ref x → W.isStr x = true) →
    firstNonStr W n l = none
  | [], _, _ => rfl
  | .str _ :: l, n, h => firstNonStr_none W l (n + 1) fun o ho => h o (List.mem_cons_of_mem _ ho)
  | .ref x :: l, n, h => by
    simp only [firstNonStr, h _ List.mem_cons_self x rfl, if_true]
    exact firstNonStr_none W l (n + 1) fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem plain_map : ∀ ts : List String, plain (ts.map .str) = some (ts.foldr (· ++ ·) "")
  | [] => rfl
  | t :: ts => by simp [plain, plain_map ts]

theorem plain_ref : ∀ l : List Obj, (∃ x, Obj.ref x ∈ l) → plain l = none
  | [], h => by simp at h
  | .ref _ :: _, _ => rfl
  | .str _ :: l, ⟨x, h⟩ => by simp [plain, plain_ref l ⟨x, by simpa using h⟩]

theorem join_is (W : World σ) (l : List Obj) : JoinIs W l (joinE W l) := by
  refine ⟨fun i o h hn hl => ?_, fun h => ⟨?_, fun hr => ?_⟩⟩
  · have := firstNonStr_some W l 0 i o h hn hl
    rw [Nat.zero_add] at this
    simp [joinE, this, toString]
  · rintro ts rfl
    simp [joinE, firstNonStr_none W _ 0 h, plain_map]
  · simp [joinE, firstNonStr_none W _ 0 h, plain_ref l hr]

theorem encodeBody_proven : EncodeBody := by
  intro σ W self o s
  refine then_run (m := isinstE W o .str) rfl fun b s _ h => ⟨?_, ?_⟩
  · rintro rfl
    refine then_run h fun a s _ h => then_run h fun b s _ h => ?_
    cases b <;> exact h
  · rintro rfl
    refine then_run h fun chunks s _ h => then_run h fun b s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact ⟨_, fast_is W chunks s, then_run (m := fastE W chunks) h fun l s _ h => ⟨_, join_is W l, h⟩⟩
    · rintro rfl; exact then_run h fun l s _ h => ⟨_, join_is W l, h⟩

/-! ### `JSONEncoder.iterencode` -/

/-- `r` is the outcome of `floatstr(o)`: `NaN`, `Infinity` and `-Infinity` for what is unequal to itself or equal to an
infinity, or, when `allow_nan` is false, a `ValueError` with `repr(o)`; `float.__repr__(o)` for any other. -/
def FloatstrIs (W : World σ) (allowNan o : Obj) (s : σ) (r : Py Obj × σ) : Prop :=
  let special (text : String) (s : σ) : Prop := Then (truthE W allowNan s) r fun ok s =>
    (ok = true → r = (.ok (.str text), s)) ∧
    (ok = false → Then (W.repr o s) r fun t s =>
      r = (.error (.valueError ("Out of range float values are not JSON compliant: " ++ t)), s))
  Then (W.ne o o s) r fun c s => Then (truthE W c s) r fun nan s =>
    (nan = true → special "NaN" s) ∧
    (nan = false → Then (W.eq o inf s) r fun c s => Then (truthE W c s) r fun isInf s =>
      (isInf = true → special "Infinity" s) ∧
      (isInf = false → Then (W.eq o negInf s) r fun c s => Then (truthE W c s) r fun isNeg s =>
        (isNeg = true → special "-Infinity" s) ∧ (isNeg = false → r = W.floatRepr o s)))

theorem then_run2 {m : EM σ α} {g : α → EM σ β} {γ : Type} {f : β → EM σ γ} {s : σ} {R : Py γ × σ} {k : β → σ → Prop}
    (hR : R = ((m >>= g) >>= f) s) (h : ∀ b s', R = f b s' → k b s') :
    Then (m s) R fun a s => Then (g a s) R k := by
  have e : ((m >>= g) >>= f) s = (m >>= fun a => g a >>= f) s := by
    simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
  exact then_run (hR.trans e) fun a s _ h1 => then_run h1 fun b s _ h2 => h b s h2

theorem floatstr_is (W : World σ) (allowNan o : Obj) (s : σ) : FloatstrIs W allowNan o s (floatstrE W allowNan o s) := by
  have special : ∀ (text : String) (s : σ) (R : Py Obj × σ), R = (do
      if ← truthE W allowNan then pure (.str text) else (do let r ← W.repr o; raise (nanErr r)) : EM σ Obj) s →
      Then (truthE W allowNan s) R fun ok s => (ok = true → R = (.ok (.str text), s)) ∧
        (ok = false → Then (W.repr o s) R fun t s =>
          R = (.error (.valueError ("Out of range float values are not JSON compliant: " ++ t)), s)) := by
    intro text s R hR
    refine then_run hR fun b s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact h
    · rintro rfl; exact then_run h fun t s _ h => h
  refine then_run2 (m := W.ne o o) (g := truthE W) rfl fun b s h => ⟨?_, ?_⟩
  · rintro rfl; exact special _ s _ h
  · rintro rfl
    refine then_run2 h fun b s h => ⟨?_, ?_⟩
    · rintro rfl; exact special _ s _ h
    · rintro rfl
      refine then_run2 h fun b s h => ⟨?_, ?_⟩
      · rintro rfl; exact special _ s _ h
      · rintro rfl; exact h

/-- `r` is the outcome of the conversion of `indent`, which reads the attribute again for each use: `None` and a `str` as they are,
and `' ' * self.indent` for anything else. -/
def IndentIs (W : World σ) (self : Obj) (s : σ) (r : Py Obj × σ) : Prop :=
  Then (W.getattr self "indent" s) r fun i s =>
    (i = none' → r = W.getattr self "indent" s) ∧
    (i ≠ none' → Then (W.getattr self "indent" s) r fun i s => Then (isinstE W i .str s) r fun isText s =>
      Then (W.getattr self "indent" s) r fun i s =>
        (isText = true → r = (.ok i, s)) ∧ (isText = false → r = W.spaces i s))

theorem indent_is (W : World σ) (self : Obj) (s : σ) : IndentIs W self s (indentE W self s) := by
  refine then_run (m := W.getattr self "indent") rfl fun i s _ h => ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [if_pos hi] at h; exact h
  · rw [if_neg hi] at h
    refine then_run h fun i s _ h => then_run h fun b s _ h => then_run h fun i s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact h
    · rintro rfl; exact h

/-- `iterencode` reads the attributes in this order, each time it needs one, and calls one of the two encoders with exactly
these arguments: the C one only for a true `_one_shot` when it exists; else it returns a generator that has not started. The second
part is `floatstr`, which that generator calls with the `allow_nan` read here. -/
def IterencodeIs (f : {σ : Type} → World σ → Obj → Obj → Obj → EM σ Ret)
    (floatstr : {σ : Type} → World σ → Obj → Obj → EM σ Obj) : Prop :=
  (∀ (σ : Type) (W : World σ) (self o oneShot : Obj) (s : σ),
    let R := f W self o oneShot s
    let get (name : String) (s : σ) (k : Obj → σ → Prop) : Prop := Then (W.getattr self name s) R k
    get "check_circular" s fun c s => Then (truthE W c s) R fun circular s =>
    get "ensure_ascii" s fun c s => Then (truthE W c s) R fun ascii s =>
    get "allow_nan" s fun allowNan s => ∃ q, IndentIs W self s q ∧ Then q R fun indent s =>
    Then (truthE W oneShot s) R fun one s =>
    get "default" s fun dflt s => get "key_separator" s fun keySep s => get "item_separator" s fun itemSep s =>
    get "sort_keys" s fun sortKeys s => get "skipkeys" s fun skipkeys s =>
      (one = true → W.hasC = true → get "allow_nan" s fun allowNan s =>
        Then (W.makeC ⟨circular, dflt, ascii, indent, keySep, itemSep, sortKeys, skipkeys, allowNan⟩ s) R fun enc s =>
        Then (W.callC enc o s) R fun r s => R = (.ok (.obj r), s)) ∧
      (one = false ∨ W.hasC = false →
        R = (.ok (.gen ⟨circular, dflt, ascii, indent, keySep, itemSep, sortKeys, skipkeys, allowNan⟩ oneShot o), s))) ∧
  (∀ (σ : Type) (W : World σ) (allowNan o : Obj) (s : σ), FloatstrIs W allowNan o s (floatstr W allowNan o s))

def IterencodeBody : Prop := IterencodeIs iterencodeE floatstrE

theorem iterencodeBody_proven : IterencodeBody := by
  refine ⟨?_, fun σ W allowNan o s => floatstr_is W allowNan o s⟩
  intro σ W self o oneShot s
  refine then_run (m := W.getattr self "check_circular") rfl fun c s _ h => then_run h fun circular s _ h =>
    then_run h fun c s _ h => then_run h fun ascii s _ h => then_run h fun allowNan s _ h =>
    ⟨_, indent_is W self s, then_run h fun indent s _ h => ?_⟩
  have h := then_run2 (m := truthE W oneShot) (g := fun b => if b = true then pure W.hasC else pure false)
    (k := fun b s => _ = _) h fun _ _ h => h
  refine ⟨h.1, fun one s h1 => ?_⟩
  have h := (h.2 one s h1).2 (one && W.hasC) s (by cases one <;> rfl)
  refine then_run h fun _ s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h =>
    then_run h fun _ s _ h => ⟨fun h1 h2 => ?_, fun hc => ?_⟩
  · rw [h1, h2] at h
    exact then_run h fun _ s _ h => then_run h fun _ s _ h => then_run h fun _ s _ h => h
  · have : (one && W.hasC) = false := by rcases hc with hc | hc <;> simp [hc]
    rw [this] at h; exact h

end

end PyLean.JsonMod.EncObj
