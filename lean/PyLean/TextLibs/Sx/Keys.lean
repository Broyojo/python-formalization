import PyLean.TextLibs.Sx.Reader
import PyLean.TextLibs.Ut.Nums

/-! For Lib/xml/sax/saxutils.py: the keys of a dict (numbers of one value, tuples, objects), and the names of the codecs utf-8, ascii and latin-1 -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### Looking for a key among pairs -/
/-- The first pair whose key has P, or none -/
def FindBy (P : V → Prop) (l : List (V × V)) (Yes : V → Prop) (No : Prop) : Prop := (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, ¬P q.1) → P p.1 → Yes p.2) ∧ ((∀ q ∈ l, ¬P q.1) → No)
def findBy (P : V → Bool) (l : List (V × V)) : Option V := (l.find? fun p => P p.1).map Prod.snd
theorem findBy_iff {β : Type} {P : V → Prop} {b : V → Bool} (hP : ∀ x, P x ↔ b x = true) {y : R β} {Yes : V → Prop} {No : Prop} {p : V → R β} {q : R β} (h1 : ∀ v, Yes v ↔ y = p v) (h2 : No ↔ y = q) : ∀ l, FindBy P l Yes No ↔ y = match findBy b l with | some v => p v | none => q
  | [] => ⟨fun g => h2.1 (g.2 (by simp)), fun g => ⟨fun a p b e => by simp at e, fun _ => h2.2 g⟩⟩
  | c :: l => by
    have ih := findBy_iff hP h1 h2 l
    unfold findBy; rw [List.find?_cons]
    cases hc : b c.1 with
    | true => exact ⟨fun g => (h1 _).1 (g.1 [] c l rfl (by simp) ((hP _).2 hc)), fun g => ⟨fun a p b' e n _ => by
        cases a with
        | nil => cases e; exact (h1 _).2 g
        | cons d a => cases e; exact absurd ((hP _).2 hc) (n c (by simp)), fun n => absurd ((hP _).2 hc) (n c (by simp))⟩⟩
    | false =>
      have nc : ¬P c.1 := fun h => by rw [(hP _).1 h] at hc; cases hc
      refine Iff.trans ⟨fun g => ⟨fun a p b' e n m => g.1 (c :: a) p b' (by rw [e]; rfl) (fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ nc) (n q)) m, fun n => g.2 fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ nc) (n q)⟩,
        fun g => ⟨fun a p b' e n m => ?_, fun n => g.2 fun q hq => n q (by simp [hq])⟩⟩ ih
      cases a with
      | nil => cases e; exact absurd m nc
      | cons d a => cases e; exact g.1 a p b' rfl (fun q hq => n q (by simp [hq])) m
/-- `d[k] = v`, where P says which keys are k: a key that is there keeps its place and gets the value; a new one comes last. -/
def StoreBy (P : V → Prop) (l : List (V × V)) (k v : V) (r : List (V × V)) : Prop := (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, ¬P q.1) → P p.1 → r = a ++ (p.1, v) :: b) ∧ ((∀ q ∈ l, ¬P q.1) → r = l ++ [(k, v)])
def storeBy (P : V → Bool) (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | p :: l => if P p.1 = true then (p.1, v) :: l else p :: storeBy P k v l
theorem storeBy_iff {P : V → Prop} {b : V → Bool} (hP : ∀ x, P x ↔ b x = true) {k v} : ∀ {l r}, StoreBy P l k v r ↔ r = storeBy b k v l
  | [], r => ⟨fun q => q.2 (by simp), fun q => ⟨fun a p b e => by simp at e, fun _ => q⟩⟩
  | c :: l, r => by
    unfold storeBy
    by_cases hc : b c.1 = true
    · rw [if_pos hc]
      refine ⟨fun g => g.1 [] c l rfl (by simp) ((hP _).2 hc), fun g => ⟨fun a p b' e n _ => ?_, fun n => absurd ((hP _).2 hc) (n c (by simp))⟩⟩
      cases a with
      | nil => cases e; exact g
      | cons d a => cases e; exact absurd ((hP _).2 hc) (n c (by simp))
    · rw [if_neg hc]
      have nc : ¬P c.1 := fun h => hc ((hP _).1 h)
      have ih := (storeBy_iff hP (k := k) (v := v) (l := l)).2 rfl
      have cons : ∀ {a : List (V × V)}, (∀ q ∈ a, ¬P q.1) → ∀ q ∈ c :: a, ¬P q.1 := fun n q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ nc) (n q)
      constructor
      · intro g
        by_cases h : ∀ q ∈ l, ¬P q.1
        · rw [g.2 (cons h), ih.2 h]; rfl
        · have split : ∀ l : List (V × V), (¬∀ q ∈ l, ¬P q.1) → ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬P q.1) ∧ P p.1 := by
            intro l; induction l with
            | nil => intro h; exact absurd (by simp) h
            | cons d l ih2 =>
              intro h
              by_cases hd : P d.1
              · exact ⟨[], d, l, rfl, by simp, hd⟩
              · obtain ⟨a, p, b, e, n, m⟩ := ih2 fun n => h fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hd) (n q)
                exact ⟨d :: a, p, b, by rw [e]; rfl, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hd) (n q), m⟩
          obtain ⟨a, p, b', e, n, m⟩ := split l h
          rw [g.1 (c :: a) p b' (by rw [e]; rfl) (cons n) m, ih.1 a p b' e n m]; rfl
      · rintro rfl
        refine ⟨fun a p b' e n m => ?_, fun n => by rw [ih.2 fun q hq => n q (by simp [hq])]; rfl⟩
        cases a with
        | nil => cases e; exact absurd m nc
        | cons d a => cases e; rw [ih.1 a p b' rfl (fun q hq => n q (by simp [hq])) m]; rfl

/-! ### Which keys are the same -/
/-- f at each object in v -/
def atObj (f : Nat → V) : V → V | .cons a l => .cons (atObj f a) (atObj f l) | .obj n => f n | v => v
/-- What the object n is compared by: an instance of a subclass of str by its text, and one of a subclass of tuple by the tuple of its members, each of which is taken the same way, d instances within one another. -/
def objKey (s : S) : Nat → Nat → V
  | 0, n => .obj n
  | d + 1, n => match Dt.asTuple s (keyText s (.obj n)) with | .obj m => .obj m | v => atObj (objKey s d) v
/-- What a key is compared by, in a tuple too: an object as `objKey` says, to a depth of 50; every other key by itself. -/
def keyOf (s : S) (v : V) : V := atObj (objKey s 50) v
/-- 1, 1.0 and True are one key, and so are ('u', 5) and ('u', 5.0). -/
def SameKey (s : S) (k q : V) : Prop := Dt.Ut.KeyEq (keyOf s q) (keyOf s k)
def sameKey (s : S) (k q : V) : Bool := Dt.Ut.keyEq (keyOf s q) (keyOf s k)
theorem sameKey_iff {s k} (q : V) : SameKey s k q ↔ sameKey s k q = true := Dt.Ut.keyEq_iff
theorem all_storeBy {s k v l} {P : List (V × V) → Prop} : (∀ r, StoreBy (SameKey s k) l k v r → P r) ↔ P (storeBy (sameKey s k) k v l) := ⟨fun h => h _ ((storeBy_iff sameKey_iff).2 rfl), fun h _ q => by rw [(storeBy_iff sameKey_iff).1 q]; exact h⟩

/-! ### The hash of a key -/
def noHashT (t : String) : X := typeX (cs ("unhashable type: '" ++ t ++ "'"))
/-- `hash(v)`, and with true the hashes of the rest of a tuple in their order: None, numbers, a float, texts and bytes have one; a list, a dict and a bytearray have none; an object is asked. -/
def hashIn : Bool → V → M V
  | true, .cons h t => do let _ ← hashIn false h; hashIn true t
  | false, .cons (.meth n) r => if n = cs "tuple" then hashIn true r else if n = cs "bytes" then return .none else if n = cs "bytearray" then raise (noHashT "bytearray") else call "hash" [.cons (.meth n) r]
  | false, .cons _ _ => raise (noHashT "list")
  | false, .nil => raise (noHashT "list")
  | false, .dict l => if (Dt.Ut.fltOf (.dict l)).isSome = true then return .none else raise (noHashT "dict")
  | false, .obj n => call "hash" [.obj n]
  | false, .meth n => call "hash" [.meth n]
  | _, _ => return .none
def HashIn {β : Type} (w : World) (y : R β) : Bool → V → S → (S → Prop) → Prop
  | true, .cons h t, s, K => HashIn w y false h s fun s => HashIn w y true t s K
  | false, .cons (.meth n) r, s, K => (n = cs "tuple" → HashIn w y true r s K) ∧ (¬n = cs "tuple" → (n = cs "bytes" → K s) ∧ (¬n = cs "bytes" → (n = cs "bytearray" → y = (.error (typeX (cs "unhashable type: 'bytearray'")), s)) ∧
      (¬n = cs "bytearray" → On (w.ask "hash" [.cons (.meth n) r] s) y fun _ s => K s)))
  | false, .cons _ _, s, _ => y = (.error (typeX (cs "unhashable type: 'list'")), s)
  | false, .nil, s, _ => y = (.error (typeX (cs "unhashable type: 'list'")), s)
  | false, .dict l, s, K => ((Dt.Ut.fltOf (.dict l)).isSome = true → K s) ∧ (¬(Dt.Ut.fltOf (.dict l)).isSome = true → y = (.error (typeX (cs "unhashable type: 'dict'")), s))
  | false, .obj n, s, K => On (w.ask "hash" [.obj n] s) y fun _ s => K s
  | false, .meth n, s, K => On (w.ask "hash" [.meth n] s) y fun _ s => K s
  | _, _, s, K => K s
theorem hashIn_iff {β : Type} {w} {y : R β} (b : Bool) (v : V) : ∀ (s : S) (K : S → Prop) (k : V → S → R β), (∀ v s, K s ↔ y = k v s) → (HashIn w y b v s K ↔ y = Then (hashIn b v w s) k) := by
  fun_induction hashIn b v with
  | case1 h t i1 i2 => intro s K k hk; unfold HashIn; simp only [bind_run, then_then]; exact i1 _ _ _ fun _ _ => i2 _ _ _ hk
  | case2 r i => intro s K k hk; unfold HashIn; simp only [not_true, false_implies, and_true, true_implies]; exact i _ _ _ hk
  | case3 r n1 => intro s K k hk; unfold HashIn; simp only [n1, not_false_eq_true, not_true, false_implies, and_true, true_implies, true_and]; exact hk _ _
  | case4 r n1 n2 => intro s K k hk; unfold HashIn; simp only [n1, n2, not_false_eq_true, not_true, false_implies, and_true, true_implies, true_and]; exact Iff.rfl
  | case5 n r n1 n2 n3 => intro s K k hk; unfold HashIn; simp only [n1, n2, n3, not_false_eq_true, false_implies, true_implies, true_and]; exact on_iff fun _ _ => hk _ _
  | case6 h t n => intro s K k hk; unfold HashIn; split <;> first | exact Iff.rfl | (exfalso; simp_all)
  | case7 => intro s K k hk; exact Iff.rfl
  | case8 l h => intro s K k hk; unfold HashIn; simp only [h, not_true, false_implies, and_true, true_implies]; exact hk _ _
  | case9 l h => intro s K k hk; unfold HashIn; exact ⟨fun q => q.2 h, fun q => ⟨fun a => absurd a h, fun _ => q⟩⟩
  | case10 n => intro s K k hk; exact on_iff fun _ _ => hk _ _
  | case11 n => intro s K k hk; exact on_iff fun _ _ => hk _ _
  | case12 b v => intro s K k hk; unfold HashIn; split <;> first | exact hk _ _ | (exfalso; simp_all)
/-- The hash of k, which a dict takes. A TypeError, but not one of a subclass, is told again with the type of k (Objects/dictobject.c:2441-2460); `%T`, the full name of the type of an object, is asked. -/
def hashK (k : V) : M V := fun w s => match hashIn false k w s with
  | (.ok _, s) => (.ok .none, s)
  | (.error e, s) => (if e.mro.head? = some (cs "TypeError") then (if known k = true then raise (toldAgain "dict key" (kindOf k) e.text) else do raise (toldAgain "dict key" (← text (← call "%T" [k])) e.text)) else raise e : M V) w s
def HashK (k : V) (w : World) (s : S) (y : R V) : Prop := ∀ z : R V, HashIn w z false k s (fun s => z = (.ok .none, s)) → (∀ v s, z = (.ok v, s) → y = (.ok .none, s)) ∧ ∀ e s, z = (.error e, s) →
  (e.mro.head? = some (cs "TypeError") → (known k = true → y = (.error (typeX (cs "cannot use '" ++ (kindOf k ++ (cs "' as a " ++ (cs "dict key" ++ (cs " (" ++ (e.text ++ cs ")"))))))), s)) ∧
    (¬known k = true → On (w.ask "%T" [k] s) y fun n s => IsText n s y fun n => y = (.error (typeX (cs "cannot use '" ++ (n ++ (cs "' as a " ++ (cs "dict key" ++ (cs " (" ++ (e.text ++ cs ")"))))))), s))) ∧ (¬e.mro.head? = some (cs "TypeError") → y = (.error e, s))
theorem hashK_iff {k w s y} : HashK k w s y ↔ y = hashK k w s := by
  unfold HashK hashK
  have e : ∀ z : R V, HashIn w z false k s (fun s => z = (.ok .none, s)) ↔ z = Then (hashIn false k w s) fun _ s => (.ok .none, s) := fun z => hashIn_iff false k s _ _ fun _ _ => Iff.rfl
  simp only [e, forall_eq]
  rcases hashIn false k w s with ⟨e | v, s'⟩
  · rw [then_error]
    refine Iff.trans ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact q)⟩⟩ ?_
    dsimp only; simp only [ite_run, bind_run]
    exact if_iff (if_iff Iff.rfl (on_iff fun _ _ => isText_iff fun _ => Iff.rfl)) Iff.rfl
  · exact ⟨fun q => q.1 .none s' rfl, fun q => ⟨fun _ _ h => (by cases h; exact q), fun _ _ h => by cases h⟩⟩

/-! ### `if v` where v can be a float -/
def ifN {β : Type} (v : V) (a b : M β) : M β := if Dt.Ut.numQ v = some 0 then b else ifV v a b
def IfN {β : Type} (v : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := (Dt.Ut.numQ v = some 0 → B s) ∧ (¬Dt.Ut.numQ v = some 0 → IfV v w s y A B)
theorem ifN_iff {β : Type} {v w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfN v w s y A B ↔ y = ifN v a b w s := by unfold ifN; rw [ite_run]; exact if_iff (h2 _) (ifV_iff h1 h2)

/-! ### A key with an == of its own -/
/-- Where the state has a text of which the object n has the hash; its == is asked then. -/
def hashSlot (n : Nat) : T := cs "hash of " ++ Bd.num (n : Int)
def asksEq (s : S) (k q : V) : Bool := match q with | .obj n => decide (s.attrs (hashSlot n) = some k) | _ => false
/-- A key as the dict knows it: by its text, but an object whose hash is given in the state is no text here. -/
def ownKey (s : S) (q : V) : V := match q with | .obj n => (if (s.attrs (hashSlot n)).isSome = true then q else keyText s q) | _ => q
/-- `d[k] = v` for a text k: a key with the hash of k is asked whether it is equal to k, `q == k`, when it is an object with an == of its own; what it raises goes out. The pairs a are behind us. -/
def putAsk (k v : V) : List (V × V) → List (V × V) → M (List (V × V))
  | a, [] => return a ++ [(k, v)]
  | a, p :: l => fun w s => (if asksEq s k p.1 = true then do ifV (← call "==" [p.1, k]) (return a ++ (p.1, v) :: l) (putAsk k v (a ++ [p]) l)
    else if Dt.Ut.keyEq (ownKey s p.1) k = true then return a ++ (p.1, v) :: l else putAsk k v (a ++ [p]) l : M (List (V × V))) w s
def PutAsk {β : Type} (k v : V) (w : World) (y : R β) (K : List (V × V) → S → Prop) : List (V × V) → List (V × V) → S → Prop
  | a, [], s => K (a ++ [(k, v)]) s
  | a, p :: l, s => ((∃ n, p.1 = .obj n ∧ s.attrs (hashSlot n) = some k) → On (w.ask "==" [p.1, k] s) y fun r s => IfV r w s y (fun s => K (a ++ (p.1, v) :: l) s) fun s => PutAsk k v w y K (a ++ [p]) l s) ∧
    (¬(∃ n, p.1 = .obj n ∧ s.attrs (hashSlot n) = some k) → (Dt.Ut.KeyEq (ownKey s p.1) k → K (a ++ (p.1, v) :: l) s) ∧ (¬Dt.Ut.KeyEq (ownKey s p.1) k → PutAsk k v w y K (a ++ [p]) l s))
theorem hasHash_iff {s k q} : (∃ n, q = .obj n ∧ s.attrs (hashSlot n) = some k) ↔ asksEq s k q = true := by unfold asksEq; cases q <;> simp
theorem putAsk_iff {β : Type} {k v w} {y : R β} {K : List (V × V) → S → Prop} {g : List (V × V) → S → R β} (h : ∀ r s, K r s ↔ y = g r s) : ∀ l a s, PutAsk k v w y K a l s ↔ y = Then (putAsk k v a l w s) g
  | [], a, s => h _ _
  | p :: l, a, s => by
    unfold PutAsk putAsk; rw [hasHash_iff, same_k]; simp only [ite_run, then_ite, bind_run, then_then, PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.ifV_then]
    exact if_iff (on_iff fun _ _ => ifV_iff (fun _ => h _ _) fun _ => putAsk_iff h l _ _) (if_iff (h _ _) (putAsk_iff h l _ _))
/-- The pairs are put in one after another. -/
def putAll : List (V × V) → List (V × V) → M (List (V × V)) | [], a => return a | p :: l, a => do putAll l (← putAsk p.1 p.2 [] a)
def PutAll {β : Type} (w : World) (y : R β) (K : List (V × V) → S → Prop) : List (V × V) → List (V × V) → S → Prop | [], a, s => K a s | p :: l, a, s => PutAsk p.1 p.2 w y (fun r s => PutAll w y K l r s) [] a s
theorem putAll_iff {β : Type} {w} {y : R β} {K : List (V × V) → S → Prop} {g : List (V × V) → S → R β} (h : ∀ r s, K r s ↔ y = g r s) : ∀ l a s, PutAll w y K l a s ↔ y = Then (putAll l a w s) g
  | [], _, _ => h _ _
  | p :: l, a, s => by unfold PutAll putAll; rw [bind_run, then_then]; exact putAsk_iff (fun _ _ => putAll_iff h l _ _) _ _ _

/-! ### The names of a codec -/
/-- The aliases of Lib/encodings/aliases.py for utf_8 (:603-611), ascii (:21-34) and latin_1 (:489-501) -/
def utfNames : List String := ["csutf8", "u8", "utf", "utf8", "utf8_ucs2", "utf8_ucs4", "cp65001"]
def asciiNames : List String := ["646", "ansi_x3.4_1968", "ansi_x3_4_1968", "ansi_x3.4_1986", "cp367", "csascii", "ibm367", "iso646_us", "iso_646.irv_1991", "iso_ir_6", "us", "us_ascii"]
def latinNames : List String := ["8859", "cp819", "csisolatin1", "ibm819", "iso8859", "iso8859_1", "iso_8859_1", "iso_8859_1_1987", "iso_ir_100", "l1", "latin", "latin1"]
/-- `bytes.decode(e)` asks the registry of codecs for a name that it does not know itself. encodings.search_function (Lib/encodings/__init__.py:34-110) looks for the name, with one underscore for each run of other characters than letters, digits and dots, among the aliases, then for the same with underscores for the dots, and then for a module of this name, which has no dot. A name with a character beyond ASCII gives a warning on the way; it is not among these. -/
def namedAs (module : String) (l : List String) (e : V) : Bool := match textOf e with
  | some t => t.all (fun c => decide (c ≠ 0 ∧ c < 128)) && (l.any (fun n => decide (codecName t = cs n)) || l.any (fun n => decide ((codecName t).map (fun c => if c = 46 then 95 else c) = cs n)) || decide (codecName t = cs module))
  | none => false
def NamedAs (module : String) (l : List String) (e : V) : Prop := ∃ t, e = .str t ∧ (∀ c ∈ t, c ≠ 0 ∧ c < 128) ∧ (codecName t = cs module ∨ ∃ n ∈ l, codecName t = cs n ∨ (codecName t).map (fun c => if c = 46 then 95 else c) = cs n)
theorem namedAs_iff {m l e} : NamedAs m l e ↔ namedAs m l e = true := by
  unfold NamedAs namedAs; cases e <;> simp [textOf]
  rename_i t; intro _; constructor
  · rintro (h | ⟨n, hn, h | h⟩); exact .inr h; exact .inl (.inl ⟨n, hn, h⟩); exact .inl (.inr ⟨n, hn, h⟩)
  · rintro ((⟨n, hn, h⟩ | ⟨n, hn, h⟩) | h); exact .inr ⟨n, hn, .inl h⟩; exact .inr ⟨n, hn, .inr h⟩; exact .inl h
/-- The name under which the codec of e is known without the registry -/
def codecOf (e : V) : V := if namedAs "utf_8" utfNames e = true then st "utf-8" else if namedAs "ascii" asciiNames e = true then st "ascii" else if namedAs "latin_1" latinNames e = true then st "latin-1" else e
def CodecOf (e c : V) : Prop := (NamedAs "utf_8" utfNames e → c = st "utf-8") ∧ (¬NamedAs "utf_8" utfNames e → (NamedAs "ascii" asciiNames e → c = st "ascii") ∧ (¬NamedAs "ascii" asciiNames e →
  (NamedAs "latin_1" latinNames e → c = st "latin-1") ∧ (¬NamedAs "latin_1" latinNames e → c = e)))
theorem codecOf_iff {e c} : CodecOf e c ↔ c = codecOf e := by
  unfold CodecOf codecOf; simp only [namedAs_iff]
  by_cases a : namedAs "utf_8" utfNames e = true
  · simp [a]
  by_cases b : namedAs "ascii" asciiNames e = true
  · simp [a, b]
  by_cases d : namedAs "latin_1" latinNames e = true <;> simp [a, b, d]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
