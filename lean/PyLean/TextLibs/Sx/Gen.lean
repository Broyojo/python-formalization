import PyLean.TextLibs.Sx.Keys
import PyLean.TextLibs.Pyd.Text

/-! Lib/xml/sax/saxutils.py: escape, unescape, quoteattr (:12-68), _gettextwriter (:71-110) and XMLGenerator (:112-225) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### `s.replace(key, value)` -/
/-- `t.replace(old, new)`: an empty old stands before each character and at the end; else each place of old from the left, without overlap, becomes new. -/
def replT (old new t : T) : T := if old = [] then new ++ t.flatMap (fun c => c :: new) else PyLean.TextLibs.Pdb.Out.Dt.Pd.joinS new (PyLean.TextLibs.Pdb.Out.Dt.Pd.splitS old t.length t)
def ReplT (old new t r : T) : Prop := (old = [] → r = new ++ t.flatMap fun c => c :: new) ∧ (¬old = [] → ∀ l, PyLean.TextLibs.Pdb.Out.Dt.Pd.Split old t l → r = PyLean.TextLibs.Pdb.Out.Dt.Pd.joinS new l)
theorem replT_iff {old new t r} : ReplT old new t r ↔ r = replT old new t := by
  unfold ReplT replT
  by_cases h : old = []
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 h _ ((PyLean.TextLibs.Pdb.Out.Dt.Pd.splitS_iff h _ t (Nat.le_refl _) _).2 rfl), fun q => ⟨fun n => absurd n h, fun _ l hl => by rw [(PyLean.TextLibs.Pdb.Out.Dt.Pd.splitS_iff h _ t (Nat.le_refl _) _).1 hl]; exact q⟩⟩
/-- The type of an argument in a message of Argument Clinic: None is `None`, and at most 50 bytes of a name are shown. -/
def argName (v : V) (s : S) : T := if v = .none then cs "None" else ((UnicodeObj.CodecsPy.cutUtf8 50 ((Im.nameOf v s).map Char.ofNat)).map Char.toNat)
def notText (i : Nat) (v : V) (s : S) : X := typeX (cs "replace() argument " ++ (Bd.num i ++ (cs " must be str, not " ++ argName v s)))
def notBytes (v : V) : X := typeX (cs "a bytes-like object is required, not '" ++ (kindOf v ++ cs "'"))
/-- Bytes ask an object for its memory: an instance of a subclass of str has none, unless the state says that its class has a __buffer__, and at most 100 bytes of the name of its class are shown. Another object may have a __buffer__, so the whole call is asked. -/
def noBuffer (v : V) (s : S) : X := typeX (cs "a bytes-like object is required, not '" ++ ((UnicodeObj.CodecsPy.cutUtf8 100 ((Im.nameOf v s).map Char.ofNat)).map Char.toNat ++ cs "'"))
/-- `t.replace(k, v)` for a text t: an instance of a subclass of str is taken by its text, which is in the state; nothing is asked. The first of the two that is no text is the TypeError. -/
def replaceText (t : T) (k v : V) : M V := fun _ s => match textOf (keyText s k), textOf (keyText s v) with
  | some a, some b => (.ok (.str (replT a b t)), s)
  | none, _ => (.error (notText 1 k s), s)
  | some _, none => (.error (notText 2 v s), s)
def ReplaceText (t : T) (k v : V) (s : S) (y : R V) : Prop := OnSome (textOf (keyText s k)) (fun a => OnSome (textOf (keyText s v)) (fun b => ∀ r, ReplT a b t r → y = (.ok (.str r), s)) (y = (.error (notText 2 v s), s))) (y = (.error (notText 1 k s), s))
theorem replaceText_iff {t k v w s y} : ReplaceText t k v s y ↔ y = replaceText t k v w s := by
  have h : replaceText t k v w s = (onSome (textOf (keyText s k)) (fun a => onSome (textOf (keyText s v)) (fun b => return .str (replT a b t)) (raise (notText 2 v s))) (raise (notText 1 k s)) : M V) w s := by
    unfold replaceText; cases textOf (keyText s k) <;> cases textOf (keyText s v) <;> rfl
  rw [h]; exact onSome_iff (fun _ => onSome_iff (fun _ => by simp only [replT_iff, forall_eq]; exact Iff.rfl) Iff.rfl) Iff.rfl
def bufferSlot (n : Nat) : T := cs "buffer of " ++ Bd.num n
/-- A text of a subclass of str without a __buffer__ -/
def slotless (s : S) (x : V) : Bool := (textOf (keyText s x)).isSome && (match x with | .obj n => (s.attrs (bufferSlot n)).isNone | _ => true)
def Slotless (s : S) (x : V) : Prop := (∃ t, textOf (keyText s x) = some t) ∧ ∀ n, x = .obj n → s.attrs (bufferSlot n) = none
theorem slotless_iff {s x} : Slotless s x ↔ slotless s x = true := by
  unfold Slotless slotless; rw [Bool.and_eq_true, Option.isSome_iff_exists]
  refine and_congr Iff.rfl ?_
  cases x <;> simp
def askRaw (x o k v : V) : M V := fun w s => if slotless s x = true then (.error (noBuffer x s), s) else w.ask "replace" [o, k, v] s
def AskRaw (x o k v : V) (w : World) (s : S) (y : R V) : Prop := (Slotless s x → y = (.error (noBuffer x s), s)) ∧ (¬Slotless s x → y = w.ask "replace" [o, k, v] s)
theorem askRaw_iff {x o k v w s y} : AskRaw x o k v w s y ↔ y = askRaw x o k v w s := by unfold AskRaw; rw [slotless_iff]; exact if_iff Iff.rfl Iff.rfl
/-- The same for bytes and a bytearray, whose type the answer has; an object among k and v is asked by the call as a whole. -/
def replaceRaw (o : V) (t : T) (k v : V) : M V :=
  onSome (rawOf k) (fun a => onSome (rawOf v) (fun b => return (if o = bytesV t then bytesV else arrayV) (replT a b t)) (if known v = true then raise (notBytes v) else askRaw v o k v)) (if known k = true then raise (notBytes k) else askRaw k o k v)
def ReplaceRaw (o : V) (t : T) (k v : V) (w : World) (s : S) (y : R V) : Prop :=
  OnSome (rawOf k) (fun a => OnSome (rawOf v) (fun b => ∀ r, ReplT a b t r → y = (.ok ((if o = bytesV t then bytesV else arrayV) r), s)) ((known v = true → y = (.error (notBytes v), s)) ∧ (¬known v = true → AskRaw v o k v w s y)))
    ((known k = true → y = (.error (notBytes k), s)) ∧ (¬known k = true → AskRaw k o k v w s y))
theorem replaceRaw_iff {o t k v w s y} : ReplaceRaw o t k v w s y ↔ y = replaceRaw o t k v w s :=
  onSome_iff (fun _ => onSome_iff (fun _ => by simp only [replT_iff, forall_eq]; exact Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl askRaw_iff)) (by rw [ite_run]; exact if_iff Iff.rfl askRaw_iff)
/-- `s.replace(k, v)` -/
def replaceAny (o k v : V) : M V := onSome (textOf o) (fun t => replaceText t k v) (onSome (rawOf o) (fun t => replaceRaw o t k v) (method "replace" o [k, v]))
def ReplaceAny (o k v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf o) (fun t => ReplaceText t k v s y) (OnSome (rawOf o) (fun t => ReplaceRaw o t k v w s y) (Method "replace" o [k, v] [] w s y))
theorem replaceAny_iff {o k v w s y} : ReplaceAny o k v w s y ↔ y = replaceAny o k v w s := onSome_iff (fun _ => replaceText_iff) (onSome_iff (fun _ => replaceRaw_iff) method_iff)

/-! ### __dict_replace, escape, unescape, quoteattr -/
/-- `d.items()`: the pairs of a dict in their order; an object is asked, and all else has no items. -/
def itemsM (d : V) : M V := onSome (pairsOf d) (fun l => return V.list (l.map fun p => Dt.tupleV [p.1, p.2])) (method "items" d [])
def ItemsAt (d : V) (w : World) (s : S) (y : R V) : Prop := OnSome (pairsOf d) (fun l => y = (.ok (V.list (l.map fun p => Dt.tupleV [p.1, p.2])), s)) (Method "items" d [] [] w s y)
theorem items_iff {d w s y} : ItemsAt d w s y ↔ y = itemsM d w s := onSome_iff (fun _ => Iff.rfl) method_iff
def dictReplace (n : Nat) (t d : V) : M V := do forA (← itemsM d) (fun x t => do let p ← unpack2 x; replaceAny t p.1 p.2) n t
/-- Pair by pair, each on the answer of the one before -/
def DictReplaceAt (n : Nat) (t d : V) (w : World) (s : S) (y : R V) : Prop := Got (ItemsAt d w s) y fun it s => ForA it (fun x t s z => Unpack2 x w s z fun k v s => ReplaceAny t k v w s z) n t w s y
theorem dictReplace_iff {n t d w s y} : DictReplaceAt n t d w s y ↔ y = dictReplace n t d w s := by
  unfold dictReplace; rw [bind_run]; exact got_iff (fun _ => items_iff) fun _ _ => forA_iff fun _ _ _ _ => by rw [bind_run]; exact unpack2_iff fun _ _ _ => replaceAny_iff
theorem dictReplace_le {n t d} : Le (dictReplace n t d) (dictReplace (n + 1) t d) := le_bind (le_refl _) fun _ => forA_le fun _ _ => le_refl _
def extra (n : Nat) (entities data : V) : M V := ifV entities (dictReplace n data entities) (return data)
def Extra (n : Nat) (entities data : V) (w : World) (s : S) (y : R V) : Prop := IfV entities w s y (DictReplaceAt n data entities w · y) fun s => y = (.ok data, s)
theorem extra_iff {n e d w s y} : Extra n e d w s y ↔ y = extra n e d w s := ifV_iff (fun _ => dictReplace_iff) fun _ => Iff.rfl
theorem extra_le {n e d} : Le (extra n e d) (extra (n + 1) e d) := le_ifV dictReplace_le (le_refl _)
def escapeE (n : Nat) (entities data : V) : M V := do
  let a ← replaceV 38 (cs "&amp;") data
  let b ← replaceV 62 (cs "&gt;") a
  let c ← replaceV 60 (cs "&lt;") b
  extra n entities c
/-- For a text: &, > and < become their entities, in one pass, and then the pairs of entities are replaced, if there are some; an object is asked for each step. -/
def EscapeEAt (n : Nat) (entities data : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf data) (fun t => Extra n entities (.str (t.flatMap fun c => if c = 38 then cs "&amp;" else if c = 60 then cs "&lt;" else if c = 62 then cs "&gt;" else [c])) w s y) <|
  Got (ReplaceV 38 (cs "&amp;") data w s) y fun a s => Got (ReplaceV 62 (cs "&gt;") a w s) y fun b s => Got (ReplaceV 60 (cs "&lt;") b w s) y fun c s => Extra n entities c w s y
theorem escapeE_iff {n e d w s y} : EscapeEAt n e d w s y ↔ y = escapeE n e d w s := by
  have k : (Got (ReplaceV 38 (cs "&amp;") d w s) y fun a s => Got (ReplaceV 62 (cs "&gt;") a w s) y fun b s => Got (ReplaceV 60 (cs "&lt;") b w s) y fun c s => Extra n e c w s y) ↔ y = escapeE n e d w s := by
    unfold escapeE; simp only [bind_run]
    exact got_iff (fun _ => replaceV_iff) fun _ _ => got_iff (fun _ => replaceV_iff) fun _ _ => got_iff (fun _ => replaceV_iff) fun _ _ => extra_iff
  unfold EscapeEAt; rw [k]
  cases h : textOf d with
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some t =>
    cases d <;> cases h
    refine Iff.trans ⟨fun q => q.1 _ rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ (extra_iff.trans (iff_of_eq (congrArg (y = ·) ?_)))
    show _ = extra n e (.str (((t.flatMap _).flatMap _).flatMap _)) w s
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine congrArg (fun z => extra n e (.str (List.flatMap z t)) w s) (funext fun c => ?_)
    by_cases h1 : c = 38
    · subst h1; rfl
    · by_cases h2 : c = 60
      · subst h2; rfl
      · by_cases h3 : c = 62
        · subst h3; rfl
        · simp [h1, h2, h3]
theorem escapeE_le {n e d} : Le (escapeE n e d) (escapeE (n + 1) e d) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => extra_le
def unescapeE (n : Nat) (entities data : V) : M V := do
  let a ← replaceAny data (st "&lt;") (st "<")
  let b ← replaceAny a (st "&gt;") (st ">")
  let c ← extra n entities b
  replaceAny c (st "&amp;") (st "&")
def UnescapeEAt (n : Nat) (entities data : V) (w : World) (s : S) (y : R V) : Prop := Got (ReplaceAny data (st "&lt;") (st "<") w s) y fun a s => Got (ReplaceAny a (st "&gt;") (st ">") w s) y fun b s => Got (Extra n entities b w s) y fun c s => ReplaceAny c (st "&amp;") (st "&") w s y
theorem unescapeE_iff {n e d w s y} : UnescapeEAt n e d w s y ↔ y = unescapeE n e d w s := by
  unfold unescapeE; simp only [bind_run]; exact got_iff (fun _ => replaceAny_iff) fun _ _ => got_iff (fun _ => replaceAny_iff) fun _ _ => got_iff (fun _ => extra_iff) fun _ _ => replaceAny_iff
theorem unescapeE_le {n e d} : Le (unescapeE n e d) (unescapeE (n + 1) e d) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind extra_le fun _ => le_refl _
def three_ : List (V × V) := [(st "\n", st "&#10;"), (st "\r", st "&#13;"), (st "\t", st "&#9;")]
def noMapping (v : V) : X := typeX (cs "'" ++ (kindOf v ++ cs "' object is not a mapping"))
/-- `{**entities, '\n': '&#10;', '\r': '&#13;', '\t':'&#9;'}`: a new dict; a key that is there already keeps its place. An object among the keys that has the hash of one of the three is asked whether it is equal. -/
def withThree (entities : V) : M V := do
  let d ← (if (pairsOf entities).isSome = true then return entities else if known entities = true then raise (noMapping entities) else call "**" [entities] : M V)
  onSome (pairsOf d) (fun l => do let r ← putAll three_ l; return dictV r) (raise badShape)
def WithThree (entities : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => ((pairsOf entities).isSome = true → z = (.ok entities, s)) ∧ (¬(pairsOf entities).isSome = true → (known entities = true → z = (.error (noMapping entities), s)) ∧ (¬known entities = true → z = w.ask "**" [entities] s))) y fun d s =>
  OnSome (pairsOf d) (fun l => PutAll w y (fun r s => y = (.ok (dictV r), s)) [(.str [10], .str (cs "&#10;")), (.str [13], .str (cs "&#13;")), (.str [9], .str (cs "&#9;"))] l s) (y = (.error badShape, s))
theorem withThree_iff {e w s y} : WithThree e w s y ↔ y = withThree e w s := by
  unfold withThree; rw [bind_run]
  exact got_iff (fun _ => by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)) fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact putAll_iff (fun _ _ => Iff.rfl) three_ _ _) Iff.rfl
/-- `c in data` for a character c -/
def holds (c : Nat) (v : V) : M V := onSome (textOf v) (fun t => return .bool (decide (c ∈ t))) (if (rawOf v).isSome = true then raise (notBytes (st "")) else if known v = true then (if v = .none ∨ (numOf v).isSome = true then raise (typeX (cs "argument of type '" ++ (kindOf v ++ cs "' is not a container or iterable"))) else raise badShape) else call "in" [.str [c], v])
def Holds (c : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => (c ∈ t → y = (.ok (.bool true), s)) ∧ (¬c ∈ t → y = (.ok (.bool false), s))) (((rawOf v).isSome = true → y = (.error (notBytes (st "")), s)) ∧ (¬(rawOf v).isSome = true → (known v = true →
  (v = .none ∨ (numOf v).isSome = true → y = (.error (typeX (cs "argument of type '" ++ (kindOf v ++ cs "' is not a container or iterable"))), s)) ∧ (¬(v = .none ∨ (numOf v).isSome = true) → y = (.error badShape, s))) ∧ (¬known v = true → y = w.ask "in" [.str [c], v] s)))
theorem holds_iff {c v w s y} : Holds c v w s y ↔ y = holds c v w s := onSome_iff (fun t => by
  show _ ↔ y = (.ok (.bool (decide (c ∈ t))), s); by_cases h : c ∈ t <;> simp [h]) (by simp only [ite_run]; exact if_iff Iff.rfl (if_iff (if_iff Iff.rfl Iff.rfl) Iff.rfl))
/-- `'a%sb' % v` -/
def wrapS (a : T) (v : V) (b : T) : M V := do let t ← Dt.pctM strN v; return .str (a ++ (t ++ b))
def WrapS (a : T) (v : V) (b : T) (w : World) (s : S) (y : R V) : Prop := Dt.PctAt (fun v K => StrN v w s y K) v s y fun t s => y = (.ok (.str (a ++ (t ++ b))), s)
theorem wrapS_iff {a v b w s y} : WrapS a v b w s y ↔ y = wrapS a v b w s := by unfold wrapS; rw [bind_run]; exact Dt.pctM_iff (w := w) (f := strN) (F := fun v K => StrN v w s y K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl
def quoteE (n : Nat) (entities data : V) : M V := do
  let e ← withThree entities
  let data ← escapeE n e data
  let q ← holds 34 data
  ifV q (do
    let a ← holds 39 data
    ifV a (do let t ← replaceV 34 (cs "&quot;") data; wrapS [34] t [34]) (wrapS [39] data [39])) (wrapS [34] data [34])
/-- The text is escaped with the entities and those of \n, \r and \t. With " and ' in it each " is &quot; and it stands in "; with " alone it stands in ', and else in ". -/
def QuoteEAt (n : Nat) (entities data : V) (w : World) (s : S) (y : R V) : Prop := Got (WithThree entities w s) y fun e s => Got (EscapeEAt n e data w s) y fun d s => Got (Holds 34 d w s) y fun q s => IfV q w s y
  (fun s => Got (Holds 39 d w s) y fun a s => IfV a w s y (fun s => Got (ReplaceV 34 (cs "&quot;") d w s) y fun t s => WrapS [34] t [34] w s y) (WrapS [39] d [39] w · y)) (WrapS [34] d [34] w · y)
theorem quoteE_iff {n e d w s y} : QuoteEAt n e d w s y ↔ y = quoteE n e d w s := by
  unfold quoteE; simp only [bind_run]
  exact got_iff (fun _ => withThree_iff) fun _ _ => got_iff (fun _ => escapeE_iff) fun _ _ => got_iff (fun _ => holds_iff) fun _ _ => ifV_iff (fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => holds_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => replaceV_iff) fun _ _ => wrapS_iff) fun _ => wrapS_iff) fun _ => wrapS_iff
theorem quoteE_le {n e d} : Le (quoteE n e d) (quoteE (n + 1) e d) := le_bind (le_refl _) fun _ => le_bind escapeE_le fun _ => le_refl _
/-- quoteattr(value) in XMLGenerator, without entities -/
def quote (n : Nat) (v : V) : M V := quoteE n (dictV []) v

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
