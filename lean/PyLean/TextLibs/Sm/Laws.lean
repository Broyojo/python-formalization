import PyLean.TextLibs.Sm.Reads

/-! The laws of the methods of a ShareableList, each for a function in the place of the method -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- What is read for a member that was stored: the member itself, and a text or bytes without the NULs at the end. The UTF-8 of a text has room when it is not longer than the place, which is 8 times the number of its characters over 8 and one more. -/
inductive Back : Val → V → Prop
  | int (j) : Back ⟨.int j, none⟩ (.int j)
  | float (y) : Back ⟨fltV y, none⟩ (fltV y)
  | bool (b) : Back ⟨.bool b, none⟩ (.bool b)
  | none : Back ⟨.none, Option.none⟩ .none
  | str {t : T} {k} (v : ∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false) (l : ∀ c, t.getLast? = some c → c ≠ 0)
      (r : ((t ++ List.replicate k 0).flatMap UnicodeObj.utf8EncodeChar).length ≤ 8 * ((t.length + k) / 8 + 1)) : Back ⟨.str (t ++ List.replicate k 0), Option.none⟩ (.str t)
  | bytes {b : T} {k} (l : ∀ c, b.getLast? = some c → c ≠ 0) : Back ⟨bytesV (b ++ List.replicate k 0), Option.none⟩ (bytesV b)
theorem utf8_padded {t : T} {k} (v : ∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false) : utf8 (t ++ List.replicate k 0) = .ok ((t ++ List.replicate k 0).flatMap UnicodeObj.utf8EncodeChar) := by
  refine utf8_ok fun c hc => ?_
  rcases List.mem_append.1 hc with h | h
  · have := (v c h).2; unfold UnicodeObj.isSurrogate at this; unfold noSur; simp at this ⊢; omega
  · rw [(List.mem_replicate.1 h).2]; rfl
theorem back_made {x v c} (h : Back x v) (m : Made x c) : c.read = .ok v := by
  cases h with
  | int j => exact (m.int j rfl).2
  | float y => exact (m.float y rfl).2
  | bool b => exact (m.bool b rfl).2
  | none => exact (m.none rfl).2
  | @str t k v l r =>
    rw [(m.str _ _ rfl (utf8_padded v)).2]
    have : place (.str (t ++ List.replicate k 0)) = 8 * ((t.length + k) / 8 + 1) := by show 8 * ((t ++ List.replicate k 0).length / 8 + 1) = _; simp
    rw [this]; exact str_back v l r
  | @bytes b k l => rw [(m.bytes _ rfl).2, rstrip0_of k l]

/-! ### One item -/
/-- `l[i]`: an i below 0 counts from the end. The items by their format, the key of their back transform and their bytes -/
structure Gets (G : SL → Pos → Except X V) : Prop where
  item : ∀ l c, Holds l c → ∀ k (hk : k < c.length), G l (.num k) = c[k].read ∧ G l (.num ((k : Int) - c.length)) = c[k].read
  int : ∀ l c (k : Nat) j r, Holds l c → c[k]? = some ⟨.int, 0, le8 j ++ r⟩ → fits j → G l (.num k) = .ok (.int j)
  float : ∀ l c (k : Nat) x r, Holds l c → c[k]? = some ⟨.float, 0, le8 (F64.bits x) ++ r⟩ → G l (.num k) = .ok (fltV x)
  bool : ∀ l c (k : Nat) b r, Holds l c → c[k]? = some ⟨.bool, 0, List.replicate 7 0 ++ [if b = true then 1 else 0] ++ r⟩ → G l (.num k) = .ok (.bool b)
  none : ∀ l c (k : Nat) r, Holds l c → c[k]? = some ⟨.none, 3, List.replicate 8 0 ++ r⟩ → G l (.num k) = .ok .none
  str : ∀ l c (k : Nat) n t z, Holds l c → c[k]? = some ⟨.s n, 1, t.flatMap UnicodeObj.utf8EncodeChar ++ List.replicate z 0⟩ → (∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false) → (∀ c, t.getLast? = some c → c ≠ 0) → G l (.num k) = .ok (.str t)
  bytes : ∀ l c (k : Nat) n b z, Holds l c → c[k]? = some ⟨.s n, 2, b ++ List.replicate z 0⟩ → (∀ c, b.getLast? = some c → c ≠ 0) → G l (.num k) = .ok (bytesV b)
  out : ∀ l c (i : Int), Holds l c → (c.length : Int) ≤ i ∨ i < -(2 * c.length + 1) → G l (.num i) = .error (builtinX "IndexError" ["LookupError"] (cs "index out of range"))
  shut : ∀ l n (i : Int), Shut l n → -n ≤ i ∧ i < n → G l (.num i) = .error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'"))
  /-- behind close() too a position that no item has is an IndexError -/
  shutOut : ∀ l n (i : Int), Shut l n → (n : Int) ≤ i ∨ i < -(2 * n + 1) → G l (.num i) = .error (builtinX "IndexError" ["LookupError"] (cs "index out of range"))
  /-- a float that is below 0 or a nan is a plain float in the message -/
  flt : ∀ l k, G l (.flt false k) = .error (builtinX "TypeError" [] (cs "list indices must be integers or slices, not " ++ cut200 k)) ∧ G l (.flt true k) = .error (builtinX "TypeError" [] (cs "list indices must be integers or slices, not " ++ cs "float"))
  other : ∀ l k, G l (.other k) = .error (builtinX "TypeError" [] (cs "'>=' not supported between instances of '" ++ (cut100 k ++ cs "' and 'int'")))
theorem get_at {l c} {k : Nat} {x} (h : Holds l c) (e : c[k]? = some x) : getItem l (.num k) = x.read ∧ x.Ok := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨by rw [((getItem_holds h).1 k hk).1, e], h.ok x (by rw [← e]; exact List.getElem_mem hk)⟩
theorem padded_self {n : Nat} {b : Bytes} {z : Nat} (h : n = (b ++ List.replicate z 0).length) : (⟨.s n, 1, b ++ List.replicate z 0⟩ : Cell).read = decoded (rstrip0 b) ∧ (⟨.s n, 2, b ++ List.replicate z 0⟩ : Cell).read = .ok (bytesV (rstrip0 b)) := by
  have p : padTo n (b ++ List.replicate z 0) = b ++ List.replicate z 0 := by unfold padTo; rw [List.take_of_length_le (by omega), show n - List.length (b ++ List.replicate z 0) = 0 by omega]; exact List.append_nil _
  have q : rstrip0 (b ++ List.replicate z 0) = rstrip0 b := by have := rstrip0_padded (b.length + z) b; unfold padTo at this; rwa [List.take_of_length_le (by omega), show b.length + z - b.length = z by omega] at this
  constructor
  · have := read_str n (b ++ List.replicate z 0); rwa [p, List.take_of_length_le (by omega), q] at this
  · have := read_bytes n (b ++ List.replicate z 0); rwa [p, List.take_of_length_le (by omega), q] at this
theorem getItem_gets : Gets getItem := by
  constructor
  · exact fun l c h k hk => (getItem_holds h).1 k hk
  · exact fun l c k j r h e f => (get_at h e).1.trans (read_int f r)
  · exact fun l c k x r h e => (get_at h e).1.trans (read_float x r)
  · exact fun l c k b r h e => (get_at h e).1.trans (read_bool b r)
  · exact fun l c k r h e => (get_at h e).1.trans (read_none r)
  · intro l c k n t z h e v g
    obtain ⟨e1, ok⟩ := get_at h e
    rw [e1, (padded_self (ok.whole n rfl)).1]
    have := str_back (k := 0) v g (Nat.le_refl _); rw [List.take_of_length_le (Nat.le_refl _), List.replicate_zero, List.append_nil] at this; exact this
  · intro l c k n b z h e g
    obtain ⟨e1, ok⟩ := get_at h e
    rw [e1, (padded_self (ok.whole n rfl)).2]
    have := rstrip0_of 0 g; simp at this; rw [this]
  · exact fun l c i h hi => (getItem_holds h).2 i hi
  · exact fun l n i h hi => getItem_shut h hi
  · exact fun l n i h hi => getItem_shutOut h hi
  · exact fun l k => ⟨rfl, rfl⟩
  · exact fun l k => rfl
/-- _get_packing_format(position) -/
structure GetsFmt (G : SL → Int → Except X T) : Prop where
  item : ∀ l c, Holds l c → ∀ k (hk : k < c.length), G l k = .ok (match c[k].f with | .int => cs "q" | .float => cs "d" | .bool => cs "xxxxxxx?" | .none => cs "xxxxxx?x" | .s n => Bd.num n ++ cs "s") ∧ G l ((k : Int) - c.length) = G l k
  out : ∀ l c (i : Int), Holds l c → c.length ≤ i → G l i = .error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range."))
  shut : ∀ l n (k : Nat), Shut l n → k < n → G l k = .error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'"))
  shutOut : ∀ l n (i : Int), Shut l n → n ≤ i → G l i = .error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range."))
theorem getFmt_neg (l : SL) (k : Nat) (h : k < l.len) : getFmt l ((k : Int) - l.len) = getFmt l k := by
  unfold getFmt; dsimp only; rw [if_neg (show ¬(0 : Int) ≤ (k : Int) - l.len by omega), if_pos (show (0 : Int) ≤ k by omega), show (k : Int) - l.len + l.len = k by omega]
theorem getFmt_gets : GetsFmt getFmt := by
  refine ⟨fun l c h k hk => ⟨?_, ?_⟩, fun l c i h hi => ?_, fun l n k h hk => getFmt_shut h hk, fun l n i h hi => getFmt_over h hi⟩
  · obtain ⟨e, e2⟩ := split_at hk
    have h' := h; rw [e] at h'
    have := getFmt_mid h'; rw [e2] at this; rw [this]; cases c[k].f <;> rfl
  · have := getFmt_neg l k (by rw [h.len]; exact hk); rwa [h.len] at this
  · unfold getFmt; dsimp only; rw [if_pos (show (0 : Int) ≤ i by omega), if_pos (by rw [h.len]; exact hi)]; rfl
/-- _get_back_transform(position)(v): the function that it gives, by what a call of it gives -/
def backFn (l : SL) (p : Int) (v : V) : Except X V := getBack l p >>= fun c => backTo c v
structure GetsBack (G : SL → Int → V → Except X V) : Prop where
  value : ∀ l c (k : Nat) x v, Holds l c → c[k]? = some x → x.code = 0 → G l k v = .ok v
  str : ∀ l c (k : Nat) x t z, Holds l c → c[k]? = some x → x.code = 1 → (∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false) → (∀ c, t.getLast? = some c → c ≠ 0) → G l k (bytesV (t.flatMap UnicodeObj.utf8EncodeChar ++ List.replicate z 0)) = .ok (.str t)
  /-- bytes that are no UTF-8 -/
  bad : ∀ l c (k : Nat) x b e, Holds l c → c[k]? = some x → x.code = 1 → decoded (rstrip0 b) = .error e → G l k (bytesV b) = .error e
  bytes : ∀ l c (k : Nat) x b z, Holds l c → c[k]? = some x → x.code = 2 → (∀ c, b.getLast? = some c → c ≠ 0) → G l k (bytesV (b ++ List.replicate z 0)) = .ok (bytesV b)
  none : ∀ l c (k : Nat) x v, Holds l c → c[k]? = some x → x.code = 3 → G l k v = .ok .none
  /-- a bytearray in the place of bytes -/
  array : ∀ l c (k : Nat) x b, Holds l c → c[k]? = some x → (x.code = 1 → G l k (rawV "bytearray" b) = G l k (bytesV b)) ∧ (x.code = 2 → G l k (rawV "bytearray" b) = .ok (rawV "bytearray" (rstrip0 b)))
  /-- a text has an rstrip() that takes no bytes -/
  text : ∀ l c (k : Nat) x t, Holds l c → c[k]? = some x → x.code = 1 ∨ x.code = 2 → G l k (.str t) = .error (builtinX "TypeError" [] (cs "rstrip arg must be None or str"))
  /-- a value without rstrip() -/
  wrong : ∀ l c (k : Nat) x v, Holds l c → c[k]? = some x → x.code = 1 ∨ x.code = 2 → rawIn v = Option.none → (∀ t, v ≠ .str t) → isObj v = false → G l k v = .error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'rstrip'")))
  out : ∀ l c (i : Int) v, Holds l c → c.length ≤ i → G l i v = .error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range."))
  shut : ∀ l n (k : Nat) v, Shut l n → k < n → G l k v = .error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'"))
  shutOut : ∀ l n (i : Int) v, Shut l n → n ≤ i → G l i v = .error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range."))
theorem back_at {l c} {k : Nat} {x} (h : Holds l c) (e : c[k]? = some x) (v : V) : backFn l k v = backTo x.code v := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨e3, e2⟩ := split_at hk
  have h' := h; rw [e3] at h'
  have := getBack_mid h'; rw [e2, e] at this; unfold backFn; rw [this]; rfl
theorem strip_pad (b : Bytes) (z : Nat) : rstrip0 (b ++ List.replicate z 0) = rstrip0 b := by have := rstrip0_padded (b.length + z) b; unfold padTo at this; rwa [List.take_of_length_le (by omega), show b.length + z - b.length = z by omega] at this
theorem getBack_gets : GetsBack backFn := by
  constructor
  · intro l c k x v h e q; rw [back_at h e, q]; rfl
  · intro l c k x t z h e q v g; rw [back_at h e, q]; unfold backTo; simp only [bytesIn_some.2 rfl]; rw [strip_pad]
    have := str_back (k := 0) v g (Nat.le_refl _); rw [List.take_of_length_le (Nat.le_refl _), List.replicate_zero, List.append_nil] at this; exact this
  · intro l c k x b y h e q g; rw [back_at h e, q]; unfold backTo; simp only [bytesIn_some.2 rfl]; exact g
  · intro l c k x b z h e q g; rw [back_at h e, q]; unfold backTo; simp only [bytesIn_some.2 rfl]; rw [strip_pad]
    have := rstrip0_of 0 g; simp at this; rw [this]
  · intro l c k x v h e q; rw [back_at h e, q]; rfl
  · intro l c k x b h e; rw [back_at h e, back_at h e]; exact ⟨fun q => by rw [q]; rfl, fun q => by rw [q]; rfl⟩
  · intro l c k x t h e q; rw [back_at h e]; rcases q with q | q <;> rw [q] <;> rfl
  · intro l c k x v h e q g n _; rw [back_at h e]
    have b : bytesIn v = Option.none := by
      cases z : bytesIn v with | none => rfl | some b => rw [bytesIn_some.1 z] at g; cases g
    have s : noStrip v = builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'rstrip'")) := by cases v with | str t => exact absurd rfl (n t) | _ => rfl
    rcases q with q | q <;> rw [q] <;> unfold backTo <;> simp only [g, b, s]
  · intro l c i v h hi; unfold backFn getBack; rw [if_pos (by rw [h.len]; exact hi)]; rfl
  · intro l n k v h hk; unfold backFn getBack; rw [if_neg (by rw [h.1]; omega), h.2.2]; rfl
  · intro l n i v h hi; unfold backFn getBack; rw [if_pos (by rw [h.1]; exact hi)]; rfl

/-- `l[i] = v` -/
structure SetsAll (g : SL → Pos → Val → Except X Unit × SL) : Prop where
  item : ∀ l c (k : Nat) x v, Holds l c → c[k]? = some x → 8 ≤ x.data.length → Sets g l c k x.data.length k v ∧ Sets g l c k x.data.length ((k : Int) - c.length) v
  out : ∀ l c (i : Int) v, Holds l c → (c.length : Int) ≤ i ∨ i < -(2 * c.length + 1) → g l (.num i) v = (.error (builtinX "IndexError" ["LookupError"] (cs "assignment index out of range")), l)
  shut : ∀ l n (i : Int) v, Shut l n → -n ≤ i ∧ i < n → g l (.num i) v = (.error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'")), l)
  shutOut : ∀ l n (i : Int) v, Shut l n → (n : Int) ≤ i ∨ i < -(2 * n + 1) → g l (.num i) v = (.error (builtinX "IndexError" ["LookupError"] (cs "assignment index out of range")), l)
  flt : ∀ l k v, g l (.flt false k) v = (.error (builtinX "TypeError" [] (cs "list indices must be integers or slices, not " ++ cut200 k)), l) ∧ g l (.flt true k) v = (.error (builtinX "TypeError" [] (cs "list indices must be integers or slices, not " ++ cs "float")), l)
  other : ∀ l k v, g l (.other k) v = (.error (builtinX "TypeError" [] (cs "'>=' not supported between instances of '" ++ (cut100 k ++ cs "' and 'int'"))), l)
theorem setItem_all : SetsAll setItem := by
  refine ⟨fun l c k x v h e r => ?_, fun l c i v h hi => setItem_out h hi v, fun l n i v h hi => setItem_shut h hi v, fun l n i v h hi => setItem_shutOut h hi v, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨e3, e2⟩ := split_at hk
  subst e
  have a := fun i hi => setItem_sets (l := l) (a := c.take k) (x := c[k]) (b := c.drop (k + 1)) (by rw [← e3]; exact h) r (i := i) hi v
  rw [← e3, e2] at a
  exact ⟨a k (by unfold within; rw [if_pos (by omega)]), a _ (by unfold within; rw [if_neg (by omega), h.len]; omega)⟩
/-- _set_packing_format_and_transform(position, format, value): the format and the key of the back transform of the item become those of format and value; the bytes of the item and all else stay. -/
structure SetsFmt (g : SL → Int → T → Val → Except X Unit × SL) : Prop where
  item : ∀ l c (k : Nat) x f v, Holds l c → c[k]? = some x → f.size ≤ x.data.length → (∀ n, f = .s n → n = x.data.length) → ∀ key, ((∃ t, v.v = .str t) → key = 1) → ((∃ b, v.v = bytesV b) → key = 2) → (v.v = .none → key = 3) → ((∀ t, v.v ≠ .str t) → (∀ b, v.v ≠ bytesV b) → v.v ≠ .none → key = 0) →
    ∃ l', g l k f.text v = (.ok (), l') ∧ l' = { l with shm.buf := l'.shm.buf } ∧ Holds l' (c.set k ⟨f, key, x.data⟩)
  out : ∀ l c (i : Int) t v, Holds l c → c.length ≤ i → g l i t v = (.error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range.")), l)
  shut : ∀ l n (k : Nat) t v, Shut l n → k < n → g l k t v = (.error (builtinX "TypeError" [] (cs "pack_into() argument 2 must be read-write bytes-like object, not None")), l)
  shutOut : ∀ l n (i : Int) t v, Shut l n → n ≤ i → g l i t v = (.error (builtinX "IndexError" ["LookupError"] (cs "Requested position out of range.")), l)
/-- _extract_recreation_code(value): 1 for a text, 2 for bytes, 3 for None, 0 for all else; an object of a subclass counts as one of its class. -/
structure Coded (g : Val → Nat) : Prop where
  str : ∀ t s, g ⟨.str t, s⟩ = 1
  bytes : ∀ b s, g ⟨bytesV b, s⟩ = 2
  none : ∀ s, g ⟨.none, s⟩ = 3
  rest : ∀ v s, (∀ t, v ≠ .str t) → (∀ b, v ≠ bytesV b) → v ≠ .none → g ⟨v, s⟩ = 0
theorem codeOf_coded : Coded codeOf := by
  refine ⟨fun _ _ => rfl, code_bytes, fun _ => rfl, fun v s h1 h2 h3 => ?_⟩
  have n : (lenOf v).isNone = true := by
    cases v with
    | str t => exact absurd rfl (h1 t)
    | dict d => cases q : bytesIn (.dict d) with
      | none => show ((bytesIn (.dict d)).map List.length).isNone = true; rw [q]; rfl
      | some b => exact absurd (bytesIn_some.1 q) (h2 b)
    | _ => rfl
  unfold codeOf; dsimp only; rw [if_pos ⟨n, h3⟩]
theorem setFmt_sets : SetsFmt setFmt := by
  refine ⟨fun l c k x f v h e s w key k1 k2 k3 k0 => ?_, fun l c i t v h hi => ?_, fun l n k t v h hk => ?_, fun l n i t v h hi => by unfold setFmt; rw [if_pos (by rw [h.1]; exact hi)]; rfl⟩
  · have hc : key = codeOf v := by
      obtain ⟨v, z⟩ := v
      by_cases a : ∃ t, v = .str t
      · obtain ⟨t, rfl⟩ := a; exact k1 ⟨t, rfl⟩
      · by_cases b : ∃ t, v = bytesV t
        · obtain ⟨t, rfl⟩ := b; rw [code_bytes]; exact k2 ⟨t, rfl⟩
        · by_cases n : v = .none
          · subst n; exact k3 rfl
          · have a' := fun t q => a ⟨t, q⟩
            have b' := fun t q => b ⟨t, q⟩
            rw [codeOf_coded.rest v z a' b' n]; exact k0 a' b' n
    subst hc
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨e3, e2⟩ := split_at hk
    subst e
    have h' := h; rw [e3] at h'
    obtain ⟨rest, eb⟩ := h'.bytes
    have ok := h'.ok c[k] (by simp)
    let y : Cell := ⟨f, codeOf v, c[k].data⟩
    refine ⟨_, by have := setFmt_mid h' eb f.text v y rfl rfl rfl; rwa [e2] at this, rfl, ?_⟩
    have := holds_put h' eb (y := y) ⟨s, short_of (fun m q => w m q) ok.small, codeOf_lt v, w, ok.small⟩ rfl
    have ss := set_mid (c.take k) c[k] y (c.drop (k + 1)); rw [← e3, e2] at ss; rw [ss]; exact this
  · unfold setFmt; rw [if_pos (by rw [h.len]; exact hi)]; rfl
  · unfold setFmt; rw [if_neg (by rw [h.1]; omega), h.2.2]
    have : packInto none (fmtsAt l + k * 8) (.s 8) (bytesV t) = (.error closedW, none) := rfl
    rw [this]; dsimp only; congr 1; obtain ⟨a, b, m, u⟩ := l; obtain ⟨_, _, h3⟩ := h; cases h3; rfl

/-! ### The layout, len(), format and the way through pickle -/
/-- The text of n parts t -/
def many (n : Nat) (t : String) : T := (List.range n).flatMap fun _ => cs t
structure Layouts (size fmt code : SL → T) (start packs backs : SL → Int) : Prop where
  /-- _list_len is all that is asked, so that this holds of an open and of a closed block, and before there is one. -/
  size : ∀ l n, l.len = n → size l = many (n + 1) "q"
  fmt : ∀ l n, l.len = n → fmt l = many n "8s"
  code : ∀ l n, l.len = n → code l = many n "b"
  /-- the length, the n + 1 offsets, all of 8 bytes -/
  start : ∀ l n, l.len = n → start l = 8 + 8 * (n + 1)
  /-- _list_len and _allocated_offsets, which begin with 0 and end with the bytes of all items -/
  packs : ∀ l c, l.len = c.length → l.offs = ends 0 c → packs l = 8 + 8 * (c.length + 1) + (c.map fun x => x.data.length).sum
  backs : ∀ l c, l.len = c.length → l.offs = ends 0 c → backs l = 8 + 8 * (c.length + 1) + (c.map fun x => x.data.length).sum + 8 * c.length
theorem many_one (n a : Nat) (s : String) (h : cs s = [a]) : List.replicate n a = many n s := by
  unfold many; rw [h]; induction n with | zero => rfl | succ n ih => rw [List.replicate_succ', ih, List.range_succ, List.flatMap_append]; rfl
theorem layouts : Layouts sizeInfo fmtInfo codeInfo dataStart fmtsAt codesAt := by
  have d : ∀ c : List Cell, (datas c).length = (c.map fun x => x.data.length).sum := fun c => by simp [datas, List.length_flatMap]
  constructor
  · intro l n h; unfold sizeInfo; rw [h]; exact many_one _ _ _ rfl
  · intro l n h; unfold fmtInfo many; rw [h]; clear h; induction n with | zero => rfl | succ n ih => rw [List.replicate_succ', List.flatten_append, ih, List.range_succ, List.flatMap_append]; rfl
  · intro l n h; unfold codeInfo; rw [h]; exact many_one _ _ _ rfl
  · intro l n h; unfold dataStart; rw [h]; omega
  · intro l c h o; unfold fmtsAt dataStart; rw [h, o, pick_last, ← d]; show _ + (0 + ((datas c).length : Int)) = _; omega
  · intro l c h o; unfold codesAt fmtsAt dataStart; rw [h, o, pick_last, ← d]; show _ + (0 + ((datas c).length : Int)) + _ = _; omega
/-- len(l) is read from the block. -/
structure Lens (g : Option Bytes → Except X Nat) : Prop where
  all : ∀ l c, Holds l c → g l.shm.buf = .ok c.length
  shut : g none = .error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'"))
  /-- a block with another number at its start -/
  other : ∀ n r, fits n → g (some (le8 n ++ r)) = if n < 0 then .error (builtinX "ValueError" [] (cs "__len__() should return >= 0")) else .ok n.toNat
  small : ∀ b, b.length < 8 → g (some b) = .error (builtinX "error" [] (cs "unpack_from requires a buffer of at least 8 bytes for unpacking 8 bytes at offset 0 (actual buffer size is " ++ (Bd.num b.length ++ cs ")")))
theorem lenL_lens : Lens lenL := by
  refine ⟨fun l c h => lenL_holds h, rfl, fun n r f => ?_, fun b h => ?_⟩
  · unfold lenL; rw [read_at (off := 0) [] (le8 n) r (by simp) rfl (le8_length _)]; dsimp only; rw [de8_le8 f]; rfl
  · unfold lenL readAt; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
    have e : smallX "unpack_from" "unpacking" (8 : Nat) 0 b.length = structX ((cs "unpack_from" ++ (cs " requires a buffer of at least " ++ (Bd.num ((8 : Nat) + (0 : Int)) ++ (cs " bytes for " ++ (cs "unpacking" ++ (cs " " ++ (Bd.num ((8 : Nat) : Int) ++ (cs " bytes at offset " ++ (Bd.num 0 ++ cs " (actual buffer size is "))))))))) ++ (Bd.num b.length ++ cs ")")) := by unfold smallX; simp only [List.append_assoc]
    rw [e, show ((cs "unpack_from" ++ (cs " requires a buffer of at least " ++ (Bd.num ((8 : Nat) + (0 : Int)) ++ (cs " bytes for " ++ (cs "unpacking" ++ (cs " " ++ (Bd.num ((8 : Nat) : Int) ++ (cs " bytes at offset " ++ (Bd.num 0 ++ cs " (actual buffer size is ")))))))))) = cs "unpack_from requires a buffer of at least 8 bytes for unpacking 8 bytes at offset 0 (actual buffer size is " by decide +kernel]; rfl
structure Formats (g : SL → Except X T) : Prop where
  all : ∀ l c, Holds l c → g l = .ok (c.flatMap fun x => match x.f with | .int => cs "q" | .float => cs "d" | .bool => cs "xxxxxxx?" | .none => cs "xxxxxx?x" | .s n => Bd.num n ++ cs "s")
  /-- behind close() the format of an empty list is still the empty text: nothing is read for it. -/
  shut : ∀ l n, Shut l n → (n = 0 → g l = .ok []) ∧ (0 < n → g l = .error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'NoneType'")))
theorem formatL_formats : Formats formatL := by
  refine ⟨fun l c h => ?_, fun l n h => ⟨fun p => by unfold formatL; rw [h.1, p]; rfl, fun p => ?_⟩⟩
  · rw [formatL_eq h]; rfl
  · unfold formatL; rw [h.1]; cases n with | zero => omega | succ n => unfold formatFrom; rw [getFmt_shut h (k := 0) (by omega)]; rfl
/-- __reduce__(): the class of the object, the name of the block as the keyword name, and an empty tuple of arguments; the call gives a list with the length, the offsets and the bytes of this one, when SharedMemory(name) finds the block. -/
structure Reduces (g : T → SL → Again) : Prop where
  what : ∀ k l, g k l = { cls := k, name := l.shm.name, args := [] }
  back : ∀ k l c mk b, Holds l c → l.shm.name ≠ .none → mk l.shm.name none = .ok b → b.buf = l.shm.buf → (g k l).call mk = (.ok { l with shm := b }, some (l.shm.name, none))
theorem reduceL_reduces : Reduces reduceL := ⟨fun _ _ => rfl, fun _ l c mk b h n m e => slInit_inits.attach mk l.shm.name l c b n h m e⟩

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
