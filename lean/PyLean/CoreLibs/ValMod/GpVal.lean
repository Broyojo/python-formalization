import PyLean.CoreLibs.ValMod.UuVal
import PyLean.CoreLibs.ValMod.CgVal
import PyLean.CoreLibs.ValMod.QeVal
import PyLean.CoreLibs.EmailRest.EwLaws

/-!
`get_payload` on actual values: Lib/email/message.py:249-341

The state is the list of the defects that were given to `policy.handle_defect`.
-/

namespace PyLean.CoreLibs.ValMod.Gp

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.TextLibs.Url (Enc)
open PyLean.TextLibs.Em (one64 Oct)
open PyLean.TextLibs.Binascii (a2bQp noCL)
open PyLean.TextLibs.Quopri (encodestringC)
open PyLean.TextLibs.Op (oneOf over)
open Mg (encOf tryX_any)
open Csv (escB back8 low8)
open Cg (Dec rawE)

structure Msg where
  /-- `_payload`: None, a text, bytes or a list -/
  payload : V
  /-- The text of the header Content-Transfer-Encoding -/
  cte : Option T
  /-- `get_content_charset('ascii')` -/
  charset : T
  /-- `b.decode(name, 'replace')` for a codec that is not in encOf -/
  dec : T → T → Dec
/-- `b.decode(name, 'replace')` -/
def soft (o : T → T → Dec) (n b : T) : Dec := match encOf n with
  | some .ascii => .text (b.map fun c => if c < 128 then c else 0xFFFD)
  | some .latin1 => .text b
  | some .utf8 => (match TextLibs.Url.decodeWith .utf8 .replace b with | .ok t => .text t | .error _ => .fails)
  | none => o n b
/-- `_encoded_words.decode_b`, the body in EmailRest: the bytes, and the classes of the defects -/
def b64F (b : T) : T × List V := match (EmailRest.runC (EmailRest.decodeB (EmailRest.ewOut1 (fun _ t => t) (fun _ t => t)).W (.str b)) []).1 with
  | .ok (.tup [.str d, .lst l]) => (d, l.map fun v => match v with | .clo n _ => .name n | _ => .none)
  | _ => ([], [.none])
def typeN : V → T | .none => cs "<class 'NoneType'>" | .str _ => cs "<class 'str'>" | .byt _ => cs "<class 'bytes'>" | _ => cs "<class 'list'>"
/-- `l[i]` -/
def itemV (l : List V) (i : Int) : Except V V := match (if i < 0 then (if i + l.length < 0 then none else l[(i + l.length).toNat]?) else l[i.toNat]?) with
  | some v => .ok v
  | none => .error (.exc "IndexError" [.str (cs "list index out of range")])
def noAttr (t : String) : V := .exc "AttributeError" [.str (cs t)]
def gpC (m : Msg) (n : String) (a : List V) : M (List V) V V := match n, a with
  | "_.is_multipart()", [_] => pure (.bool (match m.payload with | .lst _ => true | _ => false))
  | "_[_]", [.lst l, .int i] => fun s => (itemV l i, s)
  | "type(_)", [v] => pure (.str (typeN v))
  | "_ % _", [.str f, .str b] => pure (.str (f.take (f.length - 2) ++ b))
  | "_.get(_, _)", [_, _, d] => pure (match m.cte with | some t => .str t | none => d)
  | "_.strip()", [.str t] => pure (.str (strip t))
  | "_.lower()", [.str t] => pure (.str (lower t))
  | "utils._has_surrogates(_)", [.str t] => pure (.bool (t.any UnicodeObj.isSurrogate))
  | "_.encode(_, _)", [.str t, _, _] => fun s => ((escB t).map .byt, s)
  | "_.encode(_)", [.str t, _] => pure (.byt (rawE t))
  | "_.get_content_charset(_)", _ => pure (.str m.charset)
  | "_.decode(_, _)", [.byt b, .str n, _] => match soft m.dec n b with | .text t => pure (.str t) | .fails => raise (.exc "UnicodeDecodeError" []) | .unknown => raise (.exc "LookupError" [])
  | "quopri.decodestring(_)", [.byt b] => match a2bQp (.bytes b) false with | .ok d => pure (.byt d) | .error _ => unmodelled
  | "quopri.decodestring(_)", [.none] => raise (.exc "TypeError" [.str (cs "argument should be bytes, buffer or ASCII string, not 'NoneType'")])
  | "_.splitlines()", [.byt b] => pure (.lst ((Uu.splitB b).map .byt))
  | "_.splitlines()", [.none] => raise (noAttr "'NoneType' object has no attribute 'splitlines'")
  | "_.join(_)", [_, .lst l] => pure (.byt (Uu.J l))
  | "decode_b(_)", [.byt b] => pure (.tup [.byt (b64F b).1, .lst (b64F b).2])
  | "_decode_uu(_)", [.byt b] => fun s => (Uu.uuF b, s)
  | "_decode_uu(_)", [.none] => raise (noAttr "'NoneType' object has no attribute 'splitlines'")
  | "_.handle_defect(_, _)", [_, _, d] => fun s => (.ok .none, s ++ [d])
  | _, _ => unmodelled
def Bgp (m : Msg) : World (List V) V := { vW (fun _ _ => none) cmps with
  call := gpC m
  isExc := fun c v => isExcV c v || (match v with | .exc d _ => c == "ValueError" && d == "binascii.Error" | _ => false)
  test := fun n a => match n, a with
    | "isinstance(_, list)", [v] => pure (match v with | .lst _ => true | _ => false)
    | "isinstance(_, str)", [v] => pure (match v with | .str _ => true | _ => false)
    | "hasattr(_, 'cte')", _ => pure false
    | "_ == _", [.str a, .str b] => pure (a == b)
    | _, _ => unmodelled
  text := fun v => match v with | .str t => pure t | _ => unmodelled
  pair := fun v => match v with | .tup [a, b] => pure (a, b) | _ => unmodelled
  attr := fun n _ => if n = "_payload" then pure m.payload else pure (.name n) }
/-- The bytes that are decoded, and the fuel: more than the defects of base64 -/
def bytesOf (m : Msg) : T := match m.payload with | .byt b => b | .str t => (match escB t with | .ok b => b | .error _ => rawE t) | _ => []
def fuel (m : Msg) : Nat := (b64F (Uu.splitB (bytesOf m)).flatten).2.length + 1
def gpF (m : Msg) (i : Option Int) (decode : Bool) : Except V V × List V := runG (getPayload (gW (Bgp m)) (fuel m) (.name "self", some (match i with | some i => .int i | none => .none), some (.bool decode))) []

/-! ### The law -/

/-- The encoding that the header names -/
def cteOf (m : Msg) : T := lower (strip (m.cte.getD []))
/-- The text stands for the bytes: the characters below 128, and U+DC80 to U+DCFF for the bytes 80 to FF. -/
def Stands (t b : T) : Prop := (∀ c ∈ b, c < 256) ∧ t = b.map fun c => if c < 128 then c else c + 0xDC00
/-- What is decoded: bytes; for a text the bytes that it stands for, or, if it stands for none, those of raw-unicode-escape -/
inductive Bytes : V → T → Prop
  | bytes {b} : Bytes (.byt b) b
  | text {t b} : Stands t b → Bytes (.str t) b
  | raw {t b} : (∀ b, ¬Stands t b) → Cg.Raw t b → Bytes (.str t) b
def isUu (c : T) : Prop := c = cs "x-uuencode" ∨ c = cs "uuencode" ∨ c = cs "uue" ∨ c = cs "x-uue"
instance (c : T) : Decidable (isUu c) := by unfold isUu; infer_instance
def IsList (v : V) : Prop := ∃ l, v = .lst l
/-- a multipart -/
def ListLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  (∀ m l i d, m.payload = .lst l →
    (d = true → f m i d = (.ok .none, [])) ∧
    (d = false → (i = none → f m i d = (.ok (.lst l), [])) ∧
      ∀ k : Int, i = some k → (∀ n : Nat, n < l.length → k = n ∨ k = (n : Int) - l.length → ∃ v, l[n]? = some v ∧ f m i d = (.ok v, [])) ∧
        (k < -l.length ∨ l.length ≤ k → f m i d = (.error (.exc "IndexError" [.str (cs "list index out of range")]), []))))
/-- an index for something else -/
def IndexLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  (∀ m k d, ¬IsList m.payload → f m (some k) d = (.error (.exc "TypeError" [.str (cs "Expected list, got " ++ typeN m.payload)]), []))
/-- None or bytes, not decoded -/
def PlainLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  (∀ m, m.payload = .none ∨ (∃ b, m.payload = .byt b) → f m none false = (.ok m.payload, []))
/-- a text, not decoded -/
def SoftLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  (∀ m t, m.payload = .str t →
    ((∀ c ∈ t, UnicodeObj.isSurrogate c = false) ∨ (∀ b, ¬Stands t b) → f m none false = (.ok (.str t), [])) ∧
    ∀ b, Stands t b → (∃ c ∈ b, 128 ≤ c) →
      (∀ e u, encOf m.charset = some e → (∀ c ∈ u, e.fits c) → e.bytesOf u = b → f m none false = (.ok (.str u), [])) ∧
      ((encOf m.charset = some .ascii ∨ encOf m.charset = none ∧ m.dec m.charset b = .unknown) → f m none false = (.ok (.str (b.map fun c => if c < 128 then c else 0xFFFD)), [])) ∧
      ∀ u, encOf m.charset = none → m.dec m.charset b = .text u → f m none false = (.ok (.str u), []))
/-- a message without a payload, decoded -/
def NoneLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  (∀ m, m.payload = .none →
    (cteOf m = cs "quoted-printable" → f m none true = (.error (.exc "TypeError" [.str (cs "argument should be bytes, buffer or ASCII string, not 'NoneType'")]), [])) ∧
    (cteOf m = cs "base64" ∨ isUu (cteOf m) → f m none true = (.error (.exc "AttributeError" [.str (cs "'NoneType' object has no attribute 'splitlines'")]), [])) ∧
    (cteOf m ≠ cs "quoted-printable" → cteOf m ≠ cs "base64" → ¬isUu (cteOf m) → f m none true = (.ok .none, [])))
/-- a text or bytes, decoded -/
def DecodeLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop :=
  ∀ m b, Bytes m.payload b →
    (cteOf m = cs "quoted-printable" → ∀ x, Oct x → noCL x = true → b = encodestringC x false false ∨ b = encodestringC x true false → f m none true = (.ok (.byt x), [])) ∧
    (cteOf m = cs "base64" → ∀ x, Oct x → (Uu.splitB b).flatten = one64 x → f m none true = (.ok (.byt x), [])) ∧
    (isUu (cteOf m) → (∃ x, Uu.uuF b = .ok x ∧ f m none true = (.ok x, [])) ∨ ∃ e, Uu.uuF b = .error e ∧ f m none true = (.ok (.byt b), [])) ∧
    (cteOf m ≠ cs "quoted-printable" → cteOf m ≠ cs "base64" → ¬isUu (cteOf m) → f m none true = (.ok (.byt b), []))
def GetLaw (f : Msg → Option Int → Bool → Except V V × List V) : Prop := ListLaw f ∧ IndexLaw f ∧ PlainLaw f ∧ SoftLaw f ∧ NoneLaw f ∧ DecodeLaw f
/-- What it does for every payload that is no list, one line for each case -/
def nameT (m : Msg) : Except V V := .ok (.str (cteOf m))
theorem cte_run (m : Msg) (c : List (List V)) (s : List V) : (gW (Bgp m)).call "_.get(_, _)" [.name "self", (gW (Bgp m)).s "content-transfer-encoding", (gW (Bgp m)).s ""] ⟨s, c⟩ = (.ok (.str (m.cte.getD [])), ⟨s, c⟩) := by
  show (Except.ok (match m.cte with | some t => V.str t | none => .str []), _) = _
  cases m.cte <;> rfl
theorem list_case (m : Msg) (l : List V) (h : m.payload = .lst l) (i : Option Int) (d : Bool) : gpF m i d = (if d = true then .ok .none else match i with | none => .ok (.lst l) | some k => itemV l k, []) := by
  obtain ⟨pl, ct, ch, de⟩ := m
  dsimp only at h; subst h
  cases d <;> cases i <;> rfl
theorem multi_run (m : Msg) (h : ¬IsList m.payload) (c : List (List V)) (s : List V) : asks (gW (Bgp m)) "_.is_multipart()" [.name "self"] ⟨s, c⟩ = (.ok false, ⟨s, c⟩) := by
  obtain ⟨pl, ct, ch, de⟩ := m
  cases pl <;> first | rfl | exact absurd ⟨_, rfl⟩ h
theorem index_case (m : Msg) (h : ¬IsList m.payload) (k : Int) (d : Bool) : gpF m (some k) d = (.error (.exc "TypeError" [.str (cs "Expected list, got " ++ typeN m.payload)]), []) := by
  obtain ⟨pl, ct, ch, de⟩ := m
  cases pl <;> first | rfl | exact absurd ⟨_, rfl⟩ h
def rest (m : Msg) (d : Bool) : M (G (List V)) V V := if d = false then readable (gW (Bgp m)) (.name "self") m.payload else decoded (gW (Bgp m)) (fuel m) (.name "self") m.payload (.str (cteOf m))
theorem other_case (m : Msg) (h : ¬IsList m.payload) (d : Bool) : gpF m none d = runG (rest m d) [] := by
  have hm := multi_run m h [] []
  have z : ∀ (α : Type) (x : α) (f : α → M (G (List V)) V V) s, ((pure x : M (G (List V)) V α) >>= f) s = f x s := fun _ _ _ _ => rfl
  have a1 : ∀ s, (gW (Bgp m)).attr "_payload" (.name "self") s = (.ok m.payload, s) := fun s => by
    show (((if "_payload" = "_payload" then pure m.payload else pure (.name "_payload") : M (List V) V V) s.a).1, (⟨((if "_payload" = "_payload" then pure m.payload else pure (.name "_payload") : M (List V) V V) s.a).2, s.cells⟩ : G (List V))) = _
    rw [if_pos rfl]; rfl
  have a2 : ∀ (t : T) s, (gW (Bgp m)).test "hasattr(_, 'cte')" [.str t] s = (.ok false, s) := fun _ _ => rfl
  have a3 : ∀ (t : T) s, (gW (Bgp m)).text (.str t) s = (.ok t, s) := fun _ _ => rfl
  have a4 : ∀ (t : T) s, (gW (Bgp m)).call "_.strip()" [(gW (Bgp m)).str t] s = (.ok (.str (strip t)), s) := fun _ _ => rfl
  have a5 : ∀ (t : T) s, (gW (Bgp m)).call "_.lower()" [.str t] s = (.ok (.str (lower t)), s) := fun _ _ => rfl
  have a6 : ∀ s, (gW (Bgp m)).truth (.bool d) s = (.ok d, s) := fun _ => rfl
  unfold gpF runG getPayload; dsimp only [Option.getD_some]
  rw [bind_run, hm]; dsimp only
  rw [if_neg (by simp), if_pos (show (gW (Bgp m)).isNone V.none = true from rfl), z, if_neg (by simp), bind_run, a1]; dsimp only
  rw [bind_run, cte_run]; dsimp only
  rw [bind_run, a2]; dsimp only
  rw [if_neg (by simp), bind_run, a3]; dsimp only
  rw [bind_run, a4]; dsimp only
  rw [bind_run, a5]; dsimp only
  rw [bind_run, a6]; rfl
theorem plain_case (m : Msg) (h : m.payload = .none ∨ ∃ b, m.payload = .byt b) : gpF m none false = (.ok m.payload, []) := by
  rw [other_case m (by rintro ⟨l, hl⟩; rcases h with h | ⟨b, h⟩ <;> rw [h] at hl <;> cases hl)]
  obtain ⟨pl, ct, ch, de⟩ := m
  dsimp only at h
  rcases h with rfl | ⟨b, rfl⟩ <;> rfl
/-! Not decoded -/
theorem read_run (m : Msg) (t : T) (h : m.payload = .str t) : gpF m none false = (if t.any UnicodeObj.isSurrogate = true then (match escB t with
    | .ok b => (match soft m.dec m.charset b with | .text u => .ok (.str u) | .fails => .error (.exc "UnicodeDecodeError" []) | .unknown => .ok (.str (b.map fun c => if c < 128 then c else 0xFFFD)))
    | .error _ => .ok (.str t)) else .ok (.str t), []) := by
  rw [other_case m (by rintro ⟨l, hl⟩; rw [h] at hl; cases hl)]
  obtain ⟨pl, ct, ch, de⟩ := m
  dsimp only at h; subst h
  unfold rest runG readable; rw [if_pos rfl]
  have a1 : andB ((gW (Bgp ⟨.str t, ct, ch, de⟩)).test "isinstance(_, str)" [.str t]) (asks (gW (Bgp ⟨.str t, ct, ch, de⟩)) "utils._has_surrogates(_)" [.str t]) ⟨[], []⟩ = (.ok (t.any UnicodeObj.isSurrogate), ⟨[], []⟩) := rfl
  rw [bind_run, a1]; dsimp only
  cases t.any UnicodeObj.isSurrogate with
  | false => rfl
  | true =>
    rw [if_neg (by simp), if_pos rfl]
    generalize hm : (⟨.str t, ct, ch, de⟩ : Msg) = m
    have b1 : ∀ s, (gW (Bgp m)).call "_.encode(_, _)" [.str t, (gW (Bgp m)).s "ascii", (gW (Bgp m)).s "surrogateescape"] s = ((escB t).map .byt, s) := fun _ => rfl
    have b2 : ∀ s, (gW (Bgp m)).call "_.get_content_charset(_)" [.name "self", (gW (Bgp m)).s "ascii"] s = (.ok (.str m.charset), s) := fun _ => rfl
    have b3 : ∀ b n s, (gW (Bgp m)).call "_.decode(_, _)" [.byt b, .str n, (gW (Bgp m)).s "replace"] s = (match soft m.dec n b with | .text t => .ok (.str t) | .fails => .error (.exc "UnicodeDecodeError" []) | .unknown => .error (.exc "LookupError" []), s) := fun b n s => by
      show ((_ : Except V V × List V).1, (⟨(_ : Except V V × List V).2, s.cells⟩ : G (List V))) = _
      show (((match soft m.dec n b with | .text t => pure (.str t) | .fails => raise (.exc "UnicodeDecodeError" []) | .unknown => raise (.exc "LookupError" []) : M (List V) V V) s.a).1, (⟨((match soft m.dec n b with | .text t => pure (.str t) | .fails => raise (.exc "UnicodeDecodeError" []) | .unknown => raise (.exc "LookupError" []) : M (List V) V V) s.a).2, s.cells⟩ : G (List V))) = _
      cases soft m.dec n b <;> rfl
    have hc : ch = m.charset := by rw [← hm]
    have hd : de = m.dec := by rw [← hm]
    rw [hc, hd, tryX_any, bind_run, b1]
    have inner : ∀ b s, Cli.tryX (do (gW (Bgp m)).call "_.decode(_, _)" [.byt b, ← (gW (Bgp m)).call "_.get_content_charset(_)" [.name "self", (gW (Bgp m)).s "ascii"], (gW (Bgp m)).s "replace"])
        (on (gW (Bgp m)) "LookupError" fun _ => (gW (Bgp m)).call "_.decode(_, _)" [.byt b, (gW (Bgp m)).s "ascii", (gW (Bgp m)).s "replace"]) s =
        (match soft m.dec m.charset b with | .text u => .ok (.str u) | .fails => .error (.exc "UnicodeDecodeError" []) | .unknown => .ok (.str (b.map fun c => if c < 128 then c else 0xFFFD)), s) := by
      intro b s
      rw [tryX_any, bind_run, b2]; dsimp only
      rw [b3]
      cases soft m.dec m.charset b with
      | text u => rfl
      | fails => rfl
      | unknown => exact b3 b (cs "ascii") s
    cases he : escB t with
    | error e =>
      have : ∃ l, e = .exc "UnicodeEncodeError" l := by unfold Csv.escB at he; split at he <;> cases he; exact ⟨_, rfl⟩
      obtain ⟨l, rfl⟩ := this
      rfl
    | ok b =>
      dsimp only [Except.map]
      rw [inner]
      cases soft m.dec m.charset b <;> rfl
theorem escB_iff (t b : T) : escB t = .ok b ↔ Stands t b := by
  unfold Csv.escB Stands
  constructor
  · intro h
    split at h
    · rename_i ha
      injection h with h; subst h
      rw [List.all_eq_true] at ha
      constructor
      · intro c hc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        have := ha x hx
        unfold Csv.back8 at this; unfold Csv.low8
        simp at this; split <;> omega
      · rw [List.map_map]
        conv => lhs; rw [← List.map_id t]
        refine List.map_congr_left fun x hx => ?_
        have := ha x hx
        unfold Csv.back8 at this; simp at this
        simp only [Function.comp, id, Csv.low8]
        split <;> (try split) <;> omega
    · cases h
  · rintro ⟨h1, rfl⟩
    rw [if_pos]
    · congr 1
      rw [List.map_map]
      conv => rhs; rw [← List.map_id b]
      refine List.map_congr_left fun x hx => ?_
      have := h1 x hx
      simp only [Function.comp, id, Csv.low8]
      split <;> (try split) <;> omega
    · rw [List.all_eq_true]; intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      have := h1 x hx
      unfold Csv.back8; simp; split <;> omega
theorem escB_none (t : T) (h : ∀ b, ¬Stands t b) : ∃ l, escB t = .error (.exc "UnicodeEncodeError" l) := by
  cases he : escB t with
  | ok b => exact absurd ((escB_iff t b).1 he) (h b)
  | error e => unfold Csv.escB at he; split at he <;> cases he; exact ⟨_, rfl⟩
/-! Decoded -/
/-- What the encoding makes of the bytes `b`; `p` is what is given for any other encoding. -/
def byCte (c b : T) (p : V) : Except V V × List V :=
  if c = cs "quoted-printable" then (match a2bQp (.bytes b) false with | .ok d => .ok (.byt d) | .error _ => .error (.exc "unmodelled" []), [])
  else if c = cs "base64" then (.ok (.byt (b64F (Uu.splitB b).flatten).1), (b64F (Uu.splitB b).flatten).2)
  else if isUu c then (match Uu.uuF b with | .ok x => .ok x | .error _ => .ok (.byt b), []) else (.ok p, [])
theorem oneOf_run (m : Msg) (c : T) (s : G (List V)) : ∀ l : List String, seekX (fun (_ : Unit) t => do if (← (gW (Bgp m)).test "_ == _" [.str c, (gW (Bgp m)).s t]) = true then return .inr () else return .inl ()) l () s = (.ok (if l.any (fun t => c == cs t) = true then some () else none), s)
  | [] => rfl
  | t :: l => by
    rw [seekX, bind_run, bind_run, show (gW (Bgp m)).test "_ == _" [.str c, (gW (Bgp m)).s t] s = (.ok (c == cs t), s) from rfl]; dsimp only
    cases h : c == cs t with
    | true => simp [h, pure_run]
    | false =>
      rw [if_neg (by simp)]; dsimp only [pure_run]
      rw [oneOf_run m c s l]; simp [h]
theorem uu_run (m : Msg) (c : T) (s : G (List V)) : oneOf (gW (Bgp m)) (.str c) ["x-uuencode", "uuencode", "uue", "x-uue"] s = (.ok (decide (isUu c)), s) := by
  unfold oneOf
  rw [bind_run, oneOf_run]; dsimp only [pure_run]
  congr 2
  unfold isUu
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  by_cases h1 : c = cs "x-uuencode" <;> by_cases h2 : c = cs "uuencode" <;> by_cases h3 : c = cs "uue" <;> by_cases h4 : c = cs "x-uue" <;> simp [h1, h2, h3, h4]
theorem defects_run (m : Msg) : ∀ (l s : List V), listF (fun (_ : Unit) d => do do_ (Bgp m) "_.handle_defect(_, _)" [← (Bgp m).attr "policy" (.name "self"), .name "self", d]) l () s = (.ok (), s ++ l)
  | [], s => by rw [listF_nil]; simp [pure_run]
  | d :: l, s => by
    rw [listF_cons, show (do do_ (Bgp m) "_.handle_defect(_, _)" [← (Bgp m).attr "policy" (.name "self"), .name "self", d] : M (List V) V Unit) s = (.ok (), s ++ [d]) from rfl]; dsimp only
    rw [defects_run m l]; simp
/-- The first step: the payload as bytes -/
def toB (W : World (G (List V)) V) (p : V) : M (G (List V)) V V := do
  if (← W.test "isinstance(_, str)" [p]) = true then
      Cli.tryX (W.call "_.encode(_, _)" [p, W.s "ascii", W.s "surrogateescape"]) (on W "UnicodeEncodeError" fun _ => W.call "_.encode(_)" [p, W.s "raw-unicode-escape"])
    else pure p
theorem toB_run (m : Msg) (h : m.payload ≠ .none) (hl : ¬IsList m.payload) (hv : ∃ b, Bytes m.payload b) (s : G (List V)) : toB (gW (Bgp m)) m.payload s = (.ok (.byt (bytesOf m)), s) := by
  unfold toB bytesOf
  obtain ⟨b, hb⟩ := hv
  cases hp : m.payload with
  | none => exact absurd hp h
  | byt b => rfl
  | str t =>
    rw [bind_run, show (gW (Bgp m)).test "isinstance(_, str)" [.str t] s = (.ok true, s) from rfl]; dsimp only
    rw [if_pos rfl, tryX_any, show (gW (Bgp m)).call "_.encode(_, _)" [.str t, (gW (Bgp m)).s "ascii", (gW (Bgp m)).s "surrogateescape"] s = ((escB t).map .byt, s) from rfl]
    cases he : escB t with
    | ok b => rfl
    | error e =>
      have : ∃ l, e = .exc "UnicodeEncodeError" l := by unfold Csv.escB at he; split at he <;> cases he; exact ⟨_, rfl⟩
      obtain ⟨l, rfl⟩ := this
      rfl
  | _ => rw [hp] at hb; cases hb
theorem decoded_run (m : Msg) (h : m.payload ≠ .none) (hl : ¬IsList m.payload) (hv : ∃ b, Bytes m.payload b) : gpF m none true = byCte (cteOf m) (bytesOf m) (.byt (bytesOf m)) := by
  rw [other_case m hl]
  have e : rest m true = (toB (gW (Bgp m)) m.payload >>= fun b => do
      if (← (gW (Bgp m)).test "_ == _" [.str (cteOf m), (gW (Bgp m)).s "quoted-printable"]) = true then (gW (Bgp m)).call "quopri.decodestring(_)" [b]
      else if (← (gW (Bgp m)).test "_ == _" [.str (cteOf m), (gW (Bgp m)).s "base64"]) = true then
        let (value, defects) ← (gW (Bgp m)).pair (← (gW (Bgp m)).call "decode_b(_)" [← (gW (Bgp m)).call "_.join(_)" [(gW (Bgp m)).glob "b''", ← (gW (Bgp m)).call "_.splitlines()" [b]]])
        over (gW (Bgp m)) (fuel m) defects () fun _ d => do do_ (gW (Bgp m)) "_.handle_defect(_, _)" [← (gW (Bgp m)).attr "policy" (.name "self"), .name "self", d]
        return value
      else if (← oneOf (gW (Bgp m)) (.str (cteOf m)) ["x-uuencode", "uuencode", "uue", "x-uue"]) = true then
        Cli.tryX ((gW (Bgp m)).call "_decode_uu(_)" [b]) (on (gW (Bgp m)) "ValueError" fun _ => return b)
      else if (← (gW (Bgp m)).test "isinstance(_, str)" [m.payload]) = true then return b else return m.payload) := by
    funext s
    unfold rest decoded toB; rw [if_neg (by simp), bind_run, bind_run, bind_run]
    rcases (gW (Bgp m)).test "isinstance(_, str)" [m.payload] s with ⟨e | x, s'⟩
    · rfl
    · cases x <;> rfl
  have t1 : ∀ (t : String) s, (gW (Bgp m)).test "_ == _" [.str (cteOf m), (gW (Bgp m)).s t] s = (.ok (cteOf m == cs t), s) := fun _ _ => rfl
  unfold runG
  rw [e, bind_run, toB_run m h hl hv]; dsimp only
  rw [bind_run, t1]; dsimp only
  unfold byCte
  by_cases h1 : cteOf m = cs "quoted-printable"
  · rw [if_pos h1, if_pos (by simpa using h1)]; rfl
  rw [if_neg h1, if_neg (by simpa using h1), bind_run, t1]; dsimp only
  by_cases h2 : cteOf m = cs "base64"
  · rw [if_pos h2, if_pos (by simpa using h2)]
    have hj : ∀ l : List T, Uu.J (l.map .byt) = l.flatten := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
    rw [bind_run, show (gW (Bgp m)).call "_.splitlines()" [.byt (bytesOf m)] ⟨[], []⟩ = (.ok (.lst ((Uu.splitB (bytesOf m)).map .byt)), ⟨[], []⟩) from rfl]; dsimp only
    rw [bind_run, show (gW (Bgp m)).call "_.join(_)" [(gW (Bgp m)).glob "b''", .lst ((Uu.splitB (bytesOf m)).map .byt)] ⟨[], []⟩ = (.ok (.byt (Uu.J ((Uu.splitB (bytesOf m)).map .byt))), ⟨[], []⟩) from rfl, hj]; dsimp only
    have hf : (b64F (Uu.splitB (bytesOf m)).flatten).2.length < fuel m := Nat.lt_succ_self _
    generalize hx : (Uu.splitB (bytesOf m)).flatten = x at hf
    rw [bind_run, show (gW (Bgp m)).call "decode_b(_)" [.byt x] ⟨[], []⟩ = (.ok (.tup [.byt (b64F x).1, .lst (b64F x).2]), ⟨[], []⟩) from rfl]; dsimp only
    rw [bind_run, show (gW (Bgp m)).pair (.tup [.byt (b64F x).1, .lst (b64F x).2]) ⟨[], []⟩ = (.ok (.byt (b64F x).1, .lst (b64F x).2), ⟨[], []⟩) from rfl]; dsimp only
    have so := sim_over (Bgp m) (fuel m) (.lst (b64F x).2) (b64F x).2 rfl hf () (body := fun _ d => do do_ (gW (Bgp m)) "_.handle_defect(_, _)" [← (gW (Bgp m)).attr "policy" (.name "self"), .name "self", d]) (body' := fun (_ : Unit) d => do do_ (Bgp m) "_.handle_defect(_, _)" [← (Bgp m).attr "policy" (.name "self"), .name "self", d])
      (fun _ _ _ => by unfold do_; sim)
    obtain ⟨c', hc⟩ := so [] []
    rw [defects_run] at hc
    rw [bind_run, hc]; rfl
  rw [if_neg h2, if_neg (by simpa using h2), bind_run, uu_run]; dsimp only
  by_cases h3 : isUu (cteOf m)
  · rw [if_pos h3, if_pos (by simpa using h3), tryX_any, show (gW (Bgp m)).call "_decode_uu(_)" [.byt (bytesOf m)] ⟨[], []⟩ = (Uu.uuF (bytesOf m), ⟨[], []⟩) from rfl]
    cases hu : Uu.uuF (bytesOf m) with
    | ok x => rfl
    | error e =>
      obtain ⟨c, l, rfl, hc⟩ := Uu.uuF_err _ _ hu
      rcases hc with rfl | rfl <;> rfl
  · rw [if_neg h3, if_neg (by simpa using h3)]
    have hy : ((do if (← (gW (Bgp m)).test "isinstance(_, str)" [m.payload]) = true then return .byt (bytesOf m) else return m.payload) : M (G (List V)) V V) ⟨[], []⟩ = (.ok (.byt (bytesOf m)), ⟨[], []⟩) := by
      obtain ⟨b, hb⟩ := hv
      rw [bind_run]
      cases hp : m.payload with
      | str t => rfl
      | byt b => show (Except.ok (V.byt b), _) = _; unfold bytesOf; rw [hp]; rfl
      | _ => rw [hp] at hb; cases hb
    rw [hy]
theorem bytes_is {m : Msg} {b : T} (h : Bytes m.payload b) : bytesOf m = b := by
  unfold bytesOf
  generalize m.payload = p at h
  cases h with
  | bytes => rfl
  | text h => dsimp only; rw [(escB_iff _ _).2 h]
  | raw h1 h2 => dsimp only; obtain ⟨l, hl⟩ := escB_none _ h1; rw [hl]; exact (Cg.raw_det h2).symm
theorem b64_one (x : T) (h : Oct x) : b64F (one64 x) = (x, []) := by
  unfold b64F; rw [EmailRest.decB_run _ _ h]; rfl
theorem none_case (m : Msg) (h : m.payload = .none) : gpF m none true = (if cteOf m = cs "quoted-printable" then .error (.exc "TypeError" [.str (cs "argument should be bytes, buffer or ASCII string, not 'NoneType'")])
    else if cteOf m = cs "base64" ∨ isUu (cteOf m) then .error (.exc "AttributeError" [.str (cs "'NoneType' object has no attribute 'splitlines'")]) else .ok .none, []) := by
  rw [other_case m (by rintro ⟨l, hl⟩; rw [h] at hl; cases hl)]
  have t1 : ∀ (t : String) s, (gW (Bgp m)).test "_ == _" [.str (cteOf m), (gW (Bgp m)).s t] s = (.ok (cteOf m == cs t), s) := fun _ _ => rfl
  unfold rest runG decoded; rw [if_neg (by simp), h]
  rw [bind_run, show (gW (Bgp m)).test "isinstance(_, str)" [.none] ⟨[], []⟩ = (.ok false, ⟨[], []⟩) from rfl]; dsimp only
  rw [if_neg (by simp), bind_run]; dsimp only [pure_run]
  rw [bind_run, t1]; dsimp only
  by_cases h1 : cteOf m = cs "quoted-printable"
  · rw [if_pos h1, if_pos (by simpa using h1)]; rfl
  rw [if_neg h1, if_neg (by simpa using h1), bind_run, t1]; dsimp only
  by_cases h2 : cteOf m = cs "base64"
  · rw [if_pos (show (cteOf m == cs "base64") = true by simpa using h2), if_pos (show cteOf m = cs "base64" ∨ isUu (cteOf m) from .inl h2)]; rfl
  rw [if_neg (by simpa using h2), bind_run, uu_run]; dsimp only
  by_cases h3 : isUu (cteOf m)
  · rw [if_pos (show decide (isUu (cteOf m)) = true by simpa using h3), if_pos (show cteOf m = cs "base64" ∨ isUu (cteOf m) from .inr h3)]; rfl
  · rw [if_neg (show ¬decide (isUu (cteOf m)) = true by simpa using h3), if_neg (show ¬(cteOf m = cs "base64" ∨ isUu (cteOf m)) by simp [h2, h3])]; rfl
theorem qp_not : ¬(cs "quoted-printable" = cs "base64" ∨ isUu (cs "quoted-printable")) := by decide +kernel
theorem b64_not : cs "base64" ≠ cs "quoted-printable" ∧ ¬isUu (cs "base64") := by decide +kernel
theorem listLaw_ok : ListLaw gpF := by
  intro m l i d h
  refine ⟨fun hd => by rw [list_case m l h, if_pos hd], fun hd => ⟨fun hi => by rw [list_case m l h, if_neg (by simp [hd]), hi], fun k hk => ⟨?_, ?_⟩⟩⟩
  · intro n hn hkn
    refine ⟨l[n], List.getElem?_eq_getElem hn, ?_⟩
    rw [list_case m l h, if_neg (by simp [hd]), hk]; dsimp only; unfold itemV
    rcases hkn with rfl | rfl
    · rw [if_neg (by omega), show ((n : Int)).toNat = n by omega, List.getElem?_eq_getElem hn]
    · rw [if_pos (by omega), if_neg (by omega), show ((n : Int) - l.length + l.length).toNat = n by omega, List.getElem?_eq_getElem hn]
  · intro hr
    rw [list_case m l h, if_neg (by simp [hd]), hk]; dsimp only; unfold itemV
    by_cases h0 : k < 0
    · rw [if_pos h0, if_pos (by omega)]
    · rw [if_neg h0, List.getElem?_eq_none (by omega)]
theorem indexLaw_ok : IndexLaw gpF := by
  intro m k d h; exact index_case m h k d
theorem plainLaw_ok : PlainLaw gpF := by
  intro m h; exact plain_case m h
theorem mem_shift (b : T) (c k : Nat) (hc : c ∈ b) (h : 128 ≤ c) (h2 : c < 256) : ∃ x, x ∈ b.map (fun c => if c < 128 then c else c + k) ∧ 128 + k ≤ x ∧ x < 256 + k :=
  ⟨c + k, List.mem_map.2 ⟨c, hc, if_neg (by omega)⟩, by omega, by omega⟩
theorem softLaw_ok : SoftLaw gpF := by
  intro m t h
  refine ⟨fun hc => ?_, fun b hb hh => ?_⟩
  · rw [read_run m t h]
    rcases hc with hc | hc
    · rw [if_neg (by rw [List.any_eq_true]; rintro ⟨x, hx, h2⟩; rw [hc x hx] at h2; cases h2)]
    · obtain ⟨l, hl⟩ := escB_none t hc
      rw [hl]; split <;> rfl
  · have hs : t.any UnicodeObj.isSurrogate = true := by
      obtain ⟨c, hc, h3⟩ := hh
      have h4 := hb.1 c hc
      rw [List.any_eq_true]
      obtain ⟨x, hx, h5, h6⟩ := mem_shift b c 0xDC00 hc h3 h4
      exact ⟨x, by rw [hb.2]; exact hx, by unfold UnicodeObj.isSurrogate; simp; omega⟩
    have hr : gpF m none false = (match soft m.dec m.charset b with | .text u => .ok (.str u) | .fails => .error (.exc "UnicodeDecodeError" []) | .unknown => .ok (.str (b.map fun c => if c < 128 then c else 0xFFFD)), []) := by
      rw [read_run m t h, if_pos hs, (escB_iff t b).2 hb]
    refine ⟨fun e u he hf hbu => ?_, fun he => ?_, fun u he hu => ?_⟩
    · rw [hr]; unfold soft; rw [he]
      cases e with
      | ascii =>
        have : b = u := hbu.symm
        subst this
        obtain ⟨c, hc, h3⟩ := hh
        have := hf c hc
        simp only [Enc.fits] at this; omega
      | latin1 => have : b = u := hbu.symm; rw [this]
      | utf8 =>
        dsimp only
        rw [← hbu, TextLibs.Url.decodeWith_fits .utf8 .replace u hf]
    · rw [hr]; unfold soft
      rcases he with he | ⟨he, hu⟩
      · rw [he]
      · rw [he]; dsimp only; rw [hu]
    · rw [hr]; unfold soft; rw [he]; dsimp only; rw [hu]
theorem noneLaw_ok : NoneLaw gpF := by
  intro m h
  refine ⟨fun h1 => by rw [none_case m h, if_pos h1], fun h1 => ?_, fun h1 h2 h3 => by rw [none_case m h, if_neg h1, if_neg (by simp [h2, h3])]⟩
  rw [none_case m h, if_neg, if_pos h1]
  intro h2; rw [h2] at h1; exact qp_not h1
theorem decodeLaw_ok : DecodeLaw gpF := by
  intro m b hb
  have hd : gpF m none true = byCte (cteOf m) b (.byt b) := by
    rw [decoded_run m (by intro h; rw [h] at hb; cases hb) (by rintro ⟨l, h⟩; rw [h] at hb; cases hb) ⟨b, hb⟩, bytes_is hb]
  unfold byCte at hd
  refine ⟨fun h x hx hn hbx => ?_, fun h x hx hbx => ?_, fun h => ?_, fun h1 h2 h3 => ?_⟩
  · rw [hd, if_pos h]
    have : a2bQp (.bytes b) false = .ok x := by
      rcases hbx with rfl | rfl
      · exact TextLibs.Binascii.qpRoundTripNarrow_proven x ⟨false, true, false⟩ hx (.inr hn)
      · exact TextLibs.Binascii.qpRoundTripNarrow_proven x ⟨true, true, false⟩ hx (.inr hn)
    rw [this]
  · rw [hd, if_neg (by rw [h]; exact b64_not.1), if_pos h, hbx, b64_one x hx]
  · rw [hd, if_neg (by intro h2; rw [h2] at h; exact qp_not (.inr h)), if_neg (by intro h2; rw [h2] at h; exact b64_not.2 h), if_pos h]
    cases hu : Uu.uuF b with
    | ok x => exact .inl ⟨x, rfl, rfl⟩
    | error e => exact .inr ⟨e, rfl, rfl⟩
  · rw [hd, if_neg h1, if_neg h2, if_neg h3]
theorem getLaw_proven : GetLaw gpF := ⟨listLaw_ok, indexLaw_ok, plainLaw_ok, softLaw_ok, noneLaw_ok, decodeLaw_ok⟩

/-! ### Wrong functions -/

/-- reads the encoding with its case and its white space -/
def gp_w1 (m : Msg) (i : Option Int) (d : Bool) : Except V V × List V := if cteOf m = m.cte.getD [] then gpF m i d else gpF { m with cte := some (cs "8bit") } i d
/-- gives the text as it is if it is not decoded -/
def gp_w2 (m : Msg) (i : Option Int) (d : Bool) : Except V V × List V := if d = false ∧ i = none then (.ok m.payload, []) else gpF m i d
/-- gives U+FFFD in every charset -/
def gp_w3 (m : Msg) (i : Option Int) (d : Bool) : Except V V × List V := gpF { m with charset := cs "ascii" } i d
/-- decodes the text of base64 with the line ends in it -/
def gp_w4 (m : Msg) (i : Option Int) (d : Bool) : Except V V × List V := if cteOf m = cs "base64" ∧ d = true ∧ i = none then (.ok (.byt (b64F (bytesOf m)).1), (b64F (bytesOf m)).2) else gpF m i d
/-- passes the ValueError of uuencode on -/
def gp_w5 (m : Msg) (i : Option Int) (d : Bool) : Except V V × List V := if isUu (cteOf m) ∧ d = true ∧ i = none then (Uu.uuF (bytesOf m), []) else gpF m i d
def gotT (r : Except V V × List V) : Option T × Nat := (match r.1 with | .ok (.byt t) => some t | .ok (.str t) => some t | _ => none, r.2.length)
def m64 (c : String) (t : T) : Msg := ⟨.byt t, some (cs c), cs "utf-8", fun _ _ => .unknown⟩
theorem gp_w1_no : ¬GetLaw gp_w1 := by
  intro h
  have := (h.2.2.2.2.2 (m64 " Base64" (cs "YWJj")) (cs "YWJj") .bytes).2.1 (by decide +kernel) (cs "abc") (by unfold Oct; decide) (by decide +kernel)
  exact absurd (congrArg gotT this) (by decide +kernel)
theorem gp_w4_no : ¬GetLaw gp_w4 := by
  intro h
  have := (h.2.2.2.2.2 (m64 "base64" (cs "YW\nJj")) (cs "YW\nJj") .bytes).2.1 (by decide +kernel) (cs "abc") (by unfold Oct; decide) (by decide +kernel)
  exact absurd (congrArg gotT this) (by decide +kernel)
theorem gp_w5_no : ¬GetLaw gp_w5 := by
  intro h
  rcases (h.2.2.2.2.2 (m64 "uue" (cs "a")) (cs "a") .bytes).2.2.1 (by decide +kernel) with ⟨x, h1, _⟩ | ⟨e, _, h2⟩
  · have h3 := Uu.law_one (cs "a") (by
      intro l hl; rw [show Uu.splitB (cs "a") = [cs "a"] by decide +kernel] at hl
      rw [List.mem_singleton.1 hl, ← Uu.beginB_iff]; decide +kernel)
    rw [h3] at h1; cases h1
  · exact absurd (congrArg gotT h2) (by decide +kernel)
def mE : Msg := ⟨.str [0xDCC3, 0xDCA9], none, cs "utf-8", fun _ _ => .unknown⟩
theorem mE_no (f : Msg → Option Int → Bool → Except V V × List V) (h : gotT (f mE none false) ≠ (some [0xE9], 0)) : ¬GetLaw f := by
  intro hf
  have := ((hf.2.2.2.1 mE [0xDCC3, 0xDCA9] rfl).2 [0xC3, 0xA9] ⟨by decide, by decide⟩ ⟨0xC3, by decide, by decide⟩).1 .utf8 [0xE9] (by decide +kernel) (by simp [Enc.fits, UnicodeObj.maxUnicode, UnicodeObj.isSurrogate]) (by decide +kernel)
  rw [this] at h; exact h rfl
theorem gp_w2_no : ¬GetLaw gp_w2 := mE_no _ (by decide +kernel)
theorem gp_w3_no : ¬GetLaw gp_w3 := mE_no _ (by decide +kernel)
/-- The law of the body itself -/
def GetReal : Prop := GetLaw gpF
theorem getReal_proven : GetReal := getLaw_proven
end PyLean.CoreLibs.ValMod.Gp
