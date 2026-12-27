import PyLean.TextLibs.Ta.BackLaw

/-!
Wrong functions for the headers, each refuted.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- A codec with one byte for each character below 256; strict ASCII and UTF-8 refuse what is not below 128. -/
def W0 : Txt where
  enc e r s := if (e = asciiT ∨ e = utf8T) ∧ s.any (· ≥ 128) = true then (if r = replaceT then .ok (s.map fun c => if c < 128 then c else 63) else .error (.named "UnicodeEncodeError" "no")) else .ok s
  dec e r b := if e = asciiT ∧ b.any (· ≥ 128) = true then .error (.named "UnicodeDecodeError" "no") else if e = utf8T then .error (.named "LookupError" "no") else .ok b
  str n := match n with | .int n => .ok (cs (toString n)) | _ => .ok (cs "1.5")
  round _ := .ok 2
  int s := if s = cs "7" then .ok 7 else .error (.valueError "bad")
  float s := .error (.valueError "bad")
def L1 : T := cs "latin-1"
def aa (n : Nat) : T := List.replicate n 97
def fOne : Binary64.F64 := Binary64.F64.ofInt 1
abbrev TF := TI Nat
def t0 : TF := tiInit (cs "f")
def i0 : Info := getInfo t0

/-! ### Values that no other code looks at -/

macro "no" h:term : tactic => `(tactic| (intro H; have := $h H; revert this; decide +kernel))

theorem getInfo_wrong : (¬GetInfoSpec (F := Nat) fun t => { getInfo t with name := some t.name }) ∧ (¬GetInfoSpec (F := Nat) fun t => { getInfo t with mode := some t.mode }) ∧ (¬GetInfoSpec (F := Nat) fun t => { getInfo t with name := some (if t.type = [53] then t.name ++ [47] else t.name) }) ∧
    ¬GetInfoSpec (F := Nat) fun t => { getInfo t with magic := some posixMagic } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => H { t0 with type := [53] }
  · no fun H => H { t0 with mode := some 0o100644 }
  · no fun H => H { t0 with type := [53], name := cs "d/" }
  · no fun H => H t0
theorem payload_wrong : (¬PayloadSpec fun p => p) ∧ (¬PayloadSpec fun p => p ++ List.replicate (512 - p.length % 512) 0) ∧ ¬PayloadSpec fun p => if p.length % 512 > 0 then p ++ List.replicate (512 - p.length % 512) 32 else p := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨k, _, _, h⟩ := H [1]; exact absurd h (by decide)
  · obtain ⟨k, h1, h2, _⟩ := H []; have := congrArg List.length h2; simp at this; omega
  · obtain ⟨k, _, h2, _⟩ := H [1]
    have e : (if [1].length % 512 > 0 then [1] ++ List.replicate (512 - [1].length % 512) 32 else [1]) = [1] ++ List.replicate 511 32 := by decide +kernel
    have h2 := e.symm.trans h2; have h3 := List.append_cancel_left h2
    have k1 : k = 511 := by have := congrArg List.length h3; simp at this; omega
    subst k1; revert h3; decide +kernel

/-! ### Splitting a name -/

def lastFit (enc : T → Py B) (l : List (T × T)) : Py (T × T) := firstFit enc l.reverse
theorem split_wrong : (¬SplitSpec fun W n e r => lastFit (W.enc e r) (cuts n)) ∧ (¬SplitSpec fun W n e r => (posixSplit W n e r).map fun x => (x.1 ++ [47], x.2)) ∧ (¬SplitSpec fun W n e r => match cuts n with | [] => .error (.valueError "name is too long") | x :: _ => .ok x) ∧
    ¬SplitSpec fun W n e r => firstFit (W.enc e r) ((cuts n).filter fun x => x.2.length < 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => H W0 (cs "a/b/c") L1 strictT
  · no fun H => H W0 (cs "a/b/c") L1 strictT
  · no fun H => H W0 (cs "a/" ++ aa 100 ++ cs "/c") L1 strictT
  · no fun H => H W0 (cs "a/" ++ aa 100) L1 strictT
theorem splitLaw_wrong : (¬SplitLaw fun W n e r => (posixSplit W n e r).map fun x => (x.1 ++ [47], x.2)) ∧ ¬SplitLaw fun _ _ _ _ => .error (.valueError "name is too long") := by
  constructor
  · intro H; have := ((H W0 (cs "a/b") L1 strictT).1 (cs "a/") (cs "b") (by decide +kernel)).1; revert this; decide +kernel
  · intro H
    have := (H ⟨fun _ _ s => .ok s, fun _ _ s => .ok s, fun _ => .ok [], fun _ => .ok 0, fun _ => .ok 0, fun _ => .ok fOne⟩ (cs "a/b") L1 strictT).2 (fun s => ⟨s, rfl⟩) ⟨cs "a", cs "b", cs "a", cs "b", by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel⟩
    obtain ⟨x, h⟩ := this; cases h

/-! ### The block -/

def decErr : ∀ (l : List (Py B)) (x : PyExc), Decidable (FirstErr l x)
  | [], _ => isFalse id
  | .error e :: _, x => decEq x e
  | .ok _ :: r, x => decErr r x
instance (l : List (Py B)) (x : PyExc) : Decidable (FirstErr l x) := decErr l x
def decBad : ∀ (l : List (Py Unit)) (x : PyExc), Decidable (FirstBad l x)
  | [], _ => isFalse id
  | .error e :: _, x => decEq x e
  | .ok _ :: r, x => decBad r x
instance (l : List (Py Unit)) (x : PyExc) : Decidable (FirstBad l x) := decBad l x

theorem w0_bytes : (Txt.codec W0 asciiT replaceT).Bytes := by
  refine ⟨by decide +kernel, fun s b h c hc => ?_⟩
  have e : W0.enc asciiT replaceT s = if s.any (· ≥ 128) = true then .ok (s.map fun c => if c < 128 then c else 63) else .ok s := by
    show (if _ then (if _ then _ else _) else _) = _; simp
  rw [show (Txt.codec W0 asciiT replaceT).enc s = W0.enc asciiT replaceT s from rfl, e] at h
  split at h
  · cases h; obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; split <;> omega
  · next q => cases h; have : ¬c ≥ 128 := fun k => q (List.any_eq_true.2 ⟨c, hc, by simpa using k⟩); omega
/-- On this dictionary the first exception is that of the first field of the list that is not possible. -/
def H0 (f : Txt → Info → Int → T → T → Py B) (i : Info) (x : PyExc) : Prop := f W0 i 0 asciiT replaceT ≠ .error x
theorem header_no {f : Txt → Info → Int → T → T → Py B} (i : Info) (x : PyExc) (h1 : FirstErr (partsOf (Txt.codec W0 asciiT replaceT) i 0).list x) (h : H0 f i x) : ¬HeaderSpec f := fun H => h ((H W0 i 0 asciiT replaceT w0_bytes).1 x h1)
/-- For a good dictionary the bytes are those of `createHeader`. -/
theorem header_det {f : Txt → Info → Int → T → T → Py B} (H : HeaderSpec f) : f W0 { i0 with uname := some (some (cs "u")), devmajor := some 3 } 0 asciiT replaceT = createHeader W0 { i0 with uname := some (some (cs "u")), devmajor := some 3 } 0 asciiT replaceT := by
  have P : partsOf (Txt.codec W0 asciiT replaceT) { i0 with uname := some (some (cs "u")), devmajor := some 3 } 0 = ⟨.ok (List.replicate 8 0), .ok (List.replicate 8 0), .ok [48], .ok (102 :: List.replicate 99 0), .ok (cs "0000644" ++ [0]), .ok (cs "0000000" ++ [0]), .ok (cs "0000000" ++ [0]), .ok (cs "00000000000" ++ [0]), .ok (cs "00000000000" ++ [0]), .ok (List.replicate 100 0), .ok (117 :: List.replicate 31 0), .ok (List.replicate 32 0), .ok (List.replicate 155 0)⟩ := by
    have q : ∀ p p' : Parts, p.list = p'.list → p = p' := by
      rintro ⟨⟩ ⟨⟩ h; simp only [Parts.list, List.cons.injEq] at h; simp only [h]
    apply q; decide +kernel
  obtain ⟨ds, a1, a2, a3, a4⟩ := (H W0 _ 0 asciiT replaceT w0_bytes).2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ P rfl (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨es, b1, b2, b3, b4⟩ := (header_spec W0 _ 0 asciiT replaceT w0_bytes).2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ P rfl (by decide) (by decide +kernel) (by decide +kernel)
  have u : ∀ (l l' : B), l.length = l'.length → (∀ c ∈ l, IsOct c) → (∀ c ∈ l', IsOct c) → oval l = oval l' → l = l' := by
    intro l; induction l with
    | nil => intro l' h _ _ _; cases l' with | nil => rfl | cons _ _ => cases h
    | cons a l ih =>
      intro l' h h1 h2 h3; cases l' with
      | nil => cases h
      | cons b l' =>
        have bd : ∀ l : B, (∀ c ∈ l, IsOct c) → oval l < 8 ^ l.length := by
          intro l; induction l with
          | nil => intro _; decide
          | cons c l ih => intro h; have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); have ⟨_, _⟩ := h c List.mem_cons_self
                           show List.foldl _ _ _ < _; simp only [List.foldl_cons]; rw [oval_cons, List.length_cons, Nat.pow_succ]
                           have : (0 * 8 + (c - 48)) * 8 ^ l.length ≤ 7 * 8 ^ l.length := Nat.mul_le_mul_right _ (by omega)
                           omega
        have e : ∀ (c : Nat) (l : B), oval (c :: l) = (c - 48) * 8 ^ l.length + oval l := by intro c l; show List.foldl _ _ _ = _; simp only [List.foldl_cons]; rw [oval_cons]; simp
        have hl : l.length = l'.length := Nat.succ.inj h
        have b1 := bd l fun c hc => h1 c (List.mem_cons_of_mem _ hc); have b2 := bd l' fun c hc => h2 c (List.mem_cons_of_mem _ hc)
        have ⟨_, _⟩ := h1 a List.mem_cons_self; have ⟨_, _⟩ := h2 b List.mem_cons_self
        rw [e, e, hl] at h3; rw [hl] at b1
        have q1 := congrArg (· / 8 ^ l'.length) h3; 
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt b1, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt b2] at q1
        have ab : a = b := by omega
        subst ab; rw [ih l' hl (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) (by omega)]
  rw [a4, b4, u ds es (by omega) a2 b2 (by omega)]
def swapN (i : Info) : Info := { i with uname := i.gname, gname := i.uname }
theorem header_wrong : (¬HeaderSpec fun W i f e r => createHeader W { i with type := some (some ((i.type.getD none).getD [48])) } f e r) ∧ (¬HeaderSpec fun W i f e r => createHeader W { i with type := some (some [51]) } f e r) ∧ (¬HeaderSpec fun W i f e r => createHeader W (swapN i) f e r) ∧
    (¬HeaderSpec fun W i f e r => createHeader W i 1 e r) ∧ (¬HeaderSpec fun W i f e r => createHeader W { i with uid := some (i.uid.getD .none) } f e r) ∧ ¬HeaderSpec fun W i f e r => (createHeader W i f e r).map fun b => b.take 148 ++ List.replicate 8 32 ++ b.drop 156 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact header_no { type := some none } (.valueError "TarInfo.type must not be None") (by decide +kernel) (by unfold H0; decide +kernel)
  · no fun H => header_det H
  · no fun H => header_det H
  · exact header_no { uid := some (.int (-1)) } (.valueError "overflow in number field") (by decide +kernel) (by unfold H0; decide +kernel)
  · exact header_no { gname := some none } (.valueError "metadata cannot contain None") (by decide +kernel) (by unfold H0; decide +kernel)
  · no fun H => header_det H

/-! ### Long names and pax records -/

def bigK : T := aa 101
theorem long_wrong : (¬LongSpec fun W n t e r => createGnuLong W n [76] e r) ∧ (¬LongSpec fun W n t e r => (createGnuLong W n t e r).map fun b => b.take 512 ++ createPayload n) ∧ (¬LongSpec fun W n t e r => (createHeader W { name := some (cs "././@LongLink"), type := some (some t), size := some (.int n.length), magic := some gnuMagic } 0 e r).map (· ++ createPayload (n ++ [0]))) ∧
    ¬LongSpec fun W n t e r => createGnuLong W (n.take 100) t e r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => (H W0 (cs "ab") [75] L1 strictT).2 (cs "ab") (by decide +kernel)
  · no fun H => (H W0 (aa 512) [75] L1 strictT).2 (aa 512) (by decide +kernel)
  · no fun H => (H W0 (cs "ab") [75] L1 strictT).2 (cs "ab") (by decide +kernel)
  · no fun H => (H W0 bigK [75] L1 strictT).2 bigK (by decide +kernel)
theorem rec_of {W : Txt} {ev : T → Py B} {k v ek w : B} {n : Nat} (h1 : W.enc utf8T strictT k = .ok ek) (h2 : ev v = .ok w) (h3 : lenGo (ek.length + w.length + 3) (ek.length + w.length + 3 + 6) 0 = .ok n) (hl : (dec10 n ++ 32 :: (ek ++ 61 :: (w ++ [10]))).length = n) : Records W ev [(k, v)] (dec10 n ++ 32 :: (ek ++ 61 :: (w ++ [10])) ++ []) := by
  refine .cons h1 h2 ⟨n, rfl, hl, ?_⟩ .nil
  obtain ⟨m, a, _, b⟩ := lenGo_start (ek.length + w.length + 3) (by omega); rw [h3] at a; cases a; exact b
/-- The records with a length that does not count its own digits -/
def shortRec (W : Txt) (pax : List (T × T)) (ty : B) (enc : T) : Py B := (createHeader W { name := some (cs "././@PaxHeader"), type := some (some ty), size := some (.int 8), magic := some posixMagic } 0 asciiT replaceT).map (· ++ createPayload (cs "7 k=vv\n"))
/-- Never binary -/
def neverBin (W : Txt) (pax : List (T × T)) (ty : B) (enc : T) : Py B := match needBinary W pax with | .ok true => .error (.named "UnicodeEncodeError" "no") | _ => createPaxGeneric W pax ty enc
theorem kv_good : ∀ q ∈ [(cs "k", cs "vv")], ∃ b, W0.enc utf8T strictT q.2 = .ok b := by intro q h; cases List.mem_singleton.1 h; exact ⟨cs "vv", by decide +kernel⟩
theorem generic_wrong : (¬GenericSpec shortRec) ∧ (¬GenericSpec neverBin) ∧ (¬GenericSpec fun W pax t e => createPaxGeneric W pax [120] e) ∧ ¬GenericSpec fun W pax t e => createPaxGeneric W pax.reverse t e := by
  have r1 : Records W0 (W0.enc utf8T strictT) [(cs "k", cs "vv")] (dec10 7 ++ 32 :: (cs "k" ++ 61 :: (cs "vv" ++ [10])) ++ []) := rec_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => ((H W0 [(cs "k", cs "vv")] [103] L1).1 kv_good).1 _ r1
  · no fun H => ((H W0 [(cs "k", [200])] [103] L1).2 [] _ [] (.named "UnicodeEncodeError" "no") rfl (by simp) (by decide +kernel) |> fun h => (if_pos (by decide)).mp h).1 _ (rec_of (ev := W0.enc L1 surT) (ek := cs "k") (w := [200]) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · no fun H => ((H W0 [(cs "k", cs "vv")] [103] L1).1 kv_good).1 _ r1
  · intro H
    have r2 : Records W0 (W0.enc utf8T strictT) [(cs "j", cs "vv"), (cs "k", cs "vv")] ((dec10 7 ++ 32 :: (cs "j" ++ 61 :: (cs "vv" ++ [10]))) ++ (dec10 7 ++ 32 :: (cs "k" ++ 61 :: (cs "vv" ++ [10])) ++ [])) := by
      have := rec_of (W := W0) (ev := W0.enc utf8T strictT) (k := cs "j") (v := cs "vv") (ek := cs "j") (w := cs "vv") (n := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      obtain ⟨m, a, _, b⟩ := lenGo_start 6 (by omega)
      have : lenGo 6 12 0 = .ok 7 := by decide +kernel
      rw [show 6 + 6 = 12 from rfl, this] at a; cases a
      exact .cons (ek := cs "j") (w := cs "vv") (by decide +kernel) (by decide +kernel) ⟨7, rfl, by decide +kernel, b⟩ r1
    have := ((H W0 [(cs "j", cs "vv"), (cs "k", cs "vv")] [103] L1).1 (by intro q h; rcases List.mem_cons.1 h with h | h; cases h; exact ⟨cs "vv", by decide +kernel⟩; exact kv_good q h)).1 _ r2
    revert this; decide +kernel
theorem global_wrong : (¬GlobalSpec fun W pax => createPaxGeneric W pax [120] utf8T) ∧ (¬GlobalSpec fun W pax => createPaxGeneric W pax [103] L1) ∧ ¬GlobalSpec fun W pax => createPaxGeneric W (pax.take 1) [103] utf8T := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => H W0 [(cs "k", cs "v")]
  · no fun H => H W0 [(cs "k", [200])]
  · no fun H => H W0 [(cs "k", cs "v"), (cs "j", cs "v")]

/-! ### The formats -/

def withLink (l : T) (i : Info) : Info := { i with linkname := some l }
def noMagic (f : Txt → T → T → IM B) : Txt → T → T → IM B := fun W e r i => let x := f W e r i; (x.1, { x.2 with magic := i.magic })
theorem ustar_wrong : (¬UstarSpec (noMagic createUstar)) ∧ (¬UstarSpec fun W e r i => match createUstar W e r (withLink [] i) with | (x, s) => (x, { s with linkname := i.linkname })) ∧ (¬UstarSpec fun W e r i => createUstar W e r { i with name := i.name.map (·.take 100) }) ∧ ¬UstarSpec fun W e r i => match createUstar W e r i with | (x, s) => (x, { s with prefix_ := i.prefix_ }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => (((((H W0 L1 strictT i0).2 [] rfl).2 [] (by decide +kernel)).2 (by decide)).2 (cs "f") rfl).2 (cs "f") (by decide +kernel) |>.1 (by decide)
  · no fun H => ((H W0 L1 strictT (withLink bigK i0)).2 bigK rfl).2 bigK (by decide +kernel) |>.1 (by decide +kernel)
  · no fun H => ((((H W0 L1 strictT { i0 with name := some bigK }).2 [] rfl).2 [] (by decide +kernel)).2 (by decide)).2 bigK rfl |>.2 bigK (by decide +kernel) |>.2 (by decide +kernel) |>.1 (.valueError "name is too long") (by decide +kernel)
  · no fun H => ((((H W0 L1 strictT { i0 with name := some (cs "d/" ++ aa 100) }).2 [] rfl).2 [] (by decide +kernel)).2 (by decide)).2 (cs "d/" ++ aa 100) rfl |>.2 (cs "d/" ++ aa 100) (by decide +kernel) |>.2 (by decide +kernel) |>.2 (cs "d") (aa 100) (by decide +kernel)
/-- A long link and a long name -/
def i2 : Info := { i0 with name := some (98 :: aa 100), linkname := some bigK }
def gnuB1 : B := match createGnuLong W0 bigK [75] L1 strictT with | .ok b => b | _ => []
def gnuB2 : B := match createGnuLong W0 (98 :: aa 100) [76] L1 strictT with | .ok b => b | _ => []
theorem gnu_i2 {f : Txt → T → T → IM B} (H : GnuSpec f) : f W0 L1 strictT i2 = ((createHeader W0 { i2 with magic := some gnuMagic } 1 L1 strictT).map (gnuB1 ++ gnuB2 ++ ·), { i2 with magic := some gnuMagic }) :=
  (((((H W0 L1 strictT i2).2 bigK rfl).2 bigK (by decide +kernel)).2 gnuB1 (by decide +kernel)).2 (98 :: aa 100) rfl).2 (98 :: aa 100) (by decide +kernel) |>.2 gnuB2 (by decide +kernel)
theorem gnu_wrong : (¬GnuSpec (noMagic createGnu)) ∧ (¬GnuSpec fun W e r i => match createGnu W e r i with | (x, s) => (x.map fun b => (b.drop 1024).take 1024 ++ b.take 1024 ++ b.drop 2048, s)) ∧ (¬GnuSpec fun W e r i => match createGnu W e r (withLink [] i) with | (x, s) => (x, withLink (i.linkname.getD []) s)) ∧
    ¬GnuSpec fun W e r i => match createGnu W e r i with | (x, s) => (if i.uid = some (.int (8 ^ 7)) then .error (.valueError "overflow in number field") else x, s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => gnu_i2 H
  · no fun H => gnu_i2 H
  · no fun H => gnu_i2 H
  · no fun H => (((((H W0 L1 strictT { i0 with uid := some (.int (8 ^ 7)) }).2 [] rfl).2 [] (by decide +kernel)).2 [] (by decide +kernel)).2 (cs "f") rfl).2 (cs "f") (by decide +kernel) |>.2 [] (by decide +kernel)
def i3 : Info := { i0 with name := some bigK, uid := some (.int (-1)), mtime := some (.float fOne) }
theorem pax_wrong : (¬PaxSpec fun W pax e => noMagic (fun W e _ => createPax W pax e) W e []) ∧ (¬PaxSpec fun W pax e => createPax W (pax.filter fun q => q.1 ≠ cs "path") e) ∧ (¬PaxSpec fun W pax e i => ((createPax W pax e i).1, { (createPax W pax e i).2 with uid := i.uid })) ∧
    (¬PaxSpec fun W pax e i => ((createPax W pax e i).1, { (createPax W pax e i).2 with mtime := i.mtime })) ∧ (¬PaxSpec fun W pax e i => createPax W pax e { i with mtime := match i.mtime with | some (.float _) => some (.int 2) | x => x }) ∧ ¬PaxSpec fun W pax e i => createPax W [] e i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · no fun H => H W0 [] L1 i3
  · no fun H => H W0 [(cs "path", cs "z")] L1 i3
  · no fun H => H W0 [] L1 i3
  · no fun H => H W0 [] L1 i3
  · no fun H => H W0 [] L1 i3
  · no fun H => H W0 [(cs "comment", cs "z")] L1 i0
theorem tobuf_wrong : (¬TobufSpec (F := Nat) fun W t f e r => if f = 0 then (createUstar W e r (getInfo t)).1 else if f = 1 then (createGnu W e r (getInfo t)).1 else (createPax W t.pax e (getInfo t)).1) ∧ (¬TobufSpec (F := Nat) fun W t f e r => tobuf W t f utf8T r) ∧ (¬TobufSpec (F := Nat) fun W t f e r => tobuf W { t with pax := [] } f e r) ∧
    ¬TobufSpec (F := Nat) fun W t f e r => if t.uname = none then .error (.valueError "metadata cannot contain None") else tobuf W t f e r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => ((H W0 t0 7 L1 strictT) |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp).2.2.2 (by decide) (by decide) (by decide)
  · no fun H => ((H W0 { t0 with name := [200] } 0 L1 strictT) |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp).1 rfl
  · no fun H => ((H W0 { t0 with pax := [(cs "k", cs "v")] } 2 L1 strictT) |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp).2.2.1 rfl
  · no fun H => ((H W0 { t0 with uname := none } 2 L1 strictT) |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_neg (by decide)).mp |> (if_pos (by decide)).mp)

/-! ### Values of pax records -/

theorem decode_wrong : (¬DecodeSpec fun W v e f r => W.dec e strictT v) ∧ (¬DecodeSpec fun W v e f r => W.dec f r v) ∧ ¬DecodeSpec fun W v e f r => match W.dec e strictT v with | .ok t => .ok t | .error _ => W.dec f r v := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => (H W0 [200] asciiT L1 strictT).2 (.named "UnicodeDecodeError" "no") (by decide +kernel)
  · no fun H => (H W0 [100] L1 utf8T strictT).1 [100] (by decide +kernel)
  · no fun H => (H W0 [100] utf8T L1 strictT).2 (.named "LookupError" "no") (by decide +kernel)
theorem apply_wrong : (¬ApplySpec (F := Nat) fun W pax t => let x := applyPax W pax t; (x.1, { x.2 with pax := t.pax })) ∧ (¬ApplySpec (F := Nat) fun W pax t => applyPax W (pax.reverse) t) ∧ (¬ApplySpec (F := Nat) fun W pax t => match applyPax W pax t with | (.error _, s) => (.ok (), s) | x => x) ∧
    ¬ApplySpec (F := Nat) fun W pax t => let x := applyPax W pax t; (x.1, if x.1 = .ok () then x.2 else t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · no fun H => (H W0 t0).1 [(cs "path", cs "p")] [fun t => { t with name := cs "p" }] rfl
  · no fun H => (H W0 t0).1 [(cs "path", cs "p"), (cs "path", cs "q")] [fun t => { t with name := cs "p" }, fun t => { t with name := cs "q" }] rfl
  · no fun H => (H W0 t0).2 [] [] (cs "GNU.sparse.size") (cs "x") [] (.valueError "bad") rfl rfl
  · no fun H => (H W0 t0).2 [(cs "path", cs "p")] [fun t => { t with name := cs "p" }] (cs "GNU.sparse.size") (cs "x") [] (.valueError "bad") rfl rfl
end PyLean.TextLibs.Ta
