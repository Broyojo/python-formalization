import PyLean.TextLibs.Ta.Head
import PyLean.TextLibs.Ta.InfoSpec

/-!
What a header block is.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite)

/-! ### `_create_payload` -/

/-- Bytes 0, fewer than 512, behind it, so that the length is a multiple of 512 -/
def PayloadSpec (f : B → B) : Prop := ∀ p, ∃ k < 512, f p = p ++ List.replicate k 0 ∧ 512 ∣ (f p).length
theorem payload_spec : PayloadSpec createPayload := by
  intro p; unfold createPayload; split
  · exact ⟨_, by omega, rfl, by rw [List.length_append, List.length_replicate]; omega⟩
  · exact ⟨0, by omega, by simp, by omega⟩

/-! ### `_create_header` -/

/-- The fields in the order in which they are made: the two of a device, which are bytes 0 for other types, the type, and the others -/
structure Parts where
  devmajor : Py B
  devminor : Py B
  type : Py B
  name : Py B
  mode : Py B
  uid : Py B
  gid : Py B
  size : Py B
  mtime : Py B
  linkname : Py B
  uname : Py B
  gname : Py B
  pre : Py B
def Parts.list (p : Parts) : List (Py B) := [p.devmajor, p.devminor, p.type, p.name, p.mode, p.uid, p.gid, p.size, p.mtime, p.linkname, p.uname, p.gname, p.pre]
/-- What is missing in the dictionary is '' or 0, and b'0' for the type. -/
def partsOf (C : Codec) (i : Info) (fmt : Int) : Parts :=
  let dev := i.type = some (some [51]) ∨ i.type = some (some [52])
  { devmajor := if dev then itn (.int (i.devmajor.getD 0)) 8 fmt else .ok (List.replicate 8 0)
    devminor := if dev then itn (.int (i.devminor.getD 0)) 8 fmt else .ok (List.replicate 8 0)
    type := match i.type with | some none => .error (.valueError "TarInfo.type must not be None") | some (some t) => .ok t | none => .ok [48]
    name := stn C (some (i.name.getD [])) 100
    mode := match i.mode with | some none => .error (.typeError "unsupported operand type(s) for &: 'NoneType' and 'int'") | some (some m) => itn (.int (andI m 0o7777)) 8 fmt | none => itn (.int 0) 8 fmt
    uid := itn (i.uid.getD (.int 0)) 8 fmt
    gid := itn (i.gid.getD (.int 0)) 8 fmt
    size := itn (i.size.getD (.int 0)) 12 fmt
    mtime := itn (i.mtime.getD (.int 0)) 12 fmt
    linkname := stn C (some (i.linkname.getD [])) 100
    uname := stn C (i.uname.getD (some [])) 32
    gname := stn C (i.gname.getD (some [])) 32
    pre := stn C (some (i.prefix_.getD [])) 155 }
/-- The first exception of a list -/
def FirstErr : List (Py B) → PyExc → Prop
  | [], _ => False
  | .error e :: _, x => x = e
  | .ok _ :: r, x => FirstErr r x
/-- A codec of bytes: '' is no bytes. -/
def Codec.Bytes (C : Codec) : Prop := C.enc [] = .ok [] ∧ ∀ s b, C.enc s = .ok b → ∀ c ∈ b, c < 256
/-- The first field that cannot be made is the exception. Else, for a type of one byte and a magic of eight, the block is the fields one after another, name, mode, uid, gid, size, mtime, checksum, type, linkname, magic, uname, gname, devmajor, devminor, prefix, and twelve bytes 0. The checksum is six octal digits, a byte 0 and a space:
256 and the sum of all other bytes. -/
def HeaderSpec (f : Txt → Info → Int → T → T → Py B) : Prop := ∀ (W : Txt) (i : Info) (fmt : Int) (e r : T), (W.codec e r).Bytes → let p := partsOf (W.codec e r) i fmt
  (∀ x, FirstErr p.list x → f W i fmt e r = .error x) ∧
  ∀ name mode uid gid size mtime ty link magic uname gname major minor pre : B, p = ⟨.ok major, .ok minor, .ok ty, .ok name, .ok mode, .ok uid, .ok gid, .ok size, .ok mtime, .ok link, .ok uname, .ok gname, .ok pre⟩ → magic = i.magic.getD posixMagic → ty.length = 1 → magic.length = 8 → (∀ c ∈ ty ++ magic, c < 256) →
    let a := name ++ mode ++ uid ++ gid ++ size ++ mtime; let z := ty ++ link ++ magic ++ uname ++ gname ++ major ++ minor ++ pre ++ List.replicate 12 0
    ∃ ds : B, ds.length = 6 ∧ (∀ c ∈ ds, IsOct c) ∧ oval ds = 256 + (a ++ z).sum ∧ f W i fmt e r = .ok (a ++ (ds ++ [0, 32]) ++ z)
theorem stn_len {C : Codec} {s : Option T} {n : Nat} {b : B} (h : stn C s n = .ok b) : b.length = n := by
  cases s with
  | none => cases h
  | some s =>
    cases e : C.enc s with
    | error x => rw [stn_spec.2.1 C s n x e] at h; cases h
    | ok y => rw [stn_spec.2.2 C s n y e] at h; cases h; rw [List.length_take, List.length_append, List.length_replicate]; omega
theorem stn_byte {C : Codec} (hC : C.Bytes) {s : Option T} {n : Nat} {b : B} (h : stn C s n = .ok b) : ∀ c ∈ b, c < 256 := by
  cases s with
  | none => cases h
  | some s =>
    cases e : C.enc s with
    | error x => rw [stn_spec.2.1 C s n x e] at h; cases h
    | ok y =>
      rw [stn_spec.2.2 C s n y e] at h; cases h; intro c hc
      rcases List.mem_append.1 (List.mem_of_mem_take hc) with h | h
      · exact hC.2 _ _ e c h
      · rw [(List.mem_replicate.1 h).2]; omega
theorem itn_shape {x : Num} {d : Nat} {fmt : Int} {b : B} (hd : 2 ≤ d) (h : itn x d fmt = .ok b) : b.length = d ∧ ∀ c ∈ b, c < 256 := by
  obtain ⟨h1, h2⟩ := itn_spec x d fmt hd
  cases e : x.toInt with
  | error y => rw [h1 y e] at h; cases h
  | ok n =>
    obtain ⟨a1, a2, a3⟩ := h2 n e
    by_cases c : 0 ≤ n ∧ n < 8 ^ (d - 1)
    · obtain ⟨ds, u, l, o, _⟩ := a1 c; rw [u] at h; cases h
      refine ⟨by simp; omega, fun c hc => ?_⟩
      rcases List.mem_append.1 hc with q | q
      · have := (o c q).2; omega
      · simp at q; omega
    · by_cases c' : fmt = 1 ∧ -256 ^ (d - 1) ≤ n ∧ n < 256 ^ (d - 1)
      · obtain ⟨r, u, l, o, _⟩ := a2 c c'; rw [u] at h; cases h
        refine ⟨by simp; omega, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with q | q
        · rw [q]; split <;> omega
        · exact o c q
      · rw [a3 c c'] at h; cases h
theorem sum_lt : ∀ l : B, (∀ c ∈ l, c < 256) → l.sum ≤ 255 * l.length
  | [], _ => by simp
  | a :: r, h => by have := sum_lt r fun c hc => h c (List.mem_cons_of_mem _ hc); have := h a (List.mem_cons_self ..); simp only [List.sum_cons, List.length_cons]; omega
/-- The block from its fields -/
def assemble (magic major minor ty name mode uid gid size mtime link uname gname pre : B) : Py B := do
  let parts := name ++ mode ++ uid ++ gid ++ size ++ mtime ++ List.replicate 8 32 ++ ty ++ link ++ magic ++ uname ++ gname ++ major ++ minor ++ pre
  let buf := pack512 parts
  let chksum := (← calcChksums (buf.drop (buf.length - 512))).1
  return buf.take (buf.length - 364) ++ (oct 6 chksum.toNat ++ [0]) ++ buf.drop (buf.length - 357)
theorem header_eq (W : Txt) (i : Info) (fmt : Int) (e r : T) (hC : (W.codec e r).Bytes) : createHeader W i fmt e r = (do
    let p := partsOf (W.codec e r) i fmt
    let major ← p.devmajor; let minor ← p.devminor; let ty ← p.type; let name ← p.name; let mode ← p.mode; let uid ← p.uid; let gid ← p.gid; let size ← p.size; let mtime ← p.mtime; let link ← p.linkname; let uname ← p.uname; let gname ← p.gname; let pre ← p.pre
    assemble (i.magic.getD posixMagic) major minor ty name mode uid gid size mtime link uname gname pre) := by
  have dev : isDevInfo i = decide (i.type = some (some [51]) ∨ i.type = some (some [52])) := by
    unfold isDevInfo; rcases i.type with _ | _ | t <;> simp
  have z8 : stn (W.codec e r) (some []) 8 = .ok (List.replicate 8 0) := by rw [stn_spec.2.2 _ _ _ _ hC.1]; rfl
  have m0 : andI 0 0o7777 = 0 := by decide
  have md : modeField i.mode fmt = (partsOf (W.codec e r) i fmt).mode := by
    unfold modeField partsOf; rcases i.mode with _ | _ | m <;> dsimp only [Option.getD_none, Option.getD_some]
    · rw [m0]
    · rfl
  unfold createHeader; rw [dev, md]; dsimp only
  simp only [z8, decide_eq_true_eq]
  have nx : ∀ {α β : Type} {x : Py α} {f g : α → Py β}, (∀ a, f a = g a) → (x >>= f) = (x >>= g) := fun h => by congr 1; funext a; exact h a
  refine nx fun major => nx fun minor => ?_
  unfold partsOf assemble; dsimp only
  rcases i.type with _ | _ | ty <;> rfl
theorem itn_small {n : Int} {d : Nat} {fmt : Int} (h : 0 ≤ n ∧ n < 8 ^ (d - 1)) : itn (.int n) d fmt = .ok (oct (d - 1) n.toNat ++ [0]) := by
  unfold itn; show (if _ then _ else _) = _; rw [if_pos h]; rfl
theorem header_spec : HeaderSpec createHeader := by
  intro W i fmt e r hC; dsimp only
  have E := header_eq W i fmt e r hC; dsimp only at E
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [E]; clear E; revert hx; unfold Parts.list; generalize partsOf (W.codec e r) i fmt = p; intro hx
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := p
    dsimp only at hx ⊢
    cases p1 with | error y => cases hx; rfl | ok _ => ?_
    cases p2 with | error y => cases hx; rfl | ok _ => ?_
    cases p3 with | error y => cases hx; rfl | ok _ => ?_
    cases p4 with | error y => cases hx; rfl | ok _ => ?_
    cases p5 with | error y => cases hx; rfl | ok _ => ?_
    cases p6 with | error y => cases hx; rfl | ok _ => ?_
    cases p7 with | error y => cases hx; rfl | ok _ => ?_
    cases p8 with | error y => cases hx; rfl | ok _ => ?_
    cases p9 with | error y => cases hx; rfl | ok _ => ?_
    cases p10 with | error y => cases hx; rfl | ok _ => ?_
    cases p11 with | error y => cases hx; rfl | ok _ => ?_
    cases p12 with | error y => cases hx; rfl | ok _ => ?_
    cases p13 with | error y => cases hx; rfl | ok _ => ?_
    exact hx.elim
  · intro name mode uid gid size mtime ty link magic uname gname major minor pre hp hm l1 l2 hb
    have E2 : createHeader W i fmt e r = assemble magic major minor ty name mode uid gid size mtime link uname gname pre := by
      rw [E, hp, ← hm]; simp only [bind, Except.bind]
    rw [E2]; clear E2
    have q := congrArg Parts.devmajor hp; have q2 := congrArg Parts.devminor hp; have q4 := congrArg Parts.name hp; have q5 := congrArg Parts.mode hp; have q6 := congrArg Parts.uid hp; have q7 := congrArg Parts.gid hp; have q8 := congrArg Parts.size hp; have q9 := congrArg Parts.mtime hp
    have q10 := congrArg Parts.linkname hp; have q11 := congrArg Parts.uname hp; have q12 := congrArg Parts.gname hp; have q13 := congrArg Parts.pre hp
    unfold partsOf at q q2 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13; dsimp only at q q2 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13
    have dv : ∀ {c : Prop} [Decidable c] {x : Num} {b : B}, (if c then itn x 8 fmt else .ok (List.replicate 8 0)) = .ok b → b.length = 8 ∧ ∀ c ∈ b, c < 256 := by
      intro c _ x b h; split at h
      · exact itn_shape (by decide) h
      · cases h; exact ⟨rfl, fun c hc => by rw [(List.mem_replicate.1 hc).2]; omega⟩
    have md : mode.length = 8 ∧ ∀ c ∈ mode, c < 256 := by
      clear q q2 q4 q6 q7 q8 q9 q10 q11 q12 q13 E hp
      revert q5; rcases i.mode with _ | _ | m <;> intro q5
      · exact itn_shape (by decide) q5
      · cases q5
      · exact itn_shape (by decide) q5
    have n1 := dv q; have n2 := dv q2
    have n6 := itn_shape (by decide) q6; have n7 := itn_shape (by decide) q7; have n8 := itn_shape (by decide) q8; have n9 := itn_shape (by decide) q9
    have n4 := stn_len q4; have n10 := stn_len q10; have n11 := stn_len q11; have n12 := stn_len q12; have n13 := stn_len q13
    have b4 := stn_byte hC q4; have b10 := stn_byte hC q10; have b11 := stn_byte hC q11; have b12 := stn_byte hC q12; have b13 := stn_byte hC q13
    clear E hp q q2 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 hm
    generalize ha : name ++ mode ++ uid ++ gid ++ size ++ mtime = a
    generalize hz : ty ++ link ++ magic ++ uname ++ gname ++ major ++ minor ++ pre ++ List.replicate 12 0 = z
    have la : a.length = 148 := by rw [← ha]; simp only [List.length_append]; omega
    have lz : z.length = 356 := by rw [← hz]; simp only [List.length_append, List.length_replicate]; omega
    have bs : ∀ c ∈ a ++ z, c < 256 := by
      intro c hc; rw [← ha, ← hz] at hc; simp only [List.mem_append, or_assoc] at hc
      have ht : ∀ c ∈ ty, c < 256 := fun c h => hb c (List.mem_append_left _ h)
      have hg : ∀ c ∈ magic, c < 256 := fun c h => hb c (List.mem_append_right _ h)
      rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact b4 c h
      · exact md.2 c h
      · exact n6.2 c h
      · exact n7.2 c h
      · exact n8.2 c h
      · exact n9.2 c h
      · exact ht c h
      · exact b10 c h
      · exact hg c h
      · exact b11 c h
      · exact b12 c h
      · exact n1.2 c h
      · exact n2.2 c h
      · exact b13 c h
      · rw [(List.mem_replicate.1 h).2]; omega
    have hs := sum_lt _ bs; rw [List.length_append, la, lz] at hs
    have hbuf : pack512 (name ++ mode ++ uid ++ gid ++ size ++ mtime ++ List.replicate 8 32 ++ ty ++ link ++ magic ++ uname ++ gname ++ major ++ minor ++ pre) = a ++ List.replicate 8 32 ++ z := by
      have : (name ++ mode ++ uid ++ gid ++ size ++ mtime ++ List.replicate 8 32 ++ ty ++ link ++ magic ++ uname ++ gname ++ major ++ minor ++ pre).length = 500 := by simp only [List.length_append, List.length_replicate]; omega
      unfold pack512; rw [this, List.take_of_length_le (by omega), ← ha, ← hz]; simp only [List.append_assoc]
    have lb : (a ++ List.replicate 8 32 ++ z).length = 512 := by simp only [List.length_append, List.length_replicate, la, lz]
    have cks := (chksum_spec).1 a (List.replicate 8 32) z [] la (by simp) lz; rw [List.append_nil] at cks
    have bd : (0 : Int) ≤ 256 + ((a ++ z).sum : Nat) ∧ (256 + ((a ++ z).sum : Nat) : Int) < 8 ^ (7 - 1) := by
      have : (8 : Int) ^ (7 - 1) = 262144 := by decide
      rw [this]; omega
    obtain ⟨ds, u1, u2, u3, u4⟩ := ((itn_spec (.int (256 + ((a ++ z).sum : Nat))) 7 0 (by decide)).2 _ rfl).1 bd
    refine ⟨ds, by omega, u3, by omega, ?_⟩
    unfold assemble; simp only [hbuf, lb, Nat.sub_self, List.drop_zero, cks]
    have u5 : oct 6 (256 + ((a ++ z).sum : Nat) : Int).toNat ++ [0] = ds ++ [0] := by
      have := itn_small (fmt := 0) bd; rw [u1] at this; exact (Except.ok.inj this).symm
    simp only [bind, Except.bind, pure, Except.pure, u5]
    have t1 : (a ++ List.replicate 8 32 ++ z).take (512 - 364) = a := by rw [List.append_assoc]; exact List.take_left' la
    have t2 : (a ++ List.replicate 8 32 ++ z).drop (512 - 357) = [32] ++ z := by
      rw [List.append_assoc, show 512 - 357 = 148 + 7 from rfl, ← List.drop_drop, List.drop_left' la]; rfl
    rw [t1, t2]; simp [List.append_assoc]
end PyLean.TextLibs.Ta
