import PyLean.TextLibs.Ta.HeadSpec

/-!
How a header block is read, and that a block which was written is read with the same values.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The sixteen pieces of a block of 512 bytes, in their order; `ck` is the checksum, `mg` the magic, `rest` the last twelve bytes. -/
structure Block where
  name : B
  mode : B
  uid : B
  gid : B
  size : B
  mtime : B
  ck : B
  ty : B
  link : B
  mg : B
  uname : B
  gname : B
  major : B
  minor : B
  pre : B
  rest : B
def Block.bytes (b : Block) : B := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg ++ b.uname ++ b.gname ++ b.major ++ b.minor ++ b.pre ++ b.rest
def Block.Ok (b : Block) : Prop := b.name.length = 100 ∧ b.mode.length = 8 ∧ b.uid.length = 8 ∧ b.gid.length = 8 ∧ b.size.length = 12 ∧ b.mtime.length = 12 ∧ b.ck.length = 8 ∧ b.ty.length = 1 ∧ b.link.length = 100 ∧ b.mg.length = 8 ∧ b.uname.length = 32 ∧ b.gname.length = 32 ∧ b.major.length = 8 ∧ b.minor.length = 8 ∧ b.pre.length = 155 ∧ b.rest.length = 12
theorem field_mid {x a y b : B} {i n e : Nat} (hb : b = x ++ (a ++ y)) (hx : x.length = i) (ha : a.length = n) (he : e = i + n) : field b i e = a := by
  subst hb he; unfold field
  rw [List.drop_take, List.drop_left' hx, show i + n - i = n by omega, List.take_left' ha]
set_option maxHeartbeats 1000000 in
/-- The pieces are where `_frombuf` reads them. -/
theorem Block.fields (b : Block) (h : b.Ok) : field b.bytes 0 100 = b.name ∧ field b.bytes 100 108 = b.mode ∧ field b.bytes 108 116 = b.uid ∧ field b.bytes 116 124 = b.gid ∧ field b.bytes 124 136 = b.size ∧ field b.bytes 136 148 = b.mtime ∧ field b.bytes 148 156 = b.ck ∧ field b.bytes 156 157 = b.ty ∧ field b.bytes 157 257 = b.link ∧
    field b.bytes 265 297 = b.uname ∧ field b.bytes 297 329 = b.gname ∧ field b.bytes 329 337 = b.major ∧ field b.bytes 337 345 = b.minor ∧ field b.bytes 345 500 = b.pre ∧ b.bytes.length = 512 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  unfold Block.bytes; simp only [List.append_assoc]
  refine ⟨field_mid (x := []) (List.nil_append _).symm rfl h1 rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp only [List.length_append]; omega⟩
  · exact field_mid (x := b.name) rfl h1 h2 rfl
  · exact field_mid (x := b.name ++ b.mode) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h3 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h4 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h5 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h6 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h7 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h8 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h9 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h11 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg ++ b.uname) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h12 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg ++ b.uname ++ b.gname) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h13 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg ++ b.uname ++ b.gname ++ b.major) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h14 rfl
  · exact field_mid (x := b.name ++ b.mode ++ b.uid ++ b.gid ++ b.size ++ b.mtime ++ b.ck ++ b.ty ++ b.link ++ b.mg ++ b.uname ++ b.gname ++ b.major ++ b.minor) (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega) h15 rfl

/-! ### `_frombuf` -/

section
variable {F : Type}
/-- The checks, in their order: the number in the checksum field must be one of the two sums; then the texts and numbers from the first to the last -/
def checks (C : Codec) (b : Block) : List (Py Unit) :=
  let un := fun {α : Type} (x : Py α) => x.map fun _ => ()
  [nti b.ck >>= fun n => calcChksums b.bytes >>= fun s => if n = s.1 ∨ n = s.2 then .ok () else .error (hdrErr "bad checksum"), un (nts C b.name), un (nti b.mode), un (nti b.uid), un (nti b.gid), un (nti b.size), un (nti b.mtime), un (nts C b.link), un (nts C b.uname), un (nts C b.gname), un (nti b.major), un (nti b.minor), un (nts C b.pre)]
def FirstBad : List (Py Unit) → PyExc → Prop
  | [], _ => False
  | .error e :: _, x => x = e
  | .ok _ :: r, x => FirstBad r x
/-- An old file with a name that ends in `/` is a directory, if asked for. -/
def typeRead (dircheck : Bool) (ty : B) (name : T) : B := if dircheck = true ∧ ty = [0] ∧ name.getLast? = some 47 then [53] else ty
/-- The name of a directory without `/` at its end; then the prefix and a `/` before it, unless there is none or the type is one of GNU: L, K, S -/
def nameRead (ty : B) (name pre : T) : T :=
  let n := if ty = [53] then (name.reverse.dropWhile (· = 47)).reverse else name
  if pre ≠ [] ∧ ty ≠ [76] ∧ ty ≠ [75] ∧ ty ≠ [83] then pre ++ 47 :: n else n
/-- The eight numbers of the sparse map in the block, from byte 386 on -/
def eight (b : B) : List (Py Int) := (List.range 8).map fun k => nti (field b (386 + 12 * k) (398 + 12 * k))
/-- No bytes, not 512, and only bytes 0 are three errors, in this order. Else the first check that fails is the exception. If none fails: the values, and for a type that is not S nothing more. For S the eight numbers, in pairs, a flag that is byte 482, and the number from 483 on are kept; if one of these nine is refused, the first such refusal
is the exception: the `except ValueError` in the code catches nothing, because the errors of nti are no ValueError. -/
def FrombufSpec (f : Txt → B → T → T → Bool → Py (TI F)) : Prop := ∀ (W : Txt) (e r : T) (dc : Bool),
  f W [] e r dc = .error (.named "EmptyHeaderError" "empty header") ∧ (∀ b : B, b ≠ [] → b.length ≠ 512 → f W b e r dc = .error (.named "TruncatedHeaderError" "truncated header")) ∧ f W (List.replicate 512 0) e r dc = .error (.named "EOFHeaderError" "end of file header") ∧
  ∀ b : Block, b.Ok → b.bytes ≠ List.replicate 512 0 → (∀ x, FirstBad (checks (W.codec e r) b) x → f W b.bytes e r dc = .error x) ∧
    ∀ ck name mode uid gid size mtime link uname gname major minor pre s1 s2, nti b.ck = .ok ck → calcChksums b.bytes = .ok (s1, s2) → ck = s1 ∨ ck = s2 → nts (W.codec e r) b.name = .ok name → nti b.mode = .ok mode → nti b.uid = .ok uid → nti b.gid = .ok gid → nti b.size = .ok size → nti b.mtime = .ok mtime →
      nts (W.codec e r) b.link = .ok link → nts (W.codec e r) b.uname = .ok uname → nts (W.codec e r) b.gname = .ok gname → nti b.major = .ok major → nti b.minor = .ok minor → nts (W.codec e r) b.pre = .ok pre →
      let ty := typeRead dc b.ty name
      let t := fun s => (⟨nameRead ty name pre, some mode, some uid, some gid, size, .int mtime, ck, ty, link, some uname, some gname, major, minor, 0, 0, [], none, none, s, none⟩ : TI F)
      (ty ≠ [83] → f W b.bytes e r dc = .ok (t none)) ∧ (ty = [83] →
        (∀ n0 n1 n2 n3 n4 n5 n6 n7 o, eight b.bytes = [.ok n0, .ok n1, .ok n2, .ok n3, .ok n4, .ok n5, .ok n6, .ok n7] → nti (field b.bytes 483 495) = .ok o → f W b.bytes e r dc = .ok (t (some ([(n0, n1), (n2, n3), (n4, n5), (n6, n7)], decide (b.bytes.getD 482 0 ≠ 0), o)))) ∧
        ∀ x, FirstBad ((eight b.bytes ++ [nti (field b.bytes 483 495)]).map fun n => n.map fun _ => ()) x → f W b.bytes e r dc = .error x)
theorem nti_noVal {s : B} {e : PyExc} (h : nti s = .error e) : e.className ≠ "ValueError" := by
  cases s with
  | nil => cases h; decide
  | cons a t =>
    by_cases c : a = 128 ∨ a = 255
    · unfold nti at h; simp only [c, if_true] at h; cases h
    · rw [nti_text (by simp) (by simpa using not_or.1 c)] at h
      split at h
      · cases h; decide
      · dsimp only at h; split at h <;> cases h <;> decide
theorem map_bad {α : Type} {x : Py α} {r : List (Py Unit)} {e : PyExc} : FirstBad (x.map (fun _ => ()) :: r) e ↔ match x with | .error y => e = y | .ok _ => FirstBad r e := by cases x <;> rfl
/-- Four pairs: all, or the first refusal -/
theorem structs_go (b : B) : ∀ (k p : Nat) (l : List (Int × Int)),
    (∀ x, FirstBad (((List.range (2 * k)).map fun j => nti (field b (p + 12 * j) (p + 12 + 12 * j))).map fun n => n.map fun _ => ()) x → structsGo b k p l = .error x) ∧
    ∀ q : List (Int × Int), (List.range (2 * k)).map (fun j => nti (field b (p + 12 * j) (p + 12 + 12 * j))) = q.flatMap (fun x => [.ok x.1, .ok x.2]) → structsGo b k p l = .ok (l ++ q)
  | 0, p, l => ⟨fun x h => h.elim, fun q h => by
      cases q with
      | nil => simp [structsGo]
      | cons a r => simp at h⟩
  | k + 1, p, l => by
    have ih := fun l => structs_go b k (p + 24) l
    have rg : (List.range (2 * (k + 1))).map (fun j => nti (field b (p + 12 * j) (p + 12 + 12 * j))) = nti (field b p (p + 12)) :: nti (field b (p + 12) (p + 24)) :: (List.range (2 * k)).map (fun j => nti (field b (p + 24 + 12 * j) (p + 24 + 12 + 12 * j))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]; simp only [List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero, Nat.succ_eq_add_one, Nat.zero_add, Nat.mul_one]
      congr 2; apply List.map_congr_left; intro j _; simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show p + 12 * (j + 1 + 1) = p + 24 + 12 * j by omega, show p + 12 + 12 * (j + 1 + 1) = p + 24 + 12 + 12 * j by omega]
    rw [rg]; unfold structsGo
    cases e1 : nti (field b p (p + 12)) with
    | error y =>
      refine ⟨fun x h => ?_, fun q h => ?_⟩
      · cases h; show (if _ then _ else _) = _; rw [if_neg (nti_noVal e1)]
      · cases q <;> simp at h
    | ok n1 =>
      cases e2 : nti (field b (p + 12) (p + 24)) with
      | error y =>
        refine ⟨fun x h => ?_, fun q h => ?_⟩
        · cases h; show (if _ then _ else _) = _; rw [if_neg (nti_noVal e2)]
        · cases q <;> simp at h
      | ok n2 =>
        refine ⟨fun x h => (ih _).1 x h, fun q h => ?_⟩
        cases q with
        | nil => simp at h
        | cons a r =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, Except.ok.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          show structsGo b k (p + 24) (l ++ [(n1, n2)]) = _
          rw [(ih _).2 r h3, h1, h2]; simp
theorem bad_append : ∀ (a b : List (Py Unit)) {x : PyExc}, FirstBad (a ++ b) x → FirstBad a x ∨ (∀ y ∈ a, y = .ok ()) ∧ FirstBad b x
  | [], _, _, h => .inr ⟨by simp, h⟩
  | .error _ :: _, _, _, h => .inl h
  | .ok _ :: r, b, _, h => (bad_append r b h).imp (fun h => h) fun h => ⟨fun y hy => by rcases List.mem_cons.1 hy with e | e; exact e; exact h.1 y e, h.2⟩
theorem all_good {g : Nat → Py Int} (h : ∀ y ∈ ((List.range (2 * 4)).map g).map (fun n => n.map fun _ => ()), y = .ok ()) : ∃ q : List (Int × Int), (List.range (2 * 4)).map g = q.flatMap fun x => [.ok x.1, .ok x.2] := by
  have ok : ∀ k < 8, ∃ n, g k = .ok n := fun k hk => by
    have := h ((g k).map fun _ => ()) (by simp only [List.mem_map, List.mem_range]; exact ⟨g k, ⟨k, hk, rfl⟩, rfl⟩)
    cases e : g k with
    | error y => rw [e] at this; cases this
    | ok n => exact ⟨n, rfl⟩
  obtain ⟨n0, h0⟩ := ok 0 (by decide); obtain ⟨n1, h1⟩ := ok 1 (by decide); obtain ⟨n2, h2⟩ := ok 2 (by decide); obtain ⟨n3, h3⟩ := ok 3 (by decide)
  obtain ⟨n4, h4⟩ := ok 4 (by decide); obtain ⟨n5, h5⟩ := ok 5 (by decide); obtain ⟨n6, h6⟩ := ok 6 (by decide); obtain ⟨n7, h7⟩ := ok 7 (by decide)
  exact ⟨[(n0, n1), (n2, n3), (n4, n5), (n6, n7)], by show [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7] = _; rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl⟩
theorem S8 (b : B) (x : PyExc) (hx : FirstBad ((eight b ++ [nti (field b 483 495)]).map fun n => n.map fun _ => ()) x) {v : Bool} :
    (structsGo b 4 386 [] >>= fun l => nti (field b 483 495) >>= fun n => .ok (some (l, v, n)) : Py (Option (List (Int × Int) × Bool × Int))) = .error x := by
  have S := structs_go b 4 386 []
  have e8 : eight b = (List.range (2 * 4)).map fun j => nti (field b (386 + 12 * j) (386 + 12 + 12 * j)) := rfl
  rw [List.map_append] at hx
  rcases bad_append _ _ hx with h1 | ⟨h1, h2⟩
  · rw [e8] at h1; rw [S.1 x h1]; rfl
  · rw [e8] at h1
    obtain ⟨q, hq⟩ := all_good h1
    rw [S.2 q hq]; clear S hq h1 e8 hx
    revert h2; generalize nti (field b 483 495) = o; cases o with | error y => intro h2; cases h2; rfl | ok _ => exact fun h2 => h2.elim
theorem finish_eq (buf : B) (dc : Bool) (o : TI F) (pre : T) (ho : o.structs = none) : finish buf dc o pre =
    (if typeRead dc o.type o.name = [83] then structsGo buf 4 386 [] >>= fun l => nti (field buf 483 495) >>= fun n => .ok (some (l, decide (buf.getD 482 0 ≠ 0), n)) else .ok none) >>= fun s =>
      .ok { o with name := nameRead (typeRead dc o.type o.name) o.name pre, type := typeRead dc o.type o.name, structs := s } := by
  have rs : ∀ n : T, rstrip [47] n = (n.reverse.dropWhile (· = 47)).reverse := fun n => by unfold rstrip; congr 2; funext c; simp [List.contains_iff_mem, List.elem_eq_mem]
  have mem : ∀ t : B, t ∉ ([[76], [75], [83]] : List B) ↔ t ≠ [76] ∧ t ≠ [75] ∧ t ≠ [83] := fun t => by simp
  have h1 : (if dc = true ∧ o.type = [0] ∧ o.name.getLast? = some 47 then { o with type := [53] } else o) = { o with type := typeRead dc o.type o.name } := by
    unfold typeRead; split <;> rfl
  unfold finish; rw [h1]; generalize typeRead dc o.type o.name = ty; dsimp only
  have tail : ∀ s, (let obj : TI F := { o with type := ty, structs := s }
      let obj := if isdir obj = true then { obj with name := rstrip [47] obj.name } else obj
      (return if pre ≠ [] ∧ obj.type ∉ ([[76], [75], [83]] : List B) then { obj with name := pre ++ 47 :: obj.name } else obj : Py (TI F))) = .ok { o with name := nameRead ty o.name pre, type := ty, structs := s } := by
    intro s; unfold nameRead isdir; dsimp only
    by_cases d : ty = [53]
    · subst d; by_cases p : pre = [] <;> simp [p, rs] <;> rfl
    · simp only [d, decide_false, Bool.false_eq_true, if_false, mem]; split <;> rfl
  by_cases c : ty = [83]
  · subst c; simp only [if_true]
    cases structsGo buf 4 386 [] with
    | error e => rfl
    | ok l => cases nti (field buf 483 495) with
      | error e => rfl
      | ok n => exact tail _
  · simp only [c, if_false]; have := tail none; rw [← ho] at this ⊢; exact this
theorem frombuf_spec : FrombufSpec (F := F) frombuf' := by
  intro W e r dc
  refine ⟨rfl, fun b h1 h2 => ?_, ?_, fun b hb hz => ?_⟩
  · unfold frombuf'; dsimp only; rw [if_neg (by cases b <;> simp_all), if_pos h2]
  · unfold frombuf'; dsimp only; rw [if_neg (by rw [List.length_replicate]; decide), if_neg (by rw [List.length_replicate]; decide), if_pos List.count_replicate_self]
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := b.fields hb
    have hn : b.bytes.count 0 ≠ 512 := by
      intro h; apply hz; rw [← f15] at h ⊢; exact List.eq_replicate_of_mem fun x hx => (List.count_eq_length.1 h x hx).symm
    have E : frombuf' (F := F) W b.bytes e r dc = (do
        let ck ← nti b.ck; let s ← calcChksums b.bytes
        if ¬(ck = s.1 ∨ ck = s.2) then .error (hdrErr "bad checksum") else do
        let name ← nts (W.codec e r) b.name; let mode ← nti b.mode; let uid ← nti b.uid; let gid ← nti b.gid; let size ← nti b.size; let mtime ← nti b.mtime; let link ← nts (W.codec e r) b.link; let uname ← nts (W.codec e r) b.uname; let gname ← nts (W.codec e r) b.gname; let major ← nti b.major; let minor ← nti b.minor
        let pre ← nts (W.codec e r) b.pre
        finish b.bytes dc { tiInit name with mode := some mode, uid := some uid, gid := some gid, size, mtime := .int mtime, chksum := ck, type := b.ty, linkname := link, uname := some uname, gname := some gname, devmajor := major, devminor := minor } pre) := by
      unfold frombuf'; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg hn, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [E]; clear E; unfold checks at hx; dsimp only at hx
      revert hx
      cases nti b.ck with | error y => intro hx; cases hx; rfl | ok ck => ?_
      cases calcChksums b.bytes with | error y => intro hx; cases hx; rfl | ok s => ?_
      by_cases hs : ck = s.1 ∨ ck = s.2
      · show FirstBad ((if _ then _ else _) :: _) x → (if _ then _ else _) = _
        rw [if_pos hs, if_neg (not_not_intro hs)]
        cases nts (W.codec e r) b.name with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.mode with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.uid with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.gid with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.size with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.mtime with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nts (W.codec e r) b.link with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nts (W.codec e r) b.uname with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nts (W.codec e r) b.gname with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.major with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nti b.minor with | error y => intro hx; cases hx; rfl | ok _ => ?_
        cases nts (W.codec e r) b.pre with | error y => intro hx; cases hx; rfl | ok _ => ?_
        exact fun hx => hx.elim
      · show FirstBad ((if _ then _ else _) :: _) x → (if _ then _ else _) = _
        rw [if_neg hs, if_pos hs]; intro hx; cases hx; rfl
    · intro ck name mode uid gid size mtime link uname gname major minor pre s1 s2 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15
      have E2 : frombuf' (F := F) W b.bytes e r dc = finish b.bytes dc ⟨name, some mode, some uid, some gid, size, .int mtime, ck, b.ty, link, some uname, some gname, major, minor, 0, 0, [], none, none, none, none⟩ pre := by
        rw [E, g1, g2, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
        show (if _ then _ else _) = _; rw [if_neg (not_not_intro g3)]; rfl
      rw [E2, finish_eq _ _ _ _ rfl]; dsimp only
      refine ⟨fun h => by rw [if_neg h]; rfl, fun h => ?_⟩
      rw [if_pos h]
      have S := structs_go b.bytes 4 386 []
      have e8 : eight b.bytes = (List.range (2 * 4)).map fun j => nti (field b.bytes (386 + 12 * j) (386 + 12 + 12 * j)) := rfl
      refine ⟨fun n0 n1 n2 n3 n4 n5 n6 n7 o k1 k2 => ?_, fun x hx => ?_⟩
      · rw [S.2 [(n0, n1), (n2, n3), (n4, n5), (n6, n7)] (by rw [← e8, k1]; rfl), k2]; rfl
      · rw [S8 b.bytes x hx]; rfl
end
end PyLean.TextLibs.Ta
