import PyLean.TextLibs.Tar.WriteSpec
import PyLean.TextLibs.Ta.BackSpec
import PyLean.TextLibs.Ta.HeadSpec

/-!
A law of writing: every header stands at a multiple of 512, and an archive that is closed has the length of whole records of 10240 bytes.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

theorem py_bind {α β : Type} {m : Py α} {f : α → Py β} {b : β} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem m_bind {U α β : Type} {m : M U α} {f : α → M U β} {b : β} {s s' : U} (h : (m >>= f) s = (.ok b, s')) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_run] at h; rcases e : m s with ⟨x | a, s1⟩
  · rw [e] at h; cases h
  · rw [e] at h; exact ⟨a, s1, rfl, h⟩
theorem m_pure {U α : Type} {a b : α} {s s' : U} (h : (pure a : M U α) s = (.ok b, s')) : a = b ∧ s = s' := by cases h; exact ⟨rfl, rfl⟩
theorem m_low {C U α : Type} {m : M U α} {a : α} {s s' : C × U} (h : low m s = (.ok a, s')) : m s.2 = (.ok a, s'.2) ∧ s'.1 = s.1 := by
  unfold low at h; rcases e : m s.2 with ⟨x | b, u⟩ <;> rw [e] at h <;> cases h; exact ⟨rfl, rfl⟩
theorem m_lift {U α : Type} {x : Py α} {a : α} {s s' : U} (h : lift x s = (.ok a, s')) : x = .ok a ∧ s' = s := by
  unfold lift at h; cases x <;> cases h; exact ⟨rfl, rfl⟩

/-! ### The length of a header -/

def Bytes (b : B) : Prop := ∀ x ∈ b, x < 256
theorem Bytes.app {a b : B} (h : Bytes a) (h' : Bytes b) : Bytes (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem Bytes.zeros {n : Nat} : Bytes (List.replicate n 0) := fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide
theorem Bytes.take {b : B} {n : Nat} (h : Bytes b) : Bytes (b.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem Bytes.drop {b : B} {n : Nat} (h : Bytes b) : Bytes (b.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
/-- The codec gives bytes. -/
def Encodes (W : Txt) : Prop := ∀ e r s b, W.enc e r s = .ok b → Bytes b
theorem itn_bytes {n : Num} {d : Nat} {f : Int} {b : B} (hd : 2 ≤ d) (h : itn n d f = .ok b) : Bytes b := (itn_shape hd h).2
theorem stn_bytes {W : Txt} (hW : Encodes W) {e r : T} {s : Option T} {n : Nat} {b : B} (h : stn (W.codec e r) s n = .ok b) : Bytes b := by
  unfold stn at h; cases s with
  | none => cases h
  | some s => obtain ⟨x, h1, h⟩ := py_bind h; cases h; exact (hW _ _ _ _ h1).take.app Bytes.zeros
theorem sum_le (l : B) (h : Bytes l) : ∀ a, l.foldl (· + ·) a ≤ a + 255 * l.length := by
  induction l with
  | nil => intro a; simp
  | cons x r ih => intro a; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (a + x); have := h x (List.mem_cons_self ..); simp only [List.foldl_cons, List.length_cons]; omega
set_option maxRecDepth 8000 in
theorem header_len {W : Txt} (hW : Encodes W) {i : Info} {f : Int} {e r : T} {b : B} (ht : ∀ t, i.type = some (some t) → Bytes t) (hm : ∀ m, i.magic = some m → Bytes m) (h : createHeader W i f e r = .ok b) : b.length = 512 := by
  have dev : ∀ {o : Option Int} {a : B}, (if isDevInfo i = true then itn (.int (o.getD 0)) 8 f else stn (W.codec e r) (some []) 8) = .ok a → Bytes a := by
    intro o a h; split at h
    · exact itn_bytes (by decide) h
    · exact stn_bytes hW h
  unfold createHeader at h
  obtain ⟨ma, h1, h⟩ := py_bind h
  obtain ⟨mi, h2, h⟩ := py_bind h
  have ty : ∀ t, i.type.getD (some [48]) = some t → Bytes t := by
    intro t h; rcases hi : i.type with _ | x
    · rw [hi] at h; cases h; exact show ∀ x ∈ ([48] : B), x < 256 by decide
    · rw [hi] at h; exact ht t (by rw [hi]; exact congrArg _ h)
  rcases hty : i.type.getD (some [48]) with _ | t
  · rw [hty] at h; cases h
  · rw [hty] at h
    obtain ⟨name, a1, h⟩ := py_bind h
    obtain ⟨mode, a2, h⟩ := py_bind h
    obtain ⟨uid, a3, h⟩ := py_bind h
    obtain ⟨gid, a4, h⟩ := py_bind h
    obtain ⟨size, a5, h⟩ := py_bind h
    obtain ⟨mtime, a6, h⟩ := py_bind h
    obtain ⟨link, a7, h⟩ := py_bind h
    obtain ⟨un, a8, h⟩ := py_bind h
    obtain ⟨gn, a9, h⟩ := py_bind h
    obtain ⟨pre, a10, h⟩ := py_bind h
    have hmode : Bytes mode := by unfold modeField at a2; split at a2; · cases a2
                                  · exact itn_bytes (by decide) a2
    have hmag : Bytes (i.magic.getD posixMagic) := by rcases hi : i.magic with _ | m; · exact show ∀ x ∈ posixMagic, x < 256 by decide
                                                      · exact hm m hi
    dsimp only at h
    generalize hp : name ++ mode ++ uid ++ gid ++ size ++ mtime ++ List.replicate 8 32 ++ t ++ link ++ i.magic.getD posixMagic ++ un ++ gn ++ ma ++ mi ++ pre = parts at h
    have hb : Bytes parts := by
      rw [← hp]
      exact (((((((((((((((stn_bytes hW a1).app hmode).app (itn_bytes (by decide) a3)).app (itn_bytes (by decide) a4)).app (itn_bytes (by decide) a5)).app (itn_bytes (by decide) a6)).app fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide).app (ty t hty)).app (stn_bytes hW a7)).app hmag).app (stn_bytes hW a8)).app (stn_bytes hW a9)).app (dev h1)).app (dev h2)).app (stn_bytes hW a10))
    have pl : (pack512 parts).length = 512 := by unfold pack512; simp only [List.length_append, List.length_take, List.length_replicate]; omega
    have pb : Bytes (pack512 parts) := hb.take.app Bytes.zeros
    obtain ⟨c, hc, h⟩ := py_bind h
    unfold calcChksums at hc
    rw [ite_eq_right (by rw [List.length_drop]; omega)] at hc
    cases hc; cases h
    have s1 := sum_le _ ((pb.drop (n := (pack512 parts).length - 512)).take (n := 148) |>.app (((pb.drop (n := (pack512 parts).length - 512)).drop (n := 156)).take (n := 356))) 0
    simp only [List.length_append, List.length_take, List.length_drop, pl] at s1
    simp only [List.length_append, List.length_take, List.length_drop, pl, List.length_cons, List.length_nil]
    have e : ∀ m : Nat, m ≤ 0 + 255 * (min 148 (512 - (512 - 512)) + min 356 (512 - (512 - 512) - 156)) → (oct 6 (256 + (m : Int)).toNat).length = 6 := by
      intro m hm; refine (oct_eq (by decide) ?_).1
      have a : m ≤ 128520 := by simpa using hm
      have c : (8 : Nat) ^ 6 = 262144 := by rfl
      rw [c]; omega
    rw [e _ s1]; omega
theorem payload_len (b : B) : (createPayload b).length % 512 = 0 := by
  unfold createPayload; split
  · simp only [List.length_append, List.length_replicate]; omega
  · omega
theorem gnuLong_len {W : Txt} (hW : Encodes W) {n : T} {t : B} (ht : Bytes t) {e r : T} {b : B} (h : createGnuLong W n t e r = .ok b) : b.length % 512 = 0 := by
  obtain ⟨x, _, h⟩ := py_bind h
  obtain ⟨y, h1, h⟩ := py_bind h
  cases h
  have := header_len hW (fun t' h => by cases h; exact ht) (fun m h => by cases h; exact show ∀ x ∈ gnuMagic, x < 256 by decide) h1
  have := payload_len (x ++ [0])
  rw [List.length_append]; omega
theorem paxGen_len {W : Txt} (hW : Encodes W) {n : List (T × T)} {t : B} (ht : Bytes t) {e : T} {b : B} (h : createPaxGeneric W n t e = .ok b) : b.length % 512 = 0 := by
  obtain ⟨x, _, h⟩ := py_bind h
  obtain ⟨r, _, h⟩ := py_bind h
  obtain ⟨y, h1, h⟩ := py_bind h
  cases h
  have := header_len hW (fun t' h => by cases h; exact ht) (fun m h => by cases h; exact show ∀ x ∈ posixMagic, x < 256 by decide) h1
  have := payload_len r
  rw [List.length_append]; omega
/-- The type and the magic of `info` stay what they are in all that `create_pax_header` does to it. -/
def Fine (i : Info) : Prop := (∀ t, i.type = some (some t) → Bytes t) ∧ ∀ m, i.magic = some m → Bytes m
section
variable {W : Txt} {k : Unit → Info → Prop} {h : PyExc → Info → Prop} {i : Info}
theorem tries_setI {f : Info → Info} : Tries (setI f i) k h ↔ k () (f i) := tries_ok _ _ _ _
theorem tries_getI {k : Info → Info → Prop} : Tries (getI i) k h ↔ k i i := tries_ok _ _ _ _
theorem val_intro {U α : Type} {x : Py α} {u : U} {k : α → U → Prop} (H : ∀ a, x = .ok a → k a u) : Val (fun _ _ => True) x u k := by cases x with | ok a => exact H a rfl | error e => trivial
theorem tries_key {n : String} {x : Option T} {k : T → Info → Prop} (H : ∀ a, k a i) : Tries (key n x i) k (fun _ _ => True) := by cases x with | none => exact (tries_error _ _ _ _).2 trivial | some a => exact (tries_ok _ _ _ _).2 (H a)
theorem num_fine {name : String} {get : Info → Option Num} {put : Info → Num → Info} {d : Nat} {pax : List (T × T)} {k : List (T × T) → Info → Prop} (hp : ∀ i v, Fine i → Fine (put i v)) (hi : Fine i) (H : ∀ p j, Fine j → k p j) : Tries (paxNum W name get put d pax i) k fun _ _ => True := by
  unfold paxNum; rw [Sh.tries_bind, tries_getI]; cases get i with
  | none => exact (tries_error _ _ _ _).2 trivial
  | some v =>
    have last : ∀ (b : Bool) j, Fine j → Tries ((if b = true ∧ (dget pax (cs name)).isSome = false then (do return dset pax (cs name) (← lift (W.str v))) else return pax : IM (List (T × T))) j) k fun _ _ => True := by
      intro b j hj; rw [Sh.tries_ite]; split
      · rw [Sh.tries_bind, tries_lift]; exact val_intro fun a _ => (tries_ok _ _ _ _).2 (H _ _ hj)
      · exact (tries_ok _ _ _ _).2 (H _ _ hj)
    have fin : ∀ (isF : Bool) (n : Int), Tries ((do
        let big : Bool := decide (¬(0 ≤ n ∧ n < 8 ^ (d - 1)))
        if big = true then setI (put · (.int 0)) else if isF = true then setI (put · (.int n)) else pure ()
        if (big || isF) = true ∧ (dget pax (cs name)).isSome = false then return dset pax (cs name) (← lift (W.str v)) else return pax : IM (List (T × T))) i) k fun _ _ => True := by
      intro isF n; dsimp only
      by_cases c : ¬(0 ≤ n ∧ n < 8 ^ (d - 1))
      · simp only [c, decide_true, ite_true, Sh.tries_bind, tries_setI]; exact last _ _ (hp _ _ hi)
      · simp only [c, decide_false, ite_false, Bool.false_eq_true]
        cases isF with
        | true => simp only [ite_true, Sh.tries_bind, tries_setI]; exact last _ _ (hp _ _ hi)
        | false => simp only [ite_false, Bool.false_eq_true, Sh.tries_bind, Sh.tries_pure]; exact last _ _ hi
    cases v with
    | float x => dsimp only; rw [Sh.tries_bind, tries_lift]; exact val_intro fun n _ => fin true n
    | int n => dsimp only; rw [Sh.tries_bind, Sh.tries_pure]; exact fin false n
    | none => dsimp only; rw [Sh.tries_bind]; exact (tries_error _ _ _ _).2 trivial
end
def Whole (b : B) : Prop := b.length % 512 = 0 ∧ 512 ≤ b.length
theorem Whole.app {a b : B} (h : a.length % 512 = 0) (h' : b.length = 512) : Whole (a ++ b) := by unfold Whole; rw [List.length_append]; omega
section
variable {W : Txt} (hW : Encodes W) {e r : T} {i : Info} (fi : Fine i)
include hW fi
theorem ustar_len : Tries (createUstar W e r i) (fun b _ => Whole b) fun _ _ => True := by
  have pos : Bytes posixMagic := show ∀ x ∈ posixMagic, x < 256 by decide
  have hd : ∀ j : Info, Fine j → Val (fun _ _ => True) (createHeader W j 0 e r) j fun b _ => Whole b := fun j hj => val_intro fun b h => by have := header_len hW hj.1 hj.2 h; unfold Whole; omega
  have fj : Fine { i with magic := some posixMagic } := ⟨fi.1, fun m h => by cases h; exact pos⟩
  unfold createUstar; simp only [Sh.tries_bind, tries_setI, tries_getI, Sh.tries_ite, Sh.tries_raise, tries_lift]
  refine tries_key fun l => val_intro fun _ _ => ?_
  split
  · trivial
  · refine tries_key fun n => val_intro fun _ _ => ?_
    split
    · exact val_intro fun p _ => hd _ ⟨fj.1, fj.2⟩
    · exact hd _ fj
theorem gnu_len : Tries (createGnu W e r i) (fun b _ => Whole b) fun _ _ => True := by
  have gm : Bytes gnuMagic := show ∀ x ∈ gnuMagic, x < 256 by decide
  have hd : ∀ (a : B) (j : Info), a.length % 512 = 0 → Fine j → Val (fun _ _ => True) (createHeader W j 1 e r) j fun b _ => Whole (a ++ b) := fun a j ha hj => val_intro fun b h => .app ha (header_len hW hj.1 hj.2 h)
  have fj : Fine { i with magic := some gnuMagic } := ⟨fi.1, fun m h => by cases h; exact gm⟩
  have k1 : Bytes [75] := show ∀ x ∈ ([75] : B), x < 256 by decide
  have k2 : Bytes [76] := show ∀ x ∈ ([76] : B), x < 256 by decide
  unfold createGnu; simp only [Sh.tries_bind, tries_setI, tries_getI, Sh.tries_ite, Sh.tries_pure, tries_lift]
  refine tries_key fun l => val_intro fun _ _ => ?_
  have rest : ∀ b1 : B, b1.length % 512 = 0 → Tries (key "name" i.name { i with magic := some gnuMagic }) (fun n s => Val (fun _ _ => True) (W.enc e r n) s fun a s => if a.length > 100 then Val (fun _ _ => True) (createGnuLong W n [76] e r) s fun b2 s => Val (fun _ _ => True) (createHeader W s 1 e r) s fun a s => Whole (b1 ++ b2 ++ a) else Val (fun _ _ => True) (createHeader W s 1 e r) s fun a s => Whole (b1 ++ [] ++ a)) fun _ _ => True := by
    intro b1 h1; refine tries_key fun n => val_intro fun _ _ => ?_
    split
    · refine val_intro fun b2 h2 => hd _ _ ?_ fj
      have := gnuLong_len hW k2 h2; rw [List.length_append]; omega
    · exact hd _ _ (by simpa using h1) fj
  split
  · exact val_intro fun b1 h1 => rest b1 (gnuLong_len hW k1 h1)
  · exact rest [] rfl
theorem pax_len {pax : List (T × T)} : Tries (createPax W pax e i) (fun b _ => Whole b) fun _ _ => True := by
  have pos : Bytes posixMagic := show ∀ x ∈ posixMagic, x < 256 by decide
  have fj : Fine { i with magic := some posixMagic } := ⟨fi.1, fun m h => by cases h; exact pos⟩
  have x : Bytes [120] := show ∀ x ∈ ([120] : B), x < 256 by decide
  unfold createPax; simp only [Sh.tries_bind, tries_setI, tries_getI, tries_lift]
  refine val_intro fun _ _ => val_intro fun _ _ => val_intro fun _ _ => val_intro fun _ _ => ?_
  refine num_fine (fun i v h => ⟨h.1, h.2⟩) fj fun p j hj => num_fine (fun i v h => ⟨h.1, h.2⟩) hj fun p j hj => num_fine (fun i v h => ⟨h.1, h.2⟩) hj fun p j hj => num_fine (fun i v h => ⟨h.1, h.2⟩) hj fun p j hj => ?_
  have last : ∀ b : B, b.length % 512 = 0 → Val (fun _ _ => True) (createHeader W j 0 asciiT replaceT) j fun a s => Tries ((pure (b ++ a) : IM B) s) (fun b _ => Whole b) fun _ _ => True :=
    fun b hb => val_intro fun a h => (tries_ok _ _ _ _).2 (.app hb (header_len hW hj.1 hj.2 h))
  split
  · rw [Sh.tries_bind, tries_lift]; exact val_intro fun b h => by simp only [Sh.tries_bind, tries_getI, tries_lift]; exact last b (paxGen_len hW x h)
  · simp only [Sh.tries_bind, Sh.tries_pure, tries_getI, tries_lift]; exact val_intro fun a h => .app (a := []) rfl (header_len hW hj.1 hj.2 h)
end
theorem tobuf_len {F : Type} {W : Txt} (hW : Encodes W) {t : TI F} (ht : Bytes t.type) {f : Int} {e r : T} {b : B} (h : tobuf W t f e r = .ok b) : Whole b := by
  have fi : Fine (getInfo t) := by
    have k : (getInfo t).type = some (some t.type) ∧ (getInfo t).magic = none := by unfold getInfo; dsimp only; split <;> exact ⟨rfl, rfl⟩
    exact ⟨fun x h => by rw [k.1] at h; cases h; exact ht, fun m h => by rw [k.2] at h; cases h⟩
  have use : ∀ {m : IM B} {i : Info}, Tries (m i) (fun b _ => Whole b) (fun _ _ => True) → (m i).1 = .ok b → Whole b := by
    intro m i H h; rcases e : m i with ⟨x | x, s⟩ <;> rw [e] at H h
    · cases h
    · cases h; rw [tries_ok] at H; exact H
  unfold tobuf at h; dsimp only at h
  cases hn : firstNone (getInfo t) with
  | some n => rw [hn] at h; cases h
  | none =>
    rw [hn] at h; dsimp only at h
    split at h
    · exact use (ustar_len hW fi) h
    · split at h
      · exact use (gnu_len hW fi) h
      · split at h
        · exact use (pax_len hW fi) h
        · cases h

/-! ### The copy of the data -/

/-- A file on which `dst` is written, with its length `size`: a write that returns has put all bytes at the end; reading, also of any other file, does not change it and gives at most what was asked for; closing does not change it. -/
structure Disk {U F : Type} (W : FileW U F) (size : U → Nat) (dst : F) : Prop where
  write : ∀ b u u', W.write dst b u = (.ok (), u') → size u' = size u + b.length
  read : ∀ f n u b u', W.read f n u = (.ok b, u') → size u' = size u ∧ (0 ≤ n → (b.length : Int) ≤ n)
  close : ∀ f u u', W.close f u = (.ok (), u') → size u' = size u
section
variable {U F : Type} {W : FileW U F} {size : U → Nat} {dst : F} (D : Disk W size dst) {exc : String → PyExc} {src : F}
include D
theorem one_len {n : Int} (hn : 0 ≤ n) {u u' : U} {a : Unit} (h : copyOne (pair W src dst) exc n u = (.ok a, u')) : (size u' : Int) = size u + n := by
  unfold copyOne at h
  obtain ⟨b, u1, h1, h⟩ := m_bind h
  have r := D.read _ _ _ _ _ h1
  have := r.2 hn
  split at h
  · cases h
  · have := D.write _ _ _ h; omega
theorem times_len {n : Int} (hn : 0 ≤ n) : ∀ (k : Nat) {u u' : U} {a : Unit}, times (copyOne (pair W src dst) exc n) k u = (.ok a, u') → (size u' : Int) = size u + k * n
  | 0, u, u', a, h => by have := (m_pure h).2; subst this; simp
  | k + 1, u, u', a, h => by
    unfold times at h
    obtain ⟨_, u1, h1, h⟩ := m_bind h
    have a1 := one_len D hn h1
    have a2 := times_len hn k h
    rw [a2, a1]; have : ((k + 1 : Nat) : Int) * n = k * n + n := by rw [Int.natCast_add, Int.add_mul]; simp
    omega
theorem copy_len {n : Int} (hn : 0 ≤ n) {c : Option Int} (hc : ∀ x, c = some x → 0 ≤ x) {u u' : U} {a : Unit} (h : copyfileobj (pair W src dst) exc (some n) c u = (.ok a, u')) : (size u' : Int) = size u + n := by
  have pos : 0 < orSize c := by
    unfold orSize; cases c with
    | none => decide
    | some x => have := hc x rfl; dsimp only; split <;> omega
  unfold copyfileobj at h; dsimp only at h
  split at h
  · rename_i z; have := (m_pure h).2; subst this; omega
  · obtain ⟨_, u1, h1, h⟩ := m_bind h
    have a1 := times_len D (Int.le_of_lt pos) _ h1
    have m := Int.fmod_nonneg_of_pos n pos
    have q : 0 ≤ n.fdiv (orSize c) := Int.fdiv_nonneg hn (Int.le_of_lt pos)
    have e := Int.mul_fdiv_add_fmod n (orSize c)
    rw [Int.toNat_of_nonneg q, Int.mul_comm] at a1
    split at h
    · have := one_len D m h; omega
    · have := (m_pure h).2; subst this; omega
end

/-! ### The law -/

/-- An archive that is being written: open, in mode a, w or x, and its offset is the length of the file, which is a multiple of 512 -/
structure Writing {U F : Type} (W : FileW U F) (size : U → Nat) (s : TF F × U) : Prop where
  disk : Disk W size s.1.fileobj
  codec : Encodes W.txt
  closed : s.1.closed = false
  mode : writes s.1.mode = true
  buf : ∀ x, s.1.copybufsize = some x → 0 ≤ x
  offset : s.1.offset = size s.2
  block : size s.2 % 512 = 0
/-- `addfile` for one after the other, and the length of the file before each -/
def puts {U F : Type} (size : U → Nat) (addf : TI Nat → Option F → AM U F Unit) : List (TI Nat × Option F) → AM U F (List Nat)
  | [] => return []
  | (t, f) :: l => do
    let n := size (← fun s => (.ok s.2, s))
    addf t f
    return n :: (← puts size addf l)
/-- When all calls return: each header stands where the file ended before it, at a multiple of 512; and after `close` the length of the file is a multiple of 10240, with at least 1024 bytes behind the members and fewer than 1024 + 10240. -/
def RecordLaw (addf : ∀ {U F : Type}, FileW U F → TI Nat → Option F → AM U F Unit) (cl : ∀ {U F : Type}, FileW U F → AM U F Unit) : Prop :=
  ∀ (U F : Type) (W : FileW U F) (size : U → Nat) (s : TF F × U), Writing W size s → ∀ l : List (TI Nat × Option F), (∀ x ∈ l, 0 ≤ x.1.size ∧ Bytes x.1.type) →
    ∀ ns s', puts size (addf W) l s = (.ok ns, s') → (∀ n ∈ ns, n % 512 = 0) ∧ size s'.2 % 512 = 0 ∧ s'.1.offset = size s'.2 ∧
      ∀ s'', cl W s' = (.ok (), s'') → size s''.2 % 10240 = 0 ∧ size s'.2 + 1024 ≤ size s''.2 ∧ size s''.2 < size s'.2 + 1024 + 10240
section
variable {U F : Type} {W : FileW U F} {size : U → Nat} {s s' : TF F × U}
theorem tries_intro {U α : Type} {r : Except PyExc α × U} {k : α → U → Prop} (H : ∀ a s, r = (.ok a, s) → k a s) : Tries r k (fun _ _ => True) := by
  rcases r with ⟨e | a, s⟩
  · rw [tries_error]; trivial
  · rw [tries_ok]; exact H a s rfl
theorem tries_intro2 {U α : Type} {r : Except PyExc α × U} {k : α → U → Prop} {h : PyExc → U → Prop} (H : ∀ a s, r = (.ok a, s) → k a s) (H' : ∀ e s, h e s) : Tries r k h := by
  rcases r with ⟨e | a, s⟩
  · rw [tries_error]; exact H' _ _
  · rw [tries_ok]; exact H a s rfl
theorem of_tries {U α : Type} {r : Except PyExc α × U} {k : α → U → Prop} {a : α} {s : U} (H : Tries r k (fun _ _ => True)) (h : r = (.ok a, s)) : k a s := by rw [h, tries_ok] at H; exact H
theorem addfile_keeps (w : Writing W size s) {t : TI Nat} {f : Option F} (h0 : 0 ≤ t.size) (ht : Bytes t.type) {a : Unit} (h : addfile W t f s = (.ok a, s')) : Writing W size s' := by
  refine of_tries (k := fun _ s' => Writing W size s') ?_ h
  rw [addfile_iff]; unfold AddfileIs CheckIs
  rw [ite_eq_right (by rw [w.closed]; decide)]; dsimp only
  split
  · split
    · trivial
    refine val_intro fun buf hb => ?_
    have hl := tobuf_len w.codec ht hb
    unfold Ta.Out; refine tries_intro fun _ u1 h1 => ?_
    have l1 := w.disk.write _ _ _ h1
    have wo := w.offset; have wb := w.block; have l2 := hl.1
    dsimp only at l1 ⊢
    cases f with
    | none => dsimp only; exact ⟨w.disk, w.codec, w.closed, w.mode, w.buf, by dsimp only; omega, by dsimp only; omega⟩
    | some src =>
      dsimp only; unfold DataIs; dsimp only; rw [← copyfile_iff]; refine tries_intro fun _ u2 h2 => ?_
      have l3 := copy_len w.disk h0 w.buf h2
      split
      · exact ⟨w.disk, w.codec, w.closed, w.mode, w.buf, by dsimp only; omega, by dsimp only; omega⟩
      · refine tries_intro fun _ u3 h3 => ?_
        have l4 := w.disk.write _ _ _ h3
        rw [List.length_replicate] at l4; dsimp only at l4
        exact ⟨w.disk, w.codec, w.closed, w.mode, w.buf, by dsimp only; omega, by dsimp only; omega⟩
  · trivial
theorem puts_keeps : ∀ (l : List (TI Nat × Option F)) {s s' : TF F × U} {ns : List Nat}, Writing W size s → (∀ x ∈ l, 0 ≤ x.1.size ∧ Bytes x.1.type) → puts size (addfile W) l s = (.ok ns, s') → (∀ n ∈ ns, n % 512 = 0) ∧ Writing W size s'
  | [], s, s', ns, w, _, h => by have := m_pure h; rw [← this.1, ← this.2]; exact ⟨by simp, w⟩
  | (t, f) :: l, s, s', ns, w, hl, h => by
    unfold puts at h
    obtain ⟨u, s1, h1, h⟩ := m_bind h
    cases h1
    obtain ⟨_, s1, h1, h⟩ := m_bind h
    obtain ⟨r, s2, h2, h⟩ := m_bind h
    have x := hl _ (List.mem_cons_self ..)
    have k := puts_keeps l (addfile_keeps w x.1 x.2 h1) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h2
    have := m_pure h; rw [← this.1, ← this.2]
    exact ⟨fun n hn => (List.mem_cons.1 hn).elim (fun e => e ▸ w.block) (k.1 n), k.2⟩
theorem close_len (w : Writing W size s) {a : Unit} (h : close W s = (.ok a, s')) : size s'.2 % 10240 = 0 ∧ size s.2 + 1024 ≤ size s'.2 ∧ size s'.2 < size s.2 + 1024 + 10240 := by
  refine of_tries (k := fun _ s' => size s'.2 % 10240 = 0 ∧ size s.2 + 1024 ≤ size s'.2 ∧ size s'.2 < size s.2 + 1024 + 10240) ?_ h
  have wo := w.offset; have wb := w.block
  have own : ∀ (s1 : TF F × U), size s1.2 % 10240 = 0 ∧ size s.2 + 1024 ≤ size s1.2 ∧ size s1.2 < size s.2 + 1024 + 10240 → OwnIs W (fun _ _ => True) s1 fun _ s' => size s'.2 % 10240 = 0 ∧ size s.2 + 1024 ≤ size s'.2 ∧ size s'.2 < size s.2 + 1024 + 10240 := by
    intro s1 h1; unfold OwnIs; split
    · exact h1
    · unfold Ta.Out; refine tries_intro fun _ u hu => ?_
      dsimp only; rw [w.disk.close _ _ _ hu]; exact h1
  have trash : ∀ (s1 : TF F × U), OwnIs W (fun _ _ => True) s1 fun _ _ => True := by
    intro s1; unfold OwnIs; split
    · trivial
    · unfold Ta.Out; exact tries_intro fun _ _ _ => trivial
  have m : s.1.mode = cs "a" ∨ s.1.mode = cs "w" ∨ s.1.mode = cs "x" := by have := w.mode; unfold writes at this; simpa using this
  rw [close_iff]; unfold CloseIs EndIs
  rw [ite_eq_right (by rw [w.closed]; decide), ite_eq_left m]
  unfold Ta.Out; refine tries_intro2 (fun _ u1 h1 => ?_) fun _ _ => trash _
  have l1 := w.disk.write _ _ _ h1
  rw [List.length_replicate] at l1; dsimp only at l1 ⊢
  split
  · rename_i z; exact own _ (by dsimp only; omega)
  · refine tries_intro2 (fun _ u2 h2 => ?_) fun _ _ => trash _
    have l2 := w.disk.write _ _ _ h2
    rw [List.length_replicate] at l2
    exact own _ (by dsimp only; omega)
theorem record_law : RecordLaw addfile close := by
  intro U F W size s w l hl ns s' h
  have k := puts_keeps l w hl h
  exact ⟨k.1, k.2.block, k.2.offset, fun s'' h' => close_len k.2 h'⟩
end
end PyLean.TextLibs.Taf
