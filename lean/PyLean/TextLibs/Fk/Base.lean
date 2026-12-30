import PyLean.TextLibs.Sn.Spawn

/-! Lib/multiprocessing/forkserver.py: steps that the files before do not have, with a proof for each that its relation leaves one outcome; and the eight bytes of a signed number -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf Sn
open PyLean.TextLibs.Bd (T)

/-- What `%d` makes of v, which is the argument number a of the format: an int, and the error of a value that is no number; an object and a float have no rule. -/
def decM (a : Nat) (v : V) : M T := match numOf v with | some i => return Bd.num i | none => if isObj v = true ∨ (fltOf v).isSome = true then raise badShape else raise (typeX (cs "format argument " ++ (Bd.num a ++ (cs ": %d requires a real number, not " ++ kindName v))))
def DecAt {β : Type} (a : Nat) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ i, numOf v = some i → K (Bd.num i) s) ∧ (numOf v = none → (isObj v = true ∨ (fltOf v).isSome = true → y = (.error badShape, s)) ∧ (¬(isObj v = true ∨ (fltOf v).isSome = true) → y = (.error (typeX (cs "format argument " ++ (Bd.num a ++ (cs ": %d requires a real number, not " ++ kindName v)))), s)))
theorem dec_iff {β : Type} {a v} {w : World} {s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DecAt a v s y K ↔ y = Then (decM a v w s) k := by
  unfold DecAt decM; cases numOf v with
  | some i => exact Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (h _ _)
  | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl

/-- One step of `all(type(m) is str for m in v)`: is there an answer now? -/
def textTurn (q : Src) : L (Src ⊕ Bool) := do match ← lift (nextM q) with | none => return .inr true | some (x, q) => if isText x = true then return .inl q else return .inr false
def TextTurn (w : World) (q : Src) (s : S) (y : R (Src ⊕ Bool)) : Prop := Member q w s y (fun s => y = (.ok (.inr true), s)) fun x q s => (isText x = true → y = (.ok (.inl q), s)) ∧ (¬isText x = true → y = (.ok (.inr false), s))
theorem textTurn_iff {w q s y} : TextTurn w q s y ↔ Gives (textTurn q) w s y :=
  step_iff (K := fun o s => match o with | none => y = (.ok (.inr true), s) | some (x, q) => (isText x = true → y = (.ok (.inl q), s)) ∧ (¬isText x = true → y = (.ok (.inr false), s))) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨x, q⟩
    · exact gives_pure
    · exact gives_if gives_pure gives_pure

/-- `with f as g: ...` whose block has a state a that outlives an exception: o is the exception that left the block, and at the end the one that goes on. -/
def withK {α : Type} (f : V) (m : V → L (α × Option X)) : L (α × Option X) := do
  if plain f = true then fail (noWithX f) else do
    let g ← fn "with" [f]; let r ← m g
    match r.2 with
    | none => match ← tryL (fn "with end" [f, .none]) ["BaseException"] with | .inl e => return (r.1, some e) | .inr _ => return (r.1, none)
    | some e => match ← tryL (do let x ← fn "with end" [f, excObj e]; is x) ["BaseException"] with | .inl d => return (r.1, some d) | .inr b => if b = true then return (r.1, none) else return (r.1, some e)
def WithK {α : Type} (f : V) (A : V → S → R (α × Option X) → Prop) (w : World) (s : S) (y : R (α × Option X)) : Prop := (plain f = true → y = (.error (noWithX f), s)) ∧ (¬plain f = true → On (w.ask "with" [f] s) y fun g s => Behind (A g s) y fun r s =>
  (r.2 = none → Caught (fun z : R V => On (w.ask "with end" [f, .none] s) z fun v s => z = (.ok v, s)) ["BaseException"] y (fun e s => y = (.ok (r.1, some e), s)) fun _ s => y = (.ok (r.1, none), s)) ∧
  (∀ e, r.2 = some e → Caught (fun z : R Bool => On (w.ask "with end" [f, excObj e] s) z fun x s => Truth x w s z fun b s => z = (.ok b, s)) ["BaseException"] y (fun d s => y = (.ok (r.1, some d), s)) fun b s => (b = true → y = (.ok (r.1, none), s)) ∧ (¬b = true → y = (.ok (r.1, some e), s))))
theorem withK_iff {α : Type} {f : V} {A : V → S → R (α × Option X) → Prop} {m : V → L (α × Option X)} {w s y} (h : ∀ g s r, A g s r ↔ Gives (m g) w s r) : WithK f A w s y ↔ Gives (withK f m) w s y := by
  unfold WithK withK; refine gives_if gives_raise ?_
  refine step_iff (fun _ h => on_iff h) fun g s => behind_iff (h g s) fun r s => ?_
  cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ (caught_iff (fun _ => by cz) (fun _ _ => gives_pure) fun _ _ => gives_pure)
  | some e => exact Iff.trans ⟨fun g => g.2 e rfl, fun g => ⟨nofun, fun _ q => (by cases q; exact g)⟩⟩ (caught_iff (fun _ => by cz) (fun _ _ => gives_pure) fun _ _ => gives_if gives_pure gives_pure)

/-! ### struct.Struct('q'): eight bytes, the lowest first -/
def low8 : Nat → Nat → T | 0, _ => [] | k + 1, n => n % 256 :: low8 k (n / 256)
def up8 : T → Nat | [] => 0 | b :: l => b + 256 * up8 l
/-- The bytes of i as a C long long -/
def packQ (i : Int) : T := low8 8 (if 0 ≤ i then i else i + 18446744073709551616).toNat
def unpackQ (t : T) : Int := if up8 t < 9223372036854775808 then up8 t else (up8 t : Int) - 18446744073709551616
theorem low8_length : ∀ {k n}, (low8 k n).length = k | 0, _ => rfl | k + 1, _ => by simp [low8, low8_length]
theorem low8_byte : ∀ {k n}, ∀ b ∈ low8 k n, b < 256
  | 0, _, _, h => nomatch h
  | k + 1, n, b, h => by rcases List.mem_cons.1 h with rfl | h; exact Nat.mod_lt _ (by decide); exact low8_byte b h
theorem up8_low8 : ∀ {k n}, up8 (low8 k n) = n % 256 ^ k
  | 0, n => by simp [low8, up8, Nat.mod_one]
  | k + 1, n => by show n % 256 + 256 * up8 (low8 k (n / 256)) = _; rw [up8_low8, Nat.pow_succ, Nat.mul_comm (256 ^ k), Nat.mod_mul]
/-- What read_signed() makes of the bytes that write_signed() sends is the number. -/
theorem unpackQ_packQ {i : Int} (h : -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) : unpackQ (packQ i) = i := by
  unfold unpackQ packQ; rw [up8_low8]; split <;> split <;> omega
theorem packQ_length {i} : (packQ i).length = 8 := low8_length

macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => dec_iff h) fun _ _ => ?_
  | fail "no step")
/-- What `t[n:]` is -/
def cutN (t : T) (n : Int) : T := t.drop (if 0 ≤ n then n else t.length + n).toNat
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk
