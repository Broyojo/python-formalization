import PyLean.CoreLibs.NetMod.LawWorld
import PyLean.CoreLibs.NetMod.CjCookie
import PyLean.CoreLibs.NetMod.CjJar

/-! The laws of `Cookie.is_expired` and of `clear_expired_cookies` -/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise finallyX cs bind_run pure_run raise_run)

/-- A cookie as far as the laws need it: its place in the jar and its time -/
structure Ck where
  domain : T
  path : T
  name : T
  expires : Option Int
  deriving DecidableEq
def Ck.key (c : Ck) : T × T × T := (c.domain, c.path, c.name)
def Expired (now : Int) (c : Ck) : Bool := match c.expires with | some t => decide (t ≤ now) | none => false
/-- The cookies of the jar, what is left of its iterator, and how often the lock is held -/
structure JSt where
  jar : List Ck
  it : List Ck
  held : Nat
/-- The clock says `clock`. -/
def eW (clock : Int) : World JSt (P Ck) := { pW id with
  attr := fun n o => match n, o with
    | "expires", .ref c => return match c.expires with | some t => .int t | none => .none
    | "domain", .ref c => return .str c.domain
    | "path", .ref c => return .str c.path
    | "name", .ref c => return .str c.name
    | "_cookies_lock", .name "jar" => return .name "lock"
    | _, _ => unmodelled
  call := fun n a => match n, a with
    | "time.time()", [] => return .int clock
    | _, _ => unmodelled }
/-- `is_expired` is its body. `iter(self)` takes the cookies that are there now; `clear` with the three names takes that cookie out, a KeyError without it. -/
def jW (clock : Int) : World JSt (P Ck) := { eW clock with
  call := fun n a => match n, a with
    | "_.is_expired(_)", [.ref c, .int now] => cookieIsExpired (eW clock) (.ref c, some (.int now))
    | "_.is_expired()", [.ref c] => cookieIsExpired (eW clock) (.ref c, none)
    | "_.acquire()", [.name "lock"] => fun s => (.ok (.bool true), { s with held := s.held + 1 })
    | "_.release()", [.name "lock"] => fun s => if s.held = 0 then (.error (.exc "RuntimeError" []), s) else (.ok .none, { s with held := s.held - 1 })
    | "iter(_)", [.name "jar"] => fun s => (.ok (.name "iterator"), { s with it := s.jar })
    | "_.clear(_, _, _)", [.name "jar", .str d, .str p, .str n] => fun s =>
      if s.jar.any (fun c => c.key = (d, p, n)) = true then (.ok .none, { s with jar := s.jar.filter fun c => c.key ≠ (d, p, n) }) else (.error (.exc "KeyError" []), s)
    | n, a => (eW clock).call n a
  next := fun o => match o with
    | .name "iterator" => fun s => match s.it with | [] => (.ok none, s) | c :: l => (.ok (some (.ref c)), { s with it := l })
    | _ => unmodelled }
def ExpiredLawOf (f : World JSt (P Ck) → P Ck × Option (P Ck) → M JSt (P Ck) (P Ck)) : Prop := ∀ (clock : Int) (c : Ck) (s : JSt),
  (∀ now, f (eW clock) (.ref c, some (.int now)) s = (.ok (.bool (Expired now c)), s)) ∧
  f (eW clock) (.ref c, none) s = (.ok (.bool (Expired clock c)), s) ∧ f (eW clock) (.ref c, some .none) s = (.ok (.bool (Expired clock c)), s)
def ExpiredLaw : Prop := ExpiredLawOf fun W a => cookieIsExpired W a
theorem expiredLaw_proven : ExpiredLaw := by
  intro clock c s
  obtain ⟨d, p, n, e⟩ := c
  cases e with
  | none => exact ⟨fun _ => rfl, rfl, rfl⟩
  | some t => 
    refine ⟨fun now => ?_, ?_, ?_⟩
    · show (if decide (t ≤ now) = true then (pure (.bool true) : M JSt (P Ck) (P Ck)) else pure (.bool false)) s = _
      by_cases h : t ≤ now <;> simp [h, Expired, pure_run]
    · show (if decide (t ≤ clock) = true then (pure (.bool true) : M JSt (P Ck) (P Ck)) else pure (.bool false)) s = _
      by_cases h : t ≤ clock <;> simp [h, Expired, pure_run]
    · show (if decide (t ≤ clock) = true then (pure (.bool true) : M JSt (P Ck) (P Ck)) else pure (.bool false)) s = _
      by_cases h : t ≤ clock <;> simp [h, Expired, pure_run]
/-- Exactly the cookies that are expired at the time of the call are taken out, the others stay in their order; the lock is free again. -/
def ClearLawOf (f : World JSt (P Ck) → Nat → P Ck → M JSt (P Ck) (P Ck)) : Prop := ∀ (clock : Int) (s : JSt) (n : Nat), s.jar.length < n → (s.jar.map Ck.key).Nodup →
  f (jW clock) n (.name "jar") s = (.ok .none, { s with jar := s.jar.filter (fun c => !Expired clock c), it := [] })
def ClearLaw : Prop := ClearLawOf fun W n a => jarClearExpired W n a

def without (now : Int) (l J : List Ck) : List Ck := J.filter fun x => !(l.any fun c => decide (c.key = x.key) && Expired now c)
theorem clear_loop (clock : Int) (body : Unit → P Ck → M JSt (P Ck) (Unit ⊕ Unit))
    (H : ∀ c s, c ∈ s.jar → body () (.ref c) s = (.ok (.inl ()), if Expired clock c = true then { s with jar := s.jar.filter fun x => x.key ≠ c.key } else s)) :
    ∀ (l : List Ck) (n : Nat) (J : List Ck) (h : Nat), l.length < n → (∀ c ∈ l, c ∈ J) → (l.map Ck.key).Nodup → whileX (jW clock) (fun b => do
      match ← (jW clock).next (.name "iterator") with
      | some x => body b x
      | none => return .inr b) n () { jar := J, it := l, held := h } = (.ok (), { jar := without clock l J, it := [], held := h })
  | [], n + 1, J, h, _, _, _ => by
    have : without clock [] J = J := by simp [without]
    rw [this]; rfl
  | c :: l, n + 1, J, h, hn, hs, hd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hd
    unfold whileX
    have e : (jW clock).next (.name "iterator") { jar := J, it := c :: l, held := h } = (.ok (some (.ref c)), { jar := J, it := l, held := h }) := rfl
    simp only [bind_run, e, H c { jar := J, it := l, held := h } (hs c (by simp))]
    by_cases hx : Expired clock c = true
    · simp only [hx, if_true]
      rw [clear_loop clock body H l n _ h (by simp at hn; omega) ?_ hd.2]
      · have : without clock l (J.filter fun x => x.key ≠ c.key) = without clock (c :: l) J := by
          unfold without; rw [List.filter_filter]; congr 1; funext x
          by_cases hk : c.key = x.key
          · simp [hk, hx]
          · have : ¬ x.key = c.key := fun h => hk h.symm
            simp [hk, this]
        rw [this]
      · intro x hxl; rw [List.mem_filter]; refine ⟨hs x (by simp [hxl]), ?_⟩
        simpa using hd.1 x hxl
    · simp only [hx, if_false, Bool.false_eq_true]
      rw [clear_loop clock body H l n J h (by simp at hn; omega) (fun x hx => hs x (by simp [hx])) hd.2]
      have : without clock l J = without clock (c :: l) J := by unfold without; congr 1; funext x; simp [hx]
      rw [this]
theorem key_inj : ∀ l : List Ck, (l.map Ck.key).Nodup → ∀ a b, a ∈ l → b ∈ l → a.key = b.key → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | x :: l, hd, a, b, ha, hb, hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hd
    rw [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at hk; exact absurd hk.symm (hd.1 b hb)
    · rw [hb] at hk; exact absurd hk (hd.1 a ha)
    · exact key_inj l hd.2 a b ha hb hk
theorem without_self {now : Int} {l : List Ck} (hd : (l.map Ck.key).Nodup) : without now l l = l.filter fun c => !Expired now c := by
  unfold without; apply List.filter_congr; intro x hx
  have inj : ∀ c ∈ l, c.key = x.key → c = x := fun c hc hk => key_inj l hd c x hc hx hk
  congr 1
  cases h : Expired now x with
  | true => rw [List.any_eq_true]; exact ⟨x, hx, by simp [h]⟩
  | false =>
    rw [List.any_eq_false]; intro c hc hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [inj c hc hh.1, h] at hh; exact absurd hh.2 (by simp)
theorem clear_over {clock : Int} {body : Unit → P Ck → M JSt (P Ck) (Unit ⊕ Unit)} {n : Nat} {J it : List Ck} {h : Nat} (hn : J.length < n) (hd : (J.map Ck.key).Nodup)
    (H : ∀ c s, c ∈ s.jar → body () (.ref c) s = (.ok (.inl ()), if Expired clock c = true then { s with jar := s.jar.filter fun x => x.key ≠ c.key } else s)) :
    overE (jW clock) n (.name "jar") () body (fun st => st) { jar := J, it := it, held := h } = (.ok (), { jar := J.filter fun c => !Expired clock c, it := [], held := h }) := by
  rw [← without_self hd]; unfold overE; rw [bind_run]
  have e4 : (jW clock).call "iter(_)" [.name "jar"] { jar := J, it := it, held := h } = (.ok (.name "iterator"), { jar := J, it := J, held := h }) := rfl
  rw [e4]; dsimp only; refine Eq.trans (congrFun (congrFun (congrFun (congrArg (whileX (jW clock)) (funext fun b => ?_)) n) _) _) (clear_loop clock body H J n J h hn (fun _ h => h) hd)
  apply congrArg; funext x; cases x <;> rfl
theorem finally_ok {U O α : Type} {m : M U O α} {c : M U O Unit} {s s1 s2 : U} {a : α} (h1 : m s = (.ok a, s1)) (h2 : c s1 = (.ok (), s2)) : finallyX m c s = (.ok a, s2) := by
  unfold finallyX; rw [h1]; dsimp only; rw [h2]
theorem clearLaw_proven : ClearLaw := by
  intro clock ⟨J, it, h⟩ n hn hd
  simp only at hn hd
  unfold jarClearExpired
  have e1 : ∀ s, (jW clock).attr "_cookies_lock" (.name "jar") s = (.ok (.name "lock"), s) := fun _ => rfl
  have e2 : ∀ s, (jW clock).call "_.acquire()" [.name "lock"] s = (.ok (.bool true), { s with held := s.held + 1 }) := fun _ => rfl
  have e3 : ∀ s, (jW clock).call "time.time()" [] s = (.ok (.int clock), s) := fun _ => rfl
  have e5 : ∀ J it h, (jW clock).call "_.release()" [.name "lock"] { jar := J, it := it, held := h + 1 } = (.ok .none, { jar := J, it := it, held := h }) := fun _ _ _ => rfl
  simp only [joined, bind_run, do_, e1, e2, e3, pure_run]
  rw [finally_ok (a := ()) (s1 := { jar := J.filter fun c => !Expired clock c, it := [], held := h + 1 }) (s2 := { jar := J.filter fun c => !Expired clock c, it := [], held := h })]
  · rfl
  rotate_left
  · simp only [e1, e5, bind_run, pure_run]
  simp only [bind_run, e3]
  rw [clear_over hn hd]
  · rfl
  · intro c s hc
    have a1 : (jW clock).call "_.is_expired(_)" [.ref c, .int clock] s = (.ok (.bool (Expired clock c)), s) := (expiredLaw_proven clock c s).1 clock
    have a2 : (jW clock).truth (.bool (Expired clock c)) s = (.ok (Expired clock c), s) := rfl
    have a3 : (jW clock).attr "domain" (.ref c) s = (.ok (.str c.domain), s) ∧ (jW clock).attr "path" (.ref c) s = (.ok (.str c.path), s) ∧ (jW clock).attr "name" (.ref c) s = (.ok (.str c.name), s) := ⟨rfl, rfl, rfl⟩
    have a4 : (jW clock).call "_.clear(_, _, _)" [.name "jar", .str c.domain, .str c.path, .str c.name] s = (.ok .none, { s with jar := s.jar.filter fun x => x.key ≠ c.key }) := by
      show (if s.jar.any (fun x => decide (x.key = c.key)) = true then _ else _) = _
      rw [if_pos (List.any_eq_true.2 ⟨c, hc, by simp⟩)]; rfl
    simp only [bind_run, a1, a2]
    cases hx : Expired clock c with
    | false => rfl
    | true => simp only [if_true, bind_run, a3.1, a3.2.1, a3.2.2, a4]; rfl
end PyLean.CoreLibs.NetMod
