import PyLean.CoreLibs.ValMod.Hoare
import PyLean.CoreLibs.ValMod.RpVal

/-! getproxies_environment of urllib.request on an actual environment -/

namespace PyLean.CoreLibs.ValMod.En
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Rp (Dic)

/-- The dict and the list of the body, and the items that the running loop has left; the two loops follow each other. -/
structure S where
  d : Dic
  l : List V
  it : List V
/-- `d[k] = v`: an old key keeps its place -/
def setK (d : Dic) (k v : T) : Dic := if d.any (·.1 == k) then d.map (fun p => if p.1 == k then (k, v) else p) else d ++ [(k, v)]
def pop (d : Dic) (k : T) : Dic := d.filter (·.1 != k)
def look (d : Dic) (k : T) : Option T := (d.find? (·.1 == k)).map (·.2)
section
variable (lw : T → T) (E : Dic)
def Wen : World S V := { (vW (fun _ _ => none) cmps : World S V) with
  call := fun n a => match n, a with
    | "{}", [] => pure (.name "proxies")
    | "[]", [] => pure (.name "environment")
    | "iter(_)", [.name "os.environ"] => fun s => (.ok (.name "iterator"), { s with it := E.map fun p => .str p.1 })
    | "iter(_)", [.name "environment"] => fun s => (.ok (.name "iterator"), { s with it := s.l })
    | "len(_)", [.str t] => pure (.int t.length)
    | "_[_]", [.str t, .int i] => itemV (.str t) i
    | "_[_]", [.name "os.environ", .str n] => match look E n with | some v => pure (.str v) | none => raise (.exc "KeyError" [.str n])
    | "_[_:]", [.str t, .int i] => fromV (.str t) i
    | "_[:_]", [.str t, .int i] => pure (.str (t.take (bound t.length i)))
    | "_.lower()", [.str t] => pure (.str (lw t))
    | "_.append(_)", [.name "environment", x] => fun s => (.ok .none, { s with l := s.l ++ [x] })
    | "_[_] = _", [.name "proxies", .str k, .str v] => fun s => (.ok .none, { s with d := setK s.d k v })
    | "_.pop(_, _)", [.name "proxies", .str k, .none] => fun s => (.ok .none, { s with d := pop s.d k })
    | _, _ => unmodelled
  test := fun n a => match n, a with
    | "_ in _", [.str n, .name "os.environ"] => pure (E.any (·.1 == n))
    | n, a => match cmps n a with | some b => pure b | none => unmodelled
  next := fun v => match v with
    | .name "iterator" => fun s => match s.it with | x :: r => (.ok (some x), { s with it := r }) | [] => (.ok none, s)
    | _ => unmodelled }
/-- `os.environ` is `E`, its names in their order. -/
def envF : Except V Dic := let r := pxEnv (Wen lw E) (E.length + 1) () ⟨[], [], []⟩; r.1.map fun _ => r.2.d

section
variable {U : Type} (W : World U V)
def b1 (proxies environment : V) (st : V × V × V) (i3 : V) : M U V ((V × V × V) ⊕ (V × V × V)) := do
  let value := st.2.1
  let proxy_name := st.2.2
  let name := i3
  let r15 ← joined (α := V × V) (do
    let b16 ← joined (do
      let x23 ← W.call "len(_)" [name]
      let c22 ← W.test "_ > _" [x23, (W.int 5)]
      if c22 = true then do
        let x25 ← W.call "_[_]" [name, (W.int (-6))]
        let c24 ← W.test "_ == _" [x25, (W.s "_")]
        if c24 = true then do
          let x27 ← W.call "_[_:]" [name, (W.int (-5))]
          let x28 ← W.call "_.lower()" [x27]
          let c26 ← W.test "_ == _" [x28, (W.s "proxy")]
          return c26
        else do
          return false
      else do
        return false)
    if b16 = true then do
      let x17 ← W.call "_[_]" [(W.glob "os.environ"), name]
      let value := x17
      let x18 ← W.call "_[:_]" [name, (W.int (-6))]
      let x19 ← W.call "_.lower()" [x18]
      let proxy_name := x19
      do_ W "_.append(_)" [environment, (W.tup [name, value, proxy_name])]
      let r20 ← joined (α := Unit) (do
        let c21 ← W.truth value
        if c21 = true then do
          do_ W "_[_] = _" [proxies, proxy_name, value]
          return ()
        else do
          return ())
      return (value, proxy_name)
    else do
      return (value, proxy_name))
  let value := r15.1
  let proxy_name := r15.2
  return (.inl (name, value, proxy_name))
def b2 (proxies : V) (_ : V × V × V) (i6 : V) : M U V ((V × V × V) ⊕ (V × V × V)) := do
  let l8 ← unp W 3 i6
  let name := l8.getD 0 W.none
  let value := l8.getD 1 W.none
  let proxy_name := l8.getD 2 W.none
  let r9 ← joined (α := Unit) (do
    let x11 ← W.call "_[_:]" [name, (W.int (-6))]
    let c10 ← W.test "_ == _" [x11, (W.s "_proxy")]
    if c10 = true then do
      let r12 ← joined (α := Unit) (do
        let c13 ← W.truth value
        if c13 = true then do
          do_ W "_[_] = _" [proxies, proxy_name, value]
          return ()
        else do
          do_ W "_.pop(_, _)" [proxies, proxy_name, W.none]
          return ())
      return ()
    else do
      return ())
  return (.inl (name, value, proxy_name))
def px' (n : Nat) : M U V V := do
  let proxies ← W.call "{}" []
  let environment ← W.call "[]" []
  let r4 ← overE W n (W.glob "os.environ") (W.none, W.none, W.none) (b1 W proxies environment) id
  let r5 ← joined (α := Unit) (do
    let c14 ← W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")]
    if c14 = true then do
      do_ W "_.pop(_, _)" [proxies, (W.s "http"), W.none]
      return ()
    else do
      return ())
  let r7 ← overE W n environment (r4.1, r4.2.1, r4.2.2) (b2 W proxies) id
  return proxies
theorem px'_is (n : Nat) : pxEnv W n () = px' W n := rfl
end

/-- The first screen of a name, and the scheme that it names -/
def scr (n : T) : Bool := decide (6 ≤ n.length) && (n[n.length - 6]? == some 95) && (lw (n.drop (n.length - 5)) == cs "proxy")
def key (n : T) : T := lw (n.take (n.length - 6))
def ent (p : T × T) : V := .tup [.str p.1, .str p.2, .str (key lw p.1)]
def st1 (d : Dic) (p : T × T) : Dic := if scr lw p.1 = true ∧ p.2 ≠ [] then setK d (key lw p.1) p.2 else d
def isL (n : T) : Bool := n.drop (n.length - 6) == cs "_proxy"
def st2 (d : Dic) (p : T × T) : Dic := if isL p.1 = true then (if p.2 = [] then pop d (key lw p.1) else setK d (key lw p.1) p.2) else d
def mid (d : Dic) : Dic := if E.any (·.1 == cs "REQUEST_METHOD") = true then pop d (cs "http") else d
def res : Dic := (E.filter fun p => scr lw p.1).foldl (st2 lw) (mid E (E.foldl (st1 lw) []))

theorem step1 (n v : T) (hl : look E n = some v) (st : V × V × V) (d : Dic) (l r : List V) :
    ∃ st', b1 (Wen lw E) (.name "proxies") (.name "environment") st (.str n) ⟨d, l, r⟩ = (.ok (.inl st'), ⟨st1 lw d (n, v), if scr lw n = true then l ++ [ent lw (n, v)] else l, r⟩) := by
  unfold b1 joined st1 scr
  have a1 : ∀ s, (Wen lw E).call "len(_)" [.str n] s = (.ok (.int n.length), s) := fun _ => rfl
  have a2 : ∀ s, (Wen lw E).test "_ > _" [.int n.length, (Wen lw E).int 5] s = (.ok (decide ((n.length : Int) > 5)), s) := fun _ => rfl
  simp only [bind_run, a1, a2]
  by_cases h : 6 ≤ n.length
  · have h' : (n.length : Int) > 5 := by omega
    obtain ⟨c, hc⟩ : ∃ c, n[n.length - 6]? = some c := ⟨n[n.length - 6]'(by omega), List.getElem?_eq_getElem _⟩
    have a3 : ∀ s, (Wen lw E).call "_[_]" [.str n, (Wen lw E).int (-6)] s = (.ok (.str [c]), s) := fun s => by
      show (itemV (.str n) (-6) : M S V V) s = _
      unfold itemV; dsimp only
      rw [if_neg (by decide), if_pos (by omega), show ((n.length : Int) + -6).toNat = n.length - 6 by omega, hc]; rfl
    have a4 : ∀ s, (Wen lw E).test "_ == _" [.str [c], (Wen lw E).s "_"] s = (.ok ([c] == [95]), s) := fun _ => rfl
    simp only [h', decide_true, if_true, bind_run, a3, a4, h, hc, Bool.true_and]
    by_cases h2 : c = 95
    · subst h2
      have a5 : ∀ s, (Wen lw E).call "_[_:]" [.str n, (Wen lw E).int (-5)] s = (.ok (.str (n.drop (n.length - 5))), s) := fun s => by
        show (Except.ok (V.str (n.drop (bound n.length (-5)))), s) = _
        unfold bound; rw [if_neg (by decide), show ((n.length : Int) + -5).toNat = n.length - 5 by omega]
      have a6 : ∀ t s, (Wen lw E).call "_.lower()" [.str t] s = (.ok (.str (lw t)), s) := fun _ _ => rfl
      have a7 : ∀ t s, (Wen lw E).test "_ == _" [.str t, (Wen lw E).s "proxy"] s = (.ok (t == cs "proxy"), s) := fun _ _ => rfl
      simp only [beq_self_eq_true, if_true, bind_run, a5, a6, a7, pure_run, Bool.true_and]
      by_cases h3 : (lw (n.drop (n.length - 5)) == cs "proxy") = true
      · have a8 : ∀ s, (Wen lw E).call "_[_]" [(Wen lw E).glob "os.environ", .str n] s = (.ok (.str v), s) := fun s => by
          show (match look E n with | some v => pure (.str v) | none => raise (.exc "KeyError" [.str n]) : M S V V) s = _
          rw [hl]; rfl
        have a9 : ∀ s, (Wen lw E).call "_[:_]" [.str n, (Wen lw E).int (-6)] s = (.ok (.str (n.take (n.length - 6))), s) := fun s => by
          show (Except.ok (V.str (n.take (bound n.length (-6)))), s) = _
          unfold bound; rw [if_neg (by decide), show ((n.length : Int) + -6).toNat = n.length - 6 by omega]
        have a10 : ∀ x s, do_ (Wen lw E) "_.append(_)" [.name "environment", x] s = (.ok (), { s with l := s.l ++ [x] }) := fun _ _ => rfl
        have a11 : ∀ t s, (Wen lw E).truth (.str t) s = (.ok (!t.isEmpty), s) := fun _ _ => rfl
        have a12 : ∀ k v s, do_ (Wen lw E) "_[_] = _" [.name "proxies", .str k, .str v] s = (.ok (), { s with d := setK s.d k v }) := fun _ _ _ => rfl
        simp only [h3, if_true, bind_run, a8, a9, a6, a10, a11, true_and]
        cases v with
        | nil => exact ⟨_, rfl⟩
        | cons x v => exact ⟨_, rfl⟩
      · simp only [h3, if_false, pure_run, false_and, Bool.false_eq_true]; exact ⟨_, rfl⟩
    · have : ([c] == [95]) = false := by simpa using h2
      have h4 : (some c == some 95) = false := by simpa using h2
      simp only [this, h4, Bool.false_and, Bool.false_eq_true, if_false, pure_run, false_and]; exact ⟨_, rfl⟩
  · have h' : ¬(n.length : Int) > 5 := by omega
    simp only [h', h, decide_false, Bool.false_and, Bool.false_eq_true, if_false, pure_run, false_and]; exact ⟨_, rfl⟩
theorem step2 (p : T × T) (h6 : 6 ≤ p.1.length) (st : V × V × V) (d : Dic) (l r : List V) :
    ∃ st', b2 (Wen lw E) (.name "proxies") st (ent lw p) ⟨d, l, r⟩ = (.ok (.inl st'), ⟨st2 lw d p, l, r⟩) := by
  obtain ⟨n, v⟩ := p
  unfold b2 joined st2 isL
  have a1 : ∀ s, unp (Wen lw E) 3 (ent lw (n, v)) s = (.ok [.str n, .str v, .str (key lw n)], s) := fun _ => rfl
  have a2 : ∀ s, (Wen lw E).call "_[_:]" [.str n, (Wen lw E).int (-6)] s = (.ok (.str (n.drop (n.length - 6))), s) := fun s => by
    show (Except.ok (V.str (n.drop (bound n.length (-6)))), s) = _
    unfold bound; rw [if_neg (by decide), show ((n.length : Int) + -6).toNat = n.length - 6 by dsimp only at h6; omega]
  have a3 : ∀ t s, (Wen lw E).test "_ == _" [.str t, (Wen lw E).s "_proxy"] s = (.ok (t == cs "_proxy"), s) := fun _ _ => rfl
  have a11 : ∀ t s, (Wen lw E).truth (.str t) s = (.ok (!t.isEmpty), s) := fun _ _ => rfl
  rw [bind_run, a1]; dsimp only
  rw [show ([V.str n, .str v, .str (key lw n)] : List V).getD 0 (Wen lw E).none = .str n from rfl, show ([V.str n, .str v, .str (key lw n)] : List V).getD 1 (Wen lw E).none = .str v from rfl, show ([V.str n, .str v, .str (key lw n)] : List V).getD 2 (Wen lw E).none = .str (key lw n) from rfl]
  simp only [bind_run, a2, a3]
  by_cases h : (n.drop (n.length - 6) == cs "_proxy") = true
  · simp only [h, if_true, bind_run, a11]
    cases v with
    | nil => exact ⟨_, rfl⟩
    | cons x v => exact ⟨_, rfl⟩
  · simp only [h, if_false, pure_run, Bool.false_eq_true]; exact ⟨_, rfl⟩

theorem look_of (hn : (E.map Prod.fst).Nodup) (p : T × T) (h : p ∈ E) : look E p.1 = some p.2 := by
  induction E with
  | nil => cases h
  | cons q E ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    unfold look; rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : (q.1 == p.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; intro e; exact hn.1 (e ▸ List.mem_map_of_mem h)
      rw [this]; exact ih hn.2 h
theorem env_is (hn : (E.map Prod.fst).Nodup) : envF lw E = .ok (res lw E) := by
  let W := Wen lw E
  let left1 : List V → Dic × List V → S := fun xs g => ⟨g.1, g.2, xs⟩
  let f1 : Dic × List V → T × T → Dic × List V := fun g p => (st1 lw g.1 p, if scr lw p.1 = true then g.2 ++ [ent lw p] else g.2)
  have hf1 : ∀ (F : Dic) (g : Dic × List V), F.foldl f1 g = (F.foldl (st1 lw) g.1, g.2 ++ (F.filter fun p => scr lw p.1).map (ent lw)) := by
    intro F; induction F with
    | nil => intro g; simp
    | cons p F ih =>
      intro g; rw [List.foldl_cons, ih, List.foldl_cons, List.filter_cons]
      by_cases h : scr lw p.1 = true <;> simp [f1, h]
  have L1 : ∃ st, overE W (E.length + 1) (.name "os.environ") (.none, .none, .none) (b1 W (.name "proxies") (.name "environment")) id ⟨[], [], []⟩ = (.ok st, left1 [] (E.foldl f1 ([], []))) := by
    have := for_rel (γ := V × V × V) W (.name "os.environ") (.name "iterator") ⟨[], [], []⟩ left1 (E.map fun p => .str p.1) ([], []) rfl (fun _ _ _ => rfl) (fun _ => rfl) (b1 W (.name "proxies") (.name "environment")) id
      (fun xs _ g => ∃ F : Dic, xs = F.map (fun p => .str p.1) ∧ (∀ p ∈ F, p ∈ E) ∧ F.foldl f1 g = E.foldl f1 ([], []))
      (fun r s => (∃ st, r = .ok st) ∧ s = left1 [] (E.foldl f1 ([], [])))
      (fun b g x r ⟨F, h1, h2, h3⟩ => by
        cases F with
        | nil => cases h1
        | cons p F =>
          injection h1 with h1 h4; subst h1; subst h4
          obtain ⟨st', h5⟩ := step1 lw E p.1 p.2 (look_of E hn p (h2 p (by simp))) b g.1 g.2 (F.map fun p => .str p.1)
          rw [show b1 W (.name "proxies") (.name "environment") b (.str p.1) (left1 _ g) = _ from h5]
          exact ⟨f1 g p, rfl, F, rfl, fun q hq => h2 q (by simp [hq]), h3⟩)
      (fun b g ⟨F, h1, _, h3⟩ => ⟨⟨_, rfl⟩, by cases F with | nil => exact congrArg (left1 []) h3 | cons _ _ => cases h1⟩)
      (E.length + 1) (by simp) (.none, .none, .none) ⟨E, rfl, fun _ h => h, rfl⟩
    obtain ⟨⟨st, h1⟩, h2⟩ := this
    exact ⟨st, Prod.ext h1 h2⟩
  obtain ⟨s1, L1⟩ := L1
  rw [hf1] at L1
  let Q := E.filter fun p => scr lw p.1
  have h6 : ∀ p ∈ Q, 6 ≤ p.1.length := fun p hp => by
    have := (List.mem_filter.1 hp).2; unfold scr at this; simp at this; exact this.1.1
  have L2 : ∀ (d : Dic) (b : V × V × V), ∃ st, overE W (E.length + 1) (.name "environment") b (b2 W (.name "proxies")) id ⟨d, Q.map (ent lw), []⟩ = (.ok st, ⟨Q.foldl (st2 lw) d, Q.map (ent lw), []⟩) := by
    intro d b
    have := for_rel (γ := V × V × V) W (.name "environment") (.name "iterator") ⟨d, Q.map (ent lw), []⟩ (fun xs (g : Dic) => ⟨g, Q.map (ent lw), xs⟩) (Q.map (ent lw)) d rfl (fun _ _ _ => rfl) (fun _ => rfl) (b2 W (.name "proxies")) id
      (fun xs _ g => ∃ F : Dic, xs = F.map (ent lw) ∧ (∀ p ∈ F, p ∈ Q) ∧ F.foldl (st2 lw) g = Q.foldl (st2 lw) d)
      (fun r s => (∃ st, r = .ok st) ∧ s = ⟨Q.foldl (st2 lw) d, Q.map (ent lw), []⟩)
      (fun b g x r ⟨F, h1, h2, h3⟩ => by
        cases F with
        | nil => cases h1
        | cons p F =>
          injection h1 with h1 h4; subst h1; subst h4
          obtain ⟨st', h5⟩ := step2 lw E p (h6 p (h2 p (by simp))) b g (Q.map (ent lw)) (F.map (ent lw))
          rw [show b2 W (.name "proxies") b (ent lw p) _ = _ from h5]
          exact ⟨st2 lw g p, rfl, F, rfl, fun q hq => h2 q (by simp [hq]), h3⟩)
      (fun b g ⟨F, h1, _, h3⟩ => ⟨⟨_, rfl⟩, by cases F with | nil => rw [← h3]; rfl | cons _ _ => cases h1⟩)
      (E.length + 1) (by rw [List.length_map]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)) b ⟨Q, rfl, fun _ h => h, rfl⟩
    obtain ⟨⟨st, h1⟩, h2⟩ := this
    exact ⟨st, Prod.ext h1 h2⟩
  unfold envF
  rw [px'_is]
  have : ∃ v, px' W (E.length + 1) ⟨[], [], []⟩ = (.ok v, ⟨res lw E, Q.map (ent lw), []⟩) := by
    unfold px' joined
    have a1 : ∀ s, W.call "{}" [] s = (.ok (.name "proxies"), s) := fun _ => rfl
    have a2 : ∀ s, W.call "[]" [] s = (.ok (.name "environment"), s) := fun _ => rfl
    have a3 : ∀ s, W.test "_ in _" [W.s "REQUEST_METHOD", W.glob "os.environ"] s = (.ok (E.any (·.1 == cs "REQUEST_METHOD")), s) := fun _ => rfl
    have a4 : ∀ s, do_ W "_.pop(_, _)" [.name "proxies", W.s "http", W.none] s = (.ok (), { s with d := pop s.d (cs "http") }) := fun _ => rfl
    rw [bind_run, a1]; dsimp only
    rw [bind_run, a2]; dsimp only
    rw [bind_run, show overE W (E.length + 1) (W.glob "os.environ") (W.none, W.none, W.none) (b1 W (.name "proxies") (.name "environment")) id _ = _ from L1]; dsimp only
    rw [bind_run, bind_run, a3]; dsimp only
    have key : (if E.any (·.1 == cs "REQUEST_METHOD") = true then (do do_ W "_.pop(_, _)" [.name "proxies", W.s "http", W.none]; return ()) else return () : M S V Unit) (left1 [] (E.foldl (st1 lw) [], ([] : List V) ++ Q.map (ent lw))) = (.ok (), ⟨mid E (E.foldl (st1 lw) []), Q.map (ent lw), []⟩) := by
      unfold mid; split
      · rw [bind_run, a4]; rfl
      · rfl
    rw [key]; dsimp only
    obtain ⟨st, h⟩ := L2 (mid E (E.foldl (st1 lw) [])) (s1.1, s1.2.1, s1.2.2)
    rw [bind_run, h]; exact ⟨_, rfl⟩
  obtain ⟨v, h⟩ := this
  rw [h]; rfl
end

/-! ### The law -/
/-- The name is `<prefix>_proxy`, these letters in lower case, and the prefix in lower case is `k`. -/
def Low (lw : T → T) (k n : T) : Prop := ∃ p, n = p ++ cs "_proxy" ∧ lw p = k
/-- The same with `proxy` in any case -/
def AnyC (lw : T → T) (k n : T) : Prop := ∃ p q, n = p ++ 95 :: q ∧ q.length = 5 ∧ lw q = cs "proxy" ∧ lw p = k
/-- `v` is the value of the last variable with `P`. -/
def Last (E : Dic) (P : T × T → Prop) (v : T) : Prop := ∃ pre n post, E = pre ++ (n, v) :: post ∧ P (n, v) ∧ ∀ q ∈ post, ¬P q
def EnvLaw (f : (T → T) → Dic → Except V Dic) : Prop := ∀ lw E, lw (cs "proxy") = cs "proxy" → (E.map Prod.fst).Nodup → ∃ d, f lw E = .ok d ∧ (d.map Prod.fst).Nodup ∧
  ∀ k v, (k, v) ∈ d ↔ v ≠ [] ∧ (Last E (fun q => Low lw k q.1) v ∨
    (∀ q ∈ E, ¬Low lw k q.1) ∧ (k = cs "http" → ∀ q ∈ E, q.1 ≠ cs "REQUEST_METHOD") ∧ Last E (fun q => AnyC lw k q.1 ∧ q.2 ≠ []) v)

theorem mem_look (d : Dic) (hd : (d.map Prod.fst).Nodup) (k v : T) : (k, v) ∈ d ↔ look d k = some v := by
  refine ⟨fun h => look_of d hd (k, v) h, fun h => ?_⟩
  unfold look at h
  cases h1 : d.find? (·.1 == k) with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; injection h with h
    have h2 := List.find?_some h1; have h3 := List.mem_of_find?_eq_some h1
    simp at h2; rw [← h, ← h2]; exact h3
theorem look_pop (d : Dic) (k k' : T) : look (pop d k) k' = if k = k' then none else look d k' := by
  unfold look pop
  rw [List.find?_filter]
  split
  · rename_i h; subst h
    rw [List.find?_eq_none.2 (by simp)]; rfl
  · rename_i h; congr 2; funext p
    by_cases e : p.1 = k' <;> simp [e, Ne.symm h]
theorem look_set (d : Dic) (k v k' : T) : look (setK d k v) k' = if k = k' then some v else look d k' := by
  unfold look setK
  split
  · rename_i h
    induction d with
    | nil => cases h
    | cons p d ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases e : p.1 = k
      · subst e
        by_cases e2 : p.1 = k'
        · simp [e2]
        · have e3 : (p.1 == k') = false := by simpa using e2
          simp only [beq_self_eq_true, if_true, e3, e2, if_false]
          clear ih h
          induction d with
          | nil => rfl
          | cons q d ih =>
            rw [List.map_cons, List.find?_cons, List.find?_cons]
            by_cases e4 : q.1 = p.1
            · simp only [e4, beq_self_eq_true, if_true, e3]; exact ih
            · have e5 : (q.1 == p.1) = false := by simpa using e4
              simp only [e5, Bool.false_eq_true, if_false]
              cases q.1 == k'
              · exact ih
              · rfl
      · have e1 : (p.1 == k) = false := by simpa using e
        rw [List.any_cons, e1, Bool.false_or] at h
        simp only [e1, Bool.false_eq_true, if_false]
        by_cases e2 : p.1 = k'
        · simp [e2, show k ≠ k' from fun h => e (e2.trans h.symm)]
        · have e3 : (p.1 == k') = false := by simpa using e2
          simp only [e3]; exact ih h
  · rename_i h
    rw [List.find?_append]
    by_cases e : k = k'
    · subst e
      rw [List.find?_eq_none.2 (fun p hp hk => h (List.any_eq_true.2 ⟨p, hp, hk⟩))]; simp
    · have : (k == k') = false := by simpa using e
      simp [List.find?_cons, this, e]
theorem keys_set (d : Dic) (k v : T) (hd : (d.map Prod.fst).Nodup) : ((setK d k v).map Prod.fst).Nodup := by
  unfold setK
  split
  · rw [List.map_map, show (Prod.fst ∘ fun p : T × T => if p.1 == k then (k, v) else p) = Prod.fst from funext fun p => by
      by_cases e : p.1 = k <;> simp [e]]; exact hd
  · rename_i h
    rw [List.map_append, List.nodup_append]
    refine ⟨hd, by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    simp at hb
    exact h (List.any_eq_true.2 ⟨p, hp, by simp [e, hb]⟩)
theorem keys_pop (d : Dic) (k : T) (hd : (d.map Prod.fst).Nodup) : ((pop d k).map Prod.fst).Nodup := (List.filter_sublist.map _).nodup hd

theorem snocI {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := fun l => by
    induction l with
    | nil => exact h0
    | cons x l ih => rw [List.reverse_cons]; exact h1 _ _ ih
  rw [← List.reverse_reverse l]; exact this _
/-- One variable: `act` says the scheme that it decides, if any; an empty value takes it out. -/
def stA (act : T × T → Option T) (d : Dic) (p : T × T) : Dic := match act p with | none => d | some k => if p.2 = [] then pop d k else setK d k p.2
def lastA (act : T × T → Option T) (k : T) (E : Dic) : Option T := (E.filter fun p => act p == some k).getLast?.map (·.2)
theorem lastA_snoc (act : T × T → Option T) (k : T) (E : Dic) (p : T × T) : lastA act k (E ++ [p]) = if act p = some k then some p.2 else lastA act k E := by
  unfold lastA; rw [List.filter_append]
  by_cases h : act p = some k
  · rw [if_pos h, List.filter_cons, if_pos (by simp [h])]; simp
  · rw [if_neg h, List.filter_cons, if_neg (by simpa using h)]; simp
theorem fold_look (act : T × T → Option T) (d : Dic) (k : T) (E : Dic) : look (E.foldl (stA act) d) k = match lastA act k E with | none => look d k | some v => if v = [] then none else some v := by
  induction E using snocI with
  | h0 => rfl
  | h1 E p ih =>
    rw [List.foldl_append, lastA_snoc]
    show look (stA act (E.foldl (stA act) d) p) k = _
    generalize E.foldl (stA act) d = D at ih
    unfold stA
    cases h : act p with
    | none => rw [if_neg (by simp)]; exact ih
    | some k0 =>
      dsimp only
      by_cases e : k0 = k
      · subst e; rw [if_pos rfl]
        by_cases h1 : p.2 = []
        · rw [if_pos h1, look_pop, if_pos rfl]; simp [h1]
        · rw [if_neg h1, look_set, if_pos rfl]; simp [h1]
      · rw [if_neg (fun h => e (Option.some.inj h)), ← ih]
        by_cases h1 : p.2 = []
        · rw [if_pos h1, look_pop, if_neg e]
        · rw [if_neg h1, look_set, if_neg e]
theorem fold_keys (act : T × T → Option T) (E : Dic) : ∀ d : Dic, (d.map Prod.fst).Nodup → ((E.foldl (stA act) d).map Prod.fst).Nodup := by
  induction E with
  | nil => intro d h; exact h
  | cons p E ih =>
    intro d h; refine ih _ ?_
    unfold stA; split
    · exact h
    · split
      · exact keys_pop _ _ h
      · exact keys_set _ _ _ h
theorem last_iff (act : T × T → Option T) (k : T) (P : T × T → Prop) (hP : ∀ p, act p = some k ↔ P p) (E : Dic) (v : T) : lastA act k E = some v ↔ Last E P v := by
  constructor
  · induction E using snocI with
    | h0 => intro h; cases h
    | h1 E p ih =>
      intro h; rw [lastA_snoc] at h
      split at h
      · rename_i h1; injection h with h; subst h; exact ⟨E, p.1, [], rfl, (hP p).1 h1, by simp⟩
      · rename_i h1
        obtain ⟨pre, n, post, rfl, h2, h3⟩ := ih h
        refine ⟨pre, n, post ++ [p], by simp, h2, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact h3 q hq
        · rw [List.mem_singleton.1 hq, ← hP]; exact h1
  · rintro ⟨pre, n, post, rfl, h2, h3⟩
    have hf : post.filter (fun p => act p == some k) = [] := List.filter_eq_nil_iff.2 fun q hq => by simpa [hP] using h3 q hq
    unfold lastA
    rw [List.filter_append, List.filter_cons, if_pos (by simpa using (hP _).2 h2), hf]; simp
theorem none_iff (act : T × T → Option T) (k : T) (P : T × T → Prop) (hP : ∀ p, act p = some k ↔ P p) (E : Dic) : lastA act k E = none ↔ ∀ q ∈ E, ¬P q := by
  unfold lastA; rw [Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  exact forall_congr' fun q => forall_congr' fun _ => by rw [← hP]; simp
def act1 (lw : T → T) (p : T × T) : Option T := if scr lw p.1 = true ∧ p.2 ≠ [] then some (key lw p.1) else none
def act2 (lw : T → T) (p : T × T) : Option T := if scr lw p.1 = true ∧ isL p.1 = true then some (key lw p.1) else none
theorem scr_iff (lw : T → T) (n k : T) : (scr lw n = true ∧ key lw n = k) ↔ AnyC lw k n := by
  unfold scr key AnyC
  constructor
  · rintro ⟨h, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := h
    refine ⟨n.take (n.length - 6), n.drop (n.length - 5), ?_, by simp; omega, h5, h2⟩
    have h6 : n.length - 6 < n.length := by omega
    conv => lhs; rw [← List.take_append_drop (n.length - 6) n]
    rw [List.drop_eq_getElem_cons h6, show n.length - 6 + 1 = n.length - 5 by omega]
    rw [List.getElem?_eq_getElem h6] at h4; injection h4 with h4; rw [h4]
  · rintro ⟨p, q, rfl, h1, h2, h3⟩
    have e : (p ++ 95 :: q).length = p.length + 6 := by simp [h1]
    rw [e, show p.length + 6 - 6 = p.length by omega, show p.length + 6 - 5 = p.length + 1 by omega]
    refine ⟨?_, by simpa using h3⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by omega, by simp⟩, by rw [← h2]; congr 1; rw [← List.drop_drop]; simp⟩
theorem low_iff (lw : T → T) (hl : lw (cs "proxy") = cs "proxy") (n k : T) : (scr lw n = true ∧ isL n = true ∧ key lw n = k) ↔ Low lw k n := by
  have hc : cs "_proxy" = 95 :: cs "proxy" := by decide +kernel
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, q, rfl, h4, _, h6⟩ := (scr_iff lw n k).1 ⟨h1, h3⟩
    unfold isL at h2
    rw [show (p ++ 95 :: q).length - 6 = p.length by simp [h4], List.drop_left, beq_iff_eq] at h2
    exact ⟨p, by rw [h2], h6⟩
  · rintro ⟨p, rfl, h⟩
    have h5 : (cs "proxy").length = 5 := by decide +kernel
    have := (scr_iff lw (p ++ cs "_proxy") k).2 ⟨p, cs "proxy", by rw [hc], h5, hl, h⟩
    refine ⟨this.1, ?_, this.2⟩
    unfold isL
    rw [show (p ++ cs "_proxy").length - 6 = p.length by rw [List.length_append, hc, List.length_cons, h5]; omega, List.drop_left]; simp
theorem act1_iff (lw : T → T) (k : T) (p : T × T) : act1 lw p = some k ↔ AnyC lw k p.1 ∧ p.2 ≠ [] := by
  rw [← scr_iff]; unfold act1; split <;> simp_all
theorem act2_iff (lw : T → T) (hl : lw (cs "proxy") = cs "proxy") (k : T) (p : T × T) : act2 lw p = some k ↔ Low lw k p.1 := by
  rw [← low_iff lw hl]; unfold act2; split
  · rename_i h; simp [h]
  · rename_i h; simp only [reduceCtorEq, false_iff]; exact fun h1 => h ⟨h1.1, h1.2.1⟩
theorem st1_is (lw : T → T) : st1 lw = stA (act1 lw) := by
  funext d p; unfold st1 stA act1
  split
  · rename_i h; simp [h.2]
  · rfl
theorem st2_is (lw : T → T) (E d : Dic) : (E.filter fun p => scr lw p.1).foldl (st2 lw) d = E.foldl (stA (act2 lw)) d := by
  rw [List.foldl_filter]
  congr 1; funext d p; unfold st2 stA act2
  by_cases h : scr lw p.1 = true <;> by_cases h2 : isL p.1 = true <;> simp [h, h2]
theorem envLaw_proven : EnvLaw envF := by
  intro lw E hl hn
  refine ⟨_, env_is lw E hn, ?_⟩
  unfold res; rw [st2_is, st1_is]
  have k1 : ((mid E (E.foldl (stA (act1 lw)) [])).map Prod.fst).Nodup := by
    unfold mid; split
    · exact keys_pop _ _ (fold_keys _ _ _ (by simp))
    · exact fold_keys _ _ _ (by simp)
  have k2 := fold_keys (act2 lw) E _ k1
  refine ⟨k2, fun k v => ?_⟩
  rw [mem_look _ k2, fold_look]
  have i2 := last_iff (act2 lw) k _ (act2_iff lw hl k) E
  have n2 := none_iff (act2 lw) k _ (act2_iff lw hl k) E
  have i1 := last_iff (act1 lw) k _ (act1_iff lw k) E
  have hr : (E.any (·.1 == cs "REQUEST_METHOD") = true) ↔ ¬∀ q ∈ E, q.1 ≠ cs "REQUEST_METHOD" := by simp
  cases h : lastA (act2 lw) k E with
  | some w =>
    have h3 : ¬∀ q ∈ E, ¬Low lw k q.1 := fun h4 => by rw [n2.2 h4] at h; cases h
    rw [← i2 v, h]
    dsimp only
    constructor
    · intro h1; split at h1
      · cases h1
      · rename_i h2; injection h1 with h1; subst h1; exact ⟨h2, .inl rfl⟩
    · rintro ⟨h1, h2 | h2⟩
      · injection h2 with h2; subst h2; rw [if_neg h1]
      · exact absurd h2.1 h3
  | none =>
    have h3 := n2.1 h
    dsimp only
    rw [← i2 v, h, ← i1 v]
    have hm : look (mid E (E.foldl (stA (act1 lw)) [])) k = if k = cs "http" ∧ (E.any (·.1 == cs "REQUEST_METHOD") = true) then none else look (E.foldl (stA (act1 lw)) []) k := by
      unfold mid; split
      · rename_i h4; rw [look_pop]; by_cases e : cs "http" = k
        · rw [if_pos e, if_pos ⟨e.symm, h4⟩]
        · rw [if_neg e, if_neg fun h => e h.1.symm]
      · rename_i h4; rw [if_neg fun h => h4 h.2]
    rw [hm, fold_look]
    constructor
    · intro h1; split at h1
      · cases h1
      · rename_i h4
        cases h5 : lastA (act1 lw) k E with
        | none => rw [h5] at h1; cases h1
        | some w =>
          rw [h5] at h1; dsimp only at h1; split at h1
          · cases h1
          · rename_i h6; injection h1 with h1; subst h1
            exact ⟨h6, .inr ⟨h3, fun e => Classical.byContradiction fun h7 => h4 ⟨e, hr.2 h7⟩, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨_, h2, h4⟩⟩
      · cases h2
      · rw [if_neg fun h => hr.1 h.2 (h2 h.1), h4]; dsimp only; rw [if_neg h1]

/-- does not look at REQUEST_METHOD -/
def en_w1 (lw : T → T) (E : Dic) : Except V Dic := envF lw (E.filter fun p => p.1 != cs "REQUEST_METHOD")
/-- an empty lower-case variable is not looked at -/
def en_w2 (lw : T → T) (E : Dic) : Except V Dic := envF lw (E.filter fun p => !p.2.isEmpty)
/-- the last variable wins, whatever its case -/
def en_w3 (lw : T → T) (E : Dic) : Except V Dic := .ok (E.foldl (stA (act1 lw)) [])
/-- takes `http` out also when the variable is in lower case -/
def en_w4 (lw : T → T) (E : Dic) : Except V Dic := (envF lw E).map (mid E)
theorem en_no (f : (T → T) → Dic → Except V Dic) (E : Dic) (h : (E.map Prod.fst).Nodup) (hd : ((f lower E).toOption.getD []).map Prod.snd ≠ ((envF lower E).toOption.getD []).map Prod.snd) (h1 : ((envF lower E).toOption.getD []).length ≤ 1) (h2 : ((f lower E).toOption.getD []).length ≤ 1) : ¬EnvLaw f := by
  intro hf
  have hl : lower (cs "proxy") = cs "proxy" := by decide +kernel
  obtain ⟨d, e1, _, e2⟩ := hf lower E hl h
  obtain ⟨d', e3, _, e4⟩ := envLaw_proven lower E hl h
  rw [e1, e3] at hd; rw [e3] at h1; rw [e1] at h2
  have : ∀ x, x ∈ d ↔ x ∈ d' := fun x => (e2 x.1 x.2).trans (e4 x.1 x.2).symm
  simp only [Except.toOption, Option.getD_some] at hd h1 h2
  apply hd
  match d, d', h1, h2 with
  | [], [], _, _ => rfl
  | [], [b], _, _ => have := (this b).2 (by simp); cases this
  | [a], [], _, _ => have := (this a).1 (by simp); cases this
  | [a], [b], _, _ => rw [List.mem_singleton.1 ((this a).1 (by simp))]
theorem en_w1_no : ¬EnvLaw en_w1 := en_no _ [(cs "HTTP_PROXY", cs "a"), (cs "REQUEST_METHOD", cs "GET")] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem en_w2_no : ¬EnvLaw en_w2 := en_no _ [(cs "FTP_PROXY", cs "a"), (cs "ftp_proxy", [])] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem en_w3_no : ¬EnvLaw en_w3 := en_no _ [(cs "ftp_proxy", cs "a"), (cs "FTP_PROXY", cs "b")] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem en_w4_no : ¬EnvLaw en_w4 := en_no _ [(cs "http_proxy", cs "a"), (cs "REQUEST_METHOD", cs "GET")] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The law of the body itself -/
def EnvReal : Prop := EnvLaw envF
theorem envReal_proven : EnvReal := envLaw_proven
end PyLean.CoreLibs.ValMod.En
