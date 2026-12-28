import PyLean.CoreLibs.ValMod.CkJar

/-! `Cookie.__repr__`, `CookieJar._cookies_for_domain`, `_cookies_for_request`, Lib/http/cookiejar.py:828-840, 1286-1309 -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT)

/-- `getattr(o, name)` -/
def getV (t : T) : List (String × V) → Option V | [] => none | (m, x) :: r => if t = cs m then some x else getV t r
theorem cs_inj {a b : String} : cs a = cs b ↔ a = b := by
  unfold cs
  constructor
  · intro h; exact String.toList_inj.1 ((List.map_inj_right (fun x y h => Char.toNat_inj.1 h)).1 h)
  · rintro rfl; rfl
/-- `rp v` is `repr(v)`. -/
def crT (rp : V → T) (m : String) (a : List V) : Option (M Js V V) := match m, a with
  | "[]", [] => some fun s => (.ok (.name "args"), { s with out := [] })
  | "iter(_)", [.tup l] => some fun s => (.ok (.name "it"), { s with todo := l })
  | "getattr(_, _)", [.obj _ l, .str t] => (getV t l).map pure
  | "repr(_)", [v] => some (pure (.str (rp v)))
  | "'%s=%s' % (_, _)", [.str a, .str b] => some (pure (.str (a ++ 61 :: b)))
  | "'rest=%s' % _", [.str b] => some (pure (.str (cs "rest=" ++ b)))
  | "'rfc2109=%s' % _", [.str b] => some (pure (.str (cs "rfc2109=" ++ b)))
  | "_.append(_)", [.name "args", .str t] => some fun s => (.ok .none, { s with out := s.out ++ [t] })
  | "', '.join(_)", [.name "args"] => some fun s => (.ok (.str (joinT (cs ", ") s.out)), s)
  | "'%s(%s)' % (_, _)", [.str a, .str b] => some (pure (.str (a ++ 40 :: b ++ [41])))
  | _, _ => none
def Wcr (rp : V → T) : World Js V := { vW (crT rp) cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
/-- The arguments of `Cookie`, in the order of its `__init__`, with the values that make the cookie again -/
def Kook.args (k : Kook) : List (String × V) := [("version", k.version), ("name", k.name), ("value", k.value), ("port", k.port), ("port_specified", k.portSpec), ("domain", k.domain), ("domain_specified", k.domainSpec), ("domain_initial_dot", k.domainDot),
  ("path", k.path), ("path_specified", k.pathSpec), ("secure", k.secure), ("expires", k.expires), ("discard", k.discard), ("comment", k.comment), ("comment_url", k.commentUrl)]
/-- A call of the class with each argument by its name -/
def Kook.text (rp : V → T) (k : Kook) : T := k.cls ++ 40 :: joinT (cs ", ") ((k.args ++ [("rest", k.rest), ("rfc2109", k.rfc)]).map fun p => cs p.1 ++ 61 :: rp p.2) ++ [41]
theorem kookRepr_v (rp : V → T) (n : Nat) (hn : 15 < n) (k : Kook) (s : Js) : ∃ s', cookieRepr (Wcr rp) n k.v s = (.ok (.str (k.text rp)), s') := by
  have a1 : ∀ s, (Wcr rp).call "[]" [] s = (.ok (.name "args"), { s with out := [] }) := fun _ => rfl
  have a2 : ∀ v s, (Wcr rp).call "repr(_)" [v] s = (.ok (.str (rp v)), s) := fun _ _ => rfl
  have a4 : ∀ t s, (Wcr rp).call "_.append(_)" [.name "args", .str t] s = (.ok .none, { s with out := s.out ++ [t] }) := fun _ _ => rfl
  have a5 : ∀ a b s, (Wcr rp).call "'%s=%s' % (_, _)" [.str a, .str b] s = (.ok (.str (a ++ 61 :: b)), s) := fun _ _ _ => rfl
  have a6 : ∀ s, (Wcr rp).attr "_rest" k.v s = (.ok k.rest, s) := fun _ => rfl
  have a7 : ∀ s, (Wcr rp).attr "rfc2109" k.v s = (.ok k.rfc, s) := fun _ => rfl
  have a8 : ∀ s, (Wcr rp).attr "__class__" k.v s = (.ok (typeV k.cls), s) := fun _ => rfl
  have a9 : ∀ s, (Wcr rp).attr "__name__" (typeV k.cls) s = (.ok (.str k.cls), s) := fun _ => rfl
  have b1 : ∀ b s, (Wcr rp).call "'rest=%s' % _" [.str b] s = (.ok (.str (cs "rest=" ++ b)), s) := fun _ _ => rfl
  have b2 : ∀ b s, (Wcr rp).call "'rfc2109=%s' % _" [.str b] s = (.ok (.str (cs "rfc2109=" ++ b)), s) := fun _ _ => rfl
  have b3 : ∀ s, (Wcr rp).call "', '.join(_)" [.name "args"] s = (.ok (.str (joinT (cs ", ") s.out)), s) := fun _ => rfl
  have b4 : ∀ a b s, (Wcr rp).call "'%s(%s)' % (_, _)" [.str a, .str b] s = (.ok (.str (a ++ 40 :: b ++ [41])), s) := fun _ _ _ => rfl
  have b5 : ∀ p ∈ k.args, ∀ s, (Wcr rp).call "getattr(_, _)" [k.v, .str (cs p.1)] s = (.ok p.2, s) := by
    intro p hp s
    simp only [Kook.args, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (show ((getV _ [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]).map pure).getD unmodelled s = _; simp only [getV, cs_inj, String.reduceEq, ite_true, ite_false]; rfl)
  unfold cookieRepr
  simp only [bind_run, a1, joined]
  generalize hR : overE (Wcr rp) n _ _ _ _ _ = R
  have key : R.1 = .ok () ∧ R.2.out = k.args.map fun p => cs p.1 ++ 61 :: rp p.2 := by
    rw [← hR]
    refine for_rel (G := List T) (Wcr rp) (.tup (k.args.map fun p => .str (cs p.1))) (.name "it") { s with out := [] } (fun l g => ⟨l, g⟩) (k.args.map fun p => .str (cs p.1)) [] rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l _ g => ∃ ys zs, l = ys.map (fun p => .str (cs p.1)) ∧ g = zs.map (fun p => cs p.1 ++ 61 :: rp p.2) ∧ zs ++ ys = k.args) (fun r s => r = .ok () ∧ s.out = k.args.map fun p => cs p.1 ++ 61 :: rp p.2) ?_ ?_ n hn () ⟨k.args, [], rfl, rfl, rfl⟩
    · rintro _ g x r ⟨ys, zs, h1, rfl, h3⟩
      cases ys with
      | nil => cases h1
      | cons y ys =>
        injection h1 with h1 h2; subst h1 h2
        simp only [bind_run, b5 y (by rw [← h3]; simp), a2, a5, a4, do_, pure_run]
        exact ⟨_, rfl, ys, zs ++ [y], rfl, by simp, by simp [← h3]⟩
    · rintro _ g ⟨ys, zs, h1, rfl, h3⟩
      cases ys with
      | cons _ _ => cases h1
      | nil => exact ⟨rfl, by rw [← h3]; simp⟩
  rcases R with ⟨r, s'⟩
  obtain ⟨h1, h2⟩ := key
  dsimp only at h1; subst h1
  simp only [bind_run, a2, a4, a6, a7, a8, a9, b1, b2, b3, b4, do_, pure_run, h2]
  refine ⟨_, congrArg (fun x => (Except.ok (V.str (k.cls ++ 40 :: joinT (cs ", ") x ++ [41])), _)) ?_⟩
  rw [h2]; simp [show cs "rest=" = cs "rest" ++ [61] from rfl, show cs "rfc2109=" = cs "rfc2109" ++ [61] from rfl]

/-! ### The cookies for a request -/

/-- What a policy says of a domain, a path and a cookie, for one request -/
structure Verdict where
  domain : T → Bool
  path : T → Bool
  cookie : V → Bool
structure Jd where
  paths : List V
  names : List V
  made : Bool
  out : List V
def itemD (t : T) : List (V × V) → Option V | [] => none | (k, v) :: r => if (match k with | .str u => decide (u = t) | _ => false) = true then some v else itemD t r
def jdT (p : Verdict) (m : String) (a : List V) : Option (M Jd V V) := match m, a with
  | "[]", [] => some fun s => if s.made = true then (.ok (.lst []), s) else (.ok (.name "cookies"), { s with made := true, out := [] })
  | "_.domain_return_ok(_, _)", [.name "policy", .str t, .name "request"] => some (pure (.bool (p.domain t)))
  | "_.path_return_ok(_, _)", [.name "policy", .str t, .name "request"] => some (pure (.bool (p.path t)))
  | "_.return_ok(_, _)", [.name "policy", v, .name "request"] => some (pure (.bool (p.cookie v)))
  | "_debug(_, _)", [_, _] => some (pure .none)
  | "_debug(_)", [_] => some (pure .none)
  | "_[_]", [.dct l, .str t] => some (match itemD t l with | some v => pure v | none => raise (.exc "KeyError" [.str t]))
  | "_.keys()", [.dct l] => some (pure (.clo "keys" [.lst (l.map Prod.fst)]))
  | "_.values()", [.dct l] => some (pure (.clo "values" [.lst (l.map Prod.snd)]))
  | "iter(_)", [.clo "keys" [.lst l]] => some fun s => (.ok (.name "paths"), { s with paths := l })
  | "iter(_)", [.clo "values" [.lst l]] => some fun s => (.ok (.name "names"), { s with names := l })
  | "_.append(_)", [.name "cookies", v] => some fun s => (.ok .none, { s with out := s.out ++ [v] })
  | "_.extend(_)", [.name "cookies", .lst l] => some fun s => (.ok .none, { s with out := s.out ++ l })
  | _, _ => none
def Wjd (T' : String → List V → Option (M Jd V V)) : World Jd V := { vW T' cmps with
  next := fun v s => match v with
    | .name "paths" => (match s.paths with | x :: r => (.ok (some x), { s with paths := r }) | [] => (.ok none, s))
    | _ => (match s.names with | x :: r => (.ok (some x), { s with names := r }) | [] => (.ok none, s)) }
def jarP (j : Jar) : V := .obj "CookieJar" [("_cookies", j.v), ("_policy", .name "policy")]
/-- The list that a body gives -/
def listOf (r : R Jd) : Except V V := match r with | (.ok (.name "cookies"), s) => .ok (.lst s.out) | (.ok v, _) => .ok v | (.error e, _) => .error e
def forDomain (n : Nat) (p : Verdict) (j : V) (d : V) : Except V V := listOf (jarForDomain (Wjd (jdT p)) n (j, d, .name "request") ⟨[], [], false, []⟩)
/-- `_cookies_for_domain` in it is the body of that method. -/
def reqT (n : Nat) (p : Verdict) (m : String) (a : List V) : Option (M Jd V V) := match m, a with
  | "_._cookies_for_domain(_, _)", [j, d, .name "request"] => some fun s => (forDomain n p j d, s)
  | m, a => jdT p m a
def forRequest (n : Nat) (p : Verdict) (j : V) : Except V V := listOf (jarForRequest (Wjd (reqT n p)) n (j, .name "request") ⟨[], [], false, []⟩)
/-- The keys of a dict are different. -/
def Jar.Ok (j : Jar) : Prop := (j.map Prod.fst).Nodup ∧ ∀ d ∈ j, (d.2.map Prod.fst).Nodup
theorem itemD_none {α : Type} (f : α → V) (t : T) (l : List (T × α)) (h : t ∉ l.map Prod.fst) : itemD t (l.map fun p => (.str p.1, f p.2)) = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (if decide (a.1 = t) = true then _ else _) = _
    rw [ite_eq_right (by simpa using Ne.symm h.1)]; exact ih h.2
theorem itemD_some {α : Type} (f : α → V) (l : List (T × α)) (h : (l.map Prod.fst).Nodup) : ∀ q ∈ l, itemD q.1 (l.map fun p => (.str p.1, f p.2)) = some (f q.2) := by
  induction l with
  | nil => intro q hq; cases hq
  | cons a l ih =>
    intro q hq
    simp only [List.map_cons, List.nodup_cons] at h
    show (if decide (a.1 = q.1) = true then _ else _) = _
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [ite_eq_left (by simp)]
    · rw [ite_eq_right (by simp; intro e; exact h.1 (by rw [e]; exact List.mem_map_of_mem hq))]; exact ih h.2 q hq
theorem forDomain_v (n : Nat) (p : Verdict) (j : Jar) (hj : j.Ok) (d : T × List (T × List (T × Kook))) (hd : d ∈ j) (hn : d.2.length < n ∧ ∀ q ∈ d.2, q.2.length < n) :
    forDomain n p (jarP j) (.str d.1) = .ok (.lst (((d.2.flatMap fun q => q.2.map fun c => (d.1, q.1, c.2)).filter fun x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v).map (·.2.2.v))) := by
  have a1 : ∀ s : Jd, s.made = false → (Wjd (jdT p)).call "[]" [] s = (.ok (.name "cookies"), { s with made := true, out := [] }) := fun s h => by
    show (if s.made = true then _ else _) = _; rw [h]; rfl
  have a2 : ∀ s : Jd, s.made = true → (Wjd (jdT p)).call "[]" [] s = (.ok (.lst []), s) := fun s h => by
    show (if s.made = true then _ else _) = _; rw [h]; rfl
  have a3 : ∀ s, (Wjd (jdT p)).attr "_policy" (jarP j) s = (.ok (.name "policy"), s) := fun _ => rfl
  have a4 : ∀ s, (Wjd (jdT p)).attr "_cookies" (jarP j) s = (.ok j.v, s) := fun _ => rfl
  have a5 : ∀ t s, (Wjd (jdT p)).call "_.domain_return_ok(_, _)" [.name "policy", .str t, .name "request"] s = (.ok (.bool (p.domain t)), s) := fun _ _ => rfl
  have a6 : ∀ t s, (Wjd (jdT p)).call "_.path_return_ok(_, _)" [.name "policy", .str t, .name "request"] s = (.ok (.bool (p.path t)), s) := fun _ _ => rfl
  have a7 : ∀ t s, (Wjd (jdT p)).call "_.return_ok(_, _)" [.name "policy", t, .name "request"] s = (.ok (.bool (p.cookie t)), s) := fun _ _ => rfl
  have a8 : ∀ b s, (Wjd (jdT p)).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have a9 : ∀ x y s, (Wjd (jdT p)).call "_debug(_, _)" [x, y] s = (.ok .none, s) := fun _ _ _ => rfl
  have b1 : ∀ x s, (Wjd (jdT p)).call "_debug(_)" [x] s = (.ok .none, s) := fun _ _ => rfl
  have b2 : ∀ s, (Wjd (jdT p)).call "_[_]" [j.v, .str d.1] s = (.ok (dictV (dictV Kook.v) d.2), s) := fun s => by
    show (match itemD d.1 _ with | some v => _ | none => _ : M Jd V V) s = _; rw [itemD_some _ j hj.1 d hd]; rfl
  have b3 : ∀ q ∈ d.2, ∀ s, (Wjd (jdT p)).call "_[_]" [dictV (dictV Kook.v) d.2, .str q.1] s = (.ok (dictV Kook.v q.2), s) := fun q hq s => by
    show (match itemD q.1 _ with | some v => _ | none => _ : M Jd V V) s = _; rw [itemD_some _ d.2 (hj.2 d hd) q hq]; rfl
  have b4 : ∀ s, (Wjd (jdT p)).call "_.keys()" [dictV (dictV Kook.v) d.2] s = (.ok (.clo "keys" [.lst (d.2.map fun q => .str q.1)]), s) := fun s => by
    show ((Except.ok (V.clo "keys" [.lst (List.map Prod.fst (d.2.map _))]), s) : R Jd) = _; rw [List.map_map]; rfl
  have b5 : ∀ (q : List (T × Kook)) s, (Wjd (jdT p)).call "_.values()" [dictV Kook.v q] s = (.ok (.clo "values" [.lst (q.map fun q => q.2.v)]), s) := fun q s => by
    show ((Except.ok (V.clo "values" [.lst (List.map Prod.snd (q.map _))]), s) : R Jd) = _; rw [List.map_map]; rfl
  have b6 : ∀ v s, (Wjd (jdT p)).call "_.append(_)" [.name "cookies", v] s = (.ok .none, { s with out := s.out ++ [v] }) := fun _ _ => rfl
  unfold forDomain jarForDomain
  simp only [bind_run, a1, a3, a5, a8]
  cases hp : p.domain d.1 with
  | false =>
    simp only [Bool.not_false, ite_true, bind_run, a2, pure_run]
    show Except.ok (V.lst []) = _
    rw [List.filter_eq_nil_iff.2]; · rfl
    intro x hx
    obtain ⟨q, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    simp [hp]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_run, pure_run, a9, a4, b2, b4, do_, joined]
    generalize hR : overE (Wjd (jdT p)) n _ _ _ _ _ = R
    let spec : List (T × List (T × Kook)) → List V := fun l => ((l.flatMap fun q => q.2.map fun c => (d.1, q.1, c.2)).filter fun x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v).map (·.2.2.v)
    have hsp : ∀ q l, spec (q :: l) = (if p.path q.1 = true then (q.2.map fun c => c.2.v).filter p.cookie else []) ++ spec l := by
      intro q l
      show List.map _ (List.filter _ (List.flatMap _ (q :: l))) = _
      rw [List.flatMap_cons, List.filter_append, List.map_append]
      congr 1
      rw [List.filter_map, List.map_map, List.filter_map]
      by_cases h : p.path q.1 = true
      · rw [ite_eq_left h]; simp [Function.comp_def, hp, h]
      · rw [ite_eq_right h]; simp [Function.comp_def, h]
    have key : R.1 = .ok () ∧ R.2.out = spec d.2 := by
      rw [← hR]
      refine for_rel (G := List V × List V) (Wjd (jdT p)) (.clo "keys" [.lst (d.2.map fun q => .str q.1)]) (.name "paths") ⟨[], [], true, []⟩ (fun l g => ⟨l, g.1, true, g.2⟩) (d.2.map fun q => .str q.1) ([], []) rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
        (fun l _ g => ∃ ys, l = ys.map (fun q : T × List (T × Kook) => .str q.1) ∧ (∀ q ∈ ys, q ∈ d.2) ∧ g.2 ++ spec ys = spec d.2) (fun r s => r = .ok () ∧ s.out = spec d.2) ?_ ?_ n (by simpa using hn.1) () ⟨d.2, rfl, fun _ h => h, rfl⟩
      · rintro _ ⟨g1, g2⟩ x r ⟨ys, h1, h2, h3⟩
        cases ys with
        | nil => cases h1
        | cons q ys =>
          injection h1 with h1 h4; subst h1 h4
          rw [hsp] at h3
          simp only [bind_run, a3, a6, a8]
          cases hq : p.path q.1 with
          | false =>
            simp only [Bool.not_false, ite_true, pure_run]
            rw [hq] at h3
            exact ⟨(g1, g2), rfl, ys, rfl, fun q h => h2 q (by simp [h]), by simpa using h3⟩
          | true =>
            rw [hq, ite_eq_left rfl] at h3
            simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_run, b3 q (h2 q (by simp)), b5]
            generalize hR2 : overE (Wjd (jdT p)) n _ _ _ _ _ = R2
            have hw : ∃ v, R2.1 = .ok v ∧ R2.2 = ⟨ys.map fun q => .str q.1, [], true, g2 ++ (q.2.map fun c => c.2.v).filter p.cookie⟩ := by
              rw [← hR2]
              refine for_rel (G := List V) (Wjd (jdT p)) (.clo "values" [.lst (q.2.map fun c => c.2.v)]) (.name "names") ⟨ys.map fun q => .str q.1, g1, true, g2⟩ (fun l g => ⟨ys.map fun q => .str q.1, l, true, g⟩) (q.2.map fun c => c.2.v) g2 rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
                (fun l _ g => g ++ l.filter p.cookie = g2 ++ (q.2.map fun c => c.2.v).filter p.cookie) (fun (r : Except V V) s => ∃ v, r = .ok v ∧ s = ⟨ys.map fun q => .str q.1, [], true, g2 ++ (q.2.map fun c => c.2.v).filter p.cookie⟩) ?_ ?_ n (by simpa using hn.2 q (h2 q (by simp))) V.none rfl
              · intro b g x r h
                simp only [bind_run, a3, a7, a8]
                cases hx : p.cookie x with
                | false =>
                  simp only [Bool.not_false, ite_true, bind_run, b1, pure_run]
                  exact ⟨g, rfl, by rw [← h, List.filter_cons, ite_eq_right (by simp [hx])]⟩
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_run, b1, b6, pure_run]
                  exact ⟨_, rfl, by rw [← h, List.filter_cons, ite_eq_left hx]; simp⟩
              · intro b g h
                exact ⟨b, rfl, by rw [← h]; simp⟩
            obtain ⟨v, h5, h6⟩ := hw
            rcases R2 with ⟨r2, s2⟩
            dsimp only at h5 h6; subst h5 h6
            exact ⟨([], _), rfl, ys, rfl, fun q h => h2 q (by simp [h]), by rw [← h3]; simp⟩
      · rintro _ ⟨g1, g2⟩ ⟨ys, h1, h2, h3⟩
        cases ys with
        | cons _ _ => cases h1
        | nil => exact ⟨rfl, by rw [← h3]; exact (List.append_nil _).symm⟩
    rcases R with ⟨r, s⟩
    obtain ⟨h1, h2⟩ := key
    dsimp only at h1 h2; subst h1
    show Except.ok (V.lst s.out) = _
    rw [h2]
theorem forDomain_none (n : Nat) (p : Verdict) (j : Jar) (t : T) (h : t ∉ j.map Prod.fst) : forDomain n p (jarP j) (.str t) = if p.domain t = true then .error (.exc "KeyError" [.str t]) else .ok (.lst []) := by
  have a1 : (Wjd (jdT p)).call "[]" [] ⟨[], [], false, []⟩ = (.ok (.name "cookies"), ⟨[], [], true, []⟩) := rfl
  have a2 : (Wjd (jdT p)).call "[]" [] ⟨[], [], true, []⟩ = (.ok (.lst []), ⟨[], [], true, []⟩) := rfl
  have a3 : ∀ s, (Wjd (jdT p)).attr "_policy" (jarP j) s = (.ok (.name "policy"), s) := fun _ => rfl
  have a4 : ∀ s, (Wjd (jdT p)).attr "_cookies" (jarP j) s = (.ok j.v, s) := fun _ => rfl
  have a5 : ∀ t s, (Wjd (jdT p)).call "_.domain_return_ok(_, _)" [.name "policy", .str t, .name "request"] s = (.ok (.bool (p.domain t)), s) := fun _ _ => rfl
  have a8 : ∀ b s, (Wjd (jdT p)).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have a9 : ∀ x y s, (Wjd (jdT p)).call "_debug(_, _)" [x, y] s = (.ok .none, s) := fun _ _ _ => rfl
  have b2 : ∀ s, (Wjd (jdT p)).call "_[_]" [j.v, .str t] s = (.error (.exc "KeyError" [.str t]), s) := fun s => by
    show (match itemD t _ with | some v => _ | none => _ : M Jd V V) s = _; rw [itemD_none _ t j h]; rfl
  unfold forDomain jarForDomain
  simp only [bind_run, a1, a3, a5, a8]
  cases hp : p.domain t with
  | false => simp only [Bool.not_false, ite_true, a2, Bool.false_eq_true, ite_false]; rfl
  | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_run, a9, a4, b2, do_, pure_run, ite_true]; rfl
/-- For all domains: the cookies whose domain, path and self the policy allows, in the order of the jar -/
theorem forRequest_v (n : Nat) (p : Verdict) (j : Jar) (hj : j.Ok) (hn : j.length < n ∧ ∀ d ∈ j, d.2.length < n ∧ ∀ q ∈ d.2, q.2.length < n) :
    forRequest n p (jarP j) = .ok (.lst ((j.all.filter fun x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v).map (·.2.2.v))) := by
  have a1 : (Wjd (reqT n p)).call "[]" [] ⟨[], [], false, []⟩ = (.ok (.name "cookies"), ⟨[], [], true, []⟩) := rfl
  have a4 : ∀ s, (Wjd (reqT n p)).attr "_cookies" (jarP j) s = (.ok j.v, s) := fun _ => rfl
  have b4 : ∀ s, (Wjd (reqT n p)).call "_.keys()" [j.v] s = (.ok (.clo "keys" [.lst (j.map fun q => .str q.1)]), s) := fun s => by
    show ((Except.ok (V.clo "keys" [.lst (List.map Prod.fst (j.map _))]), s) : R Jd) = _; rw [List.map_map]; rfl
  have b5 : ∀ d s, (Wjd (reqT n p)).call "_._cookies_for_domain(_, _)" [jarP j, d, .name "request"] s = (forDomain n p (jarP j) d, s) := fun _ _ => rfl
  have b6 : ∀ l s, (Wjd (reqT n p)).call "_.extend(_)" [.name "cookies", .lst l] s = (.ok .none, { s with out := s.out ++ l }) := fun _ _ => rfl
  unfold forRequest jarForRequest
  simp only [bind_run, a1, a4, b4, joined]
  generalize hR : overE (Wjd (reqT n p)) n _ _ _ _ _ = R
  let spec : Jar → List V := fun j => (j.all.filter fun x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v).map (·.2.2.v)
  have key : R.1 = .ok () ∧ R.2.out = spec j := by
    rw [← hR]
    refine for_rel (G := List V × List V) (Wjd (reqT n p)) (.clo "keys" [.lst (j.map fun q => .str q.1)]) (.name "paths") ⟨[], [], true, []⟩ (fun l g => ⟨l, g.1, true, g.2⟩) (j.map fun q => .str q.1) ([], []) rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l _ g => ∃ ys : Jar, l = ys.map (fun q => .str q.1) ∧ (∀ q ∈ ys, q ∈ j) ∧ g.2 ++ spec ys = spec j) (fun r s => r = .ok () ∧ s.out = spec j) ?_ ?_ n (by simpa using hn.1) () ⟨j, rfl, fun _ h => h, rfl⟩
    · rintro _ ⟨g1, g2⟩ x r ⟨ys, h1, h2, h3⟩
      cases ys with
      | nil => cases h1
      | cons q ys =>
        injection h1 with h1 h4; subst h1 h4
        simp only [bind_run, b5, forDomain_v n p j hj q (h2 q (by simp)) (hn.2 q (h2 q (by simp))), b6, do_, pure_run]
        refine ⟨(_, _), rfl, ys, rfl, fun q h => h2 q (by simp [h]), ?_⟩
        rw [← h3]
        show _ = g2 ++ List.map _ (List.filter _ (List.flatMap _ (q :: ys)))
        rw [List.flatMap_cons, List.filter_append, List.map_append, ← List.append_assoc]; rfl
    · rintro _ ⟨g1, g2⟩ ⟨ys, h1, h2, h3⟩
      cases ys with
      | cons _ _ => cases h1
      | nil => exact ⟨rfl, by rw [← h3]; exact (List.append_nil _).symm⟩
  rcases R with ⟨r, s⟩
  obtain ⟨h1, h2⟩ := key
  dsimp only at h1 h2; subst h1
  show Except.ok (V.lst s.out) = _
  rw [h2]
end PyLean.CoreLibs.ValMod.Ja
