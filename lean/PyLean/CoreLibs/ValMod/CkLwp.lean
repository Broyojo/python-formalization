import PyLean.CoreLibs.ValMod.CkLine

/-! `lwp_cookie_str`, `LWPCookieJar.as_lwp_str`, `MozillaCookieJar.save`, Lib/http/cookiejar.py:1847-1873, 1888-1902, 2099-2138 -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.SubprocMod (withE leaving)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT escq showP joinText pV lV)

/-! ### lwp_cookie_str -/

/-- `a <= b` for texts -/
def tLe : T → T → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => if a = b then tLe x y else decide (a < b)
def vLe (a b : V) : Bool := match a, b with | .str a, .str b => tLe a b | _, _ => false
def lwT (n : Nat) (m : String) (a : List V) : Option (M Fi V V) := match m, a with
  | "[_, _, _]", [x, y, z] => some fun s => (.ok (.name "h"), { s with out := [x, y, z] })
  | "_.append(_)", [.name "h", v] => some fun s => (.ok .none, { s with out := s.out ++ [v] })
  | "float(_)", [.int i] => some (pure (.flt i))
  | "time2isoz(_)", [v] => some fun s => ((time2isoz (Wn 0) (some v) ()).1, s)
  | "_.keys()", [.dct l] => some (pure (.clo "keys" [.lst (l.map Prod.fst)]))
  | "sorted(_)", [.clo "keys" [.lst l]] => some (pure (.lst (l.mergeSort vLe)))
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "it"), { s with todo := l })
  | "_[_]", [.dct l, .str t] => some (match itemD t l with | some v => pure v | none => raise (.exc "KeyError" [.str t]))
  | "str(_)", [.str t] => some (pure (.str t))
  | "str(_)", [.none] => some (pure (.str (cs "None")))
  | "str(_)", [.int i] => some (pure (.str (cs (toString i))))
  | "[_]", [.name "h"] => some fun s => (.ok (.lst [.lst s.out]), s)
  | "join_header_words(_)", [v] => some fun s => ((joinHeaderWords Wo.Wjo n v ⟨[], [], none, none⟩).1, s)
  | _, _ => none
def Wlw (n : Nat) : World Fi V := { vW (lwT n) cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
/-- The attributes of the cookie as pairs, those that are false or missing left out, the others of `rest` in the order of their names; `iso i` is the text of the time `i` -/
def lwpPairs (iso : Int → T) (c : Cy) : List (T × Option T) :=
  [(c.name, c.value), (cs "path", some c.path), (cs "domain", some c.domain)] ++ (if c.port.isSome = true then [(cs "port", c.port)] else []) ++ (if c.pathSpec = true then [(cs "path_spec", none)] else []) ++
  (if c.portSpec = true then [(cs "port_spec", none)] else []) ++ (if c.domainDot = true then [(cs "domain_dot", none)] else []) ++ (if c.secure = true then [(cs "secure", none)] else []) ++
  (if c.expires.getD 0 ≠ 0 then [(cs "expires", some (iso (c.expires.getD 0)))] else []) ++ (if c.discard = true then [(cs "discard", none)] else []) ++
  (if c.comment.getD [] ≠ [] then [(cs "comment", c.comment)] else []) ++ (if c.commentUrl.getD [] ≠ [] then [(cs "commenturl", c.commentUrl)] else []) ++
  (c.rest.mergeSort fun a b => tLe a.1 b.1).map (fun p => (p.1, some (p.2.getD (cs "None")))) ++ [(cs "version", some (cs (toString c.version)))]
theorem ite_app2 (c : Prop) [Decidable c] (t : List V) (h : List V) (x : V) : (if c then ((Except.ok () : Except V Unit), (⟨t, h ++ [x]⟩ : Fi)) else (Except.ok (), ⟨t, h⟩)) = (Except.ok (), ⟨t, h ++ if c then [x] else []⟩) := by split <;> simp
theorem lwpStr_v (iso : Int → T) (n : Nat) (c : Cy) (hr : (c.rest.map Prod.fst).Nodup) (hn : c.rest.length < n) (hn2 : (lwpPairs iso c).length < n)
    (hi : ∀ i, c.expires = some i → i ≠ 0 → (time2isoz (Wn 0) (some (.flt i)) ()).1 = .ok (.str (iso i))) :
    ∃ s', lwpCookieStr (Wlw n) n c.v ⟨[], []⟩ = (.ok (.str (joinText [lwpPairs iso c])), s') := by
  have a1 : ∀ x y z s, (Wlw n).call "[_, _, _]" [x, y, z] s = (.ok (.name "h"), { s with out := [x, y, z] }) := fun _ _ _ _ => rfl
  have a3 : ∀ v s, (Wlw n).call "_.append(_)" [.name "h", v] s = (.ok .none, { s with out := s.out ++ [v] }) := fun _ _ => rfl
  have b1 : ∀ s, (Wlw n).attr "version" c.v s = (.ok (.int c.version), s) := fun _ => rfl
  have b2 : ∀ s, (Wlw n).attr "value" c.v s = (.ok (oS c.value), s) := fun _ => rfl
  have b3 : ∀ s, (Wlw n).attr "name" c.v s = (.ok (.str c.name), s) := fun _ => rfl
  have b4 : ∀ s, (Wlw n).attr "path_specified" c.v s = (.ok (.bool c.pathSpec), s) := fun _ => rfl
  have b5 : ∀ s, (Wlw n).attr "path" c.v s = (.ok (.str c.path), s) := fun _ => rfl
  have b6 : ∀ s, (Wlw n).attr "domain" c.v s = (.ok (.str c.domain), s) := fun _ => rfl
  have b7 : ∀ s, (Wlw n).attr "domain_initial_dot" c.v s = (.ok (.bool c.domainDot), s) := fun _ => rfl
  have b8 : ∀ s, (Wlw n).attr "port" c.v s = (.ok (oS c.port), s) := fun _ => rfl
  have b9 : ∀ s, (Wlw n).attr "port_specified" c.v s = (.ok (.bool c.portSpec), s) := fun _ => rfl
  have c1 : ∀ s, (Wlw n).attr "secure" c.v s = (.ok (.bool c.secure), s) := fun _ => rfl
  have c2 : ∀ s, (Wlw n).attr "expires" c.v s = (.ok (oI c.expires), s) := fun _ => rfl
  have c3 : ∀ s, (Wlw n).attr "discard" c.v s = (.ok (.bool c.discard), s) := fun _ => rfl
  have c4 : ∀ s, (Wlw n).attr "comment" c.v s = (.ok (oS c.comment), s) := fun _ => rfl
  have c5 : ∀ s, (Wlw n).attr "comment_url" c.v s = (.ok (oS c.commentUrl), s) := fun _ => rfl
  have c6 : ∀ s, (Wlw n).attr "_rest" c.v s = (.ok (dictV oS c.rest), s) := fun _ => rfl
  have d1 : ∀ b s, (Wlw n).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have d2 : ∀ o s, (Wlw n).truth (oS o) s = (.ok (decide (o.getD [] ≠ [])), s) := fun o s => by
    rcases o with _ | t
    · rfl
    · show (Except.ok (!t.isEmpty), s) = _; cases t <;> simp
  have d3 : ∀ o s, (Wlw n).truth (oI o) s = (.ok (decide (o.getD 0 ≠ 0)), s) := fun o s => by
    rcases o with _ | t
    · rfl
    · show (Except.ok (t != 0), s) = _; rfl
  have d4 : ∀ i s, (Wlw n).call "float(_)" [.int i] s = (.ok (.flt i), s) := fun _ _ => rfl
  have d5 : ∀ v s, (Wlw n).call "time2isoz(_)" [v] s = ((time2isoz (Wn 0) (some v) ()).1, s) := fun _ _ => rfl
  have e1 : ∀ o, (Wlw n).isNone (oS o) = !o.isSome := fun o => by cases o <;> exact id rfl
  have e2 : ∀ t, (Wlw n).s t = .str (cs t) := fun _ => rfl
  have e3 : ∀ t, (Wlw n).tup t = .tup t := fun _ => rfl
  have e4 : (Wlw n).none = .none := rfl
  have e5 : ∀ i s, (Wlw n).call "str(_)" [.int i] s = (.ok (.str (cs (toString i))), s) := fun _ _ => rfl
  have e6 : ∀ s, (Wlw n).call "[_]" [.name "h"] s = (.ok (.lst [.lst s.out]), s) := fun _ => rfl
  have e7 : ∀ v s, (Wlw n).call "join_header_words(_)" [v] s = ((joinHeaderWords Wo.Wjo n v ⟨[], [], none, none⟩).1, s) := fun _ _ => rfl
  have e8 : ∀ s, (Wlw n).call "_.keys()" [dictV oS c.rest] s = (.ok (.clo "keys" [.lst (c.rest.map fun p => .str p.1)]), s) := fun s => by
    show ((Except.ok (V.clo "keys" [.lst (List.map Prod.fst (c.rest.map _))]), s) : R Fi) = _; rw [List.map_map]; rfl
  have e9 : ∀ s, (Wlw n).call "sorted(_)" [.clo "keys" [.lst (c.rest.map fun p => .str p.1)]] s = (.ok (.lst ((c.rest.mergeSort fun a b => tLe a.1 b.1).map fun p => .str p.1)), s) := fun s => by
    show ((Except.ok (V.lst ((c.rest.map _).mergeSort vLe)), s) : R Fi) = _
    rw [← List.map_mergeSort (r := fun a b : T × Option T => tLe a.1 b.1) (s := vLe) (f := fun p : T × Option T => V.str p.1) (fun _ _ _ _ => rfl)]
  have f1 : ∀ p ∈ c.rest, ∀ s, (Wlw n).call "_[_]" [dictV oS c.rest, .str p.1] s = (.ok (oS p.2), s) := fun q hq s => by
    show (match itemD q.1 _ with | some v => _ | none => _ : M Fi V V) s = _; rw [itemD_some _ c.rest hr q hq]; rfl
  have f2 : ∀ o s, (Wlw n).call "str(_)" [oS o] s = (.ok (.str (o.getD (cs "None"))), s) := fun o s => by cases o <;> rfl
  obtain ⟨ks, hks⟩ : ∃ ks, (c.rest.mergeSort fun a b => tLe a.1 b.1) = ks := ⟨_, rfl⟩
  have hsub : ∀ p ∈ ks, p ∈ c.rest := fun p hp => by rw [← hks] at hp; exact List.mem_mergeSort.1 hp
  have hlen : ks.length < n := by rw [← hks, List.length_mergeSort]; exact hn
  rw [hks] at e9
  have loop : ∀ (H : List V) (t : List V) (body : Unit → V → M Fi V (Unit ⊕ Unit)), (∀ p ∈ c.rest, ∀ s, body () (.str p.1) s = (.ok (.inl ()), { s with out := s.out ++ [.tup [.str p.1, .str (p.2.getD (cs "None"))]] })) →
      overE (Wlw n) n (.lst (ks.map fun p => .str p.1)) () body (fun st => st) ⟨t, H⟩ = (.ok (), ⟨[], H ++ ks.map fun p => .tup [.str p.1, .str (p.2.getD (cs "None"))]⟩) := by
    intro H t body hb
    have key := for_rel (G := List V) (Wlw n) (.lst (ks.map fun p => .str p.1)) (.name "it") ⟨t, H⟩ (fun l g => ⟨l, g⟩) (ks.map fun p => .str p.1) H rfl (fun _ _ _ => rfl) (fun _ => rfl) body (fun st => st)
      (fun l _ g => ∃ ys zs, l = ys.map (fun p : T × Option T => .str p.1) ∧ g = H ++ zs.map (fun p => .tup [.str p.1, .str (p.2.getD (cs "None"))]) ∧ zs ++ ys = ks) (fun r s => r = .ok () ∧ s = ⟨[], H ++ ks.map fun p => .tup [.str p.1, .str (p.2.getD (cs "None"))]⟩)
      (by
        rintro _ g x r ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | nil => cases h1
        | cons y ys =>
          injection h1 with h1 h2; subst h1 h2
          rw [hb y (hsub y (by rw [← h3]; simp))]
          exact ⟨_, rfl, ys, zs ++ [y], rfl, by simp, by simp [← h3]⟩)
      (by
        rintro _ g ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | cons _ _ => cases h1
        | nil => exact ⟨rfl, by rw [← h3]; simp⟩) n (by simpa using hlen) () ⟨ks, [], rfl, by simp, rfl⟩
    exact Prod.ext key.1 key.2
  have join : ∀ s, (Wlw n).call "join_header_words(_)" [.lst [.lst ((lwpPairs iso c).map pV)]] s = (.ok (.str (joinText [lwpPairs iso c])), s) := by
    intro s
    obtain ⟨s', h⟩ := Wo.join_v n [lwpPairs iso c] (by simp; have : 0 < (lwpPairs iso c).length := by { simp [lwpPairs] }; omega) (by simpa using hn2)
    rw [e7]; show ((joinHeaderWords Wo.Wjo n (.lst ([lwpPairs iso c].map lV)) _).1, s) = _; rw [h]
  unfold lwpCookieStr
  have he : c.expires = none ∨ c.expires = some 0 ∨ ∃ i, c.expires = some i ∧ i ≠ 0 := by
    cases c.expires with
    | none => exact .inl rfl
    | some i => by_cases h : i = 0
                · subst h; exact .inr (.inl rfl)
                · exact .inr (.inr ⟨i, rfl, h⟩)
  rcases he with he | he | ⟨i, he, hi0⟩
  all_goals
    simp only [bind_run, pure_run, ite_run, joined, do_, a1, a3, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, d1, d2, e1, e2, e3, e4, e8, e9, Bool.not_not, ite_app]
  · have h1 : ∀ s, (Wlw n).truth (oI c.expires) s = (.ok false, s) := fun s => by rw [d3, he]; rfl
    simp only [h1, Bool.false_eq_true, ite_false, ite_app]
    generalize hR : overE (Wlw n) n _ _ _ _ _ = R
    obtain ⟨H, hR', hH⟩ : ∃ H, R = (.ok (), ⟨[], H⟩) ∧ H ++ [.tup [.str (cs "version"), .str (cs (toString c.version))]] = (lwpPairs iso c).map pV := by
      refine ⟨_, by rw [← hR]; exact loop _ _ _ fun p hp s => by simp only [bind_run, c6, f1 p hp, f2, a3, e3, pure_run], ?_⟩
      unfold lwpPairs; rw [hks]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, apply_ite (List.map pV), pV, he]
      cases c.port <;> cases c.comment <;> cases c.commentUrl <;> cases c.value <;> simp [oS]
    subst hR'
    simp only [e5, a3, e6, hH, join]
    exact ⟨_, rfl⟩
  · have h1 : ∀ s, (Wlw n).truth (oI c.expires) s = (.ok false, s) := fun s => by rw [d3, he]; rfl
    simp only [h1, Bool.false_eq_true, ite_false, ite_app]
    generalize hR : overE (Wlw n) n _ _ _ _ _ = R
    obtain ⟨H, hR', hH⟩ : ∃ H, R = (.ok (), ⟨[], H⟩) ∧ H ++ [.tup [.str (cs "version"), .str (cs (toString c.version))]] = (lwpPairs iso c).map pV := by
      refine ⟨_, by rw [← hR]; exact loop _ _ _ fun p hp s => by simp only [bind_run, c6, f1 p hp, f2, a3, e3, pure_run], ?_⟩
      unfold lwpPairs; rw [hks]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, apply_ite (List.map pV), pV, he]
      cases c.port <;> cases c.comment <;> cases c.commentUrl <;> cases c.value <;> simp [oS]
    subst hR'
    simp only [e5, a3, e6, hH, join]
    exact ⟨_, rfl⟩
  · have h1 : ∀ s, (Wlw n).truth (oI c.expires) s = (.ok true, s) := fun s => by rw [d3, he]; simp [hi0]
    have h2 : ∀ s, (Wlw n).call "float(_)" [oI c.expires] s = (.ok (.flt i), s) := fun s => by rw [he]; rfl
    simp only [h1, h2, d5, hi i he hi0, ite_true, ite_app, a3, bind_run]
    generalize hR : overE (Wlw n) n _ _ _ _ _ = R
    obtain ⟨H, hR', hH⟩ : ∃ H, R = (.ok (), ⟨[], H⟩) ∧ H ++ [.tup [.str (cs "version"), .str (cs (toString c.version))]] = (lwpPairs iso c).map pV := by
      refine ⟨_, by rw [← hR]; exact loop _ _ _ fun p hp s => by simp only [bind_run, c6, f1 p hp, f2, a3, e3, pure_run], ?_⟩
      unfold lwpPairs; rw [hks]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, apply_ite (List.map pV), pV, he]
      cases c.port <;> cases c.comment <;> cases c.commentUrl <;> cases c.value <;> simp [oS, hi0]
    subst hR'
    simp only [e5, a3, e6, hH, join]
    exact ⟨_, rfl⟩
end PyLean.CoreLibs.ValMod.Ja
