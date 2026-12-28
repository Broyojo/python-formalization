import PyLean.CoreLibs.ValMod.CkLwp
import PyLean.CoreLibs.ValMod.Mail

/-! `LWPCookieJar.as_lwp_str`, `MozillaCookieJar.save`, Lib/http/cookiejar.py:1888-1902, 2099-2138 -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.SubprocMod (withE leaving)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT escq showP joinText pV lV)
open Sm (joinV)

/-- A jar with these cookies and the attribute `filename` -/
def jarF (j : Jar) (fn : Option T) : V := .obj "CookieJar" [("_cookies", j.v), ("filename", oS fn)]
theorem iterF_v (j : Jar) (fn : Option T) (l : List Cy) (hl : j.all.map (·.2.2) = l.map Cy.kook) : ∃ N, ∀ k n, N ≤ k → N ≤ n → jarItems n k (jarF j fn) = .ok (.lst (l.map Cy.v)) := by
  obtain ⟨m, h1, h2⟩ := jar_holds j
  obtain ⟨N, h3⟩ := deep_v m _ h2
  refine ⟨N, fun k n hk hn => ?_⟩
  have e : j.all.map (·.2.2.v) = l.map Cy.v := by
    have := congrArg (List.map Kook.v) hl; simpa [List.map_map, Function.comp_def] using this
  rw [← e, ← h3 k n hk hn, ← h1]; unfold jarItems jarIter; rfl
/-- `cookie.is_expired(now)` by its body -/
def expiredV (c now : V) : Except V V := (cookieIsExpired (vW txt cmps) (c, some now) ()).1
def Cy.old (c : Cy) (now : Int) : Bool := match c.expires with | some e => decide (e ≤ now) | none => false
theorem expired_v (c : Cy) (now : Int) : expiredV c.v (.flt now) = .ok (.bool (c.old now)) := by
  have a1 : ∀ s : Unit, (vW txt cmps).attr "expires" c.v s = (.ok (oI c.expires), s) := fun _ => rfl
  have a2 : (vW (U := Unit) txt cmps).isNone (.flt now) = false := id rfl
  have a3 : ∀ e, (vW (U := Unit) txt cmps).isNone (oI e) = !e.isSome := fun e => by cases e <;> exact id rfl
  have a4 : ∀ e (s : Unit), (vW txt cmps).test "_ <= _" [oI (some e), .flt now] s = (.ok (decide (e ≤ now)), s) := fun _ _ => rfl
  unfold expiredV cookieIsExpired Cy.old
  cases he : c.expires with
  | none => simp only [bind_run, pure_run, ite_run, a1, a2, a3, he, joined, Option.getD_some, Option.isSome_none, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
  | some e =>
    simp only [bind_run, pure_run, ite_run, a1, a2, a3, a4, he, joined, Option.getD_some, Option.isSome_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    by_cases h : e ≤ now <;> simp only [h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> rfl
/-- Which cookies are written -/
def Cy.kept (d e : Bool) (now : Int) (c : Cy) : Bool := (d || !c.discard) && (e || !c.old now)

/-! ### as_lwp_str -/

structure Ls where
  todo : List V
  out : List T
def asT (n k : Nat) (now : Int) (m : String) (a : List V) : Option (M Ls V V) := match m, a with
  | "time.time()", [] => some (pure (.flt now))
  | "[]", [] => some fun s => (.ok (.name "r"), { s with out := [] })
  | "iter(_)", [j] => some fun s => match jarItems n k j with | .ok (.lst l) => (.ok (.name "it"), { s with todo := l }) | .ok _ => unmodelled s | .error e => (.error e, s)
  | "_.is_expired(_)", [c, t] => some fun s => (expiredV c t, s)
  | "lwp_cookie_str(_)", [c] => some fun s => ((lwpCookieStr (Wlw n) n c ⟨[], []⟩).1, s)
  | "'Set-Cookie3: %s' % _", [.str t] => some (pure (.str (cs "Set-Cookie3: " ++ t)))
  | "_.append(_)", [.name "r", .str t] => some fun s => (.ok .none, { s with out := s.out ++ [t] })
  | "[_]", [v] => some (pure (.lst [v]))
  | "_ + _", [.name "r", .lst l] => some fun s => (.ok (.lst (s.out.map V.str ++ l)), s)
  | "'\\n'.join(_)", [.lst l] => some (match joinV [10] l with | some t => pure (.str t) | none => unmodelled)
  | _, _ => none
def Was (n k : Nat) (now : Int) : World Ls V := { vW (asT n k now) cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
def lwpLine (iso : Int → T) (c : Cy) : T := cs "Set-Cookie3: " ++ joinText [lwpPairs iso c]
theorem joinV_strs (sep : T) (l : List T) : joinV sep (l.map .str) = some (joinT sep l) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => simp only [List.map_cons] at ih ⊢; simp only [joinV, ih]; rfl
theorem join_ends (l : List T) : joinT [10] (l ++ [[]]) = l.flatMap (· ++ [10]) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, Wo.joinW_cons _ _ _ (by simp), ih]; simp
/-- What `lwp_cookie_str` needs of a cookie: different names in `rest`, and an expiry that `time2isoz` can write -/
def Cy.Fine (iso : Int → T) (n : Nat) (c : Cy) : Prop := (c.rest.map Prod.fst).Nodup ∧ c.rest.length < n ∧ (lwpPairs iso c).length < n ∧ ∀ i, c.expires = some i → i ≠ 0 → (time2isoz (Wn 0) (some (.flt i)) ()).1 = .ok (.str (iso i))
theorem asLwp_v (iso : Int → T) (now : Int) (j : Jar) (fn : Option T) (l : List Cy) (hl : j.all.map (·.2.2) = l.map Cy.kook) : ∃ N, ∀ k n, N ≤ k → N ≤ n → (∀ c ∈ l, c.Fine iso n) → ∀ d e s,
    ∃ s', lwpAsStr (Was n k now) n (jarF j fn, some (.bool d), some (.bool e)) s = (.ok (.str ((l.filter (Cy.kept d e now)).flatMap fun c => lwpLine iso c ++ [10])), s') := by
  obtain ⟨N, h⟩ := iterF_v j fn l hl
  refine ⟨N + l.length + 1, fun k n hk hn hf d e s => ?_⟩
  have a1 : ∀ s, (Was n k now).call "time.time()" [] s = (.ok (.flt now), s) := fun _ => rfl
  have a2 : ∀ s, (Was n k now).call "[]" [] s = (.ok (.name "r"), { s with out := [] }) := fun _ => rfl
  have a3 : ∀ (c : Cy) s, (Was n k now).attr "discard" c.v s = (.ok (.bool c.discard), s) := fun _ _ => rfl
  have a4 : ∀ (c : Cy) s, (Was n k now).call "_.is_expired(_)" [c.v, .flt now] s = (.ok (.bool (c.old now)), s) := fun c s => by
    show (expiredV c.v (.flt now), s) = _; rw [expired_v]
  have a5 : ∀ c ∈ l, ∀ s, (Was n k now).call "lwp_cookie_str(_)" [c.v] s = (.ok (.str (joinText [lwpPairs iso c])), s) := fun c hc s => by
    obtain ⟨h1, h2, h3, h4⟩ := hf c hc
    obtain ⟨s', h5⟩ := lwpStr_v iso n c h1 h2 h3 h4
    show ((lwpCookieStr (Wlw n) n c.v ⟨[], []⟩).1, s) = _; rw [h5]
  have a6 : ∀ t s, (Was n k now).call "'Set-Cookie3: %s' % _" [.str t] s = (.ok (.str (cs "Set-Cookie3: " ++ t)), s) := fun _ _ => rfl
  have a7 : ∀ t s, (Was n k now).call "_.append(_)" [.name "r", .str t] s = (.ok .none, { s with out := s.out ++ [t] }) := fun _ _ => rfl
  have a8 : ∀ b s, (Was n k now).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  unfold lwpAsStr
  simp only [bind_run, a1, a2, joined, Option.getD_some]
  generalize hR : overE (Was n k now) n _ _ _ _ _ = R
  have key : R.1 = .ok () ∧ R.2.out = (l.filter (Cy.kept d e now)).map (lwpLine iso) := by
    rw [← hR]
    refine for_rel (G := List T) (Was n k now) (jarF j fn) (.name "it") { s with out := [] } (fun l g => ⟨l, g⟩) (l.map Cy.v) [] ?_ (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun x _ g => ∃ ys zs, x = ys.map Cy.v ∧ g = (zs.filter (Cy.kept d e now)).map (lwpLine iso) ∧ zs ++ ys = l) (fun r s => r = .ok () ∧ s.out = (l.filter (Cy.kept d e now)).map (lwpLine iso)) ?_ ?_ n (by simp; omega) () ⟨l, [], rfl, rfl, rfl⟩
    · show (match jarItems n k (jarF j fn) with | .ok (.lst l) => _ | .ok _ => _ | .error e => _) = _; rw [h k n (by omega) (by omega)]
    · rintro _ g x r ⟨ys, zs, h1, rfl, h3⟩
      cases ys with
      | nil => cases h1
      | cons y ys =>
        injection h1 with h1 h2; subst h1 h2
        have fin : ∀ g', g' = ((zs ++ [y]).filter (Cy.kept d e now)).map (lwpLine iso) → ∃ g'', (⟨ys.map Cy.v, g'⟩ : Ls) = ⟨ys.map Cy.v, g''⟩ ∧ ∃ ys' zs', ys.map Cy.v = ys'.map Cy.v ∧ g'' = (zs'.filter (Cy.kept d e now)).map (lwpLine iso) ∧ zs' ++ ys' = l :=
          fun g' hg => ⟨g', rfl, ys, zs ++ [y], rfl, hg, by simp [← h3]⟩
        have hy := a5 y (by rw [← h3]; simp)
        rw [List.filter_append, List.map_append] at fin
        cases d <;> cases e <;> cases hd : y.discard <;> cases ho : y.old now <;>
          simp only [bind_run, pure_run, ite_run, joined, do_, a3, a4, a6, a7, a8, hy, hd, ho, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
          exact fin _ (by simp [Cy.kept, hd, ho, lwpLine])
    · rintro _ g ⟨ys, zs, h1, rfl, h3⟩
      cases ys with
      | cons _ _ => cases h1
      | nil => exact ⟨rfl, by rw [← h3]; simp⟩
  rcases R with ⟨r, s'⟩
  obtain ⟨h1, h2⟩ := key
  dsimp only at h1 h2; subst h1
  refine ⟨s', ?_⟩
  have b1 : (Was n k now).call "[_]" [(Was n k now).s ""] s' = (.ok (.lst [.str []]), s') := rfl
  have b2 : (Was n k now).call "_ + _" [.name "r", .lst [.str []]] s' = (.ok (.lst (s'.out.map V.str ++ [.str []])), s') := rfl
  have b3 : (Was n k now).call "'\\n'.join(_)" [.lst (s'.out.map V.str ++ [.str []])] s' = (.ok (.str (joinT [10] (s'.out ++ [[]]))), s') := by
    show (match joinV [10] (s'.out.map V.str ++ [.str []]) with | some t => _ | none => _ : M Ls V V) s' = _
    rw [show s'.out.map V.str ++ [V.str []] = (s'.out ++ [[]]).map V.str by simp, joinV_strs]; rfl
  simp only [b1, b2, b3, bind_run, pure_run]
  rw [join_ends, h2, List.flatMap_map]

/-! ### MozillaCookieJar.save -/

/-- The first lines of the file, NETSCAPE_HEADER_TEXT, Lib/http/cookiejar.py:60-65 -/
def mozHead : T := cs "# Netscape HTTP Cookie File\n# http://curl.haxx.se/rfc/cookie_spec.html\n# This is a generated file!  Do not edit.\n\n"
/-- The file that was opened, with its name and contents, and whether it is closed -/
structure Mz where
  todo : List V
  file : Option (T × T)
  shut : Bool
def msT (n k : Nat) (now : Int) (m : String) (a : List V) : Option (M Mz V V) := match m, a with
  | "_ | _", [.name a, .name b] => some (pure (.name (a ++ "|" ++ b)))
  | "os.open(_, _, _)", [.str f, .name "os.O_CREAT|os.O_WRONLY|os.O_TRUNC", .int 384] => some fun s => (.ok (.name "fd"), { s with file := some (f, []), shut := false })
  | "os.fdopen(_, _)", [.name "fd", .str _] => some (pure (.name "f"))
  | "_.__enter__()", [.name "f"] => some (pure (.name "f"))
  | "_.__exit__(_)", [.name "f", _] => some fun s => (.ok .none, { s with shut := true })
  | "_.write(_)", [.name "f", .str t] => some fun s => match s.file with | some (f, b) => (.ok (.int t.length), { s with file := some (f, b ++ t) }) | none => unmodelled s
  | "time.time()", [] => some (pure (.flt now))
  | "iter(_)", [j] => some fun s => match jarItems n k j with | .ok (.lst l) => (.ok (.name "it"), { s with todo := l }) | .ok _ => unmodelled s | .error e => (.error e, s)
  | "_.is_expired(_)", [c, t] => some fun s => (expiredV c t, s)
  | "_.has_nonstandard_attr(_)", [c, a] => some fun s => ((cookieHas (vW txt fun n a => match n, a with | "_ in _", [.str t, .dct l] => some (itemD t l).isSome | _, _ => none) (c, a) ()).1, s)
  | "str(_)", [.int i] => some (pure (.str (cs (toString i))))
  | "[_, _, _, _, _, _, _]", l => some (pure (.lst l))
  | "'\\t'.join(_)", [.lst l] => some (match joinV [9] l with | some t => pure (.str t) | none => unmodelled)
  | m, a => txt m a
def mzG : List (String × V) := [("NETSCAPE_HEADER_TEXT", .str mozHead), ("HTTPONLY_ATTR", .str (cs "HTTPOnly")), ("HTTPONLY_PREFIX", .str (cs "#HttpOnly_")), ("MISSING_FILENAME_TEXT", .str (cs "a filename was not supplied (nor was the CookieJar instance initialised with one)"))]
def Wmz (n k : Nat) (now : Int) : World Mz V := { vW (msT n k now) cmps mzG with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
def yes (b : Bool) : T := if b = true then cs "TRUE" else cs "FALSE"
/-- The seven fields of a cookie: the domain with `#HttpOnly_` before it for such a cookie, whether it starts with a dot, the path, `secure`, the expiry or nothing, and the name and the value; a cookie without a value has its name in the place of the value -/
def mozFields (c : Cy) : List T := [(if cs "HTTPOnly" ∈ c.rest.map Prod.fst then cs "#HttpOnly_" else []) ++ c.domain, yes (decide (c.domain.head? = some 46)), c.path, yes c.secure,
  (match c.expires with | some i => cs (toString i) | none => []), (match c.value with | some _ => c.name | none => []), c.value.getD c.name]
def mozLine (c : Cy) : T := joinT [9] (mozFields c) ++ [10]
def mozFile (l : List Cy) : T := mozHead ++ l.flatMap mozLine
theorem itemD_isSome {α : Type} (f : α → V) (t : T) (l : List (T × α)) : (itemD t (l.map fun p => (.str p.1, f p.2))).isSome = decide (t ∈ l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (if decide (a.1 = t) = true then _ else _ : Option V).isSome = _
    by_cases h : a.1 = t
    · simp [h]
    · rw [ite_eq_right (by simpa using h), ih]; simp [Ne.symm h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem mozSave_v (now : Int) (j : Jar) (fn0 fn : Option T) (l : List Cy) (hl : j.all.map (·.2.2) = l.map Cy.kook) : ∃ N, ∀ k n, N ≤ k → N ≤ n → ∀ d e s,
    match fn.or fn0 with
    | some f => ∃ s', mozSave (Wmz n k now) n (jarF j fn0, some (oS fn), some (.bool d), some (.bool e)) s = (.ok .none, s') ∧ s'.file = some (f, mozFile (l.filter (Cy.kept d e now))) ∧ s'.shut = true
    | none => mozSave (Wmz n k now) n (jarF j fn0, some (oS fn), some (.bool d), some (.bool e)) s = (.error (bad "ValueError" "a filename was not supplied (nor was the CookieJar instance initialised with one)"), s) := by
  obtain ⟨N, h⟩ := iterF_v j fn0 l hl
  refine ⟨N + l.length + 1, fun k n hk hn d e s => ?_⟩
  have a1 : ∀ s, (Wmz n k now).call "time.time()" [] s = (.ok (.flt now), s) := fun _ => rfl
  have a3 : ∀ (c : Cy) s, (Wmz n k now).attr "discard" c.v s = (.ok (.bool c.discard), s) := fun _ _ => rfl
  have a4 : ∀ (c : Cy) s, (Wmz n k now).call "_.is_expired(_)" [c.v, .flt now] s = (.ok (.bool (c.old now)), s) := fun c s => by
    show (expiredV c.v (.flt now), s) = _; rw [expired_v]
  have a5 : ∀ (c : Cy) s, (Wmz n k now).attr "domain" c.v s = (.ok (.str c.domain), s) := fun _ _ => rfl
  have a6 : ∀ (c : Cy) s, (Wmz n k now).attr "secure" c.v s = (.ok (.bool c.secure), s) := fun _ _ => rfl
  have a7 : ∀ (c : Cy) s, (Wmz n k now).attr "expires" c.v s = (.ok (oI c.expires), s) := fun _ _ => rfl
  have a8 : ∀ b s, (Wmz n k now).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have a9 : ∀ (c : Cy) s, (Wmz n k now).attr "value" c.v s = (.ok (oS c.value), s) := fun _ _ => rfl
  have b1 : ∀ (c : Cy) s, (Wmz n k now).attr "name" c.v s = (.ok (.str c.name), s) := fun _ _ => rfl
  have b2 : ∀ (c : Cy) s, (Wmz n k now).attr "path" c.v s = (.ok (.str c.path), s) := fun _ _ => rfl
  have b3 : ∀ a s, (Wmz n k now).call "_.startswith(_)" [.str a, (Wmz n k now).s "."] s = (.ok (.bool (decide (a.head? = some 46))), s) := fun a s => by
    show (Except.ok (V.bool (([46] : T).isPrefixOf a)), s) = _; rw [isPre]
  have b4 : ∀ i s, (Wmz n k now).call "str(_)" [.int i] s = (.ok (.str (cs (toString i))), s) := fun _ _ => rfl
  have b5 : ∀ (c : Cy) s, (Wmz n k now).call "_.has_nonstandard_attr(_)" [c.v, (Wmz n k now).glob "HTTPONLY_ATTR"] s = (.ok (.bool (decide (cs "HTTPOnly" ∈ c.rest.map Prod.fst))), s) := fun c s => by
    show (Except.ok (V.bool (itemD (cs "HTTPOnly") (c.rest.map _)).isSome), s) = _; rw [itemD_isSome]
  have b6 : ∀ x1 x2 x3 x4 x5 x6 x7 s, (Wmz n k now).call "[_, _, _, _, _, _, _]" [x1, x2, x3, x4, x5, x6, x7] s = (.ok (.lst [x1, x2, x3, x4, x5, x6, x7]), s) := fun _ _ _ _ _ _ _ _ => rfl
  have b7 : ∀ (l : List T) s, (Wmz n k now).call "'\\t'.join(_)" [.lst (l.map .str)] s = (.ok (.str (joinT [9] l)), s) := fun l s => by
    show (match joinV [9] (l.map V.str) with | some t => _ | none => _ : M Mz V V) s = _; rw [joinV_strs]; rfl
  have b8 : ∀ a b s, (Wmz n k now).call "_ + _" [.str a, .str b] s = (.ok (.str (a ++ b)), s) := fun _ _ _ => rfl
  have b9 : ∀ t l f b x, (Wmz n k now).call "_.write(_)" [.name "f", .str t] ⟨l, some (f, b), x⟩ = (.ok (.int t.length), ⟨l, some (f, b ++ t), x⟩) := fun _ _ _ _ _ => rfl
  have c1 : ∀ a b s, (Wmz n k now).call "_ | _" [.name a, .name b] s = (.ok (.name (a ++ "|" ++ b)), s) := fun _ _ _ => rfl
  have c2 : ∀ f s, (Wmz n k now).call "os.open(_, _, _)" [.str f, .name "os.O_CREAT|os.O_WRONLY|os.O_TRUNC", .int 384] s = (.ok (.name "fd"), ⟨s.todo, some (f, []), false⟩) := fun _ _ => rfl
  have c3 : ∀ t s, (Wmz n k now).call "os.fdopen(_, _)" [.name "fd", .str t] s = (.ok (.name "f"), s) := fun _ _ => rfl
  have c4 : ∀ s, (Wmz n k now).call "_.__enter__()" [.name "f"] s = (.ok (.name "f"), s) := fun _ => rfl
  have c5 : ∀ v s, (Wmz n k now).call "_.__exit__(_)" [.name "f", v] s = (.ok .none, { s with shut := true }) := fun _ _ => rfl
  have c6 : ∀ o, (Wmz n k now).isNone (oS o) = !o.isSome := fun o => by cases o <;> exact id rfl
  have c7 : ∀ s, (Wmz n k now).attr "filename" (jarF j fn0) s = (.ok (oS fn0), s) := fun _ => rfl
  have d1 : (Wmz n k now).glob "os.O_CREAT" = .name "os.O_CREAT" := rfl
  have d2 : (Wmz n k now).glob "os.O_WRONLY" = .name "os.O_WRONLY" := rfl
  have d3 : (Wmz n k now).glob "os.O_TRUNC" = .name "os.O_TRUNC" := rfl
  have d4 : (Wmz n k now).glob "NETSCAPE_HEADER_TEXT" = .str mozHead := rfl
  have d5 : (Wmz n k now).glob "HTTPONLY_PREFIX" = .str (cs "#HttpOnly_") := rfl
  have d6 : (Wmz n k now).glob "MISSING_FILENAME_TEXT" = .str (cs "a filename was not supplied (nor was the CookieJar instance initialised with one)") := rfl
  have d7 : ∀ t, (Wmz n k now).s t = .str (cs t) := fun _ => rfl
  have d8 : ∀ i, (Wmz n k now).int i = .int i := fun _ => rfl
  have d9 : "os.O_CREAT" ++ "|" ++ "os.O_WRONLY" ++ "|" ++ "os.O_TRUNC" = "os.O_CREAT|os.O_WRONLY|os.O_TRUNC" := by decide
  have e1 : ∀ i, (Wmz n k now).isNone (oI i) = !i.isSome := fun o => by cases o <;> exact id rfl
  unfold mozSave
  cases hfn : fn.or fn0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Option.or_eq_none_iff.1 hfn
    simp only [bind_run, pure_run, ite_run, raise_run, joined, Option.getD_some, c6, c7, d6, Option.isSome_none, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; rfl
  | some f =>
    have hf : (fn = none ∧ fn0 = some f) ∨ fn = some f := by cases fn with
      | none => exact .inl ⟨rfl, hfn⟩
      | some _ => exact .inr hfn
    simp only [joined, Option.getD_some]
    have hq : ∀ (α : Type) (K : V → M Mz V α), ((if (Wmz n k now).isNone (oS fn) = true then
          (Wmz n k now).attr "filename" (jarF j fn0) >>= fun x42 =>
          if (!(Wmz n k now).isNone x42) = true then (Wmz n k now).attr "filename" (jarF j fn0) >>= fun x43 => pure x43
          else raise ((Wmz n k now).exc "ValueError" [((Wmz n k now).glob "MISSING_FILENAME_TEXT")])
        else pure (oS fn) : M Mz V V) >>= K) s = K (.str f) s := by
      intro α K
      rcases hf with ⟨rfl, rfl⟩ | rfl <;>
      simp only [bind_run, pure_run, ite_run, c6, c7, Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> rfl
    rw [hq]
    simp only [bind_run, c1, c2, c3, c4, d1, d2, d3, d7, d8, d9, withE, leaving, do_, d4, b9, a1, pure_run]
    generalize hR : overE (γ := Unit) (Wmz n k now) n _ _ _ _ _ = R
    have key : R = (.ok (), ⟨[], some (f, mozFile (l.filter (Cy.kept d e now))), false⟩) := by
      rw [← hR]
      refine for_rel (G := T) (Wmz n k now) (jarF j fn0) (.name "it") ⟨s.todo, some (f, [] ++ mozHead), false⟩ (fun l g => ⟨l, some (f, g), false⟩) (l.map Cy.v) mozHead ?_ (fun _ _ _ => rfl) (fun _ => rfl) _ _
        (fun x _ g => ∃ ys zs, x = ys.map Cy.v ∧ g = mozFile (zs.filter (Cy.kept d e now)) ∧ zs ++ ys = l) (fun r s => (r, s) = (.ok (), ⟨[], some (f, mozFile (l.filter (Cy.kept d e now))), false⟩)) ?_ ?_ n (by simp; omega) () ⟨l, [], rfl, by simp [mozFile], rfl⟩
      · show (match jarItems n k (jarF j fn0) with | .ok (.lst l) => _ | .ok _ => _ | .error e => _) = _; rw [h k n (by omega) (by omega)]; rfl
      · rintro _ g x r ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | nil => cases h1
        | cons y ys =>
          injection h1 with h1 h2; subst h1 h2
          have fin : ∀ g', g' = mozFile (zs.filter (Cy.kept d e now)) ++ ([y].filter (Cy.kept d e now)).flatMap mozLine → ∃ g'', (⟨ys.map Cy.v, some (f, g'), false⟩ : Mz) = ⟨ys.map Cy.v, some (f, g''), false⟩ ∧ ∃ ys' zs', ys.map Cy.v = ys'.map Cy.v ∧ g'' = mozFile (zs'.filter (Cy.kept d e now)) ∧ zs' ++ ys' = l :=
            fun g' hg => ⟨g', rfl, ys, zs ++ [y], rfl, by rw [hg, List.filter_append]; simp [mozFile], by simp [← h3]⟩
          have b7' : ∀ x1 x2 x3 x4 x5 x6 x7 s, (Wmz n k now).call "'\\t'.join(_)" [.lst [.str x1, .str x2, .str x3, .str x4, .str x5, .str x6, .str x7]] s = (.ok (.str (joinT [9] [x1, x2, x3, x4, x5, x6, x7])), s) := fun x1 x2 x3 x4 x5 x6 x7 s => b7 [x1, x2, x3, x4, x5, x6, x7] s
          have skip : Cy.kept d e now y = false → mozFile (zs.filter (Cy.kept d e now)) = mozFile (zs.filter (Cy.kept d e now)) ++ ([y].filter (Cy.kept d e now)).flatMap mozLine := fun h => by simp [h]
          by_cases hk1 : d = false ∧ y.discard = true
          · obtain ⟨rfl, hd⟩ := hk1
            simp only [bind_run, pure_run, ite_run, joined, a3, a5, a8, hd, Bool.not_false, ite_true]
            exact fin _ (skip (by simp [Cy.kept, hd]))
          by_cases hk2 : e = false ∧ y.old now = true
          · obtain ⟨rfl, ho⟩ := hk2
            cases d <;> cases hd : y.discard <;> first
              | exact absurd (And.intro (rfl : false = false) hd) hk1
              | (simp only [bind_run, pure_run, ite_run, joined, a3, a4, a5, a8, hd, ho, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
                 exact fin _ (skip (by simp [Cy.kept, ho])))
          have hk : Cy.kept d e now y = true := by
            unfold Cy.kept; cases d <;> cases e <;> cases hd : y.discard <;> cases ho : y.old now <;> simp_all
          have g1 : ∀ s : Mz, (if (!d) = true then ((Except.ok y.discard : Except V Bool), s) else (.ok false, s)) = (.ok false, s) := by
            intro s; cases d <;> cases hd : y.discard <;> first | rfl | exact absurd (And.intro (rfl : false = false) hd) hk1
          have g2 : ∀ s : Mz, (if (!e) = true then ((Except.ok (y.old now) : Except V Bool), s) else (.ok false, s)) = (.ok false, s) := by
            intro s; cases e <;> cases hd : y.old now <;> first | rfl | exact absurd (And.intro (rfl : false = false) hd) hk2
          have b3' : ∀ a s, (Wmz n k now).call "_.startswith(_)" [.str a, .str (cs ".")] s = (.ok (.bool (decide (a.head? = some 46))), s) := b3
          have n1 : (Wmz n k now).isNone V.none = true := id rfl
          have n2 : ∀ t, (Wmz n k now).isNone (.str t) = false := fun _ => id rfl
          have n3 : ∀ t, (Wmz n k now).isNone (.int t) = false := fun _ => id rfl
          have w10 : cs "\n" = [10] := rfl
          have hl : ([y].filter (Cy.kept d e now)).flatMap mozLine = mozLine y := by simp [hk]
          rw [hl] at fin
          cases hs : y.secure <;> cases hdt : decide (y.domain.head? = some 46) <;> cases hx : y.expires <;> cases hv : y.value <;> cases hh : decide (cs "HTTPOnly" ∈ y.rest.map Prod.fst) <;>
            simp only [bind_run, pure_run, ite_run, joined, do_, a3, a4, g1, g2, b3', n1, n2, n3, w10, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7', b8, b9, e1, c6, d5, d7, oS, oI, hs, hdt, hx, hv, hh, Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;>
            exact fin _ (by
              simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hh
              simp only [mozLine, mozFields, hs, hdt, hx, hv, hh, yes, ite_true, ite_false, Bool.false_eq_true, Option.getD_none, Option.getD_some, List.nil_append, List.append_assoc] <;> rfl)
      · rintro _ g ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | cons _ _ => cases h1
        | nil => simp only [List.append_nil] at h3; rw [h3]
    subst key
    simp only [c5, pure_run]
    exact ⟨_, rfl, rfl, rfl⟩
end PyLean.CoreLibs.ValMod.Ja
