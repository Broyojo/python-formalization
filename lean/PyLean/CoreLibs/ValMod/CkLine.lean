import PyLean.CoreLibs.ValMod.CkJar2
import PyLean.CoreLibs.NetMod.CjFiles
import PyLean.CoreLibs.ValMod.Stamps

/-! `CookieJar._cookie_attrs`, `lwp_cookie_str`, Lib/http/cookiejar.py:1311-1368, 1847-1873 -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT escq showP joinText pV lV)

/-- A cookie as `Cookie()` makes it of texts: the version and the expiry are ints -/
structure Cy where
  version : Int := 0
  name : T
  value : Option T
  port : Option T := none
  portSpec : Bool := false
  domain : T
  domainSpec : Bool := false
  domainDot : Bool := false
  path : T
  pathSpec : Bool := false
  secure : Bool := false
  expires : Option Int := none
  discard : Bool := false
  comment : Option T := none
  commentUrl : Option T := none
  rest : List (T × Option T) := []
def oS : Option T → V | some t => .str t | none => .none
def oI : Option Int → V | some t => .int t | none => .none
def Cy.kook (c : Cy) : Kook := ⟨cs "Cookie", .int c.version, .str c.name, oS c.value, oS c.port, .bool c.portSpec, .str c.domain, .bool c.domainSpec, .bool c.domainDot, .str c.path, .bool c.pathSpec, .bool c.secure, oI c.expires, .bool c.discard, oS c.comment, oS c.commentUrl, dictV oS c.rest, .bool false⟩
abbrev Cy.v (c : Cy) : V := c.kook.v
/-- A list that a body fills, and the items that are left -/
structure Fi where
  todo : List V
  out : List V
/-- An `if` that puts one more item in the list -/
theorem ite_app (c : Bool) (t : List V) (h : List V) (x : V) : (if c = true then ((Except.ok () : Except V Unit), (⟨t, h ++ [x]⟩ : Fi)) else (Except.ok (), ⟨t, h⟩)) = (Except.ok (), ⟨t, h ++ if c = true then [x] else []⟩) := by cases c <;> simp

/-! ### _cookie_attrs -/

/-- `\w` -/
def isWord (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
def pathLen (v : V) : Nat := match v with | .obj _ l => (match look "path" l with | some (.str t) => t.length | _ => 0) | _ => 0
def caT (m : String) (a : List V) : Option (M Fi V V) := match m, a with
  | "[]", [] => some fun s => (.ok (.name "attrs"), { s with out := [] })
  | "_.sort(key=_, reverse=_)", [.lst l, .clo "lambda a: len(a.path)" [], .bool true] => some fun s => (.ok .none, { s with todo := l.mergeSort fun a b => decide (pathLen b ≤ pathLen a) })
  | "iter(_)", [.lst _] => some fun s => (.ok (.name "it"), s)
  | "_.search(_)", [.name "non_word_re", .str t] => some (pure (match t.find? (!isWord ·) with | some c => .mat t 0 0 [.str [c]] | none => .none))
  | "_.sub(_, _)", [.name "quote_re", _, .str t] => some (pure (.str (escq t)))
  | "'$Version=%s' % _", [.int i] => some (pure (.str (cs "$Version=" ++ cs (toString i))))
  | "'%s=%s' % (_, _)", [.str a, .str b] => some (pure (.str (a ++ 61 :: b)))
  | "'$Path=\"%s\"' % _", [.str a] => some (pure (.str (cs "$Path=\"" ++ a ++ [34])))
  | "'$Domain=\"%s\"' % _", [.str a] => some (pure (.str (cs "$Domain=\"" ++ a ++ [34])))
  | "'=\"%s\"' % _", [.str a] => some (pure (.str (61 :: 34 :: a ++ [34])))
  | "_.append(_)", [.name "attrs", v] => some fun s => (.ok .none, { s with out := s.out ++ [v] })
  | m, a => txt m a
def Wca : World Fi V := { vW caT cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
def selfC : V := .obj "CookieJar" [("non_word_re", .name "non_word_re"), ("quote_re", .name "quote_re")]
/-- What the header says of a cookie: its name and value, and for a version above 0 the path, the domain and the port as they were given -/
def attrsOf (c : Cy) : List T :=
  [match c.value with | none => c.name | some v => c.name ++ 61 :: (if (0 < c.version ∧ v.any (!isWord ·) = true) then escq v else v)] ++
  (if 0 < c.version then
    (if c.pathSpec = true then [cs "$Path=\"" ++ c.path ++ [34]] else []) ++
    (if c.domain.head? = some 46 then [cs "$Domain=\"" ++ (if c.domainDot = true then c.domain else c.domain.tail) ++ [34]] else []) ++
    (match c.port with | none => [] | some p => [if c.portSpec = true then cs "$Port=\"" ++ p ++ [34] else cs "$Port"])
  else [])
/-- The cookies with the longest path first, those with paths of the same length in their old order -/
def byPath (l : List Cy) : List Cy := l.mergeSort fun a b => decide (b.path.length ≤ a.path.length)
def headerOf (l : List Cy) : List T := (match (byPath l).head? with | some c => if 0 < c.version then [cs "$Version=" ++ cs (toString c.version)] else [] | none => []) ++ (byPath l).flatMap attrsOf
/-- `byPath` is a sort that keeps the order of the equal ones. -/
theorem byPath_is (l : List Cy) : (byPath l).Perm l ∧ (byPath l).Pairwise (fun a b => b.path.length ≤ a.path.length) ∧ ∀ k, (byPath l).filter (fun c => c.path.length = k) = l.filter (fun c => c.path.length = k) := by
  have tr : ∀ a b c : Cy, decide (b.path.length ≤ a.path.length) = true → decide (c.path.length ≤ b.path.length) = true → decide (c.path.length ≤ a.path.length) = true := by intro a b c h1 h2; simp at *; omega
  have to : ∀ a b : Cy, (decide (b.path.length ≤ a.path.length) || decide (a.path.length ≤ b.path.length)) = true := by intro a b; simp; omega
  have hp := List.mergeSort_perm l fun a b => decide (b.path.length ≤ a.path.length)
  refine ⟨hp, ?_, fun k => ?_⟩
  · have := List.pairwise_mergeSort (le := fun a b : Cy => decide (b.path.length ≤ a.path.length)) tr to l
    exact this.imp fun h => by simpa using h
  · have h1 : (l.filter fun c => c.path.length = k).Pairwise fun a b => decide (b.path.length ≤ a.path.length) = true := by
      rw [List.pairwise_iff_forall_sublist]
      intro a b h
      have ha := (List.mem_filter.1 (h.subset (by simp : a ∈ [a, b]))).2
      have hb := (List.mem_filter.1 (h.subset (by simp : b ∈ [a, b]))).2
      simp at *; omega
    have h2 := List.sublist_mergeSort (le := fun a b : Cy => decide (b.path.length ≤ a.path.length)) tr to h1 List.filter_sublist
    have h3 := h2.filter fun c => decide (c.path.length = k)
    rw [List.filter_filter] at h3
    simp only [Bool.and_self] at h3
    exact (h3.eq_of_length ((hp.filter _).length_eq).symm).symm
theorem isPre (t : T) (c : Nat) : ([c] : T).isPrefixOf t = decide (t.head? = some c) := by
  cases t with
  | nil => rfl
  | cons d t => show (c == d && _) = _; rw [Bool.eq_iff_iff]; simp only [List.isPrefixOf, Bool.and_true, beq_iff_eq, List.head?_cons, Option.some.injEq, decide_eq_true_eq]; exact eq_comm
set_option maxHeartbeats 8000000 in
theorem cookieAttrs_v (n : Nat) (l : List Cy) (hn : l.length < n) : ∃ s', jarCookieAttrs Wca n (selfC, .lst (l.map Cy.v)) ⟨[], []⟩ = (.ok (.name "attrs"), s') ∧ s'.out = (headerOf l).map .str := by
  have hs : (l.map Cy.v).mergeSort (fun a b => decide (pathLen b ≤ pathLen a)) = (byPath l).map Cy.v := by
    unfold byPath
    exact (List.map_mergeSort (r := fun a b : Cy => decide (b.path.length ≤ a.path.length)) (s := fun a b => decide (pathLen b ≤ pathLen a)) (f := Cy.v) (l := l) (fun _ _ _ _ => rfl)).symm
  have hlen : (byPath l).length = l.length := (byPath_is l).1.length_eq
  unfold headerOf
  generalize byPath l = q at hs hlen
  have a1 : ∀ s, Wca.call "_.sort(key=_, reverse=_)" [.lst (l.map Cy.v), .clo "lambda a: len(a.path)" [], .bool true] s = (.ok .none, { s with todo := q.map Cy.v }) := fun s => by
    show ((Except.ok V.none, (⟨(l.map Cy.v).mergeSort _, s.out⟩ : Fi)) : R Fi) = _; rw [hs]
  have a2 : ∀ s, Wca.call "[]" [] s = (.ok (.name "attrs"), { s with out := [] }) := fun _ => rfl
  have a3 : ∀ v s, Wca.call "_.append(_)" [.name "attrs", v] s = (.ok .none, { s with out := s.out ++ [v] }) := fun _ _ => rfl
  have b1 : ∀ (c : Cy) s, Wca.attr "version" c.v s = (.ok (.int c.version), s) := fun _ _ => rfl
  have b2 : ∀ (c : Cy) s, Wca.attr "value" c.v s = (.ok (oS c.value), s) := fun _ _ => rfl
  have b3 : ∀ (c : Cy) s, Wca.attr "name" c.v s = (.ok (.str c.name), s) := fun _ _ => rfl
  have b4 : ∀ (c : Cy) s, Wca.attr "path_specified" c.v s = (.ok (.bool c.pathSpec), s) := fun _ _ => rfl
  have b5 : ∀ (c : Cy) s, Wca.attr "path" c.v s = (.ok (.str c.path), s) := fun _ _ => rfl
  have b6 : ∀ (c : Cy) s, Wca.attr "domain" c.v s = (.ok (.str c.domain), s) := fun _ _ => rfl
  have b7 : ∀ (c : Cy) s, Wca.attr "domain_initial_dot" c.v s = (.ok (.bool c.domainDot), s) := fun _ _ => rfl
  have b8 : ∀ (c : Cy) s, Wca.attr "port" c.v s = (.ok (oS c.port), s) := fun _ _ => rfl
  have b9 : ∀ (c : Cy) s, Wca.attr "port_specified" c.v s = (.ok (.bool c.portSpec), s) := fun _ _ => rfl
  have c1 : ∀ b s, Wca.truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have c2 : ∀ i j s, Wca.test "_ > _" [.int i, .int j] s = (.ok (decide (i > j)), s) := fun _ _ _ => rfl
  have c3 : ∀ i s, Wca.call "'$Version=%s' % _" [.int i] s = (.ok (.str (cs "$Version=" ++ cs (toString i))), s) := fun _ _ => rfl
  have c4 : ∀ s, Wca.attr "non_word_re" selfC s = (.ok (.name "non_word_re"), s) := fun _ => rfl
  have c5 : ∀ s, Wca.attr "quote_re" selfC s = (.ok (.name "quote_re"), s) := fun _ => rfl
  have c6 : ∀ t s, Wca.call "_.search(_)" [.name "non_word_re", .str t] s = (.ok (match t.find? (!isWord ·) with | some c => .mat t 0 0 [.str [c]] | none => .none), s) := fun _ _ => rfl
  have c7 : ∀ t s, Wca.truth (match List.find? (!isWord ·) t with | some c => V.mat t 0 0 [.str [c]] | none => V.none) s = (.ok (t.any (!isWord ·)), s) := fun t s => by
    have : t.any (!isWord ·) = (t.find? (!isWord ·)).isSome := by rw [Bool.eq_iff_iff, List.find?_isSome]; simp
    rw [this]; cases t.find? (!isWord ·) <;> rfl
  have c8 : ∀ t x s, Wca.call "_.sub(_, _)" [.name "quote_re", x, .str t] s = (.ok (.str (escq t)), s) := fun _ _ _ => rfl
  have c9 : ∀ a b s, Wca.call "'%s=%s' % (_, _)" [.str a, .str b] s = (.ok (.str (a ++ 61 :: b)), s) := fun _ _ _ => rfl
  have d1 : ∀ a s, Wca.call "'$Path=\"%s\"' % _" [.str a] s = (.ok (.str (cs "$Path=\"" ++ a ++ [34])), s) := fun _ _ => rfl
  have d2 : ∀ a s, Wca.call "'$Domain=\"%s\"' % _" [.str a] s = (.ok (.str (cs "$Domain=\"" ++ a ++ [34])), s) := fun _ _ => rfl
  have d3 : ∀ a s, Wca.call "'=\"%s\"' % _" [.str a] s = (.ok (.str (61 :: 34 :: a ++ [34])), s) := fun _ _ => rfl
  have d4 : ∀ a b s, Wca.call "_ + _" [.str a, .str b] s = (.ok (.str (a ++ b)), s) := fun _ _ _ => rfl
  have d5 : ∀ a s, Wca.call "_.startswith(_)" [.str a, Wca.s "."] s = (.ok (.bool (decide (a.head? = some 46))), s) := fun a s => by
    show (Except.ok (V.bool (([46] : T).isPrefixOf a)), s) = _; rw [isPre]
  have d6 : ∀ a s, Wca.call "_[_:]" [.str a, .int 1] s = (.ok (.str a.tail), s) := fun a s => by
    show (Except.ok (V.str (a.drop (bound a.length 1))), s) = _; rw [drop_one]
  have e1 : ∀ v, Wca.isNone v = isNoneV v := fun _ => id rfl
  have e2 : ∀ b, Wca.bool b = .bool b := fun _ => rfl
  have e3 : ∀ b, Wca.int b = .int b := fun _ => rfl
  have e4 : Wca.none = .none := rfl
  unfold jarCookieAttrs
  simp only [bind_run, do_, show Wca.clo "lambda a: len(a.path)" [] = .clo "lambda a: len(a.path)" [] from rfl, e2, a1, a2, pure_run, joined]
  generalize hR : overE Wca n _ _ _ _ _ = R
  let vers : Bool → List Cy → List T := fun b l => match b, l with | false, c :: _ => if 0 < c.version then [cs "$Version=" ++ cs (toString c.version)] else [] | _, _ => []
  have key : (∃ v, R.1 = .ok v) ∧ R.2.out = (vers false q ++ q.flatMap attrsOf).map .str := by
    rw [← hR]
    refine for_rel (G := List V) Wca (.lst (l.map Cy.v)) (.name "it") ⟨q.map Cy.v, []⟩ (fun l g => ⟨l, g⟩) (q.map Cy.v) [] rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l (b : V) g => ∃ ys t, l = ys.map Cy.v ∧ b = .bool t ∧ g ++ (vers t ys ++ ys.flatMap attrsOf).map .str = (vers false q ++ q.flatMap attrsOf).map .str) (fun (r : Except V V) (s : Fi) => (∃ v, r = .ok v) ∧ s.out = (vers false q ++ q.flatMap attrsOf).map .str) ?_ ?_ n (by simp; omega) (V.bool false) ⟨q, false, rfl, rfl, rfl⟩
    · rintro _ g x r ⟨ys, t, h1, rfl, h3⟩
      cases ys with
      | nil => cases h1
      | cons c ys =>
        injection h1 with h1 h2; subst h1 h2
        have fin : ∀ (g' : List V) (b : V), b = .bool true → g' = g ++ (vers t (c :: ys)).map .str ++ (attrsOf c).map .str → ∃ g'', (⟨ys.map Cy.v, g'⟩ : Fi) = ⟨ys.map Cy.v, g''⟩ ∧ ∃ ys' t, ys.map Cy.v = ys'.map Cy.v ∧ b = .bool t ∧ g'' ++ (vers t ys' ++ ys'.flatMap attrsOf).map .str = (vers false q ++ q.flatMap attrsOf).map .str := by
          intro g' b hb hg
          refine ⟨g', rfl, ys, true, rfl, hb, ?_⟩
          rw [← h3, hg, List.flatMap_cons]
          show _ ++ List.map V.str ([] ++ _) = _
          simp
        by_cases hv : 0 < c.version
        · have hv1 : decide (c.version > 0) = true := decide_eq_true hv
          have hvs : vers t (c :: ys) = if t = true then [] else [cs "$Version=" ++ cs (toString c.version)] := by cases t <;> simp [vers, hv]
          obtain ⟨nw, hnw⟩ : ∃ nw, (c.value.getD []).any (!isWord ·) = nw := ⟨_, rfl⟩
          obtain ⟨hd, hhd⟩ : ∃ hd, decide (c.domain.head? = some 46) = hd := ⟨_, rfl⟩
          cases hval : c.value with
          | none =>
            cases t <;> cases hd <;> cases hdot : c.domainDot <;> cases hport : c.port <;> cases hps : c.portSpec <;> cases hpa : c.pathSpec <;>
            simp only [bind_run, pure_run, ite_run, joined, do_, a3, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c9, d1, d2, d3, d4, d5, d6, e1, e2, e3, e4, hv1, hval, hport, hdot, hps, hpa, hhd, oS, isNoneV, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;>
            exact fin _ _ rfl (by rw [hvs]; simp at hhd; simp [attrsOf, hv, hval, hport, hdot, hps, hpa, hhd, show cs "$Port=\"" = cs "$Port" ++ [61, 34] from rfl, show Wca.s "$Port" = .str (cs "$Port") from rfl])
          | some v =>
            rw [hval] at hnw
            have hnw : v.any (!isWord ·) = nw := hnw
            cases t <;> cases hd <;> cases hdot : c.domainDot <;> cases hport : c.port <;> cases hps : c.portSpec <;> cases hpa : c.pathSpec <;> cases nw <;>
            simp only [bind_run, pure_run, ite_run, joined, do_, a3, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4, d5, d6, e1, e2, e3, e4, hv1, hval, hport, hdot, hps, hpa, hhd, hnw, oS, isNoneV, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;>
            exact fin _ _ rfl (by rw [hvs]; simp at hhd; simp only [attrsOf, hval, hnw]; simp [hv, hport, hdot, hps, hpa, hhd, show cs "$Port=\"" = cs "$Port" ++ [61, 34] from rfl, show Wca.s "$Port" = .str (cs "$Port") from rfl])
        · have hv1 : decide (c.version > 0) = false := decide_eq_false hv
          have hvs : vers t (c :: ys) = [] := by cases t <;> simp [vers, hv]
          cases t <;> cases hval : c.value <;>
          simp only [bind_run, pure_run, ite_run, joined, do_, a3, b1, b2, b3, c1, c2, c4, c6, c7, c9, e1, e2, e3, e4, hv1, hval, oS, isNoneV, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, ite_self] <;>
          exact fin _ _ rfl (by rw [hvs]; simp [attrsOf, hv, hval])
    · rintro _ g ⟨ys, t, h1, rfl, h3⟩
      cases ys with
      | cons _ _ => cases h1
      | nil => exact ⟨⟨_, rfl⟩, by rw [← h3]; cases t <;> simp [vers]⟩
  rcases R with ⟨r, s⟩
  obtain ⟨⟨v, h1⟩, h2⟩ := key
  dsimp only at h1 h2; subst h1
  refine ⟨s, rfl, ?_⟩
  rw [h2]; cases q <;> rfl
end PyLean.CoreLibs.ValMod.Ja
