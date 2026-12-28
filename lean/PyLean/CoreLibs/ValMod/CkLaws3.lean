import PyLean.CoreLibs.ValMod.CkLaws2

/-! Statements about the texts of cookies in a header and in the two files, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)
open Wo

/-! ### The parts of the header Cookie -/

def attrsF (n : Nat) (v : V) : Except V V := match jarCookieAttrs Wca n (selfC, v) ⟨[], []⟩ with | (.ok (.name "attrs"), s) => .ok (.lst s.out) | (.ok _, _) => .error .none | (.error e, _) => .error e
/-- `q` has the cookies of `l`, those with longer paths first; the cookies whose paths have the same length are in the order of `l`. -/
def ByPath (l q : List Cy) : Prop := q.Perm l ∧ q.Pairwise (fun a b => b.path.length ≤ a.path.length) ∧ ∀ k, q.filter (fun c => c.path.length = k) = l.filter (fun c => c.path.length = k)
/-- `$Version` of the first of them if it is above 0, and then the parts of each -/
def AttrsLaw (f : Nat → V → Except V V) : Prop := ∀ (l : List Cy) n, l.length < n → ∃ q, ByPath l q ∧ f n (.lst (l.map Cy.v)) = .ok (.lst (((match q.head? with | some c => if 0 < c.version then [cs "$Version=" ++ cs (toString c.version)] else [] | none => []) ++ q.flatMap attrsOf).map .str))

/-! ### The file of LWPCookieJar -/

def lwpF (n : Nat) (v : V) : Except V V := (lwpCookieStr (Wlw n) n v ⟨[], []⟩).1
def asF (n k : Nat) (now : Int) (j : V) (d e : Bool) : Except V V := (lwpAsStr (Was n k now) n (j, some (.bool d), some (.bool e)) ⟨[], []⟩).1
/-- `iso` writes the time of a stamp of the years 1 to 9999 as `YYYY-MM-DD HH:MM:SSZ`, by the calendar of the project. -/
def Iso (iso : Int → T) : Prop := ∀ i, InYears i → ∃ y m d h mi s, Moment i y m d h mi s ∧ iso i = isoText y m d h mi s
/-- The text that `time2isoz` gives for the float of a stamp -/
def isoF (i : Int) : T := match (time2isoz (Wn 0) (some (.flt i)) ()).1 with | .ok (.str t) => t | _ => []
theorem iso_v {i : Int} (hi : InYears i) : (time2isoz (Wn 0) (some (.flt i)) ()).1 = .ok (.str (isoF i)) ∧ ∃ y m d h mi s, Moment i y m d h mi s ∧ isoF i = isoText y m d h mi s := by
  obtain ⟨y, m, d, h, mi, s, hm, h1⟩ := time2isoz_v 0 () (.flt i) i rfl hi
  have : isoF i = isoText y m d h mi s := by unfold isoF; rw [h1]
  exact ⟨by rw [this, h1], y, m, d, h, mi, s, hm, this⟩
theorem iso_ok : Iso isoF := fun _ hi => (iso_v hi).2
/-- A cookie as `Cookie()` makes it: the names in `rest`, a dict, are different; and `time2isoz` can write its expiry. -/
def Cy.Good (c : Cy) : Prop := (c.rest.map Prod.fst).Nodup ∧ ∀ i, c.expires = some i → InYears i
def LwpLaw (iso : Int → T) (f : Nat → V → Except V V) : Prop := ∀ c : Cy, c.Good → ∀ n, c.rest.length < n → (lwpPairs iso c).length < n → f n c.v = .ok (.str (joinText [lwpPairs iso c]))
/-- The jar's cookies are those of `l`. -/
def Of (j : Jar) (l : List Cy) : Prop := j.all.map (·.2.2) = l.map Cy.kook
def AsLaw (iso : Int → T) (f : Nat → Nat → Int → V → Bool → Bool → Except V V) : Prop := ∀ (j : Jar) (fn : Option T) (l : List Cy), Of j l → (∀ c ∈ l, c.Good) → ∀ now, ∃ N, ∀ k n, N ≤ k → N ≤ n → (∀ c ∈ l, c.rest.length < n ∧ (lwpPairs iso c).length < n) → ∀ d e,
  f n k now (jarF j fn) d e = .ok (.str ((l.filter (Cy.kept d e now)).flatMap fun c => lwpLine iso c ++ [10]))

/-! ### The file of MozillaCookieJar -/

/-- What `save` leaves: the name of the file, its text, and whether it is closed; or the exception -/
def mozF (n k : Nat) (now : Int) (j : V) (fn : Option T) (d e : Bool) : Except V (T × T × Bool) := match mozSave (Wmz n k now) n (j, some (oS fn), some (.bool d), some (.bool e)) ⟨[], none, false⟩ with
  | (.ok .none, s) => (match s.file with | some (f, t) => .ok (f, t, s.shut) | none => .error .none) | (.ok _, _) => .error .none | (.error e, _) => .error e
def MozLaw (f : Nat → Nat → Int → V → Option T → Bool → Bool → Except V (T × T × Bool)) : Prop := ∀ (now : Int) (j : Jar) (fn0 fn : Option T) (l : List Cy), Of j l → ∃ N, ∀ k n, N ≤ k → N ≤ n → ∀ d e,
  f n k now (jarF j fn0) fn d e = match fn.or fn0 with
    | some name => .ok (name, mozFile (l.filter (Cy.kept d e now)), true)
    | none => .error (bad "ValueError" "a filename was not supplied (nor was the CookieJar instance initialised with one)")
theorem fields_one (d : Nat) (t : T) (h : d ∉ t) : fields d t = [t] := by
  induction t with
  | nil => rfl
  | cons c t ih => simp only [List.mem_cons, not_or] at h; unfold fields; rw [ite_eq_right (Ne.symm h.1), ih h.2]; rfl
theorem fields_app (d : Nat) (t r : T) (h : d ∉ t) : fields d (t ++ d :: r) = t :: fields d r := by
  induction t with
  | nil => show (if d = d then _ else _) = _; rw [ite_eq_left rfl]
  | cons c t ih => simp only [List.mem_cons, not_or] at h; show (if c = d then _ else TextLibs.Url.consHead c (fields d (t ++ d :: r))) = _; rw [ite_eq_right (Ne.symm h.1), ih h.2]; rfl
theorem fields_join (d : Nat) (l : List T) (hl : l ≠ []) (h : ∀ t ∈ l, d ∉ t) : fields d (joinT [d] l) = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih => cases l with
    | nil => exact fields_one d a (h a (by simp))
    | cons b l =>
      rw [joinW_cons _ _ _ (by simp)]
      show fields d (a ++ d :: joinT [d] (b :: l)) = _
      rw [fields_app d a _ (h a (by simp)), ih (by simp) fun t ht => h t (List.mem_cons_of_mem _ ht)]
theorem fields_lines (d : Nat) (l : List T) (h : ∀ t ∈ l, d ∉ t) : fields d (l.flatMap (· ++ [d])) = l ++ [[]] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.append_assoc]; show fields d (a ++ d :: l.flatMap (· ++ [d])) = _; rw [fields_app d a _ (h a (by simp)), ih fun t ht => h t (List.mem_cons_of_mem _ ht)]; rfl
def FileValues : Prop :=
  AttrsLaw attrsF ∧
  (Iso isoF ∧ LwpLaw isoF lwpF ∧ AsLaw isoF asF ∧
    -- the rest of a cookie by its names in the order of code points
    (∀ c : Cy, (c.rest.mergeSort fun a b => tLe a.1 b.1).Perm c.rest) ∧
    -- `split_header_words` reads the pairs back
    ∀ c : Cy, Tokens (lwpPairs isoF c) → ∀ n, 1 < n → (joinText [lwpPairs isoF c]).length < n → splitF n (.lst [.str (joinText [lwpPairs isoF c])]) = .ok (.lst [lV (lwpPairs isoF c)])) ∧
  MozLaw mozF ∧
  -- the lines after the head, cut at the tabs, are the seven fields of each cookie
  ∀ l : List Cy, (∀ c ∈ l, ∀ t ∈ mozFields c, 9 ∉ t ∧ 10 ∉ t) → ∃ r, mozFile l = mozHead ++ r ∧ fields 10 r = l.map (fun c => joinT [9] (mozFields c)) ++ [[]] ∧ ∀ c ∈ l, fields 9 (joinT [9] (mozFields c)) = mozFields c
theorem not_mem_join (c d : Nat) (hd : c ≠ d) (l : List T) (h : ∀ t ∈ l, c ∉ t) : c ∉ joinT [d] l := by
  induction l with
  | nil => intro h'; cases h'
  | cons a l ih => cases l with
    | nil => exact h a (by simp)
    | cons b l =>
      rw [joinW_cons _ _ _ (by simp)]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨h a (by simp), hd, ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
theorem fileValues_proven : FileValues := by
  refine ⟨fun l n hn => ⟨byPath l, byPath_is l, ?_⟩, ⟨iso_ok, ?_, ?_, fun c => List.mergeSort_perm _ _, ?_⟩, ?_, ?_⟩
  · obtain ⟨s', h1, h2⟩ := cookieAttrs_v n l hn
    unfold attrsF; rw [h1]; simp only [h2]; rfl
  · intro c hc n h1 h2
    obtain ⟨s', h⟩ := lwpStr_v isoF n c hc.1 h1 h2 fun i hi _ => (iso_v (hc.2 i hi)).1
    unfold lwpF; rw [h]
  · intro j fn l hl hg now
    obtain ⟨N, h⟩ := asLwp_v isoF now j fn l hl
    refine ⟨N, fun k n hk hn hs d e => ?_⟩
    obtain ⟨s', h⟩ := h k n hk hn (fun c hc => ⟨(hg c hc).1, (hs c hc).1, (hs c hc).2, fun i hi _ => (iso_v ((hg c hc).2 i hi)).1⟩) d e ⟨[], []⟩
    unfold asF; rw [h]
  · intro c hc n h1 h2
    have := back_of split_law [lwpPairs _ c] (by simpa using hc) n h1 h2
    rw [this]
    have h3 : lwpPairs isoF c ≠ [] := by simp [lwpPairs]
    rw [List.filter_cons_of_pos (by simpa using h3)]; rfl
  · intro now j fn0 fn l hl
    obtain ⟨N, h⟩ := mozSave_v now j fn0 fn l hl
    refine ⟨N, fun k n hk hn d e => ?_⟩
    have := h k n hk hn d e ⟨[], none, false⟩
    unfold mozF
    cases hf : fn.or fn0 with
    | none => rw [hf] at this; dsimp only at this; rw [this]
    | some f => rw [hf] at this; obtain ⟨s', h1, h2, h3⟩ := this; rw [h1]; simp only [h2, h3]
  · intro l hl
    refine ⟨l.flatMap mozLine, rfl, ?_, fun c hc => fields_join 9 _ (by simp [mozFields]) fun t ht => (hl c hc t ht).1⟩
    have : l.flatMap mozLine = (l.map fun c => joinT [9] (mozFields c)).flatMap (· ++ [10]) := by rw [List.flatMap_map]; rfl
    rw [this]
    exact fields_lines 10 _ fun t ht => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      exact not_mem_join 10 9 (by decide) _ fun t ht => (hl c hc t ht).2

/-! ### Wrong functions -/

/-- The list of texts of a result -/
def textsO (r : Except V V) : Option (List T) := match r with | .ok (.lst l) => some (l.map fun v => match v with | .str t => t | _ => []) | _ => none
theorem texts_of (l : List T) : textsO (.ok (.lst (l.map .str))) = some l := by simp [textsO, List.map_map, Function.comp_def]
/-- A cookie back from its value -/
def cyOf (v : V) : Cy := match v with
  | .obj _ l =>
    let t (n : String) : T := match look n l with | some (.str t) => t | _ => []
    let o (n : String) : Option T := match look n l with | some (.str t) => some t | _ => none
    let b (n : String) : Bool := match look n l with | some (.bool b) => b | _ => false
    let i (n : String) : Option Int := match look n l with | some (.int i) => some i | _ => none
    ⟨(i "version").getD 0, t "name", o "value", o "port", b "port_specified", t "domain", b "domain_specified", b "domain_initial_dot", t "path", b "path_specified", b "secure", i "expires", b "discard", o "comment", o "comment_url",
      match look "_rest" l with | some (.dct r) => r.map fun p => (match p.1 with | .str t => t | _ => [], match p.2 with | .str t => some t | _ => none) | _ => []⟩
  | _ => ck "" "" "" ""
def onCys (f : List Cy → List T) (_ : Nat) (v : V) : Except V V := match v with | .lst l => .ok (.lst ((f (l.map cyOf)).map .str)) | _ => .error .none
/-- The parts with another reading of one cookie, `one`, in the order `ord` -/
def attrsBad (ord : List Cy → List Cy) (one : Cy → List T) (l : List Cy) : List T := (match (ord l).head? with | some c => if 0 < c.version then [cs "$Version=" ++ cs (toString c.version)] else [] | none => []) ++ (ord l).flatMap one
theorem attrs_one (f : List Cy → List T) (c : Cy) (h : f [cyOf c.v] ≠ (if 0 < c.version then [cs "$Version=" ++ cs (toString c.version)] else []) ++ attrsOf c) : ¬AttrsLaw (onCys f) := by
  intro hf
  obtain ⟨q, hq, h1⟩ := hf [c] 9 (by simp)
  rw [List.perm_singleton.1 hq.1] at h1
  have := congrArg textsO h1
  rw [texts_of] at this
  unfold onCys at this
  rw [show ([c].map Cy.v) = [c.v] from rfl] at this
  simp only [List.map_cons, List.map_nil] at this
  rw [texts_of] at this
  injection this with this
  exact h (by simpa using this)
def c1 : Cy := { ck ".a.b" "/p" "x" "a b" with version := 1, domainDot := false, pathSpec := true, port := some (cs "80"), portSpec := true }
/-- The dot that the library put before the domain is sent too. -/
theorem attrs_w1 : ¬AttrsLaw (onCys (attrsBad id fun c => attrsOf { c with domainDot := true })) := attrs_one _ c1 (by decide)
/-- The path is sent also if the server did not give one. -/
theorem attrs_w2 : ¬AttrsLaw (onCys (attrsBad id fun c => attrsOf { c with pathSpec := true })) := attrs_one _ { c1 with pathSpec := false } (by decide)
/-- The port, whether it was given or not -/
theorem attrs_w3 : ¬AttrsLaw (onCys (attrsBad id fun c => attrsOf { c with portSpec := true })) := attrs_one _ { c1 with portSpec := false } (by decide)
/-- The attributes for a cookie of version 0 -/
theorem attrs_w4 : ¬AttrsLaw (onCys (attrsBad id fun c => attrsOf { c with version := 1 })) := attrs_one _ { c1 with version := 0 } (by decide)
/-- In the order of the jar -/
theorem attrs_w5 : ¬AttrsLaw (onCys (attrsBad id attrsOf)) := by
  intro hf
  obtain ⟨q, ⟨h1, h2, _⟩, h3⟩ := hf [ck "a" "/" "x" "1", ck "a" "/long" "y" "2"] 9 (by simp)
  have hq : q.head? = some (ck "a" "/long" "y" "2") := by
    cases q with
    | nil => exact absurd h1.length_eq (by decide)
    | cons a q =>
      have ha := h1.subset (List.mem_cons_self)
      have hb := h1.symm.subset (List.mem_cons_of_mem (ck "a" "/" "x" "1") (List.mem_cons_self (a := ck "a" "/long" "y" "2") (l := [])))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl
      · rcases hb with hb | hb
        · exact absurd (congrArg Cy.path hb) (by decide)
        · exact absurd ((List.pairwise_cons.1 h2).1 _ hb) (by decide)
      · rfl
  cases q with
  | nil => cases hq
  | cons a q =>
    injection hq with hq; subst hq
    have := congrArg textsO h3
    rw [texts_of] at this
    have : some (cs "x=1") = some (cs "y=2") := congrArg (fun o => o.bind fun l : List T => l.head?) this
    exact absurd this (by decide)

def onCy (f : Cy → T) (_ : Nat) (v : V) : Except V V := .ok (.str (f (cyOf v)))
/-- The pairs of a cookie with at most one name in `rest`, without a sort -/
def pairs0 (iso : Int → T) (c : Cy) : Ps :=
  [(c.name, c.value), (cs "path", some c.path), (cs "domain", some c.domain)] ++ (if c.port.isSome = true then [(cs "port", c.port)] else []) ++ (if c.pathSpec = true then [(cs "path_spec", none)] else []) ++
  (if c.portSpec = true then [(cs "port_spec", none)] else []) ++ (if c.domainDot = true then [(cs "domain_dot", none)] else []) ++ (if c.secure = true then [(cs "secure", none)] else []) ++
  (if c.expires.getD 0 ≠ 0 then [(cs "expires", some (iso (c.expires.getD 0)))] else []) ++ (if c.discard = true then [(cs "discard", none)] else []) ++
  (if c.comment.getD [] ≠ [] then [(cs "comment", c.comment)] else []) ++ (if c.commentUrl.getD [] ≠ [] then [(cs "commenturl", c.commentUrl)] else []) ++
  c.rest.map (fun p => (p.1, some (p.2.getD (cs "None")))) ++ [(cs "version", some (cs (toString c.version)))]
theorem pairs0_is (iso : Int → T) (c : Cy) (h : c.rest.length ≤ 1) : lwpPairs iso c = pairs0 iso c := by
  have : (c.rest.mergeSort fun a b => tLe a.1 b.1) = c.rest := by
    cases hr : c.rest with
    | nil => simp
    | cons a l => rw [hr] at h; cases l with
      | nil => simp
      | cons b l => simp at h
  unfold lwpPairs pairs0; rw [this]
theorem years0 : InYears 0 := by unfold InYears; rw [epoch_is]; decide
theorem years100 : InYears 100 := by unfold InYears; rw [epoch_is]; decide
theorem lwp_no (f : Cy → T) (c : Cy) (hc : c.rest.length ≤ 1) (he : c.expires = none ∨ c.expires = some 0) (h : f (cyOf c.v) ≠ joinText [pairs0 isoF c]) : ¬LwpLaw isoF (onCy f) := by
  intro hf
  have h1 : c.Good := ⟨by
    cases hr : c.rest with
    | nil => exact List.nodup_nil
    | cons a l => rw [hr] at hc; cases l with
      | nil => simp
      | cons b l => simp at hc, by intro i hi; rcases he with he | he <;> rw [he] at hi <;> cases hi; exact years0⟩
  have := hf c h1 (c.rest.length + (lwpPairs isoF c).length + 1) (by omega) (by omega)
  injection this with this; injection this with this
  rw [pairs0_is _ _ hc] at this
  exact h this
def c2 : Cy := { ck "a" "/p" "x" "a b" with rest := [(cs "HttpOnly", none)], pathSpec := true }
/-- An attribute without a value as a name alone; the library writes the text None. -/
theorem lwp_w1 : ¬LwpLaw isoF (onCy fun c => joinText [(pairs0 isoF { c with rest := [] }).dropLast ++ c.rest ++ [(cs "version", some (cs (toString c.version)))]]) := lwp_no _ c2 (by decide) (.inl rfl) (by decide)
/-- Without `path_spec` -/
theorem lwp_w2 : ¬LwpLaw isoF (onCy fun c => joinText [pairs0 isoF { c with pathSpec := false }]) := lwp_no _ c2 (by decide) (.inl rfl) (by decide)
/-- An expiry of 0 is written as the first second of 1970; the library leaves it out. -/
theorem lwp_w3 : ¬LwpLaw isoF (onCy fun c => joinText [(pairs0 isoF { c with expires := none }).dropLast ++ (match c.expires with | some _ => [(cs "expires", some (cs "1970-01-01 00:00:00Z"))] | none => []) ++ [(cs "version", some (cs (toString c.version)))]]) :=
  lwp_no _ { c2 with expires := some 0 } (by decide) (.inr rfl) (by decide)
/-- The version only if it is above 0 -/
theorem lwp_w4 : ¬LwpLaw isoF (onCy fun c => joinText [if c.version = 0 then (pairs0 isoF c).dropLast else pairs0 isoF c]) := lwp_no _ c2 (by decide) (.inl rfl) (by decide)

/-- The cookies of a jar from its value -/
def cysOf (j : V) : List Cy := (allV j).map fun x => cyOf x.2.2
/-- A cookie to keep, one to discard, and one that expires at the second 100 -/
def l3 : List Cy := [ck ".a" "/" "x" "1", { ck ".a" "/" "y" "2" with discard := true }, { ck ".a" "/" "z" "3" with expires := some 100 }, { ck ".a" "/" "n" "" with value := none, rest := [(cs "HTTPOnly", some [])] }]
def jarC (l : List Cy) : Jar := [(cs ".a", [(cs "/", l.map fun c => (c.name, c.kook))])]
theorem jarC_of (l : List Cy) : Of (jarC l) l := by simp [Of, Jar.all, jarC, List.map_map, Function.comp_def]
theorem bound {α : Type} (g : α → Nat) (l : List α) : ∃ M, ∀ x ∈ l, g x < M := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨M, h⟩ := ih
    refine ⟨M + g a + 1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h x hx; omega
/-- The file by a function of the cookies, of the two flags and of the time -/
def onJar (f : Bool → Bool → Int → List Cy → T) (_ _ : Nat) (now : Int) (j : V) (d e : Bool) : Except V V := .ok (.str (f d e now (cysOf j)))
def line0 (c : Cy) : T := cs "Set-Cookie3: " ++ joinText [pairs0 isoF c]
theorem lines0 (l : List Cy) (hl : ∀ c ∈ l, c.rest.length ≤ 1) : (l.flatMap fun c => lwpLine isoF c ++ [10]) = l.flatMap fun c => line0 c ++ [10] := by
  have h : ∀ c ∈ l, lwpLine isoF c = line0 c := fun c hc => congrArg (fun p => cs "Set-Cookie3: " ++ joinText [p]) (pairs0_is isoF c (hl c hc))
  have g : ∀ (f g : Cy → T) (l : List Cy), (∀ c ∈ l, f c = g c) → (l.flatMap fun c => f c ++ [10]) = l.flatMap fun c => g c ++ [10] := by
    intro f g l
    induction l with
    | nil => intro _; rfl
    | cons a l ih => intro h; rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
  exact g _ _ l h
theorem as_no (f : Bool → Bool → Int → List Cy → T) (l : List Cy) (d e : Bool) (now : Int) (hr : ∀ c ∈ l, c.rest.length ≤ 1) (hx : ∀ c ∈ l, c.expires = none ∨ c.expires = some 100)
    (h : f d e now (cysOf (jarF (jarC l) none)) ≠ (l.filter (Cy.kept d e now)).flatMap fun c => line0 c ++ [10]) : ¬AsLaw isoF (onJar f) := by
  intro hf
  obtain ⟨N, hN⟩ := hf (jarC l) none l (jarC_of l) (by
    intro c hc
    refine ⟨?_, ?_⟩
    · have h1 := hr c hc
      cases hq : c.rest with
      | nil => exact List.nodup_nil
      | cons a r => rw [hq] at h1; cases r with
        | nil => simp
        | cons b r => simp at h1
    · intro i hi
      rcases hx c hc with h | h <;> rw [h] at hi <;> cases hi
      exact years100) now
  obtain ⟨M, hM⟩ := bound (fun c => c.rest.length + (lwpPairs isoF c).length) l
  have := hN N (N + M) (Nat.le_refl _) (Nat.le_add_right _ _) (fun c hc => by have : c.rest.length + (lwpPairs isoF c).length < M := hM c hc; omega) d e
  injection this with this; injection this with this
  exact h (this.trans (lines0 _ fun c hc => hr c (List.mem_filter.1 hc).1))
/-- The two flags the wrong way round -/
theorem as_w1 : ¬AsLaw isoF (onJar fun d e now l => (l.filter (Cy.kept e d now)).flatMap fun c => line0 c ++ [10]) := as_no _ l3 true false 1000 (by decide) (by decide) (by decide)
/-- No line end after the last cookie -/
theorem as_w2 : ¬AsLaw isoF (onJar fun d e now l => joinT [10] ((l.filter (Cy.kept d e now)).map line0)) := as_no _ l3 false false 1000 (by decide) (by decide) (by decide)
/-- A cookie that expires in this second is still written. -/
theorem as_w3 : ¬AsLaw isoF (onJar fun d e now l => (l.filter (Cy.kept d e (now - 1))).flatMap fun c => line0 c ++ [10]) :=
  as_no _ [{ ck ".a" "/" "z" "3" with expires := some 100 }] false false 100 (by decide) (by decide) (by intro h; exact absurd (congrArg List.head? h) (by decide))
/-- The lines without their name -/
theorem as_w4 : ¬AsLaw isoF (onJar fun d e now l => (l.filter (Cy.kept d e now)).flatMap fun c => joinText [pairs0 isoF c] ++ [10]) := as_no _ l3 false false 1000 (by decide) (by decide) (by decide)

/-- `save` by a function of the cookies, of the two flags and of the time, and the choice of the name -/
def onMoz (name : Option T → Option T → Option T) (f : Bool → Bool → Int → List Cy → T) (_ _ : Nat) (now : Int) (j : V) (fn : Option T) (d e : Bool) : Except V (T × T × Bool) :=
  match name fn (match j with | .obj _ l => (match look "filename" l with | some (.str t) => some t | _ => none) | _ => none) with
  | some n => .ok (n, f d e now (cysOf j), true)
  | none => .error (bad "ValueError" "a filename was not supplied (nor was the CookieJar instance initialised with one)")
theorem moz_no (name : Option T → Option T → Option T) (f : Bool → Bool → Int → List Cy → T) (d e : Bool) (now : Int)
    (h : (match onMoz name f 0 0 now (jarF (jarC l3) (some (cs "own"))) (some (cs "f")) d e with | .ok (n, t, _) => some (n, t) | _ => none) ≠ some (cs "f", mozFile (l3.filter (Cy.kept d e now)))) : ¬MozLaw (onMoz name f) := by
  intro hf
  obtain ⟨N, hN⟩ := hf now (jarC l3) (some (cs "own")) (some (cs "f")) l3 (jarC_of l3)
  have := hN N N (Nat.le_refl _) (Nat.le_refl _) d e
  exact h (congrArg (fun r : Except V (T × T × Bool) => match r with | .ok (n, t, _) => some (n, t) | _ => none) this)
def mozBad (one : Cy → List T) (d e : Bool) (now : Int) (l : List Cy) : T := mozHead ++ (l.filter (Cy.kept d e now)).flatMap fun c => joinT [9] (one c) ++ [10]
set_option maxRecDepth 8000 in
/-- The own name of the jar before the one that is given -/
theorem moz_w1 : ¬MozLaw (onMoz (fun a b => b.or a) (mozBad mozFields)) := moz_no _ _ false false 1000 (by decide)
set_option maxRecDepth 8000 in
/-- A cookie without a value with its name in the place of the name -/
theorem moz_w2 : ¬MozLaw (onMoz (fun a b => a.or b) (mozBad fun c => (mozFields c).take 5 ++ [c.name, c.value.getD []])) := moz_no _ _ false false 1000 (by decide)
set_option maxRecDepth 8000 in
/-- Without the mark `#HttpOnly_` -/
theorem moz_w3 : ¬MozLaw (onMoz (fun a b => a.or b) (mozBad fun c => mozFields { c with rest := [] })) := moz_no _ _ false false 1000 (by decide)
set_option maxRecDepth 8000 in
/-- 0 for a cookie without an expiry, as other programs write it -/
theorem moz_w4 : ¬MozLaw (onMoz (fun a b => a.or b) (mozBad fun c => mozFields { c with expires := some (c.expires.getD 0) })) := moz_no _ _ false false 1000 (by decide)
set_option maxRecDepth 8000 in
/-- The cookies to discard too -/
theorem moz_w5 : ¬MozLaw (onMoz (fun a b => a.or b) fun _ e now l => mozBad mozFields true e now l) := moz_no _ _ false false 1000 (by decide)
end PyLean.CoreLibs.ValMod.Ja
