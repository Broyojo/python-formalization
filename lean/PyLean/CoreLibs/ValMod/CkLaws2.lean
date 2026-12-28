import PyLean.CoreLibs.ValMod.CkLaws

/-! Statements about a jar and its cookies on actual values, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)
open Wo

/-! ### The cookies of a jar -/

/-- From some fuel on the dict gives all that is no dict in it, from the left. -/
def DeepLaw (f : Nat → Nat → V → Except V V) : Prop := ∀ l o, Holds l o → ∃ N, ∀ k n, N ≤ k → N ≤ n → f n k (.dct l) = .ok (.lst o)
def IterLaw (f : Nat → Nat → V → Except V V) : Prop := ∀ (c : T) (j : Jar), ∃ N, ∀ k n, N ≤ k → N ≤ n → f n k (jarV c j) = .ok (.lst (j.all.map (·.2.2.v)))
def lenF (n k : Nat) (j : V) : Except V V := (jarLen (Wjs n k .ok .ok) n j ⟨[], []⟩).1
def LenLaw (f : Nat → Nat → V → Except V V) : Prop := ∀ (c : T) (j : Jar), ∃ N, ∀ k n, N ≤ k → N ≤ n → f n k (jarV c j) = .ok (.int j.all.length)
/-- `rp` is the body of `Cookie.__repr__` with any `repr` of the values, `st` the body of `Cookie.__str__`. -/
def rpF (q : V → T) (n : Nat) (v : V) : Except V V := (cookieRepr (Wcr q) n v ⟨[], []⟩).1
/-- The text of a cookie has 17 parts, so the fuel 16 of its loop is enough. -/
def reprF (q : V → T) (n k : Nat) (j : V) : Except V V := (jarRepr (Wjs n k (rpF q 16) (rpF q 16)) n j ⟨[], []⟩).1
def strF (st : V → Except V V) (n k : Nat) (j : V) : Except V V := (jarStr (Wjs n k st st) n j ⟨[], []⟩).1
def TextLaw (g : Kook → T) (f : Nat → Nat → V → Except V V) : Prop := ∀ (c : T) (j : Jar), ∃ N, ∀ k n, N ≤ k → N ≤ n → f n k (jarV c j) = .ok (.str (60 :: c ++ 91 :: joinT (cs ", ") (j.all.map fun x => g x.2.2) ++ [93, 62]))
def KookLaw (q : V → T) (f : Nat → V → Except V V) : Prop := ∀ (k : Kook) n, 15 < n → f n k.v = .ok (.str (k.text q))
/-- For `__str__`: any function that gives texts for the cookies of the jar -/
def StrLaw (f : (V → Except V V) → Nat → Nat → V → Except V V) : Prop := ∀ (st : V → Except V V) (g : Kook → T), (∀ k : Kook, st k.v = .ok (.str (g k))) → TextLaw g (f st)
/-- The cookies of the domain that the policy lets through, by domain, path and cookie, in the order of the jar -/
def DomainLaw (f : Nat → Verdict → V → V → Except V V) : Prop := ∀ (p : Verdict) (j : Jar), j.Ok →
  (∀ d ∈ j, ∀ n, d.2.length < n → (∀ q ∈ d.2, q.2.length < n) → f n p (jarP j) (.str d.1) = .ok (.lst ((j.all.filter fun x => decide (x.1 = d.1) && (p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v)).map (·.2.2.v)))) ∧
  ∀ t n, t ∉ j.map Prod.fst → f n p (jarP j) (.str t) = if p.domain t = true then .error (.exc "KeyError" [.str t]) else .ok (.lst [])
def RequestLaw (f : Nat → Verdict → V → Except V V) : Prop := ∀ (p : Verdict) (j : Jar), j.Ok → ∀ n, j.length < n → (∀ d ∈ j, d.2.length < n ∧ ∀ q ∈ d.2, q.2.length < n) →
  f n p (jarP j) = .ok (.lst ((j.all.filter fun x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2.v).map (·.2.2.v)))
def JarValues : Prop := DeepLaw deepV ∧ (∀ l o o', Holds l o → Holds l o' → o = o') ∧ IterLaw jarItems ∧ LenLaw lenF ∧ (∀ q, KookLaw q (rpF q) ∧ TextLaw (Kook.text q) (reprF q)) ∧ StrLaw strF ∧ DomainLaw forDomain ∧ RequestLaw forRequest

theorem all_of (j : Jar) (h : (j.map Prod.fst).Nodup) : ∀ d ∈ j, j.all.filter (fun x => decide (x.1 = d.1)) = d.2.flatMap fun q => q.2.map fun c => (d.1, q.1, c.2) := by
  have one : ∀ (e : T × List (T × List (T × Kook))) (t : T), (e.2.flatMap fun q => q.2.map fun c => (e.1, q.1, c.2)).filter (fun x => decide (x.1 = t)) = if e.1 = t then e.2.flatMap fun q => q.2.map fun c => (e.1, q.1, c.2) else [] := by
    intro e t
    by_cases h : e.1 = t
    · rw [ite_eq_left h]; refine List.filter_eq_self.2 fun x hx => ?_
      obtain ⟨q, _, hq⟩ := List.mem_flatMap.1 hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
      simpa using h
    · rw [ite_eq_right h]; refine List.filter_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨q, _, hq⟩ := List.mem_flatMap.1 hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
      simpa using h
  induction j with
  | nil => intro d hd; cases hd
  | cons e j ih =>
    intro d hd
    rw [List.map_cons, List.nodup_cons] at h
    unfold Jar.all at ih ⊢
    rw [List.flatMap_cons, List.filter_append, one]
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [ite_eq_left rfl]
      have : (List.flatMap (fun d => d.2.flatMap fun p => p.2.map fun c => (d.1, p.1, c.2)) j).filter (fun x => decide (x.1 = d.1)) = [] := by
        refine List.filter_eq_nil_iff.2 fun x hx => ?_
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨q, _, hq⟩ := List.mem_flatMap.1 hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
        simp only [decide_eq_true_eq]
        intro h'; exact h.1 (by rw [← show e.1 = d.1 from h']; exact List.mem_map_of_mem he)
      rw [this, List.append_nil]
    · rw [ite_eq_right (fun h' : e.1 = d.1 => h.1 (h' ▸ List.mem_map_of_mem hd)), List.nil_append]
      exact ih h.2 d hd
theorem jarValues_proven : JarValues := by
  refine ⟨fun l o h => deep_v l o h, fun l o o' h h' => holds_one h h', fun c j => iter_v c j, fun c j => ?_, fun q => ⟨fun k n hn => ?_, fun c j => ?_⟩, fun st g hg c j => ?_, fun p j hj => ⟨fun d hd n h1 h2 => ?_, fun t n h => forDomain_none n p j t h⟩, fun p j hj n h1 h2 => forRequest_v n p j hj ⟨h1, h2⟩⟩
  · obtain ⟨N, h⟩ := len_v c j .ok .ok
    exact ⟨N, fun k n hk hn => by obtain ⟨s', h⟩ := h k n hk hn ⟨[], []⟩; unfold lenF; rw [h]⟩
  · obtain ⟨s', h⟩ := kookRepr_v q n hn k ⟨[], []⟩
    unfold rpF; rw [h]
  · have hr : ∀ x ∈ j.all, rpF q 16 x.2.2.v = .ok (.str (x.2.2.text q)) := fun x _ => by obtain ⟨s', h⟩ := kookRepr_v q 16 (by omega) x.2.2 ⟨[], []⟩; unfold rpF; rw [h]
    obtain ⟨N, h⟩ := text_v c j (rpF q 16) (rpF q 16) (Kook.text q) (Kook.text q) hr hr
    exact ⟨N, fun k n hk hn => by obtain ⟨⟨s', h⟩, _⟩ := h k n hk hn ⟨[], []⟩; exact congrArg Prod.fst h⟩
  · obtain ⟨N, h⟩ := text_v c j st st g g (fun x _ => hg x.2.2) fun x _ => hg x.2.2
    exact ⟨N, fun k n hk hn => by obtain ⟨_, s', h⟩ := h k n hk hn ⟨[], []⟩; exact congrArg Prod.fst h⟩
  · rw [forDomain_v n p j hj d hd ⟨h1, h2⟩, ← all_of j hj.1 d hd, List.filter_filter]
    congr 4; funext x; exact Bool.and_comm _ _

/-! ### Wrong functions for the jar -/

/-- A cookie with this name, path, domain and value -/
def ck (d p n v : String) : Cy := { name := cs n, value := some (cs v), domain := cs d, path := cs p }
def j1 : Jar := [(cs "a", [(cs "/", [(cs "x", (ck "a" "/" "x" "1").kook), (cs "y", (ck "a" "/" "y" "no").kook)]), (cs "/b", [(cs "z", (ck "a" "/b" "z" "3").kook)])]), (cs "b", [(cs "/", [(cs "x", (ck "b" "/" "x" "4").kook)])])]
/-- The values of the cookies in a list, to compare -/
def valsO (r : Except V V) : Option (List (Option T)) := match r with
  | .ok (.lst l) => some (l.map fun x => match x with | .obj _ l => (match look "value" l with | some (.str t) => some t | _ => none) | _ => none)
  | _ => none
def numO (r : Except V V) : Option Int := match r with | .ok (.int i) => some i | _ => none
def textO (r : Except V V) : Option T := match r with | .ok (.str t) => some t | _ => none
/-- The values of a dict, and those of the dicts in it, `d` levels deep -/
def down : Nat → V → List V
  | d + 1, .dct l => l.flatMap fun p => down d p.2
  | _, v => [v]
/-- The cookies of the inner dicts after all others: level by level -/
def levels : Nat → List V → List V
  | 0, _ => []
  | d + 1, l => l.filter (fun v => match v with | .dct _ => false | _ => true) ++ levels d (l.flatMap fun v => match v with | .dct m => m.map Prod.snd | _ => [])
def oneV (t : String) : V := .obj "Cookie" [("value", .str (cs t))]
theorem one_leaf (t : String) : Leaf (oneV t) := rfl
/-- A cookie two levels deep before one at the top -/
def d1 : List (V × V) := [(.str (cs "a"), .dct [(.str (cs "b"), .dct [(.str (cs "c"), oneV "1")])]), (.str (cs "d"), oneV "2")]
theorem d1_holds : Holds d1 [oneV "1", oneV "2"] := .node (o1 := [oneV "1"]) (.node (o1 := [oneV "1"]) (.leaf (one_leaf _) .nil) .nil) (.leaf (one_leaf _) .nil)
theorem deep_no (g : V → List V) (h : valsO (.ok (.lst (g (.dct d1)))) ≠ some [some (cs "1"), some (cs "2")]) : ¬DeepLaw fun _ _ v => .ok (.lst (g v)) := by
  intro hf
  obtain ⟨N, hN⟩ := hf d1 _ d1_holds
  exact h ((congrArg valsO (hN N N (Nat.le_refl _) (Nat.le_refl _))).trans (by decide))
/-- Only the values of the dict itself -/
theorem deep_w1 : ¬DeepLaw fun _ _ v => .ok (.lst (down 1 v)) := deep_no _ (by decide)
/-- Only the dicts in the dict are opened. -/
theorem deep_w2 : ¬DeepLaw fun _ _ v => .ok (.lst (down 2 v)) := deep_no _ (by decide)
theorem deep_w3 : ¬DeepLaw fun _ _ v => .ok (.lst (levels 4 [v])) := deep_no _ (by decide)

def dictOf (v : V) : V := match v with | .obj _ l => (look "_cookies" l).getD .none | _ => .none
theorem iter_no (g : V → List V) (h : valsO (.ok (.lst (g (jarV [] j1)))) ≠ valsO (.ok (.lst (j1.all.map (·.2.2.v))))) : ¬IterLaw fun _ _ v => .ok (.lst (g v)) := by
  intro hf
  obtain ⟨N, hN⟩ := hf [] j1
  exact h (congrArg valsO (hN N N (Nat.le_refl _) (Nat.le_refl _)))
/-- The dicts of the domains -/
theorem iter_w1 : ¬IterLaw fun _ _ v => .ok (.lst (down 1 (dictOf v))) := iter_no _ (by decide)
/-- The dicts of the paths -/
theorem iter_w2 : ¬IterLaw fun _ _ v => .ok (.lst (down 2 (dictOf v))) := iter_no _ (by decide)
/-- The last cookie first -/
theorem iter_w3 : ¬IterLaw fun _ _ v => .ok (.lst (down 3 (dictOf v)).reverse) := iter_no _ (by decide)

theorem len_no (g : V → Nat) (h : g (jarV [] j1) ≠ 4) : ¬LenLaw fun _ _ v => .ok (.int (g v)) := by
  intro hf
  obtain ⟨N, hN⟩ := hf [] j1
  have := hN N N (Nat.le_refl _) (Nat.le_refl _)
  injection this with this; injection this with this
  exact h (by have h4 : j1.all.length = 4 := rfl; omega)
/-- The number of domains -/
theorem len_w1 : ¬LenLaw fun _ _ v => .ok (.int (down 1 (dictOf v)).length) := len_no (fun v => (down 1 (dictOf v)).length) (by decide)
/-- The number of domains and paths -/
theorem len_w2 : ¬LenLaw fun _ _ v => .ok (.int (down 2 (dictOf v)).length) := len_no (fun v => (down 2 (dictOf v)).length) (by decide)
/-- The number of different names -/
theorem len_w3 : ¬LenLaw fun _ _ v => .ok (.int ((down 3 (dictOf v)).map fun c => match c with | .obj _ l => (match look "name" l with | some (.str t) => t | _ => []) | _ => []).eraseDups.length) :=
  len_no (fun v => ((down 3 (dictOf v)).map fun c => match c with | .obj _ l => (match look "name" l with | some (.str t) => t | _ => []) | _ => []).eraseDups.length) (by decide)

def nameV (c : V) : T := match c with | .obj _ l => (match look "name" l with | some (.str t) => t | _ => []) | _ => []
def clsOf (v : V) : T := match v with | .obj _ l => (match look "__class__" l with | some (.obj _ m) => (match look "__name__" m with | some (.str t) => t | _ => []) | _ => []) | _ => []
/-- A text of the jar with the class `c v`, the separator and the brackets as given, `one` for a cookie -/
def showJ (c : V → T) (sep a b : T) (one : V → T) (v : V) : T := 60 :: c v ++ a ++ joinT sep ((down 3 (dictOf v)).map one) ++ b
theorem text_no (g : Kook → T) (f : V → T) (h : f (jarV (cs "J") j1) ≠ 60 :: cs "J" ++ 91 :: joinT (cs ", ") (j1.all.map fun x => g x.2.2) ++ [93, 62]) : ¬TextLaw g fun _ _ v => .ok (.str (f v)) := by
  intro hf
  obtain ⟨N, hN⟩ := hf (cs "J") j1
  have := hN N N (Nat.le_refl _) (Nat.le_refl _)
  injection this with this; injection this with this
  exact h this
/-- A `repr` for the examples: `?` for every value -/
def q0 (_ : V) : T := [63]
set_option maxRecDepth 8000 in
/-- `CookieJar` also for a class made from it -/
theorem repr_w1 : ¬TextLaw (Kook.text q0) fun _ _ v => .ok (.str (showJ (fun _ => cs "CookieJar") (cs ", ") [91] [93, 62] (fun c => match rpF q0 16 c with | .ok (.str t) => t | _ => []) v)) := text_no _ _ (by decide)
set_option maxRecDepth 8000 in
/-- A comma without a blank -/
theorem repr_w2 : ¬TextLaw (Kook.text q0) fun _ _ v => .ok (.str (showJ clsOf (cs ",") [91] [93, 62] (fun c => match rpF q0 16 c with | .ok (.str t) => t | _ => []) v)) := text_no _ _ (by decide)
/-- The names of the cookies -/
theorem repr_w3 : ¬TextLaw (Kook.text q0) fun _ _ v => .ok (.str (showJ clsOf (cs ", ") [91] [93, 62] nameV v)) := text_no _ _ (by decide)
def nameK (k : Kook) : T := nameV k.v
theorem str_no (f : (V → Except V V) → V → T) (h : f (fun v => .ok (.str (nameV v))) (jarV (cs "J") j1) ≠ 60 :: cs "J" ++ 91 :: joinT (cs ", ") (j1.all.map fun x => nameK x.2.2) ++ [93, 62]) : ¬StrLaw fun st _ _ v => .ok (.str (f st v)) :=
  fun hf => text_no nameK _ h (hf (fun v => .ok (.str (nameV v))) nameK fun _ => rfl)
def stT (st : V → Except V V) (c : V) : T := match st c with | .ok (.str t) => t | _ => []
theorem str_w1 : ¬StrLaw fun st _ _ v => .ok (.str (showJ (fun _ => cs "CookieJar") (cs ", ") [91] [93, 62] (stT st) v)) := str_no _ (by decide)
/-- No brackets around the cookies -/
theorem str_w2 : ¬StrLaw fun st _ _ v => .ok (.str (showJ clsOf (cs ", ") [32] [62] (stT st) v)) := str_no _ (by decide)
/-- One line for each cookie -/
theorem str_w3 : ¬StrLaw fun st _ _ v => .ok (.str (showJ clsOf [10] [91] [93, 62] (stT st) v)) := str_no _ (by decide)

/-- `Cookie.__repr__` with another list of its parts -/
def kookBad (cls : Bool) (g : List (String × V) → List (String × V)) (v : V) : T := match v with
  | .obj _ l => (if cls = true then clsOf v else cs "Cookie") ++ 40 :: joinT (cs ", ") ((g (l.filter fun p => p.1 ≠ "__class__")).map fun p => cs p.1 ++ 61 :: (match p.2 with | .str t => 39 :: t ++ [39] | _ => [63])) ++ [41]
  | _ => []
def q1 (v : V) : T := match v with | .str t => 39 :: t ++ [39] | _ => [63]
def kx : Kook := { (ck "a" "/" "x" "1").kook with cls := cs "K" }
theorem kook_no (f : V → T) (h : f kx.v ≠ kx.text q1) : ¬KookLaw q1 fun _ v => .ok (.str (f v)) := by
  intro hf
  have := hf kx 16 (by omega)
  injection this with this; injection this with this
  exact h this
/-- With `_rest`, the name of the attribute -/
theorem kook_w1 : ¬KookLaw q1 fun _ v => .ok (.str (kookBad true id v)) := kook_no _ (by decide)
/-- `Cookie` also for a class made from it -/
theorem kook_w2 : ¬KookLaw q1 fun _ v => .ok (.str (kookBad false (·.map fun p => (if p.1 = "_rest" then "rest" else p.1, p.2)) v)) := kook_no _ (by decide)
/-- Without rfc2109 -/
theorem kook_w3 : ¬KookLaw q1 fun _ v => .ok (.str (kookBad true (fun l => (l.map fun p => (if p.1 = "_rest" then "rest" else p.1, p.2)).filter fun p => p.1 ≠ "rfc2109") v)) := kook_no _ (by decide)

/-- No to the path /b and to the cookie with the value `no` -/
def p1 : Verdict := ⟨fun t => decide (t ≠ cs "b"), fun t => decide (t ≠ cs "/b"), fun c => match c with | .obj _ l => (match look "value" l with | some (.str t) => decide (t ≠ cs "no") | _ => true) | _ => true⟩
theorem j1_ok : j1.Ok := by constructor <;> decide
theorem j1_small : j1.length < 9 ∧ ∀ d ∈ j1, d.2.length < 9 ∧ ∀ q ∈ d.2, q.2.length < 9 := by decide
/-- The cookies of a jar with their domain and path, from the value -/
def allV (j : V) : List (T × T × V) := match dictOf j with
  | .dct l => l.flatMap fun d => match d with
    | (.str t, .dct m) => m.flatMap fun q => match q with | (.str u, .dct r) => r.map fun c => (t, u, c.2) | _ => []
    | _ => []
  | _ => []
/-- The cookies for which `ok` holds -/
def reqBad (ok : Verdict → T × T × V → Bool) (_ : Nat) (p : Verdict) (j : V) : Except V V := .ok (.lst (((allV j).filter (ok p)).map (·.2.2)))
theorem req_no (f : Nat → Verdict → V → Except V V) (h : valsO (f 9 p1 (jarP j1)) ≠ some [some (cs "1")]) : ¬RequestLaw f := fun hf =>
  h ((congrArg valsO (hf p1 j1 j1_ok 9 j1_small.1 j1_small.2)).trans (by decide))
/-- The path is not asked about. -/
theorem req_w1 : ¬RequestLaw (reqBad fun p x => p.domain x.1 && p.cookie x.2.2) := req_no _ (by decide)
/-- The cookie is not asked about. -/
theorem req_w2 : ¬RequestLaw (reqBad fun p x => p.domain x.1 && p.path x.2.1) := req_no _ (by decide)
/-- The domain is not asked about. -/
theorem req_w3 : ¬RequestLaw (reqBad fun p x => p.path x.2.1 && p.cookie x.2.2) := req_no _ (by decide)
/-- One of the two answers is enough. -/
theorem req_w4 : ¬RequestLaw (reqBad fun p x => p.domain x.1 && (p.path x.2.1 || p.cookie x.2.2)) := req_no _ (by decide)
/-- The same for one domain, `miss` for a domain that is not in the jar -/
def domBad (miss : Verdict → T → Except V V) (ok : Verdict → T × T × V → Bool) (_ : Nat) (p : Verdict) (j d : V) : Except V V := match d with
  | .str t => if ((allV j).any fun x => decide (x.1 = t)) = true then .ok (.lst (((allV j).filter fun x => decide (x.1 = t) && ok p x).map (·.2.2))) else miss p t
  | _ => .error .none
def keyE (p : Verdict) (t : T) : Except V V := if p.domain t = true then .error (.exc "KeyError" [.str t]) else .ok (.lst [])
theorem dom_no (f : Nat → Verdict → V → V → Except V V) (h : valsO (f 9 p1 (jarP j1) (.str (cs "a"))) ≠ some [some (cs "1")] ∨ valsO (f 9 p1 (jarP j1) (.str (cs "b"))) ≠ some [] ∨ valsO (f 9 p1 (jarP j1) (.str (cs "c"))) ≠ none) : ¬DomainLaw f := by
  intro hf
  obtain ⟨h1, h2⟩ := hf p1 j1 j1_ok
  rcases h with h | h | h
  · exact h ((congrArg valsO (h1 _ (List.mem_cons_self) 9 (by decide) (by decide))).trans (by decide))
  · exact h ((congrArg valsO (h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) 9 (by decide) (by decide))).trans (by decide))
  · exact h ((congrArg valsO (h2 (cs "c") 9 (by decide))).trans (by decide))
theorem dom_w1 : ¬DomainLaw (domBad keyE fun p x => p.domain x.1 && p.cookie x.2.2) := dom_no _ (by decide)
/-- The policy is not asked about the domain. -/
theorem dom_w2 : ¬DomainLaw (domBad keyE fun p x => p.path x.2.1 && p.cookie x.2.2) := dom_no _ (by decide)
/-- An empty list for a domain without cookies -/
theorem dom_w3 : ¬DomainLaw (domBad (fun _ _ => .ok (.lst [])) fun p x => p.domain x.1 && p.path x.2.1 && p.cookie x.2.2) := dom_no _ (by decide)
/-- The cookies that the policy refuses -/
theorem dom_w4 : ¬DomainLaw (domBad keyE fun p x => p.domain x.1 && p.path x.2.1 && !p.cookie x.2.2) := dom_no _ (by decide)
end PyLean.CoreLibs.ValMod.Ja
