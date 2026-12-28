import PyLean.CoreLibs.ValMod.UqReq

/-! # Handlers of `Lib/urllib/request.py` on actual requests and handlers -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-! ## `build_opener` (`:539-573`) -/

/-- An argument of `build_opener`: a class, or an object, of the class `c` -/
structure Hn (C : Type) where
  isType : Bool
  cls : C
variable {C : Type} [DecidableEq C]

/-- The handlers that are added, in this order: `none` for a default class that is called here, else the
argument (a class is called). `sub` is `issubclass`, `defaults` are the default classes. -/
def buildOpener (sub : C → C → Bool) (defaults : List C) (handlers : List (Hn C)) : List (C ⊕ Hn C) :=
  let skip := defaults.foldl (fun skip klass => handlers.foldl (fun skip check =>
    if check.isType then (if sub check.cls klass then klass :: skip else skip)
    else if sub check.cls klass then klass :: skip else skip) skip) ([] : List C)
  let classes := defaults.filter fun k => !skip.contains k
  classes.map .inl ++ handlers.map .inr

/-- **`build_opener(*handlers)`** adds the default classes in their order, without each one that is a class
of an argument, or a base class of it, and then the arguments in theirs. -/
def BuildSpec (F : (C → C → Bool) → List C → List (Hn C) → List (C ⊕ Hn C)) : Prop :=
  ∀ sub defaults handlers, ∃ kept : List C, F sub defaults handlers = kept.map .inl ++ handlers.map .inr ∧ kept.Sublist defaults ∧
    ∀ k, kept.count k = if (∃ h ∈ handlers, sub h.cls k = true) then 0 else defaults.count k

theorem skip1 (sub : C → C → Bool) (klass k : C) : ∀ (hs : List (Hn C)) (skip : List C),
    k ∈ hs.foldl (fun skip check => if check.isType then (if sub check.cls klass then klass :: skip else skip)
      else if sub check.cls klass then klass :: skip else skip) skip ↔ k ∈ skip ∨ (k = klass ∧ ∃ h ∈ hs, sub h.cls klass = true)
  | [], skip => by simp
  | h :: hs, skip => by
    rw [List.foldl_cons, skip1 sub klass k hs]
    by_cases h1 : sub h.cls klass = true <;> cases h2 : h.isType <;> simp [h1] <;> grind
theorem skip2 (sub : C → C → Bool) (hs : List (Hn C)) (k : C) : ∀ (ds skip : List C),
    k ∈ ds.foldl (fun skip klass => hs.foldl (fun skip check => if check.isType then (if sub check.cls klass then klass :: skip else skip)
      else if sub check.cls klass then klass :: skip else skip) skip) skip ↔ k ∈ skip ∨ (k ∈ ds ∧ ∃ h ∈ hs, sub h.cls k = true)
  | [], skip => by simp
  | d :: ds, skip => by
    rw [List.foldl_cons, skip2 sub hs k ds, skip1]
    by_cases e : k = d
    · subst e; simp [or_assoc]; grind
    · simp [e]

theorem build_spec : BuildSpec (C := C) buildOpener := by
  intro sub defaults handlers
  refine ⟨_, rfl, List.filter_sublist, fun k => ?_⟩
  have h := skip2 sub handlers k defaults []
  simp only [List.not_mem_nil, false_or] at h
  split
  · rename_i h1
    rw [List.count_eq_zero, List.mem_filter]
    rintro ⟨h2, h3⟩
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h3
    exact h3 (h.2 ⟨h2, h1⟩)
  · rename_i h1
    exact List.count_filter (by simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]; exact fun h2 => h1 (h.1 h2).2)

/-! ## `_get_content_length` (`:1252-1255`, with `Lib/http/client.py:886-915`) -/

/-- Data of a request: None, a file (an object with `read`), an object with a buffer of `n` bytes, a text
of `n` characters, any other iterable -/
inductive Body | none | file | buffer (n : Nat) | str (n : Nat) | other
deriving DecidableEq

def contentLength (upper : T → T) (body : Body) (method : T) : Option Nat :=
  match body with
  | .none => if upper method ∈ [cs "PATCH", cs "POST", cs "PUT"] then some 0 else none
  | .file => none
  | .buffer n => some n
  | .str n => some n
  | .other => none

/-- **`_get_content_length(request)`**: the number of the bytes, or of the characters of a text; 0 for no
data with a method that has a body; None for a file and for another iterable, and for no data else. -/
def ContentLengthSpec (F : (T → T) → Body → T → Option Nat) : Prop := ∀ upper body method n,
  F upper body method = some n ↔ body = .buffer n ∨ body = .str n ∨
    (body = .none ∧ n = 0 ∧ (upper method = cs "PATCH" ∨ upper method = cs "POST" ∨ upper method = cs "PUT"))
theorem contentLength_spec : ContentLengthSpec contentLength := by
  intro upper body method n
  cases body <;> simp [contentLength]
  grind

/-! ## `do_request_` (`:1257-1293`) -/

structure Rs extends Rq where
  host : Option T
  data : Body
  selector : T
  fullUrl : T
  method : T

/-- `sel` is the authority in the URL of the selector, `_splithost(_splittype(selector)[1])[0]`;
`addheaders` are those of the opener. -/
def doRequest (cap upper : T → T) (addheaders : List (T × T)) (sel : T → T) (r : Rs) : Except V Rq := do
  let host := r.host.getD []
  if host = [] then throw (.exc "URLError" [.str (cs "no host given")])
  let q := r.toRq
  let q ← (if r.data ≠ .none then do
    if (match r.data with | .str _ => true | _ => false) then
      throw (.exc "TypeError" [.str (cs "POST data should be bytes, an iterable of bytes, or a file object. It cannot be of type str.")])
    let q := if !q.has (cs "Content-type") then q.add cap (cs "Content-type") (cs "application/x-www-form-urlencoded") else q
    if !q.has (cs "Content-length") && !q.has (cs "Transfer-encoding") then
      match contentLength upper r.data r.method with
      | some n => pure (q.add cap (cs "Content-length") (cs (toString n)))
      | none => pure (q.add cap (cs "Transfer-encoding") (cs "chunked"))
    else pure q
  else pure q : Except V Rq)
  let selHost := if r.selector = r.fullUrl then sel r.selector else host
  let q := if !q.has (cs "Host") then q.add cap (cs "Host") selHost else q
  return addheaders.foldl (fun q p => let name := cap p.1; if !q.has name then q.add cap name p.2 else q) q

/-- The headers that are put in where the request has none of the name: for data the type of a form, and
one of the length and `chunked`; then the host, and those of the opener. -/
def Offered (cap : T → T) (addheaders : List (T × T)) (sel : T → T) (r : Rs) (l : List (T × T)) : Prop :=
  ∃ d, l = d ++ (cs "Host", if r.selector = r.fullUrl then sel r.selector else r.host.getD []) :: addheaders.map (fun p => (cap p.1, p.2)) ∧
    (r.data = .none → d = []) ∧
    (r.data ≠ .none → ∃ e, d = (cs "Content-type", cs "application/x-www-form-urlencoded") :: e ∧
      ((r.has (cs "Content-length") || r.has (cs "Transfer-encoding")) = true → e = []) ∧
      ((r.has (cs "Content-length") || r.has (cs "Transfer-encoding")) = false →
        (∀ n, r.data = .buffer n → e = [(cs "Content-length", cs (toString n))]) ∧
        (r.data = .file ∨ r.data = .other → e = [(cs "Transfer-encoding", cs "chunked")])))

/-- **`do_request_(request)`**: URLError without a host, TypeError for data that is a text; else the
redirected headers stay, and a name that the request has in none of its dicts gets the first value that is
offered for it. -/
def DoRequestSpec (F : (T → T) → (T → T) → List (T × T) → (T → T) → Rs → Except V Rq) : Prop :=
  ∀ cap upper addheaders sel r, (∀ n ∈ [cs "Content-type", cs "Content-length", cs "Transfer-encoding", cs "Host"], cap n = n) →
    (∀ p ∈ addheaders, cap (cap p.1) = cap p.1) →
    (r.host = none ∨ r.host = some [] → F cap upper addheaders sel r = .error (.exc "URLError" [.str (cs "no host given")])) ∧
    ∀ h, r.host = some h → h ≠ [] →
      (∀ n, r.data = .str n → F cap upper addheaders sel r =
        .error (.exc "TypeError" [.str (cs "POST data should be bytes, an iterable of bytes, or a file object. It cannot be of type str.")])) ∧
      ((∀ n, r.data ≠ .str n) → ∃ q l, F cap upper addheaders sel r = .ok q ∧ Offered cap addheaders sel r l ∧
        q.headers = r.headers ∧ ∀ n, dget q.unred n = if r.has n then dget r.unred n else dget l n)

def addIf (cap : T → T) (q : Rq) (p : T × T) : Rq := if !q.has p.1 then q.add cap p.1 p.2 else q
theorem has_add {cap : T → T} {q : Rq} {n v : T} (h : cap n = n) (m : T) : (q.add cap n v).has m = (q.has m || decide (n = m)) := by
  unfold Rq.has Rq.add; simp only [h, dget_dset]
  by_cases e : n = m <;> simp [e]
theorem add_is {cap : T → T} {q : Rq} {n v : T} (h : q.has n = false) : q.add cap n v = addIf cap q (n, v) := by
  unfold addIf; simp only [h, Bool.not_false, if_true]
theorem fold_addIf (cap : T → T) : ∀ (l : List (T × T)) (q : Rq), (∀ p ∈ l, cap p.1 = p.1) →
    (l.foldl (addIf cap) q).headers = q.headers ∧ ∀ n, dget (l.foldl (addIf cap) q).unred n = if q.has n then dget q.unred n else dget l n
  | [], q, _ => ⟨rfl, fun n => by
      cases h : q.has n
      · have : dget q.unred n = none := by unfold Rq.has at h; simp at h; exact h.2
        simp [this, dget]
      · simp⟩
  | p :: l, q, h => by
    obtain ⟨h1, h2⟩ := fold_addIf cap l (addIf cap q p) fun x hx => h x (by simp [hx])
    have hp := h p (by simp)
    refine ⟨by rw [List.foldl_cons, h1]; unfold addIf; split <;> rfl, fun n => ?_⟩
    rw [List.foldl_cons, h2]
    unfold addIf
    cases hq : q.has p.1 with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      by_cases hn : q.has n = true
      · simp [hn]
      · have : ¬p.1 = n := fun e => hn (e ▸ hq)
        simp [hn, dget, this]
    | false =>
      simp only [Bool.not_false, if_true, has_add hp]
      by_cases hn : q.has n = true
      · have : ¬p.1 = n := fun e => by rw [e, hn] at hq; cases hq
        simp [hn, Rq.add, hp, dget_dset, this]
      · by_cases e : p.1 = n
        · subst e; simp [hn, Rq.add, hp, dget_dset, dget]
        · simp [hn, e, dget]

theorem doRequest_spec : DoRequestSpec doRequest := by
  intro cap upper addheaders sel r hc ha
  have hct := hc (cs "Content-type") (by simp); have hcl := hc (cs "Content-length") (by simp)
  have hte := hc (cs "Transfer-encoding") (by simp); have hho := hc (cs "Host") (by simp)
  refine ⟨fun h => ?_, fun h hh hne => ?_⟩
  · rcases h with h | h <;> simp only [doRequest, h] <;> rfl
  have hh' : ¬r.host.getD [] = [] := by rw [hh]; exact hne
  refine ⟨fun n hd => ?_, fun hd => ?_⟩
  · simp only [doRequest, hh', if_false, hd]; rfl
  -- the last two steps are the fold over the rest of the offered headers
  have last : ∀ q : Rq, addheaders.foldl (fun q p => let name := cap p.1; if !q.has name then q.add cap name p.2 else q)
      (if !q.has (cs "Host") then q.add cap (cs "Host") (if r.selector = r.fullUrl then sel r.selector else r.host.getD []) else q) =
      ((cs "Host", if r.selector = r.fullUrl then sel r.selector else r.host.getD []) :: addheaders.map (fun p => (cap p.1, p.2))).foldl (addIf cap) q := by
    intro q; rw [List.foldl_cons, List.foldl_map]; rfl
  have fin : ∀ d : List (T × T), (∀ p ∈ d, cap p.1 = p.1) →
      ((d ++ (cs "Host", if r.selector = r.fullUrl then sel r.selector else r.host.getD []) :: addheaders.map (fun p => (cap p.1, p.2))).foldl (addIf cap) r.toRq).headers = r.headers ∧
      ∀ n, dget ((d ++ (cs "Host", if r.selector = r.fullUrl then sel r.selector else r.host.getD []) :: addheaders.map (fun p => (cap p.1, p.2))).foldl (addIf cap) r.toRq).unred n =
        if r.has n then dget r.unred n else dget (d ++ (cs "Host", if r.selector = r.fullUrl then sel r.selector else r.host.getD []) :: addheaders.map (fun p => (cap p.1, p.2))) n := by
    intro d h1
    refine fold_addIf cap _ _ fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact h1 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hho
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact ha x hx
  by_cases hn : r.data = .none
  · obtain ⟨f1, f2⟩ := fin [] (by simp)
    refine ⟨_, _, ?_, ⟨[], rfl, fun _ => rfl, fun h => absurd hn h⟩, f1, f2⟩
    simp only [doRequest, hh', if_false, hn, ne_eq, not_true, List.nil_append]
    exact congrArg Except.ok (last r.toRq)
  · have hs : (match r.data with | .str _ => true | _ => false) = false := by
      cases hx : r.data <;> first | rfl | exact absurd hx (hd _)
    have h2 : ∀ q : Rq, (if !q.has (cs "Content-type") then q.add cap (cs "Content-type") (cs "application/x-www-form-urlencoded") else q) =
      addIf cap q (cs "Content-type", cs "application/x-www-form-urlencoded") := fun _ => rfl
    have h3 : ∀ m, m ≠ cs "Content-type" → (addIf cap r.toRq (cs "Content-type", cs "application/x-www-form-urlencoded")).has m = r.has m := by
      intro m hm; unfold addIf; split
      · rw [has_add hct]; simp [Ne.symm hm]
      · rfl
    have h4 := h3 (cs "Content-length") (by decide); have h5 := h3 (cs "Transfer-encoding") (by decide)
    simp only [doRequest, hh', if_false, hn, ne_eq, not_false_iff, if_true, hs, Bool.false_eq_true, h2, h4, h5]
    by_cases hx : (r.has (cs "Content-length") || r.has (cs "Transfer-encoding")) = true
    · obtain ⟨f1, f2⟩ := fin [(cs "Content-type", cs "application/x-www-form-urlencoded")] (by simpa using hct)
      refine ⟨_, _, ?_, ⟨_, rfl, fun h => absurd h hn, fun _ => ⟨[], rfl, fun _ => rfl, fun h => by rw [hx] at h; cases h⟩⟩, f1, f2⟩
      have hx' : (!r.has (cs "Content-length") && !r.has (cs "Transfer-encoding")) = false := by rw [← Bool.not_or, hx]; rfl
      simp only [hx', Bool.false_eq_true, if_false]
      exact congrArg Except.ok (last _)
    · have hx : (r.has (cs "Content-length") || r.has (cs "Transfer-encoding")) = false := by simpa using hx
      have hx' : (!r.has (cs "Content-length") && !r.has (cs "Transfer-encoding")) = true := by rw [← Bool.not_or, hx]; rfl
      have h6 : r.has (cs "Content-length") = false := by cases h : r.has (cs "Content-length") <;> simp_all
      have h7 : r.has (cs "Transfer-encoding") = false := by cases h : r.has (cs "Transfer-encoding") <;> simp_all
      simp only [hx', if_true]
      have a1 : ∀ v, (addIf cap r.toRq (cs "Content-type", cs "application/x-www-form-urlencoded")).add cap (cs "Content-length") v =
        addIf cap (addIf cap r.toRq (cs "Content-type", cs "application/x-www-form-urlencoded")) (cs "Content-length", v) := by
        intro v; exact add_is (by rw [h4, h6])
      have a2 : ∀ v, (addIf cap r.toRq (cs "Content-type", cs "application/x-www-form-urlencoded")).add cap (cs "Transfer-encoding") v =
        addIf cap (addIf cap r.toRq (cs "Content-type", cs "application/x-www-form-urlencoded")) (cs "Transfer-encoding", v) := by
        intro v; exact add_is (by rw [h5, h7])
      cases hb : r.data with
      | none => exact absurd hb hn
      | str n => exact absurd hb (hd n)
      | buffer n =>
        have hb' : r.data = .buffer n := hb
        obtain ⟨f1, f2⟩ := fin [(cs "Content-type", cs "application/x-www-form-urlencoded"), (cs "Content-length", cs (toString n))] (by simp [hct, hcl])
        refine ⟨_, _, ?_, ⟨_, rfl, fun h => absurd h hn, fun _ => ⟨_, rfl, (fun h => by rw [hx] at h; cases h), fun _ => ⟨fun m hm => ?_, fun hm => ?_⟩⟩⟩, f1, f2⟩
        · simp only [contentLength, a1]; exact congrArg Except.ok (last _)
        · rw [hb] at hm; injection hm with hm; rw [hm]
        · rw [hb] at hm; simp at hm
      | file =>
        obtain ⟨f1, f2⟩ := fin [(cs "Content-type", cs "application/x-www-form-urlencoded"), (cs "Transfer-encoding", cs "chunked")] (by simp [hct, hte])
        refine ⟨_, _, ?_, ⟨_, rfl, fun h => absurd h hn, fun _ => ⟨_, rfl, (fun h => by rw [hx] at h; cases h), fun _ => ⟨fun m hm => ?_, fun _ => rfl⟩⟩⟩, f1, f2⟩
        · simp only [contentLength, a2]; exact congrArg Except.ok (last _)
        · rw [hb] at hm; cases hm
      | other =>
        obtain ⟨f1, f2⟩ := fin [(cs "Content-type", cs "application/x-www-form-urlencoded"), (cs "Transfer-encoding", cs "chunked")] (by simp [hct, hte])
        refine ⟨_, _, ?_, ⟨_, rfl, fun h => absurd h hn, fun _ => ⟨_, rfl, (fun h => by rw [hx] at h; cases h), fun _ => ⟨fun m hm => ?_, fun _ => rfl⟩⟩⟩, f1, f2⟩
        · simp only [contentLength, a2]; exact congrArg Except.ok (last _)
        · rw [hb] at hm; cases hm

end PyLean.CoreLibs.ValMod.Uq
