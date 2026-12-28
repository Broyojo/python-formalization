import PyLean.CoreLibs.ValMod.UqOpen3

/-! # Wrong bodies for `UqOpen.lean`, `UqOpen2.lean` and `UqOpen3.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Uq.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq

/-! `build_opener`: the classes are numbers, 1 is a subclass of 0 -/
deriving instance DecidableEq for Hn
abbrev BoF := (Nat → Nat → Bool) → List Nat → List (Hn Nat) → List (Nat ⊕ Hn Nat)
def sub0 (a b : Nat) : Bool := a = b || (a = 1 && b = 0)
/-- Only the class itself is left out, not its base classes. -/
def boSame : BoF := fun _ d h => buildOpener (fun a b => a = b) d h
/-- The question in the other order. -/
def boOrder : BoF := fun s d h => buildOpener (fun a b => s b a) d h
/-- An object leaves nothing out. -/
def boObject : BoF := fun s d h => (buildOpener s d (h.filter (·.isType))).filter (·.isLeft) ++ h.map .inr
/-- The given handlers first. -/
def boFirst : BoF := fun s d h => h.map .inr ++ (buildOpener s d h).filter (·.isLeft)
theorem bo_no (F : BoF) (h : List (Hn Nat)) (k : Nat) (hd : (F sub0 [0, 2] h).count (.inl k) ≠ if (∃ x ∈ h, sub0 x.cls k = true) then 0 else [0, 2].count k) : ¬BuildSpec F := fun hF => by
  obtain ⟨kept, h1, _, h3⟩ := hF sub0 [0, 2] h
  apply hd
  rw [h1, List.count_append, ← h3 k]
  have e1 : (kept.map (Sum.inl : Nat → Nat ⊕ Hn Nat)).count (.inl k) = kept.count k := by
    unfold List.count; rw [List.countP_map]; exact List.countP_congr fun x _ => by simp
  have e2 : (h.map (Sum.inr : Hn Nat → Nat ⊕ Hn Nat)).count (.inl k) = 0 := by
    rw [List.count_eq_zero, List.mem_map]; rintro ⟨_, _, h⟩; cases h
  rw [e1, e2]; rfl
theorem not_boSame : ¬BuildSpec boSame := bo_no _ [⟨true, 1⟩] 0 (by decide)
theorem not_boOrder : ¬BuildSpec boOrder := bo_no _ [⟨true, 1⟩] 0 (by decide)
theorem not_boObject : ¬BuildSpec boObject := bo_no _ [⟨false, 1⟩] 0 (by decide)
theorem not_boFirst : ¬BuildSpec boFirst := fun hF => by
  obtain ⟨kept, h1, h2, h3⟩ := hF sub0 [2] [⟨true, 1⟩]
  have := h3 2; rw [if_neg (by decide)] at this
  cases kept with
  | nil => simp at this
  | cons a l => rw [show boFirst sub0 [2] [⟨true, 1⟩] = [.inr ⟨true, 1⟩, .inl 2] by rfl] at h1; simp at h1

/-! `_get_content_length` -/
abbrev ClF := (T → T) → Body → T → Option Nat
/-- None for no data, also with POST. -/
def clNone : ClF := fun u b m => if b = .none then none else contentLength u b m
def clZero : ClF := fun u b m => if b = .none then some 0 else contentLength u b m
/-- 0 for a file. -/
def clFile : ClF := fun u b m => if b = .file then some 0 else contentLength u b m
theorem cl_no (F : ClF) (b : Body) (m : T) (h : F id b m ≠ contentLength id b m) : ¬ContentLengthSpec F := fun hF =>
  h (Option.ext fun n => (hF id b m n).trans (contentLength_spec id b m n).symm)
theorem not_clNone : ¬ContentLengthSpec clNone := cl_no _ .none (cs "POST") (by decide)
theorem not_clZero : ¬ContentLengthSpec clZero := cl_no _ .none (cs "GET") (by decide)
theorem not_clFile : ¬ContentLengthSpec clFile := cl_no _ .file [] (by decide)

/-! `do_request_` -/
abbrev DrF := (T → T) → (T → T) → List (T × T) → (T → T) → Rs → Except V Rq
/-- The Host of the URL is the proxy's. -/
def drHost : DrF := fun c u a _ r => doRequest c u a (fun _ => r.host.getD []) r
/-- The length although Transfer-encoding is there. -/
def drBoth : DrF := fun c u a s r => match r.data, doRequest c u a s r with
  | .buffer n, .ok q => .ok (addIf c q (cs "Content-length", cs (toString n)))
  | _, x => x
/-- The headers of the opener before those of the request. -/
def drOpener : DrF := fun c u a s r => (doRequest c u a s r).map fun q => a.foldl (fun q p => q.add c p.1 p.2) q
/-- No type for data. -/
def drType : DrF := fun c u a s r => (doRequest c u a s r).map fun q => { q with unred := if r.has (cs "Content-type") then q.unred else ddel q.unred (cs "Content-type") }
def ux (r : Except V Rq) (n : T) : Option T := (r.toOption.map (·.unred)).bind (dget · n)
theorem dr_no (F : DrF) (a : List (T × T)) (r : Rs) (hh : r.host = some [104]) (hd : ∀ n, r.data ≠ .str n) (n : T) (v : Option T)
    (hv : ∀ l, Offered id a (fun _ => [111]) r l → (if r.has n then dget r.unred n else dget l n) = v)
    (h : ux (F id id a (fun _ => [111]) r) n ≠ v) : ¬DoRequestSpec F := fun hF => by
  obtain ⟨q, l, h1, h2, _, h4⟩ := ((hF id id a (fun _ => [111]) r (fun _ _ => rfl) (fun _ _ => rfl)).2 _ hh (by decide)).2 hd
  apply h; rw [h1, ← hv l h2, ← h4 n]; rfl
def rs0 (h : Hd) (b : Body) (full : T) : Rs := ⟨⟨h, []⟩, some [104], b, [47], full, cs "GET"⟩
theorem not_drHost : ¬DoRequestSpec drHost := dr_no _ [] (rs0 [] .none [47]) rfl (by simp [rs0]) (cs "Host") (some [111])
  (by rintro l ⟨d, rfl, h1, _⟩; rw [h1 rfl]; decide +kernel) (by decide +kernel)
theorem not_drBoth : ¬DoRequestSpec drBoth := dr_no _ [] (rs0 [(cs "Transfer-encoding", [120])] (.buffer 3) []) rfl (by simp [rs0]) (cs "Content-length") none
  (by rintro l ⟨d, rfl, _, h2⟩; obtain ⟨e, rfl, h3, _⟩ := h2 (by decide); rw [h3 (by decide +kernel)]; decide +kernel) (by decide +kernel)
theorem not_drOpener : ¬DoRequestSpec drOpener := dr_no _ [([65], [111])] (rs0 [([65], [120])] .none []) rfl (by simp [rs0]) [65] none
  (by intro l _; rw [if_pos (by decide +kernel)]; decide +kernel) (by decide +kernel)
theorem not_drType : ¬DoRequestSpec drType := dr_no _ [] (rs0 [] .file []) rfl (by simp [rs0]) (cs "Content-type") (some (cs "application/x-www-form-urlencoded"))
  (by rintro l ⟨d, rfl, _, h2⟩; obtain ⟨e, rfl, _⟩ := h2 (by decide); rw [if_neg (by decide +kernel)]; rfl) (by decide +kernel)

/-! `do_open` -/
abbrev DoF := (T → T) → Net → Ro → List Ev × End
/-- The headers of the request that a connection saw, of the first or second dict -/
def sentOf (r : List Ev × End) : Option Hd := r.1.findSome? fun e => match e with | .request _ _ h _ => some h | _ => none
def tunOf (r : List Ev × End) : Option Hd := r.1.findSome? fun e => match e with | .tunnel _ h => some h | _ => none
def onEv (F : DoF) (f : Ro → Ev → Ev) : DoF := fun t N r => let x := F t N r; (x.1.map (f r), x.2)
/-- Proxy-Authorization goes to the server too. -/
def doAuth : DoF := fun t N r => onEv doOpen (fun _ e => match e with | .request m s _ c => .request m s (titled t r.toRq) c | e => e) t N r
/-- The unredirected headers before the redirected ones. -/
def doOrder : DoF := fun t N r => doOpen t N { r with headers := r.unred, unred := r.headers }
/-- Without `Connection: close`. -/
def doClose : DoF := onEv doOpen fun _ e => match e with | .request m s h c => .request m s (ddel h (cs "Connection")) c | e => e
/-- An exception leaves the connection open. -/
def doLeave : DoF := fun t N r => let x := doOpen t N r; (x.1.filter (· ≠ .close), x.2)
def ro0 (h u : Hd) (tun : Option T) : Ro := ⟨⟨h, u⟩, some [104], cs "GET", [47], [117], tun⟩
theorem one_get {h : Hd} {m : T} (k : T) (hk : ∀ p ∈ h, p.1 = k) (hm : dget h m ≠ none) : m = k := by
  induction h with
  | nil => exact absurd rfl hm
  | cons p h ih =>
    by_cases e : p.1 = m
    · exact e ▸ hk p (by simp)
    · exact ih (fun q hq => hk q (by simp [hq])) (by simpa [dget, e] using hm)
theorem do_no (F : DoF) (N : Net) (r : Ro) (hh : r.host = some [104]) (hd : r.Dicts) (n : T) (v : Option T)
    (hv : ∀ sent, Exactly sent (fun n v => Sent id r.toRq n v ∧ ¬(r.tunnelHost.getD [] ≠ [] ∧ n = cs "Proxy-Authorization")) → dget sent n = v)
    (h : ((sentOf (F id N r)).bind (dget · n)) ≠ v) : ¬DoOpenSpec F := fun hF => by
  obtain ⟨tun, sent, h1, h2, h3, rest, h4, _⟩ := (hF id N r hd rfl (fun _ _ _ _ h => h)).2 (by rw [hh]; decide)
  apply h; rw [← hv sent h1]
  unfold sentOf; rw [h4]
  by_cases e : r.tunnelHost.getD [] = []
  · rw [h2 e]; rfl
  · obtain ⟨d, h5, _⟩ := h3 e; rw [h5]; rfl
theorem not_doAuth : ¬DoOpenSpec doAuth := do_no _ {} (ro0 [(cs "Proxy-Authorization", [120])] [] (some [116])) rfl (by constructor <;> decide) (cs "Proxy-Authorization") none
  (by
    intro sent h
    cases h1 : dget sent (cs "Proxy-Authorization") with
    | none => rfl
    | some v => exact absurd ⟨by decide, rfl⟩ ((h.2 _ _).1 h1).2) (by decide +kernel)
theorem not_doOrder : ¬DoOpenSpec doOrder := do_no _ {} (ro0 [([65], [49])] [([65], [50])] none) rfl (by constructor <;> decide) [65] (some [49])
  (fun sent h => (h.2 _ _).2 ⟨.inr ⟨by decide, [65], rfl, by decide +kernel⟩, by rintro ⟨h, _⟩; exact h rfl⟩) (by decide +kernel)
theorem not_doClose : ¬DoOpenSpec doClose := do_no _ {} (ro0 [] [] none) rfl (by constructor <;> decide) (cs "Connection") (some (cs "close"))
  (fun sent h => (h.2 _ _).2 ⟨.inl ⟨rfl, rfl⟩, by rintro ⟨h, _⟩; exact h rfl⟩) (by decide +kernel)
theorem not_doLeave : ¬DoOpenSpec doLeave := fun hF => by
  obtain ⟨tun, sent, _, h2, _, rest, h4, h5, _⟩ := (hF id ⟨some (true, 1), none, false⟩ (ro0 [] [] none) (by constructor <;> decide) rfl (fun _ _ _ _ h => h)).2 (by decide)
  have := (h5 true 1 rfl).1; subst this
  have h6 : Ev.close ∈ (doLeave id ⟨some (true, 1), none, false⟩ (ro0 [] [] none)).1 := by rw [h4]; simp
  exact absurd h6 (by decide +kernel)

/-! `proxy_open` -/
abbrev PoF := (T → T) → (T → T) → (T → Except V (List Nat)) → (List Nat → T) → (T → Bool) → Rx → T → Except V (Rx × Bool)
def b64id (b : List Nat) : T := b
def pxO (r : Except V (Rx × Bool)) : Option (Rx × Bool) := r.toOption
def rx0 (type : T) : Rx := ⟨type, [104], none, [47], [117], []⟩
/-- A tunnel for http too. -/
def poTunnel : PoF := fun c u e b y r p => match parseProxy p with
  | .ok (_, _, _, h) => .ok ({ r with tunnel := some r.host, host := u h }, false)
  | .error _ => proxyOpen c u e b y r p
/-- The selector stays: the proxy is asked for the path only. -/
def poPath : PoF := fun c u e b y r p => (proxyOpen c u e b y r p).map fun x => ({ x.1 with selector := r.selector }, x.2)
/-- The bypass is not asked. -/
def poBypass : PoF := fun c u e b _ r p => proxyOpen c u e b (fun _ => false) r p
/-- Never opened anew. -/
def poAgain : PoF := fun c u e b y r p => (proxyOpen c u e b y r p).map fun x => (x.1, false)
theorem po_no (F : PoF) (p : T) (h : T) (s : Option T) (hp : parseProxy p = .ok (s, none, none, h))
    (hd : ∀ r' b, pxO (F id id .ok b64id (fun _ => false) (rx0 (cs "http")) p) = some (r', b) →
      r'.tunnel ≠ none ∨ r'.selector ≠ [117] ∨ (b = false ∧ s.getD (cs "http") ≠ cs "http")) : ¬ProxyOpenSpec F := fun hF => by
  obtain ⟨r', b, h1, ⟨_, _, _, h2⟩, _, h3⟩ := (((hF id id .ok b64id (fun _ => false) (rx0 (cs "http")) p).2 s none none h hp).2 (.inr rfl)).1 (.inl rfl)
  obtain ⟨h4, _, h5⟩ := h2 (by decide)
  rcases hd r' b (by rw [h1]; rfl) with h | h | ⟨rfl, h⟩
  · exact h h4
  · exact h h5
  · exact absurd (h3.2 ⟨h, by decide⟩) (by decide)
theorem not_poTunnel : ¬ProxyOpenSpec poTunnel := po_no _ (cs "p") (cs "p") none rfl (by
  intro r' b h; have : some (r', b) = some (⟨cs "http", cs "p", some [104], [47], [117], []⟩, false) := h.symm.trans (by decide +kernel)
  injection this with this; injection this with h1 h2; subst h1; simp)
theorem not_poPath : ¬ProxyOpenSpec poPath := po_no _ (cs "p") (cs "p") none rfl (by
  intro r' b h; have : some (r', b) = some (⟨cs "http", cs "p", none, [47], [117], []⟩, false) := h.symm.trans (by decide +kernel)
  injection this with this; injection this with h1 h2; subst h1; simp)
theorem not_poAgain : ¬ProxyOpenSpec poAgain := po_no _ (cs "ftp://p") (cs "p") (some (cs "ftp")) rfl (by
  intro r' b h; have : some (r', b) = some (⟨cs "ftp", cs "p", none, [117], [117], []⟩, false) := h.symm.trans (by decide +kernel)
  injection this with this; injection this with h1 h2; subst h2; exact .inr (.inr ⟨rfl, by decide⟩))
theorem not_poBypass : ¬ProxyOpenSpec poBypass := fun hF => by
  have := ((hF id id .ok b64id (fun _ => true) (rx0 (cs "http")) (cs "p")).2 none none none (cs "p") rfl).1 (by decide) rfl
  exact absurd (congrArg pxO this) (by decide +kernel)

/-! `redirect_request` -/
abbrev RdF := (T → T) → Int → T → Hd → T → Option (T × T × Hd)
/-- POST goes on for 307 too. -/
def rdPost : RdF := fun l c m h u => if c = 307 ∧ m = cs "POST" then some (noBlanks u, cs "GET", h) else redirect l c m h u
/-- The method is kept. -/
def rdMethod : RdF := fun l c m h u => (redirect l c m h u).map fun x => (x.1, m, x.2.2)
/-- Content-Type is kept. -/
def rdType : RdF := fun l c m h u => (redirect l c m h u).map fun x => (x.1, x.2.1, h.filter fun p => l p.1 ≠ cs "content-length")
/-- A plus sign for a space. -/
def rdPlus : RdF := fun l c m h u => (redirect l c m h u).map fun x => (u.map fun c => if c = 32 then 43 else c, x.2)
theorem not_rdPost : ¬RedirectSpec rdPost := fun hF => absurd (((hF id 307 (cs "POST") []).1 []).1 (by decide +kernel)) (by decide)
theorem not_rdMethod : ¬RedirectSpec rdMethod := fun hF =>
  absurd (((hF id 301 (cs "POST") []).2 [[]] [] (cs "POST") [] (by simp) (by simp) (by decide +kernel)).2.2.1 (by decide)) (by decide)
theorem not_rdType : ¬RedirectSpec rdType := fun hF =>
  absurd (((hF id 301 (cs "GET") [(cs "content-type", [])]).2 [[]] [] (cs "GET") [(cs "content-type", [])] (by simp) (by simp) (by decide +kernel)).2.2.2.2 (cs "content-type", []))
    (by decide +kernel)
theorem not_rdPlus : ¬RedirectSpec rdPlus := fun hF =>
  absurd ((hF id 301 (cs "GET") []).2 [[97], [98]] [97, 43, 98] (cs "GET") [] (by decide) (by simp) (by decide +kernel)).1 (by decide)

/-! `add_handler`: the handlers are numbers with their order -/
abbrev AhF := (T → Option Int) → (Nat → Nat → Bool) → Od Nat → Nat → List T → Od Nat × Bool
def lt0 (a b : Nat) : Bool := a < b
/-- Before the handlers of the same order. -/
def ahLeft : AhF := fun i l o h m => addHandler i (fun a b => !l b a) o h m
/-- Without a method of its own it is a handler all the same. -/
def ahAlways : AhF := fun i l o h m => let r := addHandler i l o h m; (if r.2 then r.1 else { r.1 with handlers := insort l h r.1.handlers }, true)
/-- The kind of an error stays a text. -/
def ahText : AhF := fun _ l o h m => addHandler (fun _ => none) l o h m
/-- `do_open` counts as the protocol `do`. -/
def ahDo : AhF := fun i l o h m => addHandler i l o h (m.map fun t => if t = cs "do_open" then cs "do_response" else t)
theorem ah_place (F : AhF) (int : T → Option Int) (m : T) (pl : Place) (hn : Names int m pl)
    (h : dget (F int lt0 ⟨[], []⟩ 1 [m]).1.filed pl = none) : ¬AddHandlerSpec F := fun hF => by
  have := (hF int lt0 ⟨[], []⟩ 1 [m]).2.2 pl 1 ⟨[m], List.Sublist.refl _, rfl, fun x => ⟨fun _ => rfl, fun hx h => by simp at h; subst h; exact hx hn⟩⟩
  rw [h] at this
  obtain ⟨a, b, _, h2, _⟩ := put_one this
  simp at h2
theorem not_ahText : ¬AddHandlerSpec ahText := ah_place _ (fun _ => some 404) (cs "http_error_404") (.error (cs "http") (.inl 404))
  ((place_iff _ _ _).1 (by decide +kernel)) (by decide +kernel)
theorem not_ahAlways : ¬AddHandlerSpec ahAlways := fun hF => by
  obtain ⟨m, h, _⟩ := (hF (fun _ => none) lt0 ⟨[], []⟩ 1 []).1.1 rfl; cases h
theorem not_ahDo : ¬AddHandlerSpec ahDo := fun hF => by
  obtain ⟨m, h, pl, h2⟩ := (hF (fun _ => none) lt0 ⟨[], []⟩ 1 [cs "do_open"]).1.1 (by decide +kernel)
  simp at h; exact h2.2.1 h
theorem not_ahLeft : ¬AddHandlerSpec ahLeft := fun hF => by
  have := (hF (fun _ => none) (fun a b => a % 10 < b % 10) ⟨[1], []⟩ 11 [cs "http_open"]).2.1
  rw [show (ahLeft (fun _ => none) (fun a b => a % 10 < b % 10) ⟨[1], []⟩ 11 [cs "http_open"]) = (⟨[11, 1], [(.openP (cs "http"), [11])]⟩, true) by rfl] at this
  obtain ⟨a, b, h1, h2, _, h4⟩ := put_one this
  match a, b with
  | [], b => simp at h1; subst h1; exact absurd (h4 1 rfl) (by decide)
  | x :: a, b => simp at h1 h2; omega

end PyLean.CoreLibs.ValMod.Uq.Wrong

namespace PyLean.CoreLibs.ValMod.Uq

def BuildValues : Prop := (∀ (C : Type) (d : DecidableEq C), @BuildSpec C d (@buildOpener C d)) ∧ ∀ H : Type, AddHandlerSpec (H := H) addHandler
theorem buildValues : BuildValues := ⟨fun _ _ => build_spec, fun _ => addHandler_spec⟩
def HttpRequestValues : Prop := ContentLengthSpec contentLength ∧ DoRequestSpec doRequest
theorem httpRequestValues : HttpRequestValues := ⟨contentLength_spec, doRequest_spec⟩
def DoOpenValues : Prop := DoOpenSpec doOpen
theorem doOpenValues : DoOpenValues := doOpen_spec
def ProxyOpenValues : Prop := ProxyOpenSpec proxyOpen
theorem proxyOpenValues : ProxyOpenValues := proxyOpen_spec
def RedirectValues : Prop := RedirectSpec redirect
theorem redirectValues : RedirectValues := redirect_spec

end PyLean.CoreLibs.ValMod.Uq
