import PyLean.TextLibs.Hs.Handler

/-! Lib/http/server.py: BaseHTTPRequestHandler.send_error (:478-529) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### `format % {'code': ..., 'message': ..., 'explain': ...}` -/
/-- What a format is made of: a character that is no %, %%, and the names in it -/
inductive Piece | char (c : Nat) | percent | codeD | codeS | message | explain
  deriving DecidableEq
def Piece.text : Piece → T
  | .char c => [c] | .percent => cs "%%" | .codeD => cs "%(code)d" | .codeS => cs "%(code)s" | .message => cs "%(message)s" | .explain => cs "%(explain)s"
def Piece.fits : Piece → Prop | .char c => c ≠ 37 | _ => True
/-- t is written as these pieces. -/
def Pieces (t : T) (l : List Piece) : Prop := t = l.flatMap Piece.text ∧ ∀ p ∈ l, p.fits
def pieces : Nat → T → Option (List Piece)
  | _, [] => some []
  | 0, _ => none
  | n + 1, c :: t => if c ≠ 37 then (pieces n t).map (.char c :: ·) else
    if t.take 1 = cs "%" then (pieces n (t.drop 1)).map (.percent :: ·)
    else if t.take 7 = cs "(code)d" then (pieces n (t.drop 7)).map (.codeD :: ·)
    else if t.take 7 = cs "(code)s" then (pieces n (t.drop 7)).map (.codeS :: ·)
    else if t.take 10 = cs "(message)s" then (pieces n (t.drop 10)).map (.message :: ·)
    else if t.take 10 = cs "(explain)s" then (pieces n (t.drop 10)).map (.explain :: ·)
    else none
theorem fits_cons {p : Piece} {t : T} {l : List Piece} (h : Pieces t l) (f : p.fits) : Pieces (p.text ++ t) (p :: l) :=
  ⟨by rw [h.1]; rfl, by
    intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · rw [e]; exact f
    · exact h.2 q hq⟩
theorem pieces_ok : ∀ {n t l}, pieces n t = some l → Pieces t l
  | _, [], l, h => by have e : l = [] := by unfold pieces at h; cases h; rfl
                      subst e; exact ⟨rfl, by simp⟩
  | 0, _ :: _, _, h => by cases h
  | n + 1, c :: t, l, h => by
    have step : ∀ {p : Piece} {k : Nat} {x : T}, t.take k = x → p.text = 37 :: x → c = 37 → p.fits → (pieces n (t.drop k)).map (p :: ·) = some l → Pieces (c :: t) l := by
      intro p k x hx hp hc hf h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have := fits_cons (p := p) (pieces_ok hr) hf
      rwa [hp, ← hx, List.cons_append, List.take_append_drop, ← hc] at this
    unfold pieces at h
    split at h
    · next q => obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h; exact fits_cons (p := .char c) (pieces_ok hr) q
    · next q =>
      have q : c = 37 := Decidable.not_not.1 q
      split at h
      · next g => exact step (p := .percent) g rfl q trivial h
      · split at h
        · next g => exact step (p := .codeD) g rfl q trivial h
        · split at h
          · next g => exact step (p := .codeS) g rfl q trivial h
          · split at h
            · next g => exact step (p := .message) g rfl q trivial h
            · split at h
              · next g => exact step (p := .explain) g rfl q trivial h
              · cases h
theorem pieces_of : ∀ {l : List Piece} {n}, (∀ p ∈ l, p.fits) → (l.flatMap Piece.text).length ≤ n → pieces n (l.flatMap Piece.text) = some l
  | [], n, _, _ => by cases n <;> rfl
  | p :: l, 0, _, h => by cases p <;> simp [Piece.text, cs] at h
  | p :: l, n + 1, f, h => by
    have ih : pieces n (l.flatMap Piece.text) = some l := pieces_of (fun q hq => f q (by simp [hq])) (by
      have : 1 ≤ p.text.length := by cases p <;> simp [Piece.text, cs]
      rw [List.flatMap_cons, List.length_append] at h; omega)
    have fp := f p (by simp)
    rw [List.flatMap_cons]
    cases p with
    | char c => show pieces (n + 1) (c :: l.flatMap Piece.text) = _; unfold pieces; exact (if_pos (show c ≠ 37 from fp)).trans (congrArg (Option.map (Piece.char c :: ·)) ih)
    | percent => show pieces (n + 1) (37 :: (cs "%" ++ l.flatMap Piece.text)) = _; unfold pieces; exact (if_neg (show ¬((37 : Nat) ≠ 37) by decide)).trans ((if_pos rfl).trans (congrArg (Option.map (Piece.percent :: ·)) ih))
    | codeD => show pieces (n + 1) (37 :: (cs "(code)d" ++ l.flatMap Piece.text)) = _; unfold pieces; exact (if_neg (show ¬((37 : Nat) ≠ 37) by decide)).trans ((if_neg (show ¬(cs "(" = cs "%") by decide)).trans ((if_pos rfl).trans (congrArg (Option.map (Piece.codeD :: ·)) ih)))
    | codeS => show pieces (n + 1) (37 :: (cs "(code)s" ++ l.flatMap Piece.text)) = _; unfold pieces; exact (if_neg (show ¬((37 : Nat) ≠ 37) by decide)).trans ((if_neg (show ¬(cs "(" = cs "%") by decide)).trans ((if_neg (show ¬(cs "(code)s" = cs "(code)d") by decide)).trans ((if_pos rfl).trans (congrArg (Option.map (Piece.codeS :: ·)) ih))))
    | message => show pieces (n + 1) (37 :: (cs "(message)s" ++ l.flatMap Piece.text)) = _; unfold pieces; exact (if_neg (show ¬((37 : Nat) ≠ 37) by decide)).trans ((if_neg (show ¬(cs "(" = cs "%") by decide)).trans ((if_neg (show ¬(cs "(messag" = cs "(code)d") by decide)).trans ((if_neg (show ¬(cs "(messag" = cs "(code)s") by decide)).trans ((if_pos rfl).trans (congrArg (Option.map (Piece.message :: ·)) ih)))))
    | explain => show pieces (n + 1) (37 :: (cs "(explain)s" ++ l.flatMap Piece.text)) = _; unfold pieces; exact (if_neg (show ¬((37 : Nat) ≠ 37) by decide)).trans ((if_neg (show ¬(cs "(" = cs "%") by decide)).trans ((if_neg (show ¬(cs "(explai" = cs "(code)d") by decide)).trans ((if_neg (show ¬(cs "(explai" = cs "(code)s") by decide)).trans ((if_neg (show ¬(cs "(explain)s" = cs "(message)s") by decide)).trans ((if_pos rfl).trans (congrArg (Option.map (Piece.explain :: ·)) ih))))))
theorem pieces_iff {t l} : Pieces t l ↔ pieces t.length t = some l := ⟨fun h => by obtain ⟨rfl, f⟩ := h; exact pieces_of f (Nat.le_refl _), pieces_ok⟩
/-- What stands for a piece: code as a number or by str(), the two texts by str() -/
def fillM (n : Int) (m e : V) : List Piece → M T
  | [] => return []
  | p :: l => do
    let t ← (match p with | .char c => return [c] | .percent => return [37] | .codeD | .codeS => numT n | .message => strM m | .explain => strM e : M T)
    let r ← fillM n m e l; return t ++ r
def Fill {β : Type} (n : Int) (m e : V) (w : World) (y : R β) : List Piece → S → (T → S → Prop) → Prop
  | [], s, K => K [] s
  | p :: l, s, K =>
    let Go : T → S → Prop := fun t s => Fill n m e w y l s fun r s => K (t ++ r) s
    match p with | .char c => Go [c] s | .percent => Go [37] s | .codeD | .codeS => IsNumT n s y fun t => Go t s | .message => Str m w s y Go | .explain => Str e w s y Go
theorem fill_iff {β : Type} {n m e w} {y : R β} : ∀ {l s K} {k : T → S → R β}, (∀ t s, K t s ↔ y = k t s) → (Fill n m e w y l s K ↔ y = Then (fillM n m e l w s) k)
  | [], _, _, _, h => h _ _
  | p :: l, s, K, k, h => by
    have go : ∀ t s, (Fill n m e w y l s fun r s => K (t ++ r) s) ↔ y = Then (fillM n m e l w s) fun r s => k (t ++ r) s := fun t s => fill_iff fun _ _ => h _ _
    have num : (IsNumT n s y fun t => Fill n m e w y l s fun r s => K (t ++ r) s) ↔ y = Then (numT n w s) fun t s => Then (fillM n m e l w s) fun r s => k (t ++ r) s := by
      unfold IsNumT; rw [show numT n = if Long n then raise limitX else pure (Bd.num n) from rfl, ite_run, then_ite]; exact if_iff Iff.rfl (go _ _)
    unfold Fill fillM; simp only [bind_run, then_then, pure_run, then_ok]
    cases p with
    | char c => exact go _ _
    | percent => exact go _ _
    | codeD => exact num
    | codeS => exact num
    | message => exact str_iff go
    | explain => exact str_iff go

/-! ### send_error -/
def surrogate (c : Nat) : Bool := decide (0xd800 ≤ c) && decide (c ≤ 0xdfff)
/-- `t.encode('UTF-8', 'replace')`: a surrogate is a question mark. -/
def utf8R (t : T) : T := t.flatMap fun c => if surrogate c = true then [63] else UnicodeObj.utf8EncodeChar c
abbrev ErrArgs := V × V × Option V × Option V
def two (v : V) : M (V × V) := match v with | .cons a (.cons b .nil) => return (a, b) | _ => raise badShape
def Two {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := (∀ a b, v = V.list [a, b] → K a b) ∧ ((∀ a b, v ≠ V.list [a, b]) → y = (.error badShape, s))
theorem two_iff' {β : Type} {v w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : Two v s y K ↔ y = Then (two v w s) k := by
  unfold Two two; split
  · next a b => exact ⟨fun l => (h a b).1 (l.1 a b rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h a b).2 l), fun q => absurd rfl (q a b)⟩⟩
  · next n => exact ⟨fun l => l.2 fun a b q => n a b q, fun l => ⟨fun a b q => absurd q (n a b), fun _ => l⟩⟩
def geNumX (v : V) : X := typeX (cs "'>=' not supported between instances of '" ++ (typeName v ++ cs "' and 'int'"))
def nameless (n : Int) : Prop := n < 200 ∨ n = 204 ∨ n = 205 ∨ n = 304
instance {n} : Decidable (nameless n) := inferInstanceAs (Decidable (_ ∨ _))
def pageM (o : V) (n : Int) (m e : V) : M T := do
  let f ← readP o "error_message_format"
  let m ← call "html.escape" [m] [(cs "quote", .bool false)]; let e ← call "html.escape" [e] [(cs "quote", .bool false)]
  match f with | .str f => (match pieces f.length f with | some l => do let t ← fillM n m e l; return utf8R t | none => raise badShape) | _ => raise badShape
def finish (o : V) (b : T) : M V := do
  let _ ← meth o "end_headers"
  if (← truthM (← neM (← readP o "command") (cs "HEAD"))) = true then do
    if b = [] then return .none else do let _ ← meth (← readP o "wfile") "write" [bytesV b]; return .none
  else return .none
def texts (o code : V) : M (V × V) := do two (← itemGet (← readP o "responses") code)
def sendError (a : ErrArgs) : M V := do
  let (o, code, msg, expl) := a
  let r ← tryE (texts o code) ["KeyError"]
  let p : V × V := match r with | .inl _ => (st "???", st "???") | .inr p => p
  let m := if dflt msg .none = .none then p.1 else dflt msg .none
  let e := if dflt expl .none = .none then p.2 else dflt expl .none
  let _ ← meth o "log_error" [st "code %d, message %s", code, m]; let _ ← meth o "send_response" [code, m]; let _ ← meth o "send_header" [st "Connection", st "close"]
  match numC code with
  | none => if plain code = true then raise (geNumX code) else raise badShape
  | some n =>
    if nameless n then finish o [] else do
      let b ← pageM o n m e
      let q ← readP o "send_header"; let c ← readP o "error_content_type"; let _ ← callV q [st "Content-Type", c]
      let _ ← meth o "send_header" [st "Content-Length", .str (Bd.num b.length)]
      finish o b
def Page (o : V) (n : Int) (m e : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := ReadP o "error_message_format" w s y fun f s => On (w.ask "html.escape" [m] s [(cs "quote", .bool false)]) y fun m s => On (w.ask "html.escape" [e] s [(cs "quote", .bool false)]) y fun e s =>
  TextOr f (fun f => (∀ l, Pieces f l → Fill n m e w y l s fun t s => K (utf8R t) s) ∧ ((¬∃ l, Pieces f l) → y = (.error badShape, s))) (y = (.error badShape, s))
theorem page_iff {o n m e w s} {y : R V} {K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : Page o n m e w s y K ↔ y = Then (pageM o n m e w s) k := by
  unfold Page pageM; sl0
  refine readP_iff fun f _ => on_iff fun _ _ => on_iff fun _ _ => ?_
  refine (isText_cases (n := f) (y := y) (a := fun f => Then ((match pieces f.length f with | some l => do let t ← fillM n _ _ l; return utf8R t | none => raise badShape : M T) w _) k) (b := fun _ => (.error badShape, _)) (fun f => ?_) Iff.rfl).trans (by cases f <;> rfl)
  cases q : pieces f.length f with
  | none => exact ⟨fun l => l.2 fun ⟨l, h⟩ => (by rw [pieces_iff.1 h] at q; cases q), fun l => ⟨fun _ h => (by rw [pieces_iff.1 h] at q; cases q), fun _ => l⟩⟩
  | some l =>
    refine Iff.trans ⟨fun x => x.1 l (pieces_iff.2 q), fun x => ⟨fun _ h => (by rw [pieces_iff.1 h] at q; cases q; exact x), fun n => absurd ⟨l, pieces_iff.2 q⟩ n⟩⟩ ?_
    dsimp only; simp only [bind_run, then_then, pure_run, then_ok]; exact fill_iff fun _ _ => h _ _
def IsNew {β : Type} (v : V) (t : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (plain v = true → (v = .str (cs t) → K false s) ∧ (¬v = .str (cs t) → K true s)) ∧ (¬plain v = true → On (w.ask "!=" [v, .str (cs t)] s) y fun b s => Truth b w s y K)
theorem isNew_iff {β : Type} {v t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsNew v t w s y K ↔ y = Then (neM v (cs t) w s) fun b s => Then (truthM b w s) k := by
  unfold IsNew neM; sl0
  refine if_iff ?_ (on_iff fun _ _ => truth_iff fun _ _ => h _ _)
  have e : sameV v (.str (cs t)) = decide (v = .str (cs t)) := by unfold sameV; cases v <;> simp [numOf]
  have tr : ∀ b : Bool, truthM (V.bool b) w s = (.ok b, s) := fun b => rfl
  refine (if_iff (h _ _) (h _ _)).trans ?_
  rw [tr, then_ok, e]; by_cases q : v = .str (cs t)
  · rw [if_pos q, decide_eq_true q]; rfl
  · rw [if_neg q, decide_eq_false q]; rfl
def Finish (o : V) (b : T) (w : World) (s : S) (y : R V) : Prop := Meth o "end_headers" [] w s y fun _ s => ReadP o "command" w s y fun c s => IsNew c "HEAD" w s y fun h s =>
  (h = true → (b = [] → y = (.ok .none, s)) ∧ (¬b = [] → ReadP o "wfile" w s y fun f s => Meth f "write" [bytesV b] w s y fun _ s => y = (.ok .none, s))) ∧ (¬h = true → y = (.ok .none, s))
theorem finish_iff {o b w s y} : Finish o b w s y ↔ y = finish o b w s := by
  unfold Finish finish; sl0; exact meth_iff fun _ _ => readP_iff fun _ _ => isNew_iff fun _ _ => if_iff (by sl) Iff.rfl
def SendErrorAt (a : ErrArgs) (w : World) (s : S) (y : R V) : Prop := ∀ msg, Arg a.2.2.1 .none msg → ∀ expl, Arg a.2.2.2 .none expl →
  let Go : V → V → S → Prop := fun short long s => ∀ m, ((msg = .none → m = short) ∧ (¬msg = .none → m = msg)) → ∀ e, ((expl = .none → e = long) ∧ (¬expl = .none → e = expl)) →
    Meth a.1 "log_error" [.str (cs "code %d, message %s"), a.2.1, m] w s y fun _ s => Meth a.1 "send_response" [a.2.1, m] w s y fun _ s => Meth a.1 "send_header" [.str (cs "Connection"), .str (cs "close")] w s y fun _ s =>
    (∀ n, numC a.2.1 = some n → (nameless n → Finish a.1 [] w s y) ∧ (¬nameless n → Page a.1 n m e w s y fun b s => ReadP a.1 "send_header" w s y fun q s => ReadP a.1 "error_content_type" w s y fun c s => Called q [.str (cs "Content-Type"), c] [] w s y fun _ s =>
      Meth a.1 "send_header" [.str (cs "Content-Length"), .str (Bd.num b.length)] w s y fun _ s => Finish a.1 b w s y)) ∧
    (numC a.2.1 = none → (plain a.2.1 = true → y = (.error (geNumX a.2.1), s)) ∧ (¬plain a.2.1 = true → y = (.error badShape, s)))
  Attempt (fun r : R (V × V) => ReadP a.1 "responses" w s r fun t s => ItemGet t a.2.1 w s r fun v s => Two v s r fun x z => r = (.ok (x, z), s)) ["KeyError"] y (fun _ s => Go (.str (cs "???")) (.str (cs "???")) s) fun p s => Go p.1 p.2 s
theorem pick_iff {a b m : V} : ((a = .none → m = b) ∧ (¬a = .none → m = a)) ↔ m = if a = .none then b else a := by by_cases q : a = .none <;> simp [q]
theorem sendError_iff {a w s y} : SendErrorAt a w s y ↔ y = sendError a w s := by
  unfold SendErrorAt sendError tryE; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [one_iff fun _ => pick_iff]
  rw [bind_run, try_run, then_else]; simp only [bind_run, then_then, pure_run, then_ok, else_some]
  have go : ∀ m e s, (Meth a.1 "log_error" [.str (cs "code %d, message %s"), a.2.1, m] w s y fun _ s => Meth a.1 "send_response" [a.2.1, m] w s y fun _ s => Meth a.1 "send_header" [.str (cs "Connection"), .str (cs "close")] w s y fun _ s =>
    (∀ n, numC a.2.1 = some n → (nameless n → Finish a.1 [] w s y) ∧ (¬nameless n → Page a.1 n m e w s y fun b s => ReadP a.1 "send_header" w s y fun q s => ReadP a.1 "error_content_type" w s y fun c s => Called q [.str (cs "Content-Type"), c] [] w s y fun _ s =>
      Meth a.1 "send_header" [.str (cs "Content-Length"), .str (Bd.num b.length)] w s y fun _ s => Finish a.1 b w s y)) ∧
    (numC a.2.1 = none → (plain a.2.1 = true → y = (.error (geNumX a.2.1), s)) ∧ (¬plain a.2.1 = true → y = (.error badShape, s)))) ↔ y = (do
      let _ ← meth a.1 "log_error" [st "code %d, message %s", a.2.1, m]; let _ ← meth a.1 "send_response" [a.2.1, m]; let _ ← meth a.1 "send_header" [st "Connection", st "close"]
      match numC a.2.1 with
      | none => if plain a.2.1 = true then raise (geNumX a.2.1) else raise badShape
      | some n =>
        if nameless n then finish a.1 [] else do
          let b ← pageM a.1 n m e
          let q ← readP a.1 "send_header"; let c ← readP a.1 "error_content_type"; let _ ← callV q [st "Content-Type", c]
          let _ ← meth a.1 "send_header" [st "Content-Length", .str (Bd.num b.length)]
          finish a.1 b : M V) w s := by
    intro m e s
    simp only [bind_run, st]
    refine meth_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => ?_
    cases numC a.2.1 with
    | none => refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_; dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
    | some n =>
      refine Iff.trans ⟨fun l => l.1 n rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
      dsimp only; rw [ite_run]; refine if_iff finish_iff ?_
      simp only [bind_run]
      exact page_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => meth_iff fun _ _ => finish_iff
  refine attempt_iff (fun r => ?_) (fun _ _ => (go _ _ _).trans ?_) fun _ _ => (go _ _ _).trans ?_
  · unfold texts; sl0; exact readP_iff fun _ _ => itemGet_iff fun v s => (two_iff' (w := w) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
  · simp only [bind_run]; rfl
  · simp only [bind_run]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
