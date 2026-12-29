import PyLean.TextLibs.Sl.Conn

/-! Lib/smtplib.py: the commands of SMTP: helo, ehlo, has_extn, help, rset, _rset, noop, mail, rcpt, data, verify, expn, ehlo_or_helo_if_needed (:442-621) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The tuple (code, msg) -/
abbrev pair (c : Int) (m : V) : V := V.list [.int c, m]

/-- `len(v)`: of bytes and a bytearray how many bytes they have -/
def lenB (v : V) : M Int := match rawIn v with | some t => return t.length | none => lenM v
def LenB {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ t, rawIn v = some t → K t.length s) ∧ (rawIn v = none → Len v w s y K)
theorem lenB_iff {β : Type} {v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LenB v w s y K ↔ y = Then (lenB v w s) k := by
  unfold LenB lenB; cases rawIn v with
  | some t => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => (len_iff h).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (len_iff h).2 l⟩⟩
/-- `for x in v`: bytes have numbers in them. -/
def iterB (v : V) : M (List V) := match rawIn v with | some t => return t.map fun c : Nat => V.int c | none => iterM v
def IterB {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ t, rawIn v = some t → K (t.map fun c : Nat => V.int c) s) ∧ (rawIn v = none → Iter v w s y K)
theorem iterB_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IterB v w s y K ↔ y = Then (iterB v w s) k := by
  unfold IterB iterB; cases rawIn v with
  | some t => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => (iter_iff h).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (iter_iff h).2 l⟩⟩
/-- The members for `' '.join(v)`: a TypeError of the asking gets another text. -/
def joinX : X := typeX (cs "can only join an iterable")
def iterJ (v : V) : M (List V) := tryX (iterB v) ["TypeError"] fun _ => raise joinX
def IterJ {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Attempt (fun r => IterB v w s r fun l s => r = (.ok l, s)) ["TypeError"] y (fun _ s => y = (.error (typeX (cs "can only join an iterable")), s)) K
theorem iterJ_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IterJ v w s y K ↔ y = Then (iterJ v w s) k := by
  unfold IterJ iterJ; rw [try_run, then_else]
  exact attempt_iff (fun r => (iterB_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => Iff.rfl) h
/-- `' '.join(l)`; i counts the members before l. -/
def joinSp (k : Kinds) : Nat → List V → M T
  | _, [] => return []
  | i, v :: l => match k.see v with | .str t => do let r ← joinSp k (i + 1) l; return if l = [] then t else t ++ 32 :: r | _ => raise (notStrX i (k.of v))
def JoinSp {β : Type} (k : Kinds) (w : World) (s : S) (y : R β) : Nat → List V → (T → Prop) → Prop
  | _, [], K => K []
  | i, v :: l, K => (∀ t, k.see v = .str t → JoinSp k w s y (i + 1) l fun r => (l = [] → K t) ∧ (¬l = [] → K (t ++ 32 :: r))) ∧
    ((∀ t, k.see v ≠ .str t) → y = (.error (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 (k.of v) ++ cs " found"))))), s))
theorem joinSp_iff {β : Type} {c w s} {y : R β} : ∀ {l i K} {k : T → S → R β}, (∀ t, K t ↔ y = k t s) → (JoinSp c w s y i l K ↔ y = Then (joinSp c i l w s) k)
  | [], _, _, _, h => h _
  | v :: l, i, K, k, h => by
    unfold JoinSp joinSp
    refine (isText_cases (n := c.see v) (y := y) (a := fun t => Then (joinSp c (i + 1) l w s) fun r s => k (if l = [] then t else t ++ 32 :: r) s) (b := fun _ => (.error (notStrX i (c.of v)), s)) (fun t => joinSp_iff fun r => ?_) Iff.rfl).trans ?_
    · by_cases q : l = []
      · rw [if_pos q]; exact ⟨fun a => (h _).1 (a.1 q), fun a => ⟨fun _ => (h _).2 a, fun n => absurd q n⟩⟩
      · rw [if_neg q]; exact ⟨fun a => (h _).1 (a.2 q), fun a => ⟨fun n => absurd n q, fun _ => (h _).2 a⟩⟩
    · cases c.see v <;> dsimp only <;> first | rfl | rw [bind_run, then_then]; rfl

/-! ### helo and ehlo -/
/-- `self.putcmd(cmd, name or self.local_hostname)`; self.putcmd is read first. -/
def greet (o : V) (cmd : M V) (name : V) : M V := do let p ← readP o "putcmd"; let c ← cmd; if (← truthM name) = true then callV p [c, name] else do let h ← readP o "local_hostname"; callV p [c, h]
def Name {β : Type} (o p c name : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Truth name w s y fun b s => (b = true → Called p [c, name] [] w s y K) ∧ (¬b = true → ReadP o "local_hostname" w s y fun h s => Called p [c, h] [] w s y K)
def heloA (a : V × Option V) : M V := do
  let _ ← greet a.1 (return st "helo") (dflt a.2 (st ""))
  let (c, m) ← replyM (← meth a.1 "getreply"); let _ ← setV a.1 "helo_resp" m; return pair c m
def HeloAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ name, Arg a.2 (.str (cs "")) name → ReadP a.1 "putcmd" w s y fun p s => Name a.1 p (.str (cs "helo")) name w s y fun _ s =>
  Meth a.1 "getreply" [] w s y fun r s => Reply r s y fun c m => Put a.1 "helo_resp" m w s y fun s => y = (.ok (V.list [.int c, m]), s)
theorem helo_iff {a w s y} : HeloAt a w s y ↔ y = heloA a w s := by unfold HeloAt heloA; rw [one_iff fun _ => arg_iff]; unfold greet Name pair; sl
/-- An ascii letter as a small one -/
def low (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def isAlnum (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57) || decide (65 ≤ c ∧ c ≤ 90) || decide (97 ≤ c ∧ c ≤ 122)
def isWord (c : Nat) : Bool := isAlnum c || decide (c = 45)
/-- OLDSTYLE_AUTH, `auth=(.*)` in small or great letters: what is behind the = -/
def oldAuth (t : T) : Option T := if (t.take 5).map low = cs "auth=" then some (t.drop 5) else none
/-- `[A-Za-z0-9][A-Za-z0-9\-]*` at the beginning, and what is behind it -/
def feature : T → Option (T × T) | [] => none | c :: r => if isAlnum c = true then some (c :: r.takeWhile isWord, r.dropWhile isWord) else none
/-- A line of the answer: an old auth line, a feature with its parameters, or neither -/
def LineIs (t : T) (Old : T → Prop) (Feat : T → T → Prop) (No : Prop) : Prop := (∀ a r, t = a ++ r → a.map low = cs "auth=" → Old r) ∧ ((¬∃ a r, t = a ++ r ∧ a.map low = cs "auth=") →
  (∀ c n r, t = c :: (n ++ r) → isAlnum c = true → (∀ d ∈ n, isWord d = true) → (∀ d, r.head? = some d → isWord d = false) → Feat (c :: n) r) ∧ ((∀ c, t.head? = some c → isAlnum c = false) → No))
theorem oldAuth_some {t r} : oldAuth t = some r ↔ ∃ a, t = a ++ r ∧ a.map low = cs "auth=" := by
  unfold oldAuth; constructor
  · intro h; split at h
    · next q => cases h; exact ⟨t.take 5, (List.take_append_drop 5 t).symm, q⟩
    · cases h
  · rintro ⟨a, rfl, h⟩
    have l : a.length = 5 := by rw [← List.length_map (f := low), h]; rfl
    rw [← l, List.take_left, List.drop_left, if_pos h]
theorem lineIs_iff {β : Type} {t O F N} {y : R β} {o : T → R β} {f : T → T → R β} {n : R β} (h1 : ∀ r, O r ↔ y = o r) (h2 : ∀ a b, F a b ↔ y = f a b) (h3 : N ↔ y = n) : LineIs t O F N ↔ y = (match oldAuth t with | some r => o r | none => match feature t with | some (a, b) => f a b | none => n) := by
  unfold LineIs
  cases e : oldAuth t with
  | some r =>
    obtain ⟨a, q, h⟩ := oldAuth_some.1 e
    exact ⟨fun l => (h1 r).1 (l.1 a r q h), fun l => ⟨fun a' r' q' h' => (by have := oldAuth_some.2 ⟨a', q', h'⟩; rw [e] at this; cases this; exact (h1 r).2 l), fun g => absurd ⟨a, r, q, h⟩ g⟩⟩
  | none =>
    have g : ¬∃ a r, t = a ++ r ∧ a.map low = cs "auth=" := fun ⟨a, r, q⟩ => by rw [oldAuth_some.2 ⟨a, q⟩] at e; cases e
    refine Iff.trans ⟨fun l => l.2 g, fun l => ⟨fun a r q h => absurd ⟨a, r, q, h⟩ g, fun _ => l⟩⟩ ?_
    cases t with
    | nil => exact ⟨fun l => h3.1 (l.2 (by simp)), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => h3.2 l⟩⟩
    | cons c r =>
      unfold feature; dsimp only
      by_cases q : isAlnum c = true
      · rw [if_pos q]
        obtain ⟨n, r, rfl, hn, hr⟩ := split_has isWord r
        rw [(split_at _ hn hr).1, (split_at _ hn hr).2]
        refine ⟨fun l => (h2 _ _).1 (l.1 c n r rfl q hn hr), fun l => ⟨fun c' n' r' e' _ hn' hr' => ?_, fun k => absurd q (by rw [k c rfl]; decide)⟩⟩
        obtain ⟨rfl, e2⟩ := List.cons.inj e'
        have a1 := split_at isWord hn hr; have a2 := split_at isWord hn' hr'
        rw [e2] at a1; obtain ⟨rfl, rfl⟩ : n = n' ∧ r = r' := ⟨a1.1.symm.trans a2.1, a1.2.symm.trans a2.2⟩
        exact (h2 _ _).2 l
      · rw [if_neg q]
        exact ⟨fun l => h3.1 (l.2 fun d hd => by cases hd; simpa using q), fun l => ⟨fun c' _ _ e' q' => (by cases e'; exact absurd q' q), fun _ => h3.2 l⟩⟩
/-- `self.esmtp_features["auth"] = self.esmtp_features.get("auth", "") + " " + r` -/
def addAuth (o : V) (r : T) : M V := do
  let f ← readP o "esmtp_features"; let g ← meth f "get" [st "auth", st ""]; let x ← plusM g (st " "); let x ← plusM x (.str r)
  let d ← readP o "esmtp_features"; itemSet d (st "auth") x
def AddAuth {β : Type} (o : V) (r : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "esmtp_features" w s y fun f s => Meth f "get" [.str (cs "auth"), .str (cs "")] w s y fun g s => Plus g (.str (cs " ")) w s y fun x s => Plus x (.str r) w s y fun x s =>
  ReadP o "esmtp_features" w s y fun d s => ItemSet d (.str (cs "auth")) x w s y K
theorem addAuth_iff {β : Type} {o r w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : AddAuth o r w s y K ↔ y = Then (addAuth o r w s) k := by
  unfold AddAuth addAuth; simp only [bind_run, then_then]
  exact readP_iff fun _ _ => meth_iff fun _ _ => plus_iff fun _ _ => plus_iff fun _ _ => readP_iff fun _ _ => itemSet_iff h
def lineM (o : V) (t : T) : M V := match oldAuth t with
  | some r => addAuth o r
  | none => match feature t with
    | some (n, r) => if n.map low = cs "auth" then addAuth o (strip r) else do let d ← readP o "esmtp_features"; itemSet d (.str (n.map low)) (.str (strip r))
    | none => return .none
def LineAt {β : Type} (o : V) (t : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := LineIs t (fun r => AddAuth o r w s y K) (fun n r => ∀ p, Trim r p → (n.map low = cs "auth" → AddAuth o p w s y K) ∧ (¬n.map low = cs "auth" → ReadP o "esmtp_features" w s y fun d s => ItemSet d (.str (n.map low)) (.str p) w s y K)) (K s)
theorem lineAt_iff {β : Type} {o t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : LineAt o t w s y K ↔ y = Then (lineM o t w s) k := by
  unfold LineAt
  refine (lineIs_iff (o := fun r => Then (addAuth o r w s) k) (f := fun n r => Then ((if n.map low = cs "auth" then addAuth o (strip r) else do let d ← readP o "esmtp_features"; itemSet d (.str (n.map low)) (.str (strip r)) : M V) w s) k) (n := k .none s)
    (fun _ => addAuth_iff h) (fun n r => ?_) (h _ _)).trans ?_
  · rw [one_iff fun _ => trim_iff, ite_run, then_ite, bind_run, then_then]; exact if_iff (addAuth_iff h) (readP_iff fun _ _ => itemSet_iff h)
  · unfold lineM; cases oldAuth t with
    | some r => rfl
    | none => dsimp only; cases feature t <;> rfl
def linesM (o : V) : List T → M V | [] => return .none | t :: l => do let _ ← lineM o t; linesM o l
def LinesAt {β : Type} (o : V) (w : World) (y : R β) (K : S → Prop) : List T → S → Prop | [], s => K s | t :: l, s => LineAt o t w s y fun s => LinesAt o w y K l s
theorem linesAt_iff {β : Type} {o w} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ∀ {l s}, LinesAt o w y K l s ↔ y = Then (linesM o l w s) k
  | [], _ => h _ _
  | _ :: _, _ => by unfold LinesAt linesM; rw [bind_run, then_then]; exact lineAt_iff fun _ _ => linesAt_iff h
/-- The lines behind the first one -/
def laterLines (t : T) : List T := (Pdb.splitC 10 t).drop 1
/-- l are the lines of t, that is t is the lines with a \n between them; the first of them plays no part. -/
def LaterLines (t : T) (l : List T) : Prop := ∃ a, t = joinNl (a :: l) ∧ ∀ x ∈ a :: l, 10 ∉ x
theorem splitC_join : ∀ {l : List T} {a}, (∀ x ∈ a :: l, 10 ∉ x) → Pdb.splitC 10 (joinNl (a :: l)) = a :: l
  | l, [], h => by
    cases l with
    | nil => rfl
    | cons b l => show Pdb.splitC 10 (10 :: joinNl (b :: l)) = _; unfold Pdb.splitC; rw [if_pos rfl, splitC_join fun x hx => h x (by simp [hx])]
  | l, c :: a, h => by
    have hc : c ≠ 10 := fun e => h (c :: a) (by simp) (by simp [e])
    have ih := splitC_join (l := l) (a := a) fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fun q => h (c :: x) (by simp) (by simp [q])
      · exact h x (by simp [hx])
    have e : joinNl ((c :: a) :: l) = c :: joinNl (a :: l) := by cases l <;> rfl
    rw [e]; unfold Pdb.splitC; rw [if_neg hc, ih]
theorem splitC_has : ∀ t : T, ∃ a l, Pdb.splitC 10 t = a :: l ∧ t = joinNl (a :: l) ∧ ∀ x ∈ a :: l, 10 ∉ x
  | [] => ⟨[], [], rfl, rfl, by simp⟩
  | c :: t => by
    obtain ⟨a, l, e, q, h⟩ := splitC_has t
    unfold Pdb.splitC; rw [e]
    by_cases hc : c = 10
    · rw [if_pos hc]; exact ⟨[], a :: l, rfl, by rw [q, hc]; rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => by rw [e]; simp) (h x)⟩
    · rw [if_neg hc]; refine ⟨c :: a, l, rfl, by rw [q]; cases l <;> rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · intro m; rcases List.mem_cons.1 m with e | m
        · exact hc e.symm
        · exact h a (by simp) m
      · exact h x (by simp [hx])
theorem laterLines_iff {t l} : LaterLines t l ↔ l = laterLines t := by
  unfold laterLines; constructor
  · rintro ⟨a, rfl, h⟩; rw [splitC_join h]; rfl
  · rintro rfl; obtain ⟨a, l, e, q, h⟩ := splitC_has t; rw [e]; exact ⟨a, q, h⟩
def assertX (t : T) : X := builtinX "AssertionError" [] t
def ehloRest (o : V) (c : Int) (m : V) : M V := do
  let _ ← setV o "ehlo_resp" m
  if c ≠ 250 then return pair c m
  else do
    let _ ← setV o "does_esmtp" (.bool true)
    let x ← readP o "ehlo_resp"
    if bytesIn x = none then do let r ← text (← call "repr" [← readP o "ehlo_resp"]); raise (assertX r)
    else do let t ← bytesM (← readP o "ehlo_resp"); let _ ← linesM o (laterLines t); return pair c m
def ehloA (a : V × Option V) : M V := do
  let e ← newM 0 (.dict .nil); let _ ← setV a.1 "esmtp_features" e
  let _ ← greet a.1 (readP a.1 "ehlo_msg") (dflt a.2 (st ""))
  let (c, m) ← replyM (← meth a.1 "getreply")
  if c = -1 then do if (← lenB m) = 0 then do let _ ← meth a.1 "close"; raise (gone (cs "Server not connected")) else ehloRest a.1 c m else ehloRest a.1 c m
/-- From `self.ehlo_resp = msg` on: the features of the lines behind the first one -/
def EhloRest (o : V) (c : Int) (m : V) (w : World) (s : S) (y : R V) : Prop := Put o "ehlo_resp" m w s y fun s => (c ≠ 250 → y = (.ok (V.list [.int c, m]), s)) ∧ (¬c ≠ 250 → Put o "does_esmtp" (.bool true) w s y fun s => ReadP o "ehlo_resp" w s y fun x s =>
  (bytesIn x = none → ReadP o "ehlo_resp" w s y fun x s => On (w.ask "repr" [x] s) y fun r s => IsText r s y fun r => y = (.error (builtinX "AssertionError" [] r), s)) ∧
  (¬bytesIn x = none → ReadP o "ehlo_resp" w s y fun x s => IsBytes x s y fun t => ∀ l, LaterLines t l → LinesAt o w y (fun s => y = (.ok (V.list [.int c, m]), s)) l s))
/-- len() of a bytes object counts its bytes. -/
def EhloAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ name, Arg a.2 (.str (cs "")) name → Put a.1 "esmtp_features" (newV s 0 (.dict .nil)) w s y fun s => ReadP a.1 "putcmd" w s y fun p s => ReadP a.1 "ehlo_msg" w s y fun c s => Name a.1 p c name w s y fun _ s =>
  Meth a.1 "getreply" [] w s y fun r s => Reply r s y fun c m => (c = -1 → LenB m w s y fun n s => (n = 0 → Meth a.1 "close" [] w s y fun _ s => y = (.error (gone (cs "Server not connected")), s)) ∧ (¬n = 0 → EhloRest a.1 c m w s y)) ∧ (¬c = -1 → EhloRest a.1 c m w s y)
theorem ehloRest_iff {o c m w s y} : EhloRest o c m w s y ↔ y = ehloRest o c m w s := by
  unfold EhloRest ehloRest; simp only [one_iff fun _ => laterLines_iff]; sl
  exact linesAt_iff (k := fun _ s => (.ok (pair c m), s)) fun _ _ => Iff.rfl
theorem ehlo_iff {a w s y} : EhloAt a w s y ↔ y = ehloA a w s := by
  unfold EhloAt ehloA; rw [one_iff fun _ => arg_iff]; unfold greet Name; sl
  all_goals first | exact ehloRest_iff | (refine lenB_iff fun _ _ => ?_; refine if_iff ?_ ehloRest_iff; sl)

/-! ### has_extn, help, rset, _rset, noop -/
def lowerM (v : V) : M V := textOr v (fun t => return .str (lowerT' t)) (meth v "lower")
def Lower {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => K (.str (lowerT' t)) s) (Meth v "lower" [] w s y K)
theorem lower_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Lower v w s y K ↔ y = Then (lowerM v w s) k := textOr_then (fun _ => h _ _) (meth_iff h)
def hasExtn (o opt : V) : M V := do let n ← lowerM opt; let d ← readP o "esmtp_features"; return .bool (← inM n d)
def HasExtnAt (o opt : V) (w : World) (s : S) (y : R V) : Prop := Lower opt w s y fun n s => ReadP o "esmtp_features" w s y fun d s => InAt n d w s y fun b s => y = (.ok (.bool b), s)
theorem hasExtn_iff {o p w s y} : HasExtnAt o p w s y ↔ y = hasExtn o p w s := by unfold HasExtnAt hasExtn; simp only [bind_run]; exact lower_iff fun _ _ => by sl
def helpA (a : V × Option V) : M V := do let _ ← meth a.1 "putcmd" [st "help", dflt a.2 (st "")]; let (_, m) ← replyM (← meth a.1 "getreply"); return m
def HelpAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ args, Arg a.2 (.str (cs "")) args → Meth a.1 "putcmd" [.str (cs "help"), args] w s y fun _ s => Meth a.1 "getreply" [] w s y fun r s => Reply r s y fun _ m => y = (.ok m, s)
theorem help_iff {a w s y} : HelpAt a w s y ↔ y = helpA a w s := by unfold HelpAt helpA; rw [one_iff fun _ => arg_iff]; sl
def rsetM (o : V) : M V := do let _ ← setV o "command_encoding" (st "ascii"); meth o "docmd" [st "rset"]
def RsetAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "command_encoding" (.str (cs "ascii")) w s y fun s => Meth o "docmd" [.str (cs "rset")] w s y fun r s => y = (.ok r, s)
theorem rset_iff {o w s y} : RsetAt o w s y ↔ y = rsetM o w s := by unfold RsetAt rsetM; sl
def rsetSafe (o : V) : M V := tryX (do let _ ← meth o "rset"; return V.none) ["SMTPServerDisconnected"] fun _ => return V.none
def RsetSafeAt (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => Meth o "rset" [] w s r fun _ s => r = (.ok V.none, s)) ["SMTPServerDisconnected"] y (fun _ s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem rsetSafe_iff {o w s y} : RsetSafeAt o w s y ↔ y = rsetSafe o w s := by
  unfold RsetSafeAt rsetSafe; rw [quiet_run]; refine attempt_iff (fun r => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  sl
def noop (o : V) : M V := meth o "docmd" [st "noop"]
def NoopAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "docmd" [.str (cs "noop")] w s y fun r s => y = (.ok r, s)
theorem noop_iff {o w s y} : NoopAt o w s y ↔ y = noop o w s := meth_last

/-! ### mail and rcpt -/
def isUtf8 (x : V) : M Bool := do truthM (← eqM (← lowerM x) (st "smtputf8"))
/-- `any(x.lower()=='smtputf8' for x in l)`: no member behind the first that fits is looked at. -/
def anyUtf8 : List V → M Bool | [] => return false | x :: l => do if (← isUtf8 x) = true then return true else anyUtf8 l
def AnyUtf8 (w : World) (x : R Bool) : List V → S → Prop | [], s => x = (.ok false, s) | v :: l, s => Lower v w s x fun n s => Compared n (.str (cs "smtputf8")) w s x fun b s => Truth b w s x fun b s => (b = true → x = (.ok true, s)) ∧ (¬b = true → AnyUtf8 w x l s)
theorem anyUtf8_iff {w x} : ∀ {l s}, AnyUtf8 w x l s ↔ x = anyUtf8 l w s
  | [], _ => Iff.rfl
  | _ :: _, _ => by unfold AnyUtf8 anyUtf8 isUtf8; simp only [bind_run, ite_run, then_then]; exact lower_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl anyUtf8_iff
def noUtf8X : X := smtpX "SMTPNotSupportedError" (cs "SMTPUTF8 not supported by server")
/-- `options and self.does_esmtp` -/
def wanted (o opts : V) : M Bool := do if (← truthM opts) = true then do truthM (← readP o "does_esmtp") else return false
def Wanted {β : Type} (o opts : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Truth opts w s y fun b s => (b = true → ReadP o "does_esmtp" w s y fun d s => Truth d w s y K) ∧ (¬b = true → K false s)
theorem wanted_iff {β : Type} {o p w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Wanted o p w s y K ↔ y = Then (wanted o p w s) k := by
  unfold Wanted wanted; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff h) (h _ _)
/-- `' ' + ' '.join(options)` -/
def optText (k : Kinds) (opts : V) : M T := do let t ← joinSp k 0 (← iterJ (k.see opts)); return 32 :: t
def OptText {β : Type} (k : Kinds) (opts : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := IterJ (k.see opts) w s y fun l s => JoinSp k w s y 0 l fun t => K (32 :: t) s
theorem optText_iff {β : Type} {c p w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OptText c p w s y K ↔ y = Then (optText c p w s) k := by
  unfold OptText optText; simp only [bind_run, then_then, pure_run, then_ok]; exact iterJ_iff fun _ _ => joinSp_iff fun _ => h _ _
/-- `self.putcmd(cmd, "from:%s%s" % (quoteaddr(a), opts)); return self.getreply()` -/
def putAddr (k : Kinds) (o : V) (cmd pre : String) (a : V) (opts : T) : M V := do
  let p ← readP o "putcmd"; let q ← strM (← quoteaddr k a); let _ ← callV p [st cmd, .str (cs pre ++ (q ++ opts))]; meth o "getreply"
def PutAddr (k : Kinds) (o : V) (cmd pre : String) (a : V) (opts : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "putcmd" w s y fun p s => Quoted k a w s y fun q s => Str q w s y fun q s =>
  Called p [.str (cs cmd), .str (cs pre ++ (q ++ opts))] [] w s y fun _ s => Meth o "getreply" [] w s y fun r s => y = (.ok r, s)
theorem putAddr_iff {k o c p a t w s y} : PutAddr k o c p a t w s y ↔ y = putAddr k o c p a t w s := by unfold PutAddr putAddr; simp only [bind_run]; exact readP_iff fun _ _ => quoted_iff fun _ _ => by sl
abbrev MailArgs := Kinds × V × V × Option V
theorem noStop_all {α : Type} {a : R α} {Q : R α → Prop} : (∀ z, NoStop a z → Q z) ↔ Q (noStop a) := one_iff (c := noStop a) fun _ => noStop_iff
def mailA (a : MailArgs) : M V := do
  let (k, o, sender, opts) := a; let opts := dflt opts .nil
  let go : M V := do let t ← optText k opts; putAddr k o "mail" "from:" sender t
  if (← wanted o opts) = true then do
    let l ← iterB (k.see opts)
    if (← noStopM (anyUtf8 l)) = true then do
      if (← truthM (← meth o "has_extn" [st "smtputf8"])) = true then do let _ ← setV o "command_encoding" (st "utf-8"); go else raise noUtf8X
    else go
  else putAddr k o "mail" "from:" sender []
/-- A StopIteration that comes out of the generator is a RuntimeError. -/
def MailAt (a : MailArgs) (w : World) (s : S) (y : R V) : Prop := ∀ opts, Arg a.2.2.2 .nil opts →
  let Go : S → Prop := fun s => OptText a.1 opts w s y fun t s => PutAddr a.1 a.2.1 "mail" "from:" a.2.2.1 t w s y
  Wanted a.2.1 opts w s y fun b s => (b = true → IterB (a.1.see opts) w s y fun l s => ∀ x, AnyUtf8 w x l s → ∀ z, NoStop x z → On z y fun b s =>
      (b = true → Meth a.2.1 "has_extn" [.str (cs "smtputf8")] w s y fun h s => Truth h w s y fun b s => (b = true → Put a.2.1 "command_encoding" (.str (cs "utf-8")) w s y fun s => Go s) ∧ (¬b = true → y = (.error (smtpX "SMTPNotSupportedError" (cs "SMTPUTF8 not supported by server")), s))) ∧ (¬b = true → Go s)) ∧
    (¬b = true → PutAddr a.1 a.2.1 "mail" "from:" a.2.2.1 [] w s y)
theorem mail_iff {a w s y} : MailAt a w s y ↔ y = mailA a w s := by
  unfold MailAt mailA noUtf8X; rw [one_iff fun _ => arg_iff]
  have go : ∀ s, (OptText a.1 (dflt a.2.2.2 .nil) w s y fun t s => PutAddr a.1 a.2.1 "mail" "from:" a.2.2.1 t w s y) ↔ y = (do let t ← optText a.1 (dflt a.2.2.2 .nil); putAddr a.1 a.2.1 "mail" "from:" a.2.2.1 t : M V) w s := fun s => by
    rw [bind_run]; exact optText_iff fun _ _ => putAddr_iff
  simp only [one_iff fun _ => anyUtf8_iff, noStop_all]
  rw [bind_run]
  refine wanted_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff ?_ putAddr_iff
  rw [bind_run]; refine iterB_iff fun _ _ => ?_
  rw [bind_run]; refine on_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff ?_ (go _)
  sl
  exact go _
def rcptA (a : MailArgs) : M V := do
  let (k, o, recip, opts) := a; let opts := dflt opts .nil
  if (← wanted o opts) = true then do let t ← optText k opts; putAddr k o "rcpt" "to:" recip t else putAddr k o "rcpt" "to:" recip []
def RcptAt (a : MailArgs) (w : World) (s : S) (y : R V) : Prop := ∀ opts, Arg a.2.2.2 .nil opts → Wanted a.2.1 opts w s y fun b s =>
  (b = true → OptText a.1 opts w s y fun t s => PutAddr a.1 a.2.1 "rcpt" "to:" a.2.2.1 t w s y) ∧ (¬b = true → PutAddr a.1 a.2.1 "rcpt" "to:" a.2.2.1 [] w s y)
theorem rcpt_iff {a w s y} : RcptAt a w s y ↔ y = rcptA a w s := by
  unfold RcptAt rcptA; rw [one_iff fun _ => arg_iff]; dsimp only; rw [bind_run]
  refine wanted_iff fun _ _ => ?_
  rw [ite_run]; refine if_iff ?_ putAddr_iff
  rw [bind_run]; exact optText_iff fun _ _ => putAddr_iff

/-! ### data, verify, expn, ehlo_or_helo_if_needed -/
def crlfEnd (t : T) : T := if t.drop (t.length - 2) = [13, 10] then t else t ++ [13, 10]
/-- The data as they are sent: a line end behind them when they have none, and a line with one period -/
def SentAs (q u : T) : Prop := ((∃ r, q = r ++ [13, 10]) → u = q ++ [46, 13, 10]) ∧ ((¬∃ r, q = r ++ [13, 10]) → u = q ++ [13, 10, 46, 13, 10])
theorem sentAs_iff {q u} : SentAs q u ↔ u = crlfEnd q ++ [46, 13, 10] := by
  have e : (∃ r, q = r ++ [13, 10]) ↔ q.drop (q.length - 2) = [13, 10] := ⟨fun ⟨r, h⟩ => by rw [h]; simp, fun h => ⟨q.take (q.length - 2), by rw [← h, List.take_append_drop]⟩⟩
  unfold SentAs crlfEnd; rw [e]; split
  · next h => exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun n => absurd h n⟩⟩
  · next h => exact ⟨fun l => by rw [l.2 h]; simp, fun l => ⟨fun n => absurd n h, fun _ => by rw [l]; simp⟩⟩
/-- `_fix_eols(msg).encode('ascii')` for a text, another message as it is -/
def asciiData (k : Kinds) (msg : V) : M V := match k.see msg with | .str t => do let b ← asciiM (fixEols t); return bytesV b | _ => return msg
def AsciiData {β : Type} (k : Kinds) (msg : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ t, k.see msg = .str t → ∀ u, FixEols t u → Ascii u s y fun b => K (bytesV b) s) ∧ ((∀ t, k.see msg ≠ .str t) → K msg s)
theorem asciiData_iff {β : Type} {c m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AsciiData c m s y K ↔ y = Then (asciiData c m w s) k := by
  unfold AsciiData; simp only [one_iff fun _ => fixEols_iff]
  refine (isText_cases (n := c.see m) (y := y) (a := fun t => Then (asciiM (fixEols t) w s) fun b s => k (bytesV b) s) (b := fun _ => k m s) (fun t => ascii_iff fun _ => h _ _) (h _ _)).trans ?_
  unfold asciiData; cases c.see m <;> dsimp only <;> first | rfl | rw [bind_run, then_then]; rfl
def dataM (a : Kinds × V × V) : M V := do
  let (k, o, msg) := a
  let _ ← meth o "putcmd" [st "data"]
  let (c, m) ← replyM (← meth o "getreply")
  debugM o [st "data:", pair c m]
  if c ≠ 354 then raiseC "SMTPDataError" [.int c, m]
  else do
    let q ← bytesM (← quotePeriods k (← asciiData k msg))
    let _ ← meth o "send" [bytesV (crlfEnd q ++ [46, 13, 10])]
    let (c, m) ← replyM (← meth o "getreply")
    debugM o [st "data:", pair c m]
    return pair c m
def DataAt (a : Kinds × V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.2.1 "putcmd" [.str (cs "data")] w s y fun _ s => Meth a.2.1 "getreply" [] w s y fun r s => Reply r s y fun c m =>
  Debug a.2.1 [.str (cs "data:"), V.list [.int c, m]] w s y fun s => (c ≠ 354 → RaiseC "SMTPDataError" [.int c, m] w s y) ∧ (¬c ≠ 354 → AsciiData a.1 a.2.2 s y fun d s => ∀ q, QuotePeriodsAt a.1 d w s q → On q y fun q s => IsBytes q s y fun q => ∀ u, SentAs q u →
    Meth a.2.1 "send" [bytesV u] w s y fun _ s => Meth a.2.1 "getreply" [] w s y fun r s => Reply r s y fun c m => Debug a.2.1 [.str (cs "data:"), V.list [.int c, m]] w s y fun s => y = (.ok (V.list [.int c, m]), s))
theorem data_iff {a w s y} : DataAt a w s y ↔ y = dataM a w s := by
  unfold DataAt dataM pair; simp only [one_iff fun _ => sentAs_iff, one_iff fun _ => quotePeriods_iff]; sl
  refine asciiData_iff fun _ _ => ?_; sl
/-- `self.putcmd(cmd, _addr_only(address)); return self.getreply()` -/
def verifyM (cmd : String) (o a : V) : M V := do let p ← readP o "putcmd"; let a ← addrOnly a; let _ ← callV p [st cmd, a]; meth o "getreply"
def VerifyAt (cmd : String) (o a : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "putcmd" w s y fun p s => Address a w s y fun a s => Called p [.str (cs cmd), a] [] w s y fun _ s => Meth o "getreply" [] w s y fun r s => y = (.ok r, s)
theorem verify_iff {c o a w s y} : VerifyAt c o a w s y ↔ y = verifyM c o a w s := by unfold VerifyAt verifyM; simp only [bind_run]; exact readP_iff fun _ _ => address_iff fun _ _ => by sl
def ifNeeded (o : V) : M V := do
  if (← readP o "helo_resp") = .none then do
    if (← readP o "ehlo_resp") = .none then do
      let (c, _) ← replyM (← meth o "ehlo")
      if 200 ≤ c ∧ c ≤ 299 then return .none
      else do let (c, m) ← replyM (← meth o "helo"); if 200 ≤ c ∧ c ≤ 299 then return .none else raiseC "SMTPHeloError" [.int c, m]
    else return .none
  else return .none
def IfNeededAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "helo_resp" w s y fun h s => (h = .none → ReadP o "ehlo_resp" w s y fun e s => (e = .none → Meth o "ehlo" [] w s y fun r s => Reply r s y fun c _ => (200 ≤ c ∧ c ≤ 299 → y = (.ok .none, s)) ∧ (¬(200 ≤ c ∧ c ≤ 299) →
  Meth o "helo" [] w s y fun r s => Reply r s y fun c m => (200 ≤ c ∧ c ≤ 299 → y = (.ok .none, s)) ∧ (¬(200 ≤ c ∧ c ≤ 299) → RaiseC "SMTPHeloError" [.int c, m] w s y))) ∧ (¬e = .none → y = (.ok .none, s))) ∧ (¬h = .none → y = (.ok .none, s))
theorem ifNeeded_iff {o w s y} : IfNeededAt o w s y ↔ y = ifNeeded o w s := by unfold IfNeededAt ifNeeded; sl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
