import PyLean.TextLibs.Sl.Auth
import PyLean.TextLibs.Ut.PatchEnter

/-! Lib/smtplib.py: sendmail and send_message (:809-988), SMTP_SSL and LMTP (:1012-1099), and prompt (:1105-1108) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### sendmail -/
/-- Two keys of a dict that are equal; an instance of a subclass of str or tuple is the text or tuple in it. -/
def sameKey (k : Kinds) (a b : V) : Bool := keyEq (k.key a) (k.key b)
def SameKey (k : Kinds) (a b : V) : Prop := KeyEq (k.key a) (k.key b)
theorem sameKey_iff {k a b} : SameKey k a b ↔ sameKey k a b = true := keyEq_iff
def putKey (k : Kinds) (a v : V) : List (V × V) → List (V × V) | [] => [(a, v)] | (b, u) :: l => if sameKey k b a = true then (b, v) :: l else (b, u) :: putKey k a v l
/-- `d[a] = v`: an entry that is there keeps its key and its place. -/
def PutKey (k : Kinds) (a v : V) (d e : List (V × V)) : Prop := (∀ l b u r, d = l ++ (b, u) :: r → SameKey k b a → (∀ p ∈ l, ¬SameKey k p.1 a) → e = l ++ (b, v) :: r) ∧ ((∀ p ∈ d, ¬SameKey k p.1 a) → e = d ++ [(a, v)])
def PutKey0 (k : Kinds) (a v : V) (d e : List (V × V)) : Prop := (∀ l b u r, d = l ++ (b, u) :: r → sameKey k b a = true → (∀ p ∈ l, sameKey k p.1 a = false) → e = l ++ (b, v) :: r) ∧ ((∀ p ∈ d, sameKey k p.1 a = false) → e = d ++ [(a, v)])
theorem putKey_is {k a v} : ∀ {d e}, PutKey0 k a v d e ↔ e = putKey k a v d
  | [], e => ⟨fun h => h.2 (by simp), fun h => ⟨fun l _ _ _ q => (by cases l <;> cases q), fun _ => h⟩⟩
  | (b, u) :: d, e => by
    unfold putKey; by_cases q : sameKey k b a = true
    · rw [if_pos q]; refine ⟨fun h => h.1 [] b u d rfl q (by simp), fun h => ⟨fun l b' u' r q' s n => ?_, fun n => ?_⟩⟩
      · cases l with
        | nil => cases q'; exact h
        | cons p l => cases q'; have := n (b, u) (by simp); rw [q] at this; cases this
      · have := n (b, u) (by simp); rw [q] at this; cases this
    · rw [if_neg q]; constructor
      · intro h
        have ih := (putKey_is (d := d) (e := e.tail)).1 ⟨fun l b' u' r q' s n => by
            rw [h.1 ((b, u) :: l) b' u' r (by rw [q']; rfl) s (fun p hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using q) (n p))]; rfl,
          fun n => by rw [h.2 fun p hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using q) (n p)]; rfl⟩
        have hd : e.head? = some (b, u) := by
          by_cases n : ∀ p ∈ d, sameKey k p.1 a = false
          · rw [h.2 fun p hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using q) (n p)]; rfl
          · obtain ⟨l, ⟨b', u'⟩, r, e1, e2, e3⟩ : ∃ l p r, d = l ++ p :: r ∧ sameKey k p.1 a = true ∧ ∀ p ∈ l, sameKey k p.1 a = false := by
              clear h ih; induction d with
              | nil => exact absurd (by simp) n
              | cons p d ih2 =>
                by_cases z : sameKey k p.1 a = true
                · exact ⟨[], p, d, rfl, z, by simp⟩
                · obtain ⟨l, p', r, e1, e2, e3⟩ := ih2 fun n' => n fun p' hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using z) (n' p')
                  exact ⟨p :: l, p', r, by rw [e1]; rfl, e2, fun p' hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using z) (e3 p')⟩
            rw [h.1 ((b, u) :: l) b' u' r (by rw [e1]; rfl) e2 (fun p hp => (List.mem_cons.1 hp).elim (fun e => by rw [e]; simpa using q) (e3 p))]; rfl
        cases e with
        | nil => cases hd
        | cons x e => cases hd; rw [← ih]; rfl
      · rintro rfl
        have ih := (putKey_is (k := k) (a := a) (v := v) (d := d)).2 rfl
        refine ⟨fun l b' u' r q' s n => ?_, fun n => by rw [ih.2 fun p hp => n p (by simp [hp])]; rfl⟩
        cases l with
        | nil => cases q'; exact absurd s q
        | cons p l => cases q'; rw [ih.1 l b' u' r rfl s fun p hp => n p (by simp [hp])]; rfl
theorem putKey_iff {k a v d e} : PutKey k a v d e ↔ e = putKey k a v d := by rw [← putKey_is]; unfold PutKey PutKey0; simp only [sameKey_iff, Bool.not_eq_true]
/-- The dict d, made before, with the entries l in it now -/
def errsV (d : V) (l : List (V × V)) : V := refill d (.dict (V.list (l.map fun p => V.list [p.1, p.2])))
/-- `for each in to_addrs: ...`: what is refused, by its address -/
def rcptAll (k : Kinds) (o ro d : V) : List (V × V) → List V → M (List (V × V))
  | errs, [] => return errs
  | errs, a :: l => do
    let (c, m) ← replyM (← meth o "rcpt" [a, ro])
    let errs ← (if c ≠ 250 ∧ c ≠ 251 then (match hashOf k a with | some e => raise (keyFail k a e) | none => return putKey k a (pair c m) errs) else return errs : M (List (V × V)))
    if c = 421 then do let _ ← meth o "close"; raiseC "SMTPRecipientsRefused" [errsV d errs] else rcptAll k o ro d errs l
def RcptAll {β : Type} (k : Kinds) (o ro d : V) (w : World) (y : R β) (K : List (V × V) → S → Prop) : List (V × V) → List V → S → Prop
  | errs, [], s => K errs s
  | errs, a :: l, s => Meth o "rcpt" [a, ro] w s y fun r s => Reply r s y fun c m =>
    let Next : List (V × V) → Prop := fun errs => (c = 421 → Meth o "close" [] w s y fun _ s => RaiseC "SMTPRecipientsRefused" [errsV d errs] w s y) ∧ (¬c = 421 → RcptAll k o ro d w y K errs l s)
    (c ≠ 250 ∧ c ≠ 251 → (∀ e, hashOf k a = some e → KeyFails k a e s y) ∧ (hashOf k a = none → ∀ e, PutKey k a (V.list [.int c, m]) errs e → Next e)) ∧ (¬(c ≠ 250 ∧ c ≠ 251) → Next errs)
theorem rcptAll_iff {β : Type} {c o ro d w} {y : R β} {K} {k : List (V × V) → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l e s}, RcptAll c o ro d w y K e l s ↔ y = Then (rcptAll c o ro d e l w s) k
  | [], _, _ => h _ _
  | a :: l, e, s => by
    unfold RcptAll rcptAll; simp only [one_iff fun _ => putKey_iff]; sl0
    refine meth_iff fun _ s => reply_iff fun n m => ?_
    have nx : ∀ e, ((n = 421 → Meth o "close" [] w s y fun _ s => RaiseC "SMTPRecipientsRefused" [errsV d e] w s y) ∧ (¬n = 421 → RcptAll c o ro d w y K e l s)) ↔ y = Then ((if n = 421 then do let _ ← meth o "close"; raiseC "SMTPRecipientsRefused" [errsV d e] else rcptAll c o ro d e l : M (List (V × V))) w s) k := fun e => by
      rw [ite_run, then_ite, bind_run, then_then]; refine if_iff (meth_iff fun _ _ => ?_) (rcptAll_iff h)
      unfold RaiseC raiseC; rw [bind_run, then_then]; exact on_iff fun _ _ => raised_then
    simp only [ite_run, bind_run, then_then, then_ite] at nx
    refine if_iff ?_ (nx e)
    cases q : hashOf c a with
    | some t => exact ⟨fun l => keyFails_iff.1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact keyFails_iff.2 l), fun q => by cases q⟩⟩
    | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ (nx _)
/-- `if code == 421: self.close() else: self._rset()`, and then the exception -/
def refuse (o : V) (c : Int) (x : String) (args : List V) : M V := do if c = 421 then do let _ ← meth o "close"; raiseC x args else do let _ ← meth o "_rset"; raiseC x args
def Refuse (o : V) (c : Int) (x : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := (c = 421 → Meth o "close" [] w s y fun _ s => RaiseC x args w s y) ∧ (¬c = 421 → Meth o "_rset" [] w s y fun _ s => RaiseC x args w s y)
theorem refuse_iff {o c x a w s y} : Refuse o c x a w s y ↔ y = refuse o c x a w s := by unfold Refuse refuse; sl
structure MailCall where
  k : Kinds
  o : V
  sender : V
  to : V
  msg : V
  mo : Option V := none
  ro : Option V := none
/-- The options for mail(): the size when the server has it, then those of the caller -/
def esmtpOpts (o msg mo : V) : M (List V) := do
  if (← truthM (← readP o "does_esmtp")) = true then do
    let size ← (do if (← truthM (← meth o "has_extn" [st "size"])) = true then do let n ← lenB msg; return [.str (cs "size=" ++ Bd.num n)] else return [] : M (List V))
    let l ← iterB mo; return size ++ l
  else return []
def EsmtpOpts {β : Type} (o msg mo : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := ReadP o "does_esmtp" w s y fun d s => Truth d w s y fun b s => (b = true → Meth o "has_extn" [.str (cs "size")] w s y fun h s => Truth h w s y fun b s =>
  (b = true → LenB msg w s y fun n s => IterB mo w s y fun l s => K (.str (cs "size=" ++ Bd.num n) :: l) s) ∧ (¬b = true → IterB mo w s y fun l s => K l s)) ∧ (¬b = true → K [] s)
theorem esmtpOpts_iff {β : Type} {o m p w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EsmtpOpts o m p w s y K ↔ y = Then (esmtpOpts o m p w s) k := by
  unfold EsmtpOpts esmtpOpts; sl
  · refine lenB_iff fun _ _ => ?_; try sl0
    exact iterB_iff fun _ _ => h _ _
  · exact iterB_iff fun _ _ => h _ _
  · exact h _ _
def recipients (k : Kinds) (to : V) : M (List V × Option Int) := match k.see to with | .str _ => return ([to], some 1) | _ => do let l ← iterB to; return (l, none)
def sendmail (a : MailCall) : M V := do
  let _ ← meth a.o "ehlo_or_helo_if_needed"
  let optl ← newM 0 .nil
  let msg ← asciiData a.k a.msg
  let opts ← esmtpOpts a.o msg (a.k.see (dflt a.mo .nil))
  let (c, m) ← replyM (← meth a.o "mail" [a.sender, refill optl (V.list opts)])
  if c ≠ 250 then refuse a.o c "SMTPSenderRefused" [.int c, m, a.sender]
  else do
    let d ← newM 0 (.dict .nil)
    let (l, one) ← recipients a.k a.to
    let errs ← rcptAll a.k a.o (dflt a.ro .nil) d [] l
    let n ← (match one with | some n => return n | none => lenB a.to : M Int)
    if errs.length = n then do let _ ← meth a.o "_rset"; raiseC "SMTPRecipientsRefused" [errsV d errs]
    else do
      let (c, m) ← replyM (← meth a.o "data" [msg])
      if c ≠ 250 then refuse a.o c "SMTPDataError" [.int c, m] else return errsV d errs
/-- One text is the list of it. The dict of what is refused is made by this call and given back, or goes with the exception. -/
def SendmailAt (a : MailCall) (w : World) (s : S) (y : R V) : Prop := ∀ mo, Arg a.mo .nil mo → ∀ ro, Arg a.ro .nil ro → Meth a.o "ehlo_or_helo_if_needed" [] w s y fun _ s0 => AsciiData a.k a.msg s0 y fun msg s => EsmtpOpts a.o msg (a.k.see mo) w s y fun opts s =>
  Meth a.o "mail" [a.sender, refill (newV s0 0 .nil) (V.list opts)] w s y fun r s => Reply r s y fun c m => (c ≠ 250 → Refuse a.o c "SMTPSenderRefused" [.int c, m, a.sender] w s y) ∧ (¬c ≠ 250 →
    let d := newV s 0 (.dict .nil)
    let End : List (V × V) → Int → S → Prop := fun errs n s => (errs.length = n → Meth a.o "_rset" [] w s y fun _ s => RaiseC "SMTPRecipientsRefused" [errsV d errs] w s y) ∧ (¬errs.length = n → Meth a.o "data" [msg] w s y fun r s => Reply r s y fun c m =>
      (c ≠ 250 → Refuse a.o c "SMTPDataError" [.int c, m] w s y) ∧ (¬c ≠ 250 → y = (.ok (errsV d errs), s)))
    TextOr (a.k.see a.to) (fun _ => RcptAll a.k a.o ro d w y (fun errs s => End errs 1 s) [] [a.to] s) (IterB a.to w s y fun l s => RcptAll a.k a.o ro d w y (fun errs s => LenB a.to w s y fun n s => End errs n s) [] l s))
theorem recipients_eq {k to} : recipients k to = textOr (k.see to) (fun _ => return ([to], some 1)) (do let l ← iterB to; return (l, none)) := by unfold recipients textOr; cases k.see to <;> rfl
theorem sendmail_iff {a w s y} : SendmailAt a w s y ↔ y = sendmail a w s := by
  unfold SendmailAt sendmail; repeat rw [one_iff fun _ => arg_iff]
  simp only [recipients_eq]; sl0
  refine meth_iff fun _ _ => asciiData_iff fun _ _ => esmtpOpts_iff fun _ _ => meth_iff fun _ _ => reply_iff fun _ _ => if_iff refuse_iff ?_
  refine textOr_then (fun _ => ?_) ?_
  · sl0; refine rcptAll_iff fun _ _ => ?_
    sl <;> exact refuse_iff
  · sl0; refine iterB_iff fun _ _ => rcptAll_iff fun _ _ => lenB_iff fun _ _ => ?_
    sl <;> exact refuse_iff

/-! ### send_message -/
/-- The members of a pair (name, address), the second one -/
def addrOf : V → Option V | .cons _ (.cons (.str a) .nil) => some (.str a) | _ => none
/-- The addresses in what email.utils.getaddresses gives, a list of pairs of texts -/
def addrsM (v : V) : M (List V) := do match (← listU v).mapM addrOf with | some l => return l | none => raise badShape
def Addrs {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := IsList v s y fun l => (∀ r, l.mapM addrOf = some r → K r) ∧ (l.mapM addrOf = none → y = (.error badShape, s))
theorem addrs_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : Addrs v s y K ↔ y = Then (addrsM v w s) k := by
  unfold Addrs addrsM; rw [bind_run, then_then]; refine list_iff fun l => ?_
  cases l.mapM addrOf with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some r => exact ⟨fun l => (h _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => by cases q⟩⟩
/-- `*v` in a list or tuple -/
def starX (v : V) : X := typeX (cs "Value after * must be an iterable, not " ++ typeName v)
def starM (v : V) : M (List V) := if plain v = true ∧ itemsU v = none then raise (starX v) else iterB v
def Star {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (starX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → IterB v w s y K)
theorem star_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Star v w s y K ↔ y = Then (starM v w s) k := by
  unfold Star starM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (iterB_iff h)
/-- `''.join(l)` -/
def joinM (k : Kinds) : Nat → List V → M T | _, [] => return [] | i, v :: l => match k.see v with | .str t => do let r ← joinM k (i + 1) l; return t ++ r | _ => raise (notStrX i (k.of v))
def Joined {β : Type} (k : Kinds) (w : World) (s : S) (y : R β) : Nat → List V → (T → Prop) → Prop
  | _, [], K => K []
  | i, v :: l, K => (∀ t, k.see v = .str t → Joined k w s y (i + 1) l fun r => K (t ++ r)) ∧ ((∀ t, k.see v ≠ .str t) → y = (.error (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 (k.of v) ++ cs " found"))))), s))
theorem joinM_iff {β : Type} {c w s} {y : R β} : ∀ {l i K} {k : T → S → R β}, (∀ t, K t ↔ y = k t s) → (Joined c w s y i l K ↔ y = Then (joinM c i l w s) k)
  | [], _, _, _, h => h _
  | v :: l, i, K, k, h => by
    unfold Joined joinM
    refine (isText_cases (n := c.see v) (y := y) (a := fun t => Then (joinM c (i + 1) l w s) fun r s => k (t ++ r) s) (b := fun _ => (.error (notStrX i (c.of v)), s)) (fun t => joinM_iff fun r => h _) Iff.rfl).trans ?_
    cases c.see v <;> dsimp only <;> first | rfl | rw [bind_run, then_then]; rfl
def delItem (d k : V) : M V := if plain d = true then raise (noDelX d) else call "del []" [d, k]
def DelItem {β : Type} (d k : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (plain d = true → y = (.error (noDelX d), s)) ∧ (¬plain d = true → On (w.ask "del []" [d, k] s) y fun _ s => K s)
theorem delItem_iff {β : Type} {d a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : DelItem d a w s y K ↔ y = Then (delItem d a w s) k := by
  unfold DelItem delItem; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- 'Resent-' for a message with one such block of headers -/
def prefixOf (msg : V) : M T := do
  let r ← meth msg "get_all" [st "Resent-Date"]
  if r = .none then return [] else do if (← lenB r) = 1 then return cs "Resent-" else raise (builtinX "ValueError" [] (cs "message has more than one 'Resent-' header block"))
def Prefix {β : Type} (msg : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Meth msg "get_all" [.str (cs "Resent-Date")] w s y fun r s => (r = .none → K [] s) ∧ (¬r = .none → LenB r w s y fun n s => (n = 1 → K (cs "Resent-") s) ∧
  (¬n = 1 → y = (.error (builtinX "ValueError" [] (cs "message has more than one 'Resent-' header block")), s)))
theorem prefix_iff {β : Type} {m w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Prefix m w s y K ↔ y = Then (prefixOf m w s) k := by
  unfold Prefix prefixOf; sl
  · exact h _ _
  · refine lenB_iff fun _ _ => ?_; sl; exact h _ _
def noItemX : X := builtinX "IndexError" ["LookupError"] (cs "list index out of range")
/-- The address of Sender, or of From when there is no Sender -/
def senderOf (msg : V) (p : T) : M V := do
  let f ← (do if (← inM (.str (p ++ cs "Sender")) msg) = true then itemGet msg (.str (p ++ cs "Sender")) else itemGet msg (.str (p ++ cs "From")) : M V)
  match ← addrsM (← call "email.utils.getaddresses" [V.list [f]]) with | [] => raise noItemX | a :: _ => return a
def SenderOf {β : Type} (msg : V) (p : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  let Go : V → S → Prop := fun f s => On (w.ask "email.utils.getaddresses" [V.list [f]] s) y fun r s => Addrs r s y fun l => (∀ a m, l = a :: m → K a s) ∧ (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))
  InAt (.str (p ++ cs "Sender")) msg w s y fun b s => (b = true → ItemGet msg (.str (p ++ cs "Sender")) w s y Go) ∧ (¬b = true → ItemGet msg (.str (p ++ cs "From")) w s y Go)
theorem senderOf_iff {β : Type} {m p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SenderOf m p w s y K ↔ y = Then (senderOf m p w s) k := by
  unfold SenderOf senderOf; sl0
  have go : ∀ (f : V) (s : S), (On (w.ask "email.utils.getaddresses" [V.list [f]] s) y fun r s => Addrs r s y fun l => (∀ a m, l = a :: m → K a s) ∧ (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ↔
      y = Then (w.ask "email.utils.getaddresses" [V.list [f]] s) fun r s => Then (addrsM r w s) fun l s => Then ((match l with | [] => raise noItemX | a :: _ => return a : M V) w s) k := fun f s => on_iff fun _ s => addrs_iff fun l => by
    cases l with
    | nil => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
    | cons a m => exact ⟨fun l => (h _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  exact in_iff fun _ _ => if_iff (itemGet_iff go) (itemGet_iff go)
/-- The addresses of To, Bcc and Cc, as far as the message has them -/
def toOf (msg : V) (p : T) : M V := do
  let a ← itemGet msg (.str (p ++ cs "To")); let b ← itemGet msg (.str (p ++ cs "Bcc")); let c ← itemGet msg (.str (p ++ cs "Cc"))
  return V.list (← addrsM (← call "email.utils.getaddresses" [V.list ([a, b, c].filter (· ≠ .none))]))
def ToOf {β : Type} (msg : V) (p : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ItemGet msg (.str (p ++ cs "To")) w s y fun a s => ItemGet msg (.str (p ++ cs "Bcc")) w s y fun b s => ItemGet msg (.str (p ++ cs "Cc")) w s y fun c s =>
  On (w.ask "email.utils.getaddresses" [V.list ([a, b, c].filter (· ≠ .none))] s) y fun r s => Addrs r s y fun l => K (V.list l) s
theorem toOf_iff {β : Type} {m p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ToOf m p w s y K ↔ y = Then (toOf m p w s) k := by
  unfold ToOf toOf; sl0
  exact itemGet_iff fun _ _ => itemGet_iff fun _ _ => itemGet_iff fun _ _ => on_iff fun _ _ => addrs_iff fun _ => h _ _
def noIntlX : X := smtpX "SMTPNotSupportedError" (cs "One or more source or delivery addresses require internationalized email support, but the server does not advertise the required SMTPUTF8 capability")
/-- Whether an address has a character that is not in ascii; then the server must have smtputf8. -/
def intlM (k : Kinds) (o sender to : V) : M Bool := do
  match ← tryE (do let l ← starM (k.see to); let t ← joinM k 0 (sender :: l); let _ ← asciiM t; return ()) ["UnicodeEncodeError"] with
  | .inr _ => return false
  | .inl _ => do if (← truthM (← meth o "has_extn" [st "smtputf8"])) = false then raise noIntlX else return true
def Intl {β : Type} (k : Kinds) (o sender to : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Attempt (fun r : R Unit => Star (k.see to) w s r fun l s => Joined k w s r 0 (sender :: l) fun t => Ascii t s r fun _ => r = (.ok (), s)) ["UnicodeEncodeError"] y
  (fun _ s => Meth o "has_extn" [.str (cs "smtputf8")] w s y fun h s => Truth h w s y fun b s => (b = false → y = (.error (smtpX "SMTPNotSupportedError" (cs "One or more source or delivery addresses require internationalized email support, but the server does not advertise the required SMTPUTF8 capability")), s)) ∧ (¬b = false → K true s)) fun _ s => K false s
theorem intl_iff {β : Type} {c o a t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Intl c o a t w s y K ↔ y = Then (intlM c o a t w s) k := by
  unfold Intl intlM noIntlX; rw [bind_run, then_then, tryE_run]
  refine attempt_iff (fun r => ?_) (fun _ _ => ?_) fun _ _ => h _ _
  · sl0; exact star_iff fun _ _ => joinM_iff fun _ => ascii_iff fun _ => Iff.rfl
  · dsimp only; sl; exact h _ _
/-- In the with statement: the bytes of the message without its Bcc headers, and the options -/
def flatten (k : Kinds) (msg copy b mo : V) (intl : Bool) : M (V × V) := do
  let (g, mo) ← (if intl = true then do
      let p ← readP (← readP msg "policy") "clone"; let p ← callV p [] [(cs "utf8", .bool true)]
      let g ← call "email.generator.BytesGenerator" [b] [(cs "policy", p)]
      let l ← starM (k.see mo); return (g, V.list (l ++ [st "SMTPUTF8", st "BODY=8BITMIME"]))
    else do let g ← call "email.generator.BytesGenerator" [b]; return (g, mo) : M (V × V))
  let f ← readP g "flatten"; let _ ← callV f [copy] [(cs "linesep", .str [13, 10])]
  let v ← meth b "getvalue"; return (v, mo)
def Flatten (k : Kinds) (msg copy b mo : V) (intl : Bool) (w : World) (s : S) (y : R (V × V)) : Prop :=
  let Go : V → V → S → Prop := fun g mo s => ReadP g "flatten" w s y fun f s => Called f [copy] [(cs "linesep", .str [13, 10])] w s y fun _ s => Meth b "getvalue" [] w s y fun v s => y = (.ok (v, mo), s)
  (intl = true → ReadP msg "policy" w s y fun p s => ReadP p "clone" w s y fun p s => Called p [] [(cs "utf8", .bool true)] w s y fun p s => On (w.ask "email.generator.BytesGenerator" [b] s [(cs "policy", p)]) y fun g s =>
    Star (k.see mo) w s y fun l s => Go g (V.list (l ++ [.str (cs "SMTPUTF8"), .str (cs "BODY=8BITMIME")])) s) ∧ (¬intl = true → On (w.ask "email.generator.BytesGenerator" [b] s) y fun g s => Go g mo s)
theorem flatten_iff {q m c b o i w s y} : Flatten q m c b o i w s y ↔ y = flatten q m c b o i w s := by
  unfold Flatten flatten; sl; refine star_iff fun _ _ => ?_; sl
/-- What m gives, its exception as an answer -/
def tryAny {α : Type} (m : M α) : M (X ⊕ α) := fun w s => match m w s with | (.error e, s) => (.ok (.inl e), s) | (.ok a, s) => (.ok (.inr a), s)
/-- `with io.BytesIO() as b: ...`: `__exit__` is called in each case; one that takes the exception leaves flatmsg without a value, which is none here. -/
def withBytes (k : Kinds) (msg copy mo : V) (intl : Bool) : M (Option (V × V)) := do
  let c ← call "io.BytesIO"; let b ← call "__enter__" [c]
  match ← tryAny (flatten k msg copy b mo intl) with
  | .inr r => do let _ ← call "__exit__" [c, .none, .none, .none]; return some r
  | .inl e => do if (← isA "__exit__" (c :: excArgs e)) = true then return none else raise e
def WithBytes {β : Type} (k : Kinds) (msg copy mo : V) (intl : Bool) (w : World) (s : S) (y : R β) (K : Option (V × V) → S → Prop) : Prop := On (w.ask "io.BytesIO" [] s) y fun c s => On (w.ask "__enter__" [c] s) y fun b s => ∀ r, Flatten k msg copy b mo intl w s r →
  (∀ v s, r = (.ok v, s) → On (w.ask "__exit__" [c, .none, .none, .none] s) y fun _ s => K (some v) s) ∧
  (∀ e s, r = (.error e, s) → IsA "__exit__" [c, .meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s y fun b s => (b = true → K none s) ∧ (¬b = true → y = (.error e, s)))
theorem withBytes_iff {β : Type} {q m c o i w s} {y : R β} {K} {k : Option (V × V) → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : WithBytes q m c o i w s y K ↔ y = Then (withBytes q m c o i w s) k := by
  unfold WithBytes withBytes; simp only [one_iff fun _ => flatten_iff]; sl0
  refine on_iff fun _ _ => on_iff fun b s => ?_
  unfold tryAny; rcases flatten q m c b o i w s with ⟨e | v, s⟩
  · refine Iff.trans ⟨fun l => l.2 e s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
    show _ ↔ y = Then ((do if (← isA "__exit__" (_ :: excArgs e)) = true then return none else raise e : M (Option (V × V))) w s) k
    simp only [bind_run, ite_run, then_then, then_ite, raise_run, then_error, pure_run, then_ok]
    exact isA_iff fun _ _ => if_iff (h _ _) Iff.rfl
  · refine Iff.trans ⟨fun l => l.1 v s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩ ?_
    show _ ↔ y = Then ((do let _ ← call "__exit__" [_, .none, .none, .none]; return some v : M (Option (V × V))) w s) k
    simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun _ _ => h _ _
/-- `self.sendmail(...)`: the method is read before flatmsg is found to have no value. -/
def sendFlat (o sender to ro : V) (r : Option (V × V)) : M V := do
  let p ← readP o "sendmail"
  match r with | some (flat, mo) => callV p [sender, to, flat, mo, ro] | none => raise (unboundX "flatmsg")
def SendFlat (o sender to ro : V) (r : Option (V × V)) (w : World) (s : S) (y : R V) : Prop := ReadP o "sendmail" w s y fun p s => (∀ flat mo, r = some (flat, mo) → Called p [sender, to, flat, mo, ro] [] w s y fun v s => y = (.ok v, s)) ∧
  (r = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable '" ++ (cs "flatmsg" ++ cs "' where it is not associated with a value"))), s))
theorem sendFlat_iff {o a t ro r w s y} : SendFlat o a t ro r w s y ↔ y = sendFlat o a t ro r w s := by
  unfold SendFlat sendFlat; rw [bind_run]; refine readP_iff fun p s => ?_
  cases r with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
  | some r => obtain ⟨f, m⟩ := r; exact Iff.trans ⟨fun l => l.1 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ((called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]))
def sendGiven (a : MailCall) : M V := do
  let _ ← meth a.o "ehlo_or_helo_if_needed"
  let p ← prefixOf a.msg
  let sender ← (if a.sender = .none then senderOf a.msg p else return a.sender : M V)
  let to ← (if a.to = .none then toOf a.msg p else return a.to : M V)
  let copy ← call "copy.copy" [a.msg]
  let _ ← delItem copy (st "Bcc"); let _ ← delItem copy (st "Resent-Bcc")
  let intl ← intlM a.k a.o sender to
  sendFlat a.o sender to (dflt a.ro .nil) (← withBytes a.k a.msg copy (dflt a.mo .nil) intl)
def SendGivenAt (a : MailCall) (w : World) (s : S) (y : R V) : Prop := ∀ mo, Arg a.mo .nil mo → ∀ ro, Arg a.ro .nil ro → Meth a.o "ehlo_or_helo_if_needed" [] w s y fun _ s => Prefix a.msg w s y fun p s =>
  let Rest : V → V → S → Prop := fun sender to s => On (w.ask "copy.copy" [a.msg] s) y fun copy s => DelItem copy (.str (cs "Bcc")) w s y fun s => DelItem copy (.str (cs "Resent-Bcc")) w s y fun s => Intl a.k a.o sender to w s y fun intl s =>
    WithBytes a.k a.msg copy mo intl w s y fun r s => SendFlat a.o sender to ro r w s y
  let To : V → S → Prop := fun sender s => (a.to = .none → ToOf a.msg p w s y fun to s => Rest sender to s) ∧ (¬a.to = .none → Rest sender a.to s)
  (a.sender = .none → SenderOf a.msg p w s y To) ∧ (¬a.sender = .none → To a.sender s)
theorem sendGiven_iff {a w s y} : SendGivenAt a w s y ↔ y = sendGiven a w s := by
  unfold SendGivenAt sendGiven; repeat rw [one_iff fun _ => arg_iff]
  sl0
  refine meth_iff fun _ _ => prefix_iff fun p _ => ?_
  have rest : ∀ sender to s, (On (w.ask "copy.copy" [a.msg] s) y fun copy s => DelItem copy (.str (cs "Bcc")) w s y fun s => DelItem copy (.str (cs "Resent-Bcc")) w s y fun s => Intl a.k a.o sender to w s y fun intl s =>
      WithBytes a.k a.msg copy (dflt a.mo .nil) intl w s y fun r s => SendFlat a.o sender to (dflt a.ro .nil) r w s y) ↔ y = Then (w.ask "copy.copy" [a.msg] s) fun copy s => Then (delItem copy (.str (cs "Bcc")) w s) fun _ s =>
      Then (delItem copy (.str (cs "Resent-Bcc")) w s) fun _ s => Then (intlM a.k a.o sender to w s) fun intl s => Then (withBytes a.k a.msg copy (dflt a.mo .nil) intl w s) fun r s => sendFlat a.o sender to (dflt a.ro .nil) r w s := fun _ _ _ =>
    on_iff fun _ _ => delItem_iff fun _ _ => delItem_iff fun _ _ => intl_iff fun _ _ => withBytes_iff fun _ _ => sendFlat_iff
  exact if_iff (senderOf_iff fun _ _ => if_iff (toOf_iff fun _ _ => rest _ _ _) (rest _ _ _)) (if_iff (toOf_iff fun _ _ => rest _ _ _) (rest _ _ _))
/-- A call of send_message: from_addr and to_addrs can be left out, too. -/
structure MsgCall where
  k : Kinds
  o : V
  msg : V
  sender : Option V := none
  to : Option V := none
  mo : Option V := none
  ro : Option V := none
def sendMessage (a : MsgCall) : M V := sendGiven { k := a.k, o := a.o, sender := dflt a.sender .none, to := dflt a.to .none, msg := a.msg, mo := a.mo, ro := a.ro }
/-- The law for the addresses as they are given or, when left out, None -/
def SendMessageAt (a : MsgCall) (w : World) (s : S) (y : R V) : Prop := ∀ sender, Arg a.sender .none sender → ∀ to, Arg a.to .none to → SendGivenAt { k := a.k, o := a.o, sender := sender, to := to, msg := a.msg, mo := a.mo, ro := a.ro } w s y
theorem sendMessage_iff {a w s y} : SendMessageAt a w s y ↔ y = sendMessage a w s := by
  unfold SendMessageAt sendMessage; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact sendGiven_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
