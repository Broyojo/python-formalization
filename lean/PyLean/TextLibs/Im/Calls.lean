import PyLean.TextLibs.Im.Answer

/-! Lib/imaplib.py: the commands of IMAP4 (:471-1106), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### `self._simple_command(name, ...)` with what makes its arguments -/
/-- An argument of the command: a value as it is, or the answer of the method f of self for a value -/
inductive Q | raw (v : V) | by_ (f : String) (v : V)
def argsM : List Q → M (List V)
  | [] => return []
  | .raw v :: l => do return v :: (← argsM l)
  | .by_ f v :: l => do let a ← call f [v]; return a :: (← argsM l)
/-- The arguments are made from left to right. -/
def ArgsAt (w : World) (y : R V) : List Q → S → (List V → S → Prop) → Prop
  | [], s, K => K [] s
  | .raw v :: l, s, K => ArgsAt w y l s fun as s => K (v :: as) s
  | .by_ f v :: l, s, K => On (w.ask f [v] s) y fun a s => ArgsAt w y l s fun as s => K (a :: as) s
theorem args_iff {w} {y : R V} : ∀ (l : List Q) (s : S) (K : List V → S → Prop) (k : List V → S → R V), (∀ a s, K a s ↔ y = k a s) → (ArgsAt w y l s K ↔ y = Then (argsM l w s) k)
  | [], _, _, _, h => h _ _
  | .raw v :: l, s, _, k, h => by unfold ArgsAt argsM; simp only [bind_run, then_then, pure_run, then_ok]; exact args_iff l s _ (fun as s => k (v :: as) s) fun _ _ => h _ _
  | .by_ f v :: l, s, _, k, h => by unfold ArgsAt argsM; simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun a s => args_iff l s _ (fun as s => k (a :: as) s) fun _ _ => h _ _
def plainC (name : V) (qs : List Q) : M V := do call "self._simple_command" (name :: (← argsM qs))
/-- The answer is that of `self._simple_command(name, ...)`. -/
def PlainAt (name : V) (qs : List Q) (w : World) (s : S) (y : R V) : Prop := ArgsAt w y qs s fun as s => y = w.ask "self._simple_command" (name :: as) s
theorem plain_iff {n q w s y} : PlainAt n q w s y ↔ y = plainC n q w s := by unfold plainC; rw [bind_run]; exact args_iff _ _ _ _ fun _ _ => Iff.rfl
/-- `typ, dat = v` and `return self._untagged_response(typ, dat, out)` -/
def keep (v out : V) : M V := do let (t, d) ← unpack2 v; call "self._untagged_response" [t, d, out]
def Keep (v out : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 v w s y fun t d s => y = w.ask "self._untagged_response" [t, d, out] s
theorem keep_iff {v o w s y} : Keep v o w s y ↔ y = keep v o w s := by unfold keep; rw [bind_run]; exact unpack2_iff fun _ _ _ => Iff.rfl
def keptC (name : V) (qs : List Q) (out : V) : M V := do keep (← plainC name qs) out
/-- The answer is that of `self._untagged_response(typ, dat, out)`, where typ and dat are the two that the command gives. -/
def KeptAt (name : V) (qs : List Q) (out : V) (w : World) (s : S) (y : R V) : Prop := Got (PlainAt name qs w s) y fun r s => Keep r out w s y
theorem kept_iff {n q o w s y} : KeptAt n q o w s y ↔ y = keptC n q o w s := by unfold keptC; rw [bind_run]; exact got_iff (fun _ => plain_iff) fun _ _ => keep_iff
def raws (l : List V) : List Q := l.map Q.raw

/-! ### The commands that are one call -/
def check : M V := plainC (st "CHECK") []
def copy (ids box : V) : M V := plainC (st "COPY") [.by_ "self._sequence_set" ids, .by_ "self._astring" box]
def create (box : V) : M V := plainC (st "CREATE") [.by_ "self._astring" box]
def delete (box : V) : M V := plainC (st "DELETE") [.by_ "self._astring" box]
def deleteacl (box who : V) : M V := plainC (st "DELETEACL") [.by_ "self._astring" box, .by_ "self._astring" who]
def proxyauth (user : V) : M V := plainC (st "PROXYAUTH") [.by_ "self._astring" user]
def rename (old new : V) : M V := plainC (st "RENAME") [.by_ "self._astring" old, .by_ "self._astring" new]
def setacl (box who what : V) : M V := plainC (st "SETACL") [.by_ "self._astring" box, .by_ "self._astring" who, .by_ "self._astring" what]
def subscribe (box : V) : M V := plainC (st "SUBSCRIBE") [.by_ "self._astring" box]
def unsubscribe (box : V) : M V := plainC (st "UNSUBSCRIBE") [.by_ "self._astring" box]
/-- noop (:811-819) -/
def noop : M V := do let _ ← dbg 3 (do call "self._dump_ur" [← im "untagged_responses"]) (return .none); plainC (st "NOOP") []
def NoopAt (w : World) (s : S) (y : R V) : Prop := Got (fun z => Dbg 3 w s z (fun s => Im s "untagged_responses" z fun u => z = w.ask "self._dump_ur" [u] s) fun s => z = (.ok .none, s)) y fun _ s => PlainAt (st "NOOP") [] w s y
theorem noop_iff {w s y} : NoopAt w s y ↔ y = noop w s := by unfold noop; rw [bind_run]; exact got_iff (fun _ => dbg_iff (fun _ => by rw [bind_run]; exact im_iff fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => plain_iff

/-! ### The commands whose answer is what was kept -/
def capability : M V := keptC (st "CAPABILITY") [] (st "CAPABILITY")
def expunge : M V := keptC (st "EXPUNGE") [] (st "EXPUNGE")
def namespace_ : M V := keptC (st "NAMESPACE") [] (st "NAMESPACE")
def fetch (ids parts : V) : M V := keptC (st "FETCH") [.by_ "self._sequence_set" ids, .by_ "self._fetch_parts" parts] (st "FETCH")
def getacl (box : V) : M V := keptC (st "GETACL") [.by_ "self._astring" box] (st "ACL")
def getannotation (box entry attr_ : V) : M V := keptC (st "GETANNOTATION") [.by_ "self._astring" box, .raw entry, .raw attr_] (st "ANNOTATION")
def getquota (root : V) : M V := keptC (st "GETQUOTA") [.by_ "self._astring" root] (st "QUOTA")
def myrights (box : V) : M V := keptC (st "MYRIGHTS") [.by_ "self._astring" box] (st "MYRIGHTS")
def partial_ (num part start length : V) : M V := keptC (st "PARTIAL") [.raw num, .raw part, .raw start, .raw length] (st "FETCH")
def setannotation (box : V) (args : List V) : M V := keptC (st "SETANNOTATION") (.by_ "self._astring" box :: raws args) (st "ANNOTATION")
def setquota (root limits : V) : M V := keptC (st "SETQUOTA") [.by_ "self._astring" root, .by_ "self._set_quote" limits] (st "QUOTA")
def status (box names : V) : M V := keptC (st "STATUS") [.by_ "self._astring" box, .by_ "self._set_quote" names] (st "STATUS")
def boxes (name : String) (dir pattern : V) : M V := keptC (st name) [.by_ "self._astring" dir, .by_ "self._list_mailbox" pattern] (st name)
/-- list and lsub: a left out directory is '', and a left out pattern '*'. -/
def boxesA (name : String) (dir pattern : Option V) : M V := boxes name (dflt dir (st "")) (dflt pattern (st "*"))
/-- The flags are put in parentheses before the set of messages is looked at. -/
def store_ (ids command flags : V) : M V := do let f ← call "self._set_quote" [flags]; keptC (st "STORE") [.by_ "self._sequence_set" ids, .raw command, .raw f] (st "FETCH")
def StoreCAt (ids command flags : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._set_quote" [flags] s) y fun f s => KeptAt (st "STORE") [.by_ "self._sequence_set" ids, .raw command, .raw f] (st "FETCH") w s y
theorem storeC_iff {a b c w s y} : StoreCAt a b c w s y ↔ y = store_ a b c w s := by unfold store_; rw [bind_run]; exact on_iff fun _ _ => kept_iff
/-- `if charset is not None: charset = self._astring(charset)` -/
def charsetM (c : V) : M V := if c = .none then return .none else call "self._astring" [c]
def CharsetAt (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok .none, s)) ∧ (¬c = .none → y = w.ask "self._astring" [c] s)
theorem charset_iff {c w s y} : CharsetAt c w s y ↔ y = charsetM c w s := by unfold charsetM; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def sort (criteria charset : V) (search : List V) : M V := do
  let c ← call "self._set_quote" [criteria]
  let e ← charsetM charset
  keptC (st "SORT") (.raw c :: .raw e :: raws search) (st "SORT")
def SortAt (criteria charset : V) (search : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._set_quote" [criteria] s) y fun c s => Got (CharsetAt charset w s) y fun e s => KeptAt (st "SORT") (.raw c :: .raw e :: raws search) (st "SORT") w s y
theorem sort_iff {a b c w s y} : SortAt a b c w s y ↔ y = sort a b c w s := by unfold sort; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => charset_iff) fun _ _ => kept_iff
def thread (algorithm charset : V) (search : List V) : M V := do
  let e ← charsetM charset
  keptC (st "THREAD") (.by_ "self._atom" algorithm :: .raw e :: raws search) (st "THREAD")
def ThreadAt (algorithm charset : V) (search : List V) (w : World) (s : S) (y : R V) : Prop := Got (CharsetAt charset w s) y fun e s => KeptAt (st "THREAD") (.by_ "self._atom" algorithm :: .raw e :: raws search) (st "THREAD") w s y
theorem thread_iff {a b c w s y} : ThreadAt a b c w s y ↔ y = thread a b c w s := by unfold thread; rw [bind_run]; exact got_iff (fun _ => charset_iff) fun _ _ => kept_iff
/-- With a charset the word CHARSET and the charset come first, which UTF8 mode does not allow. -/
def search (charset : V) (criteria : List V) : M V :=
  if ¬charset = .none then do ifV (← im "utf8_enabled") (raise (errX (cs "Non-None charset not valid in UTF8 mode"))) (keptC (st "SEARCH") (.raw (st "CHARSET") :: .by_ "self._astring" charset :: raws criteria) (st "SEARCH"))
  else keptC (st "SEARCH") (raws criteria) (st "SEARCH")
def SearchAt (charset : V) (criteria : List V) (w : World) (s : S) (y : R V) : Prop := (¬charset = .none → Im s "utf8_enabled" y fun u => IfV u w s y (fun s => y = (.error (errX (cs "Non-None charset not valid in UTF8 mode")), s))
  fun s => KeptAt (st "SEARCH") (.raw (st "CHARSET") :: .by_ "self._astring" charset :: raws criteria) (st "SEARCH") w s y) ∧ (¬¬charset = .none → KeptAt (st "SEARCH") (raws criteria) (st "SEARCH") w s y)
theorem search_iff {a b w s y} : SearchAt a b w s y ↔ y = search a b w s := by unfold search; rw [ite_run]; exact if_iff (by rw [bind_run]; exact im_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => kept_iff) kept_iff
/-- getquotaroot (:690-698): the type of the first answer is used for the second one. -/
def getquotaroot (box : V) : M V := do
  let (t, d) ← unpack2 (← plainC (st "GETQUOTAROOT") [.by_ "self._astring" box])
  let (t, q) ← unpack2 (← call "self._untagged_response" [t, d, st "QUOTA"])
  let (t, r) ← unpack2 (← call "self._untagged_response" [t, d, st "QUOTAROOT"])
  return Dt.tupleV [t, V.list [r, q]]
def QuotarootAt (box : V) (w : World) (s : S) (y : R V) : Prop := Got (PlainAt (st "GETQUOTAROOT") [.by_ "self._astring" box] w s) y fun r s => Unpack2 r w s y fun t d s =>
  On (w.ask "self._untagged_response" [t, d, st "QUOTA"] s) y fun r s => Unpack2 r w s y fun t q s => On (w.ask "self._untagged_response" [t, d, st "QUOTAROOT"] s) y fun r s => Unpack2 r w s y fun t r s => y = (.ok (Dt.tupleV [t, V.list [r, q]]), s)
theorem quotaroot_iff {b w s y} : QuotarootAt b w s y ↔ y = getquotaroot b w s := by
  unfold getquotaroot; rw [bind_run]
  refine got_iff (fun _ => plain_iff) fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]; refine on_iff fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]; refine on_iff fun _ _ => ?_
  rw [bind_run]; exact unpack2_iff fun _ _ _ => Iff.rfl

/-! ### recent (:471-485), response (:488-495), idle (:701-711), xatom (:1091-1106) -/
def recent : M V := do
  let (t, d) ← unpack2 (← call "self._untagged_response" [st "OK", V.list [.none], st "RECENT"])
  ifV (← lastItem d) (return Dt.tupleV [t, d]) (do keep (← call "self.noop") (st "RECENT"))
/-- What is there already, if its last member is true, else what is there after a noop -/
def RecentAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._untagged_response" [st "OK", V.list [.none], st "RECENT"] s) y fun r s => Unpack2 r w s y fun t d s => Got (LastItem d w s) y fun x s =>
  IfV x w s y (fun s => y = (.ok (Dt.tupleV [t, d]), s)) fun s => On (w.ask "self.noop" [] s) y fun r s => Keep r (st "RECENT") w s y
theorem recent_iff {w s y} : RecentAt w s y ↔ y = recent w s := by
  unfold recent; rw [bind_run]
  refine on_iff fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]; exact got_iff (fun _ => lastItem_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact on_iff fun _ _ => keep_iff
def response (code : V) : M V := do call "self._untagged_response" [code, V.list [.none], ← upperM code]
def ResponseCAt (code : V) (w : World) (s : S) (y : R V) : Prop := Got (UpperAt code w s) y fun u s => y = w.ask "self._untagged_response" [code, V.list [.none], u] s
theorem responseC_iff {c w s y} : ResponseCAt c w s y ↔ y = response c w s := by unfold response; rw [bind_run]; exact got_iff (fun _ => upper_iff) fun _ _ => Iff.rfl
def idle (duration : Option V) : M V := call "Idler" [cls "self", dflt duration .none]
/-- `if not name in Commands: ...`: the value under the name, or none, where the name is hashed -/
def inTable (name : V) : M (Option V) := do getD "Commands" (← whichM "Commands") name
def InTable (name : V) (w : World) (s : S) (y : R (Option V)) : Prop := GetD "Commands" (whichD "Commands" s) name w s y (fun v s => y = (.ok (some v), s)) fun s => y = (.ok none, s)
theorem inTable_iff {n w s y} : InTable n w s y ↔ y = inTable n w s := by
  refine (getD_iff (f := fun v => return some v) (q := return none) (fun _ _ => Iff.rfl) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold inTable; rw [bind_run, bind_run, which_run, then_ok]
  rcases getD "Commands" (whichD "Commands" s) n w s with ⟨_ | (_ | _), _⟩ <;> rfl
/-- `Commands[name] = v` -/
def putTable (name v : V) : M V := do putD "Commands" (← whichM "Commands") name v
def PutTable (name v : V) (w : World) (s : S) (y : R V) : Prop := PutD "Commands" (whichD "Commands" s) name v w s y
theorem putTable_iff {n v w s y} : PutTable n v w s y ↔ y = putTable n v w s := by unfold putTable; rw [bind_run, which_run, then_ok]; exact putD_iff
def xatom (name : V) (args : List V) : M V := do
  let name ← upperM name
  onSome (← inTable name) (fun _ => plainC name (raws args)) (do let _ ← putTable name (Dt.tupleV [← im "state"]); plainC name (raws args))
/-- A name that Commands has not gets a new key there, whose one state is that of now. -/
def XatomAt (name : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (UpperAt name w s) y fun name s => Got (InTable name w s) y fun o s => OnSome o (fun _ => PlainAt name (raws args) w s y)
  (Im s "state" y fun t => Got (PutTable name (Dt.tupleV [t]) w s) y fun _ s => PlainAt name (raws args) w s y)
theorem xatom_iff {n a w s y} : XatomAt n a w s y ↔ y = xatom n a w s := by
  unfold xatom; simp only [bind_run]
  exact got_iff (fun _ => upper_iff) fun _ _ => got_iff (fun _ => inTable_iff) fun _ _ => onSome_iff (fun _ => plain_iff) (by simp only [bind_run]; exact im_iff fun _ => got_iff (fun _ => putTable_iff) fun _ _ => plain_iff)

/-! ### append (:502-522) -/
/-- Each of CR LF, CR and LF becomes CR LF. -/
inductive Crlf : T → T → Prop
  | nil : Crlf [] []
  | both {r u} : Crlf r u → Crlf (13 :: 10 :: r) (13 :: 10 :: u)
  | cr {r u} : r.head? ≠ some 10 → Crlf r u → Crlf (13 :: r) (13 :: 10 :: u)
  | lf {r u} : Crlf r u → Crlf (10 :: r) (13 :: 10 :: u)
  | other {c r u} : c ≠ 13 → c ≠ 10 → Crlf r u → Crlf (c :: r) (c :: u)
/-- after says that the byte before was a CR, which has its CR LF already. -/
def crlf : Bool → T → T
  | _, [] => []
  | after, c :: r => if c = 13 then 13 :: 10 :: crlf true r else if c = 10 then (if after = true then crlf false r else 13 :: 10 :: crlf false r) else c :: crlf false r
theorem crlf_cr {d : Nat} {r : T} (e : d ≠ 10) : crlf true (d :: r) = crlf false (d :: r) := by
  unfold crlf; simp only [if_neg e]
theorem crlf_ok {t u} (h : Crlf t u) : u = crlf false t := by
  induction h with
  | nil => rfl
  | both _ ih => rw [ih]; rfl
  | @cr r u n _ ih =>
    rw [ih]; show _ = 13 :: 10 :: crlf true r
    match r, n with
    | [], _ => rfl
    | d :: r, n => rw [crlf_cr fun e => n (by rw [e]; rfl)]
  | lf _ ih => rw [ih]; rfl
  | @other c r u a b _ ih => rw [ih]; show _ = crlf false (c :: r); conv => rhs; unfold crlf
                             rw [if_neg a, if_neg b]
theorem crlf_all : ∀ (n : Nat) (t : T), t.length ≤ n → Crlf t (crlf false t)
  | _, [], _ => .nil
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: r, h => by
    have hr : r.length ≤ n := Nat.le_of_succ_le_succ h
    by_cases k : c = 13
    · subst k
      show Crlf _ (13 :: 10 :: crlf true r)
      match r, hr with
      | [], _ => exact .cr (by simp) .nil
      | d :: r, hr =>
        by_cases e : d = 10
        · subst e; exact .both (crlf_all n r (Nat.le_of_succ_le hr))
        · rw [crlf_cr e]; exact .cr (by simp [e]) (crlf_all n _ hr)
    · by_cases e : c = 10
      · subst e; exact .lf (crlf_all n r hr)
      · have : crlf false (c :: r) = c :: crlf false r := by conv => lhs; unfold crlf
                                                             rw [if_neg k, if_neg e]
        rw [this]; exact .other k e (crlf_all n r hr)
theorem crlf_iff {t u} : Crlf t u ↔ u = crlf false t := ⟨crlf_ok, fun h => h ▸ crlf_all _ t (Nat.le_refl _)⟩
/-- `v if v else d`, with a call for a true v -/
def orNone (v : V) (f : String) : M V := ifV v (call f [v]) (return .none)
def OrNone (v : V) (f : String) (w : World) (s : S) (y : R V) : Prop := IfV v w s y (fun s => y = w.ask f [v] s) fun s => y = (.ok .none, s)
theorem orNone_iff {v f w s y} : OrNone v f w s y ↔ y = orNone v f w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def append (box flags date message : V) : M V := do
  let box ← ifV box (return box) (return st "INBOX")
  let flags ← orNone flags "self._set_quote"
  let date ← orNone date "Time2Internaldate"
  let t ← octets message
  set "self.literal" (bytesV (crlf false t))
  plainC (st "APPEND") [.by_ "self._astring" box, .raw flags, .raw date]
/-- A false mailbox is INBOX, false flags and a false date are None; the message with each end of a line as CR LF is the literal. -/
def AppendCAt (box flags date message : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IfV box w s z (fun s => z = (.ok box, s)) fun s => z = (.ok (st "INBOX"), s)) y fun box s => Got (OrNone flags "self._set_quote" w s) y fun flags s =>
  Got (OrNone date "Time2Internaldate" w s) y fun date s => Octets message w s y fun t s => ∀ u, Crlf t u → ∀ s1, s1 = s.put [(cs "self.literal", bytesV u)] → PlainAt (st "APPEND") [.by_ "self._astring" box, .raw flags, .raw date] w s1 y
theorem appendC_iff {a b c d w s y} : AppendCAt a b c d w s y ↔ y = append a b c d w s := by
  unfold append; simp only [bind_run]
  refine got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => orNone_iff) fun _ _ => got_iff (fun _ => orNone_iff) fun _ _ => octets_iff fun t s => ?_
  simp only [crlf_iff, forall_eq, set_run, then_ok]; exact plain_iff

/-! ### login (:727-740), authenticate (:525-552), login_cram_md5 (:743-749), _CRAM_MD5_AUTH (:752-765), logout (:768-778) -/
/-- Two values that are no objects are equal: two numbers with a float among them by their size, other ones as Dt.Same says. -/
def SameFlat (a b : V) : Prop := (∀ p q, floats a b = some (p, q) → SameSize p q) ∧ (floats a b = none → Dt.Same a b)
def sameFlat (a b : V) : Bool := match floats a b with | some p => sameSize p.1 p.2 | none => sameV a b
theorem sameFlat_iff {a b : V} : SameFlat a b ↔ sameFlat a b = true := by
  unfold SameFlat sameFlat
  cases floats a b with
  | some p => obtain ⟨p, q⟩ := p; exact ⟨fun h => sameSize_iff.2 (h.1 p q rfl), fun h => ⟨fun _ _ e => (by cases e; exact sameSize_iff.1 h), fun e => by cases e⟩⟩
  | none => exact ⟨fun h => same_v.1 (h.2 rfl), fun h => ⟨fun _ _ e => (by cases e), fun _ => same_v.2 h⟩⟩
/-- `a != b` -/
def neC (a b : V) : M V := if flatPair a b = true then return .bool (!sameFlat a b) else call "!=" [a, b]
def NeC (a b : V) (w : World) (s : S) (y : R V) : Prop := (flatPair a b = true → (SameFlat a b → y = (.ok (.bool false), s)) ∧ (¬SameFlat a b → y = (.ok (.bool true), s))) ∧ (¬flatPair a b = true → y = w.ask "!=" [a, b] s)
theorem neC_iff {a b w s y} : NeC a b w s y ↔ y = neC a b w s := by
  unfold neC; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  rw [sameFlat_iff]; cases sameFlat a b <;> simp [pure_run]
/-- `v.decode(e, 'replace')`, where e is a name of UTF-8; it has to give a text. -/
def utf8Text (v : V) (e : String) : M T := onSome (rawOf v) (fun t => (match UnicodeObj.utf8Decode t .replace with | .ok u => return u | .error _ => raise badShape)) (do text (← method "decode" v [st e, st "replace"]))
def Utf8Text {β : Type} (v : V) (e : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := OnSome (rawOf v) (fun t => (∀ u, UnicodeObj.utf8Decode t .replace = .ok u → K u s) ∧ ((∀ u, UnicodeObj.utf8Decode t .replace ≠ .ok u) → y = (.error badShape, s)))
  (Got (Method "decode" v [st e, st "replace"] [] w s) y fun t s => IsText t s y (K · s))
theorem utf8Text_iff {β : Type} {v e w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Utf8Text v e w s y K ↔ y = Then (utf8Text v e w s) k := onSome_then (fun t => by
  cases UnicodeObj.utf8Decode t .replace with
  | ok u => exact ⟨fun q => (h _ _).1 (q.1 u rfl), fun q => ⟨fun _ e => (by cases e; exact (h _ _).2 q), fun n => absurd rfl (n u)⟩⟩
  | error x => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩) (by rw [bind_run, then_then]; exact got_iff (fun _ => method_iff) fun _ _ => isText_iff fun _ => h _ _)
/-- What login and authenticate do with typ and dat: all but OK is an error with the last of dat; after OK the state is AUTH, and the capabilities are read again. -/
def entered (r : V) (e : String) : M V := do
  let (t, d) ← unpack2 r
  ifV (← neC t (st "OK")) (do let x ← utf8Text (← lastItem d) e; raise (errX x)) (do set "self.state" (st "AUTH"); let _ ← call "self._refresh_capabilities"; return Dt.tupleV [t, d])
def Entered (r : V) (e : String) (w : World) (s : S) (y : R V) : Prop := Unpack2 r w s y fun t d s => Got (NeC t (st "OK") w s) y fun b s => IfV b w s y (fun s => Got (LastItem d w s) y fun v s => Utf8Text v e w s y fun x s => y = (.error (errX x), s))
  fun s => On (w.ask "self._refresh_capabilities" [] (s.put [(cs "self.state", st "AUTH")])) y fun _ s => y = (.ok (Dt.tupleV [t, d]), s)
theorem entered_iff {r e w s y} : Entered r e w s y ↔ y = entered r e w s := by
  unfold entered; rw [bind_run]
  refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]
  exact got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => lastItem_iff) fun _ _ => utf8Text_iff fun _ _ => Iff.rfl) fun s => by simp only [bind_run, set_run, then_ok]; exact on_iff fun _ _ => Iff.rfl
def login (user password : V) : M V := do entered (← plainC (st "LOGIN") [.by_ "self._astring" user, .by_ "self._quote" password]) "UTF-8"
def LoginAt (user password : V) (w : World) (s : S) (y : R V) : Prop := Got (PlainAt (st "LOGIN") [.by_ "self._astring" user, .by_ "self._quote" password] w s) y fun r s => Entered r "UTF-8" w s y
theorem login_iff {u p w s y} : LoginAt u p w s y ↔ y = login u p w s := by unfold login; rw [bind_run]; exact got_iff (fun _ => plain_iff) fun _ _ => entered_iff
def authenticate (mechanism authobject : V) : M V := do
  let mech ← upperM mechanism
  set "self.literal" (← method ".process" (← call "_Authenticator" [authobject]) [])
  entered (← plainC (st "AUTHENTICATE") [.by_ "self._atom" mech]) "utf-8"
/-- The method process of a new _Authenticator is the literal of the command. -/
def AuthenticateAt (mechanism authobject : V) (w : World) (s : S) (y : R V) : Prop := Got (UpperAt mechanism w s) y fun mech s => On (w.ask "_Authenticator" [authobject] s) y fun a s => Got (Method ".process" a [] [] w s) y fun p s =>
  Got (PlainAt (st "AUTHENTICATE") [.by_ "self._atom" mech] w (s.put [(cs "self.literal", p)])) y fun r s => Entered r "utf-8" w s y
theorem authenticate_iff {m a w s y} : AuthenticateAt m a w s y ↔ y = authenticate m a w s := by
  unfold authenticate; simp only [bind_run]
  exact got_iff (fun _ => upper_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => by rw [set_run, then_ok]; exact got_iff (fun _ => plain_iff) fun _ _ => entered_iff
def loginCram (user password : V) : M V := do set "self.user" user; set "self.password" password; call "self.authenticate" [st "CRAM-MD5", cls "self._CRAM_MD5_AUTH"]
def LoginCramAt (user password : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.authenticate" [st "CRAM-MD5", cls "self._CRAM_MD5_AUTH"] (s.put [(cs "self.user", user), (cs "self.password", password)])
theorem loginCram_iff {u p w s y} : LoginCramAt u p w s y ↔ y = loginCram u p w s := Iff.rfl
def cramAuth (challenge : V) : M V := do
  let p ← im "password"
  let key ← isA (isStr p) p (cls "str") (do utf8Of (← im "password")) (im "password")
  let code ← tryX (call "hmac.HMAC" [key, challenge, st "md5"]) ["ValueError"] fun _ => raise (errX (cs "CRAM-MD5 authentication is not supported"))
  let u ← fmt (← im "user")
  let d ← fmt (← method "hexdigest" code [])
  return .str (u ++ (32 :: d))
/-- The user, a blank and the digest of the challenge under the password, which is made UTF-8 when it is a text -/
def CramAuthAt (challenge : V) (w : World) (s : S) (y : R V) : Prop := Im s "password" y fun p => Got (fun z => IsA (isStr p) p (cls "str") w s z (fun s => Im s "password" z fun p => Utf8Of p w s z) fun s => Im s "password" z fun p => z = (.ok p, s)) y fun key s =>
  Or (w.ask "hmac.HMAC" [key, challenge, st "md5"] s) ["ValueError"] y (fun _ s => y = (.error (errX (cs "CRAM-MD5 authentication is not supported")), s)) fun code s => Im s "user" y fun u => Fmt u w s y fun u s =>
  Got (Method "hexdigest" code [] [] w s) y fun d s => Fmt d w s y fun d s => y = (.ok (.str (u ++ (32 :: d))), s)
theorem else_id {α β : Type} {r : R α} {c} {g : X → S → R β} {k : α → S → R β} {h : X → S → R α} (hg : ∀ e s, g e s = Then (h e s) k) : Else r c g k = Then (Else r c h fun a s => (.ok a, s)) k := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; dsimp only; split
    · exact hg _ _
    · rfl
  · rfl
theorem cramAuth_iff {c w s y} : CramAuthAt c w s y ↔ y = cramAuth c w s := by
  unfold cramAuth; simp only [bind_run]
  refine im_iff fun p => got_iff (fun z => isA_iff (fun _ => by rw [bind_run]; exact im_iff fun _ => utf8Of_iff) fun s => (im_iff (w := w) (k := fun p s => (.ok p, s)) fun _ => Iff.rfl).trans (by rw [then_id])) fun _ _ => ?_
  rw [try_run, ← else_id (g := fun _ s => (.error (errX (cs "CRAM-MD5 authentication is not supported")), s)) fun _ _ => rfl]
  refine or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_
  exact im_iff fun _ => fmt_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => fmt_iff fun _ _ => Iff.rfl
def logout : M V := do
  set "self.state" (st "LOGOUT")
  let (t, d) ← unpack2 (← plainC (st "LOGOUT") [])
  let _ ← call "self.shutdown"
  return Dt.tupleV [t, d]
def LogoutAt (w : World) (s : S) (y : R V) : Prop := Got (PlainAt (st "LOGOUT") [] w (s.put [(cs "self.state", st "LOGOUT")])) y fun r s => Unpack2 r w s y fun t d s => On (w.ask "self.shutdown" [] s) y fun _ s => y = (.ok (Dt.tupleV [t, d]), s)
theorem logout_iff {w s y} : LogoutAt w s y ↔ y = logout w s := by
  unfold logout; simp only [bind_run, set_run, then_ok]
  exact got_iff (fun _ => plain_iff) fun _ _ => unpack2_iff fun _ _ _ => on_iff fun _ _ => Iff.rfl

/-! ### close (:572-584) and unselect (:1075-1088), select (:875-904), enable (:619-629), starttls (:949-970) -/
def leaving (name : String) : M V := do let (t, d) ← finally_ (do unpack2 (← plainC (st name) [])) (set "self.state" (st "AUTH")); return Dt.tupleV [t, d]
/-- The state is AUTH afterwards, whatever comes. -/
def LeavingAt (name : String) (w : World) (s : S) (y : R V) : Prop := ∀ z, Got (PlainAt (st name) [] w s) z (fun r s => Unpack2 r w s z fun t d s => z = (.ok (Dt.tupleV [t, d]), s)) → y = (z.1, z.2.put [(cs "self.state", st "AUTH")])
theorem leaving_iff {n w s y} : LeavingAt n w s y ↔ y = leaving n w s := by
  have h : ∀ z : R V, Got (PlainAt (st n) [] w s) z (fun r s => Unpack2 r w s z fun t d s => z = (.ok (Dt.tupleV [t, d]), s)) ↔ z = Then (plainC (st n) [] w s) fun r s => Then (unpack2 r w s) fun p s => (.ok (Dt.tupleV [p.1, p.2]), s) :=
    fun z => got_iff (fun _ => plain_iff) fun _ _ => unpack2_iff fun _ _ _ => Iff.rfl
  unfold LeavingAt; simp only [h, forall_eq]
  unfold leaving finally_; simp only [bind_run, set_run, then_ok]
  rcases plainC (st n) [] w s with ⟨e | r, s1⟩
  · exact Iff.rfl
  · show (y = ((Then (unpack2 r w s1) _).1, _)) ↔ _
    simp only [Then]; rcases unpack2 r w s1 with ⟨e | p, s2⟩ <;> exact Iff.rfl
def select (box readonly : V) : M V := do
  set "self.untagged_responses" (.dict .nil)
  set "the dict self.untagged_responses" (cls "a new dict")
  set "self.is_readonly" readonly
  let name ← ifV readonly (return st "EXAMINE") (return st "SELECT")
  let (t, d) ← unpack2 (← plainC name [.by_ "self._astring" box])
  ifV (← neC t (st "OK")) (do set "self.state" (st "AUTH"); return Dt.tupleV [t, d]) (do
    set "self.state" (st "SELECTED")
    let last := do onSome (← getK "untagged_responses" (st "EXISTS")) (fun v => return Dt.tupleV [t, v]) (return Dt.tupleV [t, V.list [.none]])
    onSome (← getK "untagged_responses" (st "READ-ONLY")) (fun _ => ifV readonly last (do
      let _ ← dbg 1 (do call "self._dump_ur" [← im "untagged_responses"]) (return .none)
      let b ← reprV box
      raise (readonlyX (b ++ cs " is not writable")))) last)
/-- untagged_responses is a new empty dict; the one that was there before stays as it is. EXAMINE is sent for a true readonly, else SELECT. An answer that is not OK is given back, in the state AUTH. Else the state is SELECTED; READ-ONLY for a false readonly is an error, and the answer has what was kept under EXISTS, or [None]. -/
def SelectAt (box readonly : V) (w : World) (s : S) (y : R V) : Prop := ∀ s0, s0 = s.put [(cs "self.untagged_responses", .dict .nil), (cs "the dict self.untagged_responses", cls "a new dict"), (cs "self.is_readonly", readonly)] →
  Got (fun z => IfV readonly w s0 z (fun s => z = (.ok (st "EXAMINE"), s)) fun s => z = (.ok (st "SELECT"), s)) y fun name s => Got (PlainAt name [.by_ "self._astring" box] w s) y fun r s => Unpack2 r w s y fun t d s =>
  Got (NeC t (st "OK") w s) y fun b s => IfV b w s y (fun s => y = (.ok (Dt.tupleV [t, d]), s.put [(cs "self.state", st "AUTH")])) fun s => ∀ s1, s1 = s.put [(cs "self.state", st "SELECTED")] →
    let Last (s : S) : Prop := GetK "untagged_responses" (st "EXISTS") w s y (fun v s => y = (.ok (Dt.tupleV [t, v]), s)) fun s => y = (.ok (Dt.tupleV [t, V.list [.none]]), s)
    GetK "untagged_responses" (st "READ-ONLY") w s1 y (fun _ s => IfV readonly w s y Last fun s =>
      Got (fun z => Dbg 1 w s z (fun s => Im s "untagged_responses" z fun u => z = w.ask "self._dump_ur" [u] s) fun s => z = (.ok .none, s)) y fun _ s => ReprV w y box s fun b s => y = (.error (readonlyX (b ++ cs " is not writable")), s)) Last
theorem select_iff {b r w s y} : SelectAt b r w s y ↔ y = select b r w s := by
  unfold select SelectAt; simp only [forall_eq, bind_run, set_run, then_ok]
  refine got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => plain_iff) fun _ _ => ?_
  refine unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  refine got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run, set_run, then_ok]
  have last : ∀ t s, (GetK "untagged_responses" (st "EXISTS") w s y (fun v s => y = (.ok (Dt.tupleV [t, v]), s)) fun s => y = (.ok (Dt.tupleV [t, V.list [.none]]), s)) ↔ y = (do onSome (← getK "untagged_responses" (st "EXISTS")) (fun v => return Dt.tupleV [t, v]) (return Dt.tupleV [t, V.list [.none]]) : M V) w s :=
    fun t s => getK_iff (fun _ _ => Iff.rfl) fun _ => Iff.rfl
  exact getK_iff (fun _ _ => ifV_iff (fun _ => last _ _) fun _ => by simp only [bind_run]; exact got_iff (fun _ => dbg_iff (fun _ => by rw [bind_run]; exact im_iff fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => reprV_iff _ _ _ _ fun _ _ => Iff.rfl) fun _ => last _ _
/-- `t in v` for a text t of the source: the members of a tuple or a list, a part of a text, a key of a dict; bytes are a TypeError. -/
def hasWord (t : String) (v : V) : M V := if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else
  onSome (pairsOf v) (fun l _ s => match findIn s (st t) l with | some _ => (.ok (.bool true), s) | none => (.ok (.bool false), s)) (Xs.inM (st t) v)
def HasWord (t : String) (v : V) (w : World) (s : S) (y : R V) : Prop := ((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true →
  OnSome (pairsOf v) (fun l => FindIn s (st t) l (fun _ => y = (.ok (.bool true), s)) (y = (.ok (.bool false), s))) (Xs.InAt (st t) v w s y))
theorem hasWord_iff {t v w s y} : HasWord t v w s y ↔ y = hasWord t v w s := by
  unfold hasWord; rw [ite_run]
  refine if_iff Iff.rfl (onSome_iff (fun l => ?_) Xs.in_iff)
  refine (findIn_iff (p := fun _ => (.ok (.bool true), s)) (q := (.ok (.bool false), s)) (fun _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findIn s (st t) l <;> rfl
def enable (capability : V) : M V := do
  ifV (← hasWord "ENABLE" (← im "capabilities")) (do
    let (t, d) ← unpack2 (← plainC (st "ENABLE") [.raw capability])
    let _ ← ifV (← cmpM .eq t (st "OK")) (do ifV (← hasWord "UTF8=ACCEPT" (← upperM capability)) (call "self._mode_utf8") (return .none)) (return .none)
    return Dt.tupleV [t, d]) (raise (errX (cs "Server does not support ENABLE")))
/-- After OK the mode is UTF-8 when the capability has UTF8=ACCEPT in it, in any case of the letters. -/
def EnableAt (capability : V) (w : World) (s : S) (y : R V) : Prop := Im s "capabilities" y fun c => Got (HasWord "ENABLE" c w s) y fun r s => IfV r w s y
  (fun s => Got (PlainAt (st "ENABLE") [.raw capability] w s) y fun r s => Unpack2 r w s y fun t d s => Got (CmpAt .eq t (st "OK") w s) y fun b s =>
    Got (fun z => IfV b w s z (fun s => Got (UpperAt capability w s) z fun u s => Got (HasWord "UTF8=ACCEPT" u w s) z fun b s => IfV b w s z (fun s => z = w.ask "self._mode_utf8" [] s) fun s => z = (.ok .none, s)) fun s => z = (.ok .none, s)) y fun _ s => y = (.ok (Dt.tupleV [t, d]), s))
  fun s => y = (.error (errX (cs "Server does not support ENABLE")), s)
theorem enable_iff {c w s y} : EnableAt c w s y ↔ y = enable c w s := by
  unfold enable; simp only [bind_run]
  refine im_iff fun _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  rw [bind_run]; refine got_iff (fun _ => plain_iff) fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => upper_iff) fun _ _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl
/-- A method of a value that is known is missing before its arguments are looked up. -/
def attrFirst (v : V) (n : String) (m : M V) : M V := if known v = true then raise (attrX v n) else m
def AttrFirst (v : V) (n : String) (s : S) (y : R V) (K : Prop) : Prop := (known v = true → y = (.error (attrX v n), s)) ∧ (¬known v = true → K)
theorem attrFirst_iff {v n m w s y} {K : Prop} (h : K ↔ y = m w s) : AttrFirst v n s y K ↔ y = attrFirst v n m w s := by unfold attrFirst; rw [ite_run]; exact if_iff Iff.rfl h
/-- `f(*args, **kw)`: None, a number, a text or a container cannot be called; an object is. -/
def callK (f : V) (args : List V) (kw : List (T × V)) : M V := if known f = true then raise (typeX (cs "'" ++ (kindOf f ++ cs "' object is not callable"))) else call "call" (f :: args) kw
def CallK (f : V) (args : List V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := (known f = true → y = (.error (typeX (cs "'" ++ (kindOf f ++ cs "' object is not callable"))), s)) ∧ (¬known f = true → y = w.ask "call" (f :: args) s kw)
theorem callK_iff {f a k w s y} : CallK f a k w s y ↔ y = callK f a k w s := by unfold callK; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def newSock (ctx : V) : M V := do
  let _ ← call "self._close_imaplib_file"
  set "self.sock" (← (do let f ← method ".wrap_socket" ctx []; let k ← im "sock"; let h ← im "host"; callK f [k] [(cs "server_hostname", h)] : M V))
  set "self._imaplib_file" (← method "makefile" (← im "sock") [st "rb"])
  set "self._tls_established" (.bool true)
  call "self._get_capabilities"
def NewSock (ctx : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._close_imaplib_file" [] s) y fun _ s => Got (fun z => Got (Method ".wrap_socket" ctx [] [] w s) z fun f s => Im s "sock" z fun k => Im s "host" z fun h => CallK f [k] [(cs "server_hostname", h)] w s z) y fun k s =>
  ∀ s1, s1 = s.put [(cs "self.sock", k)] → Im s1 "sock" y fun k => Got (Method "makefile" k [st "rb"] [] w s1) y fun f s => y = w.ask "self._get_capabilities" [] (s.put [(cs "self._imaplib_file", f), (cs "self._tls_established", .bool true)])
theorem newSock_iff {c w s y} : NewSock c w s y ↔ y = newSock c w s := by
  unfold newSock NewSock; simp only [bind_run, set_run, then_ok, forall_eq]
  exact on_iff fun _ _ => got_iff (fun _ => by exact got_iff (fun _ => method_iff) fun _ _ => im_iff fun _ => im_iff fun _ => callK_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def haveSsl : M Bool := fun _ s => (.ok (decide (s.attrs (cs "HAVE_SSL") = some (.bool true))), s)
def starttls (ssl_context : V) : M V := do
  if (← haveSsl) = true then (do
    ifV (← im "_tls_established") (raise (abortX (cs "TLS session already established"))) (do
      ifV (← hasWord "STARTTLS" (← im "capabilities")) (do
        let ctx ← (if ssl_context = V.none then call "ssl._create_stdlib_context" else return ssl_context : M V)
        let (t, d) ← unpack2 (← plainC (st "STARTTLS") [])
        ifV (← cmpM .eq t (st "OK")) (do let _ ← newSock ctx; call "self._untagged_response" [t, d, st "STARTTLS"]) (raise (errX (cs "Couldn't establish TLS session")))) (raise (abortX (cs "TLS not supported by server"))))) else raise (errX (cs "SSL support missing"))
/-- After OK the socket is that of the context for the old socket and the host, with a new file, and the capabilities are asked again; every other answer is an error. -/
def StarttlsAt (ssl_context : V) (w : World) (s : S) (y : R V) : Prop := (s.attrs (cs "HAVE_SSL") = some (.bool true) → Im s "_tls_established" y fun e => IfV e w s y (fun s => y = (.error (abortX (cs "TLS session already established")), s))
  fun s => Im s "capabilities" y fun c => Got (HasWord "STARTTLS" c w s) y fun r s => IfV r w s y
    (fun s => Got (fun z => (ssl_context = V.none → z = w.ask "ssl._create_stdlib_context" [] s) ∧ (¬ssl_context = V.none → z = (.ok ssl_context, s))) y fun ctx s => Got (PlainAt (st "STARTTLS") [] w s) y fun r s => Unpack2 r w s y fun t d s =>
      Got (CmpAt .eq t (st "OK") w s) y fun b s => IfV b w s y (fun s => Got (NewSock ctx w s) y fun _ s => y = w.ask "self._untagged_response" [t, d, st "STARTTLS"] s) fun s => y = (.error (errX (cs "Couldn't establish TLS session")), s))
    fun s => y = (.error (abortX (cs "TLS not supported by server")), s)) ∧ (¬s.attrs (cs "HAVE_SSL") = some (.bool true) → y = (.error (errX (cs "SSL support missing")), s))
theorem starttls_iff {c w s y} : StarttlsAt c w s y ↔ y = starttls c w s := by
  unfold starttls haveSsl; rw [bind_run, then_ok, ite_run]; simp only [decide_eq_true_eq]
  refine if_iff ?_ Iff.rfl
  rw [bind_run]; refine im_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run]; refine im_iff fun _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  rw [bind_run]; refine got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => ?_
  rw [bind_run]; refine got_iff (fun _ => plain_iff) fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  dsimp only; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => newSock_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl

/-! ### uid (:1018-1064) -/
def refuse (name : V) : M V := do
  let n ← strN name
  let t ← strN (← im "state")
  let all ← joinAll (← statesOf name)
  raise (errX (cs "command " ++ (n ++ (cs " illegal in state " ++ (t ++ (cs ", only allowed in states " ++ all))))))
def Refuse (name : V) (w : World) (s : S) (y : R V) : Prop := StrN name w s y fun n s => Im s "state" y fun state => StrN state w s y fun t s => Got (StatesOf name w s) y fun all s => JoinAll all s y fun all =>
  y = (.error (errX (cs "command " ++ (n ++ (cs " illegal in state " ++ (t ++ (cs ", only allowed in states " ++ all)))))), s)
theorem refuse_iff {n w s y} : Refuse n w s y ↔ y = refuse n w s := by
  unfold refuse; simp only [bind_run]; exact strN_iff fun _ _ => im_iff fun _ => strN_iff fun _ _ => got_iff (fun _ => statesOf_iff) fun _ _ => joinAll_iff fun _ => Iff.rfl
def fewStar (n : Nat) : X := builtinX "ValueError" [] (cs "not enough values to unpack (expected at least 2, got " ++ (Bd.num n ++ cs ")"))
/-- What stands behind the name of the command: for five commands their arguments are made ready as their own methods do it, and their number must be right; for others they stay. -/
def ready (command : V) (args : List V) : M (List V) := do
  ifV (← cmpM .eq command (st "COPY")) (match args with | [a, b] => do let a ← call "self._sequence_set" [a]; let b ← call "self._astring" [b]; return [a, b] | l => raise (if l.length < 2 then tooFew 2 l.length else tooManyOf 2 l.length)) (do
  ifV (← cmpM .eq command (st "FETCH")) (match args with | [a, b] => do let a ← call "self._sequence_set" [a]; let b ← call "self._fetch_parts" [b]; return [a, b] | l => raise (if l.length < 2 then tooFew 2 l.length else tooManyOf 2 l.length)) (do
  ifV (← cmpM .eq command (st "STORE")) (match args with | [a, o, f] => do let a ← call "self._sequence_set" [a]; let f ← call "self._set_quote" [f]; return [a, o, f] | l => raise (if l.length < 3 then tooFew 3 l.length else tooManyOf 3 l.length)) (do
  ifV (← cmpM .eq command (st "SORT")) (match args with | a :: c :: r => do let c ← charsetM c; let a ← call "self._set_quote" [a]; return a :: c :: r | l => raise (fewStar l.length)) (do
  ifV (← cmpM .eq command (st "THREAD")) (match args with | a :: c :: r => do let c ← charsetM c; let a ← call "self._atom" [a]; return a :: c :: r | l => raise (fewStar l.length)) (return args)))))
/-- The two members of args go to P, or it is a ValueError. -/
def Two (args : List V) (s : S) (y : R (List V)) (P : V → V → Prop) : Prop := (∀ a b, args = [a, b] → P a b) ∧ (args.length < 2 → y = (.error (tooFew 2 args.length), s)) ∧ (2 < args.length → y = (.error (tooManyOf 2 args.length), s))
def Three (args : List V) (s : S) (y : R (List V)) (P : V → V → V → Prop) : Prop := (∀ a b c, args = [a, b, c] → P a b c) ∧ (args.length < 3 → y = (.error (tooFew 3 args.length), s)) ∧ (3 < args.length → y = (.error (tooManyOf 3 args.length), s))
def TwoMore (args : List V) (s : S) (y : R (List V)) (P : V → V → List V → Prop) : Prop := (∀ a b r, args = a :: b :: r → P a b r) ∧ (args.length < 2 → y = (.error (fewStar args.length), s))
def Ready (command : V) (args : List V) (w : World) (s : S) (y : R (List V)) : Prop :=
  Got (CmpAt .eq command (st "COPY") w s) y fun r s => IfV r w s y (fun s => Two args s y fun a b => On (w.ask "self._sequence_set" [a] s) y fun a s => On (w.ask "self._astring" [b] s) y fun b s => y = (.ok [a, b], s)) fun s =>
  Got (CmpAt .eq command (st "FETCH") w s) y fun r s => IfV r w s y (fun s => Two args s y fun a b => On (w.ask "self._sequence_set" [a] s) y fun a s => On (w.ask "self._fetch_parts" [b] s) y fun b s => y = (.ok [a, b], s)) fun s =>
  Got (CmpAt .eq command (st "STORE") w s) y fun r s => IfV r w s y (fun s => Three args s y fun a o f => On (w.ask "self._sequence_set" [a] s) y fun a s => On (w.ask "self._set_quote" [f] s) y fun f s => y = (.ok [a, o, f], s)) fun s =>
  Got (CmpAt .eq command (st "SORT") w s) y fun r s => IfV r w s y (fun s => TwoMore args s y fun a c r => Got (CharsetAt c w s) y fun c s => On (w.ask "self._set_quote" [a] s) y fun a s => y = (.ok (a :: c :: r), s)) fun s =>
  Got (CmpAt .eq command (st "THREAD") w s) y fun r s => IfV r w s y (fun s => TwoMore args s y fun a c r => Got (CharsetAt c w s) y fun c s => On (w.ask "self._atom" [a] s) y fun a s => y = (.ok (a :: c :: r), s)) fun s => y = (.ok args, s)
theorem two_iff {args : List V} {w s} {y : R (List V)} {P : V → V → Prop} {p : V → V → M (List V)} (h : ∀ a b, P a b ↔ y = p a b w s) : Two args s y P ↔ y = (match args with | [a, b] => p a b | l => raise (if l.length < 2 then tooFew 2 l.length else tooManyOf 2 l.length) : M (List V)) w s := by
  match args with
  | [a, b] => exact ⟨fun q => (h a b).1 (q.1 a b rfl), fun q => ⟨fun _ _ e => (by cases e; exact (h a b).2 q), fun n => by simp at n, fun n => by simp at n⟩⟩
  | [] => exact ⟨fun q => q.2.1 (by simp), fun q => ⟨fun _ _ e => (by cases e), fun _ => q, fun n => by simp at n⟩⟩
  | [a] => exact ⟨fun q => q.2.1 (by simp), fun q => ⟨fun _ _ e => (by cases e), fun _ => q, fun n => by simp at n⟩⟩
  | a :: b :: c :: l => exact ⟨fun q => q.2.2 (by simp), fun q => ⟨fun _ _ e => (by cases e), fun n => (by simp at n; omega), fun _ => q⟩⟩
theorem three_iff {args : List V} {w s} {y : R (List V)} {P : V → V → V → Prop} {p : V → V → V → M (List V)} (h : ∀ a b c, P a b c ↔ y = p a b c w s) : Three args s y P ↔ y = (match args with | [a, b, c] => p a b c | l => raise (if l.length < 3 then tooFew 3 l.length else tooManyOf 3 l.length) : M (List V)) w s := by
  match args with
  | [a, b, c] => exact ⟨fun q => (h a b c).1 (q.1 a b c rfl), fun q => ⟨fun _ _ _ e => (by cases e; exact (h a b c).2 q), fun n => by simp at n, fun n => by simp at n⟩⟩
  | [] => exact ⟨fun q => q.2.1 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q, fun n => by simp at n⟩⟩
  | [a] => exact ⟨fun q => q.2.1 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q, fun n => by simp at n⟩⟩
  | [a, b] => exact ⟨fun q => q.2.1 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q, fun n => by simp at n⟩⟩
  | a :: b :: c :: d :: l => exact ⟨fun q => q.2.2 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun n => (by simp at n; omega), fun _ => q⟩⟩
theorem twoMore_iff {args : List V} {w s} {y : R (List V)} {P : V → V → List V → Prop} {p : V → V → List V → M (List V)} (h : ∀ a b r, P a b r ↔ y = p a b r w s) : TwoMore args s y P ↔ y = (match args with | a :: b :: r => p a b r | l => raise (fewStar l.length) : M (List V)) w s := by
  match args with
  | a :: b :: r => exact ⟨fun q => (h a b r).1 (q.1 a b r rfl), fun q => ⟨fun _ _ _ e => (by cases e; exact (h a b r).2 q), fun n => by simp at n; omega⟩⟩
  | [] => exact ⟨fun q => q.2 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q⟩⟩
  | [a] => exact ⟨fun q => q.2 (by simp), fun q => ⟨fun _ _ _ e => (by cases e), fun _ => q⟩⟩
theorem ready_iff {c args w s y} : Ready c args w s y ↔ y = ready c args w s := by
  unfold Ready ready; rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => two_iff fun _ _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => two_iff fun _ _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => three_iff fun _ _ _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => twoMore_iff fun _ _ _ => by simp only [bind_run]; exact got_iff (fun _ => charset_iff) fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => twoMore_iff fun _ _ _ => by simp only [bind_run]; exact got_iff (fun _ => charset_iff) fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
def uid (command : V) (args : List V) : M V := do
  let c ← upperM command
  onSome (← inTable c) (fun _ => do
    let state ← im "state"
    ifV (← Xs.inM state (← statesOf c)) (do
      let args ← ready c args
      let r ← plainC (st "UID") (.by_ "self._atom" c :: raws args)
      let (t, d) ← unpack2 r
      let name ← ifV (← anyEq c [st "SEARCH", st "SORT", st "THREAD"]) (return c) (return st "FETCH")
      call "self._untagged_response" [t, d, name]) (refuse c)) (do let t ← reprV c; raise (errX (cs "Unknown IMAP4 UID command: " ++ t)))
/-- The command must be one of Commands, and right in the state of now. The answer has what was kept under SEARCH, SORT or THREAD for these commands, and under FETCH for others. -/
def UidAt (command : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (UpperAt command w s) y fun c s => Got (InTable c w s) y fun o s => OnSome o (fun _ => Im s "state" y fun state => Got (StatesOf c w s) y fun all s => Got (Xs.InAt state all w s) y fun r s => IfV r w s y
    (fun s => Got (Ready c args w s) y fun args s => Got (PlainAt (st "UID") (.by_ "self._atom" c :: raws args) w s) y fun r s => Unpack2 r w s y fun t d s => Got (AnyEq c w · [st "SEARCH", st "SORT", st "THREAD"] s) y fun b s =>
      Got (fun z => IfV b w s z (fun s => z = (.ok c, s)) fun s => z = (.ok (st "FETCH"), s)) y fun name s => y = w.ask "self._untagged_response" [t, d, name] s) fun s => Refuse c w s y)
  (ReprV w y c s fun t s => y = (.error (errX (cs "Unknown IMAP4 UID command: " ++ t)), s))
theorem uid_iff {c args w s y} : UidAt c args w s y ↔ y = uid c args w s := by
  unfold uid; simp only [bind_run]
  refine got_iff (fun _ => upper_iff) fun _ _ => got_iff (fun _ => inTable_iff) fun _ _ => onSome_iff (fun _ => ?_) (by rw [bind_run]; exact reprV_iff _ _ _ _ fun _ _ => Iff.rfl)
  simp only [bind_run]
  refine im_iff fun _ => got_iff (fun _ => statesOf_iff) fun _ _ => got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => refuse_iff
  simp only [bind_run]
  refine got_iff (fun _ => ready_iff) fun _ _ => got_iff (fun _ => plain_iff) fun _ _ => unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  exact got_iff (fun _ => anyEq_iff _ _) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
