import PyLean.TextLibs.Im.Open

/-! Lib/imaplib.py: the buffered reads of IMAP4 (:361-434) and what it tells and logs (:1518-1552, :2049-2054), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### `a += i`, `a -= i`, `b''.join(l)` and slices -/
/-- The error of `a += i` for an int i -/
def noAug (a : V) : X := if (listOf a).isSome = true then typeX (cs "'int' object is not iterable") else if kindOf a = cs "NoneType" ∨ kindOf a = cs "dict" then typeX (cs "unsupported operand type(s) for +=: '" ++ (kindOf a ++ cs "' and 'int'")) else noAdd a (.int 1)
/-- `a += i` -/
def augM (a : V) (i : Int) : M V := onSome (numOf a) (fun n => return .int (n + i)) (if known a = true then raise (noAug a) else call "+" [a, .int i])
def AugAt (a : V) (i : Int) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf a) (fun n => y = (.ok (.int (n + i)), s)) ((known a = true → y = (.error (noAug a), s)) ∧ (¬known a = true → y = w.ask "+" [a, .int i] s))
theorem aug_iff {a i w s y} : AugAt a i w s y ↔ y = augM a i w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
def noBytes (i : Nat) (c : T) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (((UnicodeObj.CodecsPy.cutUtf8 80 (c.map Char.ofNat)).map Char.toNat) ++ cs " found"))))
/-- The whole name of the type of an object, which the state has -/
def nameOf (v : V) (s : S) : T := match v with | .obj n => (match s.attrs (cs "type of " ++ Bd.num n) with | some (.str t) => t | _ => cs "object") | v => kindOf v
/-- `b''.join(l)`: a member that is no bytes is asked for its buffer; whatever error this gives becomes a TypeError with its place and type (Objects/stringlib/join.h:58-73). -/
def joinB : Nat → List V → T → M V
  | _, [], t => return bytesV t
  | i, v :: l, t => onSome (rawOf v) (fun u => joinB (i + 1) l (t ++ u)) (if known v = true then raise (noBytes i (kindOf v)) else fun w s => match w.ask "__buffer__" [v] s with
    | (.ok b, s) => onSome (rawOf b) (fun u => joinB (i + 1) l (t ++ u)) (raise badShape) w s
    | (.error _, s) => (.error (noBytes i (nameOf v s)), s))
def JoinB (w : World) (y : R V) : Nat → List V → T → S → Prop
  | _, [], t, s => y = (.ok (bytesV t), s)
  | i, v :: l, t, s => OnSome (rawOf v) (fun u => JoinB w y (i + 1) l (t ++ u) s) ((known v = true → y = (.error (noBytes i (kindOf v)), s)) ∧ (¬known v = true →
    (∀ b s', w.ask "__buffer__" [v] s = (.ok b, s') → OnSome (rawOf b) (fun u => JoinB w y (i + 1) l (t ++ u) s') (y = (.error badShape, s'))) ∧ ∀ e s', w.ask "__buffer__" [v] s = (.error e, s') → y = (.error (noBytes i (nameOf v s')), s')))
theorem joinB_iff {w y} : ∀ l i t s, JoinB w y i l t s ↔ y = joinB i l t w s
  | [], _, _, _ => Iff.rfl
  | v :: l, i, t, s => by
    refine onSome_iff (fun u => joinB_iff l _ _ _) ?_
    rw [ite_run]; refine if_iff Iff.rfl ?_
    rcases w.ask "__buffer__" [v] s with ⟨e | b, s'⟩
    · exact ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩
    · exact Iff.trans ⟨fun q => q.1 b s' rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩ (onSome_iff (fun u => joinB_iff l _ _ _) Iff.rfl)
/-- Where a slice of n members is cut by the index i: a negative one counts from the end, and none is outside. -/
def clip (n : Nat) (i : Int) : Nat := if i < 0 then (n + i).toNat else i.toNat
/-- `v[:i]` (front) and `v[i:]` for an int i, which stands in the name of the call for an object as v -/
def cutAtN (front : Bool) (v : V) (n : Int) : M V := if front = true then sliceOf v ("[:" ++ toString n ++ "]") (fun l => l.take (clip l.length n)) else sliceOf v ("[" ++ toString n ++ ":]") fun l => l.drop (clip l.length n)
def CutAtN (front : Bool) (v : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (front = true → SliceOf v ("[:" ++ toString n ++ "]") (fun l => l.take (clip l.length n)) w s y) ∧ (¬front = true → SliceOf v ("[" ++ toString n ++ ":]") (fun l => l.drop (clip l.length n)) w s y)
theorem cutAtN_iff {f v n w s y} : CutAtN f v n w s y ↔ y = cutAtN f v n w s := by unfold cutAtN; rw [ite_run]; exact if_iff sliceOf_iff sliceOf_iff
/-- None as i is no limit; an object as i is asked for its int, when v is no object; an object as v gets the slice with it. -/
def cutM (front : Bool) (v i : V) : M V := onSome (numOf i) (cutAtN front v) (if i = .none then sliceOf v "[:]" (fun l => l) else if known v = true then do onSome (numOf (← call "index" [i])) (cutAtN front v) (raise badShape) else call (if front = true then "[:n]" else "[n:]") [v, i])
def CutM (front : Bool) (v i : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf i) (fun n => CutAtN front v n w s y) ((i = .none → SliceOf v "[:]" (fun l => l) w s y) ∧ (¬i = .none → (known v = true → On (w.ask "index" [i] s) y fun k s => OnSome (numOf k) (fun n => CutAtN front v n w s y) (y = (.error badShape, s))) ∧
  (¬known v = true → y = w.ask (if front = true then "[:n]" else "[n:]") [v, i] s)))
theorem cutM_iff {f v i w s y} : CutM f v i w s y ↔ y = cutM f v i w s := onSome_iff (fun _ => cutAtN_iff) (by rw [ite_run]; exact if_iff sliceOf_iff (by rw [ite_run]; exact if_iff (by rw [bind_run]; exact on_iff fun _ _ => onSome_iff (fun _ => cutAtN_iff) Iff.rfl) Iff.rfl))

/-! ### read (:361-398) and readline (:401-434) -/
def bufA : M (List V) := do onSome (listOf (← im "_readbuf")) (fun l => return l) (raise badShape)
def BufA {β : Type} (s : S) (y : R β) (K : List V → Prop) : Prop := Im s "_readbuf" y fun q => OnSome (listOf q) K (y = (.error badShape, s))
theorem bufA_iff {β : Type} {w s} {y : R β} {K : List V → Prop} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : BufA s y K ↔ y = Then (bufA w s) k := by
  unfold bufA; rw [bind_run, then_then]; exact im_iff fun d => onSome_then h Iff.rfl
/-- The k-th piece of the buffer, or one of at most 131072 bytes from the socket, which is put behind the buffer; none when the connection is lost or gives a false value. -/
def pieceM (k : Nat) : M (Option V) := do
  onSome ((← bufA)[k]?) (fun b => return some b) (do
    onSome (← tryX (do let b ← onSock "recv" [.int 131072]; return some b) ["ConnectionError"] fun _ => return none) (fun b => ifV b (do let l ← bufA; set "self._readbuf" (V.list (l ++ [b])); return some b) (return none)) (return none))
def PieceAt (k : Nat) (w : World) (s : S) (y : R (Option V)) : Prop := BufA s y fun l => OnSome (l[k]?) (fun b => y = (.ok (some b), s)) (Tried (OnSock "recv" [.int 131072] w s) ["ConnectionError"] y (fun _ s => y = (.ok none, s)) fun b s =>
  IfV b w s y (fun s => BufA s y fun l => y = (.ok (some b), s.put [(cs "self._readbuf", V.list (l ++ [b]))])) fun s => y = (.ok none, s))
theorem pieceM_iff {k w s y} : PieceAt k w s y ↔ y = pieceM k w s := by
  unfold pieceM; rw [bind_run]
  refine bufA_iff fun l => onSome_iff (fun _ => Iff.rfl) ?_
  rw [bind_run, try_run]
  refine (tried_iff (g := fun _ s => (.ok none, s)) (k := fun b s => (ifV b (do let l ← bufA; set "self._readbuf" (V.list (l ++ [b])); return some b) (return none) : M (Option V)) w s) (fun _ => onSock_iff) (fun _ _ => Iff.rfl)
    fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact bufA_iff fun _ => Iff.rfl) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  rw [bind_run]
  rcases onSock "recv" [.int 131072] w s with ⟨x | v, s1⟩
  · unfold Else; simp only [then_error]; split <;> rfl
  · rfl
/-- The piece is cut at i: its front is the last part, and the rest takes the place of what was used of the buffer. -/
def cutHere (parts : List V) (buf i : V) : M (List V) := do
  let a ← cutM true buf i
  let r ← cutM false buf i
  let l ← bufA
  set "self._readbuf" (V.list (r :: l.drop (parts.length + 1)))
  return parts ++ [a]
def CutHere (parts : List V) (buf i : V) (w : World) (s : S) (y : R (List V)) : Prop := Got (CutM true buf i w s) y fun a s => Got (CutM false buf i w s) y fun r s => BufA s y fun l =>
  y = (.ok (parts ++ [a]), s.put [(cs "self._readbuf", V.list (r :: l.drop (parts.length + 1)))])
theorem cutHere_iff {p b i w s y} : CutHere p b i w s y ↔ y = cutHere p b i w s := by
  unfold cutHere; simp only [bind_run]; exact got_iff (fun _ => cutM_iff) fun _ _ => got_iff (fun _ => cutM_iff) fun _ _ => bufA_iff fun _ => Iff.rfl
def noSub (a : V) : X := typeX (cs "unsupported operand type(s) for -=: '" ++ (kindOf a ++ cs "' and 'int'"))
/-- `size -= n` for the n that len gave -/
def lessM (a n : V) : M V := if known a = true ∧ known n = true then onSome (numOf a) (fun i => onSome (numOf n) (fun j => return .int (i - j)) (raise badShape)) (raise (noSub a)) else call "-" [a, n]
def LessAt (a n : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known n = true → OnSome (numOf a) (fun i => OnSome (numOf n) (fun j => y = (.ok (.int (i - j)), s)) (y = (.error badShape, s))) (y = (.error (noSub a), s))) ∧ (¬(known a = true ∧ known n = true) → y = w.ask "-" [a, n] s)
theorem less_iff {a n w s y} : LessAt a n w s y ↔ y = lessM a n w s := by unfold lessM; rw [ite_run]; exact if_iff (onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl
def readLoop : Nat → List V → V → M (List V)
  | 0, _, _ => raise fuelX
  | n + 1, parts, size => do
    ifV (← cmpM .gt size (.int 0)) (do
      onSome (← pieceM parts.length) (fun buf => do
        ifV (← cmpM .ge (← lenM buf) size) (cutHere parts buf size) (do readLoop n (parts ++ [buf]) (← lessM size (← lenM buf)))) (return parts)) (return parts)
/-- While the size is above 0: the next piece ends it when it is as long as the size, which is cut there; else it is a part, and the size goes down by its length. No piece ends it too, and the parts stay in the buffer. -/
def ReadLoop (w : World) (y : R (List V)) : Nat → List V → V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, parts, size, s => Got (CmpAt .gt size (.int 0) w s) y fun g s => IfV g w s y (fun s => Got (PieceAt parts.length w s) y fun o s => OnSome o
      (fun buf => Got (LenAt buf w s) y fun k s => Got (CmpAt .ge k size w s) y fun g s => IfV g w s y (fun s => CutHere parts buf size w s y) fun s => Got (LenAt buf w s) y fun k s => Got (LessAt size k w s) y fun z s => ReadLoop w y n (parts ++ [buf]) z s)
      (y = (.ok parts, s))) fun s => y = (.ok parts, s)
theorem readLoop_iff {w y} : ∀ n p z s, ReadLoop w y n p z s ↔ y = readLoop n p z w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, p, z, s => by
    unfold readLoop ReadLoop; rw [bind_run]
    refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
    rw [bind_run]; refine got_iff (fun _ => pieceM_iff) fun _ _ => onSome_iff (fun _ => ?_) Iff.rfl
    simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => cutHere_iff) fun _ => by
      simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => less_iff) fun _ _ => readLoop_iff n _ _ _
theorem readLoop_le : ∀ n p z, Le (readLoop n p z) (readLoop (n + 1) p z)
  | 0, _, _ => le_none _
  | n + 1, p, z => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => readLoop_le n _ _)) (le_refl _)) (le_refl _)
def imapRead (n : Nat) (size : V) : M V := do joinB 0 (← readLoop n [] size) []
def ImapReadAt (n : Nat) (size : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => ReadLoop w z n [] size s) y fun parts s => JoinB w y 0 parts [] s
theorem imapRead_iff {n z w s y} : ImapReadAt n z w s y ↔ y = imapRead n z w s := by unfold imapRead; rw [bind_run]; exact got_iff (fun _ => readLoop_iff _ _ _ _) fun _ _ => joinB_iff _ _ _ _
theorem imapRead_settled (z : V) : Settled fun n => imapRead n z := settled fun n => le_bind (readLoop_le n _ _) fun _ => le_refl _
/-- `v.find(b'\n')` -/
def findLf (v : V) : M V := onSome (rawOf v) (fun t => return .int (if 10 ∈ t then t.findIdx (· = 10) else -1)) (if (textOf v).isSome = true then raise (typeX (cs "find() argument 1 must be str, not bytes")) else method "find" v [bytesV [10]])
def FindLf (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun t => (∀ a b, t = a ++ 10 :: b → 10 ∉ a → y = (.ok (.int a.length), s)) ∧ (10 ∉ t → y = (.ok (.int (-1)), s)))
  (((textOf v).isSome = true → y = (.error (typeX (cs "find() argument 1 must be str, not bytes")), s)) ∧ (¬(textOf v).isSome = true → Method "find" v [bytesV [10]] [] w s y))
theorem idx_at : ∀ (a b : T), 10 ∉ a → (a ++ 10 :: b).findIdx (· = 10) = a.length
  | [], b, _ => by simp [List.findIdx_cons]
  | c :: a, b, h => by
    have h1 : c ≠ 10 := fun e => h (by rw [e]; exact List.mem_cons_self)
    have h2 := idx_at a b fun m => h (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, List.findIdx_cons, h1, decide_false, Bool.false_eq_true, if_false, h2, List.length_cons]
theorem findLf_iff {v w s y} : FindLf v w s y ↔ y = findLf v w s := by
  refine onSome_iff (fun t => ?_) (by rw [ite_run]; exact if_iff Iff.rfl method_iff)
  show _ ↔ y = (.ok (.int (if 10 ∈ t then t.findIdx (· = 10) else -1)), s)
  by_cases h : 10 ∈ t
  · rw [if_pos h]
    obtain ⟨a, b, e, n⟩ := List.append_of_mem h |> fun ⟨a, b, e⟩ => (⟨t.takeWhile (· != 10), (t.dropWhile (· != 10)).drop 1, by
      have q := run_has (· != 10) t
      obtain ⟨u, v, e1, q1, q2⟩ := q
      have k := run_split (· != 10) q1 q2
      cases v with
      | nil => exfalso; rw [e1, List.append_nil] at h; have := q1 _ h; simp at this
      | cons c v => have c10 : c = 10 := by simpa using q2 c rfl
                    subst c10; rw [e1, k.1, k.2]; rfl, fun m => by
      obtain ⟨u, v, e1, q1, q2⟩ := run_has (· != 10) t
      have k := run_split (· != 10) q1 q2
      rw [e1, k.1] at m; have := q1 _ m; simp at this⟩ : ∃ a b, t = a ++ 10 :: b ∧ 10 ∉ a)
    rw [e, idx_at a b n]
    refine ⟨fun q => q.1 a b rfl n, fun q => ⟨fun a' b' e' n' => ?_, fun m => absurd (by simp) m⟩⟩
    rw [q, ← idx_at a b n, e', idx_at a' b' n']
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun a b e _ => absurd (by rw [e]; simp) h, fun _ => q⟩⟩
def lineLoop : Nat → List V → V → M (List V)
  | 0, _, _ => raise fuelX
  | n + 1, parts, length => do
    ifV (← cmpM .lt length (.int 1000000)) (do
      onSome (← pieceM parts.length) (fun buf => do
        let pos ← findLf buf
        ifV (← neC pos (.int (-1))) (do cutHere parts buf (← augM pos 1)) (do lineLoop n (parts ++ [buf]) (← addM length (← lenM buf)))) (return parts)) (return parts)
/-- While the length is below 1000000: the next piece ends it behind its first line feed, when it has one; else it is a part, whose length is added. -/
def LineLoop (w : World) (y : R (List V)) : Nat → List V → V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, parts, length, s => Got (CmpAt .lt length (.int 1000000) w s) y fun g s => IfV g w s y (fun s => Got (PieceAt parts.length w s) y fun o s => OnSome o
      (fun buf => Got (FindLf buf w s) y fun pos s => Got (NeC pos (.int (-1)) w s) y fun g s => IfV g w s y (fun s => Got (AugAt pos 1 w s) y fun i s => CutHere parts buf i w s y) fun s =>
        Got (LenAt buf w s) y fun k s => Got (AddAt length k w s) y fun z s => LineLoop w y n (parts ++ [buf]) z s)
      (y = (.ok parts, s))) fun s => y = (.ok parts, s)
theorem lineLoop_iff {w y} : ∀ n p z s, LineLoop w y n p z s ↔ y = lineLoop n p z w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, p, z, s => by
    unfold lineLoop LineLoop; rw [bind_run]
    refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
    rw [bind_run]; refine got_iff (fun _ => pieceM_iff) fun _ _ => onSome_iff (fun _ => ?_) Iff.rfl
    simp only [bind_run]; exact got_iff (fun _ => findLf_iff) fun _ _ => got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => aug_iff) fun _ _ => cutHere_iff) fun _ => by
      simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => lineLoop_iff n _ _ _
theorem lineLoop_le : ∀ n p z, Le (lineLoop n p z) (lineLoop (n + 1) p z)
  | 0, _, _ => le_none _
  | n + 1, p, z => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => lineLoop_le n _ _)) (le_refl _)) (le_refl _)
def imapReadline (n : Nat) : M V := do
  let line ← joinB 0 (← lineLoop n [] (.int 0)) []
  ifV (← cmpM .gt (← lenM line) (.int 1000000)) (raise (errX (cs "got more than 1000000 bytes"))) (return line)
def ImapReadlineAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := Got (fun z => LineLoop w z n [] (.int 0) s) y fun parts s => Got (fun z => JoinB w z 0 parts [] s) y fun line s => ∀ t, line = bytesV t →
  (1000000 < t.length → y = (.error (errX (cs "got more than 1000000 bytes")), s)) ∧ (¬1000000 < t.length → y = (.ok line, s))
/-- b''.join gives bytes. -/
theorem joinB_bytes {w} : ∀ l i t s v s', joinB i l t w s = (.ok v, s') → ∃ u, v = bytesV u
  | [], _, _, _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | x :: l, i, t, s, v, s', h => by
    unfold joinB at h
    cases e : rawOf x with
    | some u => rw [e] at h; exact joinB_bytes l _ _ _ _ _ h
    | none =>
      rw [e] at h
      by_cases k : known x = true
      · rw [if_pos k] at h; cases h
      · rw [if_neg k] at h; unfold onSome at h; dsimp only at h
        rcases q : w.ask "__buffer__" [x] s with ⟨z | b, s2⟩
        · rw [q] at h; cases h
        · rw [q] at h; dsimp only at h
          cases e2 : rawOf b with
          | some u => rw [e2] at h; exact joinB_bytes l _ _ _ _ _ h
          | none => rw [e2] at h; cases h
theorem imapReadline_iff {n w s y} : ImapReadlineAt n w s y ↔ y = imapReadline n w s := by
  unfold imapReadline; simp only [bind_run]
  refine got_iff (fun _ => lineLoop_iff _ _ _ _) fun p s1 => ?_
  unfold Got; simp only [joinB_iff, forall_eq]
  have g : ∀ r : R V, r = joinB 0 p [] w s1 → ((On r y fun line s => ∀ t, line = bytesV t → (1000000 < t.length → y = (.error (errX (cs "got more than 1000000 bytes")), s)) ∧ (¬1000000 < t.length → y = (.ok line, s))) ↔
      y = Then r fun a s => Then (lenM a w s) fun k s => Then (cmpM .gt k (.int 1000000) w s) fun g s => (ifV g (raise (errX (cs "got more than 1000000 bytes"))) (return a) : M V) w s) := fun r hr => by
    rcases r with ⟨e | v, s2⟩
    · exact ⟨fun q => q.1 e s2 rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => by cases e⟩⟩
    · obtain ⟨t, rfl⟩ := joinB_bytes _ _ _ _ _ _ hr.symm
      have k : lenM (bytesV t) w s2 = (.ok (.int t.length), s2) := by
        have a : seqOf (bytesV t) = some (t.map fun c => V.int (Int.ofNat c)) := rfl
        unfold lenM; rw [a]; show ((Except.ok (V.int (t.map _).length), s2) : R V) = _; rw [List.length_map]
      simp only [Then, k]
      have c : cmpM .gt (.int t.length) (.int 1000000) w s2 = (.ok (.bool (decide (1000000 < t.length))), s2) := by
        have z : decide ((1000000 : Int) < (t.length : Int)) = decide (1000000 < t.length) := decide_eq_decide.2 (by omega)
        rw [← z]; rfl
      rw [c]
      refine Iff.trans ⟨fun q => q.2 _ _ rfl t rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e t' e' => (by cases e; cases e'; exact q)⟩⟩ ?_
      by_cases h : 1000000 < t.length
      · simp only [h, decide_true]; exact ⟨fun q => q.1 trivial, fun q => ⟨fun _ => q, fun e => absurd trivial e⟩⟩
      · simp only [h, decide_false]; exact ⟨fun q => q.2 (fun e => e), fun q => ⟨fun e => e.elim, fun _ => q⟩⟩
  exact g _ rfl
theorem imapReadline_settled : Settled fun n => imapReadline n := settled fun n => le_bind (lineLoop_le n _ _) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
