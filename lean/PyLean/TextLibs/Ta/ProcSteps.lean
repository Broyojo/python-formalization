import PyLean.TextLibs.Ta.ProcSpec

/-!
The steps of `fromtarfile` and the `_proc_*` methods.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

theorem ite_iff' {p q a b c d : Prop} [Decidable p] [Decidable q] (e : p ↔ q) (h1 : a ↔ c) (h2 : b ↔ d) : (if p then a else b) ↔ if q then c else d := by
  by_cases h : p
  · rw [if_pos h, if_pos (e.1 h)]; exact h1
  · rw [if_neg h, if_neg fun x => h (e.2 x)]; exact h2
section
variable {U F : Type} (W : RW U)
/-- The archive with another offset -/
abbrev at_ (s : Tar × U) (o : Int) : Tar × U := ({ s.1 with offset := o }, s.2)
/-- Is there data behind the header? For a regular file (types 0, byte 0, 7, S) and every type that tarfile does not know. -/
def DataType (ty : B) : Prop := ty ∈ ([[48], [0], [55], [83]] : List B) ∨ ty ∉ ([[48], [0], [49], [50], [53], [54], [55], [51], [52], [76], [75], [83]] : List B)
instance (ty : B) : Decidable (DataType ty) := inferInstanceAs (Decidable (_ ∨ _))
theorem hasData_iff (t : TI F) : hasData t = true ↔ DataType t.type := by
  unfold hasData isreg DataType supported; simp only [Bool.or_eq_true, decide_eq_true_eq]
/-- `_proc_builtin`: the data begin where the file is; the next header is there, or behind the blocks of the data; this is set before the pax_headers of the archive are put into the member; a directory loses each `/` at its end. -/
def BuiltinIs (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Out h W.tell s fun p s => Val h (if DataType t.type then (block t.size).map (p + ·) else .ok p) s fun o s =>
    Val h (applied W s.1.pax { t with offsetData := p }) (at_ s o) fun n s => k (if n.type = [53] then { n with name := bare n.name } else n) s
theorem builtin_iff {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : BuiltinIs W t s k h ↔ Tries (procBuiltin W t s) k h := by
  unfold BuiltinIs procBuiltin; pushO []
  refine tries_congr (fun p u => ?_) fun _ _ => Iff.rfl
  have fin : ∀ s : Tar × U, Val h (applied W s.1.pax { t with offsetData := p }) s (fun n s => k (if n.type = [53] then { n with name := bare n.name } else n) s) ↔ Val h (applied W s.1.pax { t with offsetData := p }) s fun n s => k (if isdir n = true then { n with name := rstrip [47] n.name } else n) s := fun s =>
    val_congr (fun n s => by unfold isdir bare; simp only [decide_eq_true_eq, rstrip_47]) fun _ _ => Iff.rfl
  have hd : hasData { t with offsetData := p } = true ↔ DataType t.type := hasData_iff _
  by_cases c : DataType t.type
  · rw [if_pos c, if_pos (hd.2 c)]
    cases block t.size with
    | error e => exact Iff.rfl
    | ok b => exact fin (at_ (s.1, u) (p + b))
  · rw [if_neg c, if_neg fun x => c (hd.1 x)]; exact fin (at_ (s.1, u) p)

/-- An exception of the header that follows: a HeaderError of any class becomes a SubsequentHeaderError with the same text; any other goes on. -/
def later (h : PyExc → Tar × U → Prop) : PyExc → Tar × U → Prop := fun e s => match e with
  | .named c m => if c ∈ ["HeaderError", "EmptyHeaderError", "TruncatedHeaderError", "EOFHeaderError", "InvalidHeaderError", "SubsequentHeaderError"] then h (.named "SubsequentHeaderError" m) s else h e s
  | e => h e s
theorem next_iff {next : TM U (TI F)} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : Go (later h) next s k ↔ Tries (nextOr next s) k h := by
  unfold nextOr; rw [tries_try]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  unfold later subsequent headerErrs
  cases e with
  | named c m => dsimp only; split <;> simp only [Option.map_some, Option.map_none, tries_raise]
  | _ => exact Iff.rfl
/-- `_proc_gnulong`: the blocks of the name, then the next header, from the place of this one; its name (L) or linkname (K) is the text up to the first byte 0; a directory loses one `/` at its end. -/
def LongIs (next : TM U (TI F)) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Val h (block t.size) s fun size s => Out h (safeRead W.read size) s fun buf s => Go (later h) next s fun n s =>
    let txt := nts (W.txt.codec s.1.encoding s.1.errors) buf
    Val h (if t.type = [76] then txt.map fun x => { n with offset := t.offset, name := x } else if t.type = [75] then txt.map fun x => { n with offset := t.offset, linkname := x } else .ok { n with offset := t.offset }) s fun n s =>
      k (if n.type = [53] ∧ n.name.getLast? = some 47 then { n with name := n.name.dropLast } else n) s
theorem procLong_iff {next : TM U (TI F)} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : LongIs W next t s k h ↔ Tries (procLong W next t s) k h := by
  unfold LongIs procLong; pushO []
  refine val_congr (fun size s => tries_congr (fun buf u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  rw [← next_iff]; refine tries_congr (fun n s => ?_) fun _ _ => Iff.rfl
  have fin : ∀ (n : TI F) (s : Tar × U), k (if n.type = [53] ∧ n.name.getLast? = some 47 then { n with name := n.name.dropLast } else n) s ↔ k (if isdir n = true then { n with name := dropSlash n.name } else n) s := by
    intro n s; unfold isdir dropSlash; simp only [decide_eq_true_eq]
    by_cases a : n.type = [53]
    · by_cases b : n.name.getLast? = some 47
      · rw [if_pos ⟨a, b⟩, if_pos a, if_pos b]
      · rw [if_neg fun x => b x.2, if_pos a, if_neg b]
    · rw [if_neg fun x => a x.1, if_neg a]
  by_cases a : t.type = [76]
  · simp only [a, if_true]; cases nts (W.txt.codec s.1.encoding s.1.errors) buf with
    | error e => exact Iff.rfl
    | ok x => exact fin _ _
  · by_cases b : t.type = [75]
    · simp only [b, if_true, show ¬([75] : B) = [76] by decide, if_false]; cases nts (W.txt.codec s.1.encoding s.1.errors) buf with
      | error e => exact Iff.rfl
      | ok x => exact fin _ _
    · simp only [a, b, if_false]; exact fin _ _

/-! ### Sparse -/

/-- The 21 pairs of a block, up to the first number that is refused -/
def pairsOf (b : B) : Nat → Nat → Py (List (Int × Int))
  | 0, _ => .ok []
  | k + 1, p => match nti (field b p (p + 12)), nti (field b (p + 12) (p + 24)) with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok x, .ok y => (pairsOf b k (p + 24)).map ((x, y) :: ·)
/-- While the flag is set: a block; its 21 pairs without those with a 0 are put at the end; byte 504 is the next flag, which a shorter block does not have: an IndexError. -/
def ExtIs (h : PyExc → Tar × U → Prop) (v : List (Int × Int) × Bool) (s : Tar × U) (k : (List (Int × Int) × Bool) ⊕ List (Int × Int) → Tar × U → Prop) : Prop :=
  if v.2 = false then k (.inr v.1) s else Out h (W.read 512) s fun b s => Val h (pairsOf b 21 0) s fun l s =>
    if b.length ≤ 504 then h (.indexError "index out of range") s else k (.inl (v.1 ++ l.filter fun x => x.1 ≠ 0 ∧ x.2 ≠ 0, decide (b.getD 504 0 ≠ 0))) s
theorem ext_go (b : B) : ∀ n p l, extGo b n p l = (pairsOf b n p).map fun x => l ++ x.filter fun x => x.1 ≠ 0 ∧ x.2 ≠ 0
  | 0, p, l => by simp [extGo, pairsOf, Except.map]
  | n + 1, p, l => by
    unfold extGo pairsOf
    cases e1 : nti (field b p (p + 12)) with
    | error e => show (if _ then _ else _) = _; rw [if_neg (nti_noVal e1)]; rfl
    | ok x => cases e2 : nti (field b (p + 12) (p + 24)) with
      | error e => show (if _ then _ else _) = _; rw [if_neg (nti_noVal e2)]; rfl
      | ok y =>
        show extGo b n (p + 24) (if x ≠ 0 ∧ y ≠ 0 then _ else _) = _; rw [ext_go b n]; dsimp only
        cases pairsOf b n (p + 24) with
        | error e => rfl
        | ok r => simp only [Except.map, List.filter_cons]; by_cases c : x ≠ 0 ∧ y ≠ 0
                  · rw [if_pos c, if_pos (by simpa using c), List.append_assoc]; rfl
                  · rw [if_neg c, if_neg (by simpa using c)]
theorem ext_iff (h : PyExc → Tar × U → Prop) (v : List (Int × Int) × Bool) (s : Tar × U) (k : (List (Int × Int) × Bool) ⊕ List (Int × Int) → Tar × U → Prop) : ExtIs W h v s k ↔ Tries (extPass W v s) k h := by
  unfold ExtIs extPass; obtain ⟨l, _ | _⟩ := v
  · simp only [if_true, Bool.false_eq_true, if_false, tries_pure]
  · simp only [Bool.true_eq_false, if_false, if_true]; pushO []
    refine tries_congr (fun b u => ?_) fun _ _ => Iff.rfl
    rw [ext_go]; cases pairsOf b 21 0 with
    | error e => exact Iff.rfl
    | ok x =>
      show (if _ then _ else _) ↔ Tries ((match b[504]? with | none => _ | some c => _ : TM U _) _) k h
      by_cases c : b.length ≤ 504
      · rw [if_pos c, List.getElem?_eq_none c]; exact (tries_raise ..).symm
      · rw [if_neg c, List.getElem?_eq_getElem (by omega)]; dsimp only; rw [tries_pure, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
/-- `_proc_sparse`: the pairs from the header and the blocks behind it are the map; the data begin where the file is then; the next header is behind the blocks of `size`; size is the original size; _sparse_structs is gone. -/
def SparseIs (fuel : Nat) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop := match t.structs with
  | none => h (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_sparse_structs'") s
  | some (l, flag, orig) => Loop h (ExtIs W h) (fuel + 1) (l, flag) s fun l s => Out h W.tell s fun p s => Val h (block t.size) s fun b s => k { t with structs := none, sparse := some l, offsetData := p, size := orig } (at_ s (p + b))
theorem procSparse_iff {fuel : Nat} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : SparseIs W fuel t s k h ↔ Tries (procSparse W fuel t s) k h := by
  unfold SparseIs procSparse; rcases t.structs with _ | ⟨l, f, o⟩
  · dsimp only; rw [tries_raise]
  · dsimp only; pushO []; exact loop_iff (ext_iff W h) _ _ _ _

/-- 0.0: the numbers of all records GNU.sparse.offset and of all GNU.sparse.numbytes, in order, in pairs up to the end of the shorter list; the first value that is no number in UTF-8 is an InvalidHeaderError. -/
def S00Spec (f : List Raw → TI F → Py (TI F)) : Prop := ∀ (raws : List Raw) (n : TI F),
  let num := fun v : B => match W.txt.dec (cs "utf-8") (cs "strict") v >>= W.txt.int with
    | .ok n => (.ok n : Py Int)
    | .error e => if e.className ∈ ["ValueError", "UnicodeDecodeError", "UnicodeEncodeError"] then .error (.named "InvalidHeaderError" "invalid header") else .error e
  let of := fun k : String => raws.filter fun r => r.2.1 = cs k
  (∀ os ns : List Int, (of "GNU.sparse.offset").map (fun r => num r.2.2) = os.map .ok → (of "GNU.sparse.numbytes").map (fun r => num r.2.2) = ns.map .ok → f raws n = .ok { n with sparse := some (os.zip ns) }) ∧
  ∀ a r b x, raws = a ++ r :: b → r.2.1 = cs "GNU.sparse.offset" ∨ r.2.1 = cs "GNU.sparse.numbytes" → num r.2.2 = .error x → (∀ q ∈ a, q.2.1 = cs "GNU.sparse.offset" ∨ q.2.1 = cs "GNU.sparse.numbytes" → ∃ m, num q.2.2 = .ok m) → f raws n = .error x
theorem s00_go : ∀ (raws : List Raw) (o n os ns : List Int), ((raws.filter fun r => r.2.1 = cs "GNU.sparse.offset").map fun r => int00 W r.2.2) = os.map .ok → ((raws.filter fun r => r.2.1 = cs "GNU.sparse.numbytes").map fun r => int00 W r.2.2) = ns.map .ok →
    sparse00Go W raws o n = .ok ((o ++ os).zip (n ++ ns))
  | [], o, n, os, ns, h1, h2 => by
    cases os with | cons _ _ => cases h1 | nil => ?_
    cases ns with | cons _ _ => cases h2 | nil => simp [sparse00Go]
  | (l, k, v) :: r, o, n, os, ns, h1, h2 => by
    have ne : cs "GNU.sparse.offset" ≠ cs "GNU.sparse.numbytes" := by decide
    unfold sparse00Go
    by_cases a : k = cs "GNU.sparse.offset"
    · rw [List.filter_cons, if_pos (by simpa using a)] at h1; rw [List.filter_cons, if_neg (by simp only [a, decide_eq_true_eq]; exact ne)] at h2
      cases os with
      | nil => cases h1
      | cons x os => simp only [List.map_cons, List.cons.injEq] at h1; rw [if_pos a, h1.1]; exact (s00_go r (o ++ [x]) n os ns h1.2 h2).trans (by rw [List.append_assoc]; rfl)
    · rw [List.filter_cons, if_neg (by simpa using a)] at h1; rw [if_neg a]
      by_cases b : k = cs "GNU.sparse.numbytes"
      · rw [List.filter_cons, if_pos (by simpa using b)] at h2
        cases ns with
        | nil => cases h2
        | cons x ns => simp only [List.map_cons, List.cons.injEq] at h2; rw [if_pos b, h2.1]; exact (s00_go r o (n ++ [x]) os ns h1 h2.2).trans (by rw [List.append_assoc]; rfl)
      · rw [List.filter_cons, if_neg (by simpa using b)] at h2; rw [if_neg b]; exact s00_go r o n os ns h1 h2
theorem s00_err {x : PyExc} {q : Raw} {b : List Raw} (hq : q.2.1 = cs "GNU.sparse.offset" ∨ q.2.1 = cs "GNU.sparse.numbytes") (hx : int00 W q.2.2 = .error x) : ∀ (a : List Raw) (o n : List Int), (∀ q ∈ a, q.2.1 = cs "GNU.sparse.offset" ∨ q.2.1 = cs "GNU.sparse.numbytes" → ∃ m, int00 W q.2.2 = .ok m) → sparse00Go W (a ++ q :: b) o n = .error x
  | [], o, n, _ => by
    obtain ⟨l, k, v⟩ := q; show sparse00Go W ((l, k, v) :: b) o n = _; unfold sparse00Go
    rcases hq with h | h
    · rw [if_pos h]; dsimp only at hx; rw [hx]; rfl
    · rw [if_neg (by dsimp only at h; rw [h]; decide), if_pos h]; dsimp only at hx; rw [hx]; rfl
  | (l, k, v) :: r, o, n, h => by
    have ih := fun o n => s00_err (b := b) hq hx r o n fun q hq => h q (List.mem_cons_of_mem _ hq)
    show sparse00Go W ((l, k, v) :: (r ++ q :: b)) o n = _; unfold sparse00Go
    by_cases a : k = cs "GNU.sparse.offset"
    · obtain ⟨m, e⟩ := h _ List.mem_cons_self (.inl a); dsimp only at e; rw [if_pos a, e]; exact ih _ _
    · rw [if_neg a]; by_cases c : k = cs "GNU.sparse.numbytes"
      · obtain ⟨m, e⟩ := h _ List.mem_cons_self (.inr c); dsimp only at e; rw [if_pos c, e]; exact ih _ _
      · rw [if_neg c]; exact ih _ _
theorem s00_spec : S00Spec (F := F) W (sparse00 W) := by
  intro raws n; dsimp only
  have e : ∀ v : B, (match W.txt.dec (cs "utf-8") (cs "strict") v >>= W.txt.int with
    | .ok n => (.ok n : Py Int)
    | .error e => if e.className ∈ ["ValueError", "UnicodeDecodeError", "UnicodeEncodeError"] then .error (.named "InvalidHeaderError" "invalid header") else .error e) = int00 W v := by
    intro v; unfold int00 isVal; simp only [decide_eq_true_eq]; rfl
  simp only [e]
  refine ⟨fun os ns h1 h2 => ?_, fun a r b x hr hk hx h => ?_⟩
  · unfold sparse00; rw [s00_go W raws [] [] os ns h1 h2]; rfl
  · unfold sparse00; rw [hr, s00_err W hk hx a _ _ h]; rfl
/-- The text between commas -/
def fieldsOf (t : T) : List T := splitAt 44 t
/-- 0.1: the numbers between the commas of GNU.sparse.map, in pairs; a last one without a partner is left out. The first that int refuses is the exception, as it is. -/
def S01Spec (f : List (T × T) → TI F → Py (TI F)) : Prop := ∀ (pax : List (T × T)) (n : TI F), (dget pax (cs "GNU.sparse.map") = none → f pax n = .error (.keyError "'GNU.sparse.map'")) ∧
  ∀ l : List T, l ≠ [] → (∀ x ∈ l, 44 ∉ x) → dget pax (cs "GNU.sparse.map") = some (joined l) →
    (∀ ns : List Int, l.map W.txt.int = ns.map .ok → f pax n = .ok { n with sparse := some (evens ns) }) ∧ ∀ a t b x, l = a ++ t :: b → (∀ q ∈ a, ∃ m, W.txt.int q = .ok m) → W.txt.int t = .error x → f pax n = .error x
where joined : List T → T | [] => [] | [a] => a | a :: r => a ++ 44 :: joined r
theorem split_joined : ∀ l : List T, l ≠ [] → (∀ x ∈ l, 44 ∉ x) → splitAt 44 (S01Spec.joined l) = l
  | [], h, _ => absurd rfl h
  | [a], _, h => by
    have := h a List.mem_cons_self; show splitAt 44 a = [a]; clear h
    induction a with
    | nil => rfl
    | cons c a ih => simp at this; unfold splitAt; rw [if_neg (by omega), ih (by simp) this.2]
  | a :: b :: r, _, h => by
    have ih := split_joined (b :: r) (by simp) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self; show splitAt 44 (a ++ 44 :: S01Spec.joined (b :: r)) = _
    induction a with
    | nil => show splitAt 44 (44 :: _) = _; unfold splitAt; rw [if_pos rfl, ih]
    | cons c a ih2 =>
      simp at this; show splitAt 44 (c :: (a ++ 44 :: S01Spec.joined (b :: r))) = _; unfold splitAt
      rw [if_neg (by omega), ih2 (by simp) (fun x hx => by
        rcases List.mem_cons.1 hx with e | e
        · rw [e]; exact this.2
        · exact h x (List.mem_cons_of_mem _ e)) this.2]
theorem ints_ok (int : T → Py Int) : ∀ (l : List T) (ns : List Int), l.map int = ns.map .ok → intsGo int l = .ok ns
  | [], ns, h => by cases ns with | nil => rfl | cons _ _ => cases h
  | a :: l, ns, h => by
    cases ns with
    | nil => cases h
    | cons n ns => simp only [List.map_cons, List.cons.injEq] at h; unfold intsGo; rw [h.1, ints_ok int l ns h.2]; rfl
theorem ints_err (int : T → Py Int) {t : T} {b : List T} {x : PyExc} (hx : int t = .error x) : ∀ a : List T, (∀ q ∈ a, ∃ m, int q = .ok m) → intsGo int (a ++ t :: b) = .error x
  | [], _ => by show intsGo int (t :: b) = _; unfold intsGo; rw [hx]; rfl
  | c :: a, h => by
    obtain ⟨m, e⟩ := h c List.mem_cons_self
    show intsGo int (c :: (a ++ t :: b)) = _; unfold intsGo; rw [e, ints_err int hx a fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl
theorem s01_spec : S01Spec (F := F) W (sparse01 W) := by
  intro pax n; refine ⟨fun h => by unfold sparse01; rw [h]; rfl, fun l h0 h1 hl => ⟨fun ns h => ?_, fun a t b x h ha hx => ?_⟩⟩
  · unfold sparse01; rw [hl]; dsimp only; rw [split_joined l h0 h1, ints_ok _ _ _ h]; rfl
  · unfold sparse01; rw [hl]; dsimp only; rw [split_joined l h0 h1, h, ints_err _ hx a ha]; rfl
/-- One line: up to the newline, which must be there; the ValueError is that of an unpacking. -/
def LineIs (h : PyExc → Tar × U → Prop) (buf : B) (s : Tar × U) (k : Int → B → Tar × U → Prop) : Prop :=
  if 10 ∉ buf then h (.valueError "not enough values to unpack (expected 2, got 1)") s else Val h (W.intB (buf.takeWhile (· ≠ 10))) s fun n s => k n ((buf.dropWhile (· ≠ 10)).drop 1) s
/-- So many numbers, one in a line; before each, one block more is read if there is no newline in what is left. -/
def LinesIs (h : PyExc → Tar × U → Prop) : Nat → B → List Int → Tar × U → (List Int → Tar × U → Prop) → Prop
  | 0, _, l, s, k => k l s
  | m + 1, buf, l, s, k => (if 10 ∈ buf then fun k => k buf s else fun k => Out h (W.read 512) s fun b s => k (buf ++ b) s : (B → Tar × U → Prop) → Prop) fun buf s => LineIs W h buf s fun n buf s => LinesIs h m buf (l ++ [n]) s k
/-- 1.0: a block; the number in its first line is the number of pairs, whose numbers follow; the data begin where the file is then. -/
def S10Is (n : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Out h (W.read 512) s fun b s => LineIs W h b s fun m buf s => LinesIs W h (m * 2).toNat buf [] s fun l s => Out h W.tell s fun p s => k { n with offsetData := p, sparse := some (evens l) } s
theorem line_iff {h : PyExc → Tar × U → Prop} {buf : B} {s : Tar × U} {β : Type} {g : Int → B → TM U β} {k : β → Tar × U → Prop} : LineIs W h buf s (fun n b s => Tries (g n b s) k h) ↔ Val h (line buf) s fun p s => Val h (W.intB p.1) s fun n s => Tries (g n p.2 s) k h := by
  unfold LineIs line valueErr; by_cases c : 10 ∈ buf
  · rw [if_neg (not_not_intro c), if_pos c]; exact Iff.rfl
  · rw [if_pos c, if_neg c]; exact Iff.rfl
theorem lines_iff {h : PyExc → Tar × U → Prop} : ∀ (m : Nat) (buf : B) (l : List Int) (s : Tar × U) (k : List Int → Tar × U → Prop), LinesIs W h m buf l s k ↔ Tries (tenGo W m buf l s) k h
  | 0, buf, l, s, k => by unfold LinesIs tenGo; rw [tries_pure]
  | m + 1, buf, l, s, k => by
    have ih := lines_iff (h := h) m
    unfold LinesIs tenGo; simp only [ih]
    by_cases c : 10 ∈ buf
    · simp only [c, if_true]; rw [line_iff W (g := fun n b => tenGo W m b (l ++ [n]))]; pushO []
    · simp only [c, if_false]; pushO []; refine tries_congr (fun b u => ?_) fun _ _ => Iff.rfl
      rw [line_iff W (g := fun n b => tenGo W m b (l ++ [n]))]
theorem s10_iff {n : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : S10Is W n s k h ↔ Tries (sparse10 W n s) k h := by
  unfold S10Is sparse10; pushO []; refine tries_congr (fun b u => ?_) fun _ _ => Iff.rfl
  simp only [lines_iff]
  have := line_iff W (h := h) (buf := b) (s := (s.1, u)) (g := fun m buf => (do let l ← tenGo W (m * 2).toNat buf []; let p ← low W.tell; return { n with offsetData := p, sparse := some (evens l) } : TM U (TI F))) (k := k)
  simp only [tries_bind, tries_low, tries_pure] at this; exact this

/-! ### pax -/

/-- A record as text: the key in UTF-8; the value in `enc` for the four names, with the encoding of the archive if that refuses it, else in UTF-8; the error handler of the archive for the second try. -/
def textOf (enc tenc terr : T) (r : Raw) : Py (T × T) := do
  let key ← decodePax W.txt r.2.1 (cs "utf-8") (cs "utf-8") terr
  let val ← (if key ∈ [cs "path", cs "linkpath", cs "uname", cs "gname"] then decodePax W.txt r.2.2 enc tenc terr else decodePax W.txt r.2.2 (cs "utf-8") (cs "utf-8") terr : Py T)
  return (key, val)
/-- `dset` is `d[k] = v`: only this key has another value, and a new key stands at the end. All records are put into the dictionary in order; if one cannot be decoded, those before it stay. -/
def FillSpec (f : T → T → T → List Raw → List (T × T) → Py Unit × List (T × T)) : Prop :=
  (∀ (d : List (T × T)) (k v j : T), dget (dset d k v) j = if j = k then some v else dget d j) ∧ (∀ (d : List (T × T)) (k v : T), (dset d k v).map (·.1) = if HasKey d k then d.map (·.1) else d.map (·.1) ++ [k]) ∧
  ∀ (enc tenc terr : T) (a : List Raw) (kvs d : List (T × T)), a.map (textOf W enc tenc terr) = kvs.map .ok → let all := kvs.foldl (fun d q => dset d q.1 q.2) d
    f enc tenc terr a d = (.ok (), all) ∧ ∀ r b x, textOf W enc tenc terr r = .error x → f enc tenc terr (a ++ r :: b) d = (.error x, all)
theorem any_has (d : List (T × T)) (k : T) : d.any (·.1 = k) = true ↔ HasKey d k := by
  rw [List.any_eq_true]; exact ⟨fun ⟨q, h, e⟩ => ⟨q.2, by have := of_decide_eq_true e; rw [← this]; exact h⟩, fun ⟨v, h⟩ => ⟨_, h, by simp⟩⟩
theorem dget_cons (q : T × T) (d : List (T × T)) (j : T) : dget (q :: d) j = if q.1 = j then some q.2 else dget d j := by
  unfold dget; rw [List.find?_cons]; by_cases c : q.1 = j <;> simp [c]
theorem dget_map (d : List (T × T)) (k v j : T) : dget (d.map fun p => if p.1 = k then (k, v) else p) j = if j = k ∧ HasKey d k then some v else dget d j := by
  induction d with
  | nil => rw [if_neg (by rintro ⟨_, w, h⟩; cases h)]; rfl
  | cons q d ih =>
    rw [List.map_cons, dget_cons, dget_cons, ih]
    have hk : HasKey (q :: d) k ↔ q.1 = k ∨ HasKey d k := ⟨fun ⟨w, h⟩ => (List.mem_cons.1 h).imp (fun e => by rw [← e]) fun h => ⟨w, h⟩, fun h => h.elim (fun e => ⟨q.2, by rw [← e]; exact List.mem_cons_self⟩) fun ⟨w, h⟩ => ⟨w, List.mem_cons_of_mem _ h⟩⟩
    simp only [hk]
    by_cases a : q.1 = k
    · by_cases b : j = k
      · subst b; simp [a]
      · have b' : ¬k = j := fun h => b h.symm
        simp [a, b, b']
    · by_cases b : j = k
      · subst b; simp [a]
      · simp [a, b]
theorem dget_app (d : List (T × T)) (k v j : T) (h : ¬HasKey d k) : dget (d ++ [(k, v)]) j = if j = k then some v else dget d j := by
  induction d with
  | nil => show dget [(k, v)] j = _; rw [dget_cons]; simp [eq_comm]
  | cons q d ih =>
    rw [List.cons_append, dget_cons, dget_cons, ih fun ⟨w, h'⟩ => h ⟨w, List.mem_cons_of_mem _ h'⟩]
    have : q.1 ≠ k := fun e => h ⟨q.2, by rw [← e]; exact List.mem_cons_self⟩
    by_cases a : q.1 = j <;> by_cases b : j = k
    · exact absurd (a.trans b) this
    · simp [a, b]
    · rw [if_neg a, if_pos b, if_pos b]
    · simp [a, b]
theorem fill_ok {enc tenc terr : T} (r : List Raw) : ∀ (a : List Raw) (kvs d : List (T × T)), a.map (textOf W enc tenc terr) = kvs.map .ok → fillGo W enc tenc terr (a ++ r) d = fillGo W enc tenc terr r (kvs.foldl (fun d q => dset d q.1 q.2) d)
  | [], kvs, d, h => by cases kvs with | nil => rfl | cons _ _ => cases h
  | (l, k, v) :: a, kvs, d, h => by
    cases kvs with
    | nil => cases h
    | cons q kvs =>
      simp only [List.map_cons, List.cons.injEq] at h; obtain ⟨h1, h2⟩ := h
      show fillGo W enc tenc terr ((l, k, v) :: (a ++ r)) d = _
      conv => lhs; unfold fillGo
      unfold textOf at h1; dsimp only at h1
      rw [show utf8T = cs "utf-8" from rfl, show nameFields = [cs "path", cs "linkpath", cs "uname", cs "gname"] from rfl]
      cases e1 : decodePax W.txt k (cs "utf-8") (cs "utf-8") terr with
      | error e => rw [e1] at h1; cases h1
      | ok key =>
        rw [e1] at h1; simp only [bind, Except.bind] at h1; dsimp only
        cases e2 : (if key ∈ [cs "path", cs "linkpath", cs "uname", cs "gname"] then decodePax W.txt v enc tenc terr else decodePax W.txt v (cs "utf-8") (cs "utf-8") terr) with
        | error e => rw [e2] at h1; cases h1
        | ok val => rw [e2] at h1; cases h1; exact fill_ok r a kvs _ h2
theorem fill_spec : FillSpec W (fillGo W) := by
  refine ⟨fun d k v j => ?_, fun d k v => ?_, fun enc tenc terr a kvs d h => ⟨?_, fun r b x hx => ?_⟩⟩
  · unfold dset; by_cases c : HasKey d k
    · rw [if_pos ((any_has d k).2 c), dget_map]; simp [c]
    · rw [if_neg fun x => c ((any_has d k).1 x), dget_app _ _ _ _ c]
  · unfold dset; by_cases c : HasKey d k
    · rw [if_pos ((any_has d k).2 c), if_pos c, List.map_map]; apply List.map_congr_left; intro q _; simp only [Function.comp]; split
      · next e => exact e.symm
      · rfl
    · rw [if_neg fun x => c ((any_has d k).1 x), if_neg c, List.map_append]; rfl
  · have := fill_ok W [] a kvs d h; rw [List.append_nil] at this; rw [this]; rfl
  · rw [fill_ok W (r :: b) a kvs d h]; obtain ⟨l, k, v⟩ := r
    conv => lhs; unfold fillGo
    unfold textOf at hx; dsimp only at hx
    rw [show utf8T = cs "utf-8" from rfl, show nameFields = [cs "path", cs "linkpath", cs "uname", cs "gname"] from rfl]
    cases e1 : decodePax W.txt k (cs "utf-8") (cs "utf-8") terr with
    | error e => rw [e1] at hx; cases hx; rfl
    | ok key =>
      rw [e1] at hx; simp only [bind, Except.bind] at hx; dsimp only
      cases e2 : (if key ∈ [cs "path", cs "linkpath", cs "uname", cs "gname"] then decodePax W.txt v enc tenc terr else decodePax W.txt v (cs "utf-8") (cs "utf-8") terr) with
      | error e => rw [e2] at hx; cases hx; rfl
      | ok val => rw [e2] at hx; cases hx
/-- The map of a sparse member, by the keys of the dictionary: 0.1 with GNU.sparse.map, else 0.0 with GNU.sparse.size, else 1.0 with major 1 and minor 0, else none -/
def MapIs (raws : List Raw) (pax : List (T × T)) (n : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  if dget pax (cs "GNU.sparse.map") ≠ none then Val h (sparse01 W pax n) s k else if dget pax (cs "GNU.sparse.size") ≠ none then Val h (sparse00 W raws n) s k
  else if dget pax (cs "GNU.sparse.major") = some (cs "1") ∧ dget pax (cs "GNU.sparse.minor") = some (cs "0") then S10Is W n s k h else k n s
theorem map_iff {raws : List Raw} {pax : List (T × T)} {n : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : MapIs W raws pax n s k h ↔ Tries (mapFor W raws pax n s) k h := by
  have e : ∀ x : Option T, x ≠ none ↔ x.isSome = true := fun x => by cases x <;> simp
  unfold MapIs mapFor; simp only [e]; pushO []; exact ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff (s10_iff W) Iff.rfl))
/-- For the types x and X the records are put into the member; with a key size the next header stands behind the header of the member, and behind the blocks of so many bytes if the member has data (0 for a value that is no number); the member begins where this header began. -/
def TailIs (t : TI F) (pax : List (T × T)) (n : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Val h (applied W pax n) s fun n s => match dget pax (cs "size") with
    | none => k { n with offset := t.offset } s
    | some v => if DataType n.type then
        Val h (match W.txt.int v with | .ok m => .ok m | .error e => if e.className ∈ ["ValueError", "UnicodeDecodeError", "UnicodeEncodeError"] then .ok 0 else .error e : Py Int) s fun size s => Val h (block size) s fun b s => k { n with offset := t.offset } (at_ s (n.offset + 512 + b))
      else k { n with offset := t.offset } (at_ s (n.offset + 512))
theorem tail_iff {t : TI F} {pax : List (T × T)} {n : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : TailIs W t pax n s k h ↔ Tries (paxTail W t pax n s) k h := by
  unfold TailIs paxTail; pushO []
  refine val_congr (fun n s => ?_) fun _ _ => Iff.rfl
  cases dget pax (cs "size") with
  | none => dsimp only; rw [tries_pure]
  | some v =>
    dsimp only; pushO []
    refine ite_iff' (hasData_iff n).symm ?_ Iff.rfl
    simp only [isVal, decide_eq_true_eq]; exact Iff.rfl
/-- `_proc_pax`: the blocks of the header are read and taken apart. The records are put into the pax_headers of the archive (type g) or into a copy; if one cannot be decoded, the archive keeps those before it. Then comes the next header, and its map if it is sparse; for type g the dictionary is that of the archive, also with what the next headers changed. The end is `TailIs` for the types x and X. -/
def PaxIs (next : TM U (TI F)) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Val h (block t.size) s fun size s => Out h (safeRead W.read size) s fun buf s => Val h (recordsOf (buf.length + 1) buf [] none) s fun x s =>
    let r := fillGo W (if x.2 = some true then s.1.encoding else cs "utf-8") s.1.encoding s.1.errors x.1 s.1.pax
    Val h r.1 (if t.type = [103] then { s.1 with pax := r.2 } else s.1, s.2) fun _ s => Go (later h) next s fun n s =>
      let pax := if t.type = [103] then s.1.pax else r.2
      MapIs W x.1 pax n s (fun n s => if t.type = [120] ∨ t.type = [88] then TailIs W t pax n s k h else k n s) h
theorem procPax_iff {next : TM U (TI F)} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : PaxIs W next t s k h ↔ Tries (procPax W next t s) k h := by
  unfold PaxIs procPax; pushO []; simp only [← next_iff, ← map_iff, ← tail_iff]; exact Iff.rfl
/-- `_proc_member`: by the type -/
def MemberIs (fuel : Nat) (next : TM U (TI F)) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  if t.type = cs "L" ∨ t.type = cs "K" then LongIs W next t s k h else if t.type = cs "S" then SparseIs W fuel t s k h else if t.type = cs "x" ∨ t.type = cs "g" ∨ t.type = cs "X" then PaxIs W next t s k h else BuiltinIs W t s k h
theorem member_iff {fuel : Nat} {next : TM U (TI F)} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : MemberIs W fuel next t s k h ↔ Tries (procMember W fuel next t s) k h := by
  unfold MemberIs procMember; simp only [tries_ite]
  exact ite_iff (procLong_iff W) (ite_iff (procSparse_iff W) (ite_iff (procPax_iff W) (builtin_iff W)))
/-- `_fromtarfile`: a block of 512 bytes, `_frombuf`, the place where the block began, `_proc_member`, whose next header is read in the same way, but without the look at old directories -/
def FromIs (fuel f : Nat) (dc : Bool) (s : Tar × U) (k : TI F → Tar × U → Prop) (h : PyExc → Tar × U → Prop) : Prop :=
  Out h (W.read 512) s fun b s => Val h (frombuf' W.txt b s.1.encoding s.1.errors dc) s fun t s => Out h W.tell s fun p s => MemberIs W fuel (fromTar W fuel f false) { t with offset := p - 512 } s k h
theorem from_iff {fuel f : Nat} {dc : Bool} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : FromIs W fuel f dc s k h ↔ Tries (fromTar W fuel (f + 1) dc s) k h := by
  unfold FromIs; conv => rhs; unfold fromTar
  pushO []; simp only [member_iff]
end
end PyLean.TextLibs.Ta
