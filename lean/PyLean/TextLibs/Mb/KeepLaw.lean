import PyLean.TextLibs.Mb.KeepFlush

/-! The law of `mbox` and `MMDF`: after any row of `add`, `[]=`, `remove`, `discard` and `flush` the mailbox holds what a plain dict would hold, and so does a mailbox that reads the file again. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

inductive Op | add (m : In) | set (k : Nat) (m : In) | remove (k : Nat) | discard (k : Nat) | flush
/-- What a dict with a next key does; a key that is not there is a KeyError with the text of the module, but for `discard`. -/
def step (c : Fac) (E : Env) : Op → Dict × Nat → Py Unit × Dict × Nat
  | .add m, (l, nx) => (.ok (), l ++ [(nx, (text c E m).getD [])], nx + 1)
  | .set k m, (l, nx) => if (l.find? fun x => x.1 = k).isSome = true then (.ok (), l.map (fun x => if x.1 = k then (k, (text c E m).getD []) else x), nx) else (.error (missing k), l, nx)
  | .remove k, (l, nx) => if (l.find? fun x => x.1 = k).isSome = true then (.ok (), l.filter (fun x => x.1 ≠ k), nx) else (.error (missing k), l, nx)
  | .discard k, (l, nx) => (.ok (), l.filter (fun x => x.1 ≠ k), nx)
  | .flush, d => (.ok (), d)
/-- The call of the mirrored body -/
def call (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) : Op → SM Mem (Nat × T) Unit
  | .add m => do let _ ← sfAdd (memW E X) (hooks c (memW E X) n) m
  | .set k m => sfSet (memW E X) (hooks c (memW E X) n) (.n k) m
  | .remove k => sfRemove (memW E X) (hooks c (memW E X) n).gen (.n k)
  | .discard k => catch_ ((memW E X).isA "KeyError") (sfRemove (memW E X) (hooks c (memW E X) n).gen (.n k)) fun _ => return ()
  | .flush => sfFlush (memW E X) (hooks c (memW E X) n) n
theorem call_add (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) (m : In) : call c E X n (.add m) = (do let _ ← sfAdd (memW E X) (hooks c (memW E X) n) m) := rfl
theorem call_discard (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n k : Nat) : call c E X n (.discard k) = catch_ ((memW E X).isA "KeyError") (sfRemove (memW E X) (hooks c (memW E X) n).gen (.n k)) fun _ => return () := rfl
theorem call_flush (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) : call c E X n .flush = sfFlush (memW E X) (hooks c (memW E X) n) n := rfl
/-- One call after the other, also after an exception: all outcomes, and the state at the end -/
def run {S : Type} (f : Op → S → Py Unit × S) : List Op → S → List (Py Unit) × S
  | [], s => ([], s)
  | o :: r, s => let (a, s) := f o s; let (l, s) := run f r s; (a :: l, s)
/-- The bytes that a call can add to the file -/
def room (c : Fac) (E : Env) : Op → Nat
  | .add m | .set _ m => (pre c E.ls).length + ((text c E m).getD []).length + (post c E.ls).length
  | _ => 0
/-- What is said of the text of a message in a call: it is one that is written, and that the scan finds again -/
def Fit (c : Fac) (E : Env) : Op → Prop
  | .add m | .set _ m => ∃ x, text c E m = some x ∧ Good c E.ls x
  | _ => True
abbrev Call := Fac → Env → BoxW Mem Nat Nat → Nat → Op → SM Mem (Nat × T) Unit
/-- `get_bytes(k, from_=True)` and `keys()` -/
def bytesAt (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n k : Nat) : SM Mem (Nat × T) B := mbBytes (memW E X) (hooks c (memW E X) n).gen (.n k) true
def keysOf (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) : SM Mem (Nat × T) (List Key) := sfKeys (memW E X) (hooks c (memW E X) n).gen
/-- What is behind the first line of a text -/
def behind (x : B) : B := x.drop (W.lineOf x).length
/-- A mailbox shows these messages: `keys()` are its keys in this order, `len` is their number, and `k in mailbox` says whether `k` is one. For each key with the text `x`: `get_bytes(k, from_=True)` is `x` with `\n` for `os.linesep`. If `x` has a line end, `get_bytes(k)` is what is behind the first line, so too; `get_file(k)` is the part of the open file that is just this text as it stands there; `get_string(k)` is `as_string` of what the parser makes of these bytes; and if the first line is "From ", an ASCII text `a` and the line end, `get_message(k)` is the message `m` that `Message.__init__` makes of these bytes, of the class of the mailbox, with "From " and `a` as unixfrom and `a` as its From line. -/
def Shows (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) (s : Sf (Nat × T) × Mem) (l : Dict) : Prop :=
  (keysOf c E X n s).1 = .ok (l.map fun x => .n x.1) ∧ (sfLen (memW E X) (hooks c (memW E X) n).gen s).1 = .ok l.length ∧
  (∀ k : Nat, (sfHas (memW E X) (hooks c (memW E X) n).gen (.n k) s).1 = .ok (l.any fun x => x.1 = k)) ∧
  ∀ x ∈ l, (bytesAt c E X n x.1 s).1 = .ok (unl E.ls x.2) ∧ (10 ∈ x.2 →
    (mbBytes (memW E X) (hooks c (memW E X) n).gen (.n x.1) false s).1 = .ok (unl E.ls (behind x.2)) ∧
    (∃ f a s' u', mbFile (memW E X) (hooks c (memW E X) n).gen (.n x.1) false s = (.ok ⟨cs "_PartialFile", true, some f, some (a : Nat), some (a : Nat), some ((a + (behind x.2).length : Nat) : Int)⟩, s', u') ∧ ((u'.files f.1).drop a).take (behind x.2).length = behind x.2) ∧
    (∀ r, (∀ u, X.parse (unl E.ls (behind x.2)) u = (.ok r, u)) → (mbString (memW E X) (hooks c (memW E X) n).gen (.n x.1) false s).1 = .ok (E.str r false)) ∧
    ∀ (D C R : Type) (V : MsgW Mem D C R) (m : Msg D R) (a : T), (∀ u, make V .mbox (.bytes (unl E.ls (behind x.2))) u = (.ok m, u)) → W.lineOf x.2 = cs "From " ++ a ++ E.ls → a.all (· < 128) = true → 10 ∉ a → 13 ∉ a →
      (mbMessage (memW E X) V (hooks c (memW E X) n).gen (.n x.1) s).1 = .ok (some c, { m with base := { m.base with unixfrom := some (cs "From " ++ a) }, from_ := a }))
/-- The file `p` is a row of messages `l0` that the scan finds. A mailbox is made for it, and any calls follow whose messages the scan finds too. Then each call ends as that of a dict; the mailbox shows what the dict holds; `flush` ends well; and a new mailbox for `p` shows the same texts in the same order, numbered from 0. `n` is the bound of the loops, more than all bytes together. -/
def KeepLaw (f : Call) : Prop := ∀ (c : Fac) (E : Env) (X : BoxW Mem Nat Nat) (p : T) (i n : Nat) (u : Mem) (l0 : List B) (ops : List Op),
  Sep E.ls → Zf.encUtf8 E.now = .ok E.now → u.dir p = some i → i < u.next → u.dir (tmpName E p) = none →
  u.files i = glue (pre c E.ls) (post c E.ls) l0 → (∀ x ∈ l0, Good c E.ls x) → (∀ o ∈ ops, Fit c E o) → (u.files i).length + (ops.map (room c E)).sum + 1 < n →
  let D := run (step c E) ops (number 0 l0, l0.length)
  ∃ s v, facInit (memW E X) c p none false u = (.ok s, v) ∧
    let R := run (f c E X n) ops (s, v)
    R.1 = D.1 ∧ Shows c E X n R.2 D.2.1 ∧
    ∃ s2 v2, f c E X n .flush R.2 = (.ok (), s2, v2) ∧
    ∃ s3 v3, facInit (memW E X) c p none false v2 = (.ok s3, v3) ∧ Shows c E X n (s3, v3) (number 0 (D.2.1.map (·.2)))

section
variable {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T} {c : Fac} {n : Nat} {s : Sf (Nat × T)} {u : Mem}
/-- A mailbox that has not read its file yet -/
structure Fresh (c : Fac) (E : Env) (p : T) (i : Nat) (s : Sf (Nat × T)) (u : Mem) (l0 : List B) : Prop where
  file : s.file = (i, p)
  path : s.path = p
  dir : u.dir p = some i
  lt : i < u.next
  tmp : u.dir (tmpName E p) = none
  toc : s.toc = none
  free : s.locked = false
  pending : s.pending = false
  sync : s.sync = false
  good : ∀ x ∈ l0, Good c E.ls x
  data : u.files i = glue (pre c E.ls) (post c E.ls) l0
  build : s.build = some c
def size (c : Fac) (E : Env) (l : Dict) : Nat := (glue (pre c E.ls) (post c E.ls) (l.map (·.2))).length
theorem init_run (h1 : u.dir p = some i) : facInit (memW E X) c p none false u = (.ok { path := p, factory := none, file := (i, p), toc := none, next := 0, pending := false, sync := false, locked := false, length := none, build := some c }, { u with pos := upd u.pos i 0 }) := by
  have op : (memW E X).openF p (cs "rb+") u = (.ok (i, p), { u with pos := upd u.pos i 0 }) := by
    simp only [memW, h1]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  have b : boxInit (memW E X).box p none u = (.ok (p, none), u) := rfl
  have si : sfInit (memW E X) p none false u = (.ok { path := p, factory := none, file := (i, p), toc := none, next := 0, pending := false, sync := false, locked := false, length := none }, { u with pos := upd u.pos i 0 }) := by
    unfold sfInit; rw [bind_of b]; dsimp only; rw [bind_of (catch_ok op)]; rfl
  unfold facInit; rw [bind_of si]; rfl
theorem fresh_init (h1 : u.dir p = some i) (h2 : i < u.next) (h3 : u.dir (tmpName E p) = none) {l0 : List B} (h4 : u.files i = glue (pre c E.ls) (post c E.ls) l0) (h5 : ∀ x ∈ l0, Good c E.ls x) :
    ∃ s v, facInit (memW E X) c p none false u = (.ok s, v) ∧ Fresh c E p i s v l0 := ⟨_, _, init_run h1, rfl, rfl, h1, h2, h3, rfl, rfl, rfl, rfl, h5, h4, rfl⟩
/-- The first call reads the file. -/
theorem fresh_gen (hs : Sep E.ls) {l0 : List B} (h : Fresh c E p i s u l0) (hn : size c E (number 0 l0) + 1 < n) :
    ∃ s' u', (hooks c (memW E X) n).gen (s, u) = (.ok (), s', u') ∧ Inv c E p i s' u' (number 0 l0) l0.length := by
  unfold size at hn; rw [number_snd] at hn
  have g := gen_run (E := E) (X := X) (n := n) hs h.file h.data h.good (by rw [h.data]; exact hn)
  refine ⟨_, _, g, h.file, h.path, h.dir, h.lt, h.tmp, ⟨_, rfl, ?_⟩, rfl, by rw [app_file, List.append_nil], h.free, number_up _ _, fun x m => by have := (number_mem m).2.1; omega, fun x m => h.good _ (number_mem m).2.2, fun _ => by rw [app_file, List.append_nil, number_snd]; exact h.data, h.build⟩
  have := places_stand (pre c E.ls) (post c E.ls) (number 0 l0) []
  rw [number_snd] at this
  rw [app_file, List.append_nil, h.data]
  have z := enum_zip l0 (places (pre c E.ls) (post c E.ls) 0 l0) 0 (places_len _ _ _ _).symm
  unfold enumK; rw [z]; exact this
/-- The mailbox holds these messages, whether it has read its file or not. -/
def Holds (c : Fac) (E : Env) (p : T) (s : Sf (Nat × T) × Mem) (d : Dict × Nat) : Prop := ∃ i, Inv c E p i s.1 s.2 d.1 d.2 ∨ ∃ l0, d = (number 0 l0, l0.length) ∧ Fresh c E p i s.1 s.2 l0
theorem wake (hs : Sep E.ls) {d : Dict × Nat} (h : Holds c E p (s, u) d) (hn : size c E d.1 + 1 < n) :
    ∃ i s' u', Inv c E p i s' u' d.1 d.2 ∧ ∀ key, lookup (memW E X) (hooks c (memW E X) n).gen key (s, u) = lookup (memW E X) (hooks c (memW E X) n).gen key (s', u') := by
  obtain ⟨i, h | ⟨l0, rfl, h⟩⟩ := h
  · exact ⟨i, s, u, h, fun _ => rfl⟩
  · obtain ⟨s', u', g, h'⟩ := fresh_gen (X := X) hs h hn
    refine ⟨i, s', u', h', fun key => ?_⟩
    obtain ⟨t, ht, _⟩ := h'.toc
    unfold lookup
    conv => rhs; rw [bind_of (self_run _), ite_run, ite_eq_right (by simp [ht])]
    rw [bind_of (self_run _), ite_run, ite_eq_left h.toc, bind_of g]
theorem bind_same {U α β : Type} {m : M U α} {s s' : U} (h : m s = m s') (f : α → M U β) : (m >>= f) s = (m >>= f) s' := by rw [bind_run, bind_run, h]
theorem stand_new {d a x b : B} {k : Nat} : Stand (d ++ (a ++ x ++ b)) (k, x) (.n k, (((d.length + a.length : Nat) : Int), ((d.length + a.length + x.length : Nat) : Int))) := by
  refine ⟨rfl, _, rfl, by simp; omega, ?_⟩
  rw [show d ++ (a ++ x ++ b) = (d ++ a) ++ (x ++ b) by simp, ← List.length_append, List.drop_left, List.take_left]
theorem glue_app {a b : B} (l r : List B) : glue a b (l ++ r) = glue a b l ++ glue a b r := by simp [glue]
theorem add_run (now : Zf.encUtf8 E.now = .ok E.now) {l : Dict} {nx : Nat} (h : Inv c E p i s u l nx) {m : In} {x : B} (hx : text c E m = some x) (hg : Good c E.ls x) :
    ∃ s' u', sfAdd (memW E X) (hooks c (memW E X) n) m (s, u) = (.ok (nx : Int), s', u') ∧ Inv c E p i s' u' (l ++ [(nx, x)]) (nx + 1) := by
  obtain ⟨t, ht, hst⟩ := h.toc
  have fr : lookK t (.n nx) = none := by
    have := stands_look (k := nx) hst
    have e : (l.find? fun x => x.1 = nx) = none := by rw [List.find?_eq_none]; intro y m; have := h.low y m; simp; omega
    rw [e] at this; exact this
  have run : sfAdd (memW E X) (hooks c (memW E X) n) m (s, u) = (.ok (s.next + 1 - 1), { s with toc := some (putK t (.n s.next) (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat))), next := s.next + 1, sync := true, length := some ((u.files i ++ (pre c E.ls ++ x ++ post c E.ls)).length : Int) }, app u i (pre c E.ls ++ x ++ post c E.ls)) := by
    unfold sfAdd
    rw [bind_of (look_none ht), bind_of (append_run h.file ht now hx), bind_of (toc_run (by exact ht)), bind_of (set_run _ _), bind_of (self_run _)]; rfl
  refine ⟨{ s with toc := some (putK t (.n s.next) (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat))), next := s.next + 1, sync := true, length := some ((u.files i ++ (pre c E.ls ++ x ++ post c E.ls)).length : Int) }, app u i (pre c E.ls ++ x ++ post c E.ls), ?_, h.file, h.path, h.dir, h.lt, h.tmp, ⟨_, rfl, ?_⟩, by show s.next + 1 = _; rw [h.next]; rfl, by rw [app_file], h.free, ?_, ?_, ?_, ?_, h.build⟩
  · rw [run, h.next, Int.add_sub_cancel]
  · rw [app_file, h.next]; unfold putK; rw [fr]; exact stands_snoc stand_new (stands_app hst)
  · rw [List.map_append, List.pairwise_append]; refine ⟨h.up, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; have := h.low y hy; simp at hb; omega
  · intro y hy; rcases List.mem_append.1 hy with hy | hy; have := h.low y hy; omega; simp at hy; subst hy; exact Nat.lt_succ_self _
  · intro y hy; rcases List.mem_append.1 hy with hy | hy; exact h.good y hy; simp at hy; subst hy; exact hg
  · intro q; rw [app_file, h.clean q, List.map_append, glue_app]; simp [glue]
theorem map_keys (l : Dict) (k : Nat) (x : B) : (l.map fun y => if y.1 = k then (k, x) else y).map (·.1) = l.map (·.1) := by
  rw [List.map_map]; apply List.map_congr_left; intro y _; simp only [Function.comp]; split; rename_i e; exact e.symm; rfl
theorem set_step (now : Zf.encUtf8 E.now = .ok E.now) {l : Dict} {nx : Nat} (h : Inv c E p i s u l nx) (k : Nat) {m : In} {x : B} (hx : text c E m = some x) (hg : Good c E.ls x) :
    ∃ s' u', sfSet (memW E X) (hooks c (memW E X) n) (.n k) m (s, u) = ((step c E (.set k m) (l, nx)).1, s', u') ∧ Inv c E p i s' u' (step c E (.set k m) (l, nx)).2.1 (step c E (.set k m) (l, nx)).2.2 := by
  obtain ⟨t, ht, hst⟩ := h.toc
  have lk := look_key (E := E) (X := X) (u := u) (gen := (hooks c (memW E X) n).gen) ht k
  have sl := stands_look (k := k) hst
  unfold sfSet
  cases hf : l.find? fun x => x.1 = k with
  | none => rw [hf] at sl; rw [show lookK t (.n k) = none from sl] at lk; rw [show step c E (.set k m) (l, nx) = (.error (missing k), l, nx) by simp [step, hf]]; exact ⟨s, u, by rw [bind_run, lk], h⟩
  | some y =>
    rw [hf] at sl; obtain ⟨e, h1, _, _⟩ := sl
    rw [h1] at lk
    rw [show step c E (.set k m) (l, nx) = (.ok (), l.map (fun y => if y.1 = k then (k, x) else y), nx) by simp [step, hf, hx]]
    refine ⟨{ s with toc := some (putK t (.n k) (((u.files i).length + (pre c E.ls).length : Nat), ((u.files i).length + (pre c E.ls).length + x.length : Nat))), pending := true, length := some ((u.files i ++ (pre c E.ls ++ x ++ post c E.ls)).length : Int) }, app u i (pre c E.ls ++ x ++ post c E.ls), ?_,
      h.file, h.path, h.dir, h.lt, h.tmp, ⟨_, rfl, ?_⟩, h.next, by rw [app_file], h.free, ?_, ?_, ?_, fun q => absurd q (by simp), h.build⟩
    · rw [bind_of lk, bind_of (append_run h.file ht now hx), bind_of (toc_run (by exact ht))]; rfl
    · rw [app_file]; unfold putK; rw [h1]; exact stands_map stand_new (stands_app hst)
    · show ((l.map _).map _).Pairwise _; rw [map_keys]; exact h.up
    · intro z hz; obtain ⟨y', hy, rfl⟩ := List.mem_map.1 hz; have := h.low y' hy; split; rename_i e; show k < nx; omega; exact this
    · intro z hz; obtain ⟨y', hy, rfl⟩ := List.mem_map.1 hz; split; exact hg; exact h.good _ hy
theorem remove_step {l : Dict} {nx : Nat} (h : Inv c E p i s u l nx) (k : Nat) :
    ∃ s' u', sfRemove (memW E X) (hooks c (memW E X) n).gen (.n k) (s, u) = ((step c E (.remove k) (l, nx)).1, s', u') ∧ Inv c E p i s' u' (step c E (.remove k) (l, nx)).2.1 (step c E (.remove k) (l, nx)).2.2 := by
  obtain ⟨t, ht, hst⟩ := h.toc
  have lk := look_key (E := E) (X := X) (u := u) (gen := (hooks c (memW E X) n).gen) ht k
  have sl := stands_look (k := k) hst
  unfold sfRemove
  cases hf : l.find? fun x => x.1 = k with
  | none => rw [hf] at sl; rw [show lookK t (.n k) = none from sl] at lk; rw [show step c E (.remove k) (l, nx) = (.error (missing k), l, nx) by simp [step, hf]]; exact ⟨s, u, by rw [bind_run, lk], h⟩
  | some y =>
    rw [hf] at sl; obtain ⟨e, h1, _, _⟩ := sl
    rw [h1] at lk
    rw [show step c E (.remove k) (l, nx) = (.ok (), l.filter (fun x => x.1 ≠ k), nx) by simp [step, hf]]
    refine ⟨{ s with toc := some (delK t (.n k)), pending := true }, u, ?_, h.file, h.path, h.dir, h.lt, h.tmp, ⟨_, rfl, stands_del hst⟩, h.next, h.len, h.free, ?_, ?_, ?_, fun q => absurd q (by simp), h.build⟩
    · rw [bind_of lk, bind_of (toc_run ht), h1]; rfl
    · exact h.up.sublist (List.filter_sublist.map _)
    · exact fun y hy => h.low y (List.mem_filter.1 hy).1
    · exact fun y hy => h.good y (List.mem_filter.1 hy).1
theorem filter_none {l : Dict} {k : Nat} (h : l.find? (fun x => x.1 = k) = none) : l.filter (fun x => x.1 ≠ k) = l := by
  rw [List.filter_eq_self]; intro a m; have := List.find?_eq_none.1 h a m; simpa using this
theorem size_map (a b x : B) (k : Nat) : ∀ {l : Dict}, (l.map (·.1)).Pairwise (· < ·) → (glue a b ((l.map fun y => if y.1 = k then (k, x) else y).map (·.2))).length ≤ (glue a b (l.map (·.2))).length + (a.length + x.length + b.length)
  | [], _ => by simp [glue]
  | y :: l, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    have g : ∀ (y : B) l, (glue a b (y :: l)).length = a.length + y.length + b.length + (glue a b l).length := by intro y l; simp [glue]; omega
    rw [List.map_cons, List.map_cons, List.map_cons, g, g]
    by_cases e : y.1 = k
    · have : (l.map fun y => if y.1 = k then (k, x) else y) = l := by
        conv => rhs; rw [← List.map_id l]
        apply List.map_congr_left; intro z m; have := h.1 z.1 (List.mem_map_of_mem m); rw [ite_eq_right (by omega)]; rfl
      rw [this, ite_eq_left e]; dsimp only; omega
    · have := size_map a b x k h.2; rw [ite_eq_right e]; omega
theorem size_filter (a b : B) (f : Nat × B → Bool) : ∀ (l : Dict), (glue a b ((l.filter f).map (·.2))).length ≤ (glue a b (l.map (·.2))).length
  | [] => Nat.le_refl _
  | y :: l => by
    have := size_filter a b f l
    rw [List.filter_cons]; split <;> simp [glue] at this ⊢ <;> omega
/-- One call: it ends as the step of the dict, and the mailbox holds what the dict holds. -/
theorem call_run (hs : Sep E.ls) (now : Zf.encUtf8 E.now = .ok E.now) {d : Dict × Nat} (h : Holds c E p (s, u) d) {o : Op} (ho : Fit c E o) (hn : size c E d.1 + 1 < n) :
    (call c E X n o (s, u)).1 = (step c E o d).1 ∧ Holds c E p (call c E X n o (s, u)).2 (step c E o d).2 ∧ size c E (step c E o d).2.1 ≤ size c E d.1 + room c E o := by
  obtain ⟨i, s', u', g, e⟩ := wake (X := X) hs h hn
  obtain ⟨l, nx⟩ := d
  cases o with
  | add m =>
    obtain ⟨x, hx, hg⟩ := ho
    obtain ⟨s2, u2, h1, h2⟩ := add_run (X := X) (n := n) now g hx hg
    have : call c E X n (.add m) (s, u) = (.ok (), s2, u2) := by
      have : sfAdd (memW E X) (hooks c (memW E X) n) m (s, u) = (.ok (nx : Int), s2, u2) := by rw [← h1]; unfold sfAdd; exact bind_same (e _) _
      rw [call_add, bind_of this]; rfl
    rw [this]; simp only [step, room, hx, Option.getD_some]
    refine ⟨trivial, ⟨i, .inl h2⟩, ?_⟩
    unfold size; rw [List.map_append, glue_app]; simp [glue]; omega
  | set k m =>
    obtain ⟨x, hx, hg⟩ := ho
    obtain ⟨s2, u2, h1, h2⟩ := set_step (X := X) (n := n) now g k hx hg
    have : call c E X n (.set k m) (s, u) = ((step c E (.set k m) (l, nx)).1, s2, u2) := by rw [← h1]; unfold call sfSet; exact bind_same (e _) _
    rw [this]; refine ⟨rfl, ⟨i, .inl h2⟩, ?_⟩
    simp only [step, room, hx, Option.getD_some]; split
    · exact size_map _ _ _ _ g.up
    · dsimp only; omega
  | remove k =>
    obtain ⟨s2, u2, h1, h2⟩ := remove_step (X := X) (n := n) g k
    have : call c E X n (.remove k) (s, u) = ((step c E (.remove k) (l, nx)).1, s2, u2) := by rw [← h1]; unfold call sfRemove; exact bind_same (e _) _
    rw [this]; refine ⟨rfl, ⟨i, .inl h2⟩, ?_⟩
    simp only [step]; split
    · exact Nat.le_add_right_of_le (size_filter _ _ _ _)
    · exact Nat.le_add_right _ _
  | discard k =>
    obtain ⟨s2, u2, h1, h2⟩ := remove_step (X := X) (n := n) g k
    have r : sfRemove (memW E X) (hooks c (memW E X) n).gen (.n k) (s, u) = ((step c E (.remove k) (l, nx)).1, s2, u2) := by rw [← h1]; unfold sfRemove; exact bind_same (e _) _
    have : call c E X n (.discard k) (s, u) = (.ok (), s2, u2) := by
      rw [call_discard]; simp only [step] at r; cases hf : l.find? fun x => x.1 = k with
      | none => rw [hf] at r; unfold catch_ tryX; rw [r]; rfl
      | some y => rw [hf] at r; exact catch_ok r
    rw [this]; refine ⟨rfl, ⟨i, .inl ?_⟩, Nat.le_add_right_of_le (size_filter _ _ _ _)⟩
    simp only [step] at h2 ⊢; cases hf : l.find? fun x => x.1 = k with
    | none => rw [hf] at h2; rw [filter_none hf]; exact h2
    | some y => rw [hf] at h2; exact h2
  | flush =>
    obtain ⟨j, h | ⟨l0, hd, h⟩⟩ := h
    · obtain ⟨i', s2, u2, h1, h2, _⟩ := flush_run (X := X) (n := n) h (by unfold size at hn; dsimp only at hn ⊢; omega)
      have : call c E X n .flush (s, u) = (.ok (), s2, u2) := h1
      rw [this]; exact ⟨rfl, ⟨i', .inl h2⟩, Nat.le_refl _⟩
    · have : call c E X n .flush (s, u) = (.ok (), s, u) := by
        rw [call_flush]; unfold sfFlush; rw [bind_of (self_run _), ite_run, ite_eq_left h.pending, bind_of (self_run _), ite_run, ite_eq_right (show ¬(_ = true) from by have := h.sync; dsimp only at this ⊢; rw [this]; decide)]; rfl
      rw [this]; exact ⟨rfl, ⟨j, .inr ⟨l0, hd, h⟩⟩, Nat.le_refl _⟩
theorem calls_run (hs : Sep E.ls) (now : Zf.encUtf8 E.now = .ok E.now) : ∀ {ops : List Op} {d : Dict × Nat} {x : Sf (Nat × T) × Mem}, Holds c E p x d → (∀ o ∈ ops, Fit c E o) → size c E d.1 + (ops.map (room c E)).sum + 1 < n →
    (run (call c E X n) ops x).1 = (run (step c E) ops d).1 ∧ Holds c E p (run (call c E X n) ops x).2 (run (step c E) ops d).2 ∧ size c E (run (step c E) ops d).2.1 + 1 < n
  | [], d, x, h, _, hn => ⟨rfl, h, by simpa [run] using hn⟩
  | o :: r, d, x, h, ho, hn => by
    rw [List.map_cons, List.sum_cons] at hn
    obtain ⟨h1, h2, h3⟩ := call_run (X := X) (n := n) hs now h (ho o List.mem_cons_self) (by omega)
    obtain ⟨g1, g2, g3⟩ := calls_run hs now (ops := r) h2 (fun o m => ho o (List.mem_cons_of_mem _ m)) (by omega)
    exact ⟨by simp only [run]; rw [h1, g1], g2, g3⟩
theorem lineOf_app : ∀ {x : B} (y : B), 10 ∈ x → W.lineOf (x ++ y) = W.lineOf x
  | [], _, h => absurd h (by simp)
  | a :: x, y, h => by
    rw [List.cons_append]; unfold W.lineOf; split
    · rfl
    · rename_i hc; rw [lineOf_app y (by simpa [Ne.symm hc] using h)]
theorem lineOf_split : ∀ (x : B), W.lineOf x ++ behind x = x
  | [] => rfl
  | a :: x => by
    have := lineOf_split x; unfold behind at this ⊢; unfold W.lineOf; split
    · rename_i hc; subst hc; rfl
    · rw [List.length_cons, List.drop_succ_cons, List.cons_append, this]
/-- The line end of the "From " line goes. -/
theorem repl_line {ls : B} (hs : Sep ls) : ∀ {a : B} {n : Nat}, 10 ∉ a → 13 ∉ a → a.length < n → replB ls [] n (a ++ ls) = a
  | _, 0, _, _, h => absurd h (by omega)
  | [], n + 1, _, _, _ => by rcases hs with e | e <;> subst e <;> cases n <;> simp [replB]
  | c :: a, n + 1, h, g, hn => by
    simp only [List.mem_cons, not_or] at h g
    have := repl_line hs (a := a) (n := n) h.2 g.2 (by simp at hn; omega)
    rw [List.cons_append, replB]
    · rw [ite_eq_right, this]
      rcases hs with e | e <;> subst e <;> simp [List.isPrefixOf, h.1, g.1]
theorem de_ascii {b : B} (h : b.all (· < 128) = true) : deAscii b = .ok b := by
  unfold deAscii; rw [List.findIdx?_eq_none_iff.2 (by intro x m; have := List.all_eq_true.1 h x m; simpa using this)]
theorem shows_run (hs : Sep E.ls) {d : Dict × Nat} {x : Sf (Nat × T) × Mem} (h : Holds c E p x d) (hn : size c E d.1 + 1 < n) : Shows c E X n x d.1 := by
  obtain ⟨s, u⟩ := x
  obtain ⟨i, s', u', g, e⟩ := wake (X := X) hs h hn
  obtain ⟨t, ht, hst⟩ := g.toc
  have kk := stands_keys hst
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold keysOf sfKeys
    rw [bind_same (e _), bind_of (look_none ht), bind_of (toc_run ht), ret_run, kk]
  · unfold sfLen
    rw [bind_same (e _), bind_of (look_none ht), bind_of (toc_run ht), ret_run]
    have := congrArg List.length kk; simp at this; rw [this]
  · intro k; unfold sfHas
    rw [bind_same (e _), bind_of (look_none ht), bind_of (toc_run ht)]
    show Except.ok (lookK t (.n k)).isSome = _
    have := stands_look (k := k) hst
    cases hf : d.1.find? fun x => x.1 = k with
    | none => rw [hf] at this; rw [show lookK t (.n k) = none from this]; have := List.find?_eq_none.1 hf; simp at this; simp; exact fun a b m q => this a b m q
    | some y =>
      rw [hf] at this; obtain ⟨en, h1, _, h2⟩ := this; rw [h1]
      have m := List.mem_of_find?_eq_some hf
      rw [show (d.1.any fun x => x.1 = k) = true from List.any_eq_true.2 ⟨y, m, by simpa using h2⟩]; rfl
  · intro x m
    have sl := stands_look (k := x.1) hst; rw [find_self g.up m] at sl
    obtain ⟨en, h1, ⟨_, a, h2, h3, h4⟩, _⟩ := sl
    dsimp only at h2; subst h2
    have lk := look_key (E := E) (X := X) (u := u') (gen := (hooks c (memW E X) n).gen) ht x.1
    rw [h1] at lk
    have sk : (memW E X).seek s'.file (a : Int) none u' = (.ok (), { u' with pos := upd u'.pos i a }) := by rw [g.file]; simp [memW]
    have go : goTo (memW E X) (hooks c (memW E X) n).gen (.n x.1) (s, u) = (.ok (s'.file, ((a + x.2.length : Nat) : Int)), s', { u' with pos := upd u'.pos i a }) := by
      unfold goTo; rw [bind_same (e _), bind_of lk, show pairOf (some ((a : Int), ((a + x.2.length : Nat) : Int))) = .ok ((a : Int), ((a + x.2.length : Nat) : Int)) from rfl, bind_of (lift_run _ _), bind_of (self_run _)]; dsimp only
      rw [bind_of (low_of sk)]; rfl
    have whole : (u'.files i).drop a = x.2 ++ ((u'.files i).drop a).drop x.2.length := by conv => lhs; rw [← List.take_append_drop x.2.length ((u'.files i).drop a), h4]
    -- a read from `q` bytes behind the start
    have rd : ∀ q, q ≤ x.2.length → ∃ w, readTo (memW E X) s'.file ((a + x.2.length : Nat) : Int) { u' with pos := upd u'.pos i (a + q) } = (.ok (x.2.drop q), w) := by
      intro q hq
      unfold readTo; rw [g.file, bind_of (tell_run _)]
      have z : ((a + x.2.length : Nat) : Int) - ((upd u'.pos i (a + q) i : Nat) : Int) = ((x.2.length - q : Nat) : Int) := by simp; omega
      dsimp only; rw [z]; simp only [memW, upd_same]; rw [ite_eq_right (by omega), Int.toNat_natCast]
      have : ((u'.files i).drop (a + q)).take (x.2.length - q) = x.2.drop q := by
        rw [← List.drop_drop, whole, List.drop_append_of_le_length hq, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [this]; exact ⟨_, rfl⟩
    constructor
    · obtain ⟨w, rr⟩ := rd 0 (Nat.zero_le _)
      rw [Nat.add_zero] at rr
      unfold bytesAt mbBytes
      rw [bind_of go]; dsimp only
      rw [ite_run, ite_eq_right (by decide), bind_of (low_of rr)]; rfl
    · intro h10
      have ll : (W.lineOf x.2).length ≤ x.2.length := by have := congrArg List.length (lineOf_split x.2); simp at this; omega
      have bl : (behind x.2).length = x.2.length - (W.lineOf x.2).length := by simp [behind]
      have rl : (memW E X).readline s'.file { u' with pos := upd u'.pos i a } = (.ok (W.lineOf x.2), { u' with pos := upd u'.pos i (a + (W.lineOf x.2).length) }) := by
        rw [g.file]; simp only [memW, upd_same, upd_upd]; rw [whole, lineOf_app _ h10]
      obtain ⟨w, rr⟩ := rd _ ll
      have by0 : mbBytes (memW E X) (hooks c (memW E X) n).gen (.n x.1) false (s, u) = (.ok (unl E.ls (behind x.2)), s', w) := by
        unfold mbBytes
        rw [bind_of go]; dsimp only
        rw [ite_run, ite_eq_left rfl, bind_run, low_of rl]; dsimp only
        rw [bind_of (low_of rr)]; rfl
      refine ⟨by rw [by0], ⟨s'.file, a + (W.lineOf x.2).length, s', { u' with pos := upd u'.pos i (a + (W.lineOf x.2).length) }, ?_, ?_⟩, ?_, ?_⟩
      · unfold mbFile
        rw [bind_of go]; dsimp only
        have tl : (memW E X).tell s'.file { u' with pos := upd u'.pos i (a + (W.lineOf x.2).length) } = (.ok ((a + (W.lineOf x.2).length : Nat) : Int), { u' with pos := upd u'.pos i (a + (W.lineOf x.2).length) }) := by rw [g.file, tell_run]; simp
        rw [ite_run, ite_eq_left rfl, bind_run, low_of rl]; dsimp only
        rw [bind_of (low_of tl), ret_run, bl, show a + (W.lineOf x.2).length + (x.2.length - (W.lineOf x.2).length) = a + x.2.length by omega]
      · rw [g.file]; dsimp only
        rw [← List.drop_drop, whole, List.drop_append_of_le_length ll]; exact List.take_left
      · intro r hr
        unfold mbString; rw [bind_of by0]
        have pr : (memW E X).box.parse (unl E.ls (behind x.2)) w = (.ok r, w) := hr w
        rw [bind_of (low_of pr)]; rfl
      · intro D C R V m a' hm hl ha hc hd
        unfold mbMessage
        rw [bind_of go]; dsimp only
        have rp : replB (memW E X).linesep [] (W.lineOf x.2).length (W.lineOf x.2) = cs "From " ++ a' := by
          rw [hl]; exact repl_line hs (by rw [List.mem_append]; rintro (q | q); exact absurd q (by decide); exact hc q) (by rw [List.mem_append]; rintro (q | q); exact absurd q (by decide); exact hd q) (by have := List.length_pos_iff.2 hs.ne; simp; omega)
        have as : (cs "From " ++ a').all (· < 128) = true := by rw [List.all_append, ha]; rfl
        have mk : make V .mbox (.bytes (unl (memW E X).linesep (x.2.drop (W.lineOf x.2).length))) w = (.ok m, w) := hm w
        rw [bind_of (low_of rl), rp, de_ascii as, bind_of (lift_run _ _), bind_of (low_of rr), bind_of (low_of mk)]
        have sf : (Wv.within { m with base := { m.base with unixfrom := some (cs "From " ++ a') } } (setFrom V ((cs "From " ++ a').drop 5) .none_)) w = (.ok ((), { m with base := { m.base with unixfrom := some (cs "From " ++ a') }, from_ := a' }), w) := rfl
        rw [bind_of (low_of sf), bind_of (self_run _)]; dsimp only
        rw [g.build]; rfl
end
theorem keep_law : KeepLaw call := by
  intro c E X p i n u l0 ops hs now h1 h2 h3 h4 h5 ho hn
  obtain ⟨s, v, a1, a2⟩ := fresh_init (E := E) (X := X) h1 h2 h3 h4 h5
  have sz : size c E (number 0 l0) = (u.files i).length := by unfold size; rw [number_snd, h4]
  obtain ⟨b1, b2, b3⟩ := calls_run (X := X) (n := n) hs now (ops := ops) (d := (number 0 l0, l0.length)) (x := (s, v)) ⟨i, .inr ⟨l0, rfl, a2⟩⟩ ho (by dsimp only; rw [sz]; exact hn)
  refine ⟨s, v, a1, b1, shows_run hs b2 b3, ?_⟩
  obtain ⟨q1, _, _⟩ := call_run (X := X) (n := n) hs now (o := .flush) b2 trivial b3
  -- the file after `flush`
  have fl : ∃ j s2 u2, sfFlush (memW E X) (hooks c (memW E X) n) n (run (call c E X n) ops (s, v)).2 = (.ok (), s2, u2) ∧ u2.dir p = some j ∧ j < u2.next ∧ u2.dir (tmpName E p) = none ∧
      u2.files j = glue (pre c E.ls) (post c E.ls) ((run (step c E) ops (number 0 l0, l0.length)).2.1.map (·.2)) ∧ ∀ x ∈ (run (step c E) ops (number 0 l0, l0.length)).2.1.map (·.2), Good c E.ls x := by
    generalize (run (call c E X n) ops (s, v)).2 = x at *
    generalize (run (step c E) ops (number 0 l0, l0.length)).2 = d at *
    obtain ⟨s1, u1⟩ := x
    obtain ⟨j, h | ⟨l1, rfl, h⟩⟩ := b2
    · obtain ⟨j', s2, u2, g1, g2, g3⟩ := flush_run (X := X) (n := n) h (by unfold size at b3; omega)
      exact ⟨j', s2, u2, g1, g2.dir, g2.lt, g2.tmp, g2.clean g3, fun x m => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact g2.good y hy⟩
    · refine ⟨j, s1, u1, ?_, h.dir, h.lt, h.tmp, by rw [number_snd]; exact h.data, by rw [number_snd]; exact h.good⟩
      unfold sfFlush; rw [bind_of (self_run _), ite_run, ite_eq_left h.pending, bind_of (self_run _), ite_run, ite_eq_right (show ¬(_ = true) from by have := h.sync; dsimp only at this ⊢; rw [this]; decide)]; rfl
  obtain ⟨j, s2, u2, g1, g2, g3, g4, g5, g6⟩ := fl
  obtain ⟨s3, v3, k1, k2⟩ := fresh_init (E := E) (X := X) g2 g3 g4 g5 g6
  exact ⟨s2, u2, g1, s3, v3, k1, shows_run hs (d := (number 0 _, _)) ⟨j, .inr ⟨_, rfl, k2⟩⟩ (by unfold size at b3 ⊢; rw [number_snd]; exact b3)⟩
end PyLean.TextLibs.Mb.Law
