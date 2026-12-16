import PyLean.UnicodeObj.WriterCoreLemmas

/-!
# What the private `_PyUnicodeWriter` does, Objects/unicode_writer.c, CPython 3.15.2

Each property is stated over any linking `F : Fns` of the bodies, so that a wrong body
(`WriterCoreWrong`) can be put in its place and shown to break it. A writer is driven by a start
(`_PyUnicodeWriter_Init`, `PyUnicodeWriter_Create`, `_PyUnicodeWriter_InitWithBuffer`) and a
script of calls (`CwOp`); `CwOp.ok` is each call's documented precondition (a code point, a
`Py_ssize_t` length, `WriteASCIIString` given ASCII, `WriteLatin1String` given bytes, a substring
in range). Allocation is an arbitrary oracle `A`, so every `MemoryError` path is included.
-/

namespace PyLean.UnicodeObj.WCore

/-- What a run kept: the characters of each call that returned 0. A call that failed wrote nothing. -/
def kept : List CwOp → List (Py Unit) → Str
  | op :: t, r :: rs => (match r with | .ok () => written op | .error _ => []) ++ kept t rs
  | _, _ => []

/-- A writer some start and valid script reach. -/
def Reach (F : Fns) (A : Alloc) (w : CW) : Prop :=
  ∃ st ops w0, st.ok = true ∧ (∀ op ∈ ops, op.ok = true) ∧ F.start A st = .ok w0 ∧
    (F.run A w0 ops).1 = w

/-- What `Finish` must give after a run: the kept text, with the kind `UWriter.finish` gives a
writer of that text and that `maxchar` (so `Finish` does not narrow), and the canonical kind when
the start had no wide buffer and only writes were made. -/
abbrev SimOut (st : Start) (ops : List CwOp) (r : CW × List (Py Unit)) (o : SObj) : Prop :=
  (o.chars, kindOfMax o.maxv) = (⟨kept ops r.2, r.1.maxchar⟩ : UWriter).finish ∧
    (st.narrow = true → ops.all CwOp.isWrite = true →
      kindOfMax o.maxv = kindOfMax (maxCharOf o.chars))

def FinOut (st : Start) (ops : List CwOp) (r : CW × List (Py Unit)) : Py SObj → Prop
  | .error e => e = noMem
  | .ok o => SimOut st ops r o

instance (st : Start) (ops : List CwOp) (r : CW × List (Py Unit)) :
    (f : Py SObj) → Decidable (FinOut st ops r f)
  | .error e => inferInstanceAs (Decidable (e = noMem))
  | .ok o => inferInstanceAs (Decidable (SimOut st ops r o))

/-- **Simulation.** Any start and valid script, then `_PyUnicodeWriter_Finish`: every call returns 0
or raises `MemoryError` with nothing written, and the str is the concatenation of what the calls
that returned 0 wrote, with the kind described. -/
def CoreSim (F : Fns) : Prop :=
  ∀ (A : Alloc) (st : Start) (ops : List CwOp) (w0 : CW), st.ok = true →
    (∀ op ∈ ops, op.ok = true) → F.start A st = .ok w0 →
    (∀ e ∈ (F.run A w0 ops).2, e = .ok () ∨ e = .error noMem) ∧
    FinOut st ops (F.run A w0 ops) (F.finish A (F.run A w0 ops).1).2

/-- The contract of `_PyUnicodeWriter_PrepareInternal(writer, n, maxchar)`. -/
abbrev PrepOut (w : CW) (n m : Nat) (p : CW × Py Unit) : Prop :=
  -- :173-176, `MemoryError`, not `OverflowError`, and the writer untouched
  ((n : Int) > ssizeMax - w.pos → p = (w, .error noMem)) ∧
  (p = (w, .error noMem) ∨
    (p.2 = .ok () ∧ p.1.pos = w.pos ∧ text p.1 = text w ∧ p.1.readonly = false ∧
      -- the size: 25% more if `overallocate` and that fits, at least `min_length`
      p.1.size = (if w.buffer = none ∨ w.size < w.pos + n then
        max w.minLength (if w.overallocate = true ∧ (w.pos + n) + (w.pos + n) / 4 ≤ ssizeMax
          then (w.pos + n) + (w.pos + n) / 4 else w.pos + n)
        else w.size) ∧
      (0 < p.1.size → p.1.maxchar = max w.maxchar (limitOf (max m w.minChar))) ∧
      p.1.kind = kindOf p.1.maxchar ∧ p.1.overallocate = w.overallocate ∧
      p.1.minLength = w.minLength))

def CorePrepare (F : Fns) : Prop :=
  ∀ (A : Alloc) (w : CW) (n m : Nat), Reach F A w → m ≤ maxUnicode →
    PrepOut w n m (F.prepareInternal A w n m)

/-- The limit `_PyUnicodeWriter_PrepareKindInternal` asks for, unicode_writer.c:246-253. -/
def kindLimit : Nat → Nat
  | 1 => 0xff
  | 2 => 0xffff
  | _ => maxUnicode

abbrev PKOut (w : CW) (k : Nat) (p : CW × Py Unit) : Prop :=
  p = (w, .error noMem) ∨
    (p.2 = .ok () ∧ p.1.pos = w.pos ∧ text p.1 = text w ∧ p.1.readonly = false ∧
      (0 < p.1.size → k ≤ p.1.kind ∧ p.1.maxchar = max w.maxchar (kindLimit k)))

/-- `_PyUnicodeWriter_PrepareKindInternal(writer, kind)`: the writer is writable and at least as
wide as `kind`, unless its buffer is the empty singleton (size 0). -/
def CorePrepareKind (F : Fns) : Prop :=
  ∀ (A : Alloc) (w : CW) (k : Nat), Reach F A w → (k = 1 ∨ k = 2 ∨ k = 4) →
    PKOut w k (F.prepareKindInternal A w k)

abbrev InitOut (n m : Nat) (p : CW × Py Unit) : Prop :=
  p.2 = .error noMem ∨
    (p.2 = .ok () ∧ p.1.size = n ∧ p.1.pos = 0 ∧ p.1.maxchar = limitOf m ∧ p.1.readonly = false)

/-- `_PyUnicodeWriter_Init`, unicode_writer.c:90-101: `memset` to 0 then `min_char = 127`. No buffer,
kind 0 (so `_PyUnicodeWriter_PrepareKind` calls the internal function), no overallocation and no
minimum, so the first `Prepare` allocates exactly what it is asked for, and the first `WriteStr`
keeps the str itself, which `Finish` returns. -/
def CoreInit (F : Fns) : Prop :=
  (F.init.buffer = none ∧ F.init.pos = 0 ∧ F.init.size = 0 ∧ F.init.kind = 0 ∧
    F.init.maxchar = 0 ∧ F.init.minLength = 0 ∧ F.init.minChar = 127 ∧
    F.init.overallocate = false ∧ F.init.readonly = false) ∧
  (∀ (A : Alloc) (n m : Nat), 0 < n → m ≤ maxUnicode →
    InitOut n m (F.prepareInternal A F.init n m)) ∧
  (∀ (A : Alloc) (s : Str), s ≠ [] → (∀ c ∈ s, c ≤ maxUnicode) → (s.length : Int) ≤ ssizeMax →
    (F.writeStr A F.init s).2 = .ok () ∧
    (F.finish A (F.writeStr A F.init s).1).2 = .ok ⟨s, strMaxv s, .arg⟩)

/-- `_PyUnicodeWriter_WriteStr` into a writer with no buffer: without `overallocate` it keeps the
str itself, which `Finish` returns (unicode_writer.c:292-299, 599-602); with it, it copies. A writer
sharing a str has kind 0 (`_PyUnicodeWriter_Update`, :75-79), so `_PyUnicodeWriter_PrepareKind`
copies it rather than let the caller write into the shared str. -/
def CoreShare (F : Fns) : Prop :=
  ∀ (A : Alloc) (w : CW) (s : Str), Reach F A w → w.buffer = none → s ≠ [] →
    (∀ c ∈ s, c ≤ maxUnicode) → (s.length : Int) ≤ ssizeMax →
    (w.overallocate = false → (F.writeStr A w s).2 = .ok () ∧
      (F.finish A (F.writeStr A w s).1).2 = .ok ⟨s, strMaxv s, .arg⟩ ∧
      ((prepareKindM F.prepareKindInternal A (F.writeStr A w s).1 1).2 = .ok () →
        (prepareKindM F.prepareKindInternal A (F.writeStr A w s).1 1).1.readonly = false)) ∧
    (w.overallocate = true → (F.writeStr A w s).1.readonly = false)

def CreateOut (n : Int) : Py CW → Prop
  | .error e => e = noMem
  | .ok w => w.overallocate = true ∧ w.pos = 0 ∧ w.size = n ∧ w.readonly = false ∧
      w.minLength = 0 ∧ text w = [] ∧ (0 < n → w.maxchar = 127)

instance (n : Int) : (r : Py CW) → Decidable (CreateOut n r)
  | .error e => inferInstanceAs (Decidable (e = noMem))
  | .ok w => inferInstanceAs (Decidable (w.overallocate = true ∧ w.pos = 0 ∧ w.size = n ∧
      w.readonly = false ∧ w.minLength = 0 ∧ text w = [] ∧ (0 < n → w.maxchar = 127)))

/-- `PyUnicodeWriter_Create(length)`, unicode_writer.c:104-132. -/
def CoreCreate (F : Fns) : Prop :=
  ∀ (A : Alloc) (n : Int),
    (n < 0 → F.create A n = .error (.valueError "length must be positive")) ∧
    (0 ≤ n → A .writer = true → F.create A n = .error noMem) ∧
    (0 ≤ n → CreateOut n (F.create A n))

/-- `_PyUnicodeWriter_InitWithBuffer(writer, buffer)`, unicode_writer.c:146-156: the writer owns the
buffer, writes from its start, may not shrink it, and has `min_char` 0 (no `min_char = 127`). -/
def CoreInitBuffer (F : Fns) : Prop :=
  ∀ (cs : Str) (m : Nat),
    (F.initWithBuffer ⟨cs, m, .fresh⟩).buffer = some ⟨cs, m, .fresh⟩ ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).pos = 0 ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).size = cs.length ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).minLength = cs.length ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).readonly = false ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).kind = kindOf m ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).maxchar = m ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).overallocate = false ∧
    (F.initWithBuffer ⟨cs, m, .fresh⟩).minChar = 0

/-! ## Proofs for the source's bodies -/

theorem run_spec (A : Alloc) : ∀ (ops : List CwOp) (w : CW), Inv w → (∀ op ∈ ops, op.ok = true) →
    Inv (Bodies.real.link.run A w ops).1 ∧
    text (Bodies.real.link.run A w ops).1 = text w ++ kept ops (Bodies.real.link.run A w ops).2 ∧
    (∀ e ∈ (Bodies.real.link.run A w ops).2, e = .ok () ∨ e = .error noMem) ∧
    ((∀ op ∈ ops, op.isWrite = true) → Canon w → Canon (Bodies.real.link.run A w ops).1) := by
  intro ops
  induction ops with
  | nil => intro w hw _; exact ⟨hw, by simp [Fns.run, kept], by simp [Fns.run], fun _ h => h⟩
  | cons op t ih =>
    intro w hw hv
    have ht : ∀ o ∈ t, o.ok = true := fun o h => hv o (List.mem_cons_of_mem _ h)
    have hs := step_ok A hw (hv op List.mem_cons_self)
    simp only [Fns.run]
    generalize Bodies.real.link.step A w op = p at hs ⊢
    obtain ⟨w1, r1⟩ := p
    rcases hs with ⟨h1, hinv, htx, hcan⟩ | ⟨h1, heq⟩
    · simp only at h1 hinv htx hcan; subst h1
      obtain ⟨i1, i2, i3, i4⟩ := ih w1 hinv ht
      refine ⟨i1, ?_, ?_, ?_⟩
      · simp only [kept, List.append_assoc]; rw [i2, htx, List.append_assoc]
      · intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | he
        · left; rfl
        · exact i3 e he
      · intro hw' hc
        exact i4 (fun o h => hw' o (List.mem_cons_of_mem _ h)) (hcan (hw' op List.mem_cons_self) hc)
    · simp only at h1 heq; subst h1; subst heq
      obtain ⟨i1, i2, i3, i4⟩ := ih _ hw ht
      refine ⟨i1, ?_, ?_, ?_⟩
      · simp only [kept, List.nil_append]; exact i2
      · intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | he
        · right; rfl
        · exact i3 e he
      · intro hw' hc; exact i4 (fun o h => hw' o (List.mem_cons_of_mem _ h)) hc

theorem finish_fst (u : UWriter) : u.finish.1 = u.text := by
  unfold UWriter.finish; split <;> (try split) <;> simp_all

theorem finish_kind_canon (t : Str) :
    ((⟨t, limitOf (maxCharOf t)⟩ : UWriter).finish).2 = kindOfMax (maxCharOf t) := by
  unfold UWriter.finish
  match t with
  | [] => rfl
  | [c] => simp only [maxCharOf_single]; split <;> simp [kindOfMax_limitOf]
  | c :: d :: u => simp [kindOfMax_limitOf]

theorem reach_inv {A : Alloc} {w : CW} (h : Reach Bodies.real.link A w) : Inv w := by
  obtain ⟨st, ops, w0, hst, hops, hs, rfl⟩ := h
  exact (run_spec A ops w0 (start_ok A hst hs).1 hops).1

theorem coreSim_proven : CoreSim Bodies.real.link := by
  intro A st ops w0 hst hops hstart
  obtain ⟨hi0, ht0, hc0⟩ := start_ok A hst hstart
  obtain ⟨hi, htx, herr, hcan⟩ := run_spec A ops w0 hi0 hops
  refine ⟨herr, ?_⟩
  obtain ⟨_, hf⟩ := finish_spec A hi
  rcases hf with hf | ⟨o, ho, h1, _, _⟩
  · show FinOut st ops _ (finish A _).2
    rw [hf]; exact rfl
  · show FinOut st ops _ (finish A _).2
    rw [ho]
    refine ⟨by rw [h1, htx, ht0, List.nil_append], fun hn hall => ?_⟩
    have hc := hcan (fun op h => List.all_eq_true.1 hall op h) (hc0 hn)
    have hch : o.chars = text (Bodies.real.link.run A w0 ops).1 := by
      have := congrArg Prod.fst h1; simp only at this; rw [this, finish_fst]
    have hk := congrArg Prod.snd h1
    simp only at hk
    rw [hk, hch]
    rcases hc with hb | hc
    · rw [text_none hb]; rfl
    · rw [hc, finish_kind_canon]

theorem corePrepare_proven : CorePrepare Bodies.real.link := by
  intro A w n m hr hm
  have hw := reach_inv hr
  show PrepOut w n m (prepareInternalB update A w n m)
  refine ⟨fun h => prep_overflow A w h, ?_⟩
  rcases prep_spec A hw (length := n) (by omega) hm with ⟨hok, hp⟩ | he
  · right
    refine ⟨hok, hp.pos, hp.text, hp.ro, by rw [hp.size]; rfl, hp.wide, ?_, hp.over, hp.minLength⟩
    rcases hp.inv.buf with ⟨hb, _⟩ | ⟨b, hb, _, hmx, ⟨hr', _⟩ | ⟨_, hk, _⟩⟩
    · obtain ⟨b, hb', _⟩ := hp.fresh; rw [hb] at hb'; cases hb'
    · rw [hp.ro] at hr'; cases hr'
    · rw [hk, hmx]
  · left; exact he

theorem pk_case (A : Alloc) {w : CW} (hw : Inv w) (k m : Nat) (hm : m ≤ maxUnicode)
    (hlm : limitOf m = m) (h127 : 127 ≤ m) (hk : k ≤ kindOf m) (hkl : kindLimit k = m) :
    PKOut w k (prepareInternalB update A w 0 m) := by
  rcases prep_spec A hw (length := 0) (by omega) hm with ⟨hok, hp⟩ | he
  · right
    refine ⟨hok, hp.pos, hp.text, hp.ro, fun hs => ?_⟩
    have hmx := hp.wide hs
    have hmm : max m w.minChar = m := Nat.max_eq_left (by have := hw.minChar; omega)
    rw [hmm, hlm] at hmx
    have hkd : (prepareInternalB update A w 0 m).1.kind =
        kindOf (prepareInternalB update A w 0 m).1.maxchar := by
      rcases hp.inv.buf with ⟨hb, _⟩ | ⟨b, hb, _, hmx', ⟨hr', _⟩ | ⟨_, hk', _⟩⟩
      · obtain ⟨b, hb', _⟩ := hp.fresh; rw [hb] at hb'; cases hb'
      · rw [hp.ro] at hr'; cases hr'
      · rw [hk', hmx']
    rw [hkd, hmx, hkl]
    exact ⟨Nat.le_trans hk (kindOf_mono (Nat.le_max_right _ _)), rfl⟩
  · left; exact he

theorem corePrepareKind_proven : CorePrepareKind Bodies.real.link := by
  intro A w k hr hk
  have hw := reach_inv hr
  rcases hk with rfl | rfl | rfl
  · exact pk_case A hw 1 0xff (by decide) (by decide) (by decide) (by decide) rfl
  · exact pk_case A hw 2 0xffff (by decide) (by decide) (by decide) (by decide) rfl
  · exact pk_case A hw 4 0x10ffff (by decide) (by decide) (by decide) (by decide) rfl

theorem coreInit_prep : ∀ (A : Alloc) (n m : Nat), 0 < n → m ≤ maxUnicode →
    InitOut n m (Bodies.real.link.prepareInternal A Bodies.real.link.init n m) := by
  intro A n m hn hm
  show InitOut n m (prepareInternalB update A init n m)
  rcases prep_spec A inv_init (length := n) (by omega) hm with ⟨hok, hp⟩ | he
  · right
    have hs' : (prepareInternalB update A init n m).1.size = n := by
      rw [hp.size]; simp [wantSize, init] <;> omega
    refine ⟨hok, hs', hp.pos, ?_, hp.ro⟩
    rw [hp.wide (by omega), limitOf_max_small _ _ (by decide)]
    simp [init]
  · left; rw [he]

theorem put_readonly (w : CW) (s : Str) : (put w s).1.readonly = w.readonly := by
  unfold put; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem coreShare_proven : CoreShare Bodies.real.link := by
  intro A w s hr hb hs hv hl
  have hw := reach_inv hr
  have hz : w.pos = 0 ∧ w.size = 0 ∧ w.maxchar = 0 ∧ w.readonly = false := by
    rcases hw.buf with ⟨_, h1, h2, h3, _, h5⟩ | ⟨b, hb', _⟩
    · exact ⟨h1, h2, h3, h5⟩
    · rw [hb] at hb'; cases hb'
  have hlen : (s.length : Int) ≠ 0 := by have := List.length_pos_iff.2 hs; omega
  have hgt : strMaxv s > w.maxchar := by have := (strMaxv_lim s).ge; omega
  have hsm : strMaxv s ≤ maxUnicode := (strMaxv_lim s).le
  constructor
  · intro hov
    have e : Bodies.real.link.writeStr A w s =
        ({ update { w with readonly := true, buffer := some ⟨s, strMaxv s, .arg⟩ } with
          pos := w.pos + s.length }, .ok ()) := by
      show writeStrB update (prepareInternalB update) A w s = _
      unfold writeStrB
      simp only [hlen, ↓reduceIte, hgt, true_or, hb, Option.isNone_none, hov, Bool.not_false,
        Bool.and_self]
      rfl
    have hst := step_ok A hw (op := .str s)
      (by simp only [CwOp.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          exact ⟨hv, hl⟩)
    have e' : Bodies.real.link.step A w (.str s) = Bodies.real.link.writeStr A w s := rfl
    rw [e', e, update_ro (b := ⟨s, strMaxv s, .arg⟩) rfl rfl] at hst
    rw [e, update_ro (b := ⟨s, strMaxv s, .arg⟩) rfl rfl]
    refine ⟨rfl, ?_, ?_⟩
    · show (finish A _).2 = _
      unfold finish
      simp only [hz.1, Int.zero_add, hlen, ↓reduceIte]
    · rcases hst with ⟨_, hinv, _⟩ | ⟨he, _⟩
      · show (prepareKindM (prepareKindInternalB (prepareInternalB update)) A _ 1).2 = .ok () → _
        unfold prepareKindM
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte]
        show (prepareInternalB update A _ 0 0xff).2 = .ok () →
          (prepareInternalB update A _ 0 0xff).1.readonly = false
        rcases prep_spec A hinv (length := 0) (maxchar := 0xff) (by omega) (by decide) with
          ⟨_, hp⟩ | he2
        · intro _; exact hp.ro
        · rw [he2]; intro h; cases h
      · cases he
  · intro hov
    show (writeStrB update (prepareInternalB update) A w s).1.readonly = false
    unfold writeStrB
    simp only [hlen, ↓reduceIte, hgt, true_or, hb, Option.isNone_none, hov, Bool.not_true,
      Bool.and_false, Bool.false_eq_true]
    rcases prep_spec A hw (length := s.length) (maxchar := strMaxv s) (by omega) hsm with
      ⟨hok, hp⟩ | he
    · generalize prepareInternalB update A w s.length (strMaxv s) = p at hok hp
      obtain ⟨w1, r1⟩ := p
      simp only at hok hp; subst hok
      simp only
      rw [put_readonly]; exact hp.ro
    · rw [he]; exact hz.2.2.2

theorem coreInit_proven : CoreInit Bodies.real.link := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, coreInit_prep, fun A s hs hv hl => ?_⟩
  have h := (coreShare_proven A init s ⟨.init, [], init, rfl, by simp, rfl, rfl⟩ rfl hs hv hl).1 rfl
  exact ⟨h.1, h.2.1⟩

theorem coreCreate_proven : CoreCreate Bodies.real.link := by
  intro A n
  refine ⟨fun h => ?_, fun h hA => ?_, fun h => ?_⟩
  · show createB init (prepareInternalB update) A n = _
    unfold createB; simp [h]
  · show createB init (prepareInternalB update) A n = _
    unfold createB; simp [show ¬ n < 0 by omega, hA]
  · show CreateOut n (createB init (prepareInternalB update) A n)
    unfold createB
    simp only [show ¬ n < 0 by omega, ↓reduceIte]
    by_cases hA : A .writer = true
    · simp only [hA, ↓reduceIte]; exact rfl
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
    unfold prepareM
    by_cases hn0 : n = 0
    · subst hn0
      simp [init, CreateOut, text]
    have hc : ¬ (127 ≤ init.maxchar ∧ n ≤ init.size - init.pos) := by simp [init]
    simp only [hc, hn0, ↓reduceIte]
    rcases prep_spec A inv_init (length := n) (maxchar := 127) (by omega) (by decide) with
      ⟨hok, hp⟩ | he
    · generalize prepareInternalB update A init n 127 = p at hok hp
      obtain ⟨w1, r1⟩ := p
      simp only at hok hp; subst hok
      have hs : w1.size = n := by rw [hp.size]; simp [wantSize, init] <;> omega
      refine ⟨rfl, hp.pos, hs, hp.ro, hp.minLength, ?_, fun hn => ?_⟩
      · rw [text_congr (w' := { w1 with overallocate := true }) (w := w1) rfl rfl, hp.text]; rfl
      · show w1.maxchar = 127
        rw [hp.wide (by rw [hs]; omega), limitOf_max_small _ _ (by decide)]
        simp [init, limitOf_eq]
    · rw [he]; exact rfl

theorem coreInitBuffer_proven : CoreInitBuffer Bodies.real.link := by
  intro cs m
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The properties of the source's bodies, as registry entries name them -/

def RealCoreSim : Prop := CoreSim Bodies.real.link
theorem realCoreSim_proven : RealCoreSim := coreSim_proven

def RealCorePrepare : Prop := CorePrepare Bodies.real.link
theorem realCorePrepare_proven : RealCorePrepare := corePrepare_proven

def RealCorePrepareKind : Prop := CorePrepareKind Bodies.real.link
theorem realCorePrepareKind_proven : RealCorePrepareKind := corePrepareKind_proven

def RealCoreInit : Prop := CoreInit Bodies.real.link
theorem realCoreInit_proven : RealCoreInit := coreInit_proven

def RealCoreShare : Prop := CoreShare Bodies.real.link
theorem realCoreShare_proven : RealCoreShare := coreShare_proven

def RealCoreCreate : Prop := CoreCreate Bodies.real.link
theorem realCoreCreate_proven : RealCoreCreate := coreCreate_proven

def RealCoreInitBuffer : Prop := CoreInitBuffer Bodies.real.link
theorem realCoreInitBuffer_proven : RealCoreInitBuffer := coreInitBuffer_proven

end PyLean.UnicodeObj.WCore
