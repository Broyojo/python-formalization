import PyLean.PyIO.BufChecks
import PyLean.PyIO.BytesDocs

/-!
The reads of a `BufferedReader` (Modules/_io/bufferedio.c:1622-1918) as laws about the stream.

`Quiet` is a reader whose raw stream answers in any way that is honest: fewer bytes than asked,
none at all, `None`, an exception (one with `errno` `EINTR` is tried again), an answer that is no
count, or `closed`. The
raw's position minus the bytes read ahead is where the caller is (`here`); `Sound` says that the
bytes read ahead are the bytes of the stream from there. Each law says which bytes come back,
where the caller is afterwards, and when it may be fewer bytes than asked.
-/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-- A step of the raw's script that does not claim bytes it did not store, for reads of at most `m`
bytes: at most `k` bytes, `None`, an exception, an object that is no int, or an int that is no
possible count (negative, or more than `m`). -/
def Honest (m : Int) : RStep → Prop
  | .short _ | .block | .raise _ _ _ _ | .wrong => True
  | .bad v => v < 0 ∨ m < v

/-- A readable object with a buffer, an open or closed raw stream that does not re-enter it, and
honest answers for reads of at most `m` bytes. -/
structure Quiet (m : Int) (s : BufS) : Prop where
  readable : s.readable = true
  raw : s.rawNull = false
  hooks : s.raw.hooks = []
  buf : s.hasBuf = true
  size : 0 < s.size
  max : s.size ≤ m
  len : (s.buffer.length : Int) = s.size
  mask : s.mask = 0 ∨ (s.mask : Int) + 1 = s.size
  honest : ∀ x ∈ s.raw.rs, Honest m x
  crashed : s.crashed = false

/-- How many bytes are read ahead. -/
def ahead (s : BufS) : Nat := (readahead s).toNat
/-- Where the caller is in the stream. -/
def here (s : BufS) : Nat := s.raw.pos - ahead s

/-- The bytes read ahead are those of the stream just before the raw's position. -/
def Sound (s : BufS) : Prop :=
  s.readEnd = -1 ∨
  (0 ≤ s.pos ∧ s.pos ≤ s.readEnd ∧ s.readEnd ≤ s.size ∧ (s.readEnd - s.pos).toNat ≤ s.raw.pos ∧
    slice s.buffer s.pos.toNat (s.readEnd - s.pos).toNat =
      slice s.raw.data (s.raw.pos - (s.readEnd - s.pos).toNat) (s.readEnd - s.pos).toNat)

/-- Only the raw stream, the buffer and the positions of a read differ. -/
def Frame (s t : BufS) : Prop :=
  t = { s with raw := t.raw, absPos := t.absPos, buffer := t.buffer, pos := t.pos, rawPos := t.rawPos,
               readEnd := t.readEnd }

/-- The raw stream has the same bytes, is as closed as before, and has used a part of its script. -/
structure RawKept (r r' : Raw) : Prop where
  data : r'.data = r.data
  hooks : r'.hooks = []
  closed : r'.closed = r.closed
  cs : r'.cs = r.cs
  rs : ∀ x ∈ r'.rs, x ∈ r.rs
  len : r'.rs.length ≤ r.rs.length

/-- The raw stream `r` can answer with no byte at position `p`: its script has a `None` or an empty
answer, or the stream ends there. -/
def Dry (r : Raw) (p : Nat) : Prop := .block ∈ r.rs ∨ .short 0 ∈ r.rs ∨ r.data.length ≤ p

/-- `e` is an exception of the raw stream's own that is not retried, or the `OSError` for an answer
that is no count. -/
def RawErr (r : Raw) (e : PyExc) : Prop :=
  (r.closed = true ∧ e = rawClosedErr) ∨
  (∃ c m eno mro, RStep.raise c m eno mro ∈ r.rs ∧ trapEintr eno mro = false ∧ e = .named c (errMsg m eno)) ∨
  (e = osError "raw readinto() failed" ∧ (.wrong ∈ r.rs ∨ ∃ v, .bad v ∈ r.rs ∧ ¬ InSsize v)) ∨
  ∃ v len : Int, .bad v ∈ r.rs ∧ InSsize v ∧
    e = osError s!"raw readinto() returned invalid length {v} (should have been between 0 and {len})"

theorem Dry.mono {r r' : Raw} {p : Nat} (k : RawKept r r') (h : Dry r' p) : Dry r p := by
  rcases h with h | h | h
  · exact .inl (k.rs _ h)
  · exact .inr (.inl (k.rs _ h))
  · exact .inr (.inr (k.data ▸ h))

theorem RawErr.mono {r r' : Raw} {e : PyExc} (k : RawKept r r') (h : RawErr r' e) : RawErr r e := by
  rcases h with ⟨h, he⟩ | ⟨c, m, eno, mro, h, h'⟩ | ⟨h, h' | ⟨v, h', h2⟩⟩ | ⟨v, len, h, h'⟩
  · exact .inl ⟨k.closed ▸ h, he⟩
  · exact .inr (.inl ⟨c, m, eno, mro, k.rs _ h, h'⟩)
  · exact .inr (.inr (.inl ⟨h, .inl (k.rs _ h')⟩))
  · exact .inr (.inr (.inl ⟨h, .inr ⟨v, k.rs _ h', h2⟩⟩))
  · exact .inr (.inr (.inr ⟨v, len, k.rs _ h, h'⟩))

theorem RawKept.refl {r : Raw} (h : r.hooks = []) : RawKept r r :=
  ⟨rfl, h, rfl, rfl, fun _ h => h, Nat.le_refl _⟩

theorem RawKept.trans {a b c : Raw} (h : RawKept a b) (g : RawKept b c) : RawKept a c :=
  ⟨g.data.trans h.data, g.hooks, g.closed.trans h.closed, g.cs.trans h.cs,
    fun x hx => h.rs x (g.rs x hx), Nat.le_trans g.len h.len⟩

/-- What a raw read of a quiet reader does, whatever the raw answers. -/
theorem rawRead_quiet (m : Int) (gen : Option Nat) (len : Int) (hm : len ≤ m) (R : CH) : ∀ (fuel : Nat) (s : BufS),
    s.rawNull = false → s.raw.hooks = [] → (∀ x ∈ s.raw.rs, Honest m x) → 0 ≤ len →
    (gen = none ∨ gen = some s.bufGen) → s.raw.rs.length < fuel →
    ∃ r a, RawKept s.raw r ∧
      ((rawRead none gen len fuel R s = ({ s with raw := r, absPos := a }, .ok (-2, [])) ∧
          r.pos = s.raw.pos ∧ .block ∈ s.raw.rs) ∨
       (∃ d, rawRead none gen len fuel R s = ({ s with raw := r, absPos := a }, .ok ((d.length : Int), d)) ∧
          (d.length : Int) ≤ len ∧ d = slice s.raw.data s.raw.pos d.length ∧ r.pos = s.raw.pos + d.length ∧
          (d = [] → len = 0 ∨ Dry s.raw s.raw.pos)) ∨
       (∃ e, rawRead none gen len fuel R s = ({ s with raw := r, absPos := a }, .error e) ∧
          r.pos = s.raw.pos ∧ RawErr s.raw e)) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro s hn hh ho hl hg hf
    have key := onRaw_nohook (.readinto len) (fun r => r.readinto len.toNat) R s hn hh
    have h0 : ¬ len < 0 := by omega
    -- the raw after the call was logged
    let r0 := (s.raw.enter (.readinto len)).1
    have r0d : r0.data = s.raw.data := rfl
    have r0p : r0.pos = s.raw.pos := rfl
    have r0c : r0.closed = s.raw.closed := rfl
    have r0s : r0.rs = s.raw.rs := rfl
    have r0h : r0.hooks = [] := hh
    unfold rawRead
    have hnn : ((none : Option Int) = some 0) = False := by simp
    simp only [hnn, if_false, h0, bind_def, pure_apply, key]
    -- honest answers with `k` bytes at most
    have take : ∀ (t : List RStep) (k : Nat), (∀ x ∈ t, x ∈ s.raw.rs) → t.length ≤ s.raw.rs.length →
        (k = len.toNat ∨ RStep.short k ∈ s.raw.rs) →
        let d := (s.raw.data.drop s.raw.pos).take (min k len.toNat)
        RawKept s.raw { r0 with rs := t, pos := r0.pos + d.length } ∧ (d.length : Int) ≤ len ∧
        d = slice s.raw.data s.raw.pos d.length ∧ (d = [] → len = 0 ∨ Dry s.raw s.raw.pos) := by
      intro t k ht htl hk
      refine ⟨⟨rfl, hh, rfl, rfl, ht, htl⟩, ?_, ?_, ?_⟩
      · simp only [List.length_take]; omega
      · simp only [slice, List.length_take, List.length_drop]
        rw [List.take_eq_take_iff]; simp only [List.length_drop]; omega
      · intro hd
        have := congrArg List.length hd
        simp only [List.length_take, List.length_drop, List.length_nil] at this
        rcases hk with rfl | hk
        · by_cases hz : len = 0
          · exact .inl hz
          · exact .inr (.inr (.inr (by omega)))
        · by_cases hz : len = 0
          · exact .inl hz
          · by_cases hk0 : k = 0
            · subst hk0; exact .inr (.inr (.inl hk))
            · exact .inr (.inr (.inr (by omega)))
    -- the state after bytes were stored
    have store : ∀ (r1 : Raw) (d : List Nat), ∃ a,
        (do
          nullAccess none d.length
          staleStore gen d
          if d.length > 0 then mod fun s => if s.absPos ≠ -1 then { s with absPos := s.absPos + d.length } else s
          pure ((d.length : Int), d) : BM (Int × List Nat)) R { s with raw := r1 } =
          ({ s with raw := r1, absPos := a }, .ok ((d.length : Int), d)) := by
      intro r1 d
      have hs : staleStore gen d R { s with raw := r1 } = ({ s with raw := r1 }, .ok ()) := by
        unfold staleStore
        rcases hg with rfl | rfl <;> simp
      simp only [bind_def, nullAccess_none, hs]
      by_cases hd : d.length > 0
      · simp only [hd, if_true, mod, bind_def]
        by_cases ha : s.absPos ≠ -1
        · exact ⟨s.absPos + d.length, by simp [ha, pure_apply]⟩
        · exact ⟨s.absPos, by simp [ha, pure_apply]⟩
      · exact ⟨s.absPos, by simp [hd, pure_apply]⟩
    by_cases hc : s.raw.closed = true
    · have hr : (s.raw.enter (.readinto len)).1.readinto len.toNat = (r0, .exc rawClosedErr none valueErrorMro) := by
        show r0.readinto _ = _
        unfold Raw.readinto; simp [r0c, hc]
      refine ⟨r0, s.absPos, ⟨rfl, hh, rfl, rfl, fun _ h => h, Nat.le_refl _⟩, .inr (.inr ⟨rawClosedErr, ?_, rfl, .inl ⟨hc, rfl⟩⟩)⟩
      simp only [hr]
      rfl
    · have hc' : r0.closed = false := by rw [r0c]; simpa using hc
      rcases hrs : s.raw.rs with _ | ⟨x, t⟩
      · have hr : r0.readinto len.toNat =
            ({ r0 with rs := [], pos := r0.pos + ((s.raw.data.drop s.raw.pos).take (min len.toNat len.toNat)).length },
              .data ((s.raw.data.drop s.raw.pos).take (min len.toNat len.toNat))) := by
          unfold Raw.readinto
          have : r0.rs = [] := r0s.trans hrs
          simp only [hc', this]
          simp [r0d, r0p, ← this]
        obtain ⟨hk, h1, h2, h3⟩ := take [] len.toNat (by simp) (by simp) (.inl rfl)
        obtain ⟨a, ha⟩ := store _ ((s.raw.data.drop s.raw.pos).take (min len.toNat len.toNat))
        refine ⟨_, a, hk, .inr (.inl ⟨_, ?_, h1, h2, rfl, by simpa [hrs] using h3⟩)⟩
        have hr' : (s.raw.enter (.readinto len)).1.readinto len.toNat = _ := hr
        simp only [hr']
        exact ha
      · have hrs0 : r0.rs = x :: t := r0s.trans hrs
        have hsub : ∀ y ∈ t, y ∈ s.raw.rs := fun y hy => by rw [hrs]; exact List.mem_cons_of_mem _ hy
        have htl : t.length ≤ s.raw.rs.length := by rw [hrs]; simp
        have hx : x ∈ s.raw.rs := by rw [hrs]; simp
        rw [← hrs]
        cases x with
        | short k =>
          have hr : r0.readinto len.toNat =
              ({ r0 with rs := t, pos := r0.pos + ((s.raw.data.drop s.raw.pos).take (min k len.toNat)).length },
                .data ((s.raw.data.drop s.raw.pos).take (min k len.toNat))) := by
            unfold Raw.readinto
            simp only [hc', hrs0]
            simp [r0d, r0p]
          obtain ⟨hk, h1, h2, h3⟩ := take t k hsub htl (.inr hx)
          obtain ⟨a, ha⟩ := store _ ((s.raw.data.drop s.raw.pos).take (min k len.toNat))
          refine ⟨_, a, hk, .inr (.inl ⟨_, ?_, h1, h2, rfl, h3⟩)⟩
          have hr' : (s.raw.enter (.readinto len)).1.readinto len.toNat = _ := hr
          simp only [hr']
          exact ha
        | block =>
          have hr : (s.raw.enter (.readinto len)).1.readinto len.toNat = ({ r0 with rs := t }, .none) := by
            show r0.readinto _ = _
            unfold Raw.readinto; simp only [hc', hrs0]; simp
          refine ⟨{ r0 with rs := t }, s.absPos, ⟨rfl, hh, rfl, rfl, hsub, htl⟩, .inl ⟨?_, rfl, hx⟩⟩
          simp only [hr]; rfl
        | bad v =>
          have hr : (s.raw.enter (.readinto len)).1.readinto len.toNat = ({ r0 with rs := t }, .bad v) := by
            show r0.readinto _ = _
            unfold Raw.readinto; simp only [hc', hrs0]; simp
          have hv : v < 0 ∨ v > len := (ho _ hx).imp id (by intro (h : m < v); omega)
          by_cases hi : InSsize v
          · refine ⟨{ r0 with rs := t }, s.absPos, ⟨rfl, hh, rfl, rfl, hsub, htl⟩,
              .inr (.inr ⟨_, ?_, rfl, .inr (.inr (.inr ⟨v, len, hx, hi, rfl⟩))⟩)⟩
            simp only [hr, hi, hv, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]; rfl
          · refine ⟨{ r0 with rs := t }, s.absPos, ⟨rfl, hh, rfl, rfl, hsub, htl⟩,
              .inr (.inr ⟨_, ?_, rfl, .inr (.inr (.inl ⟨rfl, .inr ⟨v, hx, hi⟩⟩))⟩)⟩
            simp only [hr, hi, decide_false, Bool.not_false, if_true]; rfl
        | wrong =>
          have hr : (s.raw.enter (.readinto len)).1.readinto len.toNat = ({ r0 with rs := t }, .wrong) := by
            show r0.readinto _ = _
            unfold Raw.readinto; simp only [hc', hrs0]; simp
          refine ⟨{ r0 with rs := t }, s.absPos, ⟨rfl, hh, rfl, rfl, hsub, htl⟩,
            .inr (.inr ⟨_, ?_, rfl, .inr (.inr (.inl ⟨rfl, .inl hx⟩))⟩)⟩
          simp only [hr]; rfl
        | raise c msg eno mro =>
          have hr : (s.raw.enter (.readinto len)).1.readinto len.toNat =
              ({ r0 with rs := t }, .exc (.named c (errMsg msg eno)) eno mro) := by
            show r0.readinto _ = _
            unfold Raw.readinto; simp only [hc', hrs0]; simp
          have hk1 : RawKept s.raw { r0 with rs := t } := ⟨rfl, hh, rfl, rfl, hsub, htl⟩
          by_cases htr : trapEintr eno mro = true
          · obtain ⟨r, a, hk, hh3⟩ := ih { s with raw := { r0 with rs := t } } hn hh
              (fun y hy => ho y (hsub y hy)) hl hg (by have := hf; rw [hrs] at this; simp at this ⊢; omega)
            refine ⟨r, a, hk1.trans hk, ?_⟩
            simp only [hr, htr, if_true]
            rcases hh3 with ⟨h, hp, hb⟩ | ⟨d, h, h1, h2, h3, h4⟩ | ⟨e, h, hp, he⟩
            · exact .inl ⟨h, hp, hsub _ hb⟩
            · exact .inr (.inl ⟨d, h, h1, h2, h3, fun hd => (h4 hd).imp id (Dry.mono hk1)⟩)
            · exact .inr (.inr ⟨e, h, hp, he.mono hk1⟩)
          · refine ⟨{ r0 with rs := t }, s.absPos, hk1, .inr (.inr ⟨_, ?_, rfl, .inr (.inl ⟨c, msg, eno, mro, hx, by simpa using htr, rfl⟩)⟩)⟩
            simp only [hr, htr]; rfl

end BC2

end PyLean.PyIO
