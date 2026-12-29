import PyLean.Pickle.CW.Object
import PyLean.Pickle.CW.Save

/-!
Modules/_pickle.c, CPython 3.15.2: `Pickler.__init__`, `Pickler.dump` and the functions `pickle.dump` and `pickle.dumps`. The functions that they call are parameters: each has a law of its own, and any function can stand in its place here.
-/

namespace PyLean.Pickle.CW
open PyLean


/-- What `getattr(self, "persistent_id")` gives: the object `n`, which is the method `_pickle.Pickler.persistent_id` bound to a pickler, or something else -/
inductive Got
  | method (boundTo n : Nat)
  | obj (n : Nat)
  deriving DecidableEq, Repr
/-- What `dump` calls: `PyObject_GetAttr(self, name)`, `pickler_get_optional_attr(self, name)` and `save(self, obj, pers_save)`. `self` is the pickler's address. -/
structure Hooks (ω : Type) where
  self : Nat
  getAttr : String → Pub → ω → Except Exc Got × Pub × ω
  optAttr : String → Pub → ω → Except Exc (Option Nat) × Pub × ω
  save : Nat → Bool → Step ω
/-- The end of `dump`, :4908-4920 -/
def finish (w : W) : W := { w with framing := false, persId := none, redOv := none }
/-- `dump`, :4869-4921 -/
def dump {ω} (H : Hooks ω) (obj : Nat) (w : W) (s : ω) : R ω := match H.getAttr "persistent_id" w.pub s with
  | (.error e, p, s) => (.error e, finish { w with pub := p }, s)
  | (.ok g, p, s) =>
    let w := { w with pub := p, persId := match g with | .method b n => if b = H.self then none else some n | .obj n => some n }
    match H.optAttr "reducer_override" w.pub s with
    | (.error e, p, s) => (.error e, finish { w with pub := p }, s)
    | (.ok r, p, s) =>
      let w := { w with pub := p, redOv := r }
      let w := if 2 ≤ w.proto then
          let w := wr [0x80, w.proto.toUInt8] w
          if 4 ≤ w.proto then { w with framing := true } else w
        else w
      match H.save obj false w s with
      | (.error e, w, s) => (.error e, finish w, s)
      | (.ok _, w, s) => (.ok (), finish (commit (wr [0x2e] w)), s)
/-- `Pickler.dump`, :4963-4995; `typeName` is the name of the type of the pickler. None is the answer. -/
def dumpMethod {ω} (dump : Step ω) (call : Call ω) (typeName : String) (w : W) (s : ω) : R ω :=
  if w.write = none then (.error (.py (.named "PicklingError" ("Pickler.__init__() was not called by " ++ typeName ++ ".__init__()"))), w, s)
  else if w.running then (.error (.py (.named "RuntimeError" "Pickler object is already used")), w, s)
  else
    let w := clearBuffer { w with running := true }
    match dump w s with
    | (.error e, w, s) => (.error e, { w with running := false }, s)
    | (.ok _, w, s) => match flush call w s with
      | (.error e, w, s) => (.error e, { w with running := false }, s)
      | (.ok _, w, s) => (.ok (), { w with running := false }, s)
/-- `Pickler_clear`, :5031-5050 -/
def dropAll (w : W) : W := { w with out := none, write := none, persId := none, redOv := none, cb := none, fastMemo := [], pub := { w.pub with idAttr := none, dispatch := none, has := false } }
/-- `Pickler.__init__`, :5129-5181 -/
def init {ω} (proto stream cb : Step ω) (table : Pub → ω → Except Exc (Option Nat) × Pub × ω) (w : W) (s : ω) : R ω :=
  if w.running then (.error (.py (.named "RuntimeError" "Pickler object is already used")), w, s)
  else
    let w := { w with running := true }
    let w := if w.write.isSome then dropAll w else w
    match proto w s with
    | (.error e, w, s) => (.error e, { w with running := false }, s)
    | (.ok _, w, s) => match stream w s with
      | (.error e, w, s) => (.error e, { w with running := false }, s)
      | (.ok _, w, s) => match cb w s with
        | (.error e, w, s) => (.error e, { w with running := false }, s)
        | (.ok _, w, s) =>
          let w := if w.pub.has then w else { w with pub := { w.pub with memo := newTable, has := true } }
          let w := { w with out := some [], pub := { w.pub with fast := 0 }, nest := 0, fastMemo := [] }
          match w.pub.dispatch with
          | some _ => (.ok (), { w with running := false }, s)
          | none => match table w.pub s with
            | (.error e, p, s) => (.error e, { w with pub := { p with dispatch := none }, running := false }, s)
            | (.ok d, p, s) => (.ok (), { w with pub := { p with dispatch := d }, running := false }, s)
/-- `_Pickler_New`, :1142-1180 -/
def newPickler : W := { pub := ⟨newTable, true, 0, 0, none, none⟩, write := none, out := some [], frame := none, framing := false, proto := 0, fix := false, running := false, persId := none, redOv := none, cb := none, nest := 0, fastMemo := [] }
/-- `pickle.dump`, :8056-8088. The pickler is gone at the end, so only the answer (None) and the state stay. -/
def moduleDump {ω} (proto stream cb dump : Step ω) (call : Call ω) (s : ω) : Except Exc Unit × ω := match proto newPickler s with
  | (.error e, _, s) => (.error e, s)
  | (.ok _, w, s) => match stream w s with
    | (.error e, _, s) => (.error e, s)
    | (.ok _, w, s) => match cb w s with
      | (.error e, _, s) => (.error e, s)
      | (.ok _, w, s) => match dump w s with
        | (.error e, _, s) => (.error e, s)
        | (.ok _, w, s) => match flush call w s with
          | (.error e, _, s) => (.error e, s)
          | (.ok _, _, s) => (.ok (), s)
/-- `pickle.dumps`, :8122-8149 -/
def moduleDumps {ω} (proto cb dump : Step ω) (s : ω) : Except Exc Bytes × ω := match proto newPickler s with
  | (.error e, _, s) => (.error e, s)
  | (.ok _, w, s) => match cb w s with
    | (.error e, _, s) => (.error e, s)
    | (.ok _, w, s) => match dump w s with
      | (.error e, _, s) => (.error e, s)
      | (.ok _, w, s) => match (getString w).1 with
        | some b => (.ok b, s)
        | none => (.error stuck, s)

/-! ### The laws -/

abbrev DumpF := ∀ {ω : Type}, Hooks ω → Nat → W → ω → R ω
/-- The two hooks are looked up in this order and under these names, and `persistent_id` of the type itself counts as none if it is bound to this pickler. `save` gets the caller's object, and `pers_save` is 0. The pickler has a memo, that is, its `__init__` has succeeded. The pickle is the header 80 and the protocol from protocol 2 on, what `save` writes, and a full stop, which is in the last frame. At the end framing is off and the hooks are gone, also after an exception. -/
def DumpLaw (f : DumpF) : Prop := ∀ (ω : Type) (H : Hooks ω) o w s, w.pub.has = true → w.framing = false → w.frame = none → w.out = some [] →
  let e' := fun u : W => { u with framing := false, persId := none, redOv := none }
  (∀ e p s', H.getAttr "persistent_id" w.pub s = (.error e, p, s') → f H o w s = (.error e, e' { w with pub := p }, s')) ∧
  ∀ g p s1, H.getAttr "persistent_id" w.pub s = (.ok g, p, s1) →
    (∀ e p' s2, H.optAttr "reducer_override" p s1 = (.error e, p', s2) → f H o w s = (.error e, e' { w with pub := p' }, s2)) ∧
    ∀ r p' s2, H.optAttr "reducer_override" p s1 = (.ok r, p', s2) → ∀ hook, (∀ n, g = .method H.self n → hook = none) → (∀ q n, g = .method q n → q ≠ H.self → hook = some n) → (∀ n, g = .obj n → hook = some n) →
      ∀ start, start = { w with pub := p', persId := hook, redOv := r, out := some (if w.proto < 2 then [] else [0x80, w.proto.toUInt8]), framing := decide (4 ≤ w.proto) } →
        (∀ e u s3, H.save o false start s2 = (.error e, u, s3) → f H o w s = (.error e, e' u, s3)) ∧
        (∀ u s3, H.save o false start s2 = (.ok (), u, s3) →
          (∀ b, Shut u b → f H o w s = (.ok (), e' { u with out := some (b ++ [0x2e]) }, s3)) ∧
          (∀ pre body, Open u pre body → f H o w s = (.ok (), e' { u with out := some (pre ++ framed (body ++ [0x2e])), frame := none }, s3)))
abbrev DumpMethod := ∀ {ω : Type}, Step ω → Call ω → String → W → ω → R ω
/-- A pickler without a file raises first, then one that runs. While `dump` runs the pickler is marked, and after each outcome it is free again. After success `write` got all bytes that are left. A pickler that has a file has a memo; one whose `__init__` failed after it had set the file is left out. -/
def DumpMethodLaw (f : DumpMethod) : Prop := ∀ (ω : Type) (dump : Step ω) (call : Call ω) name w s, (w.write ≠ none → w.pub.has = true) →
  (w.write = none → f dump call name w s = (.error (.py (.named "PicklingError" ("Pickler.__init__() was not called by " ++ name ++ ".__init__()"))), w, s)) ∧
  (w.write ≠ none → w.running = true → f dump call name w s = (.error (.py (.named "RuntimeError" "Pickler object is already used")), w, s)) ∧
  (w.write ≠ none → w.running = false → ∀ w0, w0 = { w with running := true, out := some [], frame := none } →
    (∀ e u s', dump w0 s = (.error e, u, s') → f dump call name w s = (.error e, { u with running := false }, s')) ∧
    (∀ u s' b o, dump w0 s = (.ok (), u, s') → Reads u b → u.write = some o →
      (∀ e p s'', call o (.bytes b) u.pub s' = (.error e, p, s'') → f dump call name w s = (.error e, { u with running := false, out := none, frame := noFrame u, pub := p }, s'')) ∧
      (∀ v p s'', call o (.bytes b) u.pub s' = (.ok v, p, s'') → f dump call name w s = (.ok (), { u with running := false, out := none, frame := noFrame u, pub := p }, s''))))
abbrev Init := ∀ {ω : Type}, Step ω → Step ω → Step ω → (Pub → ω → Except Exc (Option Nat) × Pub × ω) → W → ω → R ω
/-- What a call of `__init__` starts from: a pickler that had a file loses it with all else, its memo, `persistent_id` and `dispatch_table` too. -/
def Fresh (w : W) (u : W) : Prop :=
  (w.write = none → u = { w with running := true }) ∧
  (w.write ≠ none → u = { w with running := true, out := none, write := none, persId := none, redOv := none, cb := none, fastMemo := [], pub := { w.pub with idAttr := none, dispatch := none, has := false } })
/-- The protocol, the file and the buffer callback are set in this order, and the first exception ends the call. Then the pickler gets a memo if it has none, an empty buffer, `fast` 0, and `dispatch_table` is looked up unless it is set; if the lookup raises, none is set, also if the lookup itself has set one. After each outcome the pickler is free. -/
def InitLaw (f : Init) : Prop := ∀ (ω : Type) (a b c : Step ω) table w s,
  (w.running = true → f a b c table w s = (.error (.py (.named "RuntimeError" "Pickler object is already used")), w, s)) ∧
  (w.running = false → ∀ w0, Fresh w w0 →
    (∀ e u s', a w0 s = (.error e, u, s') → f a b c table w s = (.error e, { u with running := false }, s')) ∧
    ∀ u1 s1, a w0 s = (.ok (), u1, s1) →
      (∀ e u s', b u1 s1 = (.error e, u, s') → f a b c table w s = (.error e, { u with running := false }, s')) ∧
      ∀ u2 s2, b u1 s1 = (.ok (), u2, s2) →
        (∀ e u s', c u2 s2 = (.error e, u, s') → f a b c table w s = (.error e, { u with running := false }, s')) ∧
        ∀ u3 s3, c u2 s2 = (.ok (), u3, s3) → ∀ q : Pub, (u3.pub.has = true → q = { u3.pub with fast := 0 }) → (u3.pub.has = false → q = { u3.pub with fast := 0, memo := newTable, has := true }) →
          (∀ d, u3.pub.dispatch = some d → f a b c table w s = (.ok (), { u3 with out := some [], nest := 0, fastMemo := [], pub := q, running := false }, s3)) ∧
          (u3.pub.dispatch = none →
            (∀ e p s', table q s3 = (.error e, p, s') → f a b c table w s = (.error e, { u3 with out := some [], nest := 0, fastMemo := [], pub := { p with dispatch := none }, running := false }, s')) ∧
            (∀ d p s', table q s3 = (.ok d, p, s') → f a b c table w s = (.ok (), { u3 with out := some [], nest := 0, fastMemo := [], pub := { p with dispatch := d }, running := false }, s'))))
/-- The pickler that `pickle.dump` and `pickle.dumps` make -/
def IsNew (w : W) : Prop := Sound w.pub.memo ∧ (∀ k v, ¬Has w.pub.memo k v) ∧ w.pub.memo.slots.length = 8 ∧ w.pub.has = true ∧ w.pub.fast = 0 ∧ w.write = none ∧ w.out = some [] ∧ w.frame = none ∧ w.framing = false ∧ w.running = false ∧
  w.persId = none ∧ w.redOv = none ∧ w.cb = none ∧ w.nest = 0 ∧ w.fastMemo = [] ∧ w.pub.idAttr = none ∧ w.pub.dispatch = none
abbrev ModDump := ∀ {ω : Type}, Step ω → Step ω → Step ω → Step ω → Call ω → ω → Except Exc Unit × ω
/-- A new pickler, the four steps in this order, the first exception ends it, and one `write` with all bytes that are left -/
def ModuleDumpLaw (f : ModDump) : Prop := ∃ n, IsNew n ∧ ∀ (ω : Type) (a b c d : Step ω) (call : Call ω) s,
  (∀ e u s', a n s = (.error e, u, s') → f a b c d call s = (.error e, s')) ∧ ∀ u1 s1, a n s = (.ok (), u1, s1) →
  (∀ e u s', b u1 s1 = (.error e, u, s') → f a b c d call s = (.error e, s')) ∧ ∀ u2 s2, b u1 s1 = (.ok (), u2, s2) →
  (∀ e u s', c u2 s2 = (.error e, u, s') → f a b c d call s = (.error e, s')) ∧ ∀ u3 s3, c u2 s2 = (.ok (), u3, s3) →
  (∀ e u s', d u3 s3 = (.error e, u, s') → f a b c d call s = (.error e, s')) ∧ ∀ u4 s4 x o, d u3 s3 = (.ok (), u4, s4) → Reads u4 x → u4.write = some o →
  (∀ e p s', call o (.bytes x) u4.pub s4 = (.error e, p, s') → f a b c d call s = (.error e, s')) ∧ (∀ v p s', call o (.bytes x) u4.pub s4 = (.ok v, p, s') → f a b c d call s = (.ok (), s'))
abbrev ModDumps := ∀ {ω : Type}, Step ω → Step ω → Step ω → ω → Except Exc Bytes × ω
/-- The same without a file: the bytes are the answer. -/
def ModuleDumpsLaw (f : ModDumps) : Prop := ∃ n, IsNew n ∧ ∀ (ω : Type) (a c d : Step ω) s,
  (∀ e u s', a n s = (.error e, u, s') → f a c d s = (.error e, s')) ∧ ∀ u1 s1, a n s = (.ok (), u1, s1) →
  (∀ e u s', c u1 s1 = (.error e, u, s') → f a c d s = (.error e, s')) ∧ ∀ u3 s3, c u1 s1 = (.ok (), u3, s3) →
  (∀ e u s', d u3 s3 = (.error e, u, s') → f a c d s = (.error e, s')) ∧ ∀ u4 s4 x, d u3 s3 = (.ok (), u4, s4) → Reads u4 x → f a c d s = (.ok x, s4)

theorem stop_shut {u : W} {b} (h : Shut u b) : finish (commit (wr [0x2e] u)) = finish { u with out := some (b ++ [0x2e]) } := by
  obtain ⟨h, o⟩ := h
  by_cases c : u.framing = true ∧ u.frame = none
  · have hb : (b ++ List.replicate 9 0xFE ++ [0x2e]).length - b.length - 9 = 1 := by simp
    have a : Open (wr [0x2e] u) b [0x2e] := by
      simp only [wr, o, if_pos c]; exact ⟨c.1, rfl, _, List.length_replicate, rfl⟩
    rw [commit_open a]
    simp [wr, o, c, finish, framed]
  · have a : wr [0x2e] u = { u with out := some (b ++ [0x2e]) } := by simp only [wr, o, if_neg c]
    have : Shut { u with out := some (b ++ [0x2e]) } (b ++ [0x2e]) := ⟨h, rfl⟩
    rw [a, commit_shut this]
theorem stop_open {u : W} {pre body} (h : Open u pre body) : finish (commit (wr [0x2e] u)) = finish { u with out := some (pre ++ framed (body ++ [0x2e])), frame := none } := by
  obtain ⟨a, b, hd, c, d⟩ := h
  have e : wr [0x2e] u = { u with out := some (pre ++ hd ++ (body ++ [0x2e])) } := by
    simp only [wr, d]; rw [if_neg (by simp [b])]; simp
  have : Open { u with out := some (pre ++ hd ++ (body ++ [0x2e])) } pre (body ++ [0x2e]) := ⟨a, b, hd, c, rfl⟩
  rw [e, commit_open this]
theorem header_eq (w : W) (hf : w.framing = false) (ho : w.out = some []) : (if 2 ≤ w.proto then
      let w := wr [0x80, w.proto.toUInt8] w
      if 4 ≤ w.proto then { w with framing := true } else w
    else w) = { w with out := some (if w.proto < 2 then [] else [0x80, w.proto.toUInt8]), framing := decide (4 ≤ w.proto) } := by
  obtain ⟨pub, write, out, frame, framing, proto, fix, running, persId, redOv, cb, nest, fastMemo⟩ := w
  simp only at hf ho
  subst hf ho
  simp only [wr]
  by_cases a : 4 ≤ proto
  · simp [a, show 2 ≤ proto by omega, show ¬proto < 2 by omega]
  · by_cases b : 2 ≤ proto
    · simp [a, b, show ¬proto < 2 by omega]
    · simp [a, b, show proto < 2 by omega]
theorem dump_law : DumpLaw dump := by
  intro ω H o w s _ h1 h2 h3
  dsimp only
  refine ⟨fun e p s' h => by simp only [dump, h, finish], fun g p s1 h => ⟨fun e p' s2 h' => by simp only [dump, h, h', finish], fun r p' s2 h' hook hg hq hg' start hs => ?_⟩⟩
  have hk : hook = (match (generalizing := false) g with | .method b n => if b = H.self then none else some n | .obj n => some n) := by
    cases g with
    | method b n =>
      dsimp only; split
      · next c => exact hg n (by rw [c])
      · next c => exact hq b n rfl c
    | obj n => exact hg' n rfl
  have hh := header_eq { w with pub := p', persId := hook, redOv := r } h1 h3
  rw [← hs.trans rfl] at hh
  have key : dump H o w s = match H.save o false start s2 with
      | (.error e, w, s) => (.error e, finish w, s)
      | (.ok _, w, s) => (.ok (), finish (commit (wr [0x2e] w)), s) := by
    conv => lhs; unfold dump
    simp only [h, h', ← hk]
    dsimp only at hh
    rw [hh]
  refine ⟨fun e u s3 hv => by rw [key, hv]; rfl, fun u s3 hv => ⟨fun b hb => ?_, fun pre body hb => ?_⟩⟩
  · rw [key, hv]; dsimp only; rw [stop_shut hb]; rfl
  · rw [key, hv]; dsimp only; rw [stop_open hb]; rfl
theorem dumpMethod_law : DumpMethodLaw dumpMethod := by
  intro ω dump call name w s _
  refine ⟨fun h => by simp only [dumpMethod, h, if_true], fun h h' => by simp only [dumpMethod, if_neg h, h', if_true], fun h h' w0 hw => ?_⟩
  have e0 : clearBuffer { w with running := true } = w0 := by rw [hw]; rfl
  refine ⟨fun e u s' hd => by simp [dumpMethod, h, h', e0, hd], fun u s' b o hd hr ho => ?_⟩
  have hf := flush_law ω call u s' b o hr ho
  refine ⟨fun e p s'' hc => ?_, fun v p s'' hc => ?_⟩ <;>
  · simp only [hc] at hf
    simp [dumpMethod, h, h', e0, hd, hf, Except.map]
theorem init_law : InitLaw init := by
  intro ω a b c table w s
  refine ⟨fun h => by simp [init, h], fun h w0 hw => ?_⟩
  have e0 : (if ({ w with running := true } : W).write.isSome then dropAll { w with running := true } else { w with running := true }) = w0 := by
    by_cases x : w.write = none
    · rw [hw.1 x]; simp [x]
    · rw [hw.2 x]; have : w.write.isSome = true := by rw [Option.isSome_iff_ne_none]; exact x
      simp [this, dropAll]
  simp only at e0
  refine ⟨fun e u s' h1 => by simp [init, h, e0, h1], fun u1 s1 h1 => ⟨fun e u s' h2 => by simp [init, h, e0, h1, h2], fun u2 s2 h2 => ⟨fun e u s' h3 => by simp [init, h, e0, h1, h2, h3], fun u3 s3 h3 q q1 q2 => ?_⟩⟩⟩
  have hq : q = { (if u3.pub.has then u3 else { u3 with pub := { u3.pub with memo := newTable, has := true } }).pub with fast := 0 } := by
    cases x : u3.pub.has with
    | true => rw [q1 x]; simp
    | false => rw [q2 x]; simp
  subst hq
  refine ⟨fun d hd => ?_, fun hd => ⟨fun e p s' h4 => ?_, fun d p s' h4 => ?_⟩⟩
  · cases x : u3.pub.has <;> simp [init, h, e0, h1, h2, h3, x, hd]
  · cases x : u3.pub.has <;> simp only [x, if_true, Bool.false_eq_true, if_false, hd] at h4 <;> simp [init, h, e0, h1, h2, h3, x, hd, h4]
  · cases x : u3.pub.has <;> simp only [x, if_true, Bool.false_eq_true, if_false, hd] at h4 <;> simp [init, h, e0, h1, h2, h3, x, hd, h4]
theorem newPickler_new : IsNew newPickler := ⟨new_sound, by intro k v h; have : (k, v) ∈ entries newTable.slots := h; simp [newTable, entries] at this, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem moduleDump_law : ModuleDumpLaw moduleDump := by
  refine ⟨newPickler, newPickler_new, fun ω a b c d call s => ⟨fun e u s' h => by simp only [moduleDump, h], fun u1 s1 h1 => ⟨fun e u s' h => by simp only [moduleDump, h1, h], fun u2 s2 h2 => ⟨fun e u s' h => by simp only [moduleDump, h1, h2, h],
    fun u3 s3 h3 => ⟨fun e u s' h => by simp only [moduleDump, h1, h2, h3, h], fun u4 s4 x o h4 hr ho => ?_⟩⟩⟩⟩⟩
  have hf := flush_law ω call u4 s4 x o hr ho
  refine ⟨fun e p s' h => ?_, fun v p s' h => ?_⟩ <;>
  · simp only [h] at hf
    simp [moduleDump, h1, h2, h3, h4, hf, Except.map]
theorem moduleDumps_law : ModuleDumpsLaw moduleDumps := by
  refine ⟨newPickler, newPickler_new, fun ω a c d s => ⟨fun e u s' h => by simp only [moduleDumps, h], fun u1 s1 h1 => ⟨fun e u s' h => by simp only [moduleDumps, h1, h],
    fun u3 s3 h3 => ⟨fun e u s' h => by simp only [moduleDumps, h1, h3, h], fun u4 s4 x h4 hr => ?_⟩⟩⟩⟩
  simp only [moduleDumps, h1, h3, h4, getString_law u4 x hr]
end PyLean.Pickle.CW
