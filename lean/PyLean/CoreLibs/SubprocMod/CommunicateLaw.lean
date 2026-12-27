import PyLean.CoreLibs.SubprocMod.PipeLoop

/-! The law of `communicate`, over the body of `_communicate_io_posix` -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run)

/-- A child that has done nothing yet. `i`, `o`, `e`: `stdin` is a pipe and there is an input for it; `stdout` is a pipe; `stderr` is one. What is not a pipe of ours is closed for the child here: what it writes there is not ours to read. -/
def start (child : List Act) (i o e : Bool) (ticks : List Nat) (clock : List Int) (last : Int) : Sys :=
  { inp := [], inOpen := i, out := [], err := [], child, got := [], cI := true, cO := o, cE := e, bufO := [], bufE := [], regI := i, regO := o, regE := e, ticks, clock, last }
/-- All that the child writes to a pipe for `stdout`, in order, until it closes it; the same for `stderr` -/
abbrev wroteO (child : List Act) (o : Bool) : Bytes := futO o child
abbrev wroteE (child : List Act) (e : Bool) : Bytes := futE e child
/-- Passes that are enough -/
def enough (view : Bytes) (child : List Act) (o e : Bool) (clock : List Int) : Nat := view.length + (wroteO child o).length + (wroteE child e).length + clock.length + 7
abbrev IoBody := World (Store Sys) Val → Nat → Val × Val × Val × Val × Val × Val × Option Val → LM Sys Val
/-- A first call with the end time `t`, and if it says that it has not finished, a second one without, from the offset that the first gave: no call waits for ever or raises. What the child has read is at each time a prefix of the input, and what was read of its outputs a prefix of what it writes; and when a call says that
it has finished, that is all of it. -/
def CommunicateLaw (F : IoBody) : Prop := ∀ (cap pipeBuf : Nat) (child : List Act) (view : Bytes) (i o e : Bool) (ticks : List Nat) (clock : List Int) (t last : Int) (q bufs : Val) (eof : Option Bool) (n : Nat), 0 < pipeBuf → pipeBuf ≤ cap → t ≤ last → enough view child o e clock ≤ n →
  let W := (pipes cap pipeBuf).W
  let sv : Val := if i = true then .obj "stdin" else .none
  let Good (s : Sys) (done : Bool) : Prop := s.got <+: view ∧ s.bufO <+: wroteO child o ∧ s.bufE <+: wroteE child e ∧ (done = true → s.bufO = wroteO child o ∧ s.bufE = wroteE child e)
  ∃ (off : Nat) (done : Bool) (s : Sys) (its : List (List Val)), F W n (q, sv, .str view, .int 0, bufs, .int t, eof.map Val.bool) ⟨start child i o e ticks clock last, []⟩ = (.ok (.tup [.int off, .bool done]), ⟨s, its⟩) ∧ Good s done ∧
    (done = false → ∀ m, enough view child o e s.clock ≤ m → ∃ (off' : Nat) (s' : Sys) (its' : List (List Val)), F W m (q, sv, .str view, .int off, bufs, .none, eof.map Val.bool) ⟨s, its⟩ = (.ok (.tup [.int off', .bool true]), ⟨s', its'⟩) ∧ Good s' true)

section
variable {view allO allE : Bytes} {s : Sys} {off : Nat}
theorem ended_good {sv e : Val} {done : Bool} (E : Ended view allO allE sv e s off done) : s.got <+: view ∧ s.bufO <+: allO ∧ s.bufE <+: allE ∧ (done = true → s.bufO = allO ∧ s.bufE = allE) := by
  have I := E.inv
  refine ⟨(List.prefix_append _ _).trans (I.g ▸ List.take_prefix _ _), ⟨_, I.o⟩, ⟨_, I.e⟩, fun d => ?_⟩
  have a := E.all d
  have ro := I.ro a.2.1; have re := I.re a.2.2
  have o := I.o; have e := I.e
  rw [ro.1, fut_endO ro.2] at o; rw [re.1, fut_endE re.2] at e
  exact ⟨by simpa using o, by simpa using e⟩
theorem left_le : left_ view allO allE s off ≤ allO.length + allE.length + view.length + 3 := by
  unfold left_
  have := Bool.toNat_le s.regI; have := Bool.toNat_le s.regO; have := Bool.toNat_le s.regE
  omega
end
def CommunicateIsRight : Prop := CommunicateLaw communicateIo
theorem communicateLaw_proven : CommunicateIsRight := by
  intro cap pipeBuf child view i o e ticks clock t last q bufs eof n h0 hp ht hn
  dsimp only
  have I : Inv view (wroteO child o) (wroteE child e) (start child i o e ticks clock last) 0 :=
    ⟨rfl, rfl, rfl, Nat.zero_le _, rfl, fun h => ⟨rfl, by have : o = false := h; subst this; rfl⟩, fun h => ⟨rfl, by have : e = false := h; subst this; rfl⟩⟩
  have F : Fits (if i = true then .obj "stdin" else .none) (start child i o e ticks clock last) := by
    cases i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
  unfold enough at hn
  have l := left_le (view := view) (allO := wroteO child o) (allE := wroteE child e) (s := start child i o e ticks clock last) (off := 0)
  obtain ⟨off, s, its, done, h, E⟩ := io_ok (i := []) (q := q) (bufs := bufs) (eof := eof) (e := .int t) (n := n) h0 hp I F (Or.inr ⟨t, rfl, ht⟩) (by show _ + clock.length + 3 < n; omega)
  refine ⟨off, done, s, its, h, ended_good E, fun _ m hm => ?_⟩
  unfold enough at hm
  have l := left_le (view := view) (allO := wroteO child o) (allE := wroteE child e) (s := s) (off := off)
  obtain ⟨off', s', its', done', h', E'⟩ := io_ok (i := its) (q := q) (bufs := bufs) (eof := eof) (e := .none) (n := m) h0 hp E.inv E.fits (Or.inl rfl) (by omega)
  have d := E'.whole rfl
  subst d
  exact ⟨off', s', its', h', ended_good E'⟩

/-- A body that forgets how much of the input it has written -/
def ioForget : IoBody := fun W n a => do let r ← communicateIo W n a; return match r with | .tup [_, d] => .tup [.int 0, d] | r => r
/-- A body that says after a timeout that it has finished -/
def ioHide : IoBody := fun W n a => do let r ← communicateIo W n a; return match r with | .tup [o, _] => .tup [o, .bool true] | r => r
def offOf : Except Val Val → Int
  | .ok (.tup [.int o, _]) => o
  | _ => 0
def doneOf : Except Val Val → Bool
  | .ok (.tup [_, .bool d]) => d
  | _ => true
theorem communicateLaw_wrong1 : ¬CommunicateLaw ioForget := by
  intro h
  obtain ⟨off, done, s, its, h1, -, h2⟩ := h 1 1 [.read 1, .read 1, .read 1] [5, 6] true false false [] [0, 0, 0, 9] 5 9 .none .none none 20 (by decide) (by decide) (by decide) (by decide)
  have o := congrArg (fun r => offOf r.1) h1
  have d := congrArg (fun r => doneOf r.1) h1
  have u := congrArg Prod.snd h1
  have c := congrArg (fun r => r.2.s.clock) h1
  have o : (0 : Int) = off := Eq.trans (by decide +kernel) o
  have d : false = done := Eq.trans (by decide +kernel) d
  have c : ([] : List Int) = s.clock := Eq.trans (by decide +kernel) c
  obtain ⟨off', s', its', h3, g, -⟩ := h2 d.symm 20 (by rw [← c]; decide)
  rw [← o] at h3
  dsimp only at u
  rw [← u] at h3
  have k := congrArg (fun r => r.2.s.got) h3
  have k : [5, 5] = s'.got := Eq.trans (by decide +kernel) k
  rw [← k] at g
  exact absurd g (by decide)
theorem communicateLaw_wrong2 : ¬CommunicateLaw ioHide := by
  intro h
  obtain ⟨off, done, s, its, h1, g, -⟩ := h 1 1 [.out [7]] [] false true false [] [] 0 0 .none .none none 20 (by decide) (by decide) (by decide) (by decide)
  have d := congrArg (fun r => doneOf r.1) h1
  have b := congrArg (fun r => r.2.s.bufO) h1
  have d : true = done := Eq.trans (by decide +kernel) d
  have b : [] = s.bufO := Eq.trans (by decide +kernel) b
  have := (g.2.2.2 d.symm).1
  rw [← b] at this
  exact absurd this (by decide)
end PyLean.CoreLibs.SubprocMod
