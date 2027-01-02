import PyLean.CoreLibs.Thn.Proofs
import PyLean.CoreLibs.Thn.Forever

/-! Wrong functions that the laws of a thread handle refute. -/

namespace PyLean.CoreLibs.Thn
set_option maxRecDepth 20000

/-- A world that writes down the calls and answers each in the same way; the argument 7 of join() cannot be converted. -/
abbrev M := Mem (List Call)
def w (ans : Call → Int) : World (List Call) where
  int c m := (ans c, { m with rest := c :: m.rest })
  seconds o m := ((if o = 7 then -1 else 0, o), m)
/-- No call fails, and the thread exits at once. -/
def good : Call → Int | .calloc | .alloc | .waitTimed .. => 1 | .myIdent => 50 | .format .. | .ofNat _ => 9 | _ => 0
def W0 := w good
def noDetach := w fun c => match c with | .detachThread _ => 1 | c => good c
def noJoin := w fun c => match c with | .joinThread _ => 1 | c => good c
def noMem := w fun c => match c with | .calloc => 0 | c => good c
def noObj := w fun c => match c with | .alloc => 0 | c => good c
def other := w fun c => match c with | .once => 1 | c => good c
def final := w fun c => match c with | .finalizing => 1 | c => good c
def me := w fun c => match c with | .myIdent => 5 | c => good c
/-- The time is over at the first look -/
def slow := w fun c => match c with | .waitTimed .. => 0 | .deadlineInit _ => 8 | .deadlineGet _ => -3 | c => good c
def signal := w fun c => match c with | .waitTimed .. => 0 | .pendingCalls => -1 | c => good c
def h3 : Handle := ⟨5, 6, true, 3, 0, false, false, 1⟩
def m3 : M := ⟨h3, [1, 2, 3], [2, 3], []⟩
def m1 : M := { m3 with h := { h3 with state := 1 } }
def m2 : M := { m3 with h := { h3 with refs := 2 } }
def m0 : M := { m3 with h := { h3 with hasOs := false } }
def mx : M := { m3 with h := { h3 with exiting := true } }
def mo : M := { mx with h := { mx.h with once := true } }
abbrev F0 : Fns (List Call) := fns
theorem join_not {F : Fns (List Call)} (q : Law F) (W : World (List Call)) (ns : Int) (m : M) {a b : Int × M} (h : F.join W 3 ns m = some a) (h' : F0.join W 3 ns m = some b) : a = b :=
  joins_det W ns m a b ((q.join W ns m a).1 ⟨3, h⟩) ((law.join W ns m b).1 ⟨3, h'⟩)
theorem objJoin_not {F : Fns (List Call)} (q : Law F) (W : World (List Call)) (l : List (Option Nat)) (m : M) {a b : Res × M} (h : F.objJoin W 3 l m = some a) (h' : F0.objJoin W 3 l m = some b) : a = b :=
  methods_det W l m a b ((q.objJoin W l m a).1 ⟨3, h⟩) ((law.objJoin W l m b).1 ⟨3, h'⟩)
theorem same_of {F : Fns (List Call)} (q : Law F) (W : World (List Call)) (ns : Int) (m : M) (h : (F.join W 3 ns m).isSome ∧ (F0.join W 3 ns m).isSome) : F.join W 3 ns m = F0.join W 3 ns m := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨b, e'⟩ := Option.isSome_iff_exists.1 b
  rw [e, e', join_not q W ns m e e']
theorem same_method {F : Fns (List Call)} (q : Law F) (W : World (List Call)) (l : List (Option Nat)) (m : M) (h : (F.objJoin W 3 l m).isSome ∧ (F0.objJoin W 3 l m).isSome) : F.objJoin W 3 l m = F0.objJoin W 3 l m := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨b, e'⟩ := Option.isSome_iff_exists.1 b
  rw [e, e', objJoin_not q W l m e e']

theorem getState_wrong1 : ¬ Law { F0 with getState := fun W m => (m.h.state, m) } := fun q => absurd (q.getState W0 m3) (by decide +kernel)
theorem getState_wrong2 : ¬ Law { F0 with getState := fun W m => (m.h.state, freed W m) } := fun q => absurd (q.getState W0 m3) (by decide +kernel)
theorem getState_wrong3 : ¬ Law { F0 with getState := fun W m => (1, (Thn.getState W m).2) } := fun q => absurd (q.getState W0 m3) (by decide +kernel)
theorem setState_wrong1 : ¬ Law { F0 with setState := fun _ s m => { m with h := { m.h with state := s } } } := fun q => absurd (q.setState W0 4 m3) (by decide +kernel)
theorem setState_wrong2 : ¬ Law { F0 with setState := fun W _ m => Thn.setState W 3 m } := fun q => absurd (q.setState W0 4 m3) (by decide +kernel)
theorem setState_wrong3 : ¬ Law { F0 with setState := fun W _ m => (Thn.getState W m).2 } := fun q => absurd (q.setState W0 4 m3) (by decide +kernel)
theorem setState_wrong4 : ¬ Law { F0 with setState := fun W s m => { (Thn.getState W m).2 with h := { m.h with state := s, exiting := true } } } := fun q => absurd (q.setState W0 4 m3) (by decide +kernel)
theorem getIdent_wrong1 : ¬ Law { F0 with getIdent := fun W m => (m.h.os, (Thn.getIdent W m).2) } := fun q => absurd (q.getIdent W0 m3) (by decide +kernel)
theorem getIdent_wrong2 : ¬ Law { F0 with getIdent := fun _ m => (m.h.ident, m) } := fun q => absurd (q.getIdent W0 m3) (by decide +kernel)
theorem getIdent_wrong3 : ¬ Law { F0 with getIdent := fun W m => (0, (Thn.getIdent W m).2) } := fun q => absurd (q.getIdent W0 m3) (by decide +kernel)
theorem getOs_wrong1 : ¬ Law { F0 with getOs := fun W m => (some m.h.os, (Thn.getOs W m).2) } := fun q => absurd (q.getOs W0 m0) (by decide +kernel)
theorem getOs_wrong2 : ¬ Law { F0 with getOs := fun W m => (none, (Thn.getOs W m).2) } := fun q => absurd (q.getOs W0 m3) (by decide +kernel)
theorem getOs_wrong3 : ¬ Law { F0 with getOs := fun W m => ((Thn.getOs W m).1.map fun _ => m.h.ident, (Thn.getOs W m).2) } := fun q => absurd (q.getOs W0 m3) (by decide +kernel)
theorem add_wrong1 : ¬ Law { F0 with add := fun W i m => listed W (fun m => { m with shutdown := i :: m.shutdown }) m } := fun q => absurd (q.add W0 1 m3) (by decide +kernel)
theorem add_wrong2 : ¬ Law { F0 with add := fun W i m => listed W (fun m => { m with handles := m.handles ++ [i] }) m } := fun q => absurd (q.add W0 1 m3) (by decide +kernel)
theorem add_wrong3 : ¬ Law { F0 with add := fun _ i m => { m with shutdown := m.shutdown ++ [i] } } := fun q => absurd (q.add W0 1 m3) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W m => listed W (fun m => { m with handles := [] }) m } := fun q => absurd (q.clear W0 m3) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W m => listed W (fun m => { m with shutdown := m.shutdown.tail }) m } := fun q => absurd (q.clear W0 m3) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun _ m => { m with shutdown := [] } } := fun q => absurd (q.clear W0 m3) (by decide +kernel)
theorem remove_wrong1 : ¬ Law { F0 with remove := fun W _ m => clearShutdown W m } := fun q => absurd (q.remove W0 2 m3) (by decide +kernel)
theorem remove_wrong2 : ¬ Law { F0 with remove := fun W i m => listed W (fun m => { m with handles := unlisted i m.handles }) m } := fun q => absurd (q.remove W0 2 m3) (by decide +kernel)
theorem remove_wrong3 : ¬ Law { F0 with remove := fun W _ m => listed W id m } := fun q => absurd (q.remove W0 2 m3) (by decide +kernel)
theorem remove_wrong4 : ¬ Law { F0 with remove := fun W i m => if m.shutdown.contains i then removeShutdown W i m else m } := fun q => absurd (q.remove W0 1 m3) (by decide +kernel)
theorem new_wrong1 : ¬ Law { F0 with new := fun W _ m => Thn.new W 1 m } := fun q => absurd (q.new W0 4 m3) (by decide +kernel)
theorem new_wrong2 : ¬ Law { F0 with new := fun W i m => match Thn.new W i m with | (a, m) => (a, { m with h := { m.h with refs := 0 } }) } := fun q => absurd (q.new W0 4 m3) (by decide +kernel)
theorem new_wrong3 : ¬ Law { F0 with new := fun W i m => match Thn.new W i m with | (a, m) => (a, { m with h := { m.h with state := 3 } }) } := fun q => absurd (q.new W0 4 m3) (by decide +kernel)
theorem new_wrong4 : ¬ Law { F0 with new := fun W i m => match Thn.new W i m with | (_, m) => (true, m) } := fun q => absurd (q.new noMem 4 m3) (by decide +kernel)
theorem new_wrong5 : ¬ Law { F0 with new := fun W i m => if (W.int .calloc m).1 = 0 then (false, (W.int .calloc m).2) else Thn.new W i m } := fun q => absurd (q.new noMem 4 m3) (by decide +kernel)
theorem incref_wrong1 : ¬ Law { F0 with incref := fun m => m } := fun q => absurd (q.incref m3) (by decide +kernel)
theorem incref_wrong2 : ¬ Law { F0 with incref := fun m => { m with h := { m.h with refs := 2 } } } := fun q => absurd (q.incref m2) (by decide +kernel)
theorem incref_wrong3 : ¬ Law { F0 with incref := fun m => { m with h := { m.h with refs := m.h.refs - 1 } } } := fun q => absurd (q.incref m3) (by decide +kernel)
theorem detach_wrong1 : ¬ Law { F0 with detach := fun W m => ((W.int (.detachThread m.h.os) m).1, (detachThread W m).2) } := fun q => absurd (q.detach noDetach m3) (by decide +kernel)
theorem detach_wrong2 : ¬ Law { F0 with detach := fun W m => detachThread W { m with h := { m.h with hasOs := true } } } := fun q => absurd (q.detach W0 m0) (by decide +kernel)
theorem detach_wrong3 : ¬ Law { F0 with detach := fun W m => if m.h.hasOs then (-1, (W.int (.detachThread m.h.os) m).2) else (0, m) } := fun q => absurd (q.detach noDetach m3) (by decide +kernel)
theorem detach_wrong4 : ¬ Law { F0 with detach := fun _ m => (0, m) } := fun q => absurd (q.detach W0 m3) (by decide +kernel)
theorem decref_wrong1 : ¬ Law { F0 with decref := fun W i m => Thn.decref W i { m with h := { m.h with refs := 1 } } } := fun q => absurd (q.decref W0 2 m2) (by decide +kernel)
theorem decref_wrong2 : ¬ Law { F0 with decref := fun _ _ m => { m with h := { m.h with refs := m.h.refs - 1 } } } := fun q => absurd (q.decref W0 2 m3) (by decide +kernel)
theorem decref_wrong3 : ¬ Law { F0 with decref := fun W i m => Thn.decref W i { m with h := { m.h with hasOs := false } } } := fun q => absurd (q.decref W0 2 m3) (by decide +kernel)
theorem decref_wrong4 : ¬ Law { F0 with decref := fun W i m => let a := Thn.decref W i m; { a with h := { a.h with state := 4 } } } := fun q => absurd (q.decref noDetach 2 m3) (by decide +kernel)
theorem decref_wrong5 : ¬ Law { F0 with decref := fun W _ m => Thn.decref W 9 m } := fun q => absurd (q.decref W0 2 m3) (by decide +kernel)
theorem fork_wrong1 : ¬ Law { F0 with fork := fun _ l m => (l.map (·.2), m) } := fun q => absurd (q.fork W0 [(1, h3), (2, { h3 with ident := 50 }), (3, { h3 with ident := 7, state := 1 })] m3) (by decide +kernel)
theorem fork_wrong2 : ¬ Law { F0 with fork := fun W l m => forkLoop W 5 l (W.int .myIdent m).2 } := fun q => absurd (q.fork W0 [(1, h3), (2, { h3 with ident := 50 }), (3, { h3 with ident := 7, state := 1 })] m3) (by decide +kernel)
theorem fork_wrong3 : ¬ Law { F0 with fork := fun W l m => match afterFork W l m with | (a, m) => (a.map fun h => { h with state := 4 }, m) } := fun q => absurd (q.fork W0 [(1, h3), (2, { h3 with ident := 50 }), (3, { h3 with ident := 7, state := 1 })] m3) (by decide +kernel)
theorem fork_wrong4 : ¬ Law { F0 with fork := fun W l m => match afterFork W l m with | (a, m) => (a.map fun h => { h with once := false }, m) } := fun q => absurd (q.fork W0 [(1, h3), (2, { h3 with ident := 50 }), (3, { h3 with ident := 7, state := 1 })] m3) (by decide +kernel)
theorem fork_wrong5 : ¬ Law { F0 with fork := fun W l m => match afterFork W l m with | (a, m) => (a, { m with handles := [] }) } := fun q => absurd (q.fork W0 [(1, h3), (2, { h3 with ident := 50 }), (3, { h3 with ident := 7, state := 1 })] m3) (by decide +kernel)
theorem fork_wrong6 : ¬ Law { F0 with fork := fun W l m => match afterFork W l m with | (a, b) => (a, { b with shutdown := m.shutdown }) } := fun q => absurd (q.fork W0 [(2, h3)] m3) (by decide +kernel)
theorem joinThread_wrong1 : ¬ Law { F0 with joinThread := fun W m => match Thn.joinThread W m with | (_, m) => (0, m) } := fun q => absurd (q.joinThread noJoin m3) (by decide +kernel)
theorem joinThread_wrong2 : ¬ Law { F0 with joinThread := fun W m => (0, marked W 4 (freed W (held W m))) } := fun q => absurd (q.joinThread W0 m3) (by decide +kernel)
theorem joinThread_wrong3 : ¬ Law { F0 with joinThread := fun W m => match Thn.joinThread W m with | (a, m) => (a, { m with h := { m.h with state := 4 } }) } := fun q => absurd (q.joinThread noJoin m3) (by decide +kernel)
theorem joinThread_wrong4 : ¬ Law { F0 with joinThread := fun W m => Thn.joinThread W { m with h := { m.h with hasOs := true } } } := fun q => absurd (q.joinThread W0 m0) (by decide +kernel)
theorem started_wrong1 : ¬ Law { F0 with started := fun W m => (0, (checkStarted W m).2) } := fun q => absurd (q.started W0 m1) (by decide +kernel)
theorem started_wrong2 : ¬ Law { F0 with started := fun W m => if (held W m).h.state = 1 then checkStarted W m else (0, freed W (held W m)) } := fun q => absurd (q.started W0 { m3 with h := { h3 with state := 2 } }) (by decide +kernel)
theorem started_wrong3 : ¬ Law { F0 with started := fun W m => if (held W m).h.state = 3 then checkStarted W m else checkStarted W m1 } := fun q => absurd (q.started W0 { m3 with h := { h3 with state := 4 } }) (by decide +kernel)
theorem join_wrong1 : ¬ Law { F0 with join := fun W n ns m => Thn.join W n ns { m with h := { m.h with exiting := true } } } := fun q => absurd (same_of q me (-1) m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong2 : ¬ Law { F0 with join := fun W n ns m => Thn.join { W with int := fun c m => match c with | .finalizing => (0, m) | c => W.int c m } n ns m } := fun q => absurd (same_of q final (-1) m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong3 : ¬ Law { F0 with join := fun W n ns m => (Thn.join W n ns m).map fun (_, m) => (0, m) } := fun q => absurd (same_of q W0 (-1) m1 (by decide +kernel)) (by decide +kernel)
theorem join_wrong4 : ¬ Law { F0 with join := fun W n _ m => Thn.join W n (-1) m } := fun q => absurd (same_of q W0 5 m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong5 : ¬ Law { F0 with join := fun W n ns m => (Thn.join W n ns m).map fun (r, m) => (r, { m with h := { m.h with state := 4 } }) } := fun q => absurd (same_of q slow 5 m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong6 : ¬ Law { F0 with join := fun W n ns m => (Thn.join W n ns m).map fun (_, m) => (0, m) } := fun q => absurd (same_of q signal (-1) m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong7 : ¬ Law { F0 with join := fun W n ns m => (Thn.join W n ns m).map fun (r, m) => (r, { m with h := { m.h with once := false } }) } := fun q => absurd (same_of q W0 (-1) m3 (by decide +kernel)) (by decide +kernel)
theorem join_wrong8 : ¬ Law { F0 with join := fun W n ns m => Thn.join W n ns { m with h := { m.h with once := false } } } := fun q => absurd (same_of q W0 (-1) mo (by decide +kernel)) (by decide +kernel)
theorem join_wrong9 : ¬ Law { F0 with join := fun W n ns m => Thn.join { W with int := fun c m => match c with | .deadlineGet _ => (0, m) | c => W.int c m } n ns m } := fun q => absurd (same_of q slow 5 m3 (by decide +kernel)) (by decide +kernel)
theorem setDoneOnce_wrong1 : ¬ Law { F0 with setDoneOnce := fun W m => Thn.setDoneOnce W { m with h := { m.h with hasOs := false } } } := fun q => absurd (q.setDoneOnce W0 m3) (by decide +kernel)
theorem setDoneOnce_wrong2 : ¬ Law { F0 with setDoneOnce := fun W m => match Thn.setDoneOnce W m with | (r, m) => (r, { m with h := { m.h with exiting := false } }) } := fun q => absurd (q.setDoneOnce W0 m3) (by decide +kernel)
theorem setDoneOnce_wrong3 : ¬ Law { F0 with setDoneOnce := fun W m => (0, (Thn.setDoneOnce W m).2) } := fun q => absurd (q.setDoneOnce noDetach m3) (by decide +kernel)
theorem setDoneOnce_wrong4 : ¬ Law { F0 with setDoneOnce := fun W m => match Thn.setDoneOnce W m with | (r, m) => (r, exits W m) } := fun q => absurd (q.setDoneOnce noDetach m3) (by decide +kernel)
theorem setDone_wrong1 : ¬ Law { F0 with setDone := fun W m => Once W (Ended W) m } := fun q => absurd (q.setDone W0 m1) (by decide +kernel)
theorem setDone_wrong2 : ¬ Law { F0 with setDone := fun W m => if (Started W m).1 < 0 then Started W m else Ended W (Started W m).2 } := fun q => absurd (q.setDone W0 mo) (by decide +kernel)
theorem setDone_wrong3 : ¬ Law { F0 with setDone := fun W m => if (Started W m).1 < 0 then Started W m else Once W (Joined W) (Started W m).2 } := fun q => absurd (q.setDone W0 m3) (by decide +kernel)
theorem setDone_wrong4 : ¬ Law { F0 with setDone := fun W m => (0, (Thn.setDone W m).2) } := fun q => absurd (q.setDone noDetach m3) (by decide +kernel)
theorem setDone_wrong5 : ¬ Law { F0 with setDone := fun W m => if (Started W m).1 < 0 then Started W m else Once { W with int := fun c m => match c with | .once => (0, m) | c => W.int c m } (Ended W) (Started W m).2 } := fun q => absurd (q.setDone other m3) (by decide +kernel)
theorem objNew_wrong1 : ¬ Law { F0 with objNew := fun W i m => ((Thn.objNew W i m).1, { (Thn.objNew W i m).2 with handles := m.handles }) } := fun q => absurd (q.objNew W0 4 m3) (by decide +kernel)
theorem objNew_wrong2 : ¬ Law { F0 with objNew := fun W i m => match Thn.new W i m with | (true, m) => W.int .alloc m | (_, m) => (0, m) } := fun q => absurd (q.objNew noObj 4 m3) (by decide +kernel)
theorem objNew_wrong3 : ¬ Law { F0 with objNew := fun W _ m => W.int .alloc m } := fun q => absurd (q.objNew noMem 4 m3) (by decide +kernel)
theorem objDealloc_wrong1 : ¬ Law { F0 with objDealloc := fun W i m => (W.int .decrefType (W.int .tpFree (Dropped W i m)).2).2 } := fun q => absurd (q.objDealloc W0 2 m3) (by decide +kernel)
theorem objDealloc_wrong2 : ¬ Law { F0 with objDealloc := fun W _ m => (W.int .decrefType (W.int .tpFree (W.int .untrack m).2).2).2 } := fun q => absurd (q.objDealloc W0 2 m3) (by decide +kernel)
theorem objDealloc_wrong3 : ¬ Law { F0 with objDealloc := fun W i m => Dropped W i (W.int .decrefType (W.int .tpFree (W.int .untrack m).2).2).2 } := fun q => absurd (q.objDealloc W0 2 m3) (by decide +kernel)
theorem objRepr_wrong1 : ¬ Law { F0 with objRepr := fun W m => W.int (.format "<%s object: ident=%llu>" m.h.os) (freed W (held W m)) } := fun q => absurd (q.objRepr W0 m3) (by decide +kernel)
theorem objRepr_wrong2 : ¬ Law { F0 with objRepr := fun W m => W.int (.format "<%s object at %llu>" m.h.ident) (freed W (held W m)) } := fun q => absurd (q.objRepr W0 m3) (by decide +kernel)
theorem objRepr_wrong3 : ¬ Law { F0 with objRepr := fun W m => W.int (.format "<%s object: ident=%llu>" m.h.ident) m } := fun q => absurd (q.objRepr W0 m3) (by decide +kernel)
theorem objIdent_wrong1 : ¬ Law { F0 with objIdent := fun W m => W.int (.ofNat m.h.os) (freed W (held W m)) } := fun q => absurd (q.objIdent W0 m3) (by decide +kernel)
theorem objIdent_wrong2 : ¬ Law { F0 with objIdent := fun W m => (m.h.ident, freed W (held W m)) } := fun q => absurd (q.objIdent W0 m3) (by decide +kernel)
theorem objIdent_wrong3 : ¬ Law { F0 with objIdent := fun W m => if m.h.state = 3 then (0, m) else objIdent W m } := fun q => absurd (q.objIdent W0 m3) (by decide +kernel)
theorem objJoin_wrong1 : ¬ Law { F0 with objJoin := fun W n _ m => Thn.objJoin W n [] m } := fun q => absurd (same_method q W0 [some 5] m3 (by decide +kernel)) (by decide +kernel)
theorem objJoin_wrong2 : ¬ Law { F0 with objJoin := fun W n _ m => Thn.objJoin W n [] m } := fun q => absurd (same_method q W0 [none, none] m3 (by decide +kernel)) (by decide +kernel)
theorem objJoin_wrong3 : ¬ Law { F0 with objJoin := fun W n l m => Thn.objJoin W n (l.map fun o => some (o.getD 0)) m } := fun q => absurd (same_method q W0 [none] m3 (by decide +kernel)) (by decide +kernel)
theorem objJoin_wrong4 : ¬ Law { F0 with objJoin := fun W n l m => (Thn.objJoin W n l m).map fun (_, m) => (.none, m) } := fun q => absurd (same_method q W0 [some 7] m3 (by decide +kernel)) (by decide +kernel)
theorem objJoin_wrong5 : ¬ Law { F0 with objJoin := fun W n l m => (Thn.objJoin W n l m).map fun (r, m) => (if r = .none then .true else r, m) } := fun q => absurd (same_method q W0 [] m3 (by decide +kernel)) (by decide +kernel)
theorem objJoin_wrong6 : ¬ Law { F0 with objJoin := fun W n l m => (Thn.objJoin W n l m).map fun (_, m) => (.none, m) } := fun q => absurd (same_method q noJoin [] m3 (by decide +kernel)) (by decide +kernel)
theorem objIsDone_wrong1 : ¬ Law { F0 with objIsDone := fun _ m => (if m.h.exiting then .true else .false, m) } := fun q => absurd (q.objIsDone W0 mx) (by decide +kernel)
theorem objIsDone_wrong2 : ¬ Law { F0 with objIsDone := fun W m => (if (Once W (Joined W) m).1 < 0 then .null else .true, (Once W (Joined W) m).2) } := fun q => absurd (q.objIsDone W0 m3) (by decide +kernel)
theorem objIsDone_wrong3 : ¬ Law { F0 with objIsDone := fun W m => (if (Thn.objIsDone W m).1 = .null then .false else (Thn.objIsDone W m).1, (Thn.objIsDone W m).2) } := fun q => absurd (q.objIsDone noJoin mx) (by decide +kernel)
theorem objIsDone_wrong4 : ¬ Law { F0 with objIsDone := fun W m => (if m.h.exiting then .true else .false, (Thn.objIsDone W m).2) } := fun q => absurd (q.objIsDone noJoin mx) (by decide +kernel)
theorem objSetDone_wrong1 : ¬ Law { F0 with objSetDone := fun W m => (.none, (Thn.objSetDone W m).2) } := fun q => absurd (q.objSetDone W0 m1) (by decide +kernel)
theorem objSetDone_wrong2 : ¬ Law { F0 with objSetDone := fun W m => (if (Thn.objSetDone W m).1 = .none then .true else .null, (Thn.objSetDone W m).2) } := fun q => absurd (q.objSetDone W0 m3) (by decide +kernel)
theorem objSetDone_wrong3 : ¬ Law { F0 with objSetDone := fun _ m => (.none, m) } := fun q => absurd (q.objSetDone W0 m3) (by decide +kernel)

end PyLean.CoreLibs.Thn
