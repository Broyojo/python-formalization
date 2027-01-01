import PyLean.CoreLibs.Cwx.Proofs

/-! Functions that the laws of Cwx refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cwx.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for Except
abbrev X := List (Nat × T)
/-- Watchers are numbers: 1 answers 0, 2 answers -1, 3 clears place 1. The rest of the state is what was called, 100 for the report. -/
def W0 : World Nat Unit X where
  call cb e _ s := (cb == 2, (if cb = 3 then { s.1 with watchers := s.1.put 1 none } else s.1, s.2 ++ [(cb, eventName_ e)]))
  unraisable t n _ s := (s.1, s.2 ++ [(100, t), (101, n)])
def tab (l : List (Option Nat)) (a : Fin 256) : Interp Nat := ⟨fun i => l.getD i none, a⟩
def seen (r : Except Err Int × Interp Nat) := (r.1, (List.range 8).map r.2.watchers, r.2.active)
def calls (r : Option (Interp Nat × X)) := r.map (·.2)
/-- Three users: the first with a function to free, the second without one -/
def U0 : Users Nat Nat (List (Nat × Nat)) := ⟨3, fun i => if i = 0 then some 7 else none, fun n => n != 24 || true, fun f v s => (s.1, s.2 ++ [(f, v)])⟩
/-- The same without memory -/
def U1 : Users Nat Nat (List (Nat × Nat)) := { U0 with mem := fun _ => false }

/-! ### code_event_name(): one name for both; without the prefix; the names are swapped -/
theorem eventName_wrong1 : ¬Law { fns with eventName := fun e => cs "PY_CODE_EVENT_CREATE" } := fun q => absurd (eventName_det q .destroy) (by decide +kernel)
theorem eventName_wrong2 : ¬Law { fns with eventName := fun e => (eventName_ e).drop 14 } := fun q => absurd (eventName_det q .create) (by decide +kernel)
theorem eventName_wrong3 : ¬Law { fns with eventName := fun e => eventName_ (match e with | .create => .destroy | .destroy => .create) } := fun q => absurd (eventName_det q .create) (by decide +kernel)

/-! ### notify_code_watchers(): it ends at a failure; a failure is not reported; the first place alone; always the event of creation; a watcher in a place without its bit is told; another text -/
theorem notify_wrong1 : ¬Law { fns with notify := fun W e co s => (match s.1.watchers 0 with | some cb => (if (W.call cb e co s).1 = true then some (W.unraisable (cs "Exception ignored in %s watcher callback for %R") (eventName_ e) co (W.call cb e co s).2) else notify_ W e co s) | none => notify_ W e co s) } := fun q => absurd (congrArg calls (notify_det q W0 .create () (tab [some 2, some 1] 3, []))) (by decide +kernel)
theorem notify_wrong2 : ¬Law { fns with notify := fun W e co s => notify_ { W with unraisable := fun _ _ _ s => s } e co s } := fun q => absurd (congrArg calls (notify_det q W0 .create () (tab [some 2, some 1] 3, []))) (by decide +kernel)
theorem notify_wrong3 : ¬Law { fns with notify := fun W e co s => notifyLoop_ W e co 1 s.1.active.val 0 s } := fun q => absurd (congrArg calls (notify_det q W0 .create () (tab [some 1, some 1] 3, []))) (by decide +kernel)
theorem notify_wrong4 : ¬Law { fns with notify := fun W e co s => notify_ W .create co s } := fun q => absurd (congrArg calls (notify_det q W0 .destroy () (tab [some 1] 1, []))) (by decide +kernel)
theorem notify_wrong5 : ¬Law { fns with notify := fun W e co s => notifyLoop_ W e co 8 (s.1.active.val ||| 1) 0 s } := fun q => absurd (congrArg calls (notify_det q W0 .create () (tab [some 1, some 2] 2, []))) (by decide +kernel)
theorem notify_wrong6 : ¬Law { fns with notify := fun W e co s => notify_ { W with unraisable := fun _ => W.unraisable (cs "Exception ignored in %s watcher callback") } e co s } := fun q => absurd (congrArg calls (notify_det q W0 .create () (tab [some 2, some 1] 3, []))) (by decide +kernel)

/-! ### PyCode_AddWatcher(): from the last place on; the bit is not set; seven places; another text -/
theorem add_wrong1 : ¬Law { fns with add := fun cb t => (match t.watchers 7 with | none => (.ok 7, { watchers := t.put 7 (some cb), active := Fin.ofNat 256 (t.active.val ||| 128) }) | some _ => add_ cb t) } := fun q => absurd (congrArg seen (add_det q 1 (tab [] 0))) (by decide +kernel)
theorem add_wrong2 : ¬Law { fns with add := fun cb t => ((add_ cb t).1, { (add_ cb t).2 with active := t.active }) } := fun q => absurd (congrArg seen (add_det q 1 (tab [] 0))) (by decide +kernel)
theorem add_wrong3 : ¬Law { fns with add := fun cb t => (match t.watchers 6, (add_ cb t).1 with | some _, .ok 7 => (.error ("RuntimeError", cs "no more code watcher IDs available"), t) | _, _ => add_ cb t) } := fun q => absurd (congrArg seen (add_det q 1 (tab (List.replicate 7 (some 1)) 127))) (by decide +kernel)
theorem add_wrong4 : ¬Law { fns with add := fun cb t => (match add_ cb t with | (.error _, t) => (.error ("RuntimeError", cs "no more watcher IDs available"), t) | r => r) } := fun q => absurd (congrArg seen (add_det q 1 (tab (List.replicate 8 (some 1)) 255))) (by decide +kernel)

/-! ### validate_watcher_id(): 8 is an ID; an empty place is accepted; one text for both; 0 is refused -/
theorem validate_wrong1 : ¬Law { fns with validate := fun t id => (if id = 8 then .error ("ValueError", cs "No code watcher set for ID 8") else validate_ t id) } := fun q => absurd (validate_det q (tab [] 0) 8) (by decide +kernel)
theorem validate_wrong2 : ¬Law { fns with validate := fun t id => (match validate_ t id with | .error e => if id < 0 ∨ 7 < id then .error e else .ok 0 | r => r) } := fun q => absurd (validate_det q (tab [] 0) 3) (by decide +kernel)
theorem validate_wrong3 : ¬Law { fns with validate := fun t id => (match validate_ t id with | .error _ => .error ("ValueError", cs "Invalid code watcher ID " ++ int id) | r => r) } := fun q => absurd (validate_det q (tab [] 0) 3) (by decide +kernel)
theorem validate_wrong4 : ¬Law { fns with validate := fun t id => (if id ≤ 0 then .error ("ValueError", cs "Invalid code watcher ID " ++ int id) else validate_ t id) } := fun q => absurd (validate_det q (tab [some 1] 1) 0) (by decide +kernel)

/-! ### PyCode_ClearWatcher(): the bit stays; all bits go; the watcher stays; an error is lost -/
theorem clear_wrong1 : ¬Law { fns with clear := fun id t => ((clear_ id t).1, { (clear_ id t).2 with active := t.active }) } := fun q => absurd (congrArg seen (clear_det q (tab [some 1] 1) 0)) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun id t => (match clear_ id t with | (.ok a, t) => (.ok a, { t with active := 0 }) | r => r) } := fun q => absurd (congrArg seen (clear_det q (tab [some 1, some 1] 3) 0)) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun id t => ((clear_ id t).1, { (clear_ id t).2 with watchers := t.watchers }) } := fun q => absurd (congrArg seen (clear_det q (tab [some 1] 1) 0)) (by decide +kernel)
theorem clear_wrong4 : ¬Law { fns with clear := fun id t => (.ok 0, (clear_ id t).2) } := fun q => absurd (congrArg seen (clear_det q (tab [] 0) 0)) (by decide +kernel)

/-! ### code_extra_size(): one pointer too few; one pointer too many; the pointers alone -/
theorem extraSize_wrong1 : ¬Law { fns with extraSize := fun n => extraSize_ (n - 1) } := fun q => absurd (q.extraSize 3 (by decide)) (by decide +kernel)
theorem extraSize_wrong2 : ¬Law { fns with extraSize := fun n => extraSize_ (n + 1) } := fun q => absurd (q.extraSize 3 (by decide)) (by decide +kernel)
theorem extraSize_wrong3 : ¬Law { fns with extraSize := fun n => (n * 8).toNat } := fun q => absurd (q.extraSize 3 (by decide)) (by decide +kernel)

/-! ### PyUnstable_Code_GetExtra(): a negative index is refused; *extra stays behind the end; *extra is NULL also at an error; the next place -/
theorem getExtra_wrong1 : ¬Law { fns with getExtra := fun co i out => (if i < 0 then (.error (bad "1576"), out) else getExtra_ co i out) } := fun q => absurd (getExtra_det q (V := Nat) (some (some [some 1])) (-1) (some 5)) (by decide +kernel)
theorem getExtra_wrong2 : ¬Law { fns with getExtra := fun co i out => (match co with | some (some l) => if i < l.length then getExtra_ co i out else (.ok 0, out) | _ => getExtra_ co i out) } := fun q => absurd (getExtra_det q (V := Nat) (some (some [some 1])) 1 (some 5)) (by decide +kernel)
theorem getExtra_wrong3 : ¬Law { fns with getExtra := fun co i out => ((getExtra_ co i out).1, if co.isSome then (getExtra_ co i out).2 else none) } := fun q => absurd (getExtra_det q (V := Nat) none 0 (some 5)) (by decide +kernel)
theorem getExtra_wrong4 : ¬Law { fns with getExtra := fun co i out => getExtra_ co (i + 1) out } := fun q => absurd (getExtra_det q (V := Nat) (some (some [some 1, some 2])) 0 none) (by decide +kernel)

/-! ### code_extra_grow_gil(): the old pointers are lost; the size is one more than the index; the new pointer is not stored -/
theorem grow_wrong1 : ¬Law { fns with grow := fun mem old o n i e => grow_ mem (some []) o n i e } := fun q => absurd (grow_det q (V := Nat) (fun _ => true) (some [some 1]) 3 2 (some 9) (by decide) (by decide) (by decide)) (by decide +kernel)
theorem grow_wrong2 : ¬Law { fns with grow := fun mem old o n i e => grow_ mem old o (i + 1) i e } := fun q => absurd (grow_det q (V := Nat) (fun _ => true) (some [some 1]) 3 1 (some 9) (by decide) (by decide) (by decide)) (by decide +kernel)
theorem grow_wrong3 : ¬Law { fns with grow := fun mem old o n i e => grow_ mem old o n i none } := fun q => absurd (grow_det q (V := Nat) (fun _ => true) (some [some 1]) 3 2 (some 9) (by decide) (by decide) (by decide)) (by decide +kernel)
theorem grow_wrong4 : ¬Law { fns with grow := fun _ old o n i e => grow_ (fun _ => true) old o n i e } := fun q => absurd (grow_det q (V := Nat) (fun _ => false) none 3 2 (some 9) (by decide) (by decide) (by decide)) (by decide +kernel)

/-! ### PyUnstable_Code_SetExtra(): the old pointer is not freed; the new pointer is freed; an index that no one asked for is taken; a full table is never grown; another object than a code object is taken; no memory is no error; it is freed before the new one is stored -/
theorem setExtra_wrong1 : ¬Law { fns with setExtra := fun U c i e s => setExtra_ { U with freefuncs := fun _ => none } c i e s } := fun q => absurd (setExtra_det q U0 true 0 (some 9) (some [some 1, none, none], []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong2 : ¬Law { fns with setExtra := fun U c i e s => (match e with | some e' => setExtra_ { U with free := fun f _ s => U.free f e' s } c i e s | none => setExtra_ U c i e s) } := fun q => absurd (setExtra_det q U0 true 0 (some 9) (some [some 1, none, none], []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong3 : ¬Law { fns with setExtra := fun U c i e s => setExtra_ { U with count := U.count + 1 } c i e s } := fun q => absurd (setExtra_det q U0 true 3 (some 9) (none, []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong4 : ¬Law { fns with setExtra := fun U c i e s => (match s.1 with | some l => if l.length ≤ i.toNat then (.ok 0, s) else setExtra_ U c i e s | none => setExtra_ U c i e s) } := fun q => absurd (setExtra_det q U0 true 2 (some 9) (some [some 1], []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong5 : ¬Law { fns with setExtra := fun U c i e s => setExtra_ U true i e s } := fun q => absurd (setExtra_det q U0 false 0 (some 9) (none, []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong6 : ¬Law { fns with setExtra := fun U c i e s => (.ok 0, (setExtra_ U c i e s).2) } := fun q => absurd (setExtra_det q U1 true 0 (some 9) (none, []) (by decide) (by decide)) (by decide +kernel)
theorem setExtra_wrong7 : ¬Law { fns with setExtra := fun U c i e s => (match s.1 with | some (some v :: _) => if i = 0 then (match U.freefuncs 0 with | some f => (.ok 0, ((U.free f v s).1.map fun l => l.set 0 e, (U.free f v s).2)) | none => setExtra_ U c i e s) else setExtra_ U c i e s | _ => setExtra_ U c i e s) } := fun q => absurd (setExtra_det q { U0 with free := fun _ _ s => (s.1, s.2 ++ [((at_ s.1 0).getD 0, 0)]) } true 0 (some 9) (some [some 1, none, none], []) (by decide) (by decide)) (by decide +kernel)

/-! ### code_sizeof(): without the extra data; it is not rounded; a code unit has one byte; the extra data without its size -/
theorem sizeof_wrong1 : ¬Law { fns with sizeof := fun b n x => (sizeof_ b n x - match x with | none => 0 | some l => 8 + 8 * l.length) } := fun q => absurd (sizeof_det q (V := Nat) 8 4 (some [none]) (by decide) (by decide)) (by decide +kernel)
theorem sizeof_wrong2 : ¬Law { fns with sizeof := fun b n x => (b + n * 2 + match x with | none => 0 | some l => 8 + 8 * l.length) } := fun q => absurd (sizeof_det q (V := Nat) 8 1 none (by decide) (by decide)) (by decide +kernel)
theorem sizeof_wrong3 : ¬Law { fns with sizeof := fun b n x => sizeof_ b ((n + 1) / 2) x } := fun q => absurd (sizeof_det q (V := Nat) 8 8 none (by decide) (by decide)) (by decide +kernel)
theorem sizeof_wrong4 : ¬Law { fns with sizeof := fun b n x => (sizeof_ b n x - if x.isSome then 8 else 0) } := fun q => absurd (sizeof_det q (V := Nat) 8 4 (some [none]) (by decide) (by decide)) (by decide +kernel)

/-! ### _PyCode_Init(): no memory; an exit; the watchers are cleared. _PyCode_Fini(): the watchers are cleared; the bits alone; the first place alone -/
theorem codeInit_wrong1 : ¬Law { fns with codeInit := fun s => (⟨1, none, some (cs "memory allocation failed"), 0⟩, s) } := fun q => absurd (congrArg (·.1) (q.codeInit (tab [some 1] 1, ()))) (by decide +kernel)
theorem codeInit_wrong2 : ¬Law { fns with codeInit := fun s => (⟨2, none, none, 0⟩, s) } := fun q => absurd (congrArg (·.1) (q.codeInit (tab [some 1] 1, ()))) (by decide +kernel)
theorem codeInit_wrong3 : ¬Law { fns with codeInit := fun s => (⟨0, none, none, 0⟩, (⟨fun _ => none, 0⟩, s.2)) } := fun q => absurd (congrArg (fun r => r.2.1.watchers 0) (q.codeInit (tab [some 1] 1, ()))) (by decide +kernel)
theorem codeFini_wrong1 : ¬Law { fns with codeFini := fun s => (⟨fun _ => none, 0⟩, s.2) } := fun q => absurd (congrArg (fun r => r.1.watchers 0) (q.codeFini (tab [some 1] 1, ()))) (by decide +kernel)
theorem codeFini_wrong2 : ¬Law { fns with codeFini := fun s => ({ s.1 with active := 0 }, s.2) } := fun q => absurd (congrArg (fun r => r.1.active) (q.codeFini (tab [some 1] 1, ()))) (by decide +kernel)
theorem codeFini_wrong3 : ¬Law { fns with codeFini := fun s => ({ s.1 with watchers := s.1.put 0 none }, s.2) } := fun q => absurd (congrArg (fun r => r.1.watchers 0) (q.codeFini (tab [some 1] 1, ()))) (by decide +kernel)

end PyLean.CoreLibs.Cwx.Wrong
