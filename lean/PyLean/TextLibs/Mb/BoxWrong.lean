import PyLean.TextLibs.Mb.Box
import PyLean.TextLibs.Tar.ReadWrong

/-! Wrong functions for the class Mailbox: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.BW

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)

def kE : PyExc := .named "KeyError" "k"
/-- The steps are noted, and those of the list raise; the key 9 has no message. Iterators give the items 9, 2, 3 or the pairs of these; a file has the lines `lines`. -/
def bw (bad : List (String × PyExc) := []) (lines : List B := []) (ls : B := [10]) (ap : Bool := true) (has : List T := []) (ts : Bool := true) : BoxW Wd Nat Nat :=
  let next : {α : Type} → List α → String → M Wd (Option α) := fun l n u => match note bad n [] () u with | (.ok _, u) => (.ok l[u.pos]?, { u with pos := u.pos + 1 }) | (.error e, u) => (.error e, u)
  let at9 : {α : Type} → Nat → M Wd α → M Wd α := fun k m u => match m u with | (.ok a, u) => if k = 9 then (.error kE, u) else (.ok a, u) | r => r
  { isA := fun c e => e.className == c
    expanduser := fun p => note bad "expanduser" [p] (cs "/h/" ++ p), abspath := fun p => note bad "abspath" [p] (cs "/a" ++ p)
    lock := note bad "lock" [] (), close := note bad "close" [] ()
    remove := fun k => at9 k (note bad "remove" [[k]] ()), discard := fun k => note bad "discard" [[k]] (), setitem := fun k v => at9 k (note bad "setitem" [[k, v]] ())
    getitem := fun k => at9 k (note bad "getitem" [[k]] (k + 100)), getMessage := fun k => note bad "getMessage" [[k]] (k + 200), getBytes := fun k => note bad "getBytes" [[k]] [k], getFile := fun k => note bad "getFile" [[k]] (k + 300)
    pop := fun k => note bad "pop" [[k]] (k + 400), keys := note bad "keys" [] [9, 2], iterkeys := note bad "iterkeys" [] 1, itervalues := note bad "itervalues" [] 2, iteritems := note bad "iteritems" [] 3
    nextKey := fun _ => next [9, 2, 3] "nextKey", nextVal := fun _ => next [9, 2, 3] "nextVal", nextPair := fun _ => next [(9, 5), (2, 6), (3, 7)] "nextPair"
    truth := fun f => note bad "truth" [[f]] ts, build := fun f x => note bad "build" [[f, x]] 500, closeF := fun x => note bad "closeF" [[x]] ()
    parse := fun b => note bad "parse" [b] 6, asString := fun n => note bad "asString" [[n]] (cs "text")
    has := fun a n => note bad "has" [[a], n] (has.contains n), ask := fun a n => note bad "ask" [[a], n] (a + 1), iter := fun a => note bad "iter" [[a]] a
    flatten := fun n mg => note bad "flatten" [[n], if mg = true then [1] else [0]] [97, 10, 98], warn := fun t => note bad "warn" [t] (), getvalue := fun n => note bad "getvalue" [[n]] [104, 10]
    readline := fun _ u => match next lines "readline" u with | (.ok l, u) => (.ok (l.getD []), u) | (.error e, u) => (.error e, u)
    write := fun b => note bad "write" [b] (), linesep := ls, append := ap }
def u0 : Wd := {}

/-- The path as it is; without expanduser; the factory is lost -/
theorem boxInit_wrong : (¬BoxSpec { init := fun W a => return a }) ∧ (¬BoxSpec { init := fun W a => do return (← W.abspath a.1, a.2) }) ∧ ¬BoxSpec { init := fun W a => do return ((← boxInit W a.1 a.2).1, none) } :=
  ⟨fun H => (ko (box_spec.init _ _ _ (bw)), (cs "x", some 1), u0) (H.init _ _ _ (bw)), fun H => (ko (box_spec.init _ _ _ (bw)), (cs "x", some 1), u0) (H.init _ _ _ (bw)), fun H => (ko (box_spec.init _ _ _ (bw)), (cs "x", some 1), u0) (H.init _ _ _ (bw))⟩
/-- enter: nothing but the mailbox; closes; an exception of the lock is dropped; None after the lock; another object. exit: nothing; unlocks and closes; an exception of the closing is dropped -/
theorem boxWith_wrong : (¬BoxSpec { enter := fun _ me => return me }) ∧ (¬BoxSpec { enter := fun W me => do W.close; return me }) ∧ (¬BoxSpec { enter := fun W me => do catch_ (fun _ => true) W.lock fun _ => return (); return me }) ∧ (¬BoxSpec { enter := fun W _ => do W.lock; return 0 }) ∧ (¬BoxSpec { enter := fun W me => do W.lock; return me + 1 }) ∧
    (¬BoxSpec { exit := fun _ _ => return () }) ∧ (¬BoxSpec { exit := fun W _ => do W.lock; W.close }) ∧ ¬BoxSpec { exit := fun W _ => catch_ (fun _ => true) W.close fun _ => return () } :=
  ⟨fun H => (ko (box_spec.enter _ _ _ (bw)), 7, u0) (H.enter _ _ _ (bw)), fun H => (ko (box_spec.enter _ _ _ (bw)), 7, u0) (H.enter _ _ _ (bw)), fun H => (ko (box_spec.enter _ _ _ (bw [("lock", E1)])), 7, u0) (H.enter _ _ _ (bw [("lock", E1)])), fun H => (ko (box_spec.enter _ _ _ (bw)), 7, u0) (H.enter _ _ _ (bw)), fun H => (ko (box_spec.enter _ _ _ (bw)), 7, u0) (H.enter _ _ _ (bw)),
   fun H => (ko (box_spec.exit _ _ _ (bw)), (), u0) (H.exit _ _ _ (bw)), fun H => (ko (box_spec.exit _ _ _ (bw)), (), u0) (H.exit _ _ _ (bw)), fun H => (ko (box_spec.exit _ _ _ (bw [("close", E1)])), (), u0) (H.exit _ _ _ (bw [("close", E1)]))⟩
/-- `del`: a missing key is nothing; `discard` is called; nothing. discard: the KeyError goes on; every exception is dropped; nothing -/
theorem boxDel_wrong : (¬BoxSpec { delitem := fun W k => Mb.discard W k }) ∧ (¬BoxSpec { delitem := fun W k => W.discard k }) ∧ (¬BoxSpec { delitem := fun _ _ => return () }) ∧
    (¬BoxSpec { discard := fun W k => W.remove k }) ∧ (¬BoxSpec { discard := fun W k => catch_ (fun _ => true) (W.remove k) fun _ => return () }) ∧ ¬BoxSpec { discard := fun _ _ => return () } :=
  ⟨fun H => (ko (box_spec.delitem _ _ _ (bw)), 9, u0) (H.delitem _ _ _ (bw)), fun H => (ko (box_spec.delitem _ _ _ (bw)), 1, u0) (H.delitem _ _ _ (bw)), fun H => (ko (box_spec.delitem _ _ _ (bw)), 1, u0) (H.delitem _ _ _ (bw)),
   fun H => (ko (box_spec.discard _ _ _ (bw)), 9, u0) (H.discard _ _ _ (bw)), fun H => (ko (box_spec.discard _ _ _ (bw [("remove", E1)])), 1, u0) (H.discard _ _ _ (bw [("remove", E1)])), fun H => (ko (box_spec.discard _ _ _ (bw)), 1, u0) (H.discard _ _ _ (bw))⟩
/-- get: always the default; the KeyError goes on; `get_message`. `[]`: always `get_message`; the file is not closed; not closed after an exception; the truth of the factory is not asked -/
theorem boxGet_wrong : (¬BoxSpec { get := fun W a => do let _ ← Mb.get W a.1 a.2; return a.2 }) ∧ (¬BoxSpec { get := fun W a => W.getitem a.1 }) ∧ (¬BoxSpec { get := fun W a => catch_ (W.isA "KeyError") (W.getMessage a.1) fun _ => return a.2 }) ∧
    (¬BoxSpec { getitem := fun W a => W.getMessage a.2 }) ∧ (¬BoxSpec { getitem := fun W a => match a.1 with | some f => (do if (← W.truth f) = true then W.build f (← W.getFile a.2) else W.getMessage a.2) | none => W.getMessage a.2 }) ∧
    (¬BoxSpec { getitem := fun W a => match a.1 with | some f => (do if (← W.truth f) = true then (do let x ← W.getFile a.2; let v ← W.build f x; W.closeF x; return v) else W.getMessage a.2) | none => W.getMessage a.2 }) ∧
    ¬BoxSpec { getitem := fun W a => match a.1 with | some f => (do let x ← W.getFile a.2; finallyX (W.build f x) (W.closeF x)) | none => W.getMessage a.2 } :=
  ⟨fun H => (ko (box_spec.get _ _ _ (bw)), (1, 7), u0) (H.get _ _ _ (bw)), fun H => (ko (box_spec.get _ _ _ (bw)), (9, 7), u0) (H.get _ _ _ (bw)), fun H => (ko (box_spec.get _ _ _ (bw)), (1, 7), u0) (H.get _ _ _ (bw)),
   fun H => (ko (box_spec.getitem _ _ _ (bw)), (some 4, 1), u0) (H.getitem _ _ _ (bw)), fun H => (ko (box_spec.getitem _ _ _ (bw)), (some 4, 1), u0) (H.getitem _ _ _ (bw)),
   fun H => (ko (box_spec.getitem _ _ _ (bw [("build", E1)])), (some 4, 1), u0) (H.getitem _ _ _ (bw [("build", E1)])), fun H => (ko (box_spec.getitem _ _ _ (bw)), (some 4, 1), u0) (H.getitem _ _ _ (bw))⟩
/-- get_string: the bytes as text; read twice; '' for a KeyError -/
theorem boxString_wrong : (¬BoxSpec { getString := fun W k => W.getBytes k }) ∧ (¬BoxSpec { getString := fun W k => do let _ ← W.getBytes k; Mb.getString W k }) ∧ ¬BoxSpec { getString := fun W k => catch_ (W.isA "KeyError") (Mb.getString W k) fun _ => return [] } :=
  ⟨fun H => (ko (box_spec.getString _ _ _ (bw)), 1, u0) (H.getString _ _ _ (bw)), fun H => (ko (box_spec.getString _ _ _ (bw)), 1, u0) (H.getString _ _ _ (bw)), fun H => (ko (box_spec.getString _ _ _ (bw [("getBytes", kE)])), 1, u0) (H.getString _ _ _ (bw [("getBytes", kE)]))⟩
/-- Each list: backwards; without the first; of the first only -/
theorem boxLists_wrong : (¬BoxSpec { keys := fun W n => do return (← Mb.keys W n).reverse }) ∧ (¬BoxSpec { keys := fun W n => do return (← Mb.keys W n).drop 1 }) ∧ (¬BoxSpec { keys := fun W n => do let i ← W.iterkeys; return (← W.nextKey i).toList }) ∧
    (¬BoxSpec { values := fun W n => do return (← Mb.values W n).reverse }) ∧ (¬BoxSpec { values := fun W n => do return (← Mb.values W n).drop 1 }) ∧ (¬BoxSpec { values := fun W n => do let i ← W.itervalues; return (← W.nextVal i).toList }) ∧
    (¬BoxSpec { items := fun W n => do return (← Mb.items W n).reverse }) ∧ (¬BoxSpec { items := fun W n => do return (← Mb.items W n).drop 1 }) ∧ ¬BoxSpec { items := fun W n => do let i ← W.iteritems; return (← W.nextPair i).toList } :=
  ⟨fun H => (ko (box_spec.keys _ _ _ (bw)), 9, u0) (H.keys _ _ _ (bw)), fun H => (ko (box_spec.keys _ _ _ (bw)), 9, u0) (H.keys _ _ _ (bw)), fun H => (ko (box_spec.keys _ _ _ (bw)), 9, u0) (H.keys _ _ _ (bw)),
   fun H => (ko (box_spec.values _ _ _ (bw)), 9, u0) (H.values _ _ _ (bw)), fun H => (ko (box_spec.values _ _ _ (bw)), 9, u0) (H.values _ _ _ (bw)), fun H => (ko (box_spec.values _ _ _ (bw)), 9, u0) (H.values _ _ _ (bw)),
   fun H => (ko (box_spec.items _ _ _ (bw)), 9, u0) (H.items _ _ _ (bw)), fun H => (ko (box_spec.items _ _ _ (bw)), 9, u0) (H.items _ _ _ (bw)), fun H => (ko (box_spec.items _ _ _ (bw)), 9, u0) (H.items _ _ _ (bw))⟩
/-- The generators: a missing message ends them; every exception is a missing message; the keys are asked for again at each step. `iter`: that of the pairs; of the keys; twice -/
theorem boxIter_wrong : (¬BoxSpec { stepItems := fun W a => stepItems W 1 a.2 }) ∧ (¬BoxSpec { stepItems := fun W a => Mb.stepItems { W with isA := fun _ _ => true } a.1 a.2 }) ∧ (¬BoxSpec { stepItems := fun W a => Mb.stepItems W a.1 none }) ∧
    (¬BoxSpec { stepValues := fun W a => stepValues W 1 a.2 }) ∧ (¬BoxSpec { stepValues := fun W a => Mb.stepValues { W with isA := fun _ _ => true } a.1 a.2 }) ∧ (¬BoxSpec { stepValues := fun W a => Mb.stepValues W a.1 none }) ∧
    (¬BoxSpec { iter := fun W _ => W.iteritems }) ∧ (¬BoxSpec { iter := fun W _ => W.iterkeys }) ∧ ¬BoxSpec { iter := fun W _ => do let _ ← W.itervalues; W.itervalues } :=
  ⟨fun H => (ko (box_spec.stepItems _ _ _ (bw)), (9, none), u0) (H.stepItems _ _ _ (bw)), fun H => (ko (box_spec.stepItems _ _ _ (bw [("getitem", E1)])), (9, none), u0) (H.stepItems _ _ _ (bw [("getitem", E1)])), fun H => (ko (box_spec.stepItems _ _ _ (bw)), (9, some 1), u0) (H.stepItems _ _ _ (bw)),
   fun H => (ko (box_spec.stepValues _ _ _ (bw)), (9, none), u0) (H.stepValues _ _ _ (bw)), fun H => (ko (box_spec.stepValues _ _ _ (bw [("getitem", E1)])), (9, none), u0) (H.stepValues _ _ _ (bw [("getitem", E1)])), fun H => (ko (box_spec.stepValues _ _ _ (bw)), (9, some 1), u0) (H.stepValues _ _ _ (bw)),
   fun H => (ko (box_spec.iter _ _ _ (bw)), (), u0) (H.iter _ _ _ (bw)), fun H => (ko (box_spec.iter _ _ _ (bw)), (), u0) (H.iter _ _ _ (bw)), fun H => (ko (box_spec.iter _ _ _ (bw)), (), u0) (H.iter _ _ _ (bw))⟩
/-- clear: `remove` for `discard`; the first only; backwards. pop: the message stays; a KeyError of `discard` gives the default; the default always. popitem: the message stays; the next key; an empty mailbox is another exception -/
theorem boxTake_wrong : (¬BoxSpec { clear := fun W _ => do each W.remove (← W.keys) }) ∧ (¬BoxSpec { clear := fun W _ => do each W.discard ((← W.keys).take 1) }) ∧ (¬BoxSpec { clear := fun W _ => do each W.discard (← W.keys).reverse }) ∧
    (¬BoxSpec { pop := fun W a => Mb.get W a.1 a.2 }) ∧ (¬BoxSpec { pop := fun W a => catch_ (W.isA "KeyError") (do let v ← W.getitem a.1; W.discard a.1; return v) fun _ => return a.2 }) ∧ (¬BoxSpec { pop := fun W a => do let _ ← Mb.pop W a.1 a.2; return a.2 }) ∧
    (¬BoxSpec { popitem := fun W _ => do let i ← W.iterkeys; match ← W.nextKey i with | some k => return (k, ← W.getMessage k) | none => raise (keyErr "No messages in mailbox") }) ∧
    (¬BoxSpec { popitem := fun W _ => do let i ← W.iterkeys; let _ ← W.nextKey i; match ← W.nextKey i with | some k => return (k, ← W.pop k) | none => raise (keyErr "No messages in mailbox") }) ∧
    ¬BoxSpec { popitem := fun W _ => do let i ← W.iterkeys; match ← W.nextKey i with | some k => return (k, ← W.pop k) | none => raise (.valueError "No messages in mailbox") } :=
  ⟨fun H => (ko (box_spec.clear _ _ _ (bw)), (), u0) (H.clear _ _ _ (bw)), fun H => (ko (box_spec.clear _ _ _ (bw)), (), u0) (H.clear _ _ _ (bw)), fun H => (ko (box_spec.clear _ _ _ (bw)), (), u0) (H.clear _ _ _ (bw)),
   fun H => (ko (box_spec.pop _ _ _ (bw)), (1, 7), u0) (H.pop _ _ _ (bw)), fun H => (ko (box_spec.pop _ _ _ (bw [("discard", kE)])), (1, 7), u0) (H.pop _ _ _ (bw [("discard", kE)])), fun H => (ko (box_spec.pop _ _ _ (bw)), (1, 7), u0) (H.pop _ _ _ (bw)),
   fun H => (ko (box_spec.popitem _ _ _ (bw)), (), u0) (H.popitem _ _ _ (bw)), fun H => (ko (box_spec.popitem _ _ _ (bw)), (), u0) (H.popitem _ _ _ (bw)), fun H => (ko (box_spec.popitem _ _ _ (bw)), (), { pos := 5 }) (H.popitem _ _ _ (bw))⟩
/-- update: ends at the first KeyError; no KeyError at the end; `items` before `iteritems` -/
theorem boxUpdate_wrong : (¬BoxSpec { update := fun W a => Mb.update { W with isA := fun _ _ => false } a.1 a.2 }) ∧ (¬BoxSpec { update := fun W a => do let _ ← putAll W (← W.iter a.2) a.1 false }) ∧
    ¬BoxSpec { update := fun W a => do if (← W.has a.2 (cs "items")) = true then (do let s ← W.ask a.2 (cs "items"); let _ ← putAll W (← W.iter s) a.1 false) else Mb.update W a.1 a.2 } :=
  ⟨fun H => (ko (box_spec.update _ _ _ (bw)), (9, 4), u0) (H.update _ _ _ (bw)), fun H => (ko (box_spec.update _ _ _ (bw)), (9, 4), u0) (H.update _ _ _ (bw)), fun H => (ko (box_spec.update _ _ _ (bw (has := [cs "items"]))), (9, 4), u0) (H.update _ _ _ (bw (has := [cs "items"])))⟩
/-- Any text; the code point 128 too; the exception of `encode` -/
theorem boxBytes_wrong : (¬BoxSpec { toBytes := fun t => .ok t }) ∧ (¬BoxSpec { toBytes := fun t => if t.all (· ≤ 128) = true then .ok t else toBytes t }) ∧ ¬BoxSpec { toBytes := fun t => if t.all (· < 128) = true then .ok t else .error (.named "UnicodeEncodeError" "ordinal not in range(128)") } := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩ <;> exact absurd (H.toBytes [128]) (by decide +kernel)
def dumps (g : ∀ {U K V : Type}, BoxW U K V → Nat → Src2 → Bool → M U Unit) : Fns := { dump := fun W a => g W a.1 a.2.1 a.2.2 }
/-- No line end added; "From " is never changed; a first "From " of bytes too; CR LF stays; the line end is not changed; a line end after an empty file; no warning for StringIO; the text file itself; nothing for another object -/
theorem boxDump_wrong : (¬BoxSpec (dumps fun W n m mg => dump { W with append := false } n m mg)) ∧ (¬BoxSpec (dumps fun W n m mg => dump W n m false)) ∧
    (¬BoxSpec (dumps fun W n m mg => match m with | .bytes b => dump W n (.bytes (if mg = true ∧ (cs "From ").isPrefixOf b = true then 62 :: b else b)) mg | m => dump W n m mg)) ∧
    (¬BoxSpec (dumps fun W n m mg => match m with | .bytes b => dump W n (.bytes (b.filter (· ≠ 13))) mg | m => dump W n m mg)) ∧ (¬BoxSpec (dumps fun W n m mg => dump { W with linesep := [10] } n m mg)) ∧
    (¬BoxSpec (dumps fun W n m mg => do dump W n m mg; if m = .file 1 then W.write W.linesep)) ∧ (¬BoxSpec (dumps fun W n m mg => dump { W with warn := fun _ => return () } n m mg)) ∧
    (¬BoxSpec (dumps fun W n m mg => dump { W with ask := fun f _ => return f } n m mg)) ∧ ¬BoxSpec (dumps fun W n m mg => match m with | .other _ => return () | m => dump W n m mg) :=
  ⟨fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .bytes [97], false), u0) (H.dump _ _ _ (bw)), fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .bytes (cs "\nFrom x"), true), u0) (H.dump _ _ _ (bw)),
   fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .bytes (cs "From x"), true), u0) (H.dump _ _ _ (bw)), fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .bytes [13, 10], true), u0) (H.dump _ _ _ (bw)),
   fun H => (ko (box_spec.dump _ _ _ (bw [] [] [13, 10])), (9, .bytes [10], true), u0) (H.dump _ _ _ (bw [] [] [13, 10])), fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .file 1, true), u0) (H.dump _ _ _ (bw)),
   fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .sio 1, true), u0) (H.dump _ _ _ (bw)), fun H => (ko (box_spec.dump _ _ _ (bw (has := [cs "buffer"]))), (9, .file 1, true), u0) (H.dump _ _ _ (bw (has := [cs "buffer"]))),
   fun H => (ko (box_spec.dump _ _ _ (bw)), (9, .other (cs "int"), true), u0) (H.dump _ _ _ (bw))⟩
/-- The lines of a file: "From " stays; CR LF stays; the last line without an end -/
theorem boxLines_wrong : (¬BoxSpec (dumps fun W n m mg => match m with | .file f => (do let _ ← W.has f (cs "buffer"); let _ ← dumpLines W false f n none) | m => dump W n m mg)) ∧
    (¬BoxSpec (dumps fun W n m mg => match m with | .file f => dump { W with readline := fun f => (do let l ← W.readline f; if ends [13, 10] l = true then (do W.write l; return l) else return l) } n m mg | m => dump W n m mg)) ∧
    ¬BoxSpec (dumps fun W n m mg => match m with | .file f => dump { W with append := false } n m mg | m => dump W n m mg) :=
  ⟨fun H => (ko (box_spec.dump _ _ _ (bw [] [cs "From x\n"])), (9, .file 1, true), u0) (H.dump _ _ _ (bw [] [cs "From x\n"])), fun H => (ko (box_spec.dump _ _ _ (bw [] [[97, 13, 10]])), (9, .file 1, true), u0) (H.dump _ _ _ (bw [] [[97, 13, 10]])),
   fun H => (ko (box_spec.dump _ _ _ (bw [] [[97]])), (9, .file 1, true), u0) (H.dump _ _ _ (bw [] [[97]]))⟩
theorem impl_no {g : ∀ {U α A : Type}, A → M U α} (n : ((g () : M Unit Unit) ()).1 ≠ .error (.named "NotImplementedError" "Method must be implemented by subclass")) : ¬NotImpl g := fun H => n (congrArg Prod.fst (H Unit Unit Unit () ()))
/-- Each of the 13 with another exception, the others as they are; and `add` with another text -/
theorem abstract_wrong : (¬AbstractSpec { add := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { remove := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { setitem := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { getMessage := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { getBytes := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { getFile := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { iterkeys := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { contains := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { len := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { flush := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { lock := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { unlock := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    (¬AbstractSpec { close := fun _ => raise (.typeError "Method must be implemented by subclass") }) ∧
    ¬AbstractSpec { add := fun _ => raise (.named "NotImplementedError" "") } :=
  ⟨fun H => impl_no (by decide +kernel) H.add, fun H => impl_no (by decide +kernel) H.remove, fun H => impl_no (by decide +kernel) H.setitem, fun H => impl_no (by decide +kernel) H.getMessage, fun H => impl_no (by decide +kernel) H.getBytes, fun H => impl_no (by decide +kernel) H.getFile, fun H => impl_no (by decide +kernel) H.iterkeys, fun H => impl_no (by decide +kernel) H.contains, fun H => impl_no (by decide +kernel) H.len, fun H => impl_no (by decide +kernel) H.flush, fun H => impl_no (by decide +kernel) H.lock, fun H => impl_no (by decide +kernel) H.unlock, fun H => impl_no (by decide +kernel) H.close, fun H => impl_no (by decide +kernel) H.add⟩
end PyLean.TextLibs.Mb.BW
