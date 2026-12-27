import PyLean.TextLibs.Lg.Hand

/-! What the filters and handlers of Lib/logging/__init__.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join RaiseF OneOf Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- The attribute is the value itself, whatever it is. -/
def SetAttrIs (n : String) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put n a.1 a.2; gives ()
theorem setAttr_only (n : String) : Only (fun a s R => SetAttrIs W n a s (Ret R) (Err R)) (setAttr_ W n) := by same SetAttrIs setAttr_ []
/-- The attribute as it is -/
def GetAttrIs (n : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr n a) s k
theorem getAttr_only (n : String) : Only (fun a s R => GetAttrIs W n a s (Ret R) (Err R)) (getAttr W n) := by same GetAttrIs getAttr []
/-- Nothing: None, for each argument, which is not looked at. The body is constant. -/
def EmptyIs {A : Type} (a : A) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := gives ()

/-- The name, the empty text if none is given, and its length -/
def FilterInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  put "name" a.1 (a.2.getD (W.s "")); after n := W.num "len(_)" [a.2.getD (W.s "")]; put "nlen" a.1 (W.int n); gives ()
theorem filterInit_only : Only (fun a s R => FilterInitIs W a s (Ret R) (Err R)) (filterInit W) := by same FilterInitIs filterInit []
/-- True for the length 0, and for a record with the same name. False if the name of the filter is not at the start of the name of the record (`find` from 0 to the length does not give 0). Else whether the character after it is a dot. -/
def NameFilterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  after n := W.attr "nlen" self; ask b := "_ == _" [n, W.int 0]; if b = true then gives (W.bool true) else
  after x := W.attr "name" self; after y := W.attr "name" r; ask b := "_ == _" [x, y]; if b = true then gives (W.bool true) else
  after y := W.attr "name" r; after x := W.attr "name" self; after n := W.attr "nlen" self; after i := W.num "_.find(_, _, _)" [y, x, W.int 0, n]; if i ≠ 0 then gives (W.bool false) else
  after y := W.attr "name" r; after n := W.attr "nlen" self; after c := W.call "_[_]" [y, n]; Go h (W.call "_ == _" [c, W.s "."]) s k
theorem nameFilter_only : Only (fun a s R => NameFilterIs W a s (Ret R) (Err R)) (nameFilter W) := by same NameFilterIs nameFilter []
/-- A new empty list -/
def FiltererInitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.call "[]" []; put "filters" a l; gives ()
theorem filtererInit_only : Only (fun a s R => FiltererInitIs W a s (Ret R) (Err R)) (filtererInit W) := by same FiltererInitIs filtererInit []
/-- The filter goes to the end of the list, unless it is in it. -/
def AddFilterIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "filters" a.1; after b := W.test "_ in _" [a.2, l]; if b = false then (after l := W.attr "filters" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()) else gives ()
theorem addFilter_only : Only (fun a s R => AddFilterIs W a s (Ret R) (Err R)) (addFilter W) := by same AddFilterIs addFilter []
/-- The filter is removed from the list if it is in it; nothing happens for one that is not. -/
def RemoveFilterIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "filters" a.1; after b := W.test "_ in _" [a.2, l]; if b = true then (after l := W.attr "filters" a.1; then! W.call "_.remove(_)" [l, a.2]; gives ()) else gives ()
theorem removeFilter_only : Only (fun a s R => RemoveFilterIs W a s (Ret R) (Err R)) (removeFilter W) := by same RemoveFilterIs removeFilter []
/-- One filter: its method `filter` if it has one, else the filter itself is called with the record. A false answer ends all; an answer that is a LogRecord is the record from now on; any other leaves the record. -/
def FilterStepIs (h : O → U → Prop) (f r : O) (s : U) (k : O ⊕ Unit → U → Prop) : Prop :=
  after b := W.test "hasattr(_, 'filter')" [f]; Go h (W.call (if b = true then "_.filter(_)" else "_(_)") [f, r]) s fun x s =>
  after b := W.truth x; if b = false then gives (.inr ()) else after b := W.test "isinstance(_, LogRecord)" [x]; gives (.inl (if b = true then x else r))
theorem filterStep_is {h : O → U → Prop} {f r : O} {s : U} {k : O ⊕ Unit → U → Prop} : Tries (filterStep W f r s) k h ↔ FilterStepIs W h f r s k := by
  unfold filterStep FilterStepIs; push []; nx
  rename_i b s; cases b <;> push [Bool.false_eq_true, ite_false, ite_true] <;> nx <;> nx <;> split <;> try rfl
  all_goals (nx; split <;> rfl)
/-- The filters are asked one after the other, each with the record that the ones before left. False as soon as one says no, and the rest is not asked; else the last record. -/
def FiltererFilterIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "filters" a.1; after it := W.call "iter(_)" [l];
  While W h (fun r s k => Go h (W.next it) s fun x s => match x with
    | none => gives (.inr r)
    | some f => FilterStepIs W h f r s fun x s => match x with | .inl r => gives (.inl r) | .inr _ => gives (.inr (W.bool false))) n a.2 s k
theorem filtererFilter_only (n : Nat) : Only (fun a s R => FiltererFilterIs W n a s (Ret R) (Err R)) (filtererFilter W n) := by
  intro a s R; rw [run_iff]; unfold FiltererFilterIs filtererFilter; push []; nx; nx
  apply while_iff; intro r s k; push []; nx
  rename_i x s; cases x with
  | none => push []
  | some f => push [filterStep_is]; rw [← filterStep_is, ← filterStep_is]; nx; rename_i x _; cases x <;> push []
/-- If the lock and the list are true, then with the lock the reference is removed from the list; a ValueError, for one that is not there, is dropped. -/
def RemoveRefIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth (W.glob "_lock"); if b = true then
    after b := W.truth (W.glob "_handlerList"); if b = true then Locked W h s k fun s k h => Go (Exc W "ValueError" (fun _ s => gives ()) h) (W.call "_.remove(_)" [W.glob "_handlerList", a]) s fun _ s => gives ()
    else gives ()
  else gives ()
theorem removeRef_only : Only (fun a s R => RemoveRefIs W a s (Ret R) (Err R)) (removeRef W) := by same RemoveRefIs removeRef []
/-- With the lock, a weak reference to the handler, with `_removeHandlerRef` for its end, goes to the end of the list. -/
def AddRefIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Locked W h s k fun s k h => after r := W.call "weakref.ref(_, _)" [a, W.glob "_removeHandlerRef"]; then! W.call "_.append(_)" [W.glob "_handlerList", r]; gives ()
theorem addRef_only : Only (fun a s R => AddRefIs W a s (Ret R) (Err R)) (addRef W) := by same AddRefIs addRef []
/-- What the weak dict has for the name, None if nothing -/
def HandlerByNameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.get(_)" [W.glob "_handlers", a]) s k
theorem handlerByName_only : Only (fun a s R => HandlerByNameIs W a s (Ret R) (Err R)) (handlerByName W) := by same HandlerByNameIs handlerByName []
/-- The frozenset of the names of the weak dict -/
def HandlerNamesIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "frozenset(_)" [W.glob "_handlers"]) s k
theorem handlerNames_only : Only (fun a s R => HandlerNamesIs W a s (Ret R) (Err R)) (handlerNames W) := by same HandlerNamesIs handlerNames []

/-! ### Handler -/

/-- An empty list of filters, no name, the checked level (NOTSET, 0, if none is given), no formatter, not closed; then the handler is put into the list for `shutdown`, and at last it gets its lock. A bad level leaves it out of that list. -/
def HandlerInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, level) := a
  then! W.call "Filterer.__init__(_)" [self]; put "_name" self W.none; PutLevel W h "level" self (level.getD (W.int 0)) s fun _ s => put "formatter" self W.none; put "_closed" self (W.bool false);
  then! W.call "_addHandlerRef(_)" [self]; then! W.call "_.createLock()" [self]; gives ()
theorem handlerInit_only : Only (fun a s R => HandlerInitIs W a s (Ret R) (Err R)) (handlerInit W) := by same HandlerInitIs handlerInit []
/-- With the lock: if the old name is in the dict of the handlers it is deleted there, whichever handler has it; the name is set; and a true name becomes that of this handler in the dict. -/
def SetNameIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name) := a
  Locked W h s k fun s k h =>
    let rest (s : U) : Prop := put "_name" self name; after b := W.truth name; if b = true then (then! W.call "_[_] = _" [W.glob "_handlers", name, self]; gives ()) else gives ()
    after o := W.attr "_name" self; after b := W.test "_ in _" [o, W.glob "_handlers"]; if b = true then (after o := W.attr "_name" self; then! W.call "del _[_]" [W.glob "_handlers", o]; rest s) else rest s
theorem setName_only : Only (fun a s R => SetNameIs W a s (Ret R) (Err R)) (setName W) := by same SetNameIs setName []
/-- A new RLock, and the handler is registered for a fork. -/
def CreateLockIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.call "threading.RLock()" []; put "lock" a l; then! W.call "_register_at_fork_reinit_lock(_)" [a]; gives ()
theorem createLock_only : Only (fun a s R => CreateLockIs W a s (Ret R) (Err R)) (createLock W) := by same CreateLockIs createLock []
/-- The lock of the handler is made new, by its own method. -/
def ForkReinitIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "lock" a; then! W.call "_._at_fork_reinit()" [l]; gives ()
theorem forkReinit_only : Only (fun a s R => ForkReinitIs W a s (Ret R) (Err R)) (forkReinit W) := by same ForkReinitIs forkReinit []
/-- `n` is called on the lock if there is a true one; nothing without. -/
def LockDoIs (n : String) (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "lock" a; after b := W.truth l; if b = true then (after l := W.attr "lock" a; then! W.call n [l]; gives ()) else gives ()
theorem lockDo_only (n : String) : Only (fun a s R => LockDoIs W n a s (Ret R) (Err R)) (lockDo W n) := by same LockDoIs lockDo []
/-- The attribute `n` is what `_checkLevel` gives; after an exception of it the old one stays. -/
def SetLevelIs (n : String) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := PutLevel W h n a.1 a.2 s k
theorem setLevel_only : Only (fun a s R => SetLevelIs W "level" a s (Ret R) (Err R)) (setLevel W) := by same SetLevelIs setLevel []
/-- What the formatter gives for the record: that of the handler if it is true, else the default one of the module -/
def HandlerFormatIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := W.attr "formatter" a.1; after b := W.truth f; if b = true then after f := W.attr "formatter" a.1; Go h (W.call "_.format(_)" [f, a.2]) s k else Go h (W.call "_.format(_)" [W.glob "_defaultFormatter", a.2]) s k
theorem handlerFormat_only : Only (fun a s R => HandlerFormatIs W a s (Ret R) (Err R)) (handlerFormat W) := by same HandlerFormatIs handlerFormat []
/-- NotImplementedError with this text, for all arguments, which are not looked at; the body is constant. -/
def NoEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := raises "NotImplementedError" (cs "emit must be implemented by Handler subclasses")
theorem noEmit_only : Only (fun a s R => NoEmitIs W a s (Ret R) (Err R)) (noEmit W) := by same NoEmitIs noEmit []
/-- What the filters say is the result. If it is true, `emit` gets the record (the one of the filters if they gave one) with the lock of the handler, which is given back also after an exception; that exception goes on. -/
def HandlerHandleIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let go (rv r : O) (s : U) : Prop := after b := W.truth rv; if b = true then after l := W.attr "lock" self; Within W h l s (fun (_ : Unit) s => gives rv) fun _ s k h => then! W.call "_.emit(_)" [self, r]; gives () else gives rv
  after rv := W.call "_.filter(_)" [self, r]; after b := W.test "isinstance(_, LogRecord)" [rv]; if b = true then go rv rv s else go rv r s
theorem handlerHandle_only : Only (fun a s R => HandlerHandleIs W a s (Ret R) (Err R)) (handlerHandle W) := by same HandlerHandleIs handlerHandle []
theorem noFlush_only : Only (fun a s R => EmptyIs a s (Ret R) (Err R)) (noFlush : O → M U O Unit) := by same EmptyIs noFlush []
/-- With the lock of the module: the handler is closed; if it has a true name that is in the dict of the handlers, that is deleted there. -/
def HandlerCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Locked W h s k fun s k h => put "_closed" a (W.bool true); after n := W.attr "_name" a; after b := W.truth n; if b = true then
      after n := W.attr "_name" a; after b := W.test "_ in _" [n, W.glob "_handlers"]; if b = true then (after n := W.attr "_name" a; then! W.call "del _[_]" [W.glob "_handlers", n]; gives ()) else gives ()
    else gives ()
theorem handlerClose_only : Only (fun a s R => HandlerCloseIs W a s (Ret R) (Err R)) (handlerClose W) := by same HandlerCloseIs handlerClose []
/-- `sys.stderr` is read anew for each text. -/
abbrev Tell (h : O → U → Prop) (t : T) (s : U) (k : U → Prop) : Prop := Go h (W.call "sys.stderr" []) s fun e s => Go h (W.call "_.write(_)" [e, W.str t]) s fun _ s => k s
/-- From the frame `f` up to the first whose file is not in the directory of the package, or to the end -/
def UserFrameIs (h : O → U → Prop) (n : Nat) (f : O) (s : U) (k : O → U → Prop) : Prop := While W h (fun f s (k : O ⊕ O → U → Prop) =>
  after b := W.truth f; if b = true then
    after c := W.attr "f_code" f; after p := W.attr "co_filename" c; after p := W.call "os.path.dirname(_)" [p]; after q := W.call "_[_]" [W.glob "__path__", W.int 0]; after b := W.test "_ == _" [p, q];
    if b = true then after g := W.attr "f_back" f; gives (.inl g) else gives (.inr f)
  else gives (.inr f)) n f s k
theorem userFrame_is {h : O → U → Prop} {n : Nat} {f : O} {s : U} {k : O → U → Prop} : Tries (userFrame W n f s) k h ↔ UserFrameIs W h n f s k := by
  unfold userFrame UserFrameIs; push [while_is, andM, Bool.false_eq_true, ite_false]
/-- The repr of the message and the text of the arguments. A RecursionError goes on; after any other Exception the fixed text is written in their place. -/
def TellRecordIs (h : O → U → Prop) (r : O) (s : U) (k : U → Prop) : Prop :=
  let bad : O → U → Prop := fun e s => if W.isExc "RecursionError" e = true then h e s else if W.isExc "Exception" e = true then
    Tell W h (cs "Unable to print the message and arguments - possible formatting error.\nUse the traceback above to help find the error.\n") s k else h e s
  Go bad (W.call "sys.stderr" []) s fun e s => Go bad (W.attr "msg" r) s fun m s => Go bad (W.repr m) s fun m s => Go bad (W.attr "args" r) s fun a s => Go bad (W.text a) s fun a s =>
  Go bad (W.call "_.write(_)" [e, W.str (cs "Message: " ++ m ++ cs "\nArguments: " ++ a ++ cs "\n")]) s fun _ s => k s
theorem tellRecord_is {h : O → U → Prop} {r : O} {s : U} {k : Unit → U → Prop} : Tries (tellRecord W r s) k h ↔ TellRecordIs W h r s (k ()) := by
  unfold tellRecord TellRecordIs errWrite now; push [Tell]
/-- Nothing if `raiseExceptions` is false or there is no `sys.stderr`. Else to `sys.stderr`, in this order: a headline, the exception that is handled now with its traceback, `Call stack:`, the stack from the first frame that is not in the
package, or without one the file and line of the record, and the message and the arguments. An OSError of any of this ends it without a word; any other exception goes on. `self` is not looked at. -/
def HandleErrorIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let r := a.2
  now? b := "raiseExceptions"; if b = true then
    now? b := "sys.stderr"; if b = true then
      after exc := W.call "sys.exception()" [];
      let h := Exc W "OSError" (fun _ s => gives ()) h
      Tell W h (cs "--- Logging error ---\n") s fun s => after e := W.call "sys.stderr" []; then! W.call "traceback.print_exception(_, limit=_, file=_)" [exc, W.none, e];
      Tell W h (cs "Call stack:\n") s fun s => after t := W.attr "__traceback__" exc; after f := W.attr "tb_frame" t; UserFrameIs W h n f s fun f s =>
      after b := W.truth f; if b = true then (after e := W.call "sys.stderr" []; then! W.call "traceback.print_stack(_, file=_)" [f, e]; TellRecordIs W h r s fun s => gives ()) else
      after e := W.call "sys.stderr" []; after x := W.attr "filename" r; after x := W.text x; after y := W.attr "lineno" r; after y := W.text y;
      then! W.call "_.write(_)" [e, W.str (cs "Logged from file " ++ x ++ cs ", line " ++ y ++ cs "\n")]; TellRecordIs W h r s fun s => gives ()
    else gives ()
  else gives ()
theorem handleError_only (n : Nat) : Only (fun a s R => HandleErrorIs W n a s (Ret R) (Err R)) (handleError W n) := by same HandleErrorIs handleError [tellError, errWrite, userFrame_is, tellRecord_is, Tell, World.s]
/-- The name of the level of the handler -/
abbrev LevelText (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.attr "level" self) s fun l s => Go h (W.call "getLevelName(_)" [l]) s k
/-- `<ClassName (LEVEL)>` -/
def HandlerReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  LevelText W h a s fun l s => ClassName W h a s fun c s => after c := W.text c; after l := W.text l; gives (W.str (cs "<" ++ c ++ cs " (" ++ l ++ cs ")>"))
theorem handlerRepr_only : Only (fun a s R => HandlerReprIs W a s (Ret R) (Err R)) (handlerRepr W) := by same HandlerReprIs handlerRepr [levelText]

/-! ### StreamHandler -/

/-- What Handler does, then the stream; for None, or none given, the `sys.stderr` of now -/
def StreamInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "Handler.__init__(_)" [a.1]; if W.isNone (a.2.getD W.none) = true then after e := W.call "sys.stderr" []; Go h (W.setattr "stream" a.1 e) s k else Go h (W.setattr "stream" a.1 (a.2.getD W.none)) s k
theorem streamInit_only : Only (fun a s R => StreamInitIs W a s (Ret R) (Err R)) (streamInit W) := by same StreamInitIs streamInit []
/-- With the lock of the handler, a true stream that has `flush` is flushed. -/
def StreamFlushIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" a; Within W h l s k fun _ s k h => after t := W.attr "stream" a; after b := W.truth t; if b = true then
      after t := W.attr "stream" a; after b := W.test "hasattr(_, 'flush')" [t]; if b = true then (after t := W.attr "stream" a; then! W.call "_.flush()" [t]; gives ()) else gives ()
    else gives ()
theorem streamFlush_only : Only (fun a s R => StreamFlushIs W a s (Ret R) (Err R)) (streamFlush W) := by same StreamFlushIs streamFlush []
/-- The formatted record and the terminator go to the stream in one `write`, then the handler flushes. A RecursionError goes on, any other Exception goes to `handleError` with the record, and an exception that is no Exception goes on. -/
def StreamEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let bad : O → U → Prop := fun e s => if W.isExc "RecursionError" e = true then h e s else if W.isExc "Exception" e = true then (then! W.call "_.handleError(_)" [self, r]; gives ()) else h e s
  Go bad (W.call "_.format(_)" [self, r]) s fun m s => Go bad (W.attr "stream" self) s fun st s => Go bad (W.attr "terminator" self) s fun t s => Go bad (W.call "_ + _" [m, t]) s fun m s =>
  Go bad (W.call "_.write(_)" [st, m]) s fun _ s => Go bad (W.call "_.flush()" [self]) s fun _ s => gives ()
theorem streamEmit_only : Only (fun a s R => StreamEmitIs W a s (Ret R) (Err R)) (streamEmit W) := by same StreamEmitIs streamEmit []
/-- None for the stream that is there. For another one: with the lock, the handler flushes and gets the new stream; the old one is the result. After an exception of the flush the old stream stays. -/
def SetStreamIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, st) := a
  after o := W.attr "stream" self; if W.same st o = true then gives W.none else
  after o := W.attr "stream" self; after l := W.attr "lock" self; Within W h l s (fun (_ : Unit) s => gives o) fun _ s k h => then! W.call "_.flush()" [self]; Go h (W.setattr "stream" self st) s k
theorem setStream_only : Only (fun a s R => SetStreamIs W a s (Ret R) (Err R)) (setStream W) := by same SetStreamIs setStream []
/-- `<ClassName name (LEVEL)>` with the `str` of the name of the stream; `<ClassName (LEVEL)>` for a stream without one, or with an empty one -/
def StreamReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  LevelText W h a s fun l s => after t := W.attr "stream" a; after n := W.call "getattr(_, 'name', '')" [t]; after n := W.call "str(_)" [n];
  let rest (n : O) (s : U) : Prop := ClassName W h a s fun c s => after c := W.text c; after n := W.text n; after l := W.text l; gives (W.str (cs "<" ++ c ++ cs " " ++ n ++ cs "(" ++ l ++ cs ")>"))
  after b := W.truth n; if b = true then Go h (W.call "_ += _" [n, W.s " "]) s rest else rest n s
theorem streamRepr_only : Only (fun a s R => StreamReprIs W a s (Ret R) (Err R)) (streamRepr W) := by same StreamReprIs streamRepr [levelText]

/-! ### FileHandler -/

/-- `baseFilename` is the absolute path of the file name (`os.fspath` first). The mode is `a` if none is given. For a mode without `b` the encoding goes through `io.text_encoding`. The built-in `open` is kept. With a true `delay` there is no stream
yet; else the file is opened and only then the handler set up, with the stream, so a file that cannot be opened leaves no handler. -/
def FileInitIs (a : O × FileArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  let mode := a.mode.getD (W.s "a")
  let rest (s : U) : Prop := put "errors" self (a.errors.getD W.none); put "delay" self (a.delay.getD (W.bool false)); put "_builtin_open" self (W.glob "open");
    after b := W.truth (a.delay.getD (W.bool false)); if b = true then (then! W.call "Handler.__init__(_)" [self]; Go h (W.setattr "stream" self W.none) s k) else
    after t := W.call "_._open()" [self]; then! W.call "StreamHandler.__init__(_, _)" [self, t]; gives ()
  after f := W.call "os.fspath(_)" [a.filename]; after p := W.call "os.path.abspath(_)" [f]; put "baseFilename" self p; put "mode" self mode; put "encoding" self (a.encoding.getD W.none);
  after b := W.test "_ in _" [W.s "b", mode]; if b = false then (after e := W.call "io.text_encoding(_)" [a.encoding.getD W.none]; put "encoding" self e; rest s) else rest s
theorem fileInit_only : Only (fun a s R => FileInitIs W a s (Ret R) (Err R)) (fileInit W) := by same FileInitIs fileInit []
/-- A true stream is flushed; then, also after an exception of that, the handler has no stream, and the stream is closed if it can be. The last exception is the one that goes on. -/
def DropStreamIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  let drop (s : U) (k : U → Prop) : Prop := after t := W.attr "stream" self; put "stream" self W.none; after b := W.test "hasattr(_, 'close')" [t]; if b = true then (then! W.call "_.close()" [t]; k s) else k s
  after t := W.attr "stream" self; after b := W.truth t; if b = true then Go (fun e s => drop s (h e)) (W.call "_.flush()" [self]) s fun _ s => drop s k else k s
theorem dropStream_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (dropStream W self s) k h ↔ DropStreamIs W h self s (k ()) := by unfold dropStream DropStreamIs; push []
/-- With the lock of the handler: the stream is flushed and closed, and in each case what Handler does at its end is done. -/
def FileCloseIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "lock" a; Within W h l s k fun _ s k h => DropStreamIs W (fun e s => then! W.call "StreamHandler.close(_)" [a]; h e s) a s fun s => then! W.call "StreamHandler.close(_)" [a]; gives ()
theorem fileClose_only : Only (fun a s R => FileCloseIs W a s (Ret R) (Err R)) (fileClose W) := by same FileCloseIs fileClose [dropStream_is]
/-- What the kept `open` gives for the path, the mode, the encoding and the errors of the handler -/
def FileOpenIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after f := W.attr "_builtin_open" a; after p := W.attr "baseFilename" a; after m := W.attr "mode" a; after e := W.attr "encoding" a; after r := W.attr "errors" a; Go h (W.call "_(_, _, encoding=_, errors=_)" [f, p, m, e, r]) s k
theorem fileOpen_only : Only (fun a s R => FileOpenIs W a s (Ret R) (Err R)) (fileOpen W) := by same FileOpenIs fileOpen []
/-- Without a stream the file is opened, unless the mode is `w` and the handler is closed; an Exception of that goes to `handleError` with the record, and nothing is written. Then the record is written as StreamHandler does if there is a true stream
now; without one it is dropped. -/
def FileEmitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, r) := a
  let go (s : U) : Prop := after t := W.attr "stream" self; after b := W.truth t; if b = true then (then! W.call "StreamHandler.emit(_, _)" [self, r]; gives ()) else gives ()
  let bad := Exc W "Exception" (fun _ s => then! W.call "_.handleError(_)" [self, r]; gives ()) h
  let fresh (s : U) : Prop := Go bad (W.call "_._open()" [self]) s fun t s => Go bad (W.setattr "stream" self t) s fun _ s => go s
  after t := W.attr "stream" self; if W.isNone t = true then
    after m := W.attr "mode" self; after b := W.test "_ != _" [m, W.s "w"]; if b = true then fresh s else
    after c := W.attr "_closed" self; after b := W.truth c; if (!b) = true then fresh s else go s
  else go s
theorem fileEmit_only : Only (fun a s R => FileEmitIs W a s (Ret R) (Err R)) (fileEmit W) := by same FileEmitIs fileEmit []
/-- `<ClassName path (LEVEL)>` with the absolute path -/
def FileReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  LevelText W h a s fun l s => ClassName W h a s fun c s => after c := W.text c; after f := W.attr "baseFilename" a; after f := W.text f; after l := W.text l; gives (W.str (cs "<" ++ c ++ cs " " ++ f ++ cs " (" ++ l ++ cs ")>"))
theorem fileRepr_only : Only (fun a s R => FileReprIs W a s (Ret R) (Err R)) (fileRepr W) := by same FileReprIs fileRepr [levelText]
/-- What Handler (not StreamHandler) does with the level, 0 if none is given; no stream is set. -/
def StderrInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "Handler.__init__(_, _)" [a.1, a.2.getD (W.int 0)]; gives ()
theorem stderrInit_only : Only (fun a s R => StderrInitIs W a s (Ret R) (Err R)) (stderrInit W) := by same StderrInitIs stderrInit []
/-- The `sys.stderr` of now; the handler is not looked at. -/
def StderrStreamIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "sys.stderr" []) s k
theorem stderrStream_only : Only (fun a s R => StderrStreamIs W a s (Ret R) (Err R)) (stderrStream W) := by same StderrStreamIs stderrStream []

/-! ### shutdown and NullHandler -/

/-- `acquire`; `flush`, unless the handler has a false `flushOnClose`; `close`. An OSError or ValueError of these is dropped. `release` in each case, also if `acquire` raised. -/
def ShutOneIs (h : O → U → Prop) (x : O) (s : U) (k : U → Prop) : Prop :=
  let free (s : U) (k : U → Prop) : Prop := then! W.call "_.release()" [x]; k s
  let bad : O → U → Prop := ExcAny W ["OSError", "ValueError"] (fun _ s => free s k) fun e s => free s (h e)
  let last (s : U) : Prop := Go bad (W.call "_.close()" [x]) s fun _ s => free s k
  Go bad (W.call "_.acquire()" [x]) s fun _ s => Go bad (W.call "getattr(_, 'flushOnClose', True)" [x]) s fun b s => Go bad (W.truth b) s fun b s => if b = true then Go bad (W.call "_.flush()" [x]) s fun _ s => last s else last s
theorem shutOne_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (shutOne W x s) k h ↔ ShutOneIs W h x s (k ()) := by unfold shutOne ShutOneIs; push []
/-- From the last to the first reference of a copy of the list (that of the module if none is given): a handler that is still there is shut down. Any exception, also a KeyboardInterrupt, goes on if `raiseExceptions` is true, and then the rest is
not shut down; else it is dropped. -/
def ShutdownIs (n : Nat) (a : Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_[:]" [a.getD (W.glob "_handlerList")]; after l := W.call "reversed(_)" [l]; Over W h n l () (fun _ wr s k =>
    let any : O → U → Prop := fun e s => now? b := "raiseExceptions"; if b = true then h e s else gives ()
    Go any (W.call "_()" [wr]) s fun x s => Go any (W.truth x) s fun b s => if b = true then ShutOneIs W any x s fun s => gives () else gives ()) s k
theorem shutdown_only (n : Nat) : Only (fun a s R => ShutdownIs W n a s (Ret R) (Err R)) (shutdown W n) := by same ShutdownIs shutdown [shutOne_is]
/-- None for all arguments, which are not looked at: no filter, no lock, no output. The body is constant. -/
def NullDoIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives W.none
theorem nullDo_only : Only (fun a s R => NullDoIs W a s (Ret R) (Err R)) (nullDo W) := by same NullDoIs nullDo []
/-- The lock is None. -/
def NullLockIs (a : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.setattr "lock" a W.none) s k
theorem nullLock_only : Only (fun a s R => NullLockIs W a s (Ret R) (Err R)) (nullLock W) := by same NullLockIs nullLock []
theorem nullFork_only : Only (fun a s R => EmptyIs a s (Ret R) (Err R)) (nullFork : O → M U O Unit) := by same EmptyIs nullFork []
end
end PyLean.TextLibs.Lg
