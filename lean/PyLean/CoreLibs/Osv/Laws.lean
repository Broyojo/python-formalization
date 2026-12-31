import PyLean.CoreLibs.Osv.Model
import PyLean.CoreLibs.Tva.Proofs

/-! What each of these functions of Objects/object.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Osv

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Cll (cut)

structure Fns where
  ascii : ∀ {O E S : Type}, World O E S → Option O → L E S O
  bytes : ∀ {O E S : Type}, World O E S → Option O → L E S O
  functionStr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  print : ∀ {O E S : Type}, World O E S → Option O → Nat → Int → L E S Unit
  dump : ∀ {O E S : Type}, World O E S → Option O → L E S Unit
  hashNot : ∀ {O E S : Type}, World O E S → O → L E S Int
  hash : ∀ {O E S : Type}, World O E S → O → L E S Int
  not : ∀ {O E S : Type}, World O E S → O → L E S Bool
  callable : ∀ {O E S : Type}, World O E S → Option O → S → Bool
  isAbstract : ∀ {O E S : Type}, World O E S → Option O → L E S Bool
  selfIter : ∀ {O E S : Type}, World O E S → O → L E S O
  nextNot : ∀ {O E S : Type}, World O E S → O → L E S O
  dirLocals : ∀ {O E S : Type}, World O E S → L E S O
  dirObject : ∀ {O E S : Type}, World O E S → O → L E S O
  dir : ∀ {O E S : Type}, World O E S → Option O → L E S O
  noneRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  noneNew : ∀ {O E S : Type}, World O E S → List O → List (O × O) → L E S O
  noneBool : ∀ {O E S : Type}, World O E S → O → L E S Bool
  noneHash : ∀ {O E S : Type}, World O E S → O → L E S Int
  niRepr : ∀ {O E S : Type}, World O E S → O → L E S O
  niReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  niNew : ∀ {O E S : Type}, World O E S → List O → List (O × O) → L E S O
  niBool : ∀ {O E S : Type}, World O E S → O → L E S Bool
  enter : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Bool
  leave : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  is : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Bool
  isNone : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Bool
  isTrue : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Bool
  isFalse : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Bool
  getConstant : ∀ {O E S : Type}, World O E S → Nat → L E S O
  getBorrowed : ∀ {O E S : Type}, World O E S → Nat → L E S O
  callFinalizer : ∀ {O E S : Type}, World O E S → O → L E S Unit
  fromDealloc : ∀ {O E S : Type}, World O E S → O → L E S Bool
  setImmortal : ∀ {O E S : Type}, World O E S → O → L E S Bool
def fns : Fns where
  ascii := ascii_
  bytes := bytes_
  functionStr := functionStr_
  print := print_
  dump := dump_
  hashNot := hashNot_
  hash := hash_
  not := not_
  callable := callable_
  isAbstract := isAbstract_
  selfIter := selfIter_
  nextNot := nextNot_
  dirLocals := dirLocals_
  dirObject := dirObject_
  dir := dir_
  noneRepr := noneRepr_
  noneNew := noneNew_
  noneBool := noneBool_
  noneHash := noneHash_
  niRepr := niRepr_
  niReduce := niReduce_
  niNew := niNew_
  niBool := niBool_
  enter := enter_
  leave := leave_
  is := is_
  isNone := isNone_
  isTrue := isTrue_
  isFalse := isFalse_
  getConstant := getConstant_
  getBorrowed := getBorrowed_
  callFinalizer := callFinalizer_
  fromDealloc := fromDealloc_
  setImmortal := setImmortal_

section
variable {O E S α β : Type}
/-- '0' to '9', 'a' to 'f' -/
def digit (n : Nat) : Nat := (codes "0123456789abcdef").getD n 0
/-- A character c that is not ASCII: \xNN below 256, \uNNNN below 65536, else \UNNNNNNNN, with the hexadecimal digits of c -/
def Escaped (c : Nat) (t : List Nat) : Prop := (c < 128 → t = [c]) ∧ (128 ≤ c → c < 256 → t = codes "\\x" ++ [digit (c / 16 % 16), digit (c % 16)]) ∧
  (256 ≤ c → c < 65536 → t = codes "\\u" ++ [digit (c / 4096 % 16), digit (c / 256 % 16), digit (c / 16 % 16), digit (c % 16)]) ∧
  (65536 ≤ c → t = codes "\\U" ++ [digit (c / 268435456 % 16), digit (c / 16777216 % 16), digit (c / 1048576 % 16), digit (c / 65536 % 16), digit (c / 4096 % 16), digit (c / 256 % 16), digit (c / 16 % 16), digit (c % 16)])
/-- The text of a str(), which can raise -/
def TextAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : List Nat → S → Prop) : Prop := Ask (W.strOf (some x) s) y fun r s => K (W.chars r s) s
/-- What PyObject_Print() does at its end, in each case but an exception: a write that was too short, or an error of the file, is the OSError of errno, and the file is cleared. -/
def DoneAt (W : World O E S) (fp : Nat) (short : Prop) (s : S) (y : Res E S Unit) : Prop :=
  (short ∨ W.ferror fp s = true → y = (.error (.out (W.osErr s).1), W.leave (W.clearErr fp (W.osErr s).2))) ∧ (¬(short ∨ W.ferror fp s = true) → y = (.ok (), W.leave s))
/-- PyObject_Print(v, fp, flags) -/
def PrintAt (W : World O E S) (v : Option O) (fp : Nat) (flags : Int) (s : S) (y : Res E S Unit) : Prop :=
  Ask (W.signals s) y fun _ s => Ask (W.enter " printing an object" s) y fun _ s => ∀ s1, s1 = W.clearErr fp s →
    Opt v (DoneAt W fp False (W.write fp (u8 "<nil>") s1).2 y) fun o =>
      (W.refcnt o s1 ≤ 0 → DoneAt W fp False (W.write fp (u8 ("<refcnt " ++ toString (W.refcnt o s1) ++ " at " ++ W.addr (some o) s1 ++ ">")) s1).2 y) ∧
      (0 < W.refcnt o s1 → ∀ text, (flags % 2 = 1 → text = W.strOf (some o)) → (flags % 2 = 0 → text = W.reprOf (some o)) →
        Try (text s1) (fun e s => y = (.error (.out e), W.leave s)) fun r s => Try (W.utf8 r s) (fun e s => y = (.error (.out e), W.leave s)) fun t s => DoneAt W fp ((W.write fp t s).1 = false) (W.write fp t s).2 y)
/-- The object is in the list, and this is its last place. -/
def LastAt (l : List O) (x : O) (i : Nat) : Prop := ∃ a b, l = a ++ x :: b ∧ x ∉ b ∧ i = a.length
/-- The list of the objects whose repr() runs, made when there is none -/
def GuardAt (W : World O E S) (d : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := Ask (W.dictGet d "Py_Repr" s) y fun l s => Opt l (Made (W.newList s) fun l s => Ask (W.dictSet d "Py_Repr" l s) y fun _ s => K l s) fun l => K l s
def ListedAt (W : World O E S) (l : O) (s : S) (y : Res E S O) : Prop := Ask (W.sort l s) y fun _ s => y = (.ok l, s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  /-- The repr() itself when it is ASCII, else a new str -/
  ascii : ∀ {O E S : Type} (W : World O E S) v s y, Ask (W.reprOf v s) y (fun r s => ((∀ c ∈ W.chars r s, c < 128) → y = (.ok r, s)) ∧ ((∃ c ∈ W.chars r s, 128 ≤ c) → ∀ t : Nat → List Nat, (∀ c, Escaped c (t c)) → Made (W.str ((W.chars r s).flatMap t) s) fun a s => y = (.ok a, s))) ↔ Gives (F.ascii W v) s y
  bytes : ∀ {O E S : Type} (W : World O E S) v s y, Opt v (Made (W.bytes (codes "<NULL>") s) fun r s => y = (.ok r, s)) (fun x => (W.bytesExact x s = true → y = (.ok x, s)) ∧ (W.bytesExact x s = false → Ask (W.special x "__bytes__" s) y fun f s =>
    Opt f (Ask (W.fromObject x s) y fun r s => y = (.ok r, s)) fun f => Ask (W.callNoArgs f s) y fun r s => (W.isBytes r s = true → y = (.ok r, s)) ∧ (W.isBytes r s = false → y = (.error (.new "TypeError" (W.fullName x s ++ ".__bytes__() must return a bytes, not " ++ W.fullName r s)), s)))) ↔ Gives (F.bytes W v) s y
  functionStr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, Ask (W.optAttr x "__qualname__" s) y (fun q s => Opt q (Ask (W.strOf (some x) s) y fun r s => y = (.ok r, s)) fun q => Ask (W.optAttr x "__module__" s) y fun m s =>
    ∀ Plain : S → Prop, (∀ s, Plain s ↔ TextAt W q s y fun b s => Made (W.str (b ++ codes "()") s) fun r s => y = (.ok r, s)) → (m = none ∨ m = some W.none → Plain s) ∧ ∀ m', m = some m' → m' ≠ W.none → Ask (W.neBool m' W.builtins s) y fun ne s =>
      (ne = false → Plain s) ∧ (ne = true → TextAt W m' s y fun a s => TextAt W q s y fun b s => Made (W.str (a ++ codes "." ++ b ++ codes "()") s) fun r s => y = (.ok r, s))) ↔ Gives (F.functionStr W x) s y
  print : ∀ {O E S : Type} (W : World O E S) v fp f s y, PrintAt W v fp f s y ↔ Gives (F.print W v fp f) s y
  /-- What the printing raises is dropped, and an exception that is set before stays. -/
  dump : ∀ {O E S : Type} (W : World O E S) v s y, (∀ put : String → S → S, (∀ t s, put t s = (W.write W.stderr (u8 t) s).2) → ∀ fl : S → S, fl = W.flush W.stderr →
    (W.isFreed v s = true → y = (.ok (), fl (put ("<object at " ++ W.addr v s ++ " is freed>\n") s))) ∧
    (W.isFreed v s = false → ∀ n s1, (v = none → n = 0) → (∀ o, v = some o → n = W.refcnt o s) → s1 = fl (put "object repr     : " (put ("object type name: " ++ (W.className v s).getD "NULL" ++ "\n") (put ("object type     : " ++ W.typeAddr v s ++ "\n") (fl (put ("object refcount : " ++ toString n ++ "\n") (put ("object address  : " ++ W.addr v s ++ "\n") s)))))) →
      ∃ r, PrintAt W v W.stderr 0 (W.setExc none s1) r ∧ y = (.ok (), fl (put "\n" (W.setExc (W.exc s1) (fl r.2)))))) ↔ Gives (F.dump W v) s y
  hashNot : ∀ {O E S : Type} (W : World O E S) v s y, y = (.error (.new "TypeError" ("unhashable type: '" ++ cut 200 (W.tpName v s) ++ "'")), s) ↔ Gives (F.hashNot W v) s y
  /-- A class that is not ready is made ready, once, and asked again. -/
  hash : ∀ {O E S : Type} (W : World O E S) v s y, (∀ No : S → Prop, (∀ s, No s ↔ y = (.error (.new "TypeError" ("unhashable type: '" ++ cut 200 (W.tpName v s) ++ "'")), s)) → Opt (W.hashSlot v s) ((W.isReady v s = true → No s) ∧ (W.isReady v s = false → Ask (W.ready v s) y fun _ s => Opt (W.hashSlot v s) (No s) fun f => Ask (f s) y fun n s => y = (.ok n, s)))
    fun f => Ask (f s) y fun n s => y = (.ok n, s)) ↔ Gives (F.hash W v) s y
  not : ∀ {O E S : Type} (W : World O E S) v s y, Ask (W.truth v s) y (fun b s => (b = true → y = (.ok false, s)) ∧ (b = false → y = (.ok true, s))) ↔ Gives (F.not W v) s y
  callable : ∀ {O E S : Type} (W : World O E S) v s, F.callable W v s = true ↔ ∃ x, v = some x ∧ W.hasCall x s = true
  isAbstract : ∀ {O E S : Type} (W : World O E S) v s y, Opt v (y = (.ok false, s)) (fun x => Ask (W.optAttr x "__isabstractmethod__" s) y fun a s => Opt a (y = (.ok false, s)) fun a => Ask (W.truth a s) y fun b s => y = (.ok b, s)) ↔ Gives (F.isAbstract W v) s y
  selfIter : ∀ {O E S : Type} (W : World O E S) v s y, y = (.ok v, s) ↔ Gives (F.selfIter W v) s y
  nextNot : ∀ {O E S : Type} (W : World O E S) v s y, y = (.error (.new "TypeError" ("'" ++ cut 200 (W.tpName v s) ++ "' object is not iterable")), s) ↔ Gives (F.nextNot W v) s y
  dirLocals : ∀ {O E S : Type} (W : World O E S) s y, (∀ Of : O → S → Prop, (∀ l s, Of l s ↔ Ask (W.keys l s) y fun n s => (W.isList n s = true → ListedAt W n s y) ∧ (W.isList n s = false → y = (.error (.new "TypeError" ("dir(): expected keys() of locals to be a list, not '" ++ cut 200 (W.tpName n s) ++ "'")), s))) →
    (W.hasFrame s = true → Ask (W.frameLocals s) y Of) ∧ (W.hasFrame s = false → Ask (W.mainGlobals s) y fun g s => Opt g (Ask (W.frameLocals s) y Of) fun g => Of g s)) ↔ Gives (F.dirLocals W) s y
  dirObject : ∀ {O E S : Type} (W : World O E S) v s y, Ask (W.special v "__dir__" s) y (fun f s => Opt f (y = (.error (.new "TypeError" "object does not provide __dir__"), s)) fun f => Ask (W.callNoArgs f s) y fun r s => Ask (W.seqList r s) y fun l s => ListedAt W l s y) ↔ Gives (F.dirObject W v) s y
  dir : ∀ {O E S : Type} (W : World O E S) s y, (Gives (F.dirLocals W) s y ↔ Gives (F.dir W none) s y) ∧ ∀ v, (Gives (F.dirObject W v) s y ↔ Gives (F.dir W (some v)) s y)
  noneRepr : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.str (codes "None") s) (fun r s => y = (.ok r, s)) ↔ Gives (F.noneRepr W x) s y
  noneNew : ∀ {O E S : Type} (W : World O E S) a k s y, ((a = [] ∧ k = [] → y = (.ok W.none, s)) ∧ (¬(a = [] ∧ k = []) → y = (.error (.new "TypeError" "NoneType takes no arguments"), s))) ↔ Gives (F.noneNew W a k) s y
  noneBool : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok false, s) ↔ Gives (F.noneBool W x) s y
  noneHash : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok 4238894112, s) ↔ Gives (F.noneHash W x) s y
  niRepr : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.str (codes "NotImplemented") s) (fun r s => y = (.ok r, s)) ↔ Gives (F.niRepr W x) s y
  niReduce : ∀ {O E S : Type} (W : World O E S) x s y, Made (W.str (codes "NotImplemented") s) (fun r s => y = (.ok r, s)) ↔ Gives (F.niReduce W x) s y
  niNew : ∀ {O E S : Type} (W : World O E S) a k s y, ((a = [] ∧ k = [] → y = (.ok W.notImpl, s)) ∧ (¬(a = [] ∧ k = []) → y = (.error (.new "TypeError" "NotImplementedType takes no arguments"), s))) ↔ Gives (F.niNew W a k) s y
  niBool : ∀ {O E S : Type} (W : World O E S) x s y, y = (.error (.new "TypeError" "NotImplemented should not be used in a boolean context"), s) ↔ Gives (F.niBool W x) s y
  enter : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, Opt (W.threadDict s) (y = (.ok false, s)) (fun d => GuardAt W d s y fun l s => (x ∈ W.items l s → y = (.ok true, s)) ∧ (x ∉ W.items l s → Ask (W.append l x s) y fun _ s => y = (.ok false, s))) ↔ Gives (F.enter W x) s y
  /-- Only the last place of the object is deleted; nothing is raised, and an exception that is set before stays. -/
  leave : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, (∀ End : S → Prop, (∀ t, End t ↔ y = (.ok (), W.setExc (W.exc s) t)) → ∀ s1, s1 = W.setExc none s → Opt (W.threadDict s1) (End s1) fun d => Try (W.dictGet d "Py_Repr" s1) (fun _ t => End t) fun l t => Opt l (End t) fun l =>
    (W.isList l t = false ∨ x ∉ W.items l t → End t) ∧ (W.isList l t = true → ∀ i, LastAt (W.items l t) x i → End (W.delAt l i t).2)) ↔ Gives (F.leave W x) s y
  is : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x y, F.is W x y = true ↔ x = y
  isNone : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x, F.isNone W x = true ↔ x = W.none
  isTrue : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x, F.isTrue W x = true ↔ x = W.true_
  isFalse : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x, F.isFalse W x = true ↔ x = W.false_
  getConstant : ∀ {O E S : Type} (W : World O E S) i s y, ((∀ h : i < 10, y = (.ok (match (⟨i, h⟩ : Fin 10) with | 0 => W.none | 1 => W.false_ | 2 => W.true_ | 3 => W.ellipsis | 4 => W.notImpl | 5 => W.zero | 6 => W.one | 7 => W.emptyStr | 8 => W.emptyBytes | 9 => W.emptyTuple), s)) ∧
    (10 ≤ i → y = (.error (.new "SystemError" (W.file ++ ":3475: bad argument to internal function")), s))) ↔ Gives (F.getConstant W i) s y
  getBorrowed : ∀ {O E S : Type} (W : World O E S) i s y, ((∀ h : i < 10, y = (.ok (match (⟨i, h⟩ : Fin 10) with | 0 => W.none | 1 => W.false_ | 2 => W.true_ | 3 => W.ellipsis | 4 => W.notImpl | 5 => W.zero | 6 => W.one | 7 => W.emptyStr | 8 => W.emptyBytes | 9 => W.emptyTuple), s)) ∧
    (10 ≤ i → y = (.error (.new "SystemError" (W.file ++ ":3475: bad argument to internal function")), s))) ↔ Gives (F.getBorrowed W i) s y
  /-- An object of the garbage collector is finalized once, and marked behind the call; another one at each call. -/
  callFinalizer : ∀ {O E S : Type} (W : World O E S) x s y, Opt (W.finalize x s) (y = (.ok (), s)) (fun f => (W.isGc x s = false → y = (.ok (), f s)) ∧ (W.isGc x s = true → (W.finalized x s = true → y = (.ok (), s)) ∧ (W.finalized x s = false → y = (.ok (), W.setFinalized x (f s))))) ↔ Gives (F.callFinalizer W x) s y
  fromDealloc : ∀ {O E S : Type} (W : World O E S) x s y, ((W.refcnt x s ≠ 0 → y = (.error (.new "ABORT" "PyObject_CallFinalizerFromDealloc called on object with a non-zero refcount"), s)) ∧
    (W.refcnt x s = 0 → ∀ t, Gives (F.callFinalizer W x) (W.resurrectStart x s) (.ok (), t) → y = (.ok (W.resurrectEnd x t).1, (W.resurrectEnd x t).2))) ↔ Gives (F.fromDealloc W x) s y
  /-- An object with one reference that is no str: the collector forgets it, and its count is 3221225472, unless it is immortal already. -/
  setImmortal : ∀ {O E S : Type} (W : World O E S) x s y, ((W.refcnt x s ≠ 1 ∨ W.isStr x s = true → y = (.ok false, s)) ∧ (W.refcnt x s = 1 → W.isStr x s = false → ∀ s1, (W.tracked x s = true → s1 = W.untrack x s) → (W.tracked x s = false → s1 = s) →
    (immortal (W.refcnt x s1) = true → y = (.ok true, s1)) ∧ (immortal (W.refcnt x s1) = false → y = (.ok true, W.setRefcnt x 3221225472 s1)))) ↔ Gives (F.setImmortal W x) s y
end PyLean.CoreLibs.Osv
