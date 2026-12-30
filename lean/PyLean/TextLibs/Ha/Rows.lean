import PyLean.TextLibs.Ha.Malloc
import PyLean.TextLibs.Ha.Rest
import PyLean.TextLibs.Cs.WrongProxy

/-! Lib/multiprocessing/heap.py: the laws of each method of Heap in one statement, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-! ### The statements -/
def NewArenaRow (p : Env → Int → Heap → Rz Blk) : Prop := ∀ env, Paged env → ∀ size h r, p env size h = r ↔ NewArenaAt env size h r
theorem newArenaRow : NewArenaRow newArena := fun _ pg size h r => newArena_iff pg size h r
/-- On tables that hold the free blocks F, with the arena as one free block, one that has no block in use and is in the list: it is gone from all of them. -/
def DiscardShows (p : Arena → Heap → Rz Unit) : Prop := ∀ a h F, 4194304 ≤ a.size → h.allocated a = some [] → Shows h F → Good F → ⟨a, 0, a.size⟩ ∈ F → a ∈ h.arenas →
  ∃ h', p a h = (.ok (), h') ∧ Shows h' (F.erase ⟨a, 0, a.size⟩) ∧ h'.arenas = h.arenas.erase a ∧ h'.allocated = h.allocated.del a ∧ Kept h h' ∧ h'.size = h.size ∧ h'.asked = h.asked
def DiscardRow (p : Arena → Heap → Rz Unit) : Prop := (∀ a h r, p a h = r ↔ DiscardAt a h r) ∧ DiscardShows p
theorem discardRow : DiscardRow discardArena := ⟨discard_iff, fun a h F z e s g m i => (((discard_law a h).2 z).2.2 e).2.2.2 F s g m i⟩
/-- On tables that hold the free blocks F, one of which has at least size bytes: a shortest such is given, of these the one that became free last, and it is gone from the tables. -/
def MallocFits (p : Env → Int → Heap → Rz Blk) : Prop := ∀ env size h F, Shows h F → Good F → (∃ c ∈ F, size ≤ c.stop - c.start) →
  ∃ b h', p env size h = (.ok b, h') ∧ b ∈ F ∧ size ≤ b.stop - b.start ∧ (∀ c ∈ F, size ≤ c.stop - c.start → b.stop - b.start ≤ c.stop - c.start) ∧ (∃ F₁ F₂, F = F₁ ++ b :: F₂ ∧ ∀ c ∈ F₂, c.stop - c.start ≠ b.stop - b.start) ∧ SameRest h h' ∧ Shows h' (F.erase b)
def MallocInRow (p : Env → Int → Heap → Rz Blk) : Prop := (∀ env, Paged env → ∀ size h r, p env size h = r ↔ MallocInAt env size h r) ∧ MallocFits p
theorem mallocInRow : MallocInRow mallocIn := ⟨fun _ pg size h r => mallocIn_iff pg size h r, fun env size h F s g e => (mallocIn_shows env size h F s g).2 e⟩
def AddFreeRow (p : Blk → Heap → Rz Unit) : Prop := (∀ b h r, p b h = r ↔ AddFreeAt b h r) ∧ AddFreeShows p
theorem addFreeRow : AddFreeRow addFree := ⟨addFree_iff, addFree_shows⟩
def AbsorbRow (p : Blk → Heap → Rz (Int × Int)) : Prop := (∀ b h r, p b h = r ↔ AbsorbAt b h r) ∧ AbsorbShows p
theorem absorbRow : AbsorbRow absorb := ⟨absorb_iff, absorb_shows⟩
def RemoveRow (p : Blk → Heap → Rz Unit) : Prop := ∀ b h r, p b h = r ↔ RemoveAt b h r
theorem removeRow : RemoveRow removeAllocated := remove_iff
def PendingRow (p : Heap → Rz Unit) : Prop := (∀ h r, p h = r ↔ PendingAt h r) ∧ PendingUsed p
theorem pendingRow : PendingRow freePending := ⟨pending_iff, pending_used⟩
def FreeRow (p : Env → Item → Heap → Rz Unit) : Prop := (∀ env i h r, p env i h = r ↔ FreeAt env i h r) ∧ FreeUsed p
theorem freeRow : FreeRow free := ⟨free_iff, free_used⟩
def MallocRow (p : Env → V → Heap → Option (Rz Blk)) : Prop := (∀ env, Paged env → ∀ v h r, p env v h = r ↔ MallocAt env v h r) ∧ MallocUsed p
theorem mallocRow : MallocRow malloc := ⟨fun _ pg v h r => malloc_iff pg v h r, malloc_used⟩

/-- Heap.__init__ and _roundup -/
def HeapStart : Prop := InitLaw init ∧ RoundupLaw roundup
theorem heapStart : HeapStart := ⟨init_law, roundup_law⟩
/-- _new_arena and _discard_arena -/
def HeapArenas : Prop := NewArenaRow newArena ∧ DiscardRow discardArena
theorem heapArenas : HeapArenas := ⟨newArenaRow, discardRow⟩
/-- _malloc, _add_free_block, _absorb and _remove_allocated_block -/
def HeapBlocks : Prop := MallocInRow mallocIn ∧ AddFreeRow addFree ∧ AbsorbRow absorb ∧ RemoveRow removeAllocated
theorem heapBlocks : HeapBlocks := ⟨mallocInRow, addFreeRow, absorbRow, removeRow⟩
/-- _free_pending_blocks and free -/
def HeapFree : Prop := PendingRow freePending ∧ FreeRow free
theorem heapFree : HeapFree := ⟨pendingRow, freeRow⟩
/-- malloc, and free behind it -/
def HeapMalloc : Prop := MallocRow malloc ∧ RoundTrip malloc free
theorem heapMalloc : HeapMalloc := ⟨mallocRow, round_trip⟩
/-- Arena.__init__, _choose_dir, reduce_arena and rebuild_arena -/
def ArenaHere : Prop := Law ArenaInitAt arenaInit ∧ Law ChooseDirAt chooseDir ∧ Law ReduceArenaAt reduceArena ∧ Law RebuildArenaAt rebuildArena
theorem arenaHere : ArenaHere := ⟨fun _ _ _ _ => arenaInit_iff, fun _ _ _ _ => chooseDir_iff, fun _ _ _ _ => reduceArena_iff, fun _ _ _ _ => rebuildArena_iff⟩
/-- BufferWrapper.__init__ and create_memoryview -/
def WrapperHere : Prop := Law WrapInitAt wrapInit ∧ Law WrapViewAt wrapView
theorem wrapperHere : WrapperHere := ⟨fun _ _ _ _ => wrapInit_iff, fun _ _ _ _ => wrapView_iff⟩

/-! ### Heaps for the examples -/
def tb {α β : Type} [DecidableEq α] (l : List (α × β)) : Tab α β := l.foldr (fun p t => t.set p.1 p.2) fun _ => none
def aA : Arena := ⟨1, 32⟩
def aB : Arena := ⟨2, 4194304⟩
def b0 : Blk := ⟨aA, 0, 8⟩
def b1 : Blk := ⟨aA, 8, 16⟩
def b2 : Blk := ⟨aA, 16, 24⟩
def b3 : Blk := ⟨aA, 24, 32⟩
def bB : Blk := ⟨aB, 0, 4194304⟩
/-- 0-8 and 16-24 are free, 8-16 and 24-32 are in use. -/
def hA : Heap := { lastpid := 7, size := 4096, lengths := [8], lenToSeq := tb [(8, [b0, b2])], startTo := tb [((aA, 0), b0), ((aA, 16), b2)], stopTo := tb [((aA, 8), b0), ((aA, 24), b2)], allocated := tb [(aA, [(8, 16), (24, 32)])], arenas := [aA] }
/-- All of an arena of 4 MB is free. -/
def hB : Heap := { lastpid := 7, size := 4194304, lengths := [4194304], lenToSeq := tb [(4194304, [bB])], startTo := tb [((aB, 0), bB)], stopTo := tb [((aB, 4194304), bB)], allocated := tb [(aB, [])], arenas := [aB] }
def e7 : Env := { pid := 7, make := .ok 3 }
theorem e7_paged : Paged e7 := ⟨12, by decide⟩
deriving instance DecidableEq for Except
/-- What of an outcome is looked at: all lists and numbers, and the tables at the places of the examples -/
structure Look (α : Type) where
  r : Except Exc α
  ints : List Int
  lengths : List Int
  arenas : List Arena
  pending : List Item
  asked : List Asked
  locked : Bool
  seqs : List (Option (List Blk))
  ends : List (Option Blk)
  used : List (Option (List (Int × Int)))
deriving DecidableEq
def look {α : Type} (r : Rz α) : Look α := ⟨r.1, [r.2.lastpid, r.2.size, r.2.mallocs, r.2.frees], r.2.lengths, r.2.arenas, r.2.pending, r.2.asked, r.2.locked, [8, 16, 24, 32, 4080, 4088, 4194304].map r.2.lenToSeq,
  [(aA, 0), (aA, 8), (aA, 16), (aA, 24), (aB, 0)].map r.2.startTo ++ [(aA, 8), (aA, 16), (aA, 24), (aA, 32), (aB, 4194304)].map r.2.stopTo, [aA, aB, ⟨3, 4096⟩].map r.2.allocated⟩
theorem only {α β : Type} {At : β → Prop} {x y : β} (f : β → α) (h : ∀ r, y = r ↔ At r) (l : ∀ r, x = r ↔ At r) (n : f x ≠ f y) : False := n (congrArg f ((l y).2 ((h y).1 rfl)))
def IsEq {α : Type} [DecidableEq α] (a b : α) : Bool := decide (a = b)
macro "unlike" : term => `(by decide +kernel)

/-! ### __init__, _roundup -/
theorem init_wrong1 : ¬InitLaw (fun env s => init env (some (dflt s 0))) := fun l => absurd ((l e7 none).2.2.2.1 rfl) (by decide)
theorem init_wrong2 : ¬InitLaw (fun env s => { init env s with lastpid := 0 }) := fun l => absurd (l e7 none).1 (by decide)
theorem init_wrong3 : ¬InitLaw (fun env _ => init env none) := fun l => absurd ((l e7 (some 5)).2.2.1 5 rfl) (by decide)
theorem init_wrong4 : ¬InitLaw (fun env s => { init env s with locked := true }) := fun l => absurd (l e7 none).2.1 (by decide)
/-- Down, not up -/
theorem roundup_wrong1 : ¬RoundupLaw (fun n a => n / a * a) := fun l => absurd (l 5 3) (by decide)
/-- One more for a multiple -/
theorem roundup_wrong2 : ¬RoundupLaw (fun n a => (n / a + 1) * a) := fun l => absurd (l 8 3) (by decide)
theorem roundup_wrong3 : ¬RoundupLaw (fun n a => n + (a - 1)) := fun l => absurd (l 5 3) (by decide)
theorem roundup_wrong4 : ¬RoundupLaw (fun n _ => roundup n 8) := fun l => absurd (l 5 12) (by decide +kernel)

/-! ### _new_arena, _discard_arena -/
theorem newArena_wrong1 : ¬NewArenaRow (fun env n h => let r := newArena env n h; (r.1, { r.2 with size := h.size })) := fun l => only look (newArenaRow e7 e7_paged 8 hA) (l e7 e7_paged 8 hA) unlike
/-- self._size is not looked at. -/
theorem newArena_wrong2 : ¬NewArenaRow (fun env n h => let r := newArena env n { h with size := n }; (r.1, { r.2 with size := h.size * 2 })) := fun l => only look (newArenaRow e7 e7_paged 8 { hA with size := 8192 }) (l e7 e7_paged 8 _) unlike
/-- The size is doubled at 4 MB too. -/
theorem newArena_wrong3 : ¬NewArenaRow (fun env n h => let r := newArena env n h; (r.1, { r.2 with size := h.size * 2 })) := fun l => only look (newArenaRow e7 e7_paged 8 hB) (l e7 e7_paged 8 hB) unlike
theorem newArena_wrong4 : ¬NewArenaRow (fun env n h => newArena { env with info := none } n h) := fun l => only look (newArenaRow { e7 with info := some badShape } e7_paged 8 hA) (l { e7 with info := some badShape } e7_paged 8 hA) unlike
/-- The arena is not kept in _arenas. -/
theorem newArena_wrong5 : ¬NewArenaRow (fun env n h => let r := newArena env n h; (r.1, { r.2 with arenas := h.arenas })) := fun l => only look (newArenaRow e7 e7_paged 8 hA) (l e7 e7_paged 8 hA) unlike
theorem discard_wrong1 : ¬DiscardRow (fun _ h => (.ok (), h)) := fun l => only look (discard_iff aB hB) (l.1 aB hB) unlike
/-- An arena of exactly 4 MB is kept. -/
theorem discard_wrong2 : ¬DiscardRow (fun a h => if a.size ≤ 4194304 then (.ok (), h) else discardArena a h) := fun l => only look (discard_iff aB hB) (l.1 aB hB) unlike
theorem discard_wrong3 : ¬DiscardRow (fun a h => let r := discardArena a h; (r.1, { r.2 with arenas := h.arenas })) := fun l => only look (discard_iff aB hB) (l.1 aB hB) unlike
/-- No AssertionError for an arena with blocks in use -/
theorem discard_wrong4 : ¬DiscardRow (fun a h => discardArena a { h with allocated := h.allocated.set a [] }) := fun l => only look (discard_iff aB { hB with allocated := tb [(aB, [(0, 8)])] }) (l.1 aB _) unlike
theorem discard_wrong5 : ¬DiscardRow (fun a h => let r := discardArena a h; (r.1, { r.2 with lengths := h.lengths })) := fun l => only look (discard_iff aB hB) (l.1 aB hB) unlike

/-! ### _malloc, _add_free_block, _absorb, _remove_allocated_block -/
/-- The first block of the list in the place of the last -/
theorem mallocIn_wrong1 : ¬MallocInRow (fun env n h => mallocIn env n { h with lenToSeq := fun k => (h.lenToSeq k).map List.reverse }) := fun l => only look (mallocInRow.1 e7 e7_paged 8 hA) (l.1 e7 e7_paged 8 hA) unlike
/-- A block of just the wanted length is not taken. -/
theorem mallocIn_wrong2 : ¬MallocInRow (fun env n h => mallocIn env (n + 1) h) := fun l => only look (mallocInRow.1 e7 e7_paged 8 hA) (l.1 e7 e7_paged 8 hA) unlike
theorem mallocIn_wrong3 : ¬MallocInRow (fun env n h => let r := mallocIn env n h; (r.1, { r.2 with stopTo := h.stopTo })) := fun l => only look (mallocInRow.1 e7 e7_paged 8 hA) (l.1 e7 e7_paged 8 hA) unlike
/-- An empty list and its length stay. -/
theorem mallocIn_wrong4 : ¬MallocInRow (fun env n h => let r := mallocIn env n h; (r.1, { r.2 with lengths := h.lengths })) := fun l => only look (mallocInRow.1 e7 e7_paged 8 hB) (l.1 e7 e7_paged 8 hB) unlike
theorem mallocIn_wrong5 : ¬MallocInRow newArena := fun l => only look (mallocInRow.1 e7 e7_paged 8 hA) (l.1 e7 e7_paged 8 hA) unlike
/-- The block before is not joined. -/
theorem addFree_wrong1 : ¬AddFreeRow (fun b h => (rightEdge b h).bind fun e h => (.ok (), insertFree ⟨b.arena, b.start, e⟩ h)) := fun l => only look (addFree_iff b1 hA) (l.1 b1 hA) unlike
/-- The block behind is not joined. -/
theorem addFree_wrong2 : ¬AddFreeRow (fun b h => (leftEdge b h).bind fun s h => (.ok (), insertFree ⟨b.arena, s, b.stop⟩ h)) := fun l => only look (addFree_iff b1 hA) (l.1 b1 hA) unlike
/-- An exception of _absorb() goes no further. -/
theorem addFree_wrong3 : ¬AddFreeRow (fun b h => (.ok (), (addFree b h).2)) := fun l => only look (addFree_iff b1 { hA with startTo := fun _ => none }) (l.1 b1 _) unlike
theorem addFree_wrong4 : ¬AddFreeRow (fun b h => let r := addFree b h; (r.1, { r.2 with stopTo := h.stopTo })) := fun l => only look (addFree_iff b3 { hA with stopTo := tb [((aA, 8), b0)] }) (l.1 b3 _) unlike
/-- The new length does not come to _lengths. -/
theorem addFree_wrong5 : ¬AddFreeRow (fun b h => let r := addFree b h; (r.1, { r.2 with lengths := h.lengths })) := fun l => only look (addFree_iff b1 hA) (l.1 b1 hA) unlike
theorem absorb_wrong1 : ¬AbsorbRow (fun b h => (absorb b h).bind fun p h => (.ok (p.2, p.1), h)) := fun l => only look (absorb_iff b0 hA) (l.1 b0 hA) unlike
theorem absorb_wrong2 : ¬AbsorbRow (fun b h => let r := absorb b h; (r.1, { r.2 with lenToSeq := h.lenToSeq })) := fun l => only look (absorb_iff b0 hA) (l.1 b0 hA) unlike
/-- A block that is not free is no error. -/
theorem absorb_wrong3 : ¬AbsorbRow (fun b h => if h.startTo (b.arena, b.start) = none then (.ok (b.start, b.stop), h) else absorb b h) := fun l => only look (absorb_iff b1 hA) (l.1 b1 hA) unlike
theorem absorb_wrong4 : ¬AbsorbRow (fun b h => let r := absorb b h; (r.1, { r.2 with startTo := h.startTo })) := fun l => only look (absorb_iff b0 hA) (l.1 b0 hA) unlike
/-- `discard` in the place of `remove` -/
theorem remove_wrong1 : ¬RemoveRow (fun b h => (.ok (), (removeAllocated b h).2)) := fun l => only look (remove_iff b0 hA) (l b0 hA) unlike
/-- The arena is never given up. -/
theorem remove_wrong2 : ¬RemoveRow (fun b h => if (b.start, b.stop) ∈ (h.allocated b.arena).getD [] then (.ok (), { h with allocated := h.allocated.set b.arena (((h.allocated b.arena).getD []).erase (b.start, b.stop)) }) else removeAllocated b h) :=
  fun l => only look (remove_iff bB { hB with allocated := tb [(aB, [(0, 4194304)])] }) (l bB _) unlike
/-- An arena without a set stays without one. -/
theorem remove_wrong3 : ¬RemoveRow (fun b h => if h.allocated b.arena = none then (.error (.pair b.start b.stop), h) else removeAllocated b h) := fun l => only look (remove_iff b0 { hA with allocated := fun _ => none }) (l b0 _) unlike
/-- The arena is given up while it has other blocks in use. -/
theorem remove_wrong4 : ¬RemoveRow (fun b h => (removeAllocated b h).bind fun _ h => discardArena b.arena h) := fun l => only look (remove_iff ⟨aB, 0, 8⟩ { hB with allocated := tb [(aB, [(0, 8), (8, 16)])] }) (l ⟨aB, 0, 8⟩ _) unlike

/-! ### _free_pending_blocks, free -/
def hP : Heap := { hA with pending := [.blk b1, .blk b3] }
/-- A pending block that is not in use -/
def hQ : Heap := { hA with pending := [.blk b3, .blk ⟨aA, 0, 32⟩] }
/-- From the front -/
theorem pending_wrong1 : ¬PendingRow (fun h => freePending { h with pending := h.pending.reverse }) := fun l => only look (pending_iff hQ) (l.1 hQ) unlike
/-- One block only -/
theorem pending_wrong2 : ¬PendingRow (freePendingN 1) := fun l => only look (pending_iff hP) (l.1 hP) unlike
theorem pending_wrong3 : ¬PendingRow (fun h => (.ok (), (freePending h).2)) := fun l => only look (pending_iff hQ) (l.1 hQ) unlike
/-- The list is emptied, and nothing is made free. -/
theorem pending_wrong4 : ¬PendingRow (fun h => (.ok (), { h with pending := [] })) := fun l => only look (pending_iff hP) (l.1 hP) unlike
theorem free_wrong1 : ¬FreeRow (fun env i h => free { env with pid := h.lastpid } i h) := fun l => only look (free_iff { e7 with pid := 8 } (.blk b1) hA) (l.1 { e7 with pid := 8 } (.blk b1) hA) unlike
theorem free_wrong2 : ¬FreeRow (fun env i h => let r := free env i h; (r.1, { r.2 with frees := h.frees })) := fun l => only look (free_iff e7 (.blk b1) hA) (l.1 e7 (.blk b1) hA) unlike
/-- The lock stays taken behind an exception. -/
theorem free_wrong3 : ¬FreeRow (fun env i h => match free env i h with | (.error e, g) => (.error e, { g with locked := true }) | r => r) := fun l => only look (free_iff e7 (.other .none) hA) (l.1 e7 (.other .none) hA) unlike
/-- A lock that is held is not heeded. -/
theorem free_wrong4 : ¬FreeRow (fun env i h => free env i { h with locked := false }) := fun l => only look (free_iff e7 (.blk b1) { hA with locked := true }) (l.1 e7 (.blk b1) { hA with locked := true }) unlike
/-- The pending blocks are left where they are. -/
theorem free_wrong5 : ¬FreeRow (fun env i h => let r := free env i { h with pending := [] }; (r.1, { r.2 with pending := h.pending })) := fun l => only look (free_iff e7 (.blk b1) { hA with pending := [.blk b3] }) (l.1 e7 (.blk b1) { hA with pending := [.blk b3] }) unlike

/-! ### malloc -/
def seen' (r : Option (Rz Blk)) := r.map look
/-- malloc with another end: k takes the place of the lines behind the pending blocks. -/
def mallocBy (check : Env → V → Except X Unit) (k : Env → Int → Heap → Rz Blk) (env : Env) (v : V) (h : Heap) : Option (Rz Blk) := match check env v with
  | .error e => some (.error (.x e), h)
  | .ok _ => some (unlock ((freePending { h with locked := true, mallocs := h.mallocs + 1 }).bind fun _ h => match wanted v with | .error e => (.error (.x e), h) | .ok n => k env n h))
/-- Multiples of 16 -/
theorem malloc_wrong1 : ¬MallocRow (mallocBy checkSize fun env n h => carve env (roundup n 16) h) := fun l => only seen' (mallocRow.1 e7 e7_paged (.int 8) hB) (l.1 e7 e7_paged (.int 8) hB) unlike
/-- The size as it is, not rounded -/
theorem malloc_wrong2 : ¬MallocRow (mallocBy checkSize fun env n h => (carve env n h).bind fun b h => (.ok { b with stop := b.start + n }, h)) := fun l => only seen' (mallocRow.1 e7 e7_paged (.int 5) hB) (l.1 e7 e7_paged (.int 5) hB) unlike
/-- sys.maxsize itself is no OverflowError. -/
theorem malloc_wrong3 : ¬MallocRow (mallocBy (fun env v => if v = .int 9223372036854775807 then .ok () else checkSize env v) carve) := fun l => only seen' (mallocRow.1 { e7 with make := .error badShape } e7_paged (.int 9223372036854775807) hA) (l.1 { e7 with make := .error badShape } e7_paged (.int 9223372036854775807) hA) unlike
/-- The rest of the block is lost. -/
theorem malloc_wrong4 : ¬MallocRow (mallocBy checkSize fun env n h => (mallocIn env (roundup n 8) h).bind fun b h => (.ok ⟨b.arena, b.start, b.start + roundup n 8⟩, addAllocated b.arena (b.start, b.start + roundup n 8) h)) := fun l => only seen' (mallocRow.1 e7 e7_paged (.int 8) hB) (l.1 e7 e7_paged (.int 8) hB) unlike
/-- Nothing is made anew in a child process. -/
theorem malloc_wrong5 : ¬MallocRow (fun env v h => malloc env v { h with lastpid := env.pid }) := fun l => only seen' (mallocRow.1 { e7 with pid := 8 } e7_paged (.int 8) hA) (l.1 { e7 with pid := 8 } e7_paged (.int 8) hA) unlike
/-- An empty block for 0 -/
theorem malloc_wrong6 : ¬MallocRow (fun env v h => if v = .int 0 then mallocBy checkSize (fun env _ h => carve env 0 h) env v h else malloc env v h) := fun l => only seen' (mallocRow.1 e7 e7_paged (.int 0) hB) (l.1 e7 e7_paged (.int 0) hB) unlike
/-- A held lock is not waited for. -/
theorem malloc_wrong7 : ¬MallocRow (mallocBy checkSize carve) := fun l => only seen' (mallocRow.1 e7 e7_paged (.int 8) { hA with locked := true }) (l.1 e7 e7_paged (.int 8) { hA with locked := true }) unlike

/-! ### Arena -/
def aiA (f : Option V := none) : V × V × Option V := (me1, .int 4096, f)
def aiW (m : A := tuple [.int 5, st "n"]) : World := slW [("_choose_dir", .ok (mth "cd")), ("fd", int 5), ("size", int 4096)] [("cd", [txt "/d"]), ("os.getpid", [int 7]), ("tempfile.mkstemp", [m])]
theorem arenaInit_wrong1 : ¬Law ArenaInitAt (fun a => sk "os.unlink" (arenaInit a)) := refutedBy arenaInit_iff (aiA) aiW
theorem arenaInit_wrong2 : ¬Law ArenaInitAt (fun a => sk "os.ftruncate" (arenaInit a)) := refutedBy arenaInit_iff (aiA) aiW
theorem arenaInit_wrong3 : ¬Law ArenaInitAt (fun a => nk "tempfile.mkstemp" (arenaInit a)) := refutedBy arenaInit_iff (aiA) aiW
/-- The default 0 in the place of -1 -/
theorem arenaInit_wrong4 : ¬Law ArenaInitAt (fun a => arenaInit (a.1, a.2.1, some (dflt a.2.2 (.int 0)))) := refutedBy arenaInit_iff (aiA) aiW
/-- A file is made for a given fd too. -/
theorem arenaInit_wrong5 : ¬Law ArenaInitAt (fun a => arenaInit (a.1, a.2.1, none)) := refutedBy arenaInit_iff (aiA (some (.int 5))) aiW
theorem arenaInit_wrong6 : ¬Law ArenaInitAt (fun a => sk "util.Finalize" (arenaInit a)) := refutedBy arenaInit_iff (aiA) aiW
theorem arenaInit_wrong7 : ¬Law ArenaInitAt (fun a => passL "OSError" (arenaInit a)) := refutedBy arenaInit_iff (aiA) (aiW ose)
def cdA : V × V := (me1, .int 4096)
def cdW (n : Int := 1) (d : V := V.list [st "/dev/shm", st "/x"]) (r : A := o 9) : World := slW [("_dir_candidates", .ok d), ("f_bavail", int n), ("f_frsize", int 4096)] [("os.statvfs", [r]), ("util.get_temp_dir", [txt "/tmp"])]
/-- `>` in the place of `>=` -/
theorem chooseDir_wrong1 : ¬Law ChooseDirAt (fun a => match a.2 with | .int n => chooseDir (a.1, .int (n + 1)) | _ => chooseDir a) := refutedBy chooseDir_iff cdA cdW
theorem chooseDir_wrong2 : ¬Law ChooseDirAt (fun _ => fn "util.get_temp_dir") := refutedBy chooseDir_iff cdA cdW
/-- The number of free blocks alone -/
theorem chooseDir_wrong3 : ¬Law ChooseDirAt (fun a => seeA "f_frsize" (int 1) (chooseDir a)) := refutedBy chooseDir_iff cdA cdW
/-- An OSError of statvfs() is taken for a full directory. -/
theorem chooseDir_wrong4 : ¬Law ChooseDirAt (fun a => do match ← tryL (chooseDir a) ["OSError"] with | .inl _ => fn "util.get_temp_dir" | .inr v => return v) := refutedBy chooseDir_iff cdA (cdW (r := ose))
def raW (f : Int) : World := slW [("fd", int f), ("size", int 4096)] [("reduction.DupFd", [o 8])]
theorem reduceArena_wrong1 : ¬Law ReduceArenaAt (fun a => sk "reduction.DupFd" (reduceArena a)) := refutedBy reduceArena_iff me1 (raW 5)
theorem reduceArena_wrong2 : ¬Law ReduceArenaAt (fun a => passL "ValueError" (reduceArena a)) := refutedBy reduceArena_iff me1 (raW (-1))
theorem reduceArena_wrong3 : ¬Law ReduceArenaAt (fun a => andV (V.list [cls "rebuild_arena", V.list [.obj 8, .int 4096]]) (reduceArena a)) := refutedBy reduceArena_iff me1 (raW 5)
def rbA : V × V := (.int 4096, .obj 2)
def rbW : World := slW [("detach", .ok (mth "dt"))] [("dt", [int 5]), ("Arena", [o 8])]
theorem rebuildArena_wrong1 : ¬Law RebuildArenaAt (fun a => sk "dt" (rebuildArena a)) := refutedBy rebuildArena_iff rbA rbW
theorem rebuildArena_wrong2 : ¬Law RebuildArenaAt (fun a => argF "Arena" List.reverse (rebuildArena a)) := refutedBy rebuildArena_iff rbA rbW
/-- A new file: the descriptor is not passed on. -/
theorem rebuildArena_wrong3 : ¬Law RebuildArenaAt (fun a => argF "Arena" (·.take 1) (rebuildArena a)) := refutedBy rebuildArena_iff rbA rbW

/-! ### BufferWrapper -/
def wrA : V × V := (me1, .int 5)
def wrW (m : A := o 6) : World := slW [("_heap", o 4), ("malloc", .ok (mth "ma")), ("free", .ok (mth "fr"))] [("ma", [m])]
theorem wrapInit_wrong1 : ¬Law WrapInitAt (fun a => sk "util.Finalize" (wrapInit a)) := refutedBy wrapInit_iff wrA wrW
theorem wrapInit_wrong2 : ¬Law WrapInitAt (fun a => nk "util.Finalize" (wrapInit a)) := refutedBy wrapInit_iff wrA wrW
/-- The block alone, without the size that was asked for -/
theorem wrapInit_wrong3 : ¬Law WrapInitAt (fun a => setTo "_state" (.obj 6) (wrapInit a)) := refutedBy wrapInit_iff wrA wrW
theorem wrapInit_wrong4 : ¬Law WrapInitAt (fun a => passL "OSError" (wrapInit a)) := refutedBy wrapInit_iff wrA (wrW ose)
def wvW (z : Int := 5) : World := slW [("_state", tuple [V.list [.obj 3, .int 8, .int 16], .int z]), ("buffer", o 5)] [("memoryview", [o 6]), ("[]", [o 7])]
/-- All of the block, up to its stop -/
theorem wrapView_wrong1 : ¬Law WrapViewAt (fun a => argF "[]" (fun l => [l.headD .none, V.list [cls "slice", .int 8, .int 16, .none]]) (wrapView a)) := refutedBy wrapView_iff me1 wvW
theorem wrapView_wrong2 : ¬Law WrapViewAt (fun a => argF "[]" (fun l => [l.headD .none, V.list [cls "slice", .int 8, .int 5, .none]]) (wrapView a)) := refutedBy wrapView_iff me1 wvW
theorem wrapView_wrong3 : ¬Law WrapViewAt (fun a => sk "memoryview" (wrapView a)) := refutedBy wrapView_iff me1 wvW

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
