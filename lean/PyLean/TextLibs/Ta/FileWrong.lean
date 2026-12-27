import PyLean.TextLibs.Ta.StreamLaws

/-! Wrong functions for the file objects of Lib/tarfile.py: none fulfils the statement. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Gz (slice sliceFrom)
open PyLean.TextLibs.Sh (Only)
local macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))

/-- A step that is noted with its numbers, and fails if it is named -/
def noted {α : Type} (fails : List String) (name : String) (args : T) (a : α) : M (List T) α := fun s => if name ∈ fails then (.error (.named "OSError" name), s ++ [cs name ++ args]) else (.ok a, s ++ [cs name ++ args])
def nn (n : Int) : T := [if n < 0 then 1 else 0, n.natAbs]
def osW (fails : List String) : OsW (List T) Nat where
  openF n f m := noted fails "open" ([n] ++ nn f ++ nn m) 3
  close f := noted fails "close" (nn f) ()
  read f n := noted fails "read" (nn f ++ nn n) [7]
  write f b := noted fails "write" (nn f ++ b) 1
  rdonly := 0
  wronly := 1
  creat := 64
  trunc := 512
  binary := some 32768
def llS : Llf × List T := (some 3, [])
/-- Not emptied; other permissions; a mode that is not known as "r"; the number not kept -/
theorem llInit_wrong : (¬Only (LlInitIs (osW [])) fun a => llInit { osW [] with trunc := 0 } a.1 a.2) ∧ (¬Only (LlInitIs (osW [])) fun a => llInit { osW [] with openF := fun n f _ => (osW []).openF n f 0o644 } a.1 a.2) ∧
    (¬Only (LlInitIs (osW [])) fun a => llInit (osW []) a.1 (if a.2 = cs "w" then a.2 else cs "r")) ∧ (¬Only (LlInitIs (osW [])) fun a => do llInit (osW []) a.1 a.2; set_ fun _ => none) :=
  ⟨ko llInit_only (osW []), (1, cs "w"), (none, []), ko llInit_only (osW []), (1, cs "w"), (none, []), ko llInit_only (osW []), (1, cs "a"), (none, []), ko llInit_only (osW []), (1, cs "r"), (none, [])⟩
/-- `close` that forgets the number, that closes twice, that ignores an error; `read` of a fixed size, of all, that ignores an error; `write` that gives the rest again, that writes nothing for no bytes, that ignores an error -/
theorem ll_wrong : (¬Only (fun (_ : Unit) => Fd (osW []).close) fun _ => do llClose (osW []); set_ fun _ => none) ∧ (¬Only (fun (_ : Unit) => Fd (osW []).close) fun _ => do llClose (osW []); llClose (osW [])) ∧
    (¬Only (fun (_ : Unit) => Fd (osW ["close"]).close) fun _ => tryX (llClose (osW ["close"])) fun _ => some (pure ())) ∧
    (¬Only (fun n => Fd fun f => (osW []).read f n) fun _ => llRead (osW []) 512) ∧ (¬Only (fun n => Fd fun f => (osW []).read f n) fun n => do let a ← llRead (osW []) n; return a ++ (← llRead (osW []) n)) ∧ (¬Only (fun n => Fd fun f => (osW ["read"]).read f n) fun n => tryX (llRead (osW ["read"]) n) fun _ => some (pure [])) ∧
    (¬Only (LlWriteIs (osW [])) fun b => do llWrite (osW []) b; if 1 < b.length then llWrite (osW []) (b.drop 1)) ∧ (¬Only (LlWriteIs (osW [])) fun b => if b = [] then pure () else llWrite (osW []) b) ∧ (¬Only (LlWriteIs (osW ["write"])) fun b => tryX (llWrite (osW ["write"]) b) fun _ => some (pure ())) :=
  ⟨ko llClose_only (osW []), (), llS, ko llClose_only (osW []), (), llS, ko llClose_only (osW ["close"]), (), llS, ko llRead_only (osW []), 5, llS, ko llRead_only (osW []), 5, llS, ko llRead_only (osW ["read"]), 5, llS, ko llWrite_only (osW []), [1, 2], llS, ko llWrite_only (osW []), [], llS, ko llWrite_only (osW ["write"]), [1], llS⟩

def fw (fails : List String) : FW (List T) Nat where
  read f n := noted fails "read" ([f] ++ nn n) [31, 139, 8]
  close f := noted fails "close" [f] ()
def px : Prox Nat × List T := (⟨4, [1, 2, 3], none⟩, [])
/-- `__init__` with a block of 10240, that puts the bytes nowhere, that ignores an error; `read` that cuts to the size, that stays at the kept bytes, that asks the file at once; `close` that does nothing, that forgets the bytes, that closes twice -/
theorem proxy_wrong : (¬Only (PxInitIs (fw [])) fun f => do return ⟨f, ← (fw []).read f 10240, none⟩) ∧ (¬Only (PxInitIs (fw [])) fun f => do let _ ← (fw []).read f 512; return ⟨f, [], none⟩) ∧ (¬Only (PxInitIs (fw ["read"])) fun f => tryX (pxInit (fw ["read"]) f) fun _ => some (pure ⟨f, [], none⟩)) ∧
    (¬Only (PxCallIs (fw [])) fun n => do return (← pxCall (fw []) n).take n.toNat) ∧ (¬Only (PxCallIs (fw [])) fun n => do return (← self_).buf) ∧ (¬Only (PxCallIs (fw [])) fun n => do low ((fw []).read (← self_).fileobj n)) ∧
    (¬Only (PxCloseIs (fw [])) fun _ => pure ()) ∧ (¬Only (PxCloseIs (fw [])) fun _ => do pxClose (fw []); set_ fun p => { p with buf := [] }) ∧
    (¬Only (PxCloseIs (fw [])) fun _ => do pxClose (fw []); pxClose (fw [])) :=
  ⟨ko pxInit_only (fw []), 4, [], ko pxInit_only (fw []), 4, [], ko pxInit_only (fw ["read"]), 4, [], ko pxCall_only (fw []), 2, px, ko pxCall_only (fw []), 2, px, ko pxCall_only (fw []), 2, px, ko pxClose_only (fw []), (), px, ko pxClose_only (fw []), (), px, ko pxClose_only (fw []), (), px⟩
/-- gzip by two bytes; bzip2 by three; no old LZMA format; an unknown type as an error of the empty text -/
theorem type_wrong : (¬TypeSpec fun b => if b.take 2 = [31, 139] then cs "gz" else compType b) ∧ (¬TypeSpec fun b => if b.take 3 = [66, 90, 104] then cs "bz2" else compType b) ∧ (¬TypeSpec fun b => if b.head? = some 93 then cs "tar" else compType b) ∧ (¬TypeSpec fun b => if compType b = cs "tar" then [] else compType b) :=
  ⟨fun h => no h.2.2.2.2.2 [31, 139] (by simp) (by simp) (by simp) (by simp) (by simp), fun h => no h.2.2.2.2.2 [66, 90, 104] (by simp) (by simp) (by simp) (by simp) (by simp), fun h => no h.2.2.1 [], fun h => no h.2.2.2.2.2 [] (by simp) (by simp) (by simp) (by simp) (by simp)⟩

/-- The hole at the end missing; the holes missing; all data at the start of the member; the position at the offset -/
theorem init_wrong : (¬InitSpec (F := Nat) (N := Nat) fun f o s n b => { fifInit f o s n b with map := (fifInit f o s n b).map.filter fun x => x.data || x.stop != s }) ∧ (¬InitSpec (F := Nat) (N := Nat) fun f o s n b => { fifInit f o s n b with map := (fifInit f o s n b).map.filter (·.data) }) ∧
    (¬InitSpec (F := Nat) (N := Nat) fun f o s n b => { fifInit f o s n b with map := (fifInit f o s n b).map.map fun x => if x.data = true then { x with at_ := some o } else x }) ∧ (¬InitSpec (F := Nat) (N := Nat) fun f o s n b => { fifInit f o s n b with position := o }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, a, b⟩ := h 1 2 9 3 (some [(1, 2)]); rw [b _ rfl] at a; exact absurd a (by decide +kernel)
  · obtain ⟨m, a, b⟩ := h 1 2 9 3 (some [(1, 2)]); rw [b _ rfl] at a; exact absurd a (by decide +kernel)
  · obtain ⟨m, a, b⟩ := h 1 2 9 3 (some [(1, 2), (4, 1)]); rw [b _ rfl] at a; exact absurd a (by decide +kernel)
  · obtain ⟨m, a, b⟩ := h 1 2 9 3 none; rw [b _ rfl] at a; exact absurd a (by decide +kernel)
def sw (fails : List String) (short : Nat) : SW (List T) Nat where
  seekable f := noted fails "seekable" [f] true
  seek f n := noted fails "seek" ([f] ++ nn n) ()
  read f n := noted fails "read" ([f] ++ nn n) (List.replicate (n.toNat - short) 7)
def ff : Fif Nat Nat × List T := (fifInit 4 100 9 5 (some [(2, 3), (6, 1)]), [])
/-- `read` that goes on after a short read; that does not `seek`; that gives nothing for a hole; that forgets the position; that leaves the index -/
theorem read_wrong : (¬Only (fun n s R => ReadIs (sw [] 1) n s (Sh.Ret R) (Sh.Err R)) fun n => (fifRead { sw [] 1 with read := fun f n => do let d ← (sw [] 1).read f n; return d ++ List.replicate (n.toNat - d.length) 0 } n : FM (List T) Nat Nat B)) ∧
    (¬Only (fun n s R => ReadIs (sw [] 0) n s (Sh.Ret R) (Sh.Err R)) fun n => (fifRead { sw [] 0 with seek := fun _ _ => pure () } n : FM (List T) Nat Nat B)) ∧ (¬Only (fun n s R => ReadIs (sw [] 0) n s (Sh.Ret R) (Sh.Err R)) fun n => (do return (← fifRead (sw [] 0) n).filter (· ≠ 0) : FM (List T) Nat Nat B)) ∧
    (¬Only (fun n s R => ReadIs (sw [] 0) n s (Sh.Ret R) (Sh.Err R)) fun n => (do let p ← self_; let b ← fifRead (sw [] 0) n; set_ fun s => { s with position := p.position }; return b : FM (List T) Nat Nat B)) ∧
    (¬Only (fun n s R => ReadIs (sw [] 0) n s (Sh.Ret R) (Sh.Err R)) fun n => (do let p ← self_; let b ← fifRead (sw [] 0) n; set_ fun s => { s with index := p.index }; return b : FM (List T) Nat Nat B)) :=
  ⟨ko read_only (sw [] 1), none, ff, ko read_only (sw [] 0), none, ff, ko read_only (sw [] 0), none, ff, ko read_only (sw [] 0), some 1, ff, ko read_only (sw [] 0), none, ff⟩
/-- `readinto` that cuts the buffer; that gives the length of the buffer; that reads all -/
theorem into_wrong : (¬Only (fun (b : B) s R => ReadIs (sw [] 0) (some b.length) s (fun d => Sh.Ret R ((d.length : Int), d ++ b.drop d.length)) (Sh.Err R)) fun b => (do let r ← fifInto (sw [] 0) b; return (r.1, r.2.take r.1.toNat) : FM (List T) Nat Nat (Int × B))) ∧
    (¬Only (fun (b : B) s R => ReadIs (sw [] 0) (some b.length) s (fun d => Sh.Ret R ((d.length : Int), d ++ b.drop d.length)) (Sh.Err R)) fun b => (do let r ← fifInto (sw [] 0) b; return (b.length, r.2) : FM (List T) Nat Nat (Int × B))) ∧
    (¬Only (fun (b : B) s R => ReadIs (sw [] 0) (some b.length) s (fun d => Sh.Ret R ((d.length : Int), d ++ b.drop d.length)) (Sh.Err R)) fun b => (do let r ← fifRead (sw [] 0) none; return (min r.length b.length, r.take b.length ++ b.drop r.length) : FM (List T) Nat Nat (Int × B))) :=
  ⟨ko into_only (sw [] 0), List.replicate 12 1, ff, ko into_only (sw [] 0), List.replicate 12 1, ff, ko into_only (sw [] 0), [1], ff⟩
/-- `seek` behind the end; before the start from here; from the end with the other sign; another `whence` as 0 -/
theorem seek_wrong : (¬Only (SeekIs (U := List T) (F := Nat) (N := Nat)) fun a => if a.2 = 0 then (do set_ fun s => { s with position := max a.1 0 }; fifTell) else fifSeek a.1 a.2) ∧ (¬Only (SeekIs (U := List T) (F := Nat) (N := Nat)) fun a => if a.2 = 1 then (do set_ fun s => { s with position := min (s.position + a.1) s.size }; fifTell) else fifSeek a.1 a.2) ∧
    (¬Only (SeekIs (U := List T) (F := Nat) (N := Nat)) fun a => if a.2 = 2 then fifSeek (-a.1) 2 else fifSeek a.1 a.2) ∧ (¬Only (SeekIs (U := List T) (F := Nat) (N := Nat)) fun a => if a.2 = 1 ∨ a.2 = 2 then fifSeek a.1 a.2 else fifSeek a.1 0) :=
  ⟨ko seek_only, (20, 0), ff, ko seek_only, (-5, 1), ff, ko seek_only, (-5, 2), ff, ko seek_only, (3, 7), ff⟩
/-- For each of the simple methods, wrong ones: `tell` with the offset, the index, or that moves; `seekable` True, False, or asked twice; `close` that closes the file, that does nothing, that goes to 0; and one for each constant -/
theorem simple_wrong : (∀ g ∈ ([do let s ← self_; return s.offset + s.position, do return (← self_).index, do let s ← self_; set_ fun s => { s with position := 0 }; return s.position] : List (FM (List T) Nat Nat Int)), ¬SimpleSpec (sw [] 0) g (fifSeekable (sw [] 0)) fifClose fifFlush fifMode fifReadable fifWritable) ∧
    (∀ g ∈ ([pure true, pure false, do let _ ← fifSeekable (sw [] 0); fifSeekable (sw [] 0)] : List (FM (List T) Nat Nat Bool)), ¬SimpleSpec (sw [] 0) fifTell g fifClose fifFlush fifMode fifReadable fifWritable) ∧
    (∀ g ∈ ([pure (), do set_ fun s => { s with position := 0 }; fifClose, do fifClose; let _ ← low ((sw [] 0).seekable 4)] : List (FM (List T) Nat Nat Unit)), ¬SimpleSpec (sw [] 0) fifTell (fifSeekable (sw [] 0)) g fifFlush fifMode fifReadable fifWritable) ∧
    (¬SimpleSpec (sw [] 0) (N := Nat) fifTell (fifSeekable (sw [] 0)) fifClose fifClose fifMode fifReadable fifWritable) ∧ (¬SimpleSpec (sw [] 0) (N := Nat) fifTell (fifSeekable (sw [] 0)) fifClose fifFlush (pure (cs "r")) fifReadable fifWritable) ∧
    (¬SimpleSpec (sw [] 0) (N := Nat) fifTell (fifSeekable (sw [] 0)) fifClose fifFlush fifMode (pure false) fifWritable) ∧ (¬SimpleSpec (sw [] 0) (N := Nat) fifTell (fifSeekable (sw [] 0)) fifClose fifFlush fifMode fifReadable (pure true)) := by
  have g0 : ∀ {t k c fl m r w}, SimpleSpec (sw [] 0) (N := Nat) t k c fl m r w → k ({ ff.1 with position := 4 }, []) = fifSeekable (sw [] 0) ({ ff.1 with position := 4 }, []) := by
    intro t k c fl m r w h
    exact ((h _).2.1 _).2 (((simple_spec (sw [] 0) (N := Nat) _).2.1 _).1 rfl)
  refine ⟨?_, ?_, ?_, fun h => no (h ff).2.2.2.1, fun h => no (h ff).2.2.2.2.1, fun h => no (h ff).2.2.2.2.2.1, fun h => no (h ff).2.2.2.2.2.2⟩ <;> intro g hg h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl | rfl
  · exact no (h ({ ff.1 with position := 4 }, [])).1
  · exact no (h ({ ff.1 with position := 4 }, [])).1
  · exact no (h ({ ff.1 with position := 4 }, [])).1
  · exact no g0 h
  · exact no g0 h
  · exact no g0 h
  · exact no (h ({ ff.1 with position := 4 }, [])).2.2.1
  · exact no (h ({ ff.1 with position := 4 }, [])).2.2.1
  · exact no (h ({ ff.1 with position := 4 }, [])).2.2.1
/-- The map of a sparse member lost; the start of the archive; the reader made twice -/
theorem ex_wrong : (¬ExSpec fun b x o s n _ => exInit b x o s n none) ∧ (¬ExSpec fun b x _ s n m => exInit b x 0 s n m) ∧ (¬ExSpec fun b x o s n m => do exInit b x o s n m; exInit b x o s n m) :=
  ⟨fun h => no h (List (Fif Nat Nat)) Nat Nat (fun f s => (.ok (), s ++ [f])) 1 2 9 3 (some [(1, 2)]) [], fun h => no h (List (Fif Nat Nat)) Nat Nat (fun f s => (.ok (), s ++ [f])) 1 2 9 3 (some [(1, 2)]) [], fun h => no h (List (Fif Nat Nat)) Nat Nat (fun f s => (.ok (), s ++ [f])) 1 2 9 3 (some [(1, 2)]) []⟩
/-- For each class: a name without `repr`; no `tarinfo` (that of another member) or, with a path, no `_path`; another class -/
theorem err_wrong : (∀ g ∈ ([fun i n => { absPathErr i n with msg := cs "member " ++ n ++ cs " has an absolute path" }, fun i n => { absPathErr i n with path := some n }, fun i n => { absPathErr i n with cls := "FilterError" }] : List (Nat → T → FErr Nat)), g 1 [65] ≠ absPathErr 1 [65]) ∧
    (∀ g ∈ ([fun i n => { specialErr i n with msg := n ++ cs " is a special file" }, fun i n => { specialErr i n with path := some n }, fun i n => { specialErr i n with cls := "FilterError" }] : List (Nat → T → FErr Nat)), g 1 [65] ≠ specialErr 1 [65]) ∧
    (∀ g ∈ ([fun i n => { absLinkErr i n with msg := n ++ cs " is a link to an absolute path" }, fun i n => { absLinkErr i n with path := some n }, fun i n => { absLinkErr i n with cls := "AbsolutePathError" }] : List (Nat → T → FErr Nat)), g 1 [65] ≠ absLinkErr 1 [65]) ∧
    (∀ g ∈ ([fun i n p => outsideErr i p n, fun i n p => { outsideErr i n p with path := none }, fun i n p => { linkOutErr i n p with cls := "OutsideDestinationError" }] : List (Nat → T → T → FErr Nat)), g 1 [65] [66] ≠ outsideErr 1 [65] [66]) ∧
    (∀ g ∈ ([fun i n p => linkOutErr i p n, fun i n p => { linkOutErr i n p with path := none }, fun i n p => { outsideErr i n p with cls := "LinkOutsideDestinationError" }] : List (Nat → T → T → FErr Nat)), g 1 [65] [66] ≠ linkOutErr 1 [65] [66]) ∧
    ∀ g ∈ ([fun i n p => fallbackErr i p n, fun i n p => { fallbackErr i n p with path := none }, fun i n p => { fallbackErr i n p with cls := "FilterError" }] : List (Nat → T → T → FErr Nat)), g 1 [65] [66] ≠ fallbackErr 1 [65] [66] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro g hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl | rfl <;> decide +kernel

/-! ### The laws -/

/-- Data as if there were no holes; a `seek` that is not cut at the end; a map with the holes left out -/
theorem inFile_wrong : (¬InFileLaw (fun f o s n _ => fifInit f o s n none) step) ∧ (¬InFileLaw fifInit fun a s o => match o with | .seek p 0 => got .num ((do set_ fun s => { s with position := max p 0 }; fifTell : FM Nat Unit Unit Int) s) | o => step a s o) ∧
    ¬InFileLaw fifInit fun a s o => match o with | .read n => got .bytes (match fifRead (arcW a) n s with | (.ok b, s) => (.ok (b.filter (· ≠ 0)), s) | r => r) | o => step a s o :=
  ⟨fun h => no h [1, 2, 3] 0 3 0 (some [(1, 1)]) [.read none] (by decide) (by decide), fun h => no h [1, 2, 3] 0 3 0 none [.seek 9 0] (by decide) (by decide), fun h => no h [1, 2, 3] 0 3 0 (some [(1, 1)]) [.read none] (by decide) (by decide)⟩
/-- A `read` that is one read of the file; a `seek` that says the place asked for -/
theorem streamRead_wrong : (¬StreamReadLaw stInit fun W s o => match o with | .read n => sgot .bytes ((do let b ← aBuf; let d ← fread W (n - b.length); set_ fun x => { x with buf := some [] }; return b ++ d : SM Dev Unit Unit Unit B) s) | o => sstep W s o) ∧
    ¬StreamReadLaw stInit fun W s o => match o with | .seek p => (match sstep W s o with | (.num _, s) => (.num p, s) | r => r) | o => sstep W s o := by
  constructor
  · intro h; obtain ⟨s, a, b⟩ := h [1, 2, 3] [0] 2 9 [.read 2] (by decide) (by decide)
    rw [init_dev] at a; injection a with _ a; subst a; exact absurd b (by decide +kernel)
  · intro h; obtain ⟨s, a, b⟩ := h [1, 2, 3] [0] 2 9 [.seek 8] (by decide) (by decide)
    rw [init_dev] at a; injection a with _ a; subst a; exact absurd b (by decide +kernel)
/-- A `close` that writes nothing; a `write` that goes to the file at once -/
theorem streamWrite_wrong : (¬StreamWriteLaw stInit stWrite fun _ => pure ()) ∧ ¬StreamWriteLaw stInit (fun W b => fwrite W b) stClose := by
  constructor
  · intro h; obtain ⟨s, f, l, a, b, c, _⟩ := h [[1]] 2 9 (by decide) (by decide)
    have : ((do stInit (devW 9) (tarArgs (cs "w") 2); (([[1]] : List B).forM (stWrite (devW 9))); pure () : SM Dev Unit Unit Unit Unit) ({}, {})).2.2.log = [] := by decide +kernel
    rw [a] at this; rw [← b, this] at c; exact absurd c (by decide)
  · intro h; obtain ⟨s, f, l, a, b, c, d, e, g⟩ := h [[1]] 2 9 (by decide) (by decide)
    have : ((do stInit (devW 9) (tarArgs (cs "w") 2); (([[1]] : List B).forM (fwrite (devW 9))); stClose (devW 9) : SM Dev Unit Unit Unit Unit) ({}, {})).2.1.pos = some 0 := by decide +kernel
    rw [a] at this; rw [this] at g; exact absurd g (by decide)
end PyLean.TextLibs.Ta
