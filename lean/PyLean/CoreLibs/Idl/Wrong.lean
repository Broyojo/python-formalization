import PyLean.CoreLibs.Idl.Proofs

/-! get_encoded_name() with the real methods of str; and functions that the laws of Idl refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Idl.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Info)
set_option synthInstance.maxSize 1000

/-! ### Real text: a str is a list of characters, a bytes object too -/
inductive Obj | str (l : List Char) | bytes (l : List Char) | encodeError | other (n : Nat)
  deriving DecidableEq
def dash (c : Char) : Char := if c = '-' then '_' else c
/-- The part after the last dot; everything when there is none -/
def lastPart (l : List Char) : List Char := (l.reverse.takeWhile (· ≠ '.')).reverse
/-- What PyUnicode_GetLength(), PyUnicode_FindChar() from the end, PyUnicode_Substring(), PyUnicode_AsEncodedString() with "ascii" and bytes.replace() do; Punycode is told by a function of the text -/
def real (puny : List Char → List Char) : World Obj Unit where
  call c s := match c with
    | .substring (.str l) a b => (some (.str ((l.take b.toNat).drop a.toNat)), s)
    | .encode (.str l) codec => if codec = cs "ascii" then (if l.all (fun c => c.toNat < 128) then (some (.bytes l), s) else (none, { s with exc := some .encodeError })) else (some (.bytes (puny l)), s)
    | .replace (.bytes l) a b => (some (.bytes (l.map fun c => if c = a then b else c)), s)
    | _ => (none, s)
  num c s := match c with
    | .length (.str l) => (l.length, s)
    | .findChar (.str l) c _ _ _ => (let k := (l.reverse.takeWhile (· ≠ c)).length; if k = l.length then -1 else ((l.length - 1 - k : Nat) : Int), s)
    | _ => (-1, s)
  eff _ s := s
  utf8 _ s := (some 1, s)
  swap _ s := (none, s)
  init _ s := (none, s)
  flags _ := 2
  dlopen _ _ s := (none, s)
  dlerror s := (none, s)
  dlsym _ _ s := (none, s)
  isStr o := match o with | .str _ => true | _ => false
  isEncodeError o := o = .encodeError
  typeNull _ _ := false
  isDef _ _ := false
  isModule _ _ := false
  bytes o := match o with | .bytes l => l | _ => []
theorem lastPart_drop (l : List Char) (h : (l.reverse.takeWhile (· ≠ '.')).length ≠ l.length) :
    (l.take l.length).drop (l.length - 1 - (l.reverse.takeWhile (· ≠ '.')).length + 1) = lastPart l := by
  have a : (l.reverse.takeWhile (· ≠ '.')).length ≤ l.length := by simpa using (List.takeWhile_prefix (p := (· ≠ '.')) (l := l.reverse)).length_le
  have b : l.reverse.takeWhile (· ≠ '.') = l.reverse.take (l.reverse.takeWhile (· ≠ '.')).length := (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _))
  have c := congrArg List.reverse b
  rw [List.take_reverse, List.reverse_reverse] at c
  unfold lastPart
  rw [List.take_length, c]
  congr 1; omega
/-- get_encoded_name() with the real methods: the part after the last dot, as ASCII, or in Punycode when a character of it is not ASCII, and '-' becomes '_'. The part before the last dot does not matter. -/
theorem encoded_real (puny : List Char → List Char) (l : List Char) :
    (encoded_ (real puny) (.str l) ⟨none, ()⟩) = if (lastPart l).all (fun c => c.toNat < 128) then ((some (.bytes ((lastPart l).map dash)), some false), ⟨none, ()⟩) else ((some (.bytes ((puny (lastPart l)).map dash)), some true), ⟨none, ()⟩) := by
  rw [encoded_eq]
  have hs : ∀ m : List Char, short_ (real puny) (.str m) ⟨none, ()⟩ = if m.all (fun c => c.toNat < 128) then ((some (.bytes (m.map dash)), some false), ⟨none, ()⟩) else ((some (.bytes ((puny m).map dash)), some true), ⟨none, ()⟩) := by
    intro m
    unfold short_
    have ne : cs "punycode" ≠ cs "ascii" := by decide
    by_cases h : m.all (fun c => c.toNat < 128) = true
    · simp only [real, h, ite_true]; rfl
    · simp only [real, h, ite_true, ite_false, ne]; rfl
  simp only [show ∀ s, (real puny).num (.length (.str l)) s = ((l.length : Int), s) from fun _ => rfl]
  have n0 : ¬((l.length : Int) < 0) := by omega
  simp only [n0, ite_false]
  by_cases k : (l.reverse.takeWhile (· ≠ '.')).length = l.length
  · have f : ∀ s, (real puny).num (.findChar (.str l) '.' 0 l.length (-1)) s = (-1, s) := by
      intro s; simp only [real]; rw [ite_eq_left k]
    have e : lastPart l = l := by
      have : l.reverse.takeWhile (· ≠ '.') = l.reverse := (List.takeWhile_prefix _).eq_of_length (by simpa using k)
      unfold lastPart; rw [this, List.reverse_reverse]
    simp only [f, e, hs]; rfl
  · have f : ∀ s, (real puny).num (.findChar (.str l) '.' 0 l.length (-1)) s = (((l.length - 1 - (l.reverse.takeWhile (· ≠ '.')).length : Nat) : Int), s) := by
      intro s; simp only [real]; rw [ite_eq_right k]
    simp only [f]
    generalize hd : l.length - 1 - (l.reverse.takeWhile (· ≠ '.')).length = d
    have a : ¬((d : Int) < -1) := by omega
    have b : (0 : Int) ≤ d := by omega
    simp only [a, b, ite_true, ite_false]
    have c : ∀ s, (real puny).call (.substring (.str l) ((d : Int) + 1) l.length) s = (some (.str (lastPart l)), s) := by
      intro s
      have x : ((d : Int) + 1).toNat = d + 1 := by omega
      have y := lastPart_drop l k
      rw [hd] at y
      simp only [real, x, Int.toNat_natCast, y]
    simp only [c, hs]
theorem encoded_use : (encoded_ (real id) (.str (cs "pkg.sub.my-mod")) ⟨none, ()⟩).1 = (some (.bytes (cs "my_mod")), some false) := by decide +kernel

/-! ### A small world: a call is told by its number, the exception that is set, and its arguments -/
structure Ev where
  call : Nat
  exc : Nat
  args : List Int
  texts : List T
  deriving DecidableEq
structure Opts where
  /-- the numbers of the calls that fail, with the exception 90 + number; in `quiet` without one -/
  fails : List Nat := []
  quiet : List Nat := []
  dot : Int := 3
  made : Option Nat := some 31
  hook : List (T × Nat) := []
  notStr : List Nat := []
abbrev Log := List Ev
def o (x : Option Nat) : Int := (x.getD 999 : Nat)
def say (p : Opts) (k : Nat) (a : List Int) (t : List T) (s : St Nat Log) : St Nat Log :=
  { out := s.out ++ [⟨k, s.exc.getD 0, a, t⟩], exc := if k ∈ p.fails then some (90 + k) else s.exc }
def W0 (p : Opts := {}) : World Nat Log :=
  let bad (k : Nat) : Bool := decide (k ∈ p.fails) || decide (k ∈ p.quiet)
  let give {A : Type} (k : Nat) (a : List Int) (t : List T) (s : St Nat Log) (x : Option A) : Option A × St Nat Log := (if bad k then none else x, say p k a t s)
  { call := fun c s => match c with
      | .substring x a b => give 1 [x, a, b] [] s (some (x + 100))
      | .encode x c => if c = cs "ascii" then give 2 [x] [c] s (some (x + 200)) else give 3 [x] [c] s (some (x + 300))
      | .replace x a b => give 4 [x] [[a, b]] s (some (x + 400))
      | .encodeFs x => give 5 [x] [] s (some (x + 500))
      | .attr x t => if t = cs "name" then give 6 [x] [t] s (some 21) else give 7 [x] [t] s (some 41)
      | .defOf x => give 8 [x] [] s (some 32)
      | .text f l => give 9 [] (f :: l) s (some 33)
      | .decodeLocale t e => give 10 [] [t, e] s (some 34)
      | .str t => give 11 [] [t] s (some 35)
      | .decodeFs t => give 12 [] [t] s (some 36)
    num := fun c s => match c with
      | .length x => (if bad 13 then -1 else 7, say p 13 [x] [] s)
      | .findChar x c a b d => (if bad 14 then -2 else p.dot, say p 14 [x, a, b, d] [[c]] s)
      | .fstat f => (if bad 15 then -1 else 0, say p 15 [f] [] s)
    eff := fun c s => match c with
      | .typeError t => { say p 16 [] [t] s with exc := some 81 }
      | .format f n => { say p 17 [] [f, n] s with exc := some 82 }
      | .fromCause f n => { say p 18 [] [f, n] s with exc := some 83 }
      | .importError m n x => { say p 19 [m, n, o x] [] s with exc := some 84 }
      | .drop x => say p 20 [x] [] s
    utf8 := fun x s => give 21 [x] [] s (some 55)
    swap := fun c s => (some 61, say p 22 [o c] [] s)
    init := fun f s => (p.made, say p 23 [f] [] s)
    flags := fun _ => 2
    dlopen := fun t f s => give 24 [f] [t] s (some 71)
    dlerror := fun s => give 25 [] [] s (some (cs "no file"))
    dlsym := fun h n s => ((p.hook.find? fun x => x.1 = n).map (·.2), say p 26 [h] [n] s)
    isStr := fun x => !decide (x ∈ p.notStr)
    isEncodeError := fun e => e = 92
    typeNull := fun x _ => x = 30
    isDef := fun x _ => x = 32
    isModule := fun x _ => x = 31
    bytes := fun x => if x = 42 then cs "x.so" else cs "spam" }
def s0 (e : Option Nat := none) : St Nat Log := ⟨e, []⟩
def sees (s : St Nat Log) : Option Nat × Log := (s.exc, s.out)
def see {A : Type} (x : A × St Nat Log) := (x.1, sees x.2)
abbrev seeO {A : Type} (x : Option (A × St Nat Log)) := x.map see
def file : Info Nat := ⟨some 41, some 42, 21, 22, 41, 3, false, some 55⟩
def other : Info Nat := { file with nonascii := true }
def builtin : Info Nat := ⟨none, none, 21, 22, 21, 2, false, none⟩
def part : Part Nat := ⟨some 41, some 42, some 21, some 22, some 41, 3, some false, some 55⟩
def calls (s : St Nat Log) : List Nat := s.out.map (·.call)

/-- The ordinary case: the info of a spec; a file with an init function, one with an export function, which is looked for first; the run of an init function that gives a module, and one that gives a definition. -/
theorem load_use :
    (let r := spec_ (W0) 20 (s0); (r.1, r.2.exc)) = ((0, some ⟨some 41, some 541, 21, 721, 41, 3, false, some 55⟩), none) ∧
    (hooks_ (W0 { hook := [(cs "PyInit_spam", 91)] }) file none (s0)).map (·.1) = some (1, some 91, none) ∧
    (hooks_ (W0 { hook := [(cs "PyInit_spam", 91), (cs "PyModExport_spam", 92)] }) file none (s0)).map (·.1) = some (2, none, some 92) ∧
    (let r := run_ (W0) 77 file (s0); (r.1, r.2.exc, r.2.out.map (·.args))) = ((0, ⟨some 32, some 31, 1, none⟩), none, [[55], [77], [61], [31]]) ∧
    (run_ (W0 { made := some 32 }) 77 file (s0)).1 = (0, ⟨some 32, none, 2, none⟩) := by decide +kernel

/-! ### get_encoded_name(): the first dot; the dot is kept; Punycode for every exception; the exception of ASCII stays; '-' stays; the kind of the name is not told -/
theorem encoded_wrong1 : ¬Law { fns with encoded := fun W => encoded_ { W with num := fun c => match c with | .findChar x c a b _ => W.num (.findChar x c a b 1) | c => W.num c } } := fun q => absurd (congrArg see (encoded_det q (W0) 21 (s0))) (by decide +kernel)
theorem encoded_wrong2 : ¬Law { fns with encoded := fun W => encoded_ { W with call := fun c => match c with | .substring x a b => W.call (.substring x (a - 1) b) | c => W.call c } } := fun q => absurd (congrArg see (encoded_det q (W0) 21 (s0))) (by decide +kernel)
theorem encoded_wrong3 : ¬Law { fns with encoded := fun W => encoded_ { W with isEncodeError := fun _ => true } } := fun q => absurd (congrArg see (encoded_det q { W0 { fails := [2] } with isEncodeError := fun _ => false } 21 (s0))) (by decide +kernel)
theorem encoded_wrong4 : ¬Law { fns with encoded := fun W n s => let r := encoded_ W n s; (r.1, if r.1.2 = some true then { r.2 with exc := some n } else r.2) } := fun q => absurd (congrArg see (encoded_det q (W0 { fails := [2] }) 21 (s0))) (by decide +kernel)
theorem encoded_wrong5 : ¬Law { fns with encoded := fun W => encoded_ { W with call := fun c s => match c with | .replace x _ _ => (some x, s) | c => W.call c s } } := fun q => absurd (congrArg see (encoded_det q (W0) 21 (s0))) (by decide +kernel)
theorem encoded_wrong6 : ¬Law { fns with encoded := fun W n s => let r := encoded_ W n s; ((r.1.1, some false), r.2) } := fun q => absurd (congrArg see (encoded_det q (W0 { fails := [2] }) 21 (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_info_clear(): path is cleared; name_encoded stays; another order -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W i s => let r := clear_ W i s; ({ r.1 with path := none }, r.2) } := fun q => absurd (congrArg see (clear_det q (W0) part (s0))) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W i s => let r := clear_ W { i with nameEncoded := none } s; ({ r.1 with nameEncoded := i.nameEncoded }, r.2) } := fun q => absurd (congrArg see (clear_det q (W0) part (s0))) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W i s => ((clear_ W i s).1, (clear_ W { i with filename := i.name, name := i.filename } s).2) } := fun q => absurd (congrArg see (clear_det q (W0) part (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_info_init(): the path is the name; the name is not looked at; a filename that is no str is taken; *p_info is written for a failure; the references stay -/
theorem info_wrong1 : ¬Law { fns with info := fun W n f g s => let r := info_ W n f g s; ((r.1.1, r.1.2.map fun i => { i with path := n }), r.2) } := fun q => absurd (congrArg see (info_det q (W0) 21 (some 41) 3 (s0))) (by decide +kernel)
theorem info_wrong2 : ¬Law { fns with info := fun W n f g s => info_ { W with isStr := fun x => match f with | some _ => W.isStr x | none => true } n f g s } := fun q => absurd (congrArg see (info_det q (W0 { notStr := [21] }) 21 none 3 (s0))) (by decide +kernel)
theorem info_wrong3 : ¬Law { fns with info := fun W n f g s => info_ W n (f.filter W.isStr) g s } := fun q => absurd (congrArg see (info_det q (W0 { notStr := [41] }) 21 (some 41) 3 (s0))) (by decide +kernel)
theorem info_wrong4 : ¬Law { fns with info := fun W n f g s => let r := info_ W n f g s; (if r.1.1 < 0 then (-1, some ⟨none, none, n, n, n, g, false, none⟩) else r.1, r.2) } := fun q => absurd (congrArg see (info_det q (W0 { fails := [5] }) 21 (some 41) 3 (s0))) (by decide +kernel)
theorem info_wrong5 : ¬Law { fns with info := fun W => info_ { W with eff := fun c s => match c with | .drop _ => s | c => W.eff c s } } := fun q => absurd (congrArg see (info_det q (W0 { fails := [5] }) 21 (some 41) 3 (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_info_init_for_builtin(): newcontext is the name; the origin is that of a file; Punycode is tried; the part after the last dot only -/
theorem builtin_wrong1 : ¬Law { fns with builtin := fun W n s => let r := builtin_ W n s; ((r.1.1, r.1.2.map fun i => { i with newcontext := some 55 }), r.2) } := fun q => absurd (congrArg see (builtin_det q (W0) 21 (s0))) (by decide +kernel)
theorem builtin_wrong2 : ¬Law { fns with builtin := fun W n s => let r := builtin_ W n s; ((r.1.1, r.1.2.map fun i => { i with origin := 3 }), r.2) } := fun q => absurd (congrArg see (builtin_det q (W0) 21 (s0))) (by decide +kernel)
theorem builtin_wrong3 : ¬Law { fns with builtin := fun W n s => match builtin_ W n s with | ((-1, _), s) => (match W.call (.encode n (cs "punycode")) { s with exc := none } with | (some e, s) => ((0, some ⟨none, none, n, e, n, 2, true, none⟩), s) | (none, s) => ((-1, none), s)) | r => r } := fun q => absurd (congrArg see (builtin_det q (W0 { fails := [2] }) 21 (s0))) (by decide +kernel)
theorem builtin_wrong4 : ¬Law { fns with builtin := fun W n s => let r := info_ W n none 2 s; ((r.1.1, r.1.2.map fun i => { i with newcontext := none }), r.2) } := fun q => absurd (congrArg see (builtin_det q (W0) 21 (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_info_init_for_core(): the origin is that of a built-in module; 0 after a failure; an info after a failure -/
theorem core_wrong1 : ¬Law { fns with core := builtin_ } := fun q => absurd (congrArg see (core_det q (W0) 21 (s0))) (by decide +kernel)
theorem core_wrong2 : ¬Law { fns with core := fun W n s => let r := core_ W n s; ((0, r.1.2), r.2) } := fun q => absurd (congrArg see (core_det q (W0 { fails := [2] }) 21 (s0))) (by decide +kernel)
theorem core_wrong3 : ¬Law { fns with core := fun W n s => let r := core_ W n s; (if r.1.2 = none then (-1, some ⟨none, none, n, n, n, 1, false, none⟩) else r.1, r.2) } := fun q => absurd (congrArg see (core_det q (W0 { fails := [2] }) 21 (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_info_init_from_spec(): spec.origin first; a spec without origin is one without a file; the origin is that of a built-in module -/
theorem spec_wrong1 : ¬Law { fns with spec := fun W o s => match W.call (.attr o (cs "origin")) s with | (none, s) => ((-1, none), s) | (some f, s) => match W.call (.attr o (cs "name")) s with | (none, s) => ((-1, none), s) | (some n, s) => info_ W n (some f) 3 s } := fun q => absurd (congrArg see (spec_det q (W0) 20 (s0))) (by decide +kernel)
theorem spec_wrong2 : ¬Law { fns with spec := fun W o s => match W.call (.attr o (cs "name")) s with | (none, s) => ((-1, none), s) | (some n, s) => match W.call (.attr o (cs "origin")) s with | (none, s) => info_ W n none 3 { s with exc := none } | (some f, s) => info_ W n (some f) 3 s } := fun q => absurd (congrArg see (spec_det q (W0 { fails := [7] }) 20 (s0))) (by decide +kernel)
theorem spec_wrong3 : ¬Law { fns with spec := fun W o s => let r := spec_ W o s; ((r.1.1, r.1.2.map fun i => { i with origin := 2 }), r.2) } := fun q => absurd (congrArg see (spec_det q (W0) 20 (s0))) (by decide +kernel)
/-! ### _Py_ext_module_loader_result_clear(): kind stays; the module stays; the error stays -/
def full : Res Nat := ⟨some 32, some 31, 1, some (2, some 78)⟩
theorem resClear_wrong1 : ¬Law { fns with resClear := fun r => { kind := r.kind } } := fun q => absurd (resClear_det q full) (by decide +kernel)
theorem resClear_wrong2 : ¬Law { fns with resClear := fun r => { module := r.module } } := fun q => absurd (resClear_det q full) (by decide +kernel)
theorem resClear_wrong3 : ¬Law { fns with resClear := fun r => { err := r.err } } := fun q => absurd (resClear_det q full) (by decide +kernel)
/-! ### _Py_ext_module_loader_result_set_error(): the exception stays set; kind is never changed; always; the exception is not kept -/
theorem setError_wrong1 : ¬Law { fns with setError := fun r k s => ((setError_ r k s).1, s) } := fun q => absurd (congrArg see (setError_det q full 2 (s0 (some 78)))) (by decide +kernel)
theorem setError_wrong2 : ¬Law { fns with setError := fun r k s => ({ (setError_ r k s).1 with kind := r.kind }, (setError_ r k s).2) } := fun q => absurd (congrArg see (setError_det q full 3 (s0))) (by decide +kernel)
theorem setError_wrong3 : ¬Law { fns with setError := fun r k s => ({ (setError_ r k s).1 with kind := 3 }, (setError_ r k s).2) } := fun q => absurd (congrArg see (setError_det q full 1 (s0))) (by decide +kernel)
theorem setError_wrong4 : ¬Law { fns with setError := fun r k s => ({ (setError_ r k s).1 with err := some (k, none) }, (setError_ r k s).2) } := fun q => absurd (congrArg see (setError_det q full 0 (s0 (some 78)))) (by decide +kernel)
/-! ### _Py_ext_module_loader_result_apply_error(): the cause is lost; an exception of the init function gets a SystemError too; two texts the other way round; the result is not cleared; the exception of an unknown kind is set -/
theorem apply_wrong1 : ¬Law { fns with apply := fun W => apply_ { W with eff := fun c => match c with | .fromCause f n => W.eff (.format f n) | c => W.eff c } } := fun q => absurd (congrArg seeO (apply_det q (W0) full (cs "spam") (s0))) (by decide +kernel)
theorem apply_wrong2 : ¬Law { fns with apply := fun W r n s => match r.err with | some (0, some e) => apply_ W { r with err := some (2, some e) } n s | _ => apply_ W r n s } := fun q => absurd (congrArg seeO (apply_det q (W0) { full with err := some (0, some 78) } (cs "spam") (s0))) (by decide +kernel)
theorem apply_wrong3 : ¬Law { fns with apply := fun W r n s => match r.err with | some (5, e) => apply_ W { r with err := some (6, e) } n s | some (6, e) => apply_ W { r with err := some (5, e) } n s | _ => apply_ W r n s } := fun q => absurd (congrArg seeO (apply_det q (W0) { full with err := some (5, none) } (cs "spam") (s0))) (by decide +kernel)
theorem apply_wrong4 : ¬Law { fns with apply := fun W r n s => (apply_ W r n s).map fun x => ({ r with err := none }, x.2) } := fun q => absurd (congrArg seeO (apply_det q (W0) full (cs "spam") (s0))) (by decide +kernel)
theorem apply_wrong5 : ¬Law { fns with apply := fun W r n s => match r.err with | some (7, some e) => apply_ W r n { s with exc := some e } | _ => apply_ W r n s } := fun q => absurd (congrArg seeO (apply_det q (W0) { full with err := some (7, some 78) } (cs "spam") (s0))) (by decide +kernel)
/-! ### _PyImport_FindSharedFuncptr(): "./" is always there, or never; a file that is open is not looked at; the name of the function is not cut; the ImportError has the name of the function; a function that is not there is an error -/
theorem shared_wrong1 : ¬Law { fns with shared := fun W a b p => shared_ W a b (cs "./" ++ p) } := fun q => absurd (congrArg see (shared_det q (W0) (cs "PyInit") (cs "spam") (cs "/lib/x.so") none (s0))) (by decide +kernel)
theorem shared_wrong2 : ¬Law { fns with shared := fun W => shared_ { W with dlopen := fun t => W.dlopen (if t.take 2 = cs "./" then t.drop 2 else t) } } := fun q => absurd (congrArg see (shared_det q (W0) (cs "PyInit") (cs "spam") (cs "x.so") none (s0))) (by decide +kernel)
theorem shared_wrong3 : ¬Law { fns with shared := fun W a b p _ => shared_ W a b p none } := fun q => absurd (congrArg see (shared_det q (W0) (cs "PyInit") (cs "spam") (cs "x.so") (some 5) (s0))) (by decide +kernel)
theorem shared_wrong4 : ¬Law { fns with shared := fun W a b p f => shared_ { W with dlsym := fun h _ => W.dlsym h (a ++ cs "_" ++ b) } a b p f } := fun q => absurd (congrArg see (shared_det q (W0) (cs "PyInit") (List.replicate 201 'x') (cs "x.so") none (s0))) (by decide +kernel)
theorem shared_wrong5 : ¬Law { fns with shared := fun W a b p f => shared_ { W with call := fun c => match c with | .str _ => W.call (.str (a ++ cs "_" ++ b)) | c => W.call c } a b p f } := fun q => absurd (congrArg see (shared_det q (W0 { quiet := [24] }) (cs "PyInit") (cs "spam") (cs "x.so") none (s0))) (by decide +kernel)
theorem shared_wrong6 : ¬Law { fns with shared := fun W a b p f s => let r := shared_ W a b p f s; if r.1 = none ∧ r.2.exc = none then (none, W.eff (.format (cs "no function %s") b) r.2) else r } := fun q => absurd (congrArg see (shared_det q (W0) (cs "PyInit") (cs "spam") (cs "x.so") none (s0))) (by decide +kernel)
/-! ### findfuncptr(): prefix and name the other way round; without a file it is NULL; the file fp is not given on -/
theorem find_wrong1 : ¬Law { fns with find := fun W a b => find_ W b a } := fun q => absurd (congrArg seeO (find_det q (W0) (cs "PyInit") (cs "spam") file none (s0))) (by decide +kernel)
theorem find_wrong2 : ¬Law { fns with find := fun W a b i f s => match find_ W a b i f s with | none => some (none, s) | r => r } := fun q => absurd (congrArg seeO (find_det q (W0) (cs "PyInit") (cs "spam") builtin none (s0))) (by decide +kernel)
theorem find_wrong3 : ¬Law { fns with find := fun W a b i _ => find_ W a b i none } := fun q => absurd (congrArg seeO (find_det q (W0) (cs "PyInit") (cs "spam") file (some 5) (s0))) (by decide +kernel)
/-! ### _PyImport_GetModuleExportHooks(): the init function first; the prefixes of ASCII names only; an exception of the first look is overwritten by the second; 0 for an export function; the ImportError has no path; no ImportError -/
theorem hooks_wrong1 : ¬Law { fns with hooks := fun W i f s => match find_ W (initPrefix i) (W.bytes i.nameEncoded) i f s with | some (some x, s) => some ((1, some x, none), s) | _ => hooks_ W i f s } := fun q => absurd (congrArg seeO (hooks_det q (W0 { hook := [(cs "PyInit_spam", 91), (cs "PyModExport_spam", 92)] }) file none (s0))) (by decide +kernel)
theorem hooks_wrong2 : ¬Law { fns with hooks := fun W i => hooks_ W { i with nonascii := false } } := fun q => absurd (congrArg seeO (hooks_det q (W0) other none (s0))) (by decide +kernel)
theorem hooks_wrong3 : ¬Law { fns with hooks := fun W i f s => match find_ W (exportPrefix i) (W.bytes i.nameEncoded) i f s with | some (none, s) => (match find_ W (initPrefix i) (W.bytes i.nameEncoded) i f s with | some (some x, s) => some ((1, some x, none), s) | some (none, s) => some ((-1, none, none), s) | none => none) | _ => hooks_ W i f s } := fun q => absurd (congrArg seeO (hooks_det q (W0 { quiet := [24] }) file none (s0))) (by decide +kernel)
theorem hooks_wrong4 : ¬Law { fns with hooks := fun W i f s => (hooks_ W i f s).map fun r => (if r.1.1 = 2 then (0, r.1.2) else r.1, r.2) } := fun q => absurd (congrArg seeO (hooks_det q (W0 { hook := [(cs "PyModExport_spam", 92)] }) file none (s0))) (by decide +kernel)
theorem hooks_wrong5 : ¬Law { fns with hooks := fun W i f s => hooks_ { W with eff := fun c => match c with | .importError m n _ => W.eff (.importError m n none) | c => W.eff c } i f s } := fun q => absurd (congrArg seeO (hooks_det q (W0) file none (s0))) (by decide +kernel)
theorem hooks_wrong6 : ¬Law { fns with hooks := fun W => hooks_ { W with eff := fun _ s => s } } := fun q => absurd (congrArg seeO (hooks_det q (W0) file none (s0))) (by decide +kernel)
/-! ### _PyImport_RunModInitFunc(): the context is not set back; NULL is always an exception; an exception beside a module is not seen; a name that is not ASCII can have single-phase initialisation; the kind of a failure stays unknown; the module stays in the result; an object that is no module is asked for a definition; its reference is not given back -/
theorem run_wrong1 : ¬Law { fns with run := fun W p i s => run_ { W with swap := fun c s => if c = i.newcontext then W.swap c s else (none, s) } p i s } := fun q => absurd (congrArg see (run_det q (W0) 77 file (s0))) (by decide +kernel)
theorem run_wrong2 : ¬Law { fns with run := fun W p i s => let r := run_ W p i s; (match r.1 with | (a, ⟨d, m, k, some (1, e)⟩) => (a, ⟨d, m, k, some (0, e)⟩) | x => x, r.2) } := fun q => absurd (congrArg see (run_det q (W0 { made := none }) 77 file (s0))) (by decide +kernel)
theorem run_wrong3 : ¬Law { fns with run := fun W p i s => run_ { W with init := fun p s => let r := W.init p s; (r.1, if r.1 = none then r.2 else { r.2 with exc := none }) } p i s } := fun q => absurd (congrArg see (run_det q (W0 { fails := [23] }) 77 file (s0))) (by decide +kernel)
theorem run_wrong4 : ¬Law { fns with run := fun W p i => run_ W p { i with nonascii := false } } := fun q => absurd (congrArg see (run_det q (W0) 77 other (s0))) (by decide +kernel)
theorem run_wrong5 : ¬Law { fns with run := fun W p i s => let r := run_ W p i s; (if r.1.1 < 0 then (-1, { r.1.2 with kind := 0 }) else r.1, r.2) } := fun q => absurd (congrArg see (run_det q (W0 { made := none }) 77 file (s0))) (by decide +kernel)
theorem run_wrong6 : ¬Law { fns with run := fun W p i s => let r := run_ W p i s; (match r.1 with | (a, ⟨d, _, k, some (5, e)⟩) => (a, ⟨d, (W.init p s).1, k, some (5, e)⟩) | x => x, r.2) } := fun q => absurd (congrArg see (run_det q (W0 { made := some 40 }) 77 file (s0))) (by decide +kernel)
theorem run_wrong7 : ¬Law { fns with run := fun W => run_ { W with isModule := fun _ _ => true } } := fun q => absurd (congrArg see (run_det q (W0 { made := some 40 }) 77 file (s0))) (by decide +kernel)
theorem run_wrong8 : ¬Law { fns with run := fun W => run_ { W with eff := fun c s => match c with | .drop _ => s | c => W.eff c s } } := fun q => absurd (congrArg see (run_det q (W0 { quiet := [8] }) 77 file (s0))) (by decide +kernel)
end PyLean.CoreLibs.Idl.Wrong
