import PyLean.TextLibs.Pm.Arch
import PyLean.TextLibs.Sx.KeysWrong

/-! The laws of Pm/Libc.lean and Pm/Arch.lean (Lib/platform.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws -/
/-- libc_ver(executable=None, lib='', version='', chunksize=16384) -/
def LibcLaw (p : Nat → O → O → O → O → M V) : Prop := ∀ e l v c e' l' v' c', Arg e V.none e' → Arg l (st "") l' → Arg v (st "") v' → Arg c (V.int 16384) c' → Loops (fun n => LibcVerAt n e' l' v' c') fun n => p n e l v c
def libcA (n : Nat) (e l v c : O) : M V := libcVer n (dflt e .none) (dflt l (st "")) (dflt v (st "")) (dflt c (.int 16384))
/-- _norm_version(version, build='') -/
def NormLaw (p : V → O → M V) : Prop := ∀ v b b', Arg b (st "") b' → L0 (NormVersionAt v b') (p v b)
def normA (v : V) (b : O) : M V := normVersion v (dflt b (st ""))
def AliasLaw (p : V → V → V → M V) : Prop := ∀ a r v, L0 (AliasAt a r v) (p a r v)
/-- _node(default='') -/
def NodeLaw (p : O → M V) : Prop := ∀ d d', Arg d (st "") d' → L0 (NodeAt d') (p d)
def nodeA (d : O) : M V := nodeOf (dflt d (st ""))
def FollowLaw (p : Nat → V → M V) : Prop := ∀ v, Loops (fun n => FollowAt n v) fun n => p n v
/-- _syscmd_file(target, default='') -/
def SyscmdLaw (p : V → O → M V) : Prop := ∀ t d d', Arg d (st "") d' → L0 (SyscmdFileAt t d') (p t d)
def syscmdA (t : V) (d : O) : M V := syscmdFile t (dflt d (st ""))
/-- architecture(executable=sys.executable, bits='', linkage='') -/
def ArchLaw (p : O → O → O → M V) : Prop := ∀ e b l b' l', Arg b (st "") b' → Arg l (st "") l' → L0 (ArchitectureAt e b' l') (p e b l)
def archA (e b l : O) : M V := architecture e (dflt b (st "")) (dflt l (st ""))
/-- In the order of the file: _comparable_version, libc_ver, _norm_version, system_alias, _node, _follow_symlinks, _syscmd_file, architecture, _unknown_as_blank, invalidate_caches -/
def PlatformHere : Prop := L1 ComparableAt comparable ∧ LibcLaw libcA ∧ NormLaw normA ∧ AliasLaw alias ∧ NodeLaw nodeA ∧ FollowLaw follow ∧ SyscmdLaw syscmdA ∧ ArchLaw archA ∧ L1 BlankAt blankOf ∧ L0 ForgetAt forget
theorem platformHere : PlatformHere := ⟨fun _ _ _ => comparable_iff.2 rfl, fun _ _ _ _ _ _ _ _ a b c d => ⟨fun _ _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d]; exact libcVer_iff.2 rfl, libcVer_settled _ _ _ _⟩,
  fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact normVersion_iff.2 rfl, fun _ _ _ _ _ => alias_iff.2 rfl, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact nodeOf_iff.2 rfl, fun v => ⟨fun _ _ _ => follow_iff.2 rfl, follow_settled v⟩,
  fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact syscmdFile_iff.2 rfl, fun _ _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact architecture_iff.2 rfl, fun _ _ _ => blankOf_iff.2 rfl, fun _ _ => forget_iff.2 rfl⟩

/-! ### _comparable_version -/
theorem com_wrong {p : V → M V} (v) (h : look [] (p v (tell []) e0) ≠ look [] (comparable v (tell []) e0)) : ¬L1 ComparableAt p := no1 comparable_iff v [] _ _ h
/-- As the body, with r for the stage and the value of a part -/
def comBy (r : T → C) (v : V) : M V := match v with | .str t => return V.list (((partN (t.length + 1) t).map r).flatMap codeV) | v => comparable v
/-- c is a candidate as rc is; a number has its stage behind that of pl; a word that is not known comes before all; numbers are compared as texts; the separators stay; what is no text has no parts. -/
theorem com_wrong1 : ¬L1 ComparableAt (comBy fun t => if t = cs "c" then (50, .inr t) else rate t) := com_wrong (st "3c1") (by decide +kernel)
theorem com_wrong2 : ¬L1 ComparableAt (comBy fun t => match rate t with | (100, x) => (300, x) | x => x) := com_wrong (st "3") (by decide +kernel)
theorem com_wrong3 : ¬L1 ComparableAt (comBy fun t => match rate t with | (0, x) => (-1, x) | x => x) := com_wrong (st "x") (by decide +kernel)
theorem com_wrong4 : ¬L1 ComparableAt (comBy fun t => match rate t with | (100, _) => (100, .inr t) | x => x) := com_wrong (st "10") (by decide +kernel)
theorem com_wrong5 : ¬L1 ComparableAt (fun v => match v with | .str t => return V.list (((Dt.splitC 46 t).map rate).flatMap codeV) | v => comparable v) := com_wrong (st "1-2") (by decide +kernel)
theorem com_wrong6 : ¬L1 ComparableAt (fun v => tryX (comparable v) ["TypeError"] fun _ => return .nil) := com_wrong .none (by decide +kernel)

/-! ### libc_ver -/
def libS (p : String := "linux") : S := have_ [("sys.platform", st p), ("sys.executable", st "py"), ("sys._emscripten_info.emscripten_version", Dt.tupleV [.int 3, .int 1])]
theorem lib_wrong {p : Nat → O → O → O → O → M V} (e l v c) (a s) (h : look [] (p 9 e l v c (tell a) s) ≠ look [] (libcA 9 e l v c (tell a) s)) : ¬LibcLaw p :=
  fun L => no0 (At := LibcVerAt 9 (dflt e .none) (dflt l (st "")) (dflt v (st "")) (dflt c (.int 16384))) (m := libcA 9 e l v c) libcVer_iff [] _ _ h ((L e l v c _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl)).1 9)
/-- realpath, open, __enter__, and what the reads give, then b'' and __exit__ -/
def readA (l : List String) : List A := [.ok (st "r"), ob 1, ob 2] ++ l.map (fun t => .ok (bk t)) ++ [.ok (bk ""), okN]
def X1 : O := some (st "x")
def swapped (a b : V) (p : Nat → O → O → O → O → M V) (n : Nat) (e l v c : O) : M V := do let r ← p n e l v c; if r = a then return b else return r
/-- The chunks have 8192 bytes. -/
theorem lib_wrong1 : ¬LibcLaw (fun n e l v c => libcA n e l v (some (dflt c (.int 8192)))) := lib_wrong X1 none none none (readA []) (libS) (by decide +kernel)
/-- The versions are compared as texts, so that 2.9 is above 2.10. -/
theorem lib_wrong2 : ¬LibcLaw (swapped (Dt.tupleV [st "glibc", st "2.10"]) (Dt.tupleV [st "glibc", st "2.9"]) libcA) := lib_wrong X1 none none none (readA ["GLIBC_2.9 GLIBC_2.10 "]) (libS) (by decide +kernel)
/-- A version that ends with a chunk is taken as it is there. -/
theorem lib_wrong3 : ¬LibcLaw (swapped (Dt.tupleV [st "glibc", st "2.15"]) (Dt.tupleV [st "glibc", st "2.1"]) libcA) := lib_wrong X1 none none none (readA ["GLIBC_2.1", "5 "]) (libS) (by decide +kernel)
/-- version is dropped when nothing is found. -/
theorem lib_wrong4 : ¬LibcLaw (fun n e l _ c => libcA n e l none c) := lib_wrong X1 none (some (st "9")) none (readA ["x"]) (libS) (by decide +kernel)
/-- An error of confstr goes out. -/
theorem lib_wrong5 : ¬LibcLaw (fun n e l v c w s => match libcA n e l v c w s with | (r, t) => if t.log.length = 6 then (.error (valueX ""), t) else (r, t)) := lib_wrong none none none none ([boom] ++ readA []) (libS) (by decide +kernel)
/-- An executable that is given is not looked at. -/
theorem lib_wrong6 : ¬LibcLaw (fun n _ l v c => libcA n none l v c) := lib_wrong X1 none none none [.ok (st "glibc 2.1")] (libS) (by decide +kernel)
/-- The file stays open after an error. -/
theorem lib_wrong7 : ¬LibcLaw (fun n e l v c => without "__exit__" (libcA n e l v c)) := lib_wrong X1 none none none [.ok (st "r"), ob 1, ob 2, boom] (libS) (by decide +kernel)
/-- Emscripten is asked for its confstr as the others. -/
theorem lib_wrong8 : ¬LibcLaw (fun n e l v c => seen "sys.platform" (st "linux") (libcA n e l v c)) := lib_wrong none none none none [.ok (st "glibc 2.1")] (libS "emscripten") (by decide +kernel)
/-- libc_ver(executable, lib='glibc') gives a tuple, whatever the file has. -/
def GlibcGiven : Prop := ∀ t, ∃ v, (libcA 9 X1 (some (st "glibc")) none none (tell (readA [t])) (libS)).1 = .ok v
/-- It compares the version with None. -/
theorem glibcGiven_refuted : ¬GlibcGiven := fun h => by
  obtain ⟨v, e⟩ := h "GLIBC_2.1 "
  have k : (match (libcA 9 X1 (some (st "glibc")) none none (tell (readA ["GLIBC_2.1 "])) (libS)).1 with | .ok _ => false | .error x => decide (x = noVer)) = true := by decide +kernel
  rw [e] at k; cases k
/-- libc_ver(executable) gives a tuple, whatever the file has. -/
def ThreadsGiven : Prop := ∀ t, ∃ v, (libcA 9 X1 none none none (tell (readA [t])) (libS)).1 = .ok v
/-- For the name of a libc with threads and without a version it takes the end of None. -/
theorem threadsGiven_refuted : ¬ThreadsGiven := fun h => by
  obtain ⟨v, e⟩ := h "libc_r.so "
  have k : (match (libcA 9 X1 none none none (tell (readA ["libc_r.so "])) (libS)).1 with | .ok _ => false | .error x => decide (x = noSub)) = true := by decide +kernel
  rw [e] at k; cases k

/-! ### _norm_version -/
theorem nor_wrong {p : V → O → M V} (v b a) (h : look [] (p v b (tell a) e0) ≠ look [] (normA v b (tell a) e0)) : ¬NormLaw p := fun L => no0 (At := NormVersionAt v (dflt b (st ""))) (m := normA v b) normVersion_iff [] _ _ h (L v b _ (arg_iff.2 rfl))
/-- As the body, with k parts, and with the errors that it takes -/
def norBy (k : Nat) (c : List String) (v : V) (b : O) : M V := do
  let l ← dotParts v
  let l ← (ifV (dflt b (st "")) (return l.map .str ++ [dflt b (st "")]) (return l.map .str) : M (List V))
  let l ← tryX (strInts l []) c fun _ => return l
  let t ← joinS (cs ".") 0 (l.take k) []
  return .str t
/-- Four parts; a part that is no number goes out as an error; the build is dropped; the numbers are not normalized; a TypeError is taken too. -/
theorem nor_wrong1 : ¬NormLaw (norBy 4 ["ValueError"]) := nor_wrong (st "1.2.3.4") none [] (by decide +kernel)
theorem nor_wrong2 : ¬NormLaw (norBy 3 []) := nor_wrong (st "1.x") none [] (by decide +kernel)
theorem nor_wrong3 : ¬NormLaw (fun v _ => normA v none) := nor_wrong (st "1.2") (some (st "3")) [] (by decide +kernel)
theorem nor_wrong4 : ¬NormLaw (fun v b => do let _ ← normA v b; let l ← dotParts v; let t ← joinS (cs ".") 0 ((l.map .str).take 3) []; return .str t) := nor_wrong (st "05.00.1") none [] (by decide +kernel)
theorem nor_wrong5 : ¬NormLaw (norBy 3 ["ValueError", "TypeError"]) := nor_wrong (st "1.2.3") (some (V.list [.none])) [] (by decide +kernel)

/-! ### system_alias -/
theorem ali_wrong {p : V → V → V → M V} (a r) (h : look [] (p (st a) (st r) (st "v") (tell []) e0) ≠ look [] (alias (st a) (st r) (st "v") (tell []) e0)) : ¬AliasLaw p := fun L => no0 (At := AliasAt (st a) (st r) (st "v")) (m := alias (st a) (st r) (st "v")) alias_iff [] _ _ h (L _ _ _)
/-- The number of the release stays; the releases before 5 are Solaris too; a release that is no number is an error; win16 stays; Darwin is macOS. -/
theorem ali_wrong1 : ¬AliasLaw (fun a r v => if a = st "SunOS" then return trio (st "Solaris") r v else alias a r v) := ali_wrong "SunOS" "5.8" (by decide +kernel)
theorem ali_wrong2 : ¬AliasLaw (fun a r v => if a = st "SunOS" then solaris r v else alias a r v) := ali_wrong "SunOS" "4.1" (by decide +kernel)
theorem ali_wrong3 : ¬AliasLaw (fun a r v => do let _ ← intE r; alias a r v) := ali_wrong "SunOS" "a.1" (by decide +kernel)
theorem ali_wrong4 : ¬AliasLaw (fun a r v => if a = st "win16" then return trio a r v else alias a r v) := ali_wrong "win16" "3" (by decide +kernel)
theorem ali_wrong5 : ¬AliasLaw (fun a r v => if a = st "Darwin" then return trio (st "macOS") r v else alias a r v) := ali_wrong "Darwin" "3" (by decide +kernel)

/-! ### _node, _follow_symlinks, _unknown_as_blank, invalidate_caches -/
def osA : A := .error (builtinX "OSError" [] (cs "m"))
theorem nod_wrong {p : O → M V} (d l) (h : look [] (p d (tell l) e0) ≠ look [] (nodeA d (tell l) e0)) : ¬NodeLaw p := fun L => no0 (At := NodeAt (dflt d (st ""))) (m := nodeA d) nodeOf_iff [] _ _ h (L d _ (arg_iff.2 rfl))
/-- The default is always ''; an OSError goes out; a ValueError is taken too; without sockets it is an error; the name of the node is localhost. -/
theorem nod_wrong1 : ¬NodeLaw (fun _ => nodeA none) := nod_wrong (some (st "d")) [okN, osA] (by decide +kernel)
theorem nod_wrong2 : ¬NodeLaw (fun d => importing "socket" (return dflt d (st "")) (call "socket.gethostname")) := nod_wrong none [okN, osA] (by decide +kernel)
theorem nod_wrong3 : ¬NodeLaw (fun d => tryX (nodeA d) ["ValueError"] fun _ => return dflt d (st "")) := nod_wrong none [okN, boom] (by decide +kernel)
theorem nod_wrong4 : ¬NodeLaw (fun d => do let _ ← call "import" [st "socket"]; tryX (call "socket.gethostname") ["OSError"] fun _ => return dflt d (st "")) := nod_wrong none [impA] (by decide +kernel)
theorem nod_wrong5 : ¬NodeLaw (fun d => nodeA (some (dflt d (st "localhost")))) := nod_wrong none [okN, osA] (by decide +kernel)
theorem fol_wrong {p : Nat → V → M V} (l) (h : look [] (p 5 (st "f") (tell l) e0) ≠ look [] (follow 5 (st "f") (tell l) e0)) : ¬FollowLaw p := fun L => no0 (At := FollowAt 5 (st "f")) (m := follow 5 (st "f")) follow_iff [] _ _ h ((L (st "f")).1 5)
/-- abspath, islink, dirname, readlink, join, normpath -/
def linkA : List A := [.ok (st "/f"), yes_, .ok (st "/"), .ok (st "g"), .ok (st "/g"), .ok (st "/g")]
/-- One link only; the target as it is written in the link; a path that is not made absolute; an error of readlink ends the search. -/
theorem fol_wrong1 : ¬FollowLaw (fun n p => do let q ← follow n p; if q = st "/h" then return st "/g" else return q) := fol_wrong (linkA ++ [yes_, .ok (st "/"), .ok (st "h"), .ok (st "/h"), .ok (st "/h"), no_]) (by decide +kernel)
theorem fol_wrong2 : ¬FollowLaw (fun n p => relog "os.path.join" (fun c => { c with args := c.args.drop 1 }) (follow n p)) := fol_wrong (linkA ++ [no_]) (by decide +kernel)
theorem fol_wrong3 : ¬FollowLaw links := fol_wrong [.ok (st "/f"), no_] (by decide +kernel)
theorem fol_wrong4 : ¬FollowLaw (fun n p => tryX (follow n p) ["OSError"] fun _ => return p) := fol_wrong [.ok (st "/f"), yes_, .ok (st "/"), osA] (by decide +kernel)
theorem bla_wrong {p : V → M V} (v) (h : look [] (p v (tell []) e0) ≠ look [] (blankOf v (tell []) e0)) : ¬L1 BlankAt p := no1 blankOf_iff v [] _ _ h
/-- Another word; None is blank too; the text is always given. -/
theorem bla_wrong1 : ¬L1 BlankAt (fun v => do let e ← cmpM .eq v (st "Unknown"); ifV e (return st "") (return v)) := bla_wrong (st "unknown") (by decide +kernel)
theorem bla_wrong2 : ¬L1 BlankAt (fun v => ifV v (blankOf v) (return st "")) := bla_wrong .none (by decide +kernel)
theorem bla_wrong3 : ¬L1 BlankAt (fun v => return v) := bla_wrong (st "unknown") (by decide +kernel)
def cacheS : S := have_ [("_uname_cache", .int 1), ("_os_release_cache", .int 2), ("_sys_version_cache", refV 0), ("_platform_cache", refV 1), ("object 0", dictV [(st "a", .int 3)]), ("object 1", dictV [(st "b", .int 4)]), ("the next object", .int 2)]
def cacheN : List String := ["_uname_cache", "_os_release_cache", "_sys_version_cache", "_platform_cache", "object 0", "object 1"]
theorem for_wrong {p : M V} (h : look cacheN (p (tell []) cacheS) ≠ look cacheN (forget (tell []) cacheS)) : ¬L0 ForgetAt p := no0 forget_iff cacheN _ _ h
/-- One of the four stays; a new dict takes the place of the old one, which others may hold. -/
theorem for_wrong1 : ¬L0 ForgetAt (do let r ← forget; set "_uname_cache" (.int 1); return r) := for_wrong (by decide +kernel)
theorem for_wrong2 : ¬L0 ForgetAt (do let r ← forget; set "_os_release_cache" (.int 2); return r) := for_wrong (by decide +kernel)
theorem for_wrong3 : ¬L0 ForgetAt (do let r ← forget; let _ ← writeTo (refV 0) (dictV [(st "a", .int 3)]); return r) := for_wrong (by decide +kernel)
theorem for_wrong4 : ¬L0 ForgetAt (do let r ← forget; let _ ← writeTo (refV 1) (dictV [(st "b", .int 4)]); return r) := for_wrong (by decide +kernel)
theorem for_wrong5 : ¬L0 ForgetAt (do let r ← forget; let d ← fresh (dictV []); set "_platform_cache" d; return r) := for_wrong (by decide +kernel)

/-! ### _syscmd_file and architecture -/
def envS (p : String) : S := have_ [("sys.platform", st p), ("sys.executable", st "py"), ("the default executable", st "old"), ("os.environ", dictV [(st "LC_ALL", st "de"), (st "A", st "1")])]
theorem sys_wrong {p : V → O → M V} (d l) (q : String) (h : look [] (p (st "t") d (tell l) (envS q)) ≠ look [] (syscmdA (st "t") d (tell l) (envS q))) : ¬SyscmdLaw p := fun L => no0 (At := SyscmdFileAt (st "t") (dflt d (st ""))) (m := syscmdA (st "t") d) syscmdFile_iff [] _ _ h (L _ d _ (arg_iff.2 rfl))
/-- The language of the user stays; the default is lost; the program runs on Windows too; -b is dropped; an answer that is empty is given as ''; an error of the program goes out; the links are not followed. -/
theorem sys_wrong1 : ¬SyscmdLaw (fun t d => relog "subprocess.check_output" (fun c => { c with kw := [(cs "stderr", cls "subprocess.DEVNULL"), (cs "env", dictV [(st "LC_ALL", st "de"), (st "A", st "1")])] }) (syscmdA t d)) := sys_wrong none [okN, .ok (st "t")] "linux" (by decide +kernel)
theorem sys_wrong2 : ¬SyscmdLaw (fun t _ => syscmdA t none) := sys_wrong (some (st "d")) [] "win32" (by decide +kernel)
theorem sys_wrong3 : ¬SyscmdLaw (fun t d => seen "sys.platform" (st "linux") (syscmdA t d)) := sys_wrong none [] "win32" (by decide +kernel)
theorem sys_wrong4 : ¬SyscmdLaw (fun t d => relog "subprocess.check_output" (fun c => { c with args := [V.list [st "file", t]] }) (syscmdA t d)) := sys_wrong none [okN, .ok (st "t")] "linux" (by decide +kernel)
theorem sys_wrong5 : ¬SyscmdLaw (fun t d => do let r ← syscmdA t d; if r = st "d" then return st "" else return r) := sys_wrong (some (st "d")) [okN, .ok (st "t"), .ok (bk "")] "linux" (by decide +kernel)
theorem sys_wrong6 : ¬SyscmdLaw (fun t d w s => match syscmdA t d w s with | (r, u) => if u.log.length = 3 then (.error (builtinX "CalledProcessError" [] []), u) else (r, u)) := sys_wrong none [okN, .ok (st "t"), .error (builtinX "CalledProcessError" [] [])] "linux" (by decide +kernel)
theorem sys_wrong7 : ¬SyscmdLaw (fun t d => without "_follow_symlinks" (syscmdA t d)) := sys_wrong none [okN, .ok (st "t")] "linux" (by decide +kernel)
theorem arc_wrong {p : O → O → O → M V} (e b l a) (q : String) (h : look [] (p e b l (tell a) (envS q)) ≠ look [] (archA e b l (tell a) (envS q))) : ¬ArchLaw p :=
  fun L => no0 (At := ArchitectureAt e (dflt b (st "")) (dflt l (st ""))) (m := archA e b l) architecture_iff [] _ _ h (L e b l _ _ (arg_iff.2 rfl) (arg_iff.2 rfl))
def B1 : O := some (st "8bit")
def swapA (a b : V) (e b' l : O) : M V := do let r ← archA e b' l; if r = a then return b else return r
/-- The default is sys.executable of the time of the call. -/
theorem arc_wrong1 : ¬ArchLaw (fun e b l => match e with | none => do let x ← glob "sys.executable"; archA (some x) b l | e => archA e b l) := arc_wrong none B1 none [.ok (st "x")] "linux" (by decide +kernel)
/-- The size is given in bytes. -/
theorem arc_wrong2 : ¬ArchLaw (swapA (Dt.tupleV [st "64bit", st ""]) (Dt.tupleV [st "8bit", st ""])) := arc_wrong none none none [okN, .ok (.int 8), .ok (st "x")] "linux" (by decide +kernel)
/-- PE for Windows is PE. -/
theorem arc_wrong3 : ¬ArchLaw (swapA (Dt.tupleV [st "32bit", st "WindowsPE"]) (Dt.tupleV [st "32bit", st "PE"])) := arc_wrong none B1 none [.ok (st "PE 32-bit executable for MS Windows")] "linux" (by decide +kernel)
/-- An answer about something else than a program is read too. -/
theorem arc_wrong4 : ¬ArchLaw (swapA (Dt.tupleV [st "8bit", st ""]) (Dt.tupleV [st "64bit", st "ELF"])) := arc_wrong none B1 none [.ok (st "ELF 64-bit core")] "linux" (by decide +kernel)
/-- The defaults of the platform hold for each executable. -/
theorem arc_wrong5 : ¬ArchLaw (swapA (Dt.tupleV [st "8bit", st ""]) (Dt.tupleV [st "8bit", st "WindowsPE"])) := arc_wrong none B1 none [.ok (st "")] "win32" (by decide +kernel)
/-- linkage is dropped; without an executable the program runs for ''. -/
theorem arc_wrong6 : ¬ArchLaw (fun e b _ => archA e b none) := arc_wrong none B1 (some (st "L")) [.ok (st "x")] "linux" (by decide +kernel)
theorem arc_wrong7 : ¬ArchLaw (fun e b l => do let _ ← call "_syscmd_file" [dflt e (st ""), st ""]; archA e b l) := arc_wrong (some (st "")) B1 none [] "linux" (by decide +kernel)
/-- An instance of a subclass of str as lib is no 'glibc', so that the version is left as it is. -/
theorem lib_wrong9 : ¬LibcLaw (fun n e l v c w s => blind (textSlot 9) (libcA n e l v c) w s) := lib_wrong X1 (some (.obj 9)) none none (readA ["GLIBC_2.9"]) ((libS).put [(textSlot 9, st "glibc")]) (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
