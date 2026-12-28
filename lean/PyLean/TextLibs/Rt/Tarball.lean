import PyLean.TextLibs.Rt.Opt2
import PyLean.TextLibs.Rt.Norm
import PyLean.TextLibs.Sh.Arch
import PyLean.TextLibs.Mb.Maildir

/-! `_make_tarball` of Lib/shutil.py on actual texts: the name of the archive, its compression, what is put in it and under which name -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Mb.Md (pj psplit)

/-- What was done outside, in its order: the list `log` of the object 7 -/
def logs (n : String) (a : List V) (r : V) : Mv V := fun s => match s.heap 7 "log" with | some (.lst l) => (.ok r, { s with heap := s.heap.set 7 "log" (.lst (l ++ [.tup (.str (cs n) :: a)])) }) | _ => (.error (.exc "unmodelled" []), s)
/-- The world of the call: which formats there are, the paths that exist, the current directory, and the ids of the owner and the group -/
structure TarW where
  sup : T → Bool
  exists_ : T → Bool
  cwd : T
  uid : V
  gid : V
def tarT (w : TarW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "import tarfile", [] => some (pure .none)
  | "os.path.dirname(_)", [.str t] => some (pure (.str (psplit t).1))
  | "os.path.exists(_)", [.str t] => some (pure (.bool (w.exists_ t)))
  | "os.makedirs(_)", [t] => some (logs "makedirs" [t] .none)
  | "_get_uid(_)", [_] => some (pure w.uid)
  | "_get_gid(_)", [_] => some (pure w.gid)
  | "tarfile.open(_, _)", [t, m] => some (logs "open" [t, m] (.name "tar"))
  | "_.add(_, _, filter=_)", [.name "tar", t, d, .clo _ f] => some (logs "add" (t :: d :: f) .none)
  | "_.close()", [.name "tar"] => some (logs "close" [] .none)
  | "os.path.join(_, _)", [.str a, .str b] => some (pure (.str (pj a b)))
  | "os.path.abspath(_)", [.str t] => some (pure (.str (Path.normpathPy (pj w.cwd t))))
  | _, _ => none
def tarQ (w : TarW) (n : String) (a : List V) : Option Bool := match n, a with
  | "_ZLIB_SUPPORTED", [] => some (w.sup (cs "gzip"))
  | "_BZ2_SUPPORTED", [] => some (w.sup (cs "bzip2"))
  | "_LZMA_SUPPORTED", [] => some (w.sup (cs "xz"))
  | "_ZSTD_SUPPORTED", [] => some (w.sup (cs "zst"))
  | _, _ => none
rtable tarT
rtable tarQ
abbrev Wtar (w : TarW) : World St V := vW (also (tarT w) base) (alsoT (tarQ w) cmps)
/-- The compressions and the endings of their files -/
def endings : List (T × T) := [(cs "gzip", cs "gz"), (cs "bzip2", cs "bz2"), (cs "xz", cs "xz"), (cs "zst", cs "zst")]
/-- The directory of a file named `base`: none if there is no slash, `/` if the only slash is the first character, and else what stands before the last slash, if there is no other slash before that one. -/
def Dir (base dir : T) : Prop := (47 ∉ base ∧ dir = []) ∨ (∃ n, 47 ∉ n ∧ base = 47 :: n ∧ dir = [47]) ∨ (∃ n q c, 47 ∉ n ∧ c ≠ 47 ∧ dir = q ++ [c] ∧ base = dir ++ 47 :: n)
/-- `_make_tarball(base, dir, compress, dry_run, owner, group, None, root)`. The compression is None or a text. A text that is none of gzip, bzip2, xz, zst, or one that this Python lacks, is a ValueError before anything is done. Else the archive is `base.tar`, with `.gz`, `.bz2`, `.xz` or `.zst` behind it. If the directory D of the name is not there, it is made. Then the archive is opened with `w|` and the ending, `dir` under `root` (as it is without a root) is added under the name `dir`, with the ids of the owner and the group for its filter, and the archive is closed. With a true `dry_run` none of this is done. The name is given back; with a root it is the normal path of it from the current directory. -/
def TarballLaw (f : TarW → V → V → V → V → V → V → V → V → Mv V) : Prop := ∀ (w : TarW) (s : St) (base dir D : T) (compress root : Option T) (dry owner group : V) (l : List V), s.heap 7 "log" = some (.lst l) → (∀ j, dry ≠ .obj j) → Dir base D →
  let opt (o : Option T) : V := (o.map V.str).getD .none
  let r := f w (.str base) (.str dir) (opt compress) dry owner group .none (opt root) s
  (∀ c, compress = some c → (¬∃ e, (c, e) ∈ endings ∧ w.sup c = true) → r = (.error (bad "ValueError" (cs "bad value for 'compress', or compression format not supported : " ++ c)), s)) ∧
  ∀ e name, (compress = none ∧ e = [] ∧ name = base ++ cs ".tar" ∨ ∃ c, compress = some c ∧ (c, e) ∈ endings ∧ w.sup c = true ∧ name = base ++ cs ".tar." ++ e) →
    r.1 = .ok (.str (match root with | none => name | some _ => norm (if name.head? = some 47 then name else if w.cwd = [] ∨ w.cwd.getLast? = some 47 then w.cwd ++ name else w.cwd ++ 47 :: name))) ∧
    r.2.heap = s.heap.set 7 "log" (.lst (l ++ if truthV dry = true then [] else (if D ≠ [] ∧ w.exists_ D = false then [.tup [.str (cs "makedirs"), .str D]] else []) ++
      [.tup [.str (cs "open"), .str name, .str (cs "w|" ++ e)], .tup [.str (cs "add"), .str (match root with | none => dir | some q => pj q dir), .str dir, w.gid, group, owner, w.uid], .tup [.str (cs "close")]]))
def TarballReal : Prop := TarballLaw fun w => makeTarball (Wtar w)
theorem dir_run {base D : T} (h : Dir base D) (e : T) (he : 47 ∉ e) : (psplit (base ++ e)).1 = D := by
  have tw : ∀ (n q : T), 47 ∉ n → ((q ++ 47 :: n).reverse.takeWhile (· ≠ 47)).reverse = n ∧ (n.reverse.takeWhile (· ≠ 47)).reverse = n := by
    intro n q h
    have h1 : ∀ x ∈ n.reverse, (decide (x ≠ 47)) = true := by intro x hx; simp at hx ⊢; rintro rfl; exact h hx
    constructor
    · rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos h1]; simp
    · have := List.takeWhile_append_of_pos (l₂ := []) h1; simp only [List.append_nil, List.takeWhile_nil] at this; rw [this, List.reverse_reverse]
  rcases h with ⟨h, rfl⟩ | ⟨n, h, rfl, rfl⟩ | ⟨n, q, c, h, hc, rfl, rfl⟩
  · have := (tw (base ++ e) [] (by simp [h, he])).2
    unfold psplit; dsimp only; rw [this]; simp
  · have := (tw (n ++ e) [] (by simp [h, he])).1
    unfold psplit; dsimp only; rw [show 47 :: n ++ e = [] ++ 47 :: (n ++ e) by simp, this]; simp
  · have := (tw (n ++ e) (q ++ [c]) (by simp [h, he])).1
    unfold psplit; dsimp only; rw [show (q ++ [c] ++ 47 :: n) ++ e = (q ++ [c]) ++ 47 :: (n ++ e) by simp, this]
    have e1 : ((q ++ [c]) ++ 47 :: (n ++ e)).take (((q ++ [c]) ++ 47 :: (n ++ e)).length - (n ++ e).length) = q ++ [c] ++ [47] := by
      rw [show (q ++ [c]) ++ 47 :: (n ++ e) = (q ++ [c] ++ [47]) ++ (n ++ e) by simp, List.length_append, Nat.add_sub_cancel, List.take_left]
    rw [e1]; simp [hc]
theorem set_same (h : Heap) (k : Nat) (a : String) (v : V) (e : h k a = some v) : h.set k a v = h := by funext j b; unfold Heap.set; split; (rename_i c; rw [c.1, c.2, e]); rfl
theorem set_set (h : Heap) (k : Nat) (a : String) (v w : V) : (h.set k a v).set k a w = h.set k a w := by funext j b; unfold Heap.set; split <;> rfl
theorem logs_run (n : String) (a : List V) (r : V) (s : St) (l : List V) (h : s.heap 7 "log" = some (.lst l)) : logs n a r s = (.ok r, { s with heap := s.heap.set 7 "log" (.lst (l ++ [.tup (.str (cs n) :: a)])) }) := by unfold logs; rw [h]
theorem tarballReal_proven : TarballReal := by
  intro w s base dir D compress root dry owner group l hl hd hD
  dsimp only
  have tm : ∀ c, tarMode (Wtar w) (.str c) s = match endings.find? (fun p => p.1 == c && w.sup p.1) with | some p => (.ok p.2, s) | none => (.error (bad "ValueError" (cs "bad value for 'compress', or compression format not supported : " ++ c)), s) := by
    intro c
    have f1 : isFormat (Wtar w) (.str c) "_ZLIB_SUPPORTED" "gzip" s = (.ok (w.sup (cs "gzip") && c == cs "gzip"), s) := by unfold isFormat; vrun []; cases w.sup (cs "gzip") <;> rfl
    have f2 : isFormat (Wtar w) (.str c) "_BZ2_SUPPORTED" "bzip2" s = (.ok (w.sup (cs "bzip2") && c == cs "bzip2"), s) := by unfold isFormat; vrun []; cases w.sup (cs "bzip2") <;> rfl
    have f3 : isFormat (Wtar w) (.str c) "_LZMA_SUPPORTED" "xz" s = (.ok (w.sup (cs "xz") && c == cs "xz"), s) := by unfold isFormat; vrun []; cases w.sup (cs "xz") <;> rfl
    have f4 : isFormat (Wtar w) (.str c) "_ZSTD_SUPPORTED" "zst" s = (.ok (w.sup (cs "zst") && c == cs "zst"), s) := by unfold isFormat; vrun []; cases w.sup (cs "zst") <;> rfl
    have q : ∀ x : T, (x == c) = (c == x) := fun x => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    unfold tarMode
    rw [show (Wtar w).isNone (.str c) = false from rfl, if_neg Bool.false_ne_true, bind_run, f1]
    simp only [endings, List.find?, q, Bool.and_comm (c == _)]
    cases w.sup (cs "gzip") && c == cs "gzip"
    · dsimp only; rw [if_neg Bool.false_ne_true, bind_run, f2]
      cases w.sup (cs "bzip2") && c == cs "bzip2"
      · dsimp only; rw [if_neg Bool.false_ne_true, bind_run, f3]
        cases w.sup (cs "xz") && c == cs "xz"
        · dsimp only; rw [if_neg Bool.false_ne_true, bind_run, f4]
          cases w.sup (cs "zst") && c == cs "zst"
          · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  refine ⟨fun c hc hn => ?_, fun e name he => ?_⟩
  · subst hc
    have : endings.find? (fun p => p.1 == c && w.sup p.1) = none := by
      rw [List.find?_eq_none]; intro p hp h; simp at h; exact hn ⟨p.2, by rw [← h.1]; exact hp, by rw [← h.1]; exact h.2⟩
    unfold makeTarball; simp only [Option.map_some, Option.getD_some, bind_run, tm, this]
  · have m1 : tarMode (Wtar w) ((compress.map V.str).getD .none) s = (.ok e, s) := by
      rcases he with ⟨rfl, rfl, _⟩ | ⟨c, rfl, h1, h2, _⟩
      · unfold tarMode; vrun [Option.map_none]
      · show tarMode (Wtar w) (.str c) s = _
        have : ∀ p ∈ endings, w.sup p.1 = true → endings.find? (fun q => q.1 == p.1 && w.sup q.1) = some p := by
          intro p hp hs; simp [endings] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> dsimp only at hs <;> simp only [endings, List.find?, hs] <;> simp [show ((cs "gzip") == cs "bzip2") = false from rfl, show ((cs "gzip") == cs "xz") = false from rfl, show ((cs "gzip") == cs "zst") = false from rfl, show ((cs "bzip2") == cs "xz") = false from rfl, show ((cs "bzip2") == cs "zst") = false from rfl, show ((cs "xz") == cs "zst") = false from rfl]
        rw [tm, this (c, e) h1 h2]
    have nm : ∃ t, name = base ++ t ∧ 47 ∉ t ∧ name = base ++ cs ".tar" ++ (if truthV ((compress.map V.str).getD .none) = true then cs "." ++ e else []) := by
      rcases he with ⟨rfl, rfl, rfl⟩ | ⟨c, rfl, h1, h2, rfl⟩
      · exact ⟨_, rfl, by decide, by simp [truthV]⟩
      · refine ⟨cs ".tar." ++ e, by simp, ?_, ?_⟩ <;> (simp [endings] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | simp [truthV, cs])
    obtain ⟨t, n1, n2, n3⟩ := nm
    have dn : (psplit name).1 = D := by rw [n1]; exact dir_run hD t n2
    have tc : truthM ((compress.map V.str).getD .none) s = (.ok (truthV ((compress.map V.str).getD .none)), s) := truthM_plain (by intro j; cases compress <;> simp) s
    have td : ∀ s, truthM dry s = (.ok (truthV dry), s) := truthM_plain hd
    have mk : makeDir (Wtar w) (.str D) .none dry s = (.ok (), if truthV dry = true ∨ D = [] ∨ w.exists_ D = true then s else { s with heap := s.heap.set 7 "log" (.lst (l ++ [.tup [.str (cs "makedirs"), .str D]])) }) := by
      unfold makeDir info
      cases D with
      | nil => vrun [List.isEmpty_nil]; simp
      | cons c D =>
        vrun [List.isEmpty_cons, td]
        cases hx : w.exists_ (c :: D) with
        | true => simp
        | false =>
          cases ht : truthV dry with
          | true => vrun [td, ht]; simp
          | false => vrun [td, ht, logs_run _ _ _ s l hl]; simp
    have ab : Path.normpathPy (pj w.cwd name) = norm (if name.head? = some 47 then name else if w.cwd = [] ∨ w.cwd.getLast? = some 47 then w.cwd ++ name else w.cwd ++ 47 :: name) := by rw [norm_is]; rfl
    unfold makeTarball
    simp only [bind_run, m1]
    vrun [tc, dn]
    rw [show (if truthV ((compress.map V.str).getD .none) = true then cs "." ++ e else []) = (if truthV ((compress.map V.str).getD .none) = true then cs "." ++ e else []) from rfl, ← n3]
    vrun [dn, mk, info]
    cases ht : truthV dry with
    | true =>
      simp only [true_or, if_true]; vrun [td, ht]
      cases root with
      | none => vrun [Option.map_none]; simp [set_same _ _ _ _ hl]
      | some q => vrun [Option.map_some, ab]; simp [set_same _ _ _ _ hl]
    | false =>
      simp only [Bool.false_eq_true, false_or]
      by_cases c : D = [] ∨ w.exists_ D = true
      · have c' : ¬(D ≠ [] ∧ w.exists_ D = false) := by rintro ⟨a, b⟩; rcases c with c | c; exact a c; rw [b] at c; cases c
        simp only [c, c', if_true, if_false]; vrun [td, ht]
        cases root with
        | none => vrun [Option.map_none, logs, hl, finallyX]; simp [set_set]
        | some q => vrun [Option.map_some, logs, hl, finallyX, ab]; simp [set_set]
      · have c' : D ≠ [] ∧ w.exists_ D = false := by rw [not_or] at c; exact ⟨c.1, by simpa using c.2⟩
        simp only [c, if_pos c', if_false]; vrun [td, ht]
        cases root with
        | none => vrun [Option.map_none, logs, finallyX]; simp [set_set]
        | some q => vrun [Option.map_some, logs, finallyX, ab]; simp [set_set]
end PyLean.TextLibs.Rt
