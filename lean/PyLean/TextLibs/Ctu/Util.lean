import PyLean.TextLibs.Dbm.Sqlite

/-! Lib/ctypes/util.py, CPython 3.15.2, for Linux: the functions that look for a library, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### `t.split(":")` -/
def ctuParts : T → List T
  | [] => [[]]
  | c :: r => if c = 58 then [] :: ctuParts r else match ctuParts r with | h :: l => (c :: h) :: l | [] => [[c]]
/-- The parts with a colon between them -/
def ctuGlue : List T → T
  | [] => []
  | [p] => p
  | p :: q :: l => p ++ 58 :: ctuGlue (q :: l)
def CtuParts (t : T) (l : List T) : Prop := l ≠ [] ∧ ctuGlue l = t ∧ ∀ p ∈ l, ¬(58 : Nat) ∈ p
theorem ctuParts_good (t : T) : CtuParts t (ctuParts t) := by
  induction t with
  | nil => exact ⟨by simp [ctuParts], rfl, by simp [ctuParts]⟩
  | cons c r ih =>
    obtain ⟨n, g, m⟩ := ih
    unfold ctuParts
    split
    · rename_i e; subst e
      cases h : ctuParts r with
      | nil => exact absurd h n
      | cons q l => rw [h] at g m; exact ⟨by simp, by simp only [ctuGlue, List.nil_append, g], fun p k => by rcases List.mem_cons.1 k with e | e; (subst e; simp); exact m p e⟩
    · rename_i e
      cases h : ctuParts r with
      | nil => exact absurd h n
      | cons q l =>
        rw [h] at g m
        refine ⟨by simp, ?_, fun p k => ?_⟩
        · cases l with
          | nil => simp only [ctuGlue] at g ⊢; rw [g]
          | cons a l => simp only [ctuGlue, List.cons_append] at g ⊢; rw [g]
        · rcases List.mem_cons.1 k with e' | e'
          · subst e'; simp only [List.mem_cons, not_or]; exact ⟨fun x => e x.symm, m q (by simp)⟩
          · exact m p (List.mem_cons_of_mem _ e')
theorem ctuParts_one {p : T} (h : ¬(58 : Nat) ∈ p) : ctuParts p = [p] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    unfold ctuParts; rw [if_neg fun e => h.1 e.symm, ih h.2]
theorem ctuParts_more {p r : T} (h : ¬(58 : Nat) ∈ p) : ctuParts (p ++ 58 :: r) = p :: ctuParts r := by
  induction p with
  | nil => simp [ctuParts]
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append]; conv => lhs; unfold ctuParts
    rw [if_neg fun e => h.1 e.symm, ih h.2]
theorem ctuParts_glue : ∀ l : List T, l ≠ [] → (∀ p ∈ l, ¬(58 : Nat) ∈ p) → ctuParts (ctuGlue l) = l
  | [], n, _ => absurd rfl n
  | [p], _, h => ctuParts_one (h p (by simp))
  | p :: q :: l, _, h => by
    unfold ctuGlue; rw [ctuParts_more (h p (by simp)), ctuParts_glue (q :: l) (by simp) fun x m => h x (List.mem_cons_of_mem _ m)]
theorem ctuParts_iff {t l} : CtuParts t l ↔ l = ctuParts t := ⟨fun ⟨n, g, m⟩ => by rw [← g, ctuParts_glue l n m], fun e => e ▸ ctuParts_good t⟩

def ctuPipe : V := cls "subprocess.PIPE"
def ctuNull : V := cls "subprocess.DEVNULL"
/-- _is_elf(filename) (:206-213) -/
def ctuElf (n : V) : L V := do match ← tryL (α := V) (do let f ← fn "io.open" [n, st "br"] []; Cs.withV f (fun g => (do let t ← me g "read" [.int 4] []; lift (eqZ t (bytesV [127, 69, 76, 70])) >>= fun b => return b : L V)) >>= fun v => return v) ["FileNotFoundError"] with | .inl _e => (return V.bool false) | .inr v => (return v)
def CtuElf (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "io.open" [n, st "br"] s []) z' fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "read" [.int 4] [] w s z' fun t s => EqZ w z' t (bytesV [127, 69, 76, 70]) s fun b s => z' = (.ok (b), s)) w s z) z' fun v s => z' = (.ok (v), s)) ["FileNotFoundError"] y (fun _e s => y = (.ok (V.bool false), s)) (fun v s => y = (.ok (v), s))
theorem ctuElf_iff {n w s y} : CtuElf n w s y ↔ Gives (ctuElf n) w s y := by
  unfold CtuElf ctuElf; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `"%s" % re.escape(name)`; re.escape() gives a str or bytes. -/
def ctuEsc (n : V) : L T := do let e ← fn "re.escape" [n] []; optL (strOf e) (fun t => (return t)) (do if (rawIn e).isSome = true then lift (repA e) >>= fun t => return t else fail badShape)
def CtuEsc (n : V) (w : World) (s : S) (y : R T) : Prop := On (w.ask "re.escape" [n] s []) y fun e s => (∀ t, (strOf e) = some t → y = (.ok (t), s)) ∧ ((strOf e) = none → ((rawIn e).isSome = true → RepW w y .whole e s fun t s => y = (.ok (t), s)) ∧ (¬((rawIn e).isSome = true) → y = (.error badShape, s)))
theorem ctuEsc_iff {n w s y} : CtuEsc n w s y ↔ Gives (ctuEsc n) w s y := by
  unfold CtuEsc ctuEsc; exact step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure) (gives_raise))
/-- `[^\(\)\s]*libN\.[^\(\)\s]*` -/
def ctuExpr (t : T) : V := .str (cs "[^\\(\\)\\s]*lib" ++ (t ++ cs "\\.[^\\(\\)\\s]*"))
/-- (:222-224) -/
def ctuCompiler (_u : Unit) : L V := do let c ← fn "shutil.which" [st "gcc"] []; let b ← lift (truthM c); if b = true then return c else fn "shutil.which" [st "cc"] [] >>= fun c => return c
def CtuCompiler (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "shutil.which" [st "gcc"] s []) y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (c), s)) ∧ (¬b = true → On (w.ask "shutil.which" [st "cc"] s []) y fun c s => y = (.ok (c), s))
theorem ctuCompiler_iff {_u w s y} : CtuCompiler _u w s y ↔ Gives (ctuCompiler _u) w s y := by
  unfold CtuCompiler ctuCompiler; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- (:246-251) -/
def ctuShut (k : Names) (t : V) : L V := do match ← tryL (α := V) (do let _ ← me t "close" [] k; return V.none) ["FileNotFoundError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def CtuShut (k : Names) (t : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK t "close" [] k w s z' fun _ s => z' = (.ok (V.none), s)) ["FileNotFoundError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem ctuShut_iff {k t w s y} : CtuShut k t w s y ↔ Gives (ctuShut k t) w s y := by
  unfold CtuShut ctuShut; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- (:231-244): the bytes that gcc writes, or nil when it cannot be started -/
def ctuRun (c n t : V) : L V := do let f ← rd t "name"; let l ← lift (plusM "+" (st "-l") n); let a ← lift (newOf [c, st "-Wl,-t", st "-o", f, l]); let e ← fn "dict" [cls "os.environ"] []; let _ ← lift (itemSet e (st "LC_ALL") (st "C")); let _ ← lift (itemSet e (st "LANG") (st "C")); match ← tryL (α := V) (fn "subprocess.Popen" [a] [(cs "stdout", ctuPipe), (cs "stderr", cls "subprocess.STDOUT"), (cs "env", e)] >>= fun p => return p) ["OSError"] with | .inl _e => (return V.nil) | .inr p => (Cs.withV p (fun _q => (do let o ← rd p "stdout"; me o "read" [] [] >>= fun v => return v : L V)) >>= fun v => return v)
def CtuRun (c n t : V) (w : World) (s : S) (y : R V) : Prop := ReadP t "name" w s y fun f s => PlusAt "+" (st "-l") n w s y fun l s => NewOf [c, st "-Wl,-t", st "-o", f, l] s y fun a s => On (w.ask "dict" [cls "os.environ"] s []) y fun e s => ItemSet e (st "LC_ALL") (st "C") w s y fun s => ItemSet e (st "LANG") (st "C") w s y fun s => Caught (fun z' : R V => On (w.ask "subprocess.Popen" [a] s [(cs "stdout", ctuPipe), (cs "stderr", cls "subprocess.STDOUT"), (cs "env", e)]) z' fun p s => z' = (.ok (p), s)) ["OSError"] y (fun _e s => y = (.ok (V.nil), s)) (fun p s => Behind (fun z => Cs.WithV p (fun _q s z' => ReadP p "stdout" w s z' fun o s => MethK o "read" [] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s))
theorem ctuRun_iff {c n t w s y} : CtuRun c n t w s y ↔ Gives (ctuRun c n t) w s y := by
  unfold CtuRun ctuRun; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- (:229-251) -/
def ctuTrace (c n : V) : L V := do let t ← fn "tempfile.NamedTemporaryFile" [] []; match ← tryL (α := V) (ctuRun c n t >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← ctuShut (handling e) t; fail e) | .inr v => (do let _ ← ctuShut [] t; return v)
def CtuTrace (c n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "tempfile.NamedTemporaryFile" [] s []) y fun t s => Caught (fun z' : R V => Behind (CtuRun c n t w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (CtuShut (handling e) t w s) y fun _ s => y = (.error e, s)) (fun v s => Behind (CtuShut [] t w s) y fun _ s => y = (.ok (v), s))
theorem ctuTrace_iff {c n w s y} : CtuTrace c n w s y ↔ Gives (ctuTrace c n) w s y := by
  unfold CtuTrace ctuTrace; exact step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => ctuRun_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => ctuShut_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => ctuShut_iff) fun _ _ => gives_pure)
/-- `for file in l: if _is_elf(file): return os.fsdecode(file)`, or None -/
def ctuFirst (l : V) : L V := do let r ← forB l fun file => (do let b ← askF "_is_elf" [file] []; if b = true then do let r ← fn "os.fsdecode" [file] []; return some r else return none); optL r (fun v => (return v)) (return V.none)
def CtuFirst (l : V) (w : World) (s : S) (y : R V) : Prop := ForB l (fun file s z' => Behind (AskF "_is_elf" [file] [] w s) z' fun b s => (b = true → On (w.ask "os.fsdecode" [file] s []) z' fun r s => z' = (.ok (some r), s)) ∧ (¬b = true → z' = (.ok (none), s))) w s y fun r s => (∀ v, r = some v → y = (.ok (v), s)) ∧ (r = none → y = (.ok (V.none), s))
theorem ctuFirst_iff {l w s y} : CtuFirst l w s y ↔ Gives (ctuFirst l) w s y := by
  unfold CtuFirst ctuFirst; exact forB_iff (fun _ _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) fun _ _ => optL_iff (fun _ => gives_pure) (gives_pure)
/-- _findLib_gcc(name) (:215-262) -/
def ctuGcc (n : V) : L V := do let t ← ctuEsc n; let x ← fn "os.fsencode" [ctuExpr t] []; let c ← ctuCompiler (); let b ← lift (truthM c); if b = true then do let v ← ctuTrace c n; if v = .nil then return V.none else do let l ← fn "re.findall" [x, v] []; let b ← lift (truthM l); if b = true then ctuFirst l else return V.none else return V.none
def CtuGcc (n : V) (w : World) (s : S) (y : R V) : Prop := Behind (CtuEsc n w s) y fun t s => On (w.ask "os.fsencode" [ctuExpr t] s []) y fun x s => Behind (CtuCompiler () w s) y fun c s => Truth c w s y fun b s => (b = true → Behind (CtuTrace c n w s) y fun v s => (v = .nil → y = (.ok (V.none), s)) ∧ (¬v = .nil → On (w.ask "re.findall" [x, v] s []) y fun l s => Truth l w s y fun b s => (b = true → CtuFirst l w s y) ∧ (¬b = true → y = (.ok (V.none), s)))) ∧ (¬b = true → y = (.ok (V.none), s))
theorem ctuGcc_iff {n w s y} : CtuGcc n w s y ↔ Gives (ctuGcc n) w s y := by
  unfold CtuGcc ctuGcc; exact behind_iff (fun _ => ctuEsc_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctuCompiler_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ctuTrace_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ctuFirst_iff) (gives_pure))) (gives_pure)
/-- (:293-300): what objdump writes, or nil when it cannot be started -/
def ctuDump (o f : V) : L V := do match ← tryL (α := V) (fn "subprocess.Popen" [V.list [o, st "-p", st "-j", st ".dynamic", f]] [(cs "stdout", ctuPipe), (cs "stderr", ctuNull)] >>= fun p => return p) ["OSError"] with | .inl _e => (return V.nil) | .inr p => (Cs.withV p (fun _q => (do let o ← rd p "stdout"; me o "read" [] [] >>= fun v => return v : L V)) >>= fun v => return v)
def CtuDump (o f : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "subprocess.Popen" [V.list [o, st "-p", st "-j", st ".dynamic", f]] s [(cs "stdout", ctuPipe), (cs "stderr", ctuNull)]) z' fun p s => z' = (.ok (p), s)) ["OSError"] y (fun _e s => y = (.ok (V.nil), s)) (fun p s => Behind (fun z => Cs.WithV p (fun _q s z' => ReadP p "stdout" w s z' fun o s => MethK o "read" [] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s))
theorem ctuDump_iff {o f w s y} : CtuDump o f w s y ↔ Gives (ctuDump o f) w s y := by
  unfold CtuDump ctuDump; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- `os.fsdecode(m.group(1))` -/
def ctuGroup (m : V) : L V := do let g ← me m "group" [.int 1] []; fn "os.fsdecode" [g] [] >>= fun r => return r
def CtuGroup (m : V) (w : World) (s : S) (y : R V) : Prop := MethK m "group" [.int 1] [] w s y fun g s => On (w.ask "os.fsdecode" [g] s []) y fun r s => y = (.ok (r), s)
theorem ctuGroup_iff {m w s y} : CtuGroup m w s y ↔ Gives (ctuGroup m) w s y := by
  unfold CtuGroup ctuGroup; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- _get_soname(f) (:284-304) -/
def ctuSoname (f : V) : L V := do let b ← lift (truthM f); if b = true then do let o ← fn "shutil.which" [st "objdump"] []; let b ← lift (truthM o); if b = true then do let v ← ctuDump o f; if v = .nil then return V.none else do let m ← fn "re.search" [bytesV (cs "\\sSONAME\\s+([^\\s]+)"), v] []; let b ← lift (truthM m); if b = true then ctuGroup m else return V.none else return V.none else return V.none
def CtuSoname (f : V) (w : World) (s : S) (y : R V) : Prop := Truth f w s y fun b s => (b = true → On (w.ask "shutil.which" [st "objdump"] s []) y fun o s => Truth o w s y fun b s => (b = true → Behind (CtuDump o f w s) y fun v s => (v = .nil → y = (.ok (V.none), s)) ∧ (¬v = .nil → On (w.ask "re.search" [bytesV (cs "\\sSONAME\\s+([^\\s]+)"), v] s []) y fun m s => Truth m w s y fun b s => (b = true → CtuGroup m w s y) ∧ (¬b = true → y = (.ok (V.none), s)))) ∧ (¬b = true → y = (.ok (V.none), s))) ∧ (¬b = true → y = (.ok (V.none), s))
theorem ctuSoname_iff {f w s y} : CtuSoname f w s y ↔ Gives (ctuSoname f) w s y := by
  unfold CtuSoname ctuSoname; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ctuDump_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ctuGroup_iff) (gives_pure))) (gives_pure)) (gives_pure)
/-- The table of machines of _findSoname_ldconfig() -/
def ctuAbi (t : T) : T := if t = cs "x86_64-64" then cs "libc6,x86-64" else if t = cs "ppc64-64" ∨ t = cs "sparc64-64" ∨ t = cs "s390x-64" then cs "libc6,64bit" else if t = cs "ia64-64" then cs "libc6,IA-64" else cs "libc6"
def CtuAbi (t r : T) : Prop := (∀ p ∈ [("x86_64-64", "libc6,x86-64"), ("ppc64-64", "libc6,64bit"), ("sparc64-64", "libc6,64bit"), ("s390x-64", "libc6,64bit"), ("ia64-64", "libc6,IA-64")], t = cs p.1 → r = cs p.2) ∧
  ((∀ p ∈ ["x86_64-64", "ppc64-64", "sparc64-64", "s390x-64", "ia64-64"], ¬t = cs p) → r = cs "libc6")
theorem ctuAbi_iff {t r} : CtuAbi t r ↔ r = ctuAbi t := by
  unfold CtuAbi ctuAbi
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨⟨a, b, c, d, e⟩, f⟩
    split
    · rename_i h; exact a h
    · rename_i h1; split
      · rename_i h; rcases h with h | h | h
        · exact b h
        · exact c h
        · exact d h
      · rename_i h2; split
        · rename_i h; exact e h
        · rename_i h3; simp only [not_or] at h2; exact f ⟨h1, h2.1, h2.2.1, h2.2.2, h3⟩
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h; rw [if_pos h]
    · rintro rfl; decide
    · rintro rfl; decide
    · rintro rfl; decide
    · rintro rfl; decide
    · rintro ⟨h1, h2, h3, h4, h5⟩; rw [if_neg h1, if_neg (by simp only [not_or]; exact ⟨h2, h3, h4⟩), if_neg h5]
/-- (:385-388) -/
def ctuMachine (_u : Unit) : L T := do let n ← fn "struct.calcsize" [st "l"] []; let b ← lift (eqNum n 4); let b ← lift (truthM b); let u ← fn "os.uname" [] []; let m ← rd u "machine"; optL (strOf m) (fun t => (return (t ++ cs (if b = true then "-32" else "-64")))) (fail badShape)
def CtuMachine (_u : Unit) (w : World) (s : S) (y : R T) : Prop := On (w.ask "struct.calcsize" [st "l"] s []) y fun n s => EqNum n 4 w s y fun b s => Truth b w s y fun b s => On (w.ask "os.uname" [] s []) y fun u s => ReadP u "machine" w s y fun m s => (∀ t, (strOf m) = some t → y = (.ok ((t ++ cs (if b = true then "-32" else "-64"))), s)) ∧ ((strOf m) = none → y = (.error badShape, s))
theorem ctuMachine_iff {_u w s y} : CtuMachine _u w s y ↔ Gives (ctuMachine _u) w s y := by
  unfold CtuMachine ctuMachine; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- The dict env of the call in _findSoname_ldconfig(), which is made for it, as the list before it is: the first number is the moment of both, and the second tells them apart. -/
def ctuEnv : M V := newM 1 (.dict (V.list [V.list [st "LC_ALL", st "C"], V.list [st "LANG", st "C"]]))
def CtuEnv {β : Type} (_ : World) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 1 (.dict (V.list [V.list [st "LC_ALL", st "C"], V.list [st "LANG", st "C"]]))) s
theorem ctuEnv_iff {β : Type} {w s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CtuEnv w s y K ↔ y = Then (ctuEnv w s) k := h _ _
/-- _findSoname_ldconfig(name) (:383-411) -/
def ctuConf (n : V) : L V := do let m ← ctuMachine (); let a := ctuAbi m; let t ← ctuEsc n; let x ← fn "os.fsencode" [.str (cs "\\s+(lib" ++ (t ++ (cs "\\.[^\\s]+)\\s+\\(" ++ a)))] []; match ← tryL (α := V) (do let a ← lift (newOf [st "/sbin/ldconfig", st "-p"]); let e ← lift (ctuEnv ); let p ← fn "subprocess.Popen" [a] [(cs "stdin", ctuNull), (cs "stderr", ctuNull), (cs "stdout", ctuPipe), (cs "env", e)]; Cs.withV p (fun q => (do let o ← rd q "stdout"; let o ← me o "read" [] []; let m ← fn "re.search" [x, o] []; let b ← lift (truthM m); if b = true then ctuGroup m else return V.none : L V)) >>= fun v => return v) ["OSError"] with | .inl _e => (return V.none) | .inr v => (return v)
def CtuConf (n : V) (w : World) (s : S) (y : R V) : Prop := Behind (CtuMachine () w s) y fun m s => ∀ a, CtuAbi m a → Behind (CtuEsc n w s) y fun t s => On (w.ask "os.fsencode" [.str (cs "\\s+(lib" ++ (t ++ (cs "\\.[^\\s]+)\\s+\\(" ++ a)))] s []) y fun x s => Caught (fun z' : R V => NewOf [st "/sbin/ldconfig", st "-p"] s z' fun a s => CtuEnv  w s z' fun e s => On (w.ask "subprocess.Popen" [a] s [(cs "stdin", ctuNull), (cs "stderr", ctuNull), (cs "stdout", ctuPipe), (cs "env", e)]) z' fun p s => Behind (fun z => Cs.WithV p (fun q s z' => ReadP q "stdout" w s z' fun o s => MethK o "read" [] [] w s z' fun o s => On (w.ask "re.search" [x, o] s []) z' fun m s => Truth m w s z' fun b s => (b = true → CtuGroup m w s z') ∧ (¬b = true → z' = (.ok (V.none), s))) w s z) z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem ctuConf_iff {n w s y} : CtuConf n w s y ↔ Gives (ctuConf n) w s y := by
  unfold CtuConf ctuConf; exact behind_iff (fun _ => ctuMachine_iff) fun _ _ => (one_iff fun _ => ctuAbi_iff).trans (behind_iff (fun _ => ctuEsc_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => ctuEnv_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ctuGroup_iff) (gives_pure)) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- `v.split(":")` for the str that os.environ gives -/
def ctuPaths (v : V) : L (List T) := optL (strOf v) (fun t => (do let l := ctuParts t; return l)) (fail badShape)
def CtuPaths (v : V) (_ : World) (s : S) (y : R (List T)) : Prop := (∀ t, (strOf v) = some t → ∀ l, CtuParts t l → y = (.ok (l), s)) ∧ ((strOf v) = none → y = (.error badShape, s))
theorem ctuPaths_iff {v w s y} : CtuPaths v w s y ↔ Gives (ctuPaths v) w s y := by
  unfold CtuPaths ctuPaths; exact optL_iff (fun _ => (one_iff fun _ => ctuParts_iff).trans (gives_pure)) (gives_raise)
/-- The directories of LD_LIBRARY_PATH -/
def ctuOver (b : Bool) (p : V) : L (List T) := do if b = true then ctuPaths p else return ([] : List T)
def CtuOver (b : Bool) (p : V) (w : World) (s : S) (y : R (List T)) : Prop := (b = true → CtuPaths p w s y) ∧ (¬b = true → y = (.ok (([] : List T)), s))
theorem ctuOver_iff {b p w s y} : CtuOver b p w s y ↔ Gives (ctuOver b p) w s y := by
  unfold CtuOver ctuOver; exact gives_if (ctuPaths_iff) (gives_pure)
/-- (:424-434) -/
def ctuSearch (x a : V) : L V := do let p ← fn "subprocess.Popen" [a] [(cs "stdout", ctuPipe), (cs "stderr", ctuPipe)]; let r ← me p "communicate" [] []; let r ← lift (unpackS 2 r); let o ← fn "os.fsdecode" [nthV r 0] []; let l ← fn "re.findall" [x, o] []; ctuFirst l
def CtuSearch (x a : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "subprocess.Popen" [a] s [(cs "stdout", ctuPipe), (cs "stderr", ctuPipe)]) y fun p s => MethK p "communicate" [] [] w s y fun r s => UnpackS 2 r w s y fun r s => On (w.ask "os.fsdecode" [nthV r 0] s []) y fun o s => On (w.ask "re.findall" [x, o] s []) y fun l s => CtuFirst l w s y
theorem ctuSearch_iff {x a w s y} : CtuSearch x a w s y ↔ Gives (ctuSearch x a) w s y := by
  unfold CtuSearch ctuSearch; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => ctuFirst_iff
/-- _findLib_ld(name) (:413-437) -/
def ctuLd (n : V) : L V := do let t ← ctuEsc n; let p ← fn "os.environ.get" [st "LD_LIBRARY_PATH"] []; let b ← lift (truthM p); let l ← ctuOver b p; let f ← lift (fmtA n); let a ← lift (newOf ([st "ld", st "-t"] ++ (l.flatMap fun d => [st "-L", .str d]) ++ [st "-o", st "/dev/null", .str (cs "-l" ++ f)])); match ← tryL (α := V) (ctuSearch (ctuExpr t) a >>= fun v => return v) ["Exception"] with | .inl _e => (return V.none) | .inr v => (return v)
def CtuLd (n : V) (w : World) (s : S) (y : R V) : Prop := Behind (CtuEsc n w s) y fun t s => On (w.ask "os.environ.get" [st "LD_LIBRARY_PATH"] s []) y fun p s => Truth p w s y fun b s => Behind (CtuOver b p w s) y fun l s => FmtA n w s y fun f s => NewOf ([st "ld", st "-t"] ++ (l.flatMap fun d => [st "-L", .str d]) ++ [st "-o", st "/dev/null", .str (cs "-l" ++ f)]) s y fun a s => Caught (fun z' : R V => Behind (CtuSearch (ctuExpr t) a w s) z' fun v s => z' = (.ok (v), s)) ["Exception"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem ctuLd_iff {n w s y} : CtuLd n w s y ↔ Gives (ctuLd n) w s y := by
  unfold CtuLd ctuLd; exact behind_iff (fun _ => ctuEsc_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => ctuOver_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => ctuSearch_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- find_library(name) (:439-442) -/
def ctuFind (n : V) : L V := do let r ← fn "_findSoname_ldconfig" [n] []; let b ← lift (truthM r); if b = true then return r else do let g ← fn "_findLib_gcc" [n] []; let r ← fn "_get_soname" [g] []; let b ← lift (truthM r); if b = true then return r else do let g ← fn "_findLib_ld" [n] []; fn "_get_soname" [g] [] >>= fun r => return r
def CtuFind (n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_findSoname_ldconfig" [n] s []) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → On (w.ask "_findLib_gcc" [n] s []) y fun g s => On (w.ask "_get_soname" [g] s []) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → On (w.ask "_findLib_ld" [n] s []) y fun g s => On (w.ask "_get_soname" [g] s []) y fun r s => y = (.ok (r), s)))
theorem ctuFind_iff {n w s y} : CtuFind n w s y ↔ Gives (ctuFind n) w s y := by
  unfold CtuFind ctuFind; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))

/-! ### test() -/
/-- `print(find_library(n))` for each n of k -/
def ctuFinds (k : List String) : L V := do let _ ← forL (V.list (k.map st)) () fun _ n => (do let r ← fn "find_library" [n] []; let _ ← fn "print" [r] []; return () : L Unit); return V.none
def CtuFinds (k : List String) (w : World) (s : S) (y : R V) : Prop := For (V.list (k.map st)) () (fun _ n s z' => On (w.ask "find_library" [n] s []) z' fun r s => On (w.ask "print" [r] s []) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem ctuFinds_iff {k w s y} : CtuFinds k w s y ↔ Gives (ctuFinds k) w s y := by
  unfold CtuFinds ctuFinds; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `print(cdll.LoadLibrary(n))` for each n of k -/
def ctuLoads (c : V) (k : List String) : L V := do let _ ← forL (V.list (k.map st)) () fun _ n => (do let r ← me c "LoadLibrary" [n] []; let _ ← fn "print" [r] []; return () : L Unit); return V.none
def CtuLoads (c : V) (k : List String) (w : World) (s : S) (y : R V) : Prop := For (V.list (k.map st)) () (fun _ n s z' => MethK c "LoadLibrary" [n] [] w s z' fun r s => On (w.ask "print" [r] s []) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s)
theorem ctuLoads_iff {c k w s y} : CtuLoads c k w s y ↔ Gives (ctuLoads c k) w s y := by
  unfold CtuLoads ctuLoads; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `print(f"t{v}")` -/
def ctuSays (t : String) (v : V) : L V := do let f ← lift (fmtA v); let _ ← fn "print" [.str (cs t ++ f)] []; return V.none
def CtuSays (t : String) (v : V) (w : World) (s : S) (y : R V) : Prop := FmtA v w s y fun f s => On (w.ask "print" [.str (cs t ++ f)] s []) y fun _ s => y = (.ok (V.none), s)
theorem ctuSays_iff {t v w s y} : CtuSays t v w s y ↔ Gives (ctuSays t v) w s y := by
  unfold CtuSays ctuSays; exact step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- (:458-460) -/
def ctuWindows (c : V) : L V := do let m ← rd c "msvcrt"; let _ ← fn "print" [m] []; let m ← me c "load" [st "msvcrt"] []; let _ ← fn "print" [m] []; ctuFinds ["msvcrt"]
def CtuWindows (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "msvcrt" w s y fun m s => On (w.ask "print" [m] s []) y fun _ s => MethK c "load" [st "msvcrt"] [] w s y fun m s => On (w.ask "print" [m] s []) y fun _ s => CtuFinds ["msvcrt"] w s y
theorem ctuWindows_iff {c w s y} : CtuWindows c w s y ↔ Gives (ctuWindows c) w s y := by
  unfold CtuWindows ctuWindows; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => ctuFinds_iff
/-- (:478-479), (:484-485), for the member n -/
def ctuUsing (c d : V) (n : String) : L V := do let r ← rd (cls "os") "RTLD_MEMBER"; let v ← app d [st n, r] []; let _ ← ctuSays "Using CDLL(name, os.RTLD_MEMBER): " v; let v ← me c "LoadLibrary" [st n] []; ctuSays "Using cdll.LoadLibrary(): " v
def CtuUsing (c d : V) (n : String) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "os") "RTLD_MEMBER" w s y fun r s => Called d [st n, r] [] w s y fun v s => Behind (CtuSays "Using CDLL(name, os.RTLD_MEMBER): " v w s) y fun _ s => MethK c "LoadLibrary" [st n] [] w s y fun v s => CtuSays "Using cdll.LoadLibrary(): " v w s y
theorem ctuUsing_iff {c d n w s y} : CtuUsing c d n w s y ↔ Gives (ctuUsing c d n) w s y := by
  unfold CtuUsing ctuUsing; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => ctuSays_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => ctuSays_iff
/-- (:486-487), (:488-489) -/
def ctuBoth (c : V) (n t : String) : L V := do let v ← fn "find_library" [st n] []; let _ ← ctuSays t v; let f ← rd c "LoadLibrary"; let v ← fn "find_library" [st n] []; let v ← app f [v] []; ctuSays t v
def CtuBoth (c : V) (n t : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "find_library" [st n] s []) y fun v s => Behind (CtuSays t v w s) y fun _ s => ReadP c "LoadLibrary" w s y fun f s => On (w.ask "find_library" [st n] s []) y fun v s => Called f [v] [] w s y fun v s => CtuSays t v w s y
theorem ctuBoth_iff {c n t w s y} : CtuBoth c n t w s y ↔ Gives (ctuBoth c n t) w s y := by
  unfold CtuBoth ctuBoth; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctuSays_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => ctuSays_iff
/-- (:476-489) -/
def ctuAix (c : V) : L V := do let d ← fn "import" [st "ctypes", st "CDLL"] []; let m ← rd (cls "sys") "maxsize"; let b ← lift (ltZ m (.int 4294967296)); let b ← lift (truthM b); if b = true then do let _ ← ctuUsing c d "libc.a(shr.o)"; let _ ← ctuFinds ["rpm"]; let _ ← ctuLoads c ["librpm.so"]; let _ ← ctuBoth c "crypt" "crypt\t:: "; ctuBoth c "crypto" "crypto\t:: " else do let _ ← ctuUsing c d "libc.a(shr_64.o)"; let _ ← ctuBoth c "crypt" "crypt\t:: "; ctuBoth c "crypto" "crypto\t:: "
def CtuAix (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "ctypes", st "CDLL"] s []) y fun d s => ReadP (cls "sys") "maxsize" w s y fun m s => LtZ m (.int 4294967296) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (CtuUsing c d "libc.a(shr.o)" w s) y fun _ s => Behind (CtuFinds ["rpm"] w s) y fun _ s => Behind (CtuLoads c ["librpm.so"] w s) y fun _ s => Behind (CtuBoth c "crypt" "crypt\t:: " w s) y fun _ s => CtuBoth c "crypto" "crypto\t:: " w s y) ∧ (¬b = true → Behind (CtuUsing c d "libc.a(shr_64.o)" w s) y fun _ s => Behind (CtuBoth c "crypt" "crypt\t:: " w s) y fun _ s => CtuBoth c "crypto" "crypto\t:: " w s y)
theorem ctuAix_iff {c w s y} : CtuAix c w s y ↔ Gives (ctuAix c) w s y := by
  unfold CtuAix ctuAix; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ctuUsing_iff) fun _ _ => behind_iff (fun _ => ctuFinds_iff) fun _ _ => behind_iff (fun _ => ctuLoads_iff) fun _ _ => behind_iff (fun _ => ctuBoth_iff) fun _ _ => ctuBoth_iff) (behind_iff (fun _ => ctuUsing_iff) fun _ _ => behind_iff (fun _ => ctuBoth_iff) fun _ _ => ctuBoth_iff)
/-- `v.startswith("aix")`, for a str -/
def ctuIsAix (v : V) : L Bool := optL (strOf v) (fun t => (return (cs "aix").isPrefixOf t)) (fail badShape)
def CtuIsAix (v : V) (_ : World) (s : S) (y : R Bool) : Prop := (∀ t, (strOf v) = some t → y = (.ok ((cs "aix").isPrefixOf t), s)) ∧ ((strOf v) = none → y = (.error badShape, s))
theorem ctuIsAix_iff {v w s y} : CtuIsAix v w s y ↔ Gives (ctuIsAix v) w s y := by
  unfold CtuIsAix ctuIsAix; exact optL_iff (fun _ => gives_pure) (gives_raise)
/-- (:463-493) -/
def ctuPosix (c : V) : L V := do let _ ← ctuFinds ["m", "c", "bz2"]; let p ← rd (cls "sys") "platform"; let b ← lift (eqZ p (st "darwin")); let b ← lift (truthM b); if b = true then ctuLoads c ["libm.dylib", "libcrypto.dylib", "libSystem.dylib", "System.framework/System"] else do let p ← rd (cls "sys") "platform"; let b ← ctuIsAix p; if b = true then ctuAix c else do let _ ← ctuLoads c ["libm.so", "libcrypt.so"]; ctuFinds ["crypt"]
def CtuPosix (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (CtuFinds ["m", "c", "bz2"] w s) y fun _ s => ReadP (cls "sys") "platform" w s y fun p s => EqZ w y p (st "darwin") s fun b s => Truth b w s y fun b s => (b = true → CtuLoads c ["libm.dylib", "libcrypto.dylib", "libSystem.dylib", "System.framework/System"] w s y) ∧ (¬b = true → ReadP (cls "sys") "platform" w s y fun p s => Behind (CtuIsAix p w s) y fun b s => (b = true → CtuAix c w s y) ∧ (¬b = true → Behind (CtuLoads c ["libm.so", "libcrypt.so"] w s) y fun _ s => CtuFinds ["crypt"] w s y))
theorem ctuPosix_iff {c w s y} : CtuPosix c w s y ↔ Gives (ctuPosix c) w s y := by
  unfold CtuPosix ctuPosix; exact behind_iff (fun _ => ctuFinds_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ctuLoads_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ctuIsAix_iff) fun _ _ => gives_if (ctuAix_iff) (behind_iff (fun _ => ctuLoads_iff) fun _ _ => ctuFinds_iff))
/-- `os.name == "t"` -/
def ctuWhen (t : String) : L Bool := do let n ← rd (cls "os") "name"; let b ← lift (eqZ n (st t)); lift (truthM b) >>= fun b => return b
def CtuWhen (t : String) (w : World) (s : S) (y : R Bool) : Prop := ReadP (cls "os") "name" w s y fun n s => EqZ w y n (st t) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem ctuWhen_iff {t w s y} : CtuWhen t w s y ↔ Gives (ctuWhen t) w s y := by
  unfold CtuWhen ctuWhen; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- (:457-460) -/
def ctuIfNt (b : Bool) (c : V) : L V := do if b = true then ctuWindows c else return V.none
def CtuIfNt (b : Bool) (c : V) (w : World) (s : S) (y : R V) : Prop := (b = true → CtuWindows c w s y) ∧ (¬b = true → y = (.ok (V.none), s))
theorem ctuIfNt_iff {b c w s y} : CtuIfNt b c w s y ↔ Gives (ctuIfNt b c) w s y := by
  unfold CtuIfNt ctuIfNt; exact gives_if (ctuWindows_iff) (gives_pure)
/-- (:462-493) -/
def ctuIfPosix (b : Bool) (c : V) : L V := do if b = true then ctuPosix c else return V.none
def CtuIfPosix (b : Bool) (c : V) (w : World) (s : S) (y : R V) : Prop := (b = true → CtuPosix c w s y) ∧ (¬b = true → y = (.ok (V.none), s))
theorem ctuIfPosix_iff {b c w s y} : CtuIfPosix b c w s y ↔ Gives (ctuIfPosix b c) w s y := by
  unfold CtuIfPosix ctuIfPosix; exact gives_if (ctuPosix_iff) (gives_pure)
/-- What the name dllist raises when the module has none -/
def noDllist : X := builtinX "NameError" [] (cs "name 'dllist' is not defined")
/-- test() (:455-500); has: is there a function dllist() in the module? -/
def ctuTest (has : Bool) : L V := do let c ← fn "import" [st "ctypes", st "cdll"] []; let b ← ctuWhen "nt"; let _ ← ctuIfNt b c; let b ← ctuWhen "posix"; let _ ← ctuIfPosix b c; if has = true then do let l ← fn "dllist" [] []; let _ ← fn "print" [l] []; return V.none else do let _ ← fn "print" [st "dllist() not available"] (handling noDllist); return V.none
def CtuTest (has : Bool) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "ctypes", st "cdll"] s []) y fun c s => Behind (CtuWhen "nt" w s) y fun b s => Behind (CtuIfNt b c w s) y fun _ s => Behind (CtuWhen "posix" w s) y fun b s => Behind (CtuIfPosix b c w s) y fun _ s => (has = true → On (w.ask "dllist" [] s []) y fun l s => On (w.ask "print" [l] s []) y fun _ s => y = (.ok (V.none), s)) ∧ (¬has = true → On (w.ask "print" [st "dllist() not available"] s (handling noDllist)) y fun _ s => y = (.ok (V.none), s))
theorem ctuTest_iff {has w s y} : CtuTest has w s y ↔ Gives (ctuTest has) w s y := by
  unfold CtuTest ctuTest; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctuWhen_iff) fun _ _ => behind_iff (fun _ => ctuIfNt_iff) fun _ _ => behind_iff (fun _ => ctuWhen_iff) fun _ _ => behind_iff (fun _ => ctuIfPosix_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

