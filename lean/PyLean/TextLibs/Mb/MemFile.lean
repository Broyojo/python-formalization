import PyLean.TextLibs.Mb.ScanLaw

/-! Files in memory under names, as the outside of the mailboxes in one file, and what the mirrored bodies do with them. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open W (lineOf)

/-- What does not change: the text of the time for a From line, the parts of the name of a temporary file, the bytes that the generator of `email` makes of a message, its `as_string(unixfrom=...)`, `os.linesep` -/
structure Env where
  now : T := cs "now"
  host : T := cs "h"
  clock : Int := 7
  pid : Int := 9
  flat : Nat → Bool → B := fun _ _ => []
  str : Nat → Bool → T := fun _ _ => []
  ls : B := [10]
/-- Files by number with their bytes and one place each, the names in the file system, and the number of the next new file -/
structure Mem where
  files : Nat → B
  pos : Nat → Nat
  dir : T → Option Nat
  next : Nat
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x
@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by simp [upd]
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]
@[simp] theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) : upd (upd f a b) a c = upd f a c := by funext x; unfold upd; split <;> rfl
theorem upd_id {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by funext x; unfold upd; split; rename_i h; rw [h]; rfl
def oserr (n : String) : PyExc := .named "OSError" n
/-- The outside of a mailbox over these files. An open file is its number with the name that it was opened by. Two open files with one number share their place, which no body here depends on. `X` is what else an outside has. -/
def memW (E : Env) (X : BoxW Mem Nat Nat) : SfW Mem (Nat × T) where
  fcntl := true
  hasFsync := true
  isA c e := e.className == c
  errno n e := match e with | .named "OSError" m => m == n | _ => false
  nameOf f := f.2
  lockf _ _ := return ()
  openF p m u := match u.dir p with
    | some i => if m = cs "xb+" then (.error (oserr "EEXIST"), u) else (.ok (i, p), { u with pos := upd u.pos i 0, files := if m = cs "wb+" then upd u.files i [] else u.files })
    | none => if m = cs "rb+" ∨ m = cs "rb" then (.error (oserr "ENOENT"), u) else (.ok (u.next, p), { files := upd u.files u.next [], pos := upd u.pos u.next 0, dir := upd u.dir p (some u.next), next := u.next + 1 })
  time := return E.clock
  host := return E.host
  pid := return E.pid
  link a b := raise (oserr "EPERM")
  rename a b u := match u.dir a with | some i => (.ok (), { u with dir := upd (upd u.dir a none) b (some i) }) | none => (.error (oserr "ENOENT"), u)
  unlink a u := (.ok (), { u with dir := upd u.dir a none })
  remove a u := (.ok (), { u with dir := upd u.dir a none })
  exists_ a u := (.ok (u.dir a).isSome, u)
  flush _ := return ()
  fileno f := return f.1
  fsync _ := return ()
  close _ := return ()
  box := { X with expanduser := fun p => return p, abspath := fun p => return p, flatten := fun x m => return E.flat x m }
  seek f o w u := (.ok (), { u with pos := upd u.pos f.1 ((match w with | some 2 => ((u.files f.1).length : Int) + o | _ => o).toNat) })
  tell f u := (.ok (u.pos f.1 : Int), u)
  read f n u := let r := if n < 0 then (u.files f.1).drop (u.pos f.1) else ((u.files f.1).drop (u.pos f.1)).take n.toNat; (.ok r, { u with pos := upd u.pos f.1 (u.pos f.1 + r.length) })
  readline f u := let r := lineOf ((u.files f.1).drop (u.pos f.1)); (.ok r, { u with pos := upd u.pos f.1 (u.pos f.1 + r.length) })
  write f b u := (.ok (), { u with files := upd u.files f.1 ((u.files f.1).take (u.pos f.1) ++ b ++ (u.files f.1).drop (u.pos f.1 + b.length)), pos := upd u.pos f.1 (u.pos f.1 + b.length) })
  truncate f n u := (.ok (), { u with files := upd u.files f.1 ((u.files f.1).take n.toNat) })
  stat p := return (384, 0, 0)
  chmod _ _ := return ()
  chown _ _ _ := return ()
  gmtime := return 0
  asctime _ := return E.now
  asStr n b := return E.str n b
  visible n := return n
  tellIn _ := return 0
  seekIn _ _ := return ()
  encodeObj ty i := raise (.named "AttributeError" "encode")
  order l := l
  linesep := E.ls

theorem bind_of {U α β : Type} {m : M U α} {f : α → M U β} {s s' : U} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
theorem low_of {C U α : Type} {m : M U α} {c : C} {u u' : U} {r : Py α} (h : m u = (r, u')) : low (C := C) m (c, u) = (r, c, u') := by unfold low; rw [h]
theorem self_run {C U : Type} (s : C × U) : self_ s = (.ok s.1, s) := rfl
theorem set_run {C U : Type} (f : C → C) (s : C × U) : set_ f s = (.ok (), f s.1, s.2) := rfl
theorem lift_run {U α : Type} (x : Py α) (s : U) : (lift x : M U α) s = (x, s) := rfl
theorem ret_run {U α : Type} (a : α) (s : U) : (pure a : M U α) s = (.ok a, s) := rfl
theorem ite_run {U α : Type} {c : Prop} [Decidable c] {a b : M U α} {s : U} : (if c then a else b) s = if c then a s else b s := by split <;> rfl

section
variable {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T}
/-- `b` at the end of the file `i`, which stands there then -/
def app (u : Mem) (i : Nat) (b : B) : Mem := { u with files := upd u.files i (u.files i ++ b), pos := upd u.pos i (u.files i ++ b).length }
def End (u : Mem) (i : Nat) : Prop := u.pos i = (u.files i).length
theorem end_app (u : Mem) (b : B) : End (app u i b) i := by simp [End, app]
theorem app_app (u : Mem) (b c : B) : app (app u i b) i c = app u i (b ++ c) := by simp [app]
theorem app_nil {u : Mem} (h : End u i) : app u i [] = u := by
  unfold app; rw [List.append_nil, upd_id]; unfold End at h; rw [← h, upd_id]
theorem app_file (u : Mem) (b : B) : (app u i b).files i = u.files i ++ b := by simp [app]
theorem write_end {u : Mem} (h : End u i) (b : B) : (memW E X).write (i, p) b u = (.ok (), app u i b) := by
  unfold End at h; simp only [memW, app, h, List.take_length, List.length_append]
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
theorem seek_end (u : Mem) : (memW E X).seek (i, p) 0 (some 2) u = (.ok (), app u i []) := by
  simp [memW, app, upd_id]
theorem tell_end {u : Mem} (h : End u i) : (memW E X).tell (i, p) u = (.ok ((u.files i).length : Int), u) := by unfold End at h; simp [memW, h]
theorem tell_app (u : Mem) (b : B) : (memW E X).tell (i, p) (app u i b) = (.ok ((u.files i ++ b).length : Int), app u i b) := by rw [tell_end (end_app u b), app_file]

theorem fl_run (f : Nat × T) (u : Mem) : (memW E X).flush f u = (.ok (), u) := rfl
theorem gm_run (u : Mem) : (memW E X).gmtime u = (.ok 0, u) := rfl
theorem at_run (u : Mem) : (memW E X).asctime 0 u = (.ok E.now, u) := rfl
theorem tell_run (u : Mem) : (memW E X).tell (i, p) u = (.ok (u.pos i : Int), u) := rfl

/-! ### What `_install_message` writes -/

/-- The bytes that `_install_message` writes for a message of `email`, for bytes or for a str; none for one that it refuses, and for a file -/
def text (c : Fac) (E : Env) (m : In) : Option B :=
  let put := fun (l : Option B) (t : B) => some (l.getD (cs "From MAILER-DAEMON " ++ E.now) ++ E.ls ++ (if c = .mbox ∧ ends E.ls (nl E.ls t) = false then nl E.ls t ++ E.ls else nl E.ls t))
  match fromLine m with
  | .ok (l, .email x) => put l (E.flat x.id true)
  | .ok (l, .bytes b) => put l (mangle b)
  | _ => none
/-- Texts before and after each message in the file -/
def pre (c : Fac) (ls : B) : B := match c with | .mbox => [] | .mmdf => sep ++ ls
def post (c : Fac) (ls : B) : B := match c with | .mbox => ls | .mmdf => ls ++ sep ++ ls
def Good (c : Fac) (ls : B) (b : B) : Prop := match c with | .mbox => GoodMbox ls b | .mmdf => GoodMmdf ls b
def hooks {U F : Type} (c : Fac) (W : SfW U F) (n : Nat) : Hooks U F := match c with | .mbox => mboxHooks W n | .mmdf => mmdfHooks W n
theorem whole_run {u : Mem} {c : Fac} (h : End u i) (b : B) (n : Nat) (m : In) :
    whole ({ (memW E X).box with write := (memW E X).write (i, p), linesep := (memW E X).linesep, append := decide (c = .mbox) }) b u = (.ok (), app u i (if c = .mbox ∧ ends E.ls b = false then b ++ E.ls else b)) := by
  unfold whole; dsimp only
  rw [bind_of (write_end h b)]
  have e : (memW E X).linesep = E.ls := rfl
  rw [e]
  by_cases d : c = .mbox ∧ ends E.ls b = false
  · rw [ite_run, ite_eq_left (by simpa using d), ite_eq_left d, write_end (end_app u b), app_app]
  · rw [ite_run, ite_eq_right (by simpa using d), ite_eq_right d]; rfl
theorem install_run {u : Mem} {c : Fac} {s : Sf (Nat × T)} (hf : s.file = (i, p)) (h : End u i) (now : Zf.encUtf8 E.now = .ok E.now) {m : In} {t : B} (ht : text c E m = some t) (n : Nat) :
    mbInstall (memW E X) (decide (c = .mbox)) true n m (s, u) = (.ok (((u.files i).length : Int), ((u.files i ++ t).length : Int)), s, app u i t) := by
  unfold text at ht
  have hl : ∀ l : Option B, (match l with | some l => pure l | none => do
      let t ← low (memW E X).gmtime
      let a ← low ((memW E X).asctime t)
      return cs "From MAILER-DAEMON " ++ (← lift (Zf.encUtf8 a)) : SM Mem (Nat × T) B) (s, u) = (.ok (l.getD (cs "From MAILER-DAEMON " ++ E.now)), s, u) := by
    intro l; cases l with
    | some l => rfl
    | none => dsimp only; rw [bind_of (low_of (gm_run u)), bind_of (low_of (at_run u)), now]; rfl
  have key : ∀ (l : Option B) (m' : In) (b : B), fromLine m = .ok (l, m') → dumpTo (memW E X) (i, p) (decide (c = .mbox)) n m' true (app u i (l.getD (cs "From MAILER-DAEMON " ++ E.now) ++ E.ls)) =
      whole ({ (memW E X).box with write := (memW E X).write (i, p), linesep := (memW E X).linesep, append := decide (c = .mbox) }) (nl E.ls b) (app u i (l.getD (cs "From MAILER-DAEMON " ++ E.now) ++ E.ls)) →
      t = l.getD (cs "From MAILER-DAEMON " ++ E.now) ++ E.ls ++ (if c = .mbox ∧ ends E.ls (nl E.ls b) = false then nl E.ls b ++ E.ls else nl E.ls b) →
      mbInstall (memW E X) (decide (c = .mbox)) true n m (s, u) = (.ok (((u.files i).length : Int), ((u.files i ++ t).length : Int)), s, app u i t) := by
    intro l m' b h1 h2 h3
    unfold mbInstall
    rw [h1, bind_of (lift_run _ _)]; dsimp only
    refine (bind_of (hl l)).trans ?_
    rw [bind_of (self_run _)]; dsimp only; rw [hf]
    have e : (memW E X).linesep = E.ls := rfl
    rw [bind_of (low_of (tell_end h)), bind_of (low_of (write_end h _)), e, bind_of (low_of (h2.trans (whole_run (end_app _ _) _ n m'))), app_app]
    rw [← h3, bind_of (low_of (tell_app _ _))]; rfl
  rcases hm : fromLine m with e | ⟨l, m'⟩
  · rw [hm] at ht; exact absurd ht (by simp)
  · rw [hm] at ht
    cases m' with
    | email x => exact key l _ _ hm rfl (Option.some.inj ht).symm
    | bytes b => exact key l _ _ hm rfl (Option.some.inj ht).symm
    | _ => exact absurd ht (by simp)

/-! ### The scans -/

theorem readline_run {u : Mem} : (memW E X).readline (i, p) u = (.ok ((lines ((u.files i).drop (u.pos i))).headD []), { u with pos := upd u.pos i (u.pos i + ((lines ((u.files i).drop (u.pos i))).headD []).length) }) := by
  simp only [memW, lineOf_lines]
theorem mbox_scan {d : B} : ∀ {L : List B} {n : Nat} {u : Mem} {a b : List Int} {e : Bool}, lines (d.drop (u.pos i)) = L → L.length < n → u.files i = d → u.pos i ≤ d.length →
    mboxScan (memW E X) (i, p) n a b e u = (.ok (scanL E.ls L (u.pos i) a b e), { u with pos := upd u.pos i d.length })
  | L, 0, _, _, _, _, _, hn, _, _ => absurd hn (by omega)
  | [], n + 1, u, a, b, e, hL, hn, hd, hp => by
    have hh := lines_nil.1 hL
    have hq : u.pos i = d.length := by have := congrArg List.length hh; simp at this; omega
    have rl : (memW E X).readline (i, p) u = (.ok [], u) := by rw [readline_run, hd, hL]; simp [upd_id]
    unfold mboxScan
    rw [bind_of (tell_run u), bind_of rl]
    refine ite_run.trans ?_
    rw [ite_eq_right (show ¬(cs "From ").isPrefixOf [] = true from by decide)]; refine ite_run.trans ?_
    rw [ite_eq_left rfl, ret_run, ← hq, upd_id]
    rfl
  | l :: r, n + 1, u, a, b, e, hL, hn, hd, hp => by
    obtain ⟨h1, h2⟩ := lines_cons hL
    have hl : l ≠ [] := lines_ne (b := d.drop (u.pos i)) (by rw [hL]; exact List.mem_cons_self)
    have hq : u.pos i + l.length ≤ d.length := by have := congrArg List.length h1; simp at this; omega
    rw [List.drop_drop] at h2
    have rl : (memW E X).readline (i, p) u = (.ok l, { u with pos := upd u.pos i (u.pos i + l.length) }) := by rw [readline_run, hd, hL]; rfl
    unfold mboxScan
    rw [bind_of (tell_run u), bind_of rl]
    have go := fun (a b : List Int) (e : Bool) => mbox_scan (L := r) (n := n) (u := { u with pos := upd u.pos i (u.pos i + l.length) }) (a := a) (b := b) (e := e) (by simpa using h2) (by simp at hn; omega) hd (by simpa using hq)
    simp only [upd_same, upd_upd] at go
    have hf : (cs "From ").isPrefixOf l = From l := rfl
    refine ite_run.trans ?_
    rw [hf, scanL]; split
    · rw [go]; rfl
    · first
      | rw [go]; rfl
      | refine (ite_run (c := l = [])).trans ?_
        rw [ite_eq_right hl, go]; rfl
theorem mmdf_scan {d : B} : ∀ {L : List B} {n : Nat} {u : Mem} {a b : List Int} {ins : Bool}, lines (d.drop (u.pos i)) = L → L.length + 1 < n → u.files i = d → u.pos i ≤ d.length →
    mmdfScan (memW E X) (i, p) n ins (u.pos i) a b u = (.ok (scanM E.ls L ins (u.pos i) a b), { u with pos := upd u.pos i d.length })
  | L, 0, _, _, _, _, _, hn, _, _ => absurd hn (by omega)
  | [], n + 1, u, a, b, ins, hL, hn, hd, hp => by
    have hh := lines_nil.1 hL
    have hq : u.pos i = d.length := by have := congrArg List.length hh; simp at this; omega
    have sm : ({ u with pos := upd u.pos i d.length } : Mem) = u := by rw [← hq, upd_id]
    have rl : (memW E X).readline (i, p) u = (.ok [], u) := by rw [readline_run, hd, hL]; simp [upd_id]
    have tl : (memW E X).tell (i, p) u = (.ok (u.pos i : Int), u) := rfl
    have nz : ¬(([] : B) = sep ++ (memW E X).linesep) := by simp [sep]
    have out : ∀ (k : Nat) (a b : List Int), mmdfScan (memW E X) (i, p) (k + 1) false (u.pos i) a b u = (.ok (a, b), u) := by
      intro k a b; unfold mmdfScan; rw [bind_of rl, bind_of tl, ite_run, ite_eq_right (by simp [sep]), ite_run, ite_eq_left rfl]; rfl
    rw [sm]
    cases ins with
    | false => rw [out]; rfl
    | true =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
      unfold mmdfScan; rw [bind_of rl, bind_of tl, ite_run, ite_eq_right nz, ite_run, ite_eq_left rfl, out]; rfl
  | l :: r, n + 1, u, a, b, ins, hL, hn, hd, hp => by
    obtain ⟨h1, h2⟩ := lines_cons hL
    have hl : l ≠ [] := lines_ne (b := d.drop (u.pos i)) (by rw [hL]; exact List.mem_cons_self)
    have hq : u.pos i + l.length ≤ d.length := by have := congrArg List.length h1; simp at this; omega
    rw [List.drop_drop] at h2
    have rl : (memW E X).readline (i, p) u = (.ok l, { u with pos := upd u.pos i (u.pos i + l.length) }) := by rw [readline_run, hd, hL]; rfl
    have tl : (memW E X).tell (i, p) { u with pos := upd u.pos i (u.pos i + l.length) } = (.ok ((u.pos i + l.length : Nat) : Int), { u with pos := upd u.pos i (u.pos i + l.length) }) := by simp [memW]
    have go := fun (ins : Bool) (a b : List Int) => mmdf_scan (L := r) (n := n) (u := { u with pos := upd u.pos i (u.pos i + l.length) }) (a := a) (b := b) (ins := ins) (by simpa using h2) (by simp at hn; omega) hd (by simpa using hq)
    simp only [upd_same, upd_upd] at go
    have ll : (memW E X).linesep = E.ls := rfl
    cases ins with
    | false =>
      unfold mmdfScan; rw [bind_of rl, bind_of tl, ite_run, scanM, ll]; split
      · rw [go]
      · first | rw [go] | rw [ite_run, ite_eq_right hl, go]
    | true =>
      unfold mmdfScan; rw [bind_of rl, bind_of tl, ite_run, scanM, ll]; split
      · rw [go]
      · first | rw [go] | rw [ite_run, ite_eq_right hl, go]
theorem enumK_len {β : Type} (l : List β) : (enumK l).length = l.length := by simp [enumK]
/-- `_generate_toc` of a file that is a row of good messages -/
theorem gen_run {c : Fac} {s : Sf (Nat × T)} {u : Mem} {l : List B} {n : Nat} (hs : Sep E.ls) (hf : s.file = (i, p)) (hd : u.files i = glue (pre c E.ls) (post c E.ls) l) (hg : ∀ x ∈ l, Good c E.ls x) (hn : (u.files i).length + 1 < n) :
    (hooks c (memW E X) n).gen (s, u) = (.ok (), { s with toc := some (enumK (places (pre c E.ls) (post c E.ls) 0 l)), next := l.length, length := some ((u.files i).length : Int) }, app u i []) := by
  have z : ∀ (q : List Ent), (q.map (·.1)).zip (q.map (·.2)) = q := by intro q; induction q with | nil => rfl | cons x q ih => simp [ih]
  have sk : (memW E X).seek s.file 0 none u = (.ok (), { u with pos := upd u.pos i 0 }) := by rw [hf]; rfl
  have hl := lines_len (u.files i)
  have ap : app u i [] = { u with pos := upd u.pos i (u.files i).length } := by simp [app, upd_id]
  cases c with
  | mbox =>
    have r := mbox_scan (E := E) (X := X) (i := i) (p := p) (d := u.files i) (L := lines (u.files i)) (n := n) (u := { u with pos := upd u.pos i 0 }) (a := []) (b := []) (e := false) (by simp) (by omega) rfl (by simp)
    have sc := scan_mbox hs (l := l) hg
    simp only [upd_same, upd_upd] at r
    show mboxToc (memW E X) n (s, u) = _
    unfold mboxToc
    rw [bind_of (self_run _), bind_of (low_of sk), bind_of (self_run _)]; dsimp only
    rw [hf, bind_of (low_of r), bind_of (set_run _ _), bind_of (self_run _)]; dsimp only
    rw [hf, ← ap, bind_of (low_of (tell_app u [])), set_run, hd]
    simp only [pre, post] at sc ⊢
    rw [sc, places_len]; simp
  | mmdf =>
    have r := mmdf_scan (E := E) (X := X) (i := i) (p := p) (d := u.files i) (L := lines (u.files i)) (n := n) (u := { u with pos := upd u.pos i 0 }) (a := []) (b := []) (ins := false) (by simp) (by omega) rfl (by simp)
    have sc := scan_mmdf hs (l := l) (p := 0) (a := []) (b := []) hg
    simp only [upd_same, upd_upd, Int.natCast_zero] at r
    show mmdfToc (memW E X) n (s, u) = _
    unfold mmdfToc
    rw [bind_of (self_run _), bind_of (low_of sk), bind_of (self_run _)]; dsimp only
    rw [hf]
    rw [bind_of (low_of r), ← ap]; unfold setToc
    rw [bind_of (set_run _ _), bind_of (self_run _)]; dsimp only
    rw [hf, bind_of (low_of (seek_end _)), bind_of (self_run _)]; dsimp only
    rw [app_app, List.append_nil, bind_of (low_of (tell_app u [])), set_run, hd]
    simp only [pre, post] at sc ⊢
    rw [sc]; simp only [List.nil_append, z]; simp [enumK, places_len]
end
end PyLean.TextLibs.Mb.Law
