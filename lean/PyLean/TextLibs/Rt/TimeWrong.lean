import PyLean.TextLibs.Rt.Roll
import PyLean.TextLibs.Rt.SendWrong

/-! Wrong functions for the laws of Time.lean and Roll.lean, each with actual values for which it gives something else -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def stamp1 : Stamp := ⟨2024, 3, 5, 7, 8, 9, 1, false⟩
def dateP : List Piece := [.Y, .lit (cs "-"), .m, .lit (cs "-"), .d]
def stampP : List Piece := dateP ++ [.lit (cs " "), .H, .lit (cs ":"), .M, .lit (cs ":"), .S]
def fmtS : St := stOf [(1, "created", flo 5 2), (1, "msecs", flo 45 1), (0, "default_time_format", .str (stampP.flatMap (·.src))), (0, "default_msec_format", .str (cs "%s,%03d"))]
def showsV (r : Except V V × St) : List Nat := match r.1 with | .ok v => enc v | .error e => 1 :: enc e
theorem fmt_at {f : (Int → Int → Stamp) → V × V × Option V → Mv V} (h : TimeTextLaw f) :
    showsV (f (fun _ _ => stamp1) (.obj 0, .obj 1, none) fmtS) = enc (.str (cs "2024-03-05 07:08:09,045")) ∧ showsV (f (fun _ _ => stamp1) (.obj 0, .obj 1, some (.str (dateP.flatMap (·.src)))) fmtS) = enc (.str (cs "2024-03-05")) := by
  obtain ⟨h1, h2⟩ := h (fun _ _ => stamp1) fmtS 0 1 5 2 45 stampP (some (cs ",")) (by simp [Stamp.ok, stamp1]) (by decide) (by simp [stampP, dateP, Piece.plain]; decide) (by simp; decide) rfl rfl rfl (.inl rfl)
  constructor
  · obtain ⟨t, m, a, b, y, c, d⟩ := h2 none (.inl rfl)
    have b := strf_of b
    rw [show strf stamp1 (stampP.flatMap (·.src)) = some (cs "2024-03-05 07:08:09") by decide +kernel] at b
    cases b; rw [digs_one c] at d; subst d
    unfold showsV; rw [a]; rfl
  · obtain ⟨t, a, b⟩ := h1 dateP (by simp [dateP, Piece.plain]; decide) (by decide)
    have b := strf_of b
    rw [show strf stamp1 (dateP.flatMap (·.src)) = some (cs "2024-03-05") by decide +kernel] at b
    cases b; unfold showsV; rw [a]
/-- datefmt not looked at; a dot before the milliseconds whatever the format is; month and day changed; the milliseconds behind each format; no milliseconds -/
theorem fmt_wrong : ¬TimeTextLaw (fun c a => Lg.formatTime (Wfmt c) (a.1, a.2.1, none)) ∧ ¬TimeTextLaw (fun c a => do setV "default_msec_format" a.1 (.str (cs "%s.%03d")); Lg.formatTime (Wfmt c) a) ∧ ¬TimeTextLaw (fun c => Lg.formatTime (Wfmt fun n d => let t := c n d; { t with mo := t.d, d := t.mo })) ∧
    ¬TimeTextLaw (fun c a => do setV "default_time_format" a.1 (a.2.2.getD (.str (stampP.flatMap (·.src)))); Lg.formatTime (Wfmt c) (a.1, a.2.1, none)) ∧ ¬TimeTextLaw (fun c a => do setV "default_msec_format" a.1 .none; Lg.formatTime (Wfmt c) a) :=
  ⟨fun h => no (fmt_at h).2, fun h => no (fmt_at h).1, fun h => no (fmt_at h).1, fun h => no (fmt_at h).2, fun h => no (fmt_at h).1⟩

/-- No file is there, and it is 1000.5 seconds; `computeRollover` gives the time and the interval added. -/
def rollWo (m : Option (Int × Int)) : RollW := ⟨fun _ => m, (2001, 2), (cs "/" ++ ·), fun l t => match l with | _ :: .int i :: _ => t + i | _ => 0, quiet_, true⟩
def initA (when_ : T) (n : Int) : V × Lh.TimeArgs V := (.obj 0, { filename := .str (cs "f"), when_ := some (.str when_), interval := some (.int n), backupCount := none, encoding := none, delay := none, utc := none, atTime := none, errors := none })
def attrs (l : List String) (r : Except V Unit × St) : List Nat := (match r.1 with | .ok _ => [0] | .error e => 1 :: enc e) ++ l.flatMap fun a => match r.2.heap 0 a with | some v => enc v | none => [9]
def initS : St := stOf [(7, "log", .lst [])]
theorem tinit_at {f : RollW → V × Lh.TimeArgs V → Mv Unit} (h : InitLaw2 f) :
    attrs ["interval", "suffix", "rolloverAt"] (f (rollWo none) (initA (cs "m") 5) initS) = 0 :: (enc (.int 300) ++ enc (.str (cs "%Y-%m-%d_%H-%M")) ++ enc (.int 1300)) ∧
    attrs ["interval", "rolloverAt", "dayOfWeek"] (f (rollWo (some (7, 2))) (initA (cs "w6") 1) initS) = 0 :: (enc (.int 604800) ++ enc (.int 604803) ++ enc (.int 6)) ∧
    attrs [] (f (rollWo none) (initA (cs "W7") 1) initS) = 1 :: enc (bad "ValueError" (cs "Invalid day specified for weekly rollover: W7")) := by
  have H := fun m t n => (h (rollWo m) initS 0 (cs "f") (some t) (some n) none none none none [] rfl)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a1, _, a2, a3, _, _, _, a4, _⟩ := ((H none (cs "m") 5 (by simp [Ascii, cs])).2 rfl).1 60 5 none (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
    unfold attrs; simp only [List.flatMap_cons, List.flatMap_nil]; erw [a1, a2, a3, a4]; rfl
  · obtain ⟨a1, _, a2, a3, _, a5, _, a4, _⟩ := ((H (some (7, 2)) (cs "w6") 1 (by simp [Ascii, cs])).2 rfl).1 604800 3 (some 6) (.inr (.inr (.inr (.inr ⟨6, by decide, rfl, rfl, rfl, rfl⟩))))
    unfold attrs; simp only [List.flatMap_cons, List.flatMap_nil]; erw [a1, a2, a4, a5 6 rfl]; rfl
  · obtain ⟨_, a1⟩ := ((H none (cs "W7") 1 (by simp [Ascii, cs])).2 rfl).2 (by
      rintro ⟨sec, n, day, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨d, hd, h, _⟩⟩
      all_goals first | exact absurd h (by decide) | skip
      simp [cs, upc] at h; omega)
    unfold attrs; erw [a1]; rfl
/-- The number of units forgotten; the time of the file not looked at; the day counted from Sunday; `m` as days; W7 as W0 -/
theorem tinit_wrong : ¬InitLaw2 (fun w a => Lh.timedInit (Winit w) (a.1, { a.2 with interval := none })) ∧ ¬InitLaw2 (fun w => Lh.timedInit (Winit { w with mtime := fun _ => none })) ∧
    ¬InitLaw2 (fun w a => do Lh.timedInit (Winit w) a; let d ← dayV a.1; match d with | .int d => setV "dayOfWeek" a.1 (.int ((d + 1) % 7)) | _ => pure ()) ∧
    ¬InitLaw2 (fun w a => Lh.timedInit (Winit w) (a.1, { a.2 with when_ := a.2.when_.map fun | .str [109] => .str (cs "D") | v => v })) ∧ ¬InitLaw2 (fun w a => Lh.timedInit (Winit w) (a.1, { a.2 with when_ := a.2.when_.map fun | .str [87, 55] => .str (cs "W0") | v => v })) :=
  ⟨fun h => no (tinit_at h).1, fun h => no (tinit_at h).2.1, fun h => no (tinit_at h).2.1, fun h => no (tinit_at h).1, fun h => no (tinit_at h).2.2⟩

def hourP : List Piece := dateP ++ [.lit (cs "_"), .H]
/-- The interval that ends began at 0, in winter; now, 3605.5, it is summer. One old file -/
def doWo (there : Bool) : DoW := ⟨(7211, 2), fun t => { stamp1 with h := (t / 3600).toNat, dst := decide (3600 < t) }, fun _ => stamp1, fun l t => match l with | _ :: .int i :: _ => t + i | _ => 0, (· ++ cs ".z"), fun _ => there, fun l => [cs "old" ++ [48 + l.length]], quiet_⟩
def doS (backup : Int) : St := stOf [(7, "log", .lst []), (0, "baseFilename", .str (cs "f")), (0, "suffix", .str (hourP.flatMap (·.src))), (0, "utc", .bool false), (0, "delay", .bool false), (0, "interval", .int 3600), (0, "rolloverAt", .int 3600), (0, "backupCount", .int backup),
  (0, "stream", .name "stream"), (0, "when", .str (cs "H")), (0, "atTime", .none)]
theorem do_at {f : DoW → Nat → V → Mv Unit} (h : DoLaw f) :
    outcome (f (doWo false) 9 (.obj 0) (doS 1)) = 0 :: enc (.lst [.tup [.str (cs "close"), .name "stream"], .tup [.str (cs "rotate"), .str (cs "f"), .str (cs "f.2024-03-05_01.z")], .tup [.str (cs "remove"), .str (cs "old2")], .tup [.str (cs "open")]]) ∧
    outcome (f (doWo false) 9 (.obj 0) (doS 0)) = 0 :: enc (.lst [.tup [.str (cs "close"), .name "stream"], .tup [.str (cs "rotate"), .str (cs "f"), .str (cs "f.2024-03-05_01.z")], .tup [.str (cs "open")]]) ∧
    outcome (f (doWo true) 9 (.obj 0) (doS 1)) = 0 :: enc (.lst []) := by
  have H := fun there b => h (doWo there) (doS b) 9 0 (cs "f") (cs "H") .none hourP false false true 3600 3600 b [] { stamp1 with h := 1 } (by simp [doWo]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [hourP, dateP, Piece.plain]; decide)
    (.inr ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩) (by simp [Stamp.ok, stamp1])
  dsimp only at H
  have name : ∀ t, Written { stamp1 with h := 1 } (hourP.flatMap (·.src)) t → t = cs "2024-03-05_01" := by
    intro t w
    have w := strf_of w
    rw [show strf { stamp1 with h := 1 } (hourP.flatMap (·.src)) = some (cs "2024-03-05_01") by decide +kernel] at w
    cases w; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, w, a, b, _⟩ := H false 1; cases name t w; unfold outcome; erw [a, b]; decide +kernel
  · obtain ⟨t, w, a, b, _⟩ := H false 0; cases name t w; unfold outcome; erw [a, b]; decide +kernel
  · obtain ⟨t, w, a, b, _⟩ := H true 1; cases name t w; unfold outcome; erw [a, b]; decide +kernel
/-- The summer time not looked at; the time now instead of the start; files removed for a count 0; a file of the new name replaced; the old files looked for before the rotation; no opening again -/
theorem do_wrong : ¬DoLaw (fun w => Lh.timedRollover (Wdo { w with loc := fun t => { w.loc t with dst := false } })) ∧ ¬DoLaw (fun w n k => do setV "interval" k (.int (-3600)); Lh.timedRollover (Wdo w) n k) ∧ ¬DoLaw (fun w n k => do setV "backupCount" k (.int 1); Lh.timedRollover (Wdo w) n k) ∧
    ¬DoLaw (fun w => Lh.timedRollover (Wdo { w with exists_ := fun _ => false })) ∧ ¬DoLaw (fun w => Lh.timedRollover (Wdo { w with old := fun l => w.old (l.take 1) })) ∧ ¬DoLaw (fun w n k => do setV "delay" k (.bool true); Lh.timedRollover (Wdo w) n k) :=
  ⟨fun h => no (do_at h).1, fun h => no (do_at h).1, fun h => no (do_at h).2.1, fun h => no (do_at h).2.2, fun h => no (do_at h).1, fun h => no (do_at h).1⟩
end PyLean.TextLibs.Rt
