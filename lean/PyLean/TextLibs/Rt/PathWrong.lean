import PyLean.TextLibs.Rt.Path2
import PyLean.TextLibs.Rt.LogWrong

/-! Wrong functions for the laws of Path2.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def nameOf (t : T) : St := stOf [(0, "name", .str t)]
theorem suffixes_at {f : V → Mv V} (h : SuffixesLaw f) (d : Nat) (first : T) (l : List T) (h1 : 46 ∉ first) (h2 : ∀ x ∈ l, 46 ∉ x) (h3 : first = [] → l = []) : gave (see (f (.obj 0) (nameOf (List.replicate d 46 ++ glued 46 first l)))) = 0 :: enc (.lst (l.map fun x => .str (46 :: x))) := by rw [h _ 0 d first l h1 h2 h3 rfl]; rfl
def sufOf (F : T → List T) (k : V) : Mv V := do match ← attrV "name" k with | .str t => return .lst ((F t).map .str) | _ => unmodelled
/-- Without the dots; a name that begins with a dot has its own name as suffix; the last suffix only; empty suffixes are left out -/
theorem suffixes_wrong : ¬SuffixesLaw (sufOf fun t => (cut 46 (t.dropWhile (· == 46))).drop 1) ∧ ¬SuffixesLaw (sufOf fun t => ((cut 46 t).drop 1).map (46 :: ·)) ∧ ¬SuffixesLaw (sufOf fun t => (((cut 46 (t.dropWhile (· == 46))).drop 1).map (46 :: ·)).getLast?.toList) ∧
    ¬SuffixesLaw (sufOf fun t => (((cut 46 (t.dropWhile (· == 46))).drop 1).filter (· ≠ [])).map (46 :: ·)) :=
  ⟨fun h => no suffixes_at h 0 (cs "a") [cs "b"] (by decide) (by decide) (by decide), fun h => no suffixes_at h 1 (cs "a") [] (by decide) (by decide) (by decide),
    fun h => no suffixes_at h 0 (cs "a") [cs "b", cs "c"] (by decide) (by decide) (by decide), fun h => no suffixes_at h 0 (cs "a") [[]] (by decide) (by decide) (by decide)⟩

def posix : St := stOf [(0, "parser", .obj 0), (0, "sep", .str [47]), (0, "altsep", .none)]
theorem pattern_at {f : V × V → Mv V} (h : PatternLaw f) (first : T) (l : List T) (h1 : 47 ∉ first) (h2 : ∀ x ∈ l, 47 ∉ x) (h3 : ¬(first = [] ∧ l ≠ [])) (h4 : ¬(∀ x ∈ first :: l, x = [] ∨ x = [46])) :
    gave (see (f (.obj 0, .str (glued 47 first l)) posix)) = 0 :: enc (.lst ((((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]) ++ if (first :: l).getLast? = some [] then [[]] else []).map .str)) := by
  rw [(h posix 0 first l h1 h2 rfl rfl rfl).2.2 h3 h4]; rfl
theorem pattern_bad {f : V × V → Mv V} (h : PatternLaw f) : (match (f (.obj 0, .str [46]) posix).1 with | .error (.exc c _) => cs c | _ => []) = cs "ValueError" := by
  have := (h posix 0 [46] [] (by decide) (by decide) rfl rfl rfl).2.1 (by decide) (by decide)
  rw [show glued 47 [46] [] = [46] from rfl] at this; rw [this]
def patOf (F : T → List T) (a : V × V) : Mv V := match a.2 with | .str t => pure (.lst ((F t).map .str)) | _ => unmodelled
/-- `.` stays; the `/` at the end is lost; `..` goes too; no error for a pattern without parts -/
theorem pattern_wrong : ¬PatternLaw (patOf fun t => (cut 47 t).filter (· ≠ [])) ∧ ¬PatternLaw (patOf fun t => (cut 47 t).filter fun x => x ≠ [] ∧ x ≠ [46]) ∧ ¬PatternLaw (patOf fun t => (cut 47 t).filter fun x => x ≠ [] ∧ x ≠ [46] ∧ x ≠ [46, 46]) ∧
    ¬PatternLaw (patOf fun t => ((cut 47 t).filter fun x => x ≠ [] ∧ x ≠ [46]) ++ if t.getLast? = some 47 then [[]] else []) :=
  ⟨fun h => no pattern_at h (cs "a") [cs ".", cs "b"] (by decide) (by decide) (by decide) (by decide), fun h => no pattern_at h (cs "a") [[]] (by decide) (by decide) (by decide) (by decide),
    fun h => no pattern_at h (cs "a") [cs ".."] (by decide) (by decide) (by decide) (by decide), fun h => no pattern_bad h⟩

def absolute (p : T) : St := stOf [(0, "parser", .name "posixpath"), (0, "_raw_paths", .lst [.str p]), (0, "drive", .str []), (0, "str", .str p)]
theorem uri_at {f : (T → T) → V → Mv V} (h : UriLaw f) (p : T) (hp : p.head? = some 47) (hb : ∀ c ∈ p, c < 256) : gave (see (f id (.obj 0) (absolute p))) = 0 :: enc (.str (cs "file://" ++ quoteB p)) := by
  obtain ⟨q, e, hq⟩ := (h id (absolute p) 0 [p] p hb rfl rfl rfl rfl).1 ⟨p, by simp, hp⟩
  rw [e, unquote_one q _ hq]; rfl
theorem uri_bad {f : (T → T) → V → Mv V} (h : UriLaw f) : (match (f id (.obj 0) (absolute (cs "a"))).1 with | .error (.exc c _) => cs c | _ => []) = cs "ValueError" := by
  rw [(h id (absolute (cs "a")) 0 [cs "a"] (cs "a") (by decide) rfl rfl rfl rfl).2 (by decide)]
def uriOf (F : T → T) (_ : T → T) (k : V) : Mv V := do match ← attrV "str" k with | .str t => return .str (F t) | _ => unmodelled
/-- The text as it is; small letters in `%xx`; `/` is quoted too; `file:` only; any path -/
theorem uri_wrong : ¬UriLaw (uriOf (cs "file://" ++ ·)) ∧ ¬UriLaw (uriOf fun t => cs "file://" ++ lower (quoteB t)) ∧ ¬UriLaw (uriOf fun t => cs "file://" ++ (cut 47 (quoteB t)).flatMap (cs "%2F" ++ ·)) ∧ ¬UriLaw (uriOf fun t => cs "file:" ++ quoteB t) ∧ ¬UriLaw (uriOf fun t => cs "file://" ++ quoteB t) :=
  ⟨fun h => no uri_at h (cs "/a b") (by decide) (by decide), fun h => no uri_at h (cs "/?") (by decide) (by decide), fun h => no uri_at h (cs "/a") (by decide) (by decide), fun h => no uri_at h (cs "/a") (by decide) (by decide), fun h => no uri_bad h⟩
end PyLean.TextLibs.Rt
