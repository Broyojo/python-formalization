import PyLean.TextLibs.Pyd.Text
import PyLean.TextLibs.Dt.ScriptWrong

/-! Wrong functions for the laws of the text helpers of pydoc.py, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### pathdirs -/
def PathDirsLaw (p : M V) : Prop := ∀ w s, PathDirsAt w s (p w s)
theorem pathDirs_wrong {p} (w s) (d : look [] (p w s) ≠ look [] (pathDirs w s)) : ¬PathDirsLaw p := fun L => off [] (pathDirs_iff.1 (L w s)) d
def pathOf (l : List V) : S := have_ [("sys.path", V.list l)]
/-- As pathdirs, with `key a n` as what a directory is known by, and `res a n` as what is given for it -/
def goW (key res : T → T → T) (ask : Bool) : List V → List T → List T → M V
  | [], dirs, _ => return V.list (dirs.map .str)
  | d :: l, dirs, norms => do
    let a ← text (← call "os.path.abspath" [if d.truth = true then d else st "."])
    let n ← text (← call "os.path.normcase" [.str a])
    if key a n ∈ norms then goW key res ask l dirs norms
    else if (← (if ask then call "os.path.isdir" [.str a] else return .bool true)).truth = true then goW key res ask l (dirs ++ [res a n]) (norms ++ [key a n]) else goW key res ask l dirs norms
/-- Two spellings of a directory are two directories. -/
theorem pathDirs_wrong1 : ¬PathDirsLaw (do goW (fun a _ => a) (fun a _ => a) true (← listM (← modA "sys" "path")) [] []) := pathDirs_wrong (tell [tx "/A", tx "/a", yes, tx "/a", tx "/a", yes]) (pathOf [st "/A", st "/a"]) (by decide +kernel)
/-- The normal form is given. -/
theorem pathDirs_wrong2 : ¬PathDirsLaw (do goW (fun _ n => n) (fun _ n => n) true (← listM (← modA "sys" "path")) [] []) := pathDirs_wrong (tell [tx "/A", tx "/a", yes]) (pathOf [st "/A"]) (by decide +kernel)
/-- What is no directory is given too. -/
theorem pathDirs_wrong3 : ¬PathDirsLaw (do goW (fun _ n => n) (fun a _ => a) false (← listM (← modA "sys" "path")) [] []) := pathDirs_wrong (tell [tx "/A", tx "/a", no]) (pathOf [st "/A"]) (by decide +kernel)
/-- An empty entry is given as it is. -/
theorem pathDirs_wrong4 : ¬PathDirsLaw (altered (renamed "os.path.abspath" fun c => if c.args = [st "."] then { c with args := [st ""] } else c) pathDirs) := pathDirs_wrong (tell [tx "/A", tx "/a", yes]) (pathOf [st ""]) (by decide +kernel)

/-! ### _getdoc, getdoc, splitdoc -/
def DocOfLaw (p : V → M V) : Prop := ∀ o w s, DocOfAt o w s (p o w s)
theorem docOf_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (docOf (.obj 1) w ab)) : ¬DocOfLaw p := fun L => off [] (L (.obj 1) w ab) d
/-- The class of an instance gives its docstring. -/
theorem docOf_wrong1 : ¬DocOfLaw (fun o => call "inspect.getdoc" [o]) := docOf_wrong w0 (by decide +kernel)
/-- A class takes the docstring of its base. -/
theorem docOf_wrong2 : ¬DocOfLaw (fun o => call "inspect.getdoc" [o] [(cs "fallback_to_class_doc", .bool false), (cs "inherit_class_doc", .bool true)]) := docOf_wrong w0 (by decide +kernel)
/-- An exception is no docstring. -/
theorem docOf_wrong3 : ¬DocOfLaw (fun o => tryX (docOf o) ["AttributeError"] fun _ => return .none) := docOf_wrong (tell [AE]) (by decide +kernel)
/-- None becomes an empty text. -/
theorem docOf_wrong4 : ¬DocOfLaw (fun o => do let d ← docOf o; if d.truth = true then return d else return st "") := docOf_wrong w0 (by decide +kernel)
def GetDocLaw (p : V → M V) : Prop := ∀ o w s, GetDocAt o w s (p o w s)
theorem getDoc_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (getDoc (.obj 1) w ab)) : ¬GetDocLaw p := fun L => off [] (getDoc_iff.1 (L (.obj 1) w ab)) d
/-- The comments are not asked for. -/
theorem getDoc_wrong1 : ¬GetDocLaw (fun o => do let d ← docOf o; if d.truth = true then return .str (noFirst (Pdb.rstrip (← text d))) else return st "") := getDoc_wrong w0 (by decide +kernel)
/-- The white space at the start goes too. -/
theorem getDoc_wrong2 : ¬GetDocLaw (fun o => do match ← getDoc o with | .str t => return .str (Bd.strip t) | v => return v) := getDoc_wrong (tell [tx " a"]) (by decide +kernel)
/-- None is given when there is nothing. -/
theorem getDoc_wrong3 : ¬GetDocLaw (fun o => do let v ← getDoc o; if v = st "" then return .none else return v) := getDoc_wrong w0 (by decide +kernel)
/-- The first line of blanks stays. -/
theorem getDoc_wrong4 : ¬GetDocLaw (fun o => do let d ← docOf o; return .str (Pdb.rstrip (← text d))) := getDoc_wrong (tell [tx " \na"]) (by decide +kernel)
def SplitDocLaw (p : V → M V) : Prop := ∀ v w s, SplitDocAt v s (p v w s)
theorem splitDoc_wrong {p} (v) (d : look [] (p v w0 ab) ≠ look [] (splitDoc v w0 ab)) : ¬SplitDocLaw p := fun L => off [] (splitDoc_iff.1 (L v w0 ab)) d
/-- The first line is the synopsis whatever stands below it. -/
theorem splitDoc_wrong1 : ¬SplitDocLaw (fun v => do let t ← asText v "strip"; match splitC 10 (Bd.strip t) with | l :: r => return V.list [.str l, .str (joinC 10 r)] | [] => return V.list [st "", st ""]) := splitDoc_wrong (st "a\nb") (by decide +kernel)
/-- The white line stays in the rest. -/
theorem splitDoc_wrong2 : ¬SplitDocLaw (fun v => do let t ← asText v "strip"; match splitC 10 (Bd.strip t) with | [l] => return V.list [.str l, st ""] | l :: m :: r => (if Pdb.rstrip m = [] then return V.list [.str l, .str (joinC 10 (m :: r))] else splitDoc v) | [] => return V.list [st "", st ""]) := splitDoc_wrong (st "a\n\nb") (by decide +kernel)
/-- Only an empty second line counts, no white one. -/
theorem splitDoc_wrong3 : ¬SplitDocLaw (fun v => do let t ← asText v "strip"; match splitC 10 (Bd.strip t) with | l :: m :: r => (if m = [] then return V.list [.str l, .str (joinC 10 r)] else return V.list [st "", .str (joinC 10 (l :: m :: r))]) | _ => splitDoc v) := splitDoc_wrong (st "a\n \nb") (by decide +kernel)
/-- None has two empty parts. -/
theorem splitDoc_wrong4 : ¬SplitDocLaw (fun v => if v = .none then return V.list [st "", st ""] else splitDoc v) := splitDoc_wrong .none (by decide +kernel)

/-! ### _getargspec -/
def ArgSpecLaw (p : V → M V) : Prop := ∀ o w s, ArgSpecAt o w s (p o w s)
theorem argSpec_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (argSpec (.obj 1) w ab)) : ¬ArgSpecLaw p := fun L => off [] (argSpec_iff.1 (L (.obj 1) w ab)) d
/-- The name is not taken off the width. -/
theorem argSpec_wrong1 : ¬ArgSpecLaw (fun o => altered (renamed "signature.format" fun c => { c with kw := [(cs "max_width", .int 80), (cs "quote_annotation_strings", .bool false)] }) (argSpec o)) := argSpec_wrong (tell [o 2, tx "f"]) (by decide +kernel)
/-- A lambda has a width too. -/
theorem argSpec_wrong2 : ¬ArgSpecLaw (fun o => altered (renamed "signature.format" fun c => if c.kw.head?.map (·.2) = some .none then { c with kw := [(cs "max_width", .int 72), (cs "quote_annotation_strings", .bool false)] } else c) (argSpec o)) := argSpec_wrong (tell [o 2, tx "<lambda>"]) (by decide +kernel)
def TE : A := .error (builtinX "TypeError" [])
/-- Only the ValueError is caught. -/
theorem argSpec_wrong3 : ¬ArgSpecLaw (fun o => do let g ← call "inspect.signature" [o] [(cs "annotation_format", .meth (cs "Format.STRING"))]; if g.truth = true then argSpec o else return .none) := argSpec_wrong (tell [TE]) (by decide +kernel)
/-- The first argument goes whether it is bound or not. -/
theorem argSpec_wrong4 : ¬ArgSpecLaw (fun o => do match ← argSpec o with | .str t => return .str (unbind t) | v => return v) := argSpec_wrong (tell [TE, tx "(a, b)", .ok .none]) (by decide +kernel)
/-- The dollar stays. -/
theorem argSpec_wrong5 : ¬ArgSpecLaw (fun o => tryX (do let _ ← call "inspect.signature" [o] [(cs "annotation_format", .meth (cs "Format.STRING"))]; return .none) ["ValueError", "TypeError"] fun _ => do
    let a ← call "getattr" [o, st "__text_signature__", .none]; let _ ← call "getattr" [o, st "__self__", .none]; return a) := argSpec_wrong (tell [TE, tx "($self)", .ok .none]) (by decide +kernel)

/-! ### classname, parentname -/
def ClassNameLaw (p : V → V → M V) : Prop := ∀ o m w s, ClassNameAt o m w s (p o m w s)
theorem className_wrong {p} (w) (d : look [] (p (.obj 1) (st "m") w ab) ≠ look [] (className (.obj 1) (st "m") w ab)) : ¬ClassNameLaw p := fun L => off [] (className_iff.1 (L (.obj 1) (st "m") w ab)) d
/-- The module stands before every name. -/
theorem className_wrong1 : ¬ClassNameLaw (fun o _ => do let n ← readP o "__name__"; qualify (← readP o "__module__") n) := className_wrong (tell [tx "C", tx "m"]) (by decide +kernel)
/-- The module is never there. -/
theorem className_wrong2 : ¬ClassNameLaw (fun o _ => readP o "__name__") := className_wrong (tell [tx "C", tx "n", tx "n"]) (by decide +kernel)
/-- A module that is None is left out, as in parentname. -/
theorem className_wrong3 : ¬ClassNameLaw (fun o m => do let n ← readP o "__name__"; if (← readP o "__module__") = .none then return n else className o m) := className_wrong (tell [tx "C"]) (by decide +kernel)
/-- The module of the page stands before the name. -/
theorem className_wrong4 : ¬ClassNameLaw (fun o m => do let n ← readP o "__name__"; if (← neM (← readP o "__module__") m).truth = true then (do let _ ← readP o "__module__"; qualify m n) else return n) := className_wrong (tell [tx "C", tx "n", tx "n"]) (by decide +kernel)
def ParentNameLaw (p : V → V → M V) : Prop := ∀ o m w s, ParentNameAt o m w s (p o m w s)
theorem parentName_wrong {p} (w) (d : look [] (p (.obj 1) (st "m") w ab) ≠ look [] (parentName (.obj 1) (st "m") w ab)) : ¬ParentNameLaw p := fun L => off [] (parentName_iff.1 (L (.obj 1) (st "m") w ab)) d
/-- The name ends before its first dot. -/
theorem parentName_wrong1 : ¬ParentNameLaw (fun o m => do match ← parentName o m with | .str t => return .str (t.takeWhile (· ≠ 46)) | v => return v) := parentName_wrong (tell [tx "A.B.f", tx "A.B.f", tx "m"]) (by decide +kernel)
/-- A module that is None stands before the name. -/
theorem parentName_wrong2 : ¬ParentNameLaw (fun o m => do let r ← parentName o m; match r with | .str t => return .str (cs "None." ++ t) | v => return v) := parentName_wrong (tell [tx "A.f", tx "A.f"]) (by decide +kernel)
/-- A name without a dot has an empty parent. -/
theorem parentName_wrong3 : ¬ParentNameLaw (fun o m => do let r ← parentName o m; if r = .none then return st "" else return r) := parentName_wrong (tell [tx "f", tx "m"]) (by decide +kernel)
/-- The module is given though it is the same one. -/
theorem parentName_wrong4 : ¬ParentNameLaw (fun o m => do let r ← parentName o m; if r = .none then return m else return r) := parentName_wrong (tell [tx "f", tx "m"]) (by decide +kernel)

/-! ### replace, cram, stripid -/
def ReplaceLaw (p : V → List V → M V) : Prop := ∀ t l w s, ReplaceAt (p t l w s) s t l
theorem replace_wrong {p} (t l) (d : look [] (p t l w0 ab) ≠ look [] (replaceM t l w0 ab)) : ¬ReplaceLaw p := fun L => off [] ((replace_iff (w := w0) _ _).1 (L t l w0 ab)) d
/-- Only the first pair is used. -/
theorem replace_wrong1 : ¬ReplaceLaw (fun t l => replaceM t (l.take 2)) := replace_wrong (st "ab") [st "a", st "x", st "b", st "y"] (by decide +kernel)
/-- A single one at the end is left out. -/
theorem replace_wrong2 : ¬ReplaceLaw (fun t l => replaceM t (l.take (l.length / 2 * 2))) := replace_wrong (st "ab") [st "a"] (by decide +kernel)
/-- Old and new are exchanged. -/
theorem replace_wrong3 : ¬ReplaceLaw (fun t l => match l with | [a, b] => replaceM t [b, a] | l => replaceM t l) := replace_wrong (st "ab") [st "a", st "x"] (by decide +kernel)
/-- An empty text to look for changes nothing. -/
theorem replace_wrong4 : ¬ReplaceLaw (fun t l => if l.head? = some (st "") then return t else replaceM t l) := replace_wrong (st "ab") [st "", st "x"] (by decide +kernel)
/-- Only the first place is changed. -/
theorem replace_wrong5 : ¬ReplaceLaw (fun t l => match t, l with | .str t, [.str a, .str b] => return .str (match firstOf a t with | some (x, y) => x ++ (b ++ y) | none => t) | t, l => replaceM t l) := replace_wrong (st "aa") [st "a", st "x"] (by decide +kernel)
def CramLaw (p : V → V → M V) : Prop := ∀ t n w s, CramAt t n s (p t n w s)
theorem cram_wrong {p} (t n) (d : look [] (p t n w0 ab) ≠ look [] (cram t n w0 ab)) : ¬CramLaw p := fun L => off [] ((cram_iff (w := w0)).1 (L t n w0 ab)) d
/-- The end is cut off. -/
theorem cram_wrong1 : ¬CramLaw (fun t n => match t, n with | .str t, .int n => return .str (if (t.length : Int) > n then t.take (n - 3).toNat ++ cs "..." else t) | t, n => cram t n) := cram_wrong (st "abcdefgh") (.int 6) (by decide +kernel)
/-- The start is the longer one. -/
theorem cram_wrong2 : ¬CramLaw (fun t n => match t, n with | .str t, .int n => return .str (if (t.length : Int) > n then t.take ((n - 2) / 2).toNat ++ (cs "..." ++ t.drop (t.length - ((n - 3) / 2).toNat)) else t) | t, n => cram t n) := cram_wrong (st "abcdefgh") (.int 6) (by decide +kernel)
/-- A text that just fits is cut. -/
theorem cram_wrong3 : ¬CramLaw (fun t n => match t, n with | .str u, .int n => if (u.length : Int) = n then cram (.str (u ++ u)) (.int n) else cram t (.int n) | t, n => cram t n) := cram_wrong (st "abcdefgh") (.int 8) (by decide +kernel)
/-- None is no limit. -/
theorem cram_wrong4 : ¬CramLaw (fun t n => if n = .none then return t else cram t n) := cram_wrong (st "a") .none (by decide +kernel)
def StripIdLaw (p : V → M V) : Prop := ∀ v w s, StripIdAt v s (p v w s)
theorem stripId_wrong {p} (v) (d : look [] (p v w0 ab) ≠ look [] (stripId v w0 ab)) : ¬StripIdLaw p := fun L => off [] ((stripId_iff (w := w0)).1 (L v w0 ab)) d
/-- As stripid for a text without a line end, with lo to hi digits and the letters xs for the x -/
def stripW (lo hi : Nat) (xs : List Nat) (v : V) : M V := do
  let t ← textOr v noStr
  let g := t.reverse.takeWhile (· == 62)
  let r := t.reverse.dropWhile (· == 62)
  let h := r.takeWhile hexD
  match r.dropWhile hexD with
  | x :: 48 :: 32 :: _ :: _ :: 32 :: p => if g ≠ [] ∧ lo ≤ h.length ∧ h.length ≤ hi ∧ x ∈ xs then return .str (p.reverse ++ g) else return .str t
  | _ => return .str t
/-- One digit is enough. -/
theorem stripId_wrong1 : ¬StripIdLaw (stripW 1 16 [120, 88]) := stripId_wrong (st "<f at 0x1>") (by decide +kernel)
/-- There may be only 8 digits. -/
theorem stripId_wrong2 : ¬StripIdLaw (stripW 6 8 [120, 88]) := stripId_wrong (st "<f at 0x7f0123456789>") (by decide +kernel)
/-- A large X does not count. -/
theorem stripId_wrong3 : ¬StripIdLaw (stripW 6 16 [120]) := stripId_wrong (st "<f at 0X012345>") (by decide +kernel)
/-- The > behind it goes too. -/
theorem stripId_wrong4 : ¬StripIdLaw (fun v => do match ← stripId v with | .str t => return .str (t.reverse.dropWhile (· == 62)).reverse | v => return v) := stripId_wrong (st "<f at 0x012345>") (by decide +kernel)

def GetDocsHere : Prop := DocOfLaw docOf ∧ GetDocLaw getDoc ∧ SplitDocLaw splitDoc
theorem getDocsHere : GetDocsHere := ⟨fun _ _ _ => rfl, fun _ _ _ => getDoc_iff.2 rfl, fun _ _ _ => splitDoc_iff.2 rfl⟩
def NamesHere : Prop := ArgSpecLaw argSpec ∧ ClassNameLaw className ∧ ParentNameLaw parentName
theorem namesHere : NamesHere := ⟨fun _ _ _ => argSpec_iff.2 rfl, fun _ _ _ _ => className_iff.2 rfl, fun _ _ _ _ => parentName_iff.2 rfl⟩
def TextHere : Prop := PathDirsLaw pathDirs ∧ ReplaceLaw replaceM ∧ CramLaw cram ∧ StripIdLaw stripId
theorem textHere : TextHere := ⟨fun _ _ => pathDirs_iff.2 rfl, fun _ _ w _ => (replace_iff (w := w) _ _).2 rfl, fun _ _ w _ => (cram_iff (w := w)).2 rfl, fun _ w _ => (stripId_iff (w := w)).2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
