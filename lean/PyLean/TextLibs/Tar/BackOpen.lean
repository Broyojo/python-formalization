import PyLean.TextLibs.Tar.RecWrong
import PyLean.TextLibs.Ta.ProcBack

/-! An archive that addfile has written is read back: a statement that is tested and not proved. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- One file for the archive (`none`), with its place, and files of data that are read from their start and only once (`some d`) -/
def arcFile (txt : Txt) (isA : String → PyExc → Bool) : WalkW (B × Nat) (Option B) where
  read f n s := match f with
    | none => let r := if n < 0 then s.1.drop s.2 else (s.1.drop s.2).take n.toNat; (.ok r, s.1, s.2 + r.length)
    | some d => (.ok (if n < 0 then d else d.take n.toNat), s)
  tell _ s := (.ok s.2, s)
  seek _ n s := (.ok (), s.1, n.toNat)
  write _ b s := (.ok (), s.1.take s.2 ++ b ++ s.1.drop (s.2 + b.length), s.2 + b.length)
  close _ s := (.ok (), s)
  err _ s := (.ok (), s)
  txt := txt
  intB _ := .error (.valueError "")
  isA := isA
  normpath p s := (.ok p, s)
  dirname p s := (.ok p, s)
  zlib s := (.ok (), s)
/-- A new archive on such a file -/
def newArc (mode : String) (fmt : Int) (e er : T) (copy : Option Int) : TF (Option B) := { cls := cs "TarFile", name := none, mode := cs mode, rawMode := cs "rb", fileobj := none, ext := true, stream := false, fmt := fmt, dereference := false, ignoreZeros := false, encoding := e, errors := er, pax := [], debug := 0, errorlevel := 1, copybufsize := copy, closed := false, members := [], loaded := false, offset := 0, inodes := [], unames := [], gnames := [], first := some none, made := 0 }
/-- The member `t` by itself: `tobuf` gives `b`, from which `fromtarfile` makes `n`, and it knows that `size` bytes of data come after it if it is of a type with data. -/
def Alone (W : Txt) (e er : T) (fmt : Int) (t : TI Nat) (d b : B) (n : TI Nat) : Prop :=
  tobuf W t fmt e er = .ok b ∧ (d = [] ∨ (d.length : Int) = t.size) ∧ ∃ k p, fromtarfile (byteFile W b) k (k + 1) (⟨0, [], e, er⟩, 0) = (.ok n, ⟨b.length + (d.length + 511) / 512 * 512, [], e, er⟩, p)
/-- Members are added with addfile, each with its data, or with none if there are none and its size is 0 or it is no regular file; the archive is closed. Then getmembers of a new archive on the same bytes gives as many members, in the same order, each what is read for it by itself but for the two offsets, which are the places in the archive; and from its offset_data on stand its data. `copy` is copybufsize; the data are read whole, so it is 0 or at least as many as each. -/
def ArchiveBack : Prop := ∀ (W : Txt) (isA : String → PyExc → Bool) (e er : T) (fmt : Int) (copy : Option Int) (l : List (TI Nat × B)) (bs : List B) (ns : List (TI Nat)), Encodes W → l.length = bs.length → l.length = ns.length →
  (∀ (i : Nat) x b n, l[i]? = some x → bs[i]? = some b → ns[i]? = some n → Alone W e er fmt x.1 x.2 b n ∧ Bytes x.1.type ∧ 0 ≤ x.1.size ∧ (x.2 = [] → x.1.size = 0 ∨ isreg x.1 = false) ∧ (x.2.length : Int) ≤ orSize copy) →
  let F := arcFile W isA
  let put := (do eachIn (fun (x : TI Nat × B) _ => addfile F.toFileW x.1 (if x.2 = [] then none else some (some x.2))) l (); close F.toFileW : AM _ _ Unit)
  ∃ s, put (newArc "w" fmt e er copy, [], 0) = (.ok (), s) ∧ ∃ n0 : Nat, ∀ n ≥ n0, ∃ ms s', getmembers F n (newArc "r" fmt e er none, s.2.1, 0) = (.ok ms, s') ∧ ms.length = l.length ∧ s'.2.1 = s.2.1 ∧
    ∀ (i : Nat) m x b n, ms[i]? = some m → l[i]? = some x → bs[i]? = some b → ns[i]? = some n →
      let o : Nat := (((l.zip bs).take i).map fun y => y.2.length + (y.1.2.length + 511) / 512 * 512).sum
      m.ti = { n with offset := (o : Int), offsetData := (o : Int) + n.offsetData } ∧ (s.2.1.drop (o + b.length)).take x.2.length = x.2
end PyLean.TextLibs.Taf
namespace PyLean.TextLibs.Taf.Rw
open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Ta.Pw PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
/-- One case: a file with data, a directory, a link and an empty file, in each of the three formats -/
def lx : List (TI Nat × B) := [({ tiInit (cs "a") with size := 3, uname := some (cs "u") }, [1, 2, 3]), ({ tiInit (cs "d") with type := [53] }, []), ({ tiInit (cs "l") with type := [50], linkname := cs "a" }, []), (tiInit (List.replicate 101 97), [])]
def alone (fmt : Int) (t : TI Nat) : Option (B × TI Nat) := match tobuf Pw.W2 t fmt L1 strictT with
  | .ok b => match (fromtarfile (byteFile Pw.W2 b) 3 4 (⟨0, [], L1, strictT⟩, 0)).1 with | .ok n => some (b, n) | .error _ => none
  | .error _ => none
def caseOk (fmt : Int) (l : List (TI Nat × B)) : Bool :=
  let F := arcFile Pw.W2 isa
  let s := ((do eachIn (fun (x : TI Nat × B) _ => addfile F.toFileW x.1 (if x.2 = [] then none else some (some x.2))) l (); close F.toFileW : AM _ _ Unit) (newArc "w" fmt L1 strictT none, [], 0)).2
  let want := l.foldl (fun (r : Nat × List (TI Nat)) x => match alone fmt x.1 with
    | some (b, n) => (r.1 + b.length + (x.2.length + 511) / 512 * 512, r.2 ++ [{ n with offset := r.1, offsetData := r.1 + n.offsetData }])
    | none => r) (0, [])
  match (getmembers F 9 (newArc "r" fmt L1 strictT none, s.2.1, 0)).1 with | .ok ms => decide (ms.map (·.ti) = want.2 ∧ want.2.length = l.length ∧ s.2.1.length % 10240 = 0) | .error _ => false
theorem archive_case : caseOk 1 lx = true ∧ caseOk 0 (lx.take 3) = true ∧ caseOk 0 [] = true := by decide +kernel
end PyLean.TextLibs.Taf.Rw
