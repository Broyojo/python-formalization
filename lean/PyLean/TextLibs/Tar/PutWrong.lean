import PyLean.TextLibs.Tar.PutWorld

/-! Wrong functions for `gettarinfo`, `list`, `addfile` and `add`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only)

/-- `gettarinfo`: the name in the archive not looked at; a second link always a file of its own; the names of the owners not kept; the size also for a directory; links followed; the inode not kept; also for reading -/
theorem gettar_wrong : (¬GettarSpec fun W n a f => gettarinfo W n none f) ∧
    (¬GettarSpec fun W n a f => (do set_ fun s => { s with inodes := [] }; gettarinfo W n a f)) ∧
    (¬GettarSpec fun W n a f => (do let r ← gettarinfo W n a f; set_ fun s => { s with unames := [], gnames := [] }; return r)) ∧
    (¬GettarSpec fun W n a f => (do let r ← gettarinfo W n a f; return r.map fun m => ⟨m.id, { m.ti with size := if m.ti.type = [53] then 3 else m.ti.size }⟩)) ∧
    (¬GettarSpec fun W n a f => gettarinfo { W with lstat := W.stat } n a f) ∧
    (¬GettarSpec fun W n a f => (do let r ← gettarinfo W n a f; set_ fun s => { s with inodes := [] }; return r)) ∧
    (¬GettarSpec fun W n a f => (do let m := (← self_).mode; set_ fun s => { s with mode := cs "w" }; let r ← gettarinfo W n a f; set_ fun s => { s with mode := m }; return r)) :=
  ⟨kw gettar_spec, aw, (cs "f", some (cs "q"), none), st (ar "w"),
   kw gettar_spec, aw, (cs "f", none, none), st { ar "w" with inodes := [((7, 1), cs "e")] },
   kw gettar_spec, aw, (cs "f", none, none), st (ar "w"),
   kw gettar_spec, aw, (cs "d", none, none), st (ar "a"),
   kw gettar_spec, aw, (cs "l", none, none), st (ar "x"),
   kw gettar_spec, aw, (cs "f", none, none), st (ar "w"),
   kw gettar_spec, aw, (cs "f", none, none), st (ar "r")⟩
/-- `list`: always short; the given members not looked at; the target of a hard link left out; a closed archive too; a directory as a file -/
theorem list_wrong : (¬ListSpec fun W n v l => listAll W n false l) ∧
    (¬ListSpec fun W n v l => listAll W n v none) ∧
    (¬ListSpec fun W n v l => listAll W n v (l.map (·.map fun m => ⟨m.id, { m.ti with type := if m.ti.type = [49] then [48] else m.ti.type }⟩))) ∧
    (¬ListSpec fun W n v l => eachOf W.toWalkW n id l (fun m _ => low (listOne W v m.ti)) ()) ∧
    (¬ListSpec fun W n v l => listAll W n v (l.map (·.map fun m => ⟨m.id, { m.ti with type := if m.ti.type = [53] then [48] else m.ti.type }⟩))) :=
  ⟨kn list_spec, aw, (true, some [me 0 "a"]), st tree,
   kn list_spec, aw, (false, some [me 0 "a"]), st tree,
   kn list_spec, aw, (true, some [me 4 "h" 49 "a"]), st tree,
   kn list_spec, aw, (false, some []), st { tree with closed := true },
   kn list_spec, aw, (false, some [me 1 "d" 53]), st tree⟩
/-- `ka` for `addfile`, which needs only the methods of files -/
macro "kf" W:term "," a:term "," s:term : term => `(fun x => Only.wrong (addfile_spec Wd Nat $W) $a $s (by decide +kernel) (x Wd Nat $W))
/-- `addfile`: a file that is missing not noted; the member not put into the list; data only of regular files; the offset without the data; the header not counted; the header after the data; also for reading -/
theorem addfile_wrong : (¬AddfileSpec fun W t f => if f = none then addfile W { t with size := 0 } none else addfile W t f) ∧
    (¬AddfileSpec fun W t f => (do let l := (← self_).members; addfile W t f; set_ fun s => { s with members := l })) ∧
    (¬AddfileSpec fun W t f => addfile W t (if isreg t = true then f else none)) ∧
    (¬AddfileSpec fun W t f => (do addfile W t f; if f ≠ none then set_ fun s => { s with offset := s.offset - (t.size + 511) / 512 * 512 })) ∧
    (¬AddfileSpec fun W t f => (do addfile W t f; set_ fun s => { s with offset := s.offset - 512 })) ∧
    (¬AddfileSpec fun W t f => (do match f with | some f => (do check (some (cs "awx")); dataOf W t.size f) | none => pure (); addfile W t none)) ∧
    (¬AddfileSpec fun W t f => (do let m := (← self_).mode; set_ fun s => { s with mode := cs "w" }; addfile W t f; set_ fun s => { s with mode := m })) :=
  ⟨kf (aw).toFileW, ((me 0 "a" 48 "" 3).ti, none), st (ar "w"),
   kf (aw).toFileW, ((me 0 "a").ti, none), st (ar "w"),
   kf (aw).toFileW, ((me 0 "d" 53 "" 3).ti, some 5), st (ar "w") [1, 2, 3, 4],
   kf (aw).toFileW, ((me 0 "a" 48 "" 3).ti, some 5), st (ar "w") [1, 2, 3, 4],
   kf (aw).toFileW, ((me 0 "a").ti, none), st (ar "a"),
   kf (aw).toFileW, ((me 0 "a").ti, some 5), st (ar "w"),
   kf (aw).toFileW, ((me 0 "a").ti, none), st (ar "r")⟩
/-- `add` with a filter, with `recursive`, two levels deep -/
macro "kd" W:term "," f:term "," r:term "," a:term "," s:term : term => `(fun x => Only.wrong (add_spec Wd Nat Nat $W $f $r 2) $a $s (by decide +kernel) (x Wd Nat Nat $W $f $r 2))
/-- `add`: always with what is in a directory; never; no filter; the archive in itself; the names in a directory backwards; the name in the archive not looked at; the file not closed -/
theorem add_wrong : (¬AddSpec fun W f r n a b => add W f true n a b) ∧
    (¬AddSpec fun W f r n a b => add W f false n a b) ∧
    (¬AddSpec fun W f r n a b => add W none r n a b) ∧
    (¬AddSpec fun W f r n a b => (do let m := (← self_).name; set_ fun s => { s with name := none }; add W f r n a b; set_ fun s => { s with name := m })) ∧
    (¬AddSpec fun W f r n a b => add { W with paths := { W.paths with join := fun p l => W.paths.join p (l.map fun x => if x = cs "x" then cs "y" else if x = cs "y" then cs "x" else x) } } f r n a b) ∧
    (¬AddSpec fun W f r n a b => add W f r n a none) ∧
    (¬AddSpec fun W f r n a b => add { W with close := fun _ => pure () } f r n a b) :=
  ⟨kd aw, none, false, (cs "d", none), st (ar "w"),
   kd aw, none, true, (cs "d", none), st (ar "w"),
   kd aw, (some fun _ => pure none), true, (cs "f", none), st (ar "w"),
   kd aw, none, true, (cs "a", none), st (ar "w"),
   kd aw, none, true, (cs "d", none), st (ar "w"),
   kd aw, none, true, (cs "f", some (cs "g")), st (ar "w"),
   kd aw, none, true, (cs "f", none), st (ar "w") [1, 2, 3]⟩
end PyLean.TextLibs.Taf.Rw
