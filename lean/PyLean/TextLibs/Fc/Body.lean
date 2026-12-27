import PyLean.TextLibs.Tb.FormatSpec

/-!
Bodies of Lib/filecmp.py, in the world of `Tb/World.lean`: files, directories, `os`, `stat`, the cache and the attributes of a `dircmp` are steps.
-/

namespace PyLean.TextLibs.Fc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U O : Type} (W : World U O)

/-- `for x in o: body(x)` -/
def loop (n : Nat) (o : O) (body : O → M U Unit) : M U Unit := do
  let it ← W.call "iter(_)" [o]
  forX W (fun _ x => body x) it n ()
/-- `clear_cache()`, Lib/filecmp.py:26-28 -/
def clearCache : M U Unit := do let _ ← W.call "_cache.clear()" []
/-- `s[0] != stat.S_IFREG` -/
def irregular (s : O) : M U Bool := do W.test "_ != _" [← W.call "_[_]" [s, W.int 0], W.int 0o100000]
/-- `cmp(f1, f2, shallow=True)`, :30-68 -/
def cmp (f1 f2 : O) (shallow : Opt O) : M U O := do
  let s1 ← W.call "_sig(_)" [← W.call "os.stat(_)" [f1]]
  let s2 ← W.call "_sig(_)" [← W.call "os.stat(_)" [f2]]
  let a ← irregular W s1
  let a ← if a = true then pure true else irregular W s2
  if a = true then return W.bool false else
  let t ← W.truth (shallow.getD (W.bool true))
  let e ← if t = true then W.test "_ == _" [s1, s2] else pure false
  if e = true then return W.bool true else
  let d ← W.test "_ != _" [← W.call "_[_]" [s1, W.int 1], ← W.call "_[_]" [s2, W.int 1]]
  if d = true then return W.bool false else
  let key := W.tup [f1, f2, s1, s2]
  let old ← W.call "_cache.get(_)" [key]
  if W.isNone old = false then return old else
  let r ← W.call "_do_cmp(_, _)" [f1, f2]
  let k ← W.num "len(_cache)" []
  let _ ← if k > 100 then W.call "clear_cache()" [] else pure W.none
  let _ ← W.call "_cache[_] = _" [key, r]
  return r
/-- `_sig(st)`, :70-73 -/
def sig (st : O) : M U O := do
  let m ← W.call "stat.S_IFMT(_)" [← W.attr "st_mode" st]
  let z ← W.attr "st_size" st
  return W.tup [m, z, ← W.attr "st_mtime" st]
/-- `with m as f: return body(f)`, at the end of a function -/
def withX (m : O) (body : O → M U O) : M U O := do
  let f ← W.call "_.__enter__()" [m]
  let r ← tryX (do return some (← body f)) fun e => some (do
    let t ← W.truth (← W.call "_.__exit__(error)" [m])
    if t = true then return none else raise e)
  match r with
  | some v => do let _ ← W.call "_.__exit__()" [m]; return v
  | none => return W.none
/-- The loop of `_do_cmp`, :78-84 -/
def readBoth (n : Nat) (p q : O) : M U O :=
  whileX (fun (_ : Unit) => do
    let a ← W.call "_.read(_)" [p, W.int 8192]
    let b ← W.call "_.read(_)" [q, W.int 8192]
    let d ← W.test "_ != _" [a, b]
    if d = true then return .inr (W.bool false) else
    let t ← W.truth a
    if t = false then return .inr (W.bool true) else return .inl ()) n ()
/-- `_do_cmp(f1, f2)`, :75-84 -/
def doCmp (n : Nat) (f1 f2 : O) : M U O := do
  withX W (← W.call "open(_, _)" [f1, W.str (cs "rb")]) fun p => do withX W (← W.call "open(_, _)" [f2, W.str (cs "rb")]) fun q => readBoth W n p q

/-! ### `dircmp` -/

def ignores : List T := ["RCS", "CVS", "tags", ".git", ".hg", ".bzr", "_darcs", "__pycache__"].map cs
/-- `dircmp.__init__`, :127-138 -/
def init (x a b : O) (ignore hide shallow : Opt O) : M U Unit := do
  W.setattr "left" x a
  W.setattr "right" x b
  let h := hide.getD W.none
  W.setattr "hide" x (if W.isNone h = true then W.lst [W.str (cs "."), W.str (cs "..")] else h)
  let i := ignore.getD W.none
  W.setattr "ignore" x (if W.isNone i = true then W.lst (ignores.map W.str) else i)
  W.setattr "shallow" x (shallow.getD (W.bool true))
/-- `_filter(os.listdir(self.side), self.hide+self.ignore)` into `self.side_list` -/
def listSide (x : O) (side : String) : M U Unit := do
  let l ← W.call "os.listdir(_)" [← W.attr side x]
  let h ← W.attr "hide" x
  let s ← W.call "_ + _" [h, ← W.attr "ignore" x]
  W.setattr (side ++ "_list") x (← W.call "_filter(_, _)" [l, s])
/-- `phase0`, :140-146 -/
def phase0 (x : O) : M U Unit := do
  listSide W x "left"
  listSide W x "right"
  let _ ← W.call "_.sort()" [← W.attr "left_list" x]
  let _ ← W.call "_.sort()" [← W.attr "right_list" x]
/-- `os.stat(p)`, and None after an OSError or ValueError, :165-178 -/
def statOf (p : O) : M U (Option O) :=
  tryX (do return some (← W.call "os.stat(_)" [p])) fun e => if W.isExc "OSError" e = true ∨ W.isExc "ValueError" e = true then some (pure none) else none
/-- `os.path.join(self.side, x)` -/
def joined (d : O) (side : String) (x : O) : M U O := do W.call "os.path.join(_, _)" [← W.attr side d, x]
/-- `self.name.append(x)` -/
def app (d : O) (name : String) (x : O) : M U Unit := do let _ ← W.call "_.append(_)" [← W.attr name d, x]
/-- A pass of the loop of `phase2`, :160-190 -/
def sortName (d x : O) : M U Unit := do
  let pa ← joined W d "left" x
  let pb ← joined W d "right" x
  let a ← statOf W pa
  let b ← statOf W pb
  match a, b with
  | some a, some b => do
    let ta ← W.call "stat.S_IFMT(_)" [← W.attr "st_mode" a]
    let tb ← W.call "stat.S_IFMT(_)" [← W.attr "st_mode" b]
    let ne ← W.test "_ != _" [ta, tb]
    if ne = true then app W d "common_funny" x else
    let dir ← W.test "stat.S_ISDIR(_)" [ta]
    if dir = true then app W d "common_dirs" x else
    let reg ← W.test "stat.S_ISREG(_)" [ta]
    if reg = true then app W d "common_files" x else app W d "common_funny" x
  | _, _ => app W d "common_funny" x
/-- `phase2`, :155-190 -/
def phase2 (n : Nat) (d : O) : M U Unit := do
  W.setattr "common_dirs" d (W.lst [])
  W.setattr "common_files" d (W.lst [])
  W.setattr "common_funny" d (W.lst [])
  loop W n (← W.attr "common" d) (sortName W d)
/-- `phase3`, :192-194 -/
def phase3 (d : O) : M U Unit := do
  let l ← W.attr "left" d
  let r ← W.attr "right" d
  let c ← W.attr "common_files" d
  let (a, b, c) ← W.triple (← W.call "cmpfiles(_, _, _, _)" [l, r, c, ← W.attr "shallow" d])
  W.setattr "same_files" d a
  W.setattr "diff_files" d b
  W.setattr "funny_files" d c
/-- `phase4`, :196-206 -/
def phase4 (n : Nat) (d : O) : M U Unit := do
  W.setattr "subdirs" d (← W.call "{}" [])
  loop W n (← W.attr "common_dirs" d) fun x => do
    let a ← joined W d "left" x
    let b ← joined W d "right" x
    let i ← W.attr "ignore" d
    let h ← W.attr "hide" d
    let v ← W.call "_.__class__(_, _, _, _, shallow=_)" [d, a, b, i, h, ← W.attr "shallow" d]
    let _ ← W.call "_[_] = _" [← W.attr "subdirs" d, x, v]
/-- `for sd in self.subdirs.values(): body(sd)` -/
def subs (n : Nat) (d : O) (body : O → M U Unit) : M U Unit := do loop W n (← W.call "_.values()" [← W.attr "subdirs" d]) body
/-- `phase4_closure`, :208-211 -/
def phase4Closure (n : Nat) (d : O) : M U Unit := do
  let _ ← W.call "_.phase4()" [d]
  subs W n d fun x => do let _ ← W.call "_.phase4_closure()" [x]
/-- The lists of the report with what stands before them; for the first two, the directory stands in between. -/
def sections : List (String × Option String × String) :=
  [("left_only", some "left", "Only in"), ("right_only", some "right", "Only in"), ("same_files", none, "Identical files :"), ("diff_files", none, "Differing files :"),
   ("funny_files", none, "Trouble with common files :"), ("common_dirs", none, "Common subdirectories :"), ("common_funny", none, "Common funny cases :")]
/-- `if self.a: self.a.sort(); print(..., self.a)` -/
def section_ (d : O) (p : String × Option String × String) : M U Unit := do
  let t ← W.truth (← W.attr p.1 d)
  if t = true then
    let _ ← W.call "_.sort()" [← W.attr p.1 d]
    match p.2.1 with
    | some side => do
      let s ← W.attr side d
      let _ ← W.call "print(_, _, _, _)" [W.str (cs p.2.2), s, W.str (cs ":"), ← W.attr p.1 d]
    | none => do let _ ← W.call "print(_, _)" [W.str (cs p.2.2), ← W.attr p.1 d]
/-- `report`, :213-236 -/
def report (d : O) : M U Unit := do
  let l ← W.attr "left" d
  let _ ← W.call "print(_, _, _)" [W.str (cs "diff"), l, ← W.attr "right" d]
  eachX (fun _ p => section_ W d p) sections ()
/-- `report_partial_closure`, :238-242, and `report_full_closure`, :244-248, which differ in the method of the parts -/
def reportSubs (n : Nat) (method : String) (d : O) : M U Unit := do
  let _ ← W.call "_.report()" [d]
  subs W n d fun x => do
    let _ ← W.call "print()" []
    let _ ← W.call method [x]
/-- `methodmap`, :250-254 -/
def methodmap : List (String × String) :=
  [("subdirs", "phase4"), ("same_files", "phase3"), ("diff_files", "phase3"), ("funny_files", "phase3"), ("common_dirs", "phase2"), ("common_files", "phase2"), ("common_funny", "phase2"),
   ("common", "phase1"), ("left_only", "phase1"), ("right_only", "phase1"), ("left_list", "phase0"), ("right_list", "phase0")]
/-- `__getattr__(attr)`, :256-260 -/
def getAttr (d : O) (name : String) : M U O := match methodmap.lookup name with
  | none => raise (.named "AttributeError" name)
  | some p => do
    let _ ← W.call s!"dircmp.{p}(_)" [d]
    W.attr name d

/-! ### Functions of the module -/

/-- The lists of `cmpfiles` with `x` behind the one with the index `i`. -/
def putAt (l : List O × List O × List O) (i : Int) (x : O) : Option (List O × List O × List O) :=
  if i = 0 ∨ i = -3 then some (l.1 ++ [x], l.2) else if i = 1 ∨ i = -2 then some (l.1, l.2.1 ++ [x], l.2.2) else if i = 2 ∨ i = -1 then some (l.1, l.2.1, l.2.2 ++ [x]) else none
/-- `cmpfiles(a, b, common, shallow=True)`, :265-283 -/
def cmpfiles (n : Nat) (a b common : O) (shallow : Opt O) : M U O := do
  let it ← W.call "iter(_)" [common]
  let l ← forX W (fun (l : List O × List O × List O) x => do
    let ax ← W.call "os.path.join(_, _)" [a, x]
    let bx ← W.call "os.path.join(_, _)" [b, x]
    let i ← W.num "_cmp(_, _, _)" [ax, bx, shallow.getD (W.bool true)]
    match putAt l i x with
    | some l => return l
    | none => raise (.indexError "tuple index out of range")) it n ([], [], [])
  return W.tup [W.lst l.1, W.lst l.2.1, W.lst l.2.2]
/-- `_cmp(a, b, sh, abs=abs, cmp=cmp)`, :292-296 -/
def cmp_ (a b sh : O) : M U O :=
  tryX (do
    let t ← W.truth (← W.call "abs(_)" [← W.call "cmp(_, _, _)" [a, b, sh]])
    return W.bool !t) fun e => if W.isExc "OSError" e = true ∨ W.isExc "ValueError" e = true then some (pure (W.int 2)) else none
/-- `_filter(flist, skip)`, :301-302 -/
def filter_ (n : Nat) (l skip : O) : M U O := do
  let it ← W.call "iter(_)" [l]
  return W.lst (← forX W (fun r x => do
    let t ← W.test "_ in _" [x, skip]
    return if t = true then r else r ++ [x]) it n [])
/-- `demo()`, :307-317 -/
def demo : M U Unit := do
  let (options, args) ← W.pair (← W.call "getopt.getopt(_, _)" [← W.call "sys.argv[1:]" [], W.str (cs "r")])
  let k ← W.num "len(_)" [args]
  if k ≠ 2 then raise (.named "GetoptError" "need exactly two args") else
  let a ← W.call "_[_]" [args, W.int 0]
  let d ← W.call "dircmp(_, _)" [a, ← W.call "_[_]" [args, W.int 1]]
  let r ← W.test "_ in _" [W.tup [W.str (cs "-r"), W.str []], options]
  let _ ← W.call (if r = true then "_.report_full_closure()" else "_.report()") [d]
end

/-! ### `phase1` -/

/-- `dict(...)` of items whose keys are `key`: a key keeps its first place and gets the last item. -/
def toDict {κ β : Type} [DecidableEq κ] (key : β → κ) (l : List β) : List (κ × β) :=
  l.foldl (fun d x => if d.any (·.1 == key x) = true then d.map (fun p => if p.1 = key x then (p.1, x) else p) else d ++ [(key x, x)]) []
/-- What `phase1` makes of the two lists of items: `common`, `left_only` and `right_only` -/
def split1 {κ β : Type} [DecidableEq κ] (key : β → κ) (l r : List β) : List β × List β × List β :=
  let a := toDict key l
  let b := toDict key r
  ((a.filter fun p => b.any (·.1 == p.1)).map (·.2), (a.filter fun p => !b.any (·.1 == p.1)).map (·.2), (b.filter fun p => !a.any (·.1 == p.1)).map (·.2))

section
variable {U O : Type} (W : World U O)

def eqO : DecidableEq O := fun a b => decidable_of_iff _ (W.same_eq a b)
/-- `zip(map(os.path.normcase, self.name), self.name)`: the attribute is read twice, and there are two iterators -/
def pairs (n : Nat) (d : O) (name : String) : M U (List (O × O)) := do
  let i ← W.call "iter(_)" [← W.attr name d]
  let j ← W.call "iter(_)" [← W.attr name d]
  whileX (fun l => do
    match ← W.next i with
    | none => return .inr l
    | some x => do
      let k ← W.call "os.path.normcase(_)" [x]
      match ← W.next j with
      | none => return .inr l
      | some y => return .inl (l ++ [(k, y)])) n []
/-- `phase1`, :148-153 -/
def phase1 (n : Nat) (d : O) : M U Unit := do
  let _ := eqO W
  let l ← pairs W n d "left_list"
  let r ← pairs W n d "right_list"
  let t := split1 (·.1) l r
  W.setattr "common" d (W.lst (t.1.map (·.2)))
  W.setattr "left_only" d (W.lst (t.2.1.map (·.2)))
  W.setattr "right_only" d (W.lst (t.2.2.map (·.2)))
end
end PyLean.TextLibs.Fc
