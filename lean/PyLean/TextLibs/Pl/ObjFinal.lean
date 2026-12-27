import PyLean.TextLibs.Pl.ObjUri
import PyLean.TextLibs.Pl.ObjWrong

/-! What the bodies of Lib/pathlib/__init__.py compute, all in one statement -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut sepOf Parts parse show_ nameOf parentOf parentsOf stemOf suffixOf partsOf)

/-- The functions of the file -/
structure Bodies where
  make : World PS Ob → Ob → List Ob → PM Ob := Obj.make
  withSegments : World PS Ob → Ob × List Ob → PM Ob := fun W => Pl.withSegments W
  joinpath : World PS Ob → Ob × List Ob → PM Ob := fun W => Pl.joinpath W
  truediv : B2 := fun W => Pl.truediv W
  rtruediv : B2 := fun W => Pl.rtruediv W
  rawPath : B1 := fun W => Pl.rawPath W
  drive : B1 := driveB
  root : B1 := rootB
  tail : B1 := tailB
  str : B1 := fun W => pureStr W
  asPosix : B1 := fun W => Pl.asPosix W
  repr : B1 := fun W => pureRepr W
  strNormcase : B1 := fun W => Pl.strNormcase W
  hash : B1 := fun W => pureHash W
  partsNormcase : B1 := fun W => Pl.partsNormcase W
  eq : B2 := fun W => pureEq W
  order : String → B2 := fun c W => Pl.order W c
  parts : B1 := fun W => Pl.parts W
  anchor : B1 := fun W => Pl.anchor W
  name : B1 := fun W => Pl.name W
  stem : B1 := fun W => Pl.stem W
  suffix : B1 := fun W => Pl.suffix W
  parent : B1 := fun W => Pl.parent W
  withName : B2 := fun W => Pl.withName W
  withStem : B2 := fun W => Pl.withStem W
  withSuffix : B2 := fun W => Pl.withSuffix W
  relativeTo : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob := fun W => Pl.relativeTo W
  isRelativeTo : B2 := fun W => Pl.isRelativeTo W
  isAbsolute : B1 := fun W => Pl.isAbsolute W

/-- For a path `p` of the flavour `w` made from the texts `raw`, and another one, `q`, each function gives what Pl/Text.lean says of the drive, the root and the names, or raises ValueError with the text here. -/
def Runs (B : Bodies) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (w : Bool) (i : Nat) (raw : List T), 12 ≤ n → Is E s w i raw →
  let W := world E n; let p := Ob.path w i; let P := pts w raw
  -- new paths
  (∀ l r, Args E s w l r → New E (B.make W (.cls w) l) s w r ∧ New E (B.withSegments W (p, l)) s w r ∧ New E (B.joinpath W (p, l)) s w (raw ++ r)) ∧
  (∀ a r, Args E s w [a] r → New E (B.truediv W (p, a)) s w (raw ++ r)) ∧ (∀ t, New E (B.rtruediv W (p, .str t)) s w (t :: raw)) ∧
  -- texts and keys
  Val E (B.rawPath W p) s (.str (rawText w raw)) ∧ Val E (B.drive W p) s (.str P.1) ∧ Val E (B.root W p) s (.str P.2.1) ∧ Val E (B.tail W p) s (.lst (ofT P.2.2)) ∧ Val E (B.str W p) s (.str (show_ w P)) ∧
  Val E (B.asPosix W p) s (.str ((show_ w P).map fun c => if c == sepOf w then 47 else c)) ∧ Val E (B.repr W p) s (.str (reprOf E w P)) ∧ Val E (B.strNormcase W p) s (.str (norm E w P)) ∧
  Val E (B.hash W p) s (.int (E.hash (norm E w P))) ∧ Val E (B.partsNormcase W p) s (.lst (ofT (cut (sepOf w) (norm E w P)))) ∧
  -- comparisons
  (∀ w' j raw', Is E s w' j raw' → Val E (B.eq W (p, .path w' j)) s (.bool (norm E w P == norm E w' (pts w' raw') && w == w'))) ∧
  (∀ c, Cmp c → (∀ j raw', Is E s w j raw' → Val E (B.order c W (p, .path w j)) s (.bool (cmpOf c (cut (sepOf w) (norm E w P)) (cut (sepOf w) (norm E w (pts w raw')))))) ∧ ∀ j, Val E (B.order c W (p, .path (!w) j)) s .nimpl) ∧
  -- parts
  Val E (B.parts W p) s (.tup (ofT (partsOf P))) ∧ Val E (B.anchor W p) s (.str (P.1 ++ P.2.1)) ∧ Val E (B.name W p) s (.str (nameOf P)) ∧ Val E (B.stem W p) s (.str (stemOf (nameOf P))) ∧ Val E (B.suffix W p) s (.str (suffixOf (nameOf P))) ∧
  Gives E (B.parent W p) s w (parentOf P) ∧
  (∀ t, Out E (B.withName W (p, .str t)) s w (Text.withName w P t) (nameText E w P t)) ∧ (∀ t, Out E (B.withStem W (p, .str t)) s w (Text.withStem w P t) (stemText E w P t)) ∧ (∀ t, Out E (B.withSuffix W (p, .str t)) s w (Text.withSuffix w P t) (suffixText E w P t)) ∧
  -- the path relative to `o`, a text or a path of this flavour
  (∀ o r, Oth E s w o r → Val E (B.isRelativeTo W (p, o)) s (.bool (under E w P (pts w r))) ∧ ∀ (up : Option Bool) (k : Nat), (pts w r).2.2.length + 1 < k → match relTo E w (up.getD false) P (pts w r) with
    | .ok q => Gives E (B.relativeTo W k (p, o, up.map .bool)) s w q
    | .error t => Er E (B.relativeTo W k (p, o, up.map .bool)) s (.exc "ValueError" [.str t])) ∧
  (w = false → Val E (B.isAbsolute W p) s (.bool (!P.2.1.isEmpty)))
theorem pureRepr_run {E : Env} {W : World PS Ob} {s : PS} {w : Bool} {i : Nat} {raw : List T} (D : Deep E 4 W) (h : Is E s w i raw) : Val E (pureRepr W (.path w i)) s (.str (reprOf E w (pts w raw))) := by
  have k := c_posix D h
  obtain ⟨W', rfl⟩ := D.one
  unfold pureRepr; prim []
  refine vb k fun s1 _ => ?_
  prim []; exact val_pure _
theorem runs_proven : Runs {} := by
  intro E n s w i raw hn h W p P
  have M : ∀ c j, Val E (Pl.order W c (.path w i, .path (!w) j)) s .nimpl := fun c j => by rw [order_mixed (W := W) (E := E) (deep hn)]; exact val_pure _
  refine ⟨fun l r a => ⟨make_run (deep hn) a, withSegments_run (deep hn) a, joinpath_run (deep hn) h a⟩, fun a r x => truediv_run (deep hn) h x, fun t => rtruediv_run (r := [t]) (deep hn) h fun l r' a => .str t a, ?_, drive_run (deep hn) h, root_run (deep hn) h, tail_run (deep hn) h, pureStr_run (deep hn) h, asPosix_run (deep hn) h,
    ?_, strNormcase_run (deep hn) h, pureHash_run (deep hn) h, partsNormcase_run (deep hn) h, fun w' j raw' h' => pureEq_run (deep hn) h h', fun c hc => ⟨fun j raw' h' => order_run hc (deep hn) h h', fun j => M c j⟩,
    parts_run (deep hn) h, anchor_run (deep hn) h, name_run (deep hn) h, stem_run (deep hn) h, suffix_run (deep hn) h, parent_run (deep hn) h, fun t => ?_, fun t => withStem_run (deep hn) h t, fun t => withSuffix_run (deep hn) h t, fun o r ho => ⟨isRelativeTo_run (deep hn) h ho, fun up k hk => relativeTo_run (deep hn) h ho hk⟩, fun e => by subst e; exact isAbsolute_run (deep hn) h⟩
  · obtain ⟨W', e⟩ := (deep hn : Deep E 1 (world E n)).one
    show Val E (rawPath W p) s _; rw [show W = _ from e]; exact rawPath_run h
  · exact pureRepr_run (deep hn) h
  · have := withName_run (E := E) (deep hn) h t
    show Out E (Pl.withName W (p, .str t)) s w (Text.withName w P t) _
    unfold Out; exact this

/-! Wrong bodies: one function changed -/

theorem runs_wrong1 : ¬Runs { str := namesOnly } := fun h => by have := (h E0 12 SA false 0 _ le12 (is0 rfl)).2.2.2.2.2.2.2.1.look; revert this; decide +kernel
theorem runs_wrong2 : ¬Runs { rawPath := fun W => pureStr W } := fun h => by have := (h E0 12 (S0 false ["a//b"]) false 0 _ le12 (is0 rfl)).2.2.2.1.look; revert this; decide +kernel
/-- The texts of the path come after those of the argument. -/
theorem runs_wrong3 : ¬Runs { truediv := fun W => Pl.rtruediv W } := fun h => by
  obtain ⟨a, s1, e, _, j, rfl, r, h1, h2⟩ := (h E0 12 SA false 0 _ le12 (is0 rfl)).2.1 (.str [122]) [[122]] (.str _ .nil)
  have : (match (Pl.rtruediv W0 (.path false 0, .str [122]) SA) with | (.ok (.path _ j), s) => (s.heap[j]?.bind (·.raw)) | _ => none) = some [[122], cs "/a/b.c"] := by decide +kernel
  have e : Pl.rtruediv W0 (.path false 0, .str [122]) SA = (.ok (.path false j), s1) := e
  rw [e] at this; dsimp only at this; rw [h1] at this; have := (show r.raw = _ from this).symm.trans h2.raws
  revert this; decide +kernel
theorem runs_wrong4 : ¬Runs { strNormcase := fun W => pureStr W } := fun h => by have := (h E0 12 (S0 true ["A"]) true 0 _ le12 (is0 rfl)).2.2.2.2.2.2.2.2.2.2.1.look; revert this; decide +kernel
theorem runs_wrong5 : ¬Runs { stem := fun W => Pl.name W } := fun h => by have := (h E0 12 SA false 0 _ le12 (is0 rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.look; revert this; decide +kernel
/-- ValueError in place of each '..' -/
theorem runs_wrong6 : ¬Runs { relativeTo := fun W k (p, q, _) => Pl.relativeTo W k (p, q, none) } := fun h => by
  have := ((h E0 12 (S0 false ["/a/b", "/a/c"]) false 0 _ le12 (is0 rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.path false 1) _ (.inr ⟨1, rfl, is0 rfl⟩)).2 (some true) 9 (by decide +kernel)
  have e : (relTo E0 false true (pts false [cs "/a/b"]) (pts false [cs "/a/c"])).toOption = some ([], [], [dd, [98]]) := by decide +kernel
  simp only [Option.getD_some] at this
  cases k : relTo E0 false true (pts false [cs "/a/b"]) (pts false [cs "/a/c"]) with
  | error t => rw [k] at e; cases e
  | ok q =>
  rw [k] at this
  have := Works.look.1 (To.works this); revert this; decide +kernel
theorem runs_wrong7 : ¬Runs { eq := fun W (p, q) => do return .bool (textOf (← W.call "str(_)" [p]) == textOf (← W.call "str(_)" [q])) } := fun h => by
  have := ((h E0 12 (S0 true ["A", "a"]) true 0 _ le12 (is0 rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 true 1 _ (is0 rfl)).look; revert this; decide +kernel

/-! `as_uri` and `from_uri` -/

/-- What `LawUriB` says of the path '/a%20b' -/
theorem uriCase {a : B1} {f : B2} (h : LawUriB a f) : let W := uriStep E0 id (fun _ => none) (fun _ => false) .strict W0; Val E0 (do let u ← a W (.path false 0); let q ← f W (.cls false, u); pureEq W (q, .path false 0)) (S0 false ["/a%20b"]) (.bool true) := by
  have := h E0 id (fun _ => none) (fun _ => false) .strict 12 (S0 false ["/a%20b"]) 0 _ le12 (is0 rfl)
  dsimp only at this
  rw [ite_eq_right (by decide +kernel)] at this
  exact this (by
    intro c m; have : ∀ c ∈ show_ false (pts false [cs "/a%20b"]), c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false := by decide +kernel
    exact this c m)
/-- The text without quotes -/
theorem uriB_wrong1 : ¬LawUriB (fun W p => do if (← asks W "_.is_absolute()" [p]) = false then fail W "ValueError" (cs "relative paths can't be expressed as file URIs") else return .str (cs "file://" ++ textOf (← W.call "str(_)" [p]))) fromUri := fun h => by
  have := (uriCase h).look; revert this; decide +kernel
/-- The URI is not unquoted: only 'file://' is taken off. -/
theorem uriB_wrong2 : ¬LawUriB asUri (fun W (c, u) => W.call "_(_)" [c, .str ((textOf u).drop 7)]) := fun h => by have := (uriCase h).look; revert this; decide +kernel
/-- No check for a root -/
theorem uriB_wrong3 : ¬LawUriB (fun W p => do W.call "pathname2url(_, add_scheme=_)" [← W.call "str(_)" [p], W.bool true]) fromUri := fun h => by
  have := h E0 id (fun _ => none) (fun _ => false) .strict 12 (S0 false ["a"]) 0 _ le12 (is0 rfl)
  dsimp only at this; rw [ite_eq_left (by decide +kernel)] at this
  have := Refuses.look ⟨_, this⟩; revert this; decide +kernel
end PyLean.TextLibs.Pl.Obj
