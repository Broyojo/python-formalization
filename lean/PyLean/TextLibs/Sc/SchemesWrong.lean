import PyLean.TextLibs.Sc.Wrong

/-! The laws of Sc/Paths.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

/-! ### Schemes and paths -/
def PreferredSchemesLaw (p : M V) : Prop := ∀ w s, PreferredSchemesAt w s (p w s)
theorem preferredSchemesLaw : PreferredSchemesLaw preferredSchemes := fun _ _ => preferredSchemes_iff.2 rfl
theorem ps_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (preferredSchemes w s)) : ¬PreferredSchemesLaw p := fun L => law_wrong (fun _ _ _ => preferredSchemes_iff) nsc w s dif (L w s)
/-- The schemes of POSIX on Windows -/
theorem ps_wrong1 : ¬PreferredSchemesLaw (seen "os.name" (st "posix") preferredSchemes) := ps_wrong (tell []) (state [("os.name", st "nt")]) (by decide +kernel)
/-- The framework of macOS is not looked at. -/
theorem ps_wrong2 : ¬PreferredSchemesLaw (seen "sys._framework" (st "") preferredSchemes) := ps_wrong (tell []) (state [("sys.platform", st "darwin"), ("sys._framework", st "Python")]) (by decide +kernel)
/-- posix_prefix for home -/
theorem ps_wrong3 : ¬PreferredSchemesLaw (thenPut "home" (st "posix_prefix") preferredSchemes) := ps_wrong (tell []) sc0 (by decide +kernel)
/-- The framework is that of every system. -/
theorem ps_wrong4 : ¬PreferredSchemesLaw (seen "sys.platform" (st "darwin") preferredSchemes) := ps_wrong (tell []) (state [("sys._framework", st "Python")]) (by decide +kernel)
/-- No framework at all is None. -/
theorem ps_wrong5 : ¬PreferredSchemesLaw (calm "AttributeError" .none preferredSchemes) := ps_wrong (tell []) (have_ [("os.name", st "posix"), ("sys.platform", st "darwin")]) (by decide +kernel)
def PreferredSchemeLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → PreferredSchemeAt a w s (p a w s)
theorem preferredSchemeLaw : PreferredSchemeLaw preferredScheme := fun _ _ _ _ => preferredScheme_iff.2 rfl
theorem pr_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (preferredScheme a w s)) (u : Usual w s := by usual) : ¬PreferredSchemeLaw p := fun L => law_wrong (fun _ _ _ => preferredScheme_iff) nsc w s dif (L a w s u)
/-- A virtual environment is not looked at. -/
theorem pr_wrong1 : ¬PreferredSchemeLaw (fun a => seen "sys.prefix" (st "/p") (preferredScheme a)) := pr_wrong (st "prefix") (tell [.ok (dictV [(st "prefix", st "posix_prefix"), (st "home", st "zz"), (st "user", st "nt")])]) (state [("sys.prefix", st "/v")]) (by decide +kernel)
/-- venv for user too -/
theorem pr_wrong2 : ¬PreferredSchemeLaw (fun a => if a = st "user" then preferredScheme (st "prefix") else preferredScheme a) := pr_wrong (st "user") (tell [.ok (dictV [(st "prefix", st "posix_prefix"), (st "home", st "zz"), (st "user", st "nt")])]) (state [("sys.prefix", st "/v")]) (by decide +kernel)
/-- A scheme that is not there is an answer. -/
theorem pr_wrong3 : ¬PreferredSchemeLaw (fun a => calm "ValueError" (st "zz") (preferredScheme a)) := pr_wrong (st "home") (tell [.ok (dictV [(st "prefix", st "posix_prefix"), (st "home", st "zz"), (st "user", st "nt")])]) sc0 (by decide +kernel)
/-- Its error without the names -/
theorem pr_wrong4 : ¬PreferredSchemeLaw (fun a => tryX (preferredScheme a) ["ValueError"] fun _ => raise (valueX "no valid scheme")) := pr_wrong (st "home") (tell [.ok (dictV [(st "prefix", st "posix_prefix"), (st "home", st "zz"), (st "user", st "nt")])]) sc0 (by decide +kernel)
/-- A key that is not there is None. -/
theorem pr_wrong5 : ¬PreferredSchemeLaw (fun a => calm "KeyError" .none (preferredScheme a)) := pr_wrong (st "k") (tell [.ok (dictV [(st "prefix", st "posix_prefix"), (st "home", st "zz"), (st "user", st "nt")])]) sc0 (by decide +kernel)
def DefaultSchemeLaw (p : M V) : Prop := ∀ w s, DefaultSchemeAt w s (p w s)
theorem defaultSchemeLaw : DefaultSchemeLaw defaultScheme := fun _ _ => defaultScheme_iff.2 rfl
theorem ds_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (defaultScheme w s)) : ¬DefaultSchemeLaw p := fun L => law_wrong (fun _ _ _ => defaultScheme_iff) nsc w s dif (L w s)
/-- The scheme for home -/
theorem ds_wrong1 : ¬DefaultSchemeLaw (arg1 "get_preferred_scheme" "prefix" "home" defaultScheme) := ds_wrong (tell []) sc0 (by decide +kernel)
/-- No key -/
theorem ds_wrong2 : ¬DefaultSchemeLaw (withArgs "get_preferred_scheme" (fun _ => []) defaultScheme) := ds_wrong (tell []) sc0 (by decide +kernel)
/-- An error is None. -/
theorem ds_wrong3 : ¬DefaultSchemeLaw (calm "ValueError" .none defaultScheme) := ds_wrong (tell [osX "ValueError"]) sc0 (by decide +kernel)
def SchemeNamesLaw (p : M V) : Prop := ∀ w s, SchemeNamesAt w s (p w s)
theorem schemeNamesLaw : SchemeNamesLaw schemeNames := fun _ _ => schemeNames_iff.2 rfl
theorem sn_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (schemeNames w s)) : ¬SchemeNamesLaw p := fun L => law_wrong (fun _ _ _ => schemeNames_iff) nsc w s dif (L w s)
theorem names_are {s : S} {l : List (V × V)} {k r : List T} (h : (s.attrs (cs "_INSTALL_SCHEMES")).bind (pairsAt · s) = some l) (h1 : (l.mapM fun p => textOf p.1) = some k) (h2 : r.Perm k) (h3 : r.Pairwise (· ≤ ·)) : schemeNames (tell []) s = (.ok (Dt.tupleV (r.map .str)), s) := by
  obtain ⟨v, e, h⟩ := Option.bind_eq_some_iff.1 h
  exact ((schemeNames_iff (w := tell []) (s := s)).1 (by
    unfold SchemeNamesAt
    exact ⟨fun v' e' => (by rw [e] at e'; cases e'; exact ⟨fun l' e'' => (by rw [h] at e''; cases e''; exact ⟨fun k' e3 => (by rw [h1] at e3; cases e3; exact fun r' p q => by rw [ordered_iff.1 ⟨p, q⟩, ← ordered_iff.1 ⟨h2, h3⟩]), fun n => by rw [h1] at n; cases n⟩), fun n => by rw [h] at n; cases n⟩), fun n => by rw [e] at n; cases n⟩)).symm
theorem four : schemeNames (tell []) sc0 = (.ok (Dt.tupleV [st "nt", st "posix_home", st "posix_prefix", st "venv"]), sc0) := names_are (r := [cs "nt", cs "posix_home", cs "posix_prefix", cs "venv"]) rfl rfl (by decide +kernel) (by decide +kernel)
theorem none4 : schemeNames (tell []) (state [("object 0", dictV [])]) = (.ok (Dt.tupleV []), state [("object 0", dictV [])]) := names_are (r := []) rfl rfl (by decide) (by decide)
/-- The order of the dict -/
theorem sn_wrong1 : ¬SchemeNamesLaw (do let d ← glob "_INSTALL_SCHEMES"; onPairs d (fun l => return Dt.tupleV (l.map Prod.fst)) (raise badShape)) := sn_wrong (tell []) sc0 (by rw [four]; decide +kernel)
/-- A list -/
theorem sn_wrong2 : ¬SchemeNamesLaw (do let d ← glob "_INSTALL_SCHEMES"; onPairs d (fun _ => return V.list [st "nt", st "posix_home", st "posix_prefix", st "venv"]) (raise badShape)) := sn_wrong (tell []) sc0 (by rw [four]; decide +kernel)
/-- The names of the start of the module -/
theorem sn_wrong3 : ¬SchemeNamesLaw (do let d ← glob "_INSTALL_SCHEMES"; onPairs d (fun _ => return Dt.tupleV [st "nt", st "posix_home", st "posix_prefix", st "venv"]) (raise badShape)) := sn_wrong (tell []) (state [("object 0", dictV [])]) (by rw [none4]; decide +kernel)
def PathNamesLaw (p : M V) : Prop := ∀ w s, PathNamesAt w s (p w s)
theorem pathNamesLaw : PathNamesLaw pathNames := fun _ _ => pathNames_iff.2 rfl
theorem pn_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (pathNames w s)) : ¬PathNamesLaw p := fun L => law_wrong (fun _ _ _ => pathNames_iff) nsc w s dif (L w s)
/-- A list -/
theorem pn_wrong1 : ¬PathNamesLaw (do let _ ← pathNames; return V.list [st "stdlib", st "data"]) := pn_wrong (tell []) sc0 (by decide +kernel)
/-- The names of the source, whatever the module has -/
theorem pn_wrong2 : ¬PathNamesLaw (return Dt.tupleV [st "stdlib", st "data"]) := pn_wrong (tell []) (state [("_SCHEME_KEYS", Dt.tupleV [])]) (by decide +kernel)
/-- None -/
theorem pn_wrong3 : ¬PathNamesLaw (thenNone pathNames) := pn_wrong (tell []) sc0 (by decide +kernel)
def GetPathsLaw (p : O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O), ∀ w s, Usual w s → GetPathsAt a b c w s (p a b c w s)
theorem getPathsLaw : GetPathsLaw getPaths := fun _ _ _ _ _ _ => getPaths_iff.2 rfl
theorem gs_wrong {p : O → O → O → M V} (a : O) (b : O) (c : O) (w : World) (s : S) (dif : look nsc (p a b c w s) ≠ look nsc (getPaths a b c w s)) (u : Usual w s := by usual) : ¬GetPathsLaw p := fun L => law_wrong (fun _ _ _ => getPaths_iff) nsc w s dif (L a b c w s u)
/-- expand is False when it is left out. -/
theorem gs_wrong1 : ¬GetPathsLaw (fun a b c => getPaths a b (some (dflt c (.bool false)))) := gs_wrong none none none (tell []) sc0 (by decide +kernel)
/-- The scheme of Windows when it is left out -/
theorem gs_wrong2 : ¬GetPathsLaw (fun a b c => getPaths (some (dflt a (st "nt"))) b c) := gs_wrong none none none (tell []) sc0 (by decide +kernel)
/-- vars is lost. -/
theorem gs_wrong3 : ¬GetPathsLaw (fun a b c => getPaths a none c) := gs_wrong none (some (refV 2)) none (tell []) sc0 (by decide +kernel)
/-- A copy of the dict -/
theorem gs_wrong4 : ¬GetPathsLaw (fun a b c => copied (getPaths a b c)) := gs_wrong none none (some (.bool false)) (tell []) sc0 (by decide +kernel)
/-- A scheme that is not there has no paths. -/
theorem gs_wrong5 : ¬GetPathsLaw (fun a b c => calm "KeyError" (dictV []) (getPaths a b c)) := gs_wrong (some (st "zz")) none (some (.bool false)) (tell []) sc0 (by decide +kernel)
/-- vars is an empty dict when it is left out. -/
theorem gs_wrong6 : ¬GetPathsLaw (fun a b c => getPaths a (some (dflt b (dictV []))) c) := gs_wrong none none none (tell []) sc0 (by decide +kernel)
def GetPathLaw (p : V → O → O → O → M V) : Prop := ∀ (a : V) (b : O) (c : O) (d : O), ∀ w s, Usual w s → GetPathAt a b c d w s (p a b c d w s)
theorem getPathLaw : GetPathLaw getPath := fun _ _ _ _ _ _ _ => getPath_iff.2 rfl
theorem gp_wrong {p : V → O → O → O → M V} (a : V) (b : O) (c : O) (d : O) (w : World) (s : S) (dif : look nsc (p a b c d w s) ≠ look nsc (getPath a b c d w s)) (u : Usual w s := by usual) : ¬GetPathLaw p := fun L => law_wrong (fun _ _ _ => getPath_iff) nsc w s dif (L a b c d w s u)
/-- expand is False when it is left out. -/
theorem gp_wrong1 : ¬GetPathLaw (fun a b c d => getPath a b c (some (dflt d (.bool false)))) := gp_wrong (st "data") none none none (tell [.ok (dictV [(st "data", st "/d")])]) sc0 (by decide +kernel)
/-- vars is lost. -/
theorem gp_wrong2 : ¬GetPathLaw (fun a b c d => getPath a b none d) := gp_wrong (st "data") none (some (refV 2)) none (tell [.ok (dictV [(st "data", st "/d")])]) sc0 (by decide +kernel)
/-- A name that is not there is None. -/
theorem gp_wrong3 : ¬GetPathLaw (fun a b c d => calm "KeyError" .none (getPath a b c d)) := gp_wrong (st "zz") none none none (tell [.ok (dictV [(st "data", st "/d")])]) sc0 (by decide +kernel)
/-- The default scheme is asked at each call. -/
theorem gp_wrong4 : ¬GetPathLaw (fun a b c d => match b with | none => do let e ← call "get_default_scheme"; getPath a (some e) c d | some _ => getPath a b c d) := gp_wrong (st "data") none none none (tell [.ok (dictV [(st "data", st "/d")])]) sc0 (by decide +kernel)
/-- All paths -/
theorem gp_wrong5 : ¬GetPathLaw (fun a b c d => do let _ ← getPath a b c d; return dictV [(st "data", st "/d")]) := gp_wrong (st "data") none none none (tell [.ok (dictV [(st "data", st "/d")])]) sc0 (by decide +kernel)
/-- _get_preferred_schemes, get_preferred_scheme, get_default_scheme, get_scheme_names, get_path_names, get_paths, get_path -/
def SysSchemes : Prop := PreferredSchemesLaw preferredSchemes ∧ PreferredSchemeLaw preferredScheme ∧ DefaultSchemeLaw defaultScheme ∧ SchemeNamesLaw schemeNames ∧ PathNamesLaw pathNames ∧ GetPathsLaw getPaths ∧ GetPathLaw getPath
theorem sysSchemes : SysSchemes := ⟨preferredSchemesLaw, preferredSchemeLaw, defaultSchemeLaw, schemeNamesLaw, pathNamesLaw, getPathsLaw, getPathLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
