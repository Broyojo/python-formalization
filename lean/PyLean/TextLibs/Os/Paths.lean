import PyLean.TextLibs.Os.Popen

/-! Lib/os.py: _fspath, _fscodec, _check_bytes, _create_environ_mapping and reload_environ (:795-840, 854-857, 873-901, 1107-1140), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def nameOf (c : V) : M T := do text (← call "getattr" [c, st "__name__"])
def NameOf (c : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "getattr" [c, .str (cs "__name__")] s) y fun n s => IsText n s y fun n => K n s
theorem nameOf_iff {c w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : NameOf c w s y K ↔ y = Then (nameOf c w s) k := by
  unfold nameOf; simp only [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
/-- `type(v).__name__` -/
def typeNameM (v : V) : M T := if known v = true then return typeName v else do nameOf (← call "type" [v])
def TypeNameOf (v : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (known v = true → K (typeName v) s) ∧ (¬known v = true → On (w.ask "type" [v] s) y fun c s => NameOf c w s y K)
theorem typeNameOf_iff {v w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TypeNameOf v w s y K ↔ y = Then (typeNameM v w s) k := by
  unfold typeNameM; simp only [ite_run, then_ite, bind_run, ask_run, then_then, pure_run, then_ok]; exact if_iff (h _ _) (on_iff fun _ _ => nameOf_iff h)

/-! ### _fspath (:1107-1140) -/
def isStr : V → Bool | .str _ => true | _ => false
def strBytes : V := V.list [.meth (cs "str"), .meth (cs "bytes")]
/-- `isinstance(v, (str, bytes))`, and a or b -/
def ifPath (v : V) (a b : M V) : M V := if known v = true then (if isStr v = true then a else b) else do if (← call "isinstance" [v, strBytes]).truth = true then a else b
def IfPath (v : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (known v = true → (isStr v = true → A s) ∧ (¬isStr v = true → B s)) ∧ (¬known v = true → On (w.ask "isinstance" [v, V.list [.meth (cs "str"), .meth (cs "bytes")]] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → B s))
theorem ifPath_iff {v w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfPath v w s y A B ↔ y = ifPath v a b w s := by
  unfold ifPath; simp only [ite_run, bind_run, ask_run]; exact if_iff (if_iff (h1 _) (h2 _)) (on_iff fun _ _ => if_iff (h1 _) (h2 _))
def pathX (t : T) : X := typeX (cs "expected str, bytes or os.PathLike object, not " ++ t)
def callM (f v : V) : M V := if f = .none then raise (typeX (cs "'NoneType' object is not callable")) else call "call" [f, v]
/-- The two handlers -/
def fspathElse (c : V) (e : X) : M V := if e.is "AttributeError" = true then do
    if (← call "hasattr" [c, st "__fspath__"]).truth = true then raise e else do let n ← nameOf c; raise (pathX n)
  else do
    let f ← call "getattr" [c, st "__fspath__"]
    if f = .none then do let n ← nameOf c; raise (pathX n) else raise e
def fspathP (path : V) : M V := ifPath path (return path) (if known path = true then raise (pathX (typeName path)) else do
  let c ← call "type" [path]
  fun w s => Else ((do let f ← call "getattr" [c, st "__fspath__"]; callM f path : M V) w s) ["AttributeError", "TypeError"] (fun e s => fspathElse c e w s) fun r s =>
    ifPath r (return r) (do let n ← nameOf c; let t ← typeNameM r; raise (typeX (cs "expected " ++ (n ++ (cs ".__fspath__() to return str or bytes, not " ++ t))))) w s)
/-- A text and bytes are given back. The method is taken from the type and called with the object. When there is an AttributeError and the type has no such method, or a TypeError and the method is None, it is a TypeError with the name of the type; else the error goes on as it is. What is given must be a text or bytes. -/
def FspathAt (path : V) (w : World) (s : S) (y : R V) : Prop := IfPath path w s y (fun s => y = (.ok path, s)) fun s =>
  (known path = true → y = (.error (typeX (cs "expected str, bytes or os.PathLike object, not " ++ typeName path)), s)) ∧ (¬known path = true → On (w.ask "type" [path] s) y fun c s =>
    let No (s : S) : Prop := NameOf c w s y fun n s => y = (.error (typeX (cs "expected str, bytes or os.PathLike object, not " ++ n)), s)
    Tried (fun x => On (w.ask "getattr" [c, .str (cs "__fspath__")] s) x fun f s => (f = .none → x = (.error (typeX (cs "'NoneType' object is not callable")), s)) ∧ (¬f = .none → x = w.ask "call" [f, path] s)) ["AttributeError", "TypeError"] y
      (fun e s => (e.is "AttributeError" = true → On (w.ask "hasattr" [c, .str (cs "__fspath__")] s) y fun h s => (h.truth = true → y = (.error e, s)) ∧ (¬h.truth = true → No s)) ∧
        (¬e.is "AttributeError" = true → On (w.ask "getattr" [c, .str (cs "__fspath__")] s) y fun f s => (f = .none → No s) ∧ (¬f = .none → y = (.error e, s))))
      fun r s => IfPath r w s y (fun s => y = (.ok r, s)) fun s => NameOf c w s y fun n s => TypeNameOf r w s y fun t s => y = (.error (typeX (cs "expected " ++ (n ++ (cs ".__fspath__() to return str or bytes, not " ++ t)))), s))
theorem fspath_iff {p w s y} : FspathAt p w s y ↔ y = fspathP p w s := by
  have no : ∀ c s, (NameOf c w s y fun n s => y = (.error (typeX (cs "expected str, bytes or os.PathLike object, not " ++ n)), s)) ↔ y = Then (nameOf c w s) fun n s => (.error (pathX n), s) := fun c s => nameOf_iff fun _ _ => Iff.rfl
  unfold FspathAt fspathP
  refine ifPath_iff (fun _ => Iff.rfl) fun s => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  simp only [bind_run, ask_run]
  refine on_iff fun c s => tried_iff (fun x => on_iff fun f s => ?_) (fun e s => ?_) fun r s => ifPath_iff (fun _ => Iff.rfl) fun s => ?_
  · unfold callM; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  · unfold fspathElse; simp only [ite_run, bind_run, ask_run]
    exact if_iff (on_iff fun _ _ => if_iff Iff.rfl (no _ _)) (on_iff fun _ _ => if_iff (no _ _) Iff.rfl)
  · simp only [bind_run]; exact nameOf_iff fun _ _ => typeNameOf_iff fun _ _ => Iff.rfl

/-! ### _check_bytes, _fscodec (:854-857, 873-901) -/
/-- `isinstance(v, bytes)`: no value that is known is bytes. -/
def ifBytes (v : V) (a b : M V) : M V := if known v = true then b else do if (← call "isinstance" [v, .meth (cs "bytes")]).truth = true then a else b
def IfBytes (v : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (known v = true → B s) ∧ (¬known v = true → On (w.ask "isinstance" [v, .meth (cs "bytes")] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → B s))
theorem ifBytes_iff {v w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfBytes v w s y A B ↔ y = ifBytes v a b w s := by
  unfold ifBytes; simp only [ite_run, bind_run, ask_run]; exact if_iff (h2 _) (on_iff fun _ _ => if_iff (h1 _) (h2 _))
def notA (kind : String) (v : V) : M V := do let t ← typeNameM v; raise (typeX (cs kind ++ (cs " expected, not " ++ t)))
def NotA (kind : String) (v : V) (w : World) (s : S) (y : R V) : Prop := TypeNameOf v w s y fun t s => y = (.error (typeX (cs kind ++ (cs " expected, not " ++ t))), s)
theorem notA_iff {k v w s y} : NotA k v w s y ↔ y = notA k v w s := by unfold notA; rw [bind_run]; exact typeNameOf_iff fun _ _ => Iff.rfl
def checkBytes (v : V) : M V := ifBytes v (return v) (notA "bytes" v)
def CheckBytesAt (v : V) (w : World) (s : S) (y : R V) : Prop := IfBytes v w s y (fun s => y = (.ok v, s)) fun s => NotA "bytes" v w s y
theorem checkBytes_iff {v w s y} : CheckBytesAt v w s y ↔ y = checkBytes v w s := ifBytes_iff (fun _ => Iff.rfl) fun _ => notA_iff
def fsencodeWith (enc err x : V) : M V := do let f ← call "fspath" [x]; if isStr f = true then call "encode" [f, enc, err] else return f
def fsdecodeWith (enc err x : V) : M V := do let f ← call "fspath" [x]; ifBytes f (call "decode" [f, enc, err]) (return f)
/-- The result is the pair of the functions fsencode and fsdecode. -/
def fscodec : M ((V → M V) × (V → M V)) := do let enc ← call "sys.getfilesystemencoding"; let err ← call "sys.getfilesystemencodeerrors"; return (fsencodeWith enc err, fsdecodeWith enc err)
def FsencodeAt (enc err x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "fspath" [x] s) y fun f s => (isStr f = true → y = w.ask "encode" [f, enc, err] s) ∧ (¬isStr f = true → y = (.ok f, s))
def FsdecodeAt (enc err x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "fspath" [x] s) y fun f s => IfBytes f w s y (fun s => y = w.ask "decode" [f, enc, err] s) fun s => y = (.ok f, s)
theorem fsencode_iff {a b x w s y} : FsencodeAt a b x w s y ↔ y = fsencodeWith a b x w s := by unfold fsencodeWith; simp only [bind_run, ask_run, ite_run]; exact on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
theorem fsdecode_iff {a b x w s y} : FsdecodeAt a b x w s y ↔ y = fsdecodeWith a b x w s := by unfold fsdecodeWith; simp only [bind_run, ask_run]; exact on_iff fun _ _ => ifBytes_iff (fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### _create_environ_mapping, reload_environ (:795-840) -/
def pairsOf (key : V → M V) : List V → Names → M V
  | [], acc => return dictV acc
  | x :: l, acc => do
    let (k, v) ← pair x
    let k ← text (← key k)
    pairsOf key l (upd acc k v)
/-- acc has what was put in before; a key that comes again keeps its place and gets the new value. -/
def PairsOf (Key : V → S → R V → Prop) (y : R V) : List V → Names → S → Prop
  | [], acc, s => y = (.ok (dictV acc), s)
  | x :: l, acc, s => IsPair x s y fun k v => Step (Key k s) y fun k s => IsText k s y fun k => ∀ now, ((k ∈ acc.map (·.1) → now = acc.map fun x => if x.1 = k then (k, v) else x) ∧ (k ∉ acc.map (·.1) → now = acc ++ [(k, v)])) → PairsOf Key y l now s
theorem pairsOf_iff {Key : V → S → R V → Prop} {key : V → M V} {w y} (h : ∀ k s x, Key k s x ↔ x = key k w s) : ∀ l acc s, PairsOf Key y l acc s ↔ y = pairsOf key l acc w s
  | [], _, _ => Iff.rfl
  | x :: l, acc, s => by
    unfold PairsOf pairsOf; simp only [bind_run]
    refine isPair_iff (k := fun p s => Then (key p.1 w s) fun k s => Then (text k w s) fun k s => pairsOf key l (upd acc k p.2) w s) fun k v => step_iff (fun x => h _ _ _) fun k s => isText_iff fun k => ?_
    refine Iff.trans ?_ (pairsOf_iff h l (upd acc k v) s)
    unfold upd
    by_cases c : k ∈ acc.map (·.1)
    · rw [if_pos c]; exact ⟨fun q => q _ ⟨fun _ => rfl, fun n => absurd c n⟩, fun q _ n => by rw [n.1 c]; exact q⟩
    · rw [if_neg c]; exact ⟨fun q => q _ ⟨fun n => absurd n c, fun _ => rfl⟩, fun q _ n => by rw [n.2 c]; exact q⟩
def checkStr (v : V) : M V := if isStr v = true then return v else notA "str" v
def CheckStr (v : V) (w : World) (s : S) (y : R V) : Prop := (isStr v = true → y = (.ok v, s)) ∧ (¬isStr v = true → NotA "str" v w s y)
theorem checkStr_iff {v w s y} : CheckStr v w s y ↔ y = checkStr v w s := by unfold checkStr; rw [ite_run]; exact if_iff Iff.rfl notA_iff
/-- `encode(key).upper()` -/
def upperKey (k : V) : M V := do call "upper" [← checkStr k]
def UpperKey (k : V) (w : World) (s : S) (y : R V) : Prop := Step (CheckStr k w s) y fun k s => y = w.ask "upper" [k] s
theorem upperKey_iff {v w s y} : UpperKey v w s y ↔ y = upperKey v w s := by unfold upperKey; simp only [bind_run, ask_run]; exact step_iff (fun _ => checkStr_iff) fun _ _ => Iff.rfl
def encodeStr (enc v : V) : M V := if isStr v = true then call "encode" [v, enc, st "surrogateescape"] else notA "str" v
def EncodeStr (enc v : V) (w : World) (s : S) (y : R V) : Prop := (isStr v = true → y = w.ask "encode" [v, enc, .str (cs "surrogateescape")] s) ∧ (¬isStr v = true → NotA "str" v w s y)
theorem encodeStr_iff {e v w s y} : EncodeStr e v w s y ↔ y = encodeStr e v w s := by unfold encodeStr; rw [ite_run]; exact if_iff Iff.rfl notA_iff
/-- What _Environ gets -/
structure Env5 where
  data : V
  encodekey : V → M V
  decodekey : V → M V
  encodevalue : V → M V
  decodevalue : V → M V
def createMapping : M Env5 := do
  if (← nameM "name") = st "nt" then do
    let l ← listM (← call "items" [← nameM "environ"])
    let d ← pairsOf upperKey l []
    let s := fun v => call "str" [v]
    return ⟨d, upperKey, s, checkStr, s⟩
  else do
    let enc ← call "sys.getfilesystemencoding"
    let d := fun v => call "decode" [v, enc, st "surrogateescape"]
    return ⟨← nameM "environ", encodeStr enc, d, encodeStr enc, d⟩
def reloadEnviron : M V := do
  let data ← call "_create_environ"
  let data ← (do
    if (← nameM "name") = st "nt" then do
      let f ← call "getattr" [← nameM "environ", st "encodekey"]
      pairsOf (fun k => call "call" [f, k]) (← listM (← call "items" [data])) []
    else pure data : M V)
  let d ← call "getattr" [← nameM "environ", st "_data"]
  let _ ← call "clear" [d]
  let _ ← call "update" [d, data]
  return .none
/-- The table that the module has is emptied and filled again, and stays the same object. On Windows the names go through encodekey of the environment first. -/
def ReloadAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "_create_environ" [] s) y fun data s => Step (fun x => OfName s "name" x fun n =>
    (n = .str (cs "nt") → OfName s "environ" x fun e => On (w.ask "getattr" [e, .str (cs "encodekey")] s) x fun f s => On (w.ask "items" [data] s) x fun l s => IsList l s x fun l => PairsOf (fun k s z => z = w.ask "call" [f, k] s) x l [] s) ∧ (¬n = .str (cs "nt") → x = (.ok data, s))) y fun data s =>
  OfName s "environ" y fun e => On (w.ask "getattr" [e, .str (cs "_data")] s) y fun d s => On (w.ask "clear" [d] s) y fun _ s => On (w.ask "update" [d, data] s) y fun _ s => y = (.ok .none, s)
theorem reload_iff {w s y} : ReloadAt w s y ↔ y = reloadEnviron w s := by
  unfold reloadEnviron; simp only [bind_run, ask_run]
  refine on_iff fun data s => step_iff (fun x => ?_) fun _ _ => ofName_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
  simp only [ite_run, bind_run, ask_run]
  exact ofName_iff fun n => if_iff (ofName_iff fun _ => on_iff fun f _ => on_iff fun _ _ => isList_iff fun _ => pairsOf_iff (key := fun k => call "call" [f, k]) (fun _ _ _ => Iff.rfl) _ _ _) Iff.rfl

/-! ### The laws for any function -/
def FspathLaw (p : V → M V) : Prop := ∀ x w s, FspathAt x w s (p x w s)
def CheckBytesLaw (p : V → M V) : Prop := ∀ x w s, CheckBytesAt x w s (p x w s)
def FscodecLaw (p : M ((V → M V) × (V → M V))) : Prop := ∀ w s, On (w.ask "sys.getfilesystemencoding" [] s) (p w s) fun enc s1 => On (w.ask "sys.getfilesystemencodeerrors" [] s1) (p w s) fun err s2 =>
  ∃ f g, p w s = (.ok (f, g), s2) ∧ (∀ x w s, FsencodeAt enc err x w s (f x w s)) ∧ ∀ x w s, FsdecodeAt enc err x w s (g x w s)
/-- On Windows the names are texts in capitals, in a new dict, and values stay texts; else names and values are encoded and decoded with surrogateescape, and the table is the one that was there. -/
def CreateMappingLaw (p : M Env5) : Prop := ∀ w s, OfName s "name" (p w s) fun n =>
  (n = .str (cs "nt") → OfName s "environ" (p w s) fun e => On (w.ask "items" [e] s) (p w s) fun l s1 => IsList l s1 (p w s) fun l => ∀ r, PairsOf (fun k s z => UpperKey k w s z) r l [] s1 → On r (p w s) fun d s2 => ∃ m, p w s = (.ok m, s2) ∧ m.data = d ∧
    ∀ v w s, UpperKey v w s (m.encodekey v w s) ∧ m.decodekey v w s = w.ask "str" [v] s ∧ CheckStr v w s (m.encodevalue v w s) ∧ m.decodevalue v w s = w.ask "str" [v] s) ∧
  (¬n = .str (cs "nt") → On (w.ask "sys.getfilesystemencoding" [] s) (p w s) fun enc s1 => OfName s1 "environ" (p w s) fun e => ∃ m, p w s = (.ok m, s1) ∧ m.data = e ∧
    ∀ v w s, EncodeStr enc v w s (m.encodekey v w s) ∧ m.decodekey v w s = w.ask "decode" [v, enc, .str (cs "surrogateescape")] s ∧ EncodeStr enc v w s (m.encodevalue v w s) ∧ m.decodevalue v w s = w.ask "decode" [v, enc, .str (cs "surrogateescape")] s)
def ReloadLaw (p : M V) : Prop := ∀ w s, ReloadAt w s (p w s)
theorem on_self {α β : Type} {r : R α} {k : α → S → R β} {K : α → S → Prop} (h : ∀ a s, r = (.ok a, s) → K a s) : On r (Then r k) K := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun _ _ q => (by cases q; rfl), fun _ _ q => by cases q⟩
  · exact ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact h a s rfl⟩
theorem ofName_self {β : Type} {s : S} {n : String} {w} {k : V → S → R β} {K : V → Prop} (h : ∀ v, s.attrs (cs ("os." ++ n)) = some v → K v) : OfName s n (Then (nameM n w s) k) K := by
  unfold OfName nameM
  cases e : s.attrs (cs ("os." ++ n)) with
  | none => exact ⟨fun _ => rfl, fun _ q => by cases q⟩
  | some a => exact ⟨fun q => (by cases q), fun v q => by cases q; exact h a e⟩
theorem nameM_some {s : S} {n : String} {w : World} {v} (h : s.attrs (cs ("os." ++ n)) = some v) : nameM n w s = (.ok v, s) := by unfold nameM; rw [h]
theorem fscodec_here : FscodecLaw fscodec := fun w s => by
  unfold fscodec; simp only [bind_run, ask_run]
  refine on_self fun enc s1 h1 => ?_
  rw [h1, then_ok]
  refine on_self fun err s2 h2 => ?_
  rw [h2]; exact ⟨_, _, rfl, fun _ _ _ => fsencode_iff.2 rfl, fun _ _ _ => fsdecode_iff.2 rfl⟩
theorem createMapping_here : CreateMappingLaw createMapping := fun w s => by
  unfold createMapping; simp only [bind_run, ask_run, ite_run]
  refine ofName_self fun n h => ?_
  rw [nameM_some h, then_ok]
  refine ⟨fun (c : n = st "nt") => ?_, fun (c : ¬n = st "nt") => ?_⟩
  · rw [if_pos c]
    refine ofName_self fun e he => ?_
    rw [nameM_some he, then_ok]
    refine on_self fun l s1 h1 => ?_
    rw [h1, then_ok]
    refine ⟨fun l' hl r hr => ?_, fun hl => by unfold listM; rw [hl]; rfl⟩
    have : r = pairsOf upperKey l' [] w s1 := (pairsOf_iff (Key := fun k s z => UpperKey k w s z) (key := upperKey) (fun _ _ _ => upperKey_iff) _ _ _).1 hr
    subst this
    have hm : listM l w s1 = (.ok l', s1) := by unfold listM; rw [hl]; rfl
    rw [hm, then_ok]
    refine on_self fun d s2 h2 => ?_
    rw [h2]; exact ⟨_, rfl, rfl, fun _ _ _ => ⟨upperKey_iff.2 rfl, rfl, checkStr_iff.2 rfl, rfl⟩⟩
  · rw [if_neg c]
    refine on_self fun enc s1 h1 => ?_
    rw [h1, then_ok]
    refine ofName_self fun e he => ?_
    rw [nameM_some he]; exact ⟨_, rfl, rfl, fun _ _ _ => ⟨encodeStr_iff.2 rfl, rfl, encodeStr_iff.2 rfl, rfl⟩⟩
def PathsHere : Prop := FspathLaw fspathP ∧ CheckBytesLaw checkBytes ∧ FscodecLaw fscodec ∧ CreateMappingLaw createMapping ∧ ReloadLaw reloadEnviron
theorem pathsHere : PathsHere := ⟨fun _ _ _ => fspath_iff.2 rfl, fun _ _ _ => checkBytes_iff.2 rfl, fscodec_here, createMapping_here, fun _ _ => reload_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
