import PyLean.TextLibs.Hs.Files
import PyLean.CoreLibs.InspectMod.Members

/-! Lib/http/server.py: SimpleHTTPRequestHandler.send_head and list_directory (:781-930), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `self.send_error(HTTPStatus.NOT_FOUND, msg); return None` -/
def notFound (o : V) (msg : String) : M V := do let _ ← meth o "send_error" [cls "HTTPStatus.NOT_FOUND", st msg]; return .none
def NotFound (o : V) (msg : String) (w : World) (s : S) (y : R V) : Prop := Meth o "send_error" [.meth (cs "HTTPStatus.NOT_FOUND"), .str (cs msg)] w s y fun _ s => y = (.ok .none, s)
theorem notFound_iff {o m w s y} : NotFound o m w s y ↔ y = notFound o m w s := by unfold NotFound notFound; sl

/-! ### list_directory (:870-930) -/
/-- `list.sort(key=lambda a: a.lower())` -/
def sortLow (l : List T) : List T := (CoreLibs.InspectMod.byName (l.map fun t => (lowerT' t, t))).map (·.2)
/-- r has the texts of l by their text in small letters, and those with the same one in the order of l. -/
def SortLow (l r : List T) : Prop := r.Pairwise (fun a b => lowerT' a ≤ lowerT' b) ∧ ∀ n, r.filter (fun t => decide (lowerT' t = n)) = l.filter fun t => decide (lowerT' t = n)
theorem sortLow_iff {l r : List T} : SortLow l r ↔ r = sortLow l := by
  have pairs : ∀ l : List T, ((l.map fun t => (lowerT' t, t)).map (·.2)) = l := fun l => by rw [List.map_map]; exact List.map_id' l
  have st : SortLow l r ↔ CoreLibs.InspectMod.Stable (l.map fun t => (lowerT' t, t)) (r.map fun t => (lowerT' t, t)) := by
    unfold SortLow CoreLibs.InspectMod.Stable
    refine and_congr (by rw [List.pairwise_map]) (forall_congr' fun n => ?_)
    rw [List.filter_map, List.filter_map]
    exact ⟨fun h => congrArg (List.map fun t => (lowerT' t, t)) h, fun h => by have := congrArg (List.map (·.2)) h; rw [pairs, pairs] at this; exact this⟩
  rw [st, CoreLibs.InspectMod.stable_iff]; unfold sortLow
  constructor
  · intro h; rw [← h, pairs]
  · intro h
    have key : ∀ p ∈ CoreLibs.InspectMod.byName (l.map fun t => (lowerT' t, t)), p.1 = lowerT' p.2 := fun p hp => by
      have := (CoreLibs.InspectMod.byName_stable (l.map fun t => (lowerT' t, t))).2 p.1
      have m : p ∈ (CoreLibs.InspectMod.byName (l.map fun t => (lowerT' t, t))).filter fun x => decide (x.1 = p.1) := List.mem_filter.2 ⟨hp, by simp⟩
      rw [this] at m; obtain ⟨t, _, e⟩ := List.mem_map.1 (List.mem_filter.1 m).1; rw [← e]
    rw [h, List.map_map]; exact (List.map_congr_left fun p hp => by show (lowerT' p.2, p.2) = p; rw [← key p hp]).trans (List.map_id' _)
/-- One line of the listing: a directory has a '/' behind its name and in its link, a symbolic link an '@' behind its name; `'…' % (a, b)` is compiled to an f-string, so str() of the first comes before the second is evaluated; a link to a directory has '@' and links with '/'. -/
def entry (path : V) (name : T) : M T := do
  let f ← call "os.path.join" [path, .str name]
  let d ← isA "os.path.isdir" [f]
  let l ← isA "os.path.islink" [f]
  let q ← call "urllib.parse.quote" [.str (if d = true then name ++ [47] else name)] [(cs "errors", st "surrogatepass")]
  let q ← strM q
  let n ← call "html.escape" [.str (if l = true then name ++ [64] else if d = true then name ++ [47] else name)] [(cs "quote", .bool false)]
  let n ← strM n
  return cs "<li><a href=\"" ++ (q ++ (cs "\">" ++ (n ++ cs "</a></li>")))
def Entry {β : Type} (path : V) (name : T) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "os.path.join" [path, .str name] s) y fun f s => IsA "os.path.isdir" [f] w s y fun d s => IsA "os.path.islink" [f] w s y fun l s =>
  ∀ link shown, ((d = true → link = name ++ cs "/") ∧ (¬d = true → link = name)) → ((l = true → shown = name ++ cs "@") ∧ (¬l = true → shown = link)) →
  On (w.ask "urllib.parse.quote" [.str link] s [(cs "errors", .str (cs "surrogatepass"))]) y fun q s => Str q w s y fun q s => On (w.ask "html.escape" [.str shown] s [(cs "quote", .bool false)]) y fun n s =>
  Str n w s y fun n s => K (cs "<li><a href=\"" ++ q ++ cs "\">" ++ n ++ cs "</a></li>") s
theorem entry_iff {β : Type} {p n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Entry p n w s y K ↔ y = Then (entry p n w s) k := by
  unfold Entry entry; simp only [bind_run, then_then]
  refine on_iff fun _ _ => isA_iff fun d _ => isA_iff fun l _ => ?_
  have e : ∀ (P : T → T → Prop), (∀ link shown, ((d = true → link = n ++ cs "/") ∧ (¬d = true → link = n)) → ((l = true → shown = n ++ cs "@") ∧ (¬l = true → shown = link)) → P link shown) ↔
      P (if d = true then n ++ [47] else n) (if l = true then n ++ [64] else if d = true then n ++ [47] else n) := fun P => by
    cases d <;> cases l <;> exact ⟨fun h => h _ _ (by simp [cs]) (by simp [cs]), fun h a b x z => by simp [cs] at x z; subst x; subst z; exact h⟩
  rw [e]
  refine on_iff fun _ _ => str_iff fun q _ => on_iff fun _ _ => str_iff fun n _ => ?_
  rw [show cs "<li><a href=\"" ++ q ++ cs "\">" ++ n ++ cs "</a></li>" = cs "<li><a href=\"" ++ (q ++ (cs "\">" ++ (n ++ cs "</a></li>"))) by simp only [List.append_assoc]]; exact h _ _
def entries (path : V) : List T → M (List T) | [] => return [] | n :: l => do let t ← entry path n; let r ← entries path l; return t :: r
def Entries {β : Type} (path : V) (w : World) (y : R β) : List T → S → (List T → S → Prop) → Prop | [], s, K => K [] s | n :: l, s, K => Entry path n w s y fun t s => Entries path w y l s fun r s => K (t :: r) s
theorem entries_iff {β : Type} {p w} {y : R β} : ∀ {l s K} {k : List T → S → R β}, (∀ v s, K v s ↔ y = k v s) → (Entries p w y l s K ↔ y = Then (entries p l w s) k)
  | [], _, _, _, h => h _ _
  | _ :: _, _, _, _, h => by unfold Entries entries; simp only [bind_run, then_then]; exact entry_iff fun _ _ => entries_iff fun _ _ => h _ _
def topOf (enc title : T) : List T := [cs "<!DOCTYPE HTML>", cs "<html lang=\"en\">", cs "<head>", cs "<meta charset=\"" ++ (enc ++ cs "\">"), cs "<style type=\"text/css\">\n:root {\ncolor-scheme: light dark;\n}\n</style>",
  cs "<title>" ++ (title ++ cs "</title>\n</head>"), cs "<body>\n<h1>" ++ (title ++ cs "</h1>"), cs "<hr>\n<ul>"]
/-- `'\n'.join(l)` -/
def linesOf : List T → T | [] => [] | [a] => a | a :: l => a ++ 10 :: linesOf l
/-- `t.encode('utf-8', 'surrogateescape')`: U+DC80 to U+DCFF are the bytes 0x80 to 0xff; another surrogate is an error. -/
def escaped (c : Nat) : Bool := decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)
def escByte (c : Nat) : T := if escaped c = true then [c - 0xdc00] else UnicodeObj.utf8EncodeChar c
def utf8S (t : T) : Except X T := encodeBy "utf-8" "surrogates not allowed" (fun c => noSur c || escaped c) (·.flatMap escByte) t
/-- The first surrogate that is not escaped, with the surrogates of any kind behind it -/
def surX (t : T) : X := let r := t.dropWhile (fun c => noSur c || escaped c); codeX "utf-8" "surrogates not allowed" (r.headD 0) (t.length - r.length) (r.takeWhile fun c => !noSur c).length
def encodeS (enc : V) (t : T) : M T := if enc = st "utf-8" then (if t.all (fun c => noSur c || escaped c) = true then return t.flatMap escByte else raise (surX t)) else raise badShape
def EncodeS {β : Type} (enc : V) (t : T) (s : S) (y : R β) (K : T → Prop) : Prop := (enc = .str (cs "utf-8") → ((∀ c ∈ t, noSur c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → K (t.flatMap fun c => if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00] else UnicodeObj.utf8EncodeChar c)) ∧
  (∀ a c b r, t = a ++ c :: (b ++ r) → (∀ c ∈ a, noSur c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → ¬(noSur c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff)) → (∀ c ∈ b, noSur c = false) → (∀ c, r.head? = some c → noSur c = true) →
    y = (.error (codeX "utf-8" "surrogates not allowed" c a.length (1 + b.length)), s))) ∧ (¬enc = .str (cs "utf-8") → y = (.error badShape, s))
theorem okC {c : Nat} : (noSur c || escaped c) = true ↔ noSur c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff) := by unfold escaped; simp
theorem encodeS_iff {β : Type} {e t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : EncodeS e t s y K ↔ y = Then (encodeS e t w s) k := by
  unfold EncodeS encodeS; rw [ite_run, then_ite]
  refine if_iff ?_ Iff.rfl
  rw [ite_run, then_ite]
  have fl : (t.flatMap fun c => if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00] else UnicodeObj.utf8EncodeChar c) = t.flatMap escByte := by
    congr 1; funext c; unfold escByte escaped; by_cases q : 0xdc80 ≤ c ∧ c ≤ 0xdcff <;> simp [q]
  by_cases g : t.all (fun c => noSur c || escaped c) = true
  · have g' : ∀ c ∈ t, noSur c = true ∨ (0xdc80 ≤ c ∧ c ≤ 0xdcff) := fun c hc => okC.1 (List.all_eq_true.1 g c hc)
    rw [if_pos g, fl]; exact ⟨fun l => (h _).1 (l.1 g'), fun l => ⟨fun _ => (h _).2 l, fun a c b r e _ n => absurd (g' c (by rw [e]; simp)) n⟩⟩
  · rw [if_neg g]
    obtain ⟨a, u, e, ha, hu⟩ := split_has (fun c => noSur c || escaped c) t
    cases u with
    | nil => exact absurd (List.all_eq_true.2 fun c hc => ha c (by rw [e] at hc; simpa using hc)) g
    | cons c u =>
      have hc : (noSur c || escaped c) = false := hu c rfl
      obtain ⟨b, r, e2, hb, hr⟩ := split_has (fun c => !noSur c) u
      have nc : noSur c = false := by cases q : noSur c with | false => rfl | true => rw [q] at hc; cases hc
      have key : ∀ a c b r, t = a ++ c :: (b ++ r) → (∀ c ∈ a, (noSur c || escaped c) = true) → (noSur c || escaped c) = false → noSur c = false → (∀ c ∈ b, (!noSur c) = true) → (∀ c, r.head? = some c → (!noSur c) = false) →
          surX t = codeX "utf-8" "surrogates not allowed" c a.length (1 + b.length) := fun a c b r e ha hc nc hb hr => by
        unfold surX; rw [e, (split_at _ ha fun x hx => by cases hx; exact hc).2]
        have := (split_at (fun c => !noSur c) (a := c :: b) (b := r) (fun x hx => (List.mem_cons.1 hx).elim (fun e => by rw [e, nc]; rfl) (hb x)) hr).1
        rw [List.cons_append] at this
        dsimp only; rw [this]; simp [Nat.add_comm]
      constructor
      · intro l; rw [e2] at e
        rw [l.2 a c b r e (fun x hx => okC.1 (ha x hx)) (fun q => by rw [okC.2 q] at hc; cases hc) (fun x hx => by have := hb x hx; simpa using this) (fun x hx => by have := hr x hx; simpa using this), ← key a c b r e ha hc nc hb hr]; rfl
      · intro l; refine ⟨fun n => absurd (List.all_eq_true.2 fun c hc => okC.2 (n c hc)) g, fun a c b r e ha hc hb hr => ?_⟩
        have nc : noSur c = false := by cases q : noSur c with | false => rfl | true => exact absurd (.inl q) hc
        rw [l, key a c b r e (fun x hx => okC.2 (ha x hx)) (by cases q : (noSur c || escaped c) with | false => rfl | true => exact absurd (okC.1 q) hc) nc (fun x hx => by rw [hb x hx]; rfl) (fun x hx => by rw [hr x hx]; rfl)]; rfl
/-- The answer with its headers, for a listing in the bytes b -/
def sendList (o enc : V) (b : T) : M V := do
  let f ← call "io.BytesIO"
  let _ ← meth f "write" [bytesV b]; let _ ← meth f "seek" [.int 0]
  let _ ← meth o "send_response" [cls "HTTPStatus.OK"]
  let h ← readP o "send_header"; let e ← strM enc; let _ ← callV h [st "Content-type", .str (cs "text/html; charset=" ++ e)]
  let _ ← meth o "send_header" [st "Content-Length", .str (Bd.num b.length)]
  let _ ← meth o "_send_extra_response_headers"; let _ ← meth o "end_headers"
  return f
def SendList (o enc : V) (b : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "io.BytesIO" [] s) y fun f s => Meth f "write" [bytesV b] w s y fun _ s => Meth f "seek" [.int 0] w s y fun _ s =>
  Meth o "send_response" [.meth (cs "HTTPStatus.OK")] w s y fun _ s => ReadP o "send_header" w s y fun h s => Str enc w s y fun e s => Called h [.str (cs "Content-type"), .str (cs "text/html; charset=" ++ e)] [] w s y fun _ s =>
  Meth o "send_header" [.str (cs "Content-Length"), .str (Bd.num b.length)] w s y fun _ s => Meth o "_send_extra_response_headers" [] w s y fun _ s => Meth o "end_headers" [] w s y fun _ s => y = (.ok f, s)
theorem sendList_iff {o e b w s y} : SendList o e b w s y ↔ y = sendList o e b w s := by unfold SendList sendList; sl
def listing (o path : V) (names : List T) : M V := do
  let d ← plainPath (← readP o "path")
  let d ← call "html.escape" [d] [(cs "quote", .bool false)]
  let enc ← call "sys.getfilesystemencoding"
  let d ← fmtM d; let e ← fmtM enc
  let l ← entries path (sortLow names)
  let b ← encodeS enc (linesOf (topOf e (cs "Directory listing for " ++ d) ++ (l ++ [cs "</ul>\n<hr>\n</body>\n</html>\n"])))
  sendList o enc b
def Listing (o path : V) (names : List T) (w : World) (s : S) (y : R V) : Prop := ReadP o "path" w s y fun p s => PlainPath p w s y fun d s => On (w.ask "html.escape" [d] s [(cs "quote", .bool false)]) y fun d s =>
  On (w.ask "sys.getfilesystemencoding" [] s) y fun enc s => Fmt d w s y fun d s => Fmt enc w s y fun e s => ∀ l, SortLow names l → Entries path w y l s fun l s =>
  EncodeS enc (linesOf ([cs "<!DOCTYPE HTML>", cs "<html lang=\"en\">", cs "<head>", cs "<meta charset=\"" ++ (e ++ cs "\">"), cs "<style type=\"text/css\">\n:root {\ncolor-scheme: light dark;\n}\n</style>",
    cs "<title>" ++ ((cs "Directory listing for " ++ d) ++ cs "</title>\n</head>"), cs "<body>\n<h1>" ++ ((cs "Directory listing for " ++ d) ++ cs "</h1>"), cs "<hr>\n<ul>"] ++ (l ++ [cs "</ul>\n<hr>\n</body>\n</html>\n"]))) s y fun b => SendList o enc b w s y
theorem listing_iff {o p l w s y} : Listing o p l w s y ↔ y = listing o p l w s := by
  unfold Listing listing; simp only [bind_run]
  refine readP_iff fun _ _ => plainPath_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => ?_
  rw [one_iff fun _ => sortLow_iff]
  exact entries_iff fun _ _ => encodeS_iff fun _ => sendList_iff
def listDirectory (a : V × V) : M V := do
  match ← tryE (call "os.listdir" [a.2]) ["OSError"] with
  | .inl _ => notFound a.1 "No permission to list directory"
  | .inr l => do let l ← listU l; listing a.1 a.2 (← namesT l)
def ListDirectoryAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "os.listdir" [a.2] s) ["OSError"] y (fun _ s => NotFound a.1 "No permission to list directory" w s y) fun l s => IsList l s y fun l => NamesT l s y fun l => Listing a.1 a.2 l w s y
theorem listDirectory_iff {a w s y} : ListDirectoryAt a w s y ↔ y = listDirectory a w s := by
  unfold ListDirectoryAt listDirectory; simp only [bind_run, tryE_run]
  exact or_iff (fun _ _ => notFound_iff) fun _ _ => list_iff fun _ => namesT_iff fun _ => listing_iff

/-! ### send_head (:781-868) -/
/-- A directory without a '/' at the end of the path is asked for again with one. -/
def redirect (o parts : V) : M V := do
  let _ ← meth o "send_response" [cls "HTTPStatus.MOVED_PERMANENTLY"]
  let a ← itemGet parts (.int 0); let b ← itemGet parts (.int 1); let c ← plusM (← itemGet parts (.int 2)) (st "/"); let d ← itemGet parts (.int 3); let e ← itemGet parts (.int 4)
  let u ← call "urllib.parse.urlunsplit" [V.list [a, b, c, d, e]]
  let _ ← meth o "send_header" [st "Location", u]; let _ ← meth o "send_header" [st "Content-Length", st "0"]; let _ ← meth o "end_headers"
  return .none
def Redirect (o parts : V) (w : World) (s : S) (y : R V) : Prop := Meth o "send_response" [.meth (cs "HTTPStatus.MOVED_PERMANENTLY")] w s y fun _ s => ItemGet parts (.int 0) w s y fun a s => ItemGet parts (.int 1) w s y fun b s =>
  ItemGet parts (.int 2) w s y fun c s => Plus c (.str (cs "/")) w s y fun c s => ItemGet parts (.int 3) w s y fun d s => ItemGet parts (.int 4) w s y fun e s => On (w.ask "urllib.parse.urlunsplit" [V.list [a, b, c, d, e]] s) y fun u s =>
  Meth o "send_header" [.str (cs "Location"), u] w s y fun _ s => Meth o "send_header" [.str (cs "Content-Length"), .str (cs "0")] w s y fun _ s => Meth o "end_headers" [] w s y fun _ s => y = (.ok .none, s)
theorem redirect_iff {o p w s y} : Redirect o p w s y ↔ y = redirect o p w s := by
  unfold Redirect redirect; sl0
  refine meth_iff fun _ _ => itemGet_iff fun _ _ => itemGet_iff fun _ _ => itemGet_iff fun _ _ => plus_iff fun _ _ => itemGet_iff fun _ _ => itemGet_iff fun _ _ => ?_
  sl
/-- The first of the index pages that is a file, by its path -/
def indexOf (path : V) : List V → M (Option V) | [] => return none | i :: l => do let p ← call "os.path.join" [path, i]; if (← isA "os.path.isfile" [p]) = true then return some p else indexOf path l
def IndexOf {β : Type} (path : V) (w : World) (y : R β) (Found : V → S → Prop) (No : S → Prop) : List V → S → Prop
  | [], s => No s
  | i :: l, s => On (w.ask "os.path.join" [path, i] s) y fun p s => IsA "os.path.isfile" [p] w s y fun b s => (b = true → Found p s) ∧ (¬b = true → IndexOf path w y Found No l s)
theorem indexOf_iff {β : Type} {p w} {y : R β} {F N} {k : Option V → S → R β} (h1 : ∀ v s, F v s ↔ y = k (some v) s) (h2 : ∀ s, N s ↔ y = k none s) : ∀ {l s}, IndexOf p w y F N l s ↔ y = Then (indexOf p l w s) k
  | [], _ => h2 _
  | _ :: _, _ => by unfold IndexOf indexOf; simp only [bind_run, then_then, ite_run, then_ite]; exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (h1 _ _) (indexOf_iff h1 h2)
def utc : V := cls "datetime.timezone.utc"
/-- Whether the file is no newer than the date in the header; a date that cannot be read is as none. -/
def unchanged (o fs : V) : M Bool := do
  match ← tryE (do call "email.utils.parsedate_to_datetime" [← itemGet (← readP o "headers") (st "If-Modified-Since")]) ["TypeError", "IndexError", "OverflowError", "ValueError"] with
  | .inl _ => return false
  | .inr d => do
    let d ← (if (← readP d "tzinfo") = .none then methK d "replace" [] [(cs "tzinfo", utc)] else return d : M V)
    if (← readP d "tzinfo") = utc then do
      let m ← call "datetime.datetime.fromtimestamp" [← readP fs "st_mtime", utc]
      let m ← methK m "replace" [] [(cs "microsecond", .int 0)]
      isA "<=" [m, d]
    else return false
def Unchanged {β : Type} (o fs : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  Attempt (fun r : R V => ReadP o "headers" w s r fun h s => ItemGet h (.str (cs "If-Modified-Since")) w s r fun t s => r = w.ask "email.utils.parsedate_to_datetime" [t] s) ["TypeError", "IndexError", "OverflowError", "ValueError"] y (fun _ s => K false s) fun d s =>
  let Go : V → S → Prop := fun d s => ReadP d "tzinfo" w s y fun z s => (z = .meth (cs "datetime.timezone.utc") → ReadP fs "st_mtime" w s y fun t s => On (w.ask "datetime.datetime.fromtimestamp" [t, .meth (cs "datetime.timezone.utc")] s) y fun m s =>
    MethK m "replace" [] [(cs "microsecond", .int 0)] w s y fun m s => IsA "<=" [m, d] w s y K) ∧ (¬z = .meth (cs "datetime.timezone.utc") → K false s)
  ReadP d "tzinfo" w s y fun z s => (z = .none → MethK d "replace" [] [(cs "tzinfo", .meth (cs "datetime.timezone.utc"))] w s y Go) ∧ (¬z = .none → Go d s)
theorem unchanged_iff {β : Type} {o f w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Unchanged o f w s y K ↔ y = Then (unchanged o f w s) k := by
  unfold Unchanged unchanged; rw [bind_run, then_then, tryE_run]
  refine attempt_iff (fun r => ?_) (fun _ _ => h _ _) fun d s => ?_
  · simp only [bind_run]; exact readP_iff fun _ _ => itemGet_iff fun _ _ => Iff.rfl
  · have go : ∀ d s, (ReadP d "tzinfo" w s y fun z s => (z = .meth (cs "datetime.timezone.utc") → ReadP f "st_mtime" w s y fun t s => On (w.ask "datetime.datetime.fromtimestamp" [t, .meth (cs "datetime.timezone.utc")] s) y fun m s =>
        MethK m "replace" [] [(cs "microsecond", .int 0)] w s y fun m s => IsA "<=" [m, d] w s y K) ∧ (¬z = .meth (cs "datetime.timezone.utc") → K false s)) ↔
        y = Then (Then (readP d "tzinfo" w s) fun z s => (if z = utc then (do let m ← call "datetime.datetime.fromtimestamp" [← readP f "st_mtime", utc]; let m ← methK m "replace" [] [(cs "microsecond", .int 0)]; isA "<=" [m, d]) else return false : M Bool) w s) k := fun d s => by
      rw [then_then]; refine readP_iff fun _ _ => ?_
      rw [ite_run, then_ite]; refine if_iff ?_ (h _ _)
      simp only [bind_run, then_then]; exact readP_iff fun _ _ => on_iff fun _ _ => methK_iff fun _ _ => isA_iff h
    simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    refine readP_iff fun _ _ => if_iff (methK_iff fun _ _ => ?_) ?_ <;> exact (go _ _).trans (by simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok])
def fresh (o fs : V) : M Bool := do
  if (← inM (st "If-Modified-Since") (← readP o "headers")) = true then do
    if (← inM (st "If-None-Match") (← readP o "headers")) = true then return false else unchanged o fs
  else return false
def Fresh {β : Type} (o fs : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP o "headers" w s y fun h s => InAt (.str (cs "If-Modified-Since")) h w s y fun b s =>
  (b = true → ReadP o "headers" w s y fun h s => InAt (.str (cs "If-None-Match")) h w s y fun b s => (b = true → K false s) ∧ (¬b = true → Unchanged o fs w s y K)) ∧ (¬b = true → K false s)
theorem fresh_iff {β : Type} {o f w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Fresh o f w s y K ↔ y = Then (fresh o f w s) k := by
  unfold Fresh fresh; simp only [bind_run, then_then, ite_run, then_ite]
  exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (readP_iff fun _ _ => in_iff fun _ _ => if_iff (h _ _) (unchanged_iff h)) (h _ _)
/-- The try statement: what is said of the open file f -/
def headers200 (o f ctype : V) : M V := do
  let g ← readP f "fileno"; let fs ← call "os.fstat" [← callV g]
  if (← fresh o fs) = true then do
    let _ ← meth o "send_response" [cls "HTTPStatus.NOT_MODIFIED"]; let _ ← meth o "end_headers"; let _ ← meth f "close"; return .none
  else do
    let _ ← meth o "send_response" [cls "HTTPStatus.OK"]
    let _ ← meth o "send_header" [st "Content-type", ctype]
    let h ← readP o "send_header"; let n ← strM (← itemGet fs (.int 6)); let _ ← callV h [st "Content-Length", .str n]
    let h ← readP o "send_header"; let g ← readP o "date_time_string"; let d ← callV g [← readP fs "st_mtime"]; let _ ← callV h [st "Last-Modified", d]
    let _ ← meth o "_send_extra_response_headers"; let _ ← meth o "end_headers"
    return f
def Headers200 (o f ctype : V) (w : World) (s : S) (y : R V) : Prop := ReadP f "fileno" w s y fun g s => Called g [] [] w s y fun n s => On (w.ask "os.fstat" [n] s) y fun fs s => Fresh o fs w s y fun b s =>
  (b = true → Meth o "send_response" [.meth (cs "HTTPStatus.NOT_MODIFIED")] w s y fun _ s => Meth o "end_headers" [] w s y fun _ s => Meth f "close" [] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬b = true → Meth o "send_response" [.meth (cs "HTTPStatus.OK")] w s y fun _ s => Meth o "send_header" [.str (cs "Content-type"), ctype] w s y fun _ s =>
    ReadP o "send_header" w s y fun h s => ItemGet fs (.int 6) w s y fun n s => Str n w s y fun n s => Called h [.str (cs "Content-Length"), .str n] [] w s y fun _ s =>
    ReadP o "send_header" w s y fun h s => ReadP o "date_time_string" w s y fun g s => ReadP fs "st_mtime" w s y fun t s => Called g [t] [] w s y fun d s => Called h [.str (cs "Last-Modified"), d] [] w s y fun _ s =>
    Meth o "_send_extra_response_headers" [] w s y fun _ s => Meth o "end_headers" [] w s y fun _ s => y = (.ok f, s))
theorem headers200_iff {o f c w s y} : Headers200 o f c w s y ↔ y = headers200 o f c w s := by
  unfold Headers200 headers200; sl0
  refine readP_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => fresh_iff fun _ _ => if_iff (by sl) ?_
  refine meth_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => itemGet_iff fun _ _ => str_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => called_iff fun _ _ => ?_
  sl
/-- `except: f.close(); raise`: after each exception of m, of any class; an exception of close() comes in its place. -/
def closing (m : M V) (f : V) : M V := fun w s => match m w s with | (.ok v, s) => (.ok v, s) | (.error e, s) => Then (meth f "close" [] w s) fun _ s => (.error e, s)
def Closing (A : R V → Prop) (f : V) (w : World) (y : R V) : Prop := ∀ r, A r → (∀ v s, r = (.ok v, s) → y = (.ok v, s)) ∧ ∀ e s, r = (.error e, s) → Meth f "close" [] w s y fun _ s => y = (.error e, s)
theorem closing_iff {A : R V → Prop} {f w y} {m : M V} {s} (h : ∀ r, A r ↔ r = m w s) : Closing A f w y ↔ y = closing m f w s := by
  unfold Closing closing; rw [one_iff h]; rcases m w s with ⟨e | v, s'⟩
  · exact Iff.trans ⟨fun l => l.2 e s' rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ (meth_iff fun _ _ => Iff.rfl)
  · exact ⟨fun l => l.1 v s' rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
/-- A path that is no directory, or an index page -/
def sendFile (o path : V) : M V := do
  let c ← meth o "guess_type" [path]
  if (← endsM path [cs "/"] (st "/")) = true then notFound o "File not found"
  else do
    match ← tryE (call "open" [path, st "rb"]) ["OSError"] with
    | .inl _ => notFound o "File not found"
    | .inr f => closing (headers200 o f c) f
def SendFile (o path : V) (w : World) (s : S) (y : R V) : Prop := Meth o "guess_type" [path] w s y fun c s => Ends path [cs "/"] (.str (cs "/")) w s y fun b s => (b = true → NotFound o "File not found" w s y) ∧
  (¬b = true → Or (w.ask "open" [path, .str (cs "rb")] s) ["OSError"] y (fun _ s => NotFound o "File not found" w s y) fun f s => Closing (Headers200 o f c w s) f w y)
theorem sendFile_iff {o p w s y} : SendFile o p w s y ↔ y = sendFile o p w s := by
  unfold SendFile sendFile; simp only [bind_run, ite_run, tryE_run]
  exact meth_iff fun _ _ => ends_iff fun _ _ => if_iff notFound_iff (or_iff (fun _ _ => notFound_iff) fun _ _ => closing_iff fun _ => headers200_iff)
def slashes : V := V.list [st "/", st "%2f", st "%2F"]
def sendHead (o : V) : M V := do
  let t ← readP o "translate_path"; let path ← callV t [← readP o "path"]
  if (← isA "os.path.isdir" [path]) = true then do
    let parts ← call "urllib.parse.urlsplit" [← readP o "path"]
    if (← endsM (← readP parts "path") [cs "/", cs "%2f", cs "%2F"] slashes) = false then redirect o parts
    else do
      match ← indexOf path (← iterM (← readP o "index_pages")) with
      | some p => sendFile o p
      | none => meth o "list_directory" [path]
  else sendFile o path
def SendHeadAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "translate_path" w s y fun t s => ReadP o "path" w s y fun p s => Called t [p] [] w s y fun path s => IsA "os.path.isdir" [path] w s y fun b s =>
  (b = true → ReadP o "path" w s y fun p s => On (w.ask "urllib.parse.urlsplit" [p] s) y fun parts s => ReadP parts "path" w s y fun p s => Ends p [cs "/", cs "%2f", cs "%2F"] (V.list [.str (cs "/"), .str (cs "%2f"), .str (cs "%2F")]) w s y fun b s =>
    (b = false → Redirect o parts w s y) ∧ (¬b = false → ReadP o "index_pages" w s y fun l s => Iter l w s y fun l s => IndexOf path w y (fun p s => SendFile o p w s y) (fun s => Meth o "list_directory" [path] w s y fun v s => y = (.ok v, s)) l s)) ∧
  (¬b = true → SendFile o path w s y)
theorem sendHead_iff {o w s y} : SendHeadAt o w s y ↔ y = sendHead o w s := by
  unfold SendHeadAt sendHead; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => isA_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => ends_iff fun _ _ => if_iff redirect_iff (readP_iff fun _ _ => iter_iff fun _ _ => indexOf_iff (fun _ _ => sendFile_iff) fun _ => meth_last)) sendFile_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
