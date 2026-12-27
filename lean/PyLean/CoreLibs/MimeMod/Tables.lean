import PyLean.CoreLibs.MimeMod.Rows
import PyLean.CoreLibs.MimeMod.Laws

/-!
`_default_mime_types`, Lib/mimetypes.py:455-713, CPython 3.15.2: the four dict displays, the eight global names, and what is true of the tables apart
from what is written in them.
-/

namespace PyLean.CoreLibs.MimeMod

open PyLean
open PyLean.CoreLibs.GettextMod (Str cs)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.Functools.Eff (EM pure_run bind_run)

/-- The display of `suffix_map`, :461-468. -/
def suffixTable : Dict Str := [
  (".svgz", ".svg.gz"), (".tgz", ".tar.gz"), (".taz", ".tar.gz"), (".tz", ".tar.gz"), (".tbz2", ".tar.bz2"), (".txz", ".tar.xz")].map fun (k, v) => (cs k, cs v)
/-- The display of `encodings_map`, :470-476. -/
def encodingTable : Dict Str := [
  (".gz", "gzip"), (".Z", "compress"), (".bz2", "bzip2"), (".xz", "xz"), (".br", "br")].map fun (k, v) => (cs k, cs v)
/-- The display of `types_map`, :485-699. -/
def typeTable : Dict Str := [
  (".js", "text/javascript"), (".mjs", "text/javascript"), (".dcm", "application/dicom"), (".efi", "application/efi"),
  (".epub", "application/epub+zip"), (".gz", "application/gzip"), (".json", "application/json"), (".webmanifest", "application/manifest+json"),
  (".doc", "application/msword"), (".dot", "application/msword"), (".wiz", "application/msword"), (".nq", "application/n-quads"),
  (".nt", "application/n-triples"), (".cjs", "application/node"), (".bin", "application/octet-stream"), (".a", "application/octet-stream"),
  (".o", "application/octet-stream"), (".obj", "application/octet-stream"), (".so", "application/octet-stream"), (".oda", "application/oda"),
  (".ogx", "application/ogg"), (".pdf", "application/pdf"), (".ai", "application/pdf"), (".p7c", "application/pkcs7-mime"),
  (".ps", "application/postscript"), (".eps", "application/postscript"), (".rtf", "application/rtf"), (".sql", "application/sql"),
  (".texi", "application/texinfo"), (".texinfo", "application/texinfo"), (".toml", "application/toml"), (".trig", "application/trig"),
  (".m3u", "application/vnd.apple.mpegurl"), (".m3u8", "application/vnd.apple.mpegurl"), (".dll", "application/vnd.microsoft.portable-executable"),
  (".exe", "application/vnd.microsoft.portable-executable"), (".cab", "application/vnd.ms-cab-compressed"), (".xls", "application/vnd.ms-excel"),
  (".xlb", "application/vnd.ms-excel"), (".eot", "application/vnd.ms-fontobject"), (".chm", "application/vnd.ms-htmlhelp"),
  (".thmx", "application/vnd.ms-officetheme"), (".ppt", "application/vnd.ms-powerpoint"), (".pot", "application/vnd.ms-powerpoint"),
  (".ppa", "application/vnd.ms-powerpoint"), (".pps", "application/vnd.ms-powerpoint"), (".pwz", "application/vnd.ms-powerpoint"),
  (".odg", "application/vnd.oasis.opendocument.graphics"), (".odp", "application/vnd.oasis.opendocument.presentation"),
  (".ods", "application/vnd.oasis.opendocument.spreadsheet"), (".odt", "application/vnd.oasis.opendocument.text"),
  (".pptx", "application/vnd.openxmlformats-officedocument.presentationml.presentation"),
  (".xlsx", "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"),
  (".docx", "application/vnd.openxmlformats-officedocument.wordprocessingml.document"), (".rar", "application/vnd.rar"),
  (".sqlite3", "application/vnd.sqlite3"), (".sqlite", "application/vnd.sqlite3"), (".wasm", "application/wasm"),
  (".7z", "application/x-7z-compressed"), (".bcpio", "application/x-bcpio"), (".cpio", "application/x-cpio"), (".csh", "application/x-csh"),
  (".deb", "application/x-debian-package"), (".dvi", "application/x-dvi"), (".gtar", "application/x-gtar"), (".hdf", "application/x-hdf"),
  (".h5", "application/x-hdf5"), (".latex", "application/x-latex"), (".mif", "application/x-mif"), (".cdf", "application/x-netcdf"),
  (".nc", "application/x-netcdf"), (".p12", "application/x-pkcs12"), (".php", "application/x-httpd-php"), (".pfx", "application/x-pkcs12"),
  (".ram", "application/x-pn-realaudio"), (".pyc", "application/x-python-code"), (".pyo", "application/x-python-code"),
  (".rpm", "application/x-rpm"), (".sh", "application/x-sh"), (".shar", "application/x-shar"), (".swf", "application/x-shockwave-flash"),
  (".sv4cpio", "application/x-sv4cpio"), (".sv4crc", "application/x-sv4crc"), (".tar", "application/x-tar"), (".tcl", "application/x-tcl"),
  (".tex", "application/x-tex"), (".roff", "application/x-troff"), (".t", "application/x-troff"), (".tr", "application/x-troff"),
  (".man", "application/x-troff-man"), (".me", "application/x-troff-me"), (".ms", "application/x-troff-ms"), (".ustar", "application/x-ustar"),
  (".src", "application/x-wais-source"), (".xsl", "application/xml"), (".rdf", "application/xml"), (".wsdl", "application/xml"),
  (".xpdl", "application/xml"), (".yaml", "application/yaml"), (".yml", "application/yaml"), (".zip", "application/zip"), (".3gp", "audio/3gpp"),
  (".3gpp", "audio/3gpp"), (".3g2", "audio/3gpp2"), (".3gpp2", "audio/3gpp2"), (".aac", "audio/aac"), (".adts", "audio/aac"), (".loas", "audio/aac"),
  (".ass", "audio/aac"), (".au", "audio/basic"), (".snd", "audio/basic"), (".flac", "audio/flac"), (".mka", "audio/matroska"), (".m4a", "audio/mp4"),
  (".mp3", "audio/mpeg"), (".mp2", "audio/mpeg"), (".ogg", "audio/ogg"), (".opus", "audio/opus"), (".aif", "audio/x-aiff"),
  (".aifc", "audio/x-aiff"), (".aiff", "audio/x-aiff"), (".ra", "audio/x-pn-realaudio"), (".wav", "audio/vnd.wave"), (".weba", "audio/webm"),
  (".ttc", "font/collection"), (".otf", "font/otf"), (".ttf", "font/ttf"), (".woff", "font/woff"), (".woff2", "font/woff2"),
  (".hjif", "haptics/hjif"), (".hmpg", "haptics/hmpg"), (".ivs", "haptics/ivs"), (".avif", "image/avif"), (".bmp", "image/bmp"),
  (".emf", "image/emf"), (".fits", "image/fits"), (".g3", "image/g3fax"), (".gif", "image/gif"), (".ief", "image/ief"), (".jp2", "image/jp2"),
  (".jpg", "image/jpeg"), (".jpe", "image/jpeg"), (".jpeg", "image/jpeg"), (".jpm", "image/jpm"), (".jpx", "image/jpx"), (".jxl", "image/jxl"),
  (".heic", "image/heic"), (".heif", "image/heif"), (".png", "image/png"), (".svg", "image/svg+xml"), (".t38", "image/t38"), (".tiff", "image/tiff"),
  (".tif", "image/tiff"), (".tfx", "image/tiff-fx"), (".ico", "image/vnd.microsoft.icon"), (".webp", "image/webp"), (".wmf", "image/wmf"),
  (".ras", "image/x-cmu-raster"), (".pnm", "image/x-portable-anymap"), (".pbm", "image/x-portable-bitmap"), (".pgm", "image/x-portable-graymap"),
  (".ppm", "image/x-portable-pixmap"), (".rgb", "image/x-rgb"), (".xbm", "image/x-xbitmap"), (".xpm", "image/x-xpixmap"),
  (".xwd", "image/x-xwindowdump"), (".eml", "message/rfc822"), (".mht", "message/rfc822"), (".mhtml", "message/rfc822"), (".nws", "message/rfc822"),
  (".gltf", "model/gltf+json"), (".glb", "model/gltf-binary"), (".stl", "model/stl"), (".css", "text/css"), (".csv", "text/csv"),
  (".html", "text/html"), (".htm", "text/html"), (".md", "text/markdown"), (".markdown", "text/markdown"), (".n3", "text/n3"),
  (".txt", "text/plain"), (".bat", "text/plain"), (".c", "text/plain"), (".h", "text/plain"), (".ksh", "text/plain"), (".pl", "text/plain"),
  (".srt", "text/plain"), (".rtx", "text/richtext"), (".tsv", "text/tab-separated-values"), (".vtt", "text/vtt"), (".py", "text/x-python"),
  (".rst", "text/x-rst"), (".etx", "text/x-setext"), (".sgm", "text/x-sgml"), (".sgml", "text/x-sgml"), (".vcf", "text/x-vcard"),
  (".xml", "text/xml"), (".mkv", "video/matroska"), (".mk3d", "video/matroska-3d"), (".mp4", "video/mp4"), (".mpeg", "video/mpeg"),
  (".m1v", "video/mpeg"), (".mpa", "video/mpeg"), (".mpe", "video/mpeg"), (".mpg", "video/mpeg"), (".ogv", "video/ogg"), (".mov", "video/quicktime"),
  (".qt", "video/quicktime"), (".webm", "video/webm"), (".avi", "video/vnd.avi"), (".m4v", "video/x-m4v"), (".wmv", "video/x-ms-wmv"),
  (".movie", "video/x-sgi-movie")].map fun (k, v) => (cs k, cs v)
/-- The display of `common_types`, :705-713. -/
def commonTable : Dict Str := [
  (".apk", "application/vnd.android.package-archive"), (".midi", "audio/midi"), (".mid", "audio/midi"), (".pict", "image/pict"),
  (".pct", "image/pict"), (".pic", "image/pict"), (".xul", "text/xul")].map fun (k, v) => (cs k, cs v)

/-! ### The function -/

/-- The eight names; each is bound to a dict, given by its number. -/
structure Names where
  suffix : Nat
  suffixDflt : Nat
  enc : Nat
  encDflt : Nat
  types : Nat
  typesDflt : Nat
  common : Nat
  commonDflt : Nat
  deriving DecidableEq, Repr
/-- The dicts, `next` being the number of a new one, the names, and all else. -/
structure Globals (ω : Type) where
  dicts : Nat → Dict Str
  next : Nat
  names : Names
  ext : ω
/-- `{k: v, ...}`: the items are stored one after the other. -/
def display (l : Dict Str) : Dict Str := l.foldl (fun d p => put p.1 p.2 d) []
/-- `a = b = {...}`: one new dict, bound by `bind`. -/
def assign {ω : Type} (l : Dict Str) (bind : Nat → Names → Names) : EM (Globals ω) Unit := fun s =>
  (.ok (), { s with dicts := fun i => if i = s.next then display l else s.dicts i, next := s.next + 1, names := bind s.next s.names })
/-- `_default_mime_types`, :455-713. -/
def defaultTypes {ω : Type} : EM (Globals ω) Unit := do
  assign suffixTable fun i n => { n with suffix := i, suffixDflt := i }
  assign encodingTable fun i n => { n with enc := i, encDflt := i }
  assign typeTable fun i n => { n with types := i, typesDflt := i }
  assign commonTable fun i n => { n with common := i, commonDflt := i }

/-- Four new dicts with the items of the tables in their order; each is the value of two names; no other dict changes, and nothing else. -/
def DefaultIs {ω : Type} (s : Globals ω) (r : Py Unit × Globals ω) : Prop :=
  let n := s.next
  r.1 = .ok () ∧ r.2.ext = s.ext ∧ r.2.next = n + 4 ∧ r.2.names = ⟨n, n, n + 1, n + 1, n + 2, n + 2, n + 3, n + 3⟩ ∧
  r.2.dicts n = suffixTable ∧ r.2.dicts (n + 1) = encodingTable ∧ r.2.dicts (n + 2) = typeTable ∧ r.2.dicts (n + 3) = commonTable ∧
  ∀ i, (i < n ∨ n + 4 ≤ i) → r.2.dicts i = s.dicts i

/-- No key comes twice in a display, so that nothing in it is lost. -/
theorem display_tables : display suffixTable = suffixTable ∧ display encodingTable = encodingTable ∧ display typeTable = typeTable ∧ display commonTable = commonTable := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem default_iff {ω : Type} (s : Globals ω) (r : Py Unit × Globals ω) : DefaultIs s r ↔ r = defaultTypes s := by
  obtain ⟨d1, d2, d3, d4⟩ := display_tables
  have run : DefaultIs s (defaultTypes s) := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show (if s.next = s.next + 1 + 1 + 1 then _ else if s.next = s.next + 1 + 1 then _ else if s.next = s.next + 1 then _ else if s.next = s.next then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, d1]
    · show (if s.next + 1 = s.next + 1 + 1 + 1 then _ else if s.next + 1 = s.next + 1 + 1 then _ else if s.next + 1 = s.next + 1 then _ else _) = _
      simp [d2]
    · show (if s.next + 2 = s.next + 1 + 1 + 1 then _ else if s.next + 2 = s.next + 1 + 1 then _ else _) = _
      simp [d3]
    · show (if s.next + 3 = s.next + 1 + 1 + 1 then _ else _) = _
      simp [d4]
    · intro i hi
      show (if i = s.next + 1 + 1 + 1 then _ else if i = s.next + 1 + 1 then _ else if i = s.next + 1 then _ else if i = s.next then _ else s.dicts i) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  constructor
  · intro h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := run
    generalize defaultTypes s = q at *
    obtain ⟨x, dicts, next, names, ext⟩ := r
    obtain ⟨y, dicts', next', names', ext'⟩ := q
    dsimp only at *
    subst a1 a2 a3 a4 b1 b2 b3 b4
    have : dicts = dicts' := funext fun i => by
      by_cases h : i < s.next ∨ s.next + 4 ≤ i
      · rw [a9 i h, b9 i h]
      · rcases (by omega : i = s.next ∨ i = s.next + 1 ∨ i = s.next + 2 ∨ i = s.next + 3) with rfl | rfl | rfl | rfl <;> simp [*]
    rw [this]
  · rintro rfl; exact run

namespace Wrong
/-- The names without `_default` get copies. -/
def copies {ω : Type} : EM (Globals ω) Unit := do
  defaultTypes
  assign suffixTable fun i n => { n with suffix := i }
  assign encodingTable fun i n => { n with enc := i }
  assign typeTable fun i n => { n with types := i }
  assign commonTable fun i n => { n with common := i }
/-- The dicts that the names have are filled again. -/
def inPlace {ω : Type} : EM (Globals ω) Unit := fun s =>
  (.ok (), { s with dicts := fun i => if i = s.names.suffix then suffixTable else if i = s.names.enc then encodingTable else if i = s.names.types then typeTable
    else if i = s.names.common then commonTable else s.dicts i })
/-- The standard and the common types exchanged. -/
def swapped {ω : Type} : EM (Globals ω) Unit := fun s =>
  let (r, s) := defaultTypes s
  (r, { s with names := { s.names with types := s.names.common, typesDflt := s.names.common, common := s.names.types, commonDflt := s.names.types } })
/-- Only the names with `_default` are set. -/
def defaultsOnly {ω : Type} : EM (Globals ω) Unit := fun s =>
  let (r, t) := defaultTypes s
  (r, { t with names := { t.names with suffix := s.names.suffix, enc := s.names.enc, types := s.names.types, common := s.names.common } })
end Wrong
def IsDefault (f : {ω : Type} → EM (Globals ω) Unit) : Prop := ∀ (ω : Type) (s : Globals ω) r, DefaultIs s r ↔ r = f s
def someGlobals : Globals Unit := { dicts := fun _ => [], next := 4, names := ⟨0, 0, 1, 1, 2, 2, 3, 3⟩, ext := () }
theorem not_default {f : {ω : Type} → EM (Globals ω) Unit} (h : (f someGlobals).2.names ≠ (defaultTypes someGlobals).2.names) : ¬ IsDefault f := fun hf =>
  h (congrArg (·.2.names) ((default_iff someGlobals _).1 ((hf _ someGlobals _).2 rfl)))
def DefaultRow : Prop := IsDefault defaultTypes ∧ ¬ IsDefault Wrong.copies ∧ ¬ IsDefault Wrong.inPlace ∧ ¬ IsDefault Wrong.swapped ∧ ¬ IsDefault Wrong.defaultsOnly
theorem defaultRow_proven : DefaultRow :=
  ⟨fun _ s r => default_iff s r, not_default (by decide +kernel), not_default (by decide +kernel), not_default (by decide +kernel), not_default (by decide +kernel)⟩

/-! ### What is true of the tables -/

def lowerCase (c : Nat) : Bool := 97 ≤ c && c ≤ 122
def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- A dot, then at least one character, none of them a dot or a slash. -/
def isExt (e : Str) : Bool := match e with | 46 :: s => s ≠ [] && s.all (fun c => c ≠ 46 && c ≠ 47) | _ => false
/-- `type/subtype`: a word of lower-case letters, a slash, and letters in lower case, digits and `.+-`; no parameters. -/
def isType (t : Str) : Bool :=
  let a := t.takeWhile (· ≠ 47)
  let b := (t.dropWhile (· ≠ 47)).drop 1
  a ≠ [] && a.all lowerCase && b ≠ [] && b.all fun c => lowerCase c || digit c || c = 46 || c = 43 || c = 45
/-- Each key is an extension, in lower case but for `.Z`, and is in one table only, once, but for `.gz`, which is an encoding and
has the type application/gzip. Each type is a type and subtype in lower case without parameters.
Each suffix stands for the extension of a standard type and that of an encoding. -/
def TablesLaw : Prop :=
  let keys (d : Dict Str) := d.map (·.1)
  (∀ e ∈ keys suffixTable ++ keys encodingTable ++ keys typeTable ++ keys commonTable, isExt e ∧ (Tape.lower e = e ∨ e = cs ".Z")) ∧
  (keys suffixTable ++ keys encodingTable ++ (keys typeTable).filter (· ≠ cs ".gz") ++ keys commonTable).Nodup ∧ (cs ".gz", cs "application/gzip") ∈ typeTable ∧
  (∀ t ∈ typeTable.map (·.2) ++ commonTable.map (·.2), isType t) ∧
  (∀ v ∈ suffixTable.map (·.2), ∃ a ∈ keys typeTable, ∃ b ∈ keys encodingTable, v = a ++ b)
theorem tablesLaw_proven : TablesLaw := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem lookup_mem {A : Type} : ∀ {l : Dict A} {k : Str} {v : A}, (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | (k', v') :: l, k, v, hn, h0 => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h0 with e | h
    · cases e; simp
    · have : (k == k') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl
        exact hn.1 (List.mem_map.2 ⟨(k, v), h, rfl⟩)
      rw [List.lookup_cons, this]; exact lookup_mem hn.2 h
theorem lookup_none {A : Type} : ∀ {l : Dict A} {k : Str}, k ∉ l.map (·.1) → l.lookup k = none
  | [], _, _ => rfl
  | (k', _) :: l, k, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, show (k == k') = false by simpa using h.1]; exact lookup_none h.2

/-- An object that has the default tables, whatever its lists of extensions are. -/
def HasDefaults (d : DB) : Prop := d.suffixes = suffixTable ∧ d.encodings = encodingTable ∧ d.types true = typeTable ∧ d.types false = commonTable
/-- With the default tables, _guess_file_type of a path that splits into a base and an extension `ext`, in any case, whose lower case is an extension of the
tables: a standard type is given for each `strict`, a common one only without it, and no encoding. And if the path ends with the extension of an encoding `z`,
as it is written in the table, and what is before it splits with such an `ext`, then the type of that and the encoding. -/
def KnownLaw : Prop := ∀ {ω F V : Type} (O : Ops ω F V) (r n : Nat) (path base ext type : Str) (strict : Bool) (splitext : Str → EM (Mod ω V) (Str × Str)) (s : Mod ω V),
  HasDefaults (s.heap r) →
  let found : Option Str := if (O.lower ext, type) ∈ typeTable then some type else if strict then none else some type
  ((O.lower ext, type) ∈ typeTable ∨ (O.lower ext, type) ∈ commonTable) → splitext base = pure (path, ext) →
  (ext ∉ encodingTable.map (·.1) → guessPath O (n + 1) r base strict splitext s = (.ok (found, none), s)) ∧
  ∀ whole z e, (z, e) ∈ encodingTable → O.lower z ∉ suffixTable.map (·.1) → splitext whole = pure (base, z) →
    guessPath O (n + 1) r whole strict splitext s = (.ok (found, some e), s)
theorem knownLaw_proven : KnownLaw := by
  intro ω F V O r n path base ext type strict splitext s ⟨h1, h2, h3, h4⟩ found ht hs
  have nt : (typeTable.map (·.1)).Nodup := by decide +kernel
  have nc : (commonTable.map (·.1)).Nodup := by decide +kernel
  have ne : (encodingTable.map (·.1)).Nodup := by decide +kernel
  have dis : ∀ k ∈ commonTable.map (·.1), k ∉ typeTable.map (·.1) := by decide +kernel
  have ds : ∀ k ∈ typeTable.map (·.1) ++ commonTable.map (·.1), k ∉ suffixTable.map (·.1) := by decide +kernel
  have key : O.lower ext ∈ typeTable.map (·.1) ++ commonTable.map (·.1) := by
    rcases ht with h | h
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
  have lk : ∀ e : Option Str, look O r ext strict e s = (.ok (found, e), s) := by
    intro e
    unfold look
    dsimp only [found]
    rw [h3, h4]
    by_cases c : (O.lower ext, type) ∈ typeTable
    · rw [lookup_mem nt c, ite_eq_left c]
    · have hc := ht.resolve_left c
      rw [lookup_none (dis _ (List.mem_map.2 ⟨_, hc, rfl⟩)), ite_eq_right c, lookup_mem nc hc]
      cases strict <;> rfl
  have loop : ∀ (b x : Str), O.lower x ∉ suffixTable.map (·.1) → suffixLoop O splitext r (n + 1) b x s = (.ok (b, x), s) := by
    intro b x h
    show (match (s.heap r).suffixes.lookup (O.lower x) with | none => _ | some t => _) = _
    rw [h1, lookup_none h]
  constructor
  · intro hz
    show (splitext base >>= _) s = _
    rw [hs]
    show (suffixLoop O splitext r (n + 1) path ext >>= _) s = _
    rw [bind_run, loop _ _ (ds _ key)]
    show (match (s.heap r).encodings.lookup ext with | some e => _ | none => _ : EM (Mod ω V) Guess) s = _
    rw [h2, lookup_none hz]
    exact lk none
  · intro whole z e hz hl hw
    show (splitext whole >>= _) s = _
    rw [hw]
    show (suffixLoop O splitext r (n + 1) base z >>= _) s = _
    rw [bind_run, loop _ _ hl]
    show (match (s.heap r).encodings.lookup z with | some e => _ | none => _ : EM (Mod ω V) Guess) s = _
    rw [h2, lookup_mem ne hz]
    show (splitext base >>= _) s = _
    rw [hs]
    exact lk (some e)
end PyLean.CoreLibs.MimeMod
