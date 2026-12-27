import PyLean.TextLibs.Zf.Base

/-!
Lib/zipfile/__init__.py:700-898, CPython 3.15.2: the old encryption, the objects for LZMA, and the choice of compressors. `zlib`, `bz2`, `lzma` and `zstd` are outside: making an object and each of its methods is a step.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_)

/-! ### `_ZipDecrypter` (:700-756) -/

/-- `_gen_crc(crc)` (:705-711), for a number that is not negative -/
def crcBits : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => crcBits n (if c % 2 = 1 then (c / 2) ^^^ 0xEDB88320 else c / 2)
def genCrc (c : Nat) : Nat := crcBits 8 c
/-- `list(map(_gen_crc, range(256)))` -/
def crcTable : List Nat := (List.range 256).map genCrc
structure Keys where
  k0 : Nat
  k1 : Nat
  k2 : Nat
  deriving DecidableEq
/-- The inner function `crc32` -/
def crcByte (table : List Nat) (ch crc : Nat) : Nat := (crc / 256) ^^^ table.getD ((crc ^^^ ch) % 256) 0
def updateKeys (table : List Nat) (k : Keys) (c : Nat) : Keys :=
  let k0 := crcByte table c k.k0
  let k1 := (k.k1 + k0 % 256) % 2 ^ 32
  let k1 := (k1 * 134775813 + 1) % 2 ^ 32
  ⟨k0, k1, crcByte table (k1 / 2 ^ 24) k.k2⟩
/-- The inner function `decrypter`: the plain bytes, and the keys it leaves for the next call -/
def decrypt (table : List Nat) : Keys → B → B × Keys
  | ks, [] => ([], ks)
  | ks, c :: r =>
    let k := ks.k2 ||| 2
    let c := c ^^^ (k * (k ^^^ 1) / 256 % 256)
    let (t, e) := decrypt table (updateKeys table ks c) r
    (c :: t, e)
/-- `_ZipDecrypter(pwd)`, with the global `_crctable`: the table and the keys that `decrypter` keeps, and the global after it -/
def newDecrypter (g : Option (List Nat)) (pwd : B) : (List Nat × Keys) × Option (List Nat) :=
  let table := g.getD crcTable
  ((table, pwd.foldl (updateKeys table) ⟨305419896, 591751049, 878082192⟩), some table)

/-! ### The choice of a method (:840-898) -/

/-- Which of the four modules could be imported -/
structure Mods where
  zlib : Bool := true
  bz2 : Bool := true
  lzma : Bool := true
  zstd : Bool := true
  deriving DecidableEq
def missing (n : String) : PyExc := .named "RuntimeError" s!"Compression requires the (missing) {n} module"
def notImpl (m : String) : PyExc := .named "NotImplementedError" m
/-- `_check_compression(compression)` -/
def checkCompression (m : Mods) (c : Int) : Py Unit :=
  if c = 0 then .ok ()
  else if c = 8 then if m.zlib = false then .error (missing "zlib") else .ok ()
  else if c = 12 then if m.bz2 = false then .error (missing "bz2") else .ok ()
  else if c = 14 then if m.lzma = false then .error (missing "lzma") else .ok ()
  else if c = 93 then if m.zstd = false then .error (missing "compression.zstd") else .ok ()
  else .error (notImpl "That compression method is not supported")
/-- The call that makes an object: its function, and its arguments, where None is none -/
inductive Make
  | compressobj (level wbits : Int)
  | decompressobj (wbits : Int)
  | bz2Comp (level : Option Int)
  | bz2Decomp
  | lzmaComp
  | lzmaDecomp
  | zstdComp (level : Option Int)
  | zstdDecomp
  deriving DecidableEq
def noAttr (n : String) : PyExc := .named "AttributeError" s!"'NoneType' object has no attribute '{n}'"
section
variable {U O : Type}
def need (b : Bool) (n : String) (m : M U α) : M U α := if b = true then m else raise (noAttr n)
/-- `_get_compressor(compress_type, compresslevel)`. zlib.Z_DEFAULT_COMPRESSION is -1, and zlib.DEFLATED always given. -/
def getCompressor (m : Mods) (make : Make → M U O) (c : Int) (level : Option Int) : M U (Option O) :=
  if c = 8 then need m.zlib "compressobj" do match level with
    | some l => return some (← make (.compressobj l (-15)))
    | none => return some (← make (.compressobj (-1) (-15)))
  else if c = 12 then need m.bz2 "BZ2Compressor" do match level with
    | some l => return some (← make (.bz2Comp (some l)))
    | none => return some (← make (.bz2Comp none))
  else if c = 14 then return some (← make .lzmaComp)
  else if c = 93 then need m.zstd "ZstdCompressor" do return some (← make (.zstdComp level))
  else return none
/-- `_get_decompressor(compress_type)`; `names` is `compressor_names` -/
def getDecompressor (names : List (Int × String)) (m : Mods) (make : Make → M U O) (c : Int) : M U (Option O) := do
  Wv.lift (checkCompression m c)
  if c = 0 then return none
  else if c = 8 then return some (← make (.decompressobj (-15)))
  else if c = 12 then return some (← make .bz2Decomp)
  else if c = 14 then return some (← make .lzmaDecomp)
  else if c = 93 then return some (← make .zstdDecomp)
  else match names.lookup c with
    | some n => raise (notImpl s!"compression type {c} ({n})")
    | none => raise (notImpl s!"compression type {c}")

/-! ### LZMA (:759-816) -/

/-- `lzma`, with filters of the type `L`: `_encode_filter_properties({'id': FILTER_LZMA1})`, `_decode_filter_properties(FILTER_LZMA1, props)`, the two classes with FORMAT_RAW and one filter, and their methods -/
structure Lzma (U O L : Type) where
  encProps : M U B
  decProps : B → M U L
  comp : L → M U O
  decomp : L → M U O
  compress : O → B → M U B
  flush : O → M U B
  decompress : O → B → Int → M U B
  eof : O → M U Bool
  needsInput : O → M U Bool
variable {L : Type}
/-- An LZMACompressor is its `_comp`. -/
def lzInit : M (Option O × U) Unit := set_ fun _ => none
def lzStart (W : Lzma U O L) : M (Option O × U) (B × O) := do
  let props ← low W.encProps
  let f ← low (W.decProps props)
  let o ← low (W.comp f)
  set_ fun _ => some o
  let h ← Wv.lift (pack [(.b, 9), (.b, 4), (.h, props.length)])
  return (h ++ props, o)
def lzCompress (W : Lzma U O L) (data : B) : M (Option O × U) B := do
  match ← self_ with
  | none => do
    let (h, o) ← lzStart W
    return h ++ (← low (W.compress o data))
  | some o => low (W.compress o data)
def lzFlush (W : Lzma U O L) : M (Option O × U) B := do
  match ← self_ with
  | none => do
    let (h, o) ← lzStart W
    return h ++ (← low (W.flush o))
  | some o => low (W.flush o)

/-- An LZMADecompressor; `rest` is `_unconsumed`, none after `del` -/
structure Dec (O : Type) where
  obj : Option O
  rest : Option B
  eof : Bool
def decInit : M (Dec O × U) Unit := do
  set_ fun d => { d with obj := none }
  set_ fun d => { d with rest := some [] }
  set_ fun d => { d with eof := false }
def decNeeds (W : Lzma U O L) : M (Dec O × U) Bool := do
  match (← self_).obj with
  | none => return true
  | some o => low (W.needsInput o)
/-- `self._decomp.decompress(data, max_length)`, and `eof` after it -/
def decInner (W : Lzma U O L) (o : O) (data : B) (max : Int) : M (Dec O × U) B := do
  let r ← low (W.decompress o data max)
  let e ← low (W.eof o)
  set_ fun d => { d with eof := e }
  return r
def noRest : PyExc := .named "AttributeError" "'LZMADecompressor' object has no attribute '_unconsumed'"
def decDecompress (W : Lzma U O L) (data : B) (max : Int) : M (Dec O × U) B := do
  let d ← self_
  match d.obj with
  | some o => decInner W o data max
  | none => match d.rest with
    | none => raise noRest
    | some rest => do
      let rest := rest ++ data
      set_ fun d => { d with rest := some rest }
      if rest.length ≤ 4 then return []
      let psize := unle ((rest.take 4).drop 2)
      if rest.length ≤ 4 + psize then return []
      let f ← low (W.decProps ((rest.take (4 + psize)).drop 4))
      let o ← low (W.decomp f)
      set_ fun d => { d with obj := some o }
      set_ fun d => { d with rest := none }
      decInner W o (rest.drop (4 + psize)) max
end
end PyLean.TextLibs.Zf
