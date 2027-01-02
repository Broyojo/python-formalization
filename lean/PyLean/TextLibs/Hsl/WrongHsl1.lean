import PyLean.TextLibs.Hsl.WrongHsl

/-! Lib/hashlib.py: wrong functions that the laws of Hsl/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The constructors are not kept. -/
theorem hslBuiltin_wrong1 : ¬Law (HslBuiltin) (fun a => sk "[]=" (hslBuiltin a)) := refutedBy hslBuiltin_iff (st "sha256") hslW
/-- An AttributeError is taken for an ImportError. -/
theorem hslBuiltin_wrong2 : ¬Law (HslBuiltin) (fun a => (do let _ ← me hslCache "get" [a]; fail (valueX (cs "unsupported hash algorithm sha256")))) := refutedBy hslBuiltin_iff (st "sha256") (hslW [("get", [.ok .none])] [("sha224", oops "AttributeError")])
/-- A missing module is an ImportError. -/
theorem hslBuiltin_wrong3 : ¬Law (HslBuiltin) (fun a => (do let _ ← me hslCache "get" [a]; let _ ← fn "import" [st "_sha2"]; fail (builtinX "ImportError" [] (cs "x")))) := refutedBy hslBuiltin_iff (st "sha256") (hslW [("import", [oops "ImportError"]), ("get", [.ok .none])])
theorem hslBuiltin_wrong4 : ¬Law (HslBuiltin) (fun a => argF "import" (fun _ => [st "_sha256"]) (hslBuiltin a)) := refutedBy hslBuiltin_iff (st "sha256") hslW
/-- The cache is not looked at first. -/
theorem hslBuiltin_wrong5 : ¬Law (HslBuiltin) (fun a => (do let _ ← hslLoad (cs "sha256"); let c ← me hslCache "get" [a]; return c)) := refutedBy hslBuiltin_iff (st "sha256") hslW
/-- An unknown name is md5. -/
theorem hslBuiltin_wrong6 : ¬Law (HslBuiltin) (fun a => hslBuiltin (st "md5")) := refutedBy hslBuiltin_iff (st "MD4") hslW
theorem hslBuiltin_wrong7 : ¬Law (HslBuiltin) (fun a => fail (valueX (cs "unsupported hash type MD4"))) := refutedBy hslBuiltin_iff (st "MD4") hslW
theorem hslBuiltin_wrong8 : ¬Law (HslBuiltin) (fun a => fail (typeX (cs "new() argument 'name' must be str, not None"))) := refutedBy hslBuiltin_iff .none hslW
/-- The function is not tried. -/
theorem hslOpen_wrong1 : ¬Law (HslOpen) (fun a => (do let f ← rd (cls "_hashlib") ("openssl_" ++ a); return f)) := refutedBy hslOpen_iff ("md5") hslW
/-- The security policy counts. -/
theorem hslOpen_wrong2 : ¬Law (HslOpen) (fun a => argK "" (fun _ => []) (hslOpen a)) := refutedBy hslOpen_iff ("md5") hslW
/-- OpenSSL is not used. -/
theorem hslOpen_wrong3 : ¬Law (HslOpen) (fun a => (do let r ← fn hslAsk [st a]; return r)) := refutedBy hslOpen_iff ("md5") hslW
/-- A blocked digest is an error. -/
theorem hslOpen_wrong4 : ¬Law (HslOpen) (fun a => (do let f ← rd (cls "_hashlib") ("openssl_" ++ a); let _ ← app f [] [(cs "usedforsecurity", .bool false)]; return f)) := refutedBy hslOpen_iff ("md5") (hslW [("", [oops "ValueError"])])
theorem hslOpen_wrong5 : ¬Law (HslOpen) (fun a => (do let f ← rd (cls "_hashlib") ("openssl_" ++ a); return f)) := refutedBy hslOpen_iff "blake2b" hslW
theorem hslNew_wrong1 : ¬Law (HslNew) (fun a => hslNew { a with args := [] }) := refutedBy hslNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
theorem hslNew_wrong2 : ¬Law (HslNew) (fun a => hslNew { a with kw := [] }) := refutedBy hslNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
/-- The constructor is given and not called. -/
theorem hslNew_wrong3 : ¬Law (HslNew) (fun a => (do let f ← fn hslAsk [a.name]; return f)) := refutedBy hslNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
theorem hslNew_wrong4 : ¬Law (HslNew) (fun a => hslHashNew a) := refutedBy hslNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
theorem hslHashNew_wrong1 : ¬Law (HslHashNew) (fun a => hslHashNew { a with args := [] }) := refutedBy hslHashNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
theorem hslHashNew_wrong2 : ¬Law (HslHashNew) (fun a => hslHashNew { a with kw := [] }) := refutedBy hslHashNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
/-- OpenSSL is not used. -/
theorem hslHashNew_wrong3 : ¬Law (HslHashNew) (fun a => hslNew a) := refutedBy hslHashNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) hslW
/-- There is no second try. -/
theorem hslHashNew_wrong4 : ¬Law (HslHashNew) (fun a => (do let r ← fn "_hashlib.new" (a.name :: a.args) a.kw; return r)) := refutedBy hslHashNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) (hslW [("_hashlib.new", [oops "ValueError"])])
/-- A TypeError leads to a second try. -/
theorem hslHashNew_wrong5 : ¬Law (HslHashNew) (fun a => hslNew a) := refutedBy hslHashNew_iff (⟨st "md5", [st "x"], [(cs "k", .int 1)]⟩) (hslW [("_hashlib.new", [oops "TypeError"])])
theorem hslHashNew_wrong6 : ¬Law (HslHashNew) (fun a => (do let r ← fn "_hashlib.new" (a.name :: a.args) a.kw; return r)) := refutedBy hslHashNew_iff ⟨st "blake2b", [], []⟩ hslW
theorem hslFile_wrong1 : ¬Law (HslFile) (fun a => hslFile { a with size := some (.int 65536) }) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
/-- The whole buffer is hashed. -/
theorem hslFile_wrong2 : ¬Law (HslFile) (fun a => argF "view[:size]" (·.take 1) (hslFile a)) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
theorem hslFile_wrong3 : ¬Law (HslFile) (fun a => sk "view[:size]" (hslFile a)) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
/-- Nothing is read. -/
theorem hslFile_wrong4 : ¬Law (HslFile) (fun a => (do let o ← fn "new" [a.digest]; return o)) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
theorem hslFile_wrong5 : ¬Law (HslFile) (fun a => (do let _ ← hslFile a; return .none)) := refutedBy hslFile_iff (⟨.obj 5, st "md5", none⟩) hslF
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
