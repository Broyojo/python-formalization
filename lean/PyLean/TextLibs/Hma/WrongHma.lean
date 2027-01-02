import PyLean.TextLibs.Hma.Model
import PyLean.TextLibs.Zco.WrongZco

/-! Lib/hmac.py: wrong functions that the laws of Hma/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def hmKind : V → T := kindName
def hmD : V := .obj 20
/-- Digest objects of 32 bytes with blocks of 64, which digestmod and its new() make -/
def hmW (r : List (String × List A) := []) (at_ : List (String × A) := []) : World := slW (at_ ++ [("name", .ok (st "sha256")), ("block_size", .ok (.int 64)), ("blocksize", .ok (.int 64)), ("digest_size", .ok (.int 32)), ("_hmac", o 30), ("_inner", o 31), ("_outer", o 32), ("__class__", o 33)])
  (r ++ [("callable", [yes]), ("isinstance", [yes]), ("", [o 40, o 41, o 42]), ("new", [o 40, o 41, o 42]), ("hashlib.new", [o 40, o 41, o 42]), ("digest", [.ok (bz "dd")]), ("hexdigest", [.ok (st "dd")]), ("copy", [o 50, o 51]), ("__new__", [o 60]), ("_current", [o 61]), ("HMAC", [o 62]), ("_hashopenssl.hmac_new", [o 63]), ("_hmac.new", [o 64]), ("_hashopenssl.hmac_digest", [.ok (bz "o")]), ("_hmac.compute_digest", [.ok (bz "h")]), ("_compute_digest_fallback", [.ok (bz "f")])])
def hmA (d : V := hmD) (k : V := bz "key") (m : V := bz "msg") : HmaBy := ⟨me1, k, m, d⟩
/-- A digest constructor makes an object. -/
def hmOnce (c : HmaFn) : L HmaFn := do let h ← hmaMake c none; return .given h
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
