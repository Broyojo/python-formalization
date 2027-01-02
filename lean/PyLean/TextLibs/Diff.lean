import PyLean.DiffCore
import PyLean.TextLibs.StructDiff
import PyLean.TextLibs.BinasciiDiff
import PyLean.TextLibs.CsvDiff
import PyLean.TextLibs.ReDiff
import PyLean.TextLibs.ReAnyDiff
import PyLean.TextLibs.Gp.Diff
import PyLean.TextLibs.Pun.Diff
import PyLean.TextLibs.Idn.Diff
import PyLean.TextLibs.Chs.Diff
import PyLean.TextLibs.Uuc.Diff
import PyLean.TextLibs.Ck.Diff
import PyLean.TextLibs.Zg.Diff
import PyLean.TextLibs.Em.Diff
import PyLean.TextLibs.Em.PartsDiff
import PyLean.TextLibs.Em.HvDiff
import PyLean.TextLibs.Hp.Diff
import PyLean.TextLibs.Pp.Diff
import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Fc.Diff
import PyLean.TextLibs.Ws.Diff
import PyLean.TextLibs.Rt.Diff
import PyLean.TextLibs.Rt.DiffV
import PyLean.TextLibs.Rt.DiffX
import PyLean.TextLibs.Rt.DiffY
import PyLean.TextLibs.Rt.DiffL
import PyLean.TextLibs.Dom.DiffBuilder
import PyLean.TextLibs.Dom.DiffPull
import PyLean.TextLibs.Dom.DiffObj
import PyLean.TextLibs.Dom.MendDiff
import PyLean.TextLibs.Dom.ExpatDiff
import PyLean.TextLibs.Bd.DemoDiff
import PyLean.TextLibs.Pdb.Diff
import PyLean.TextLibs.Pyd.Diff
import PyLean.TextLibs.EtC.MoreDiff
import PyLean.TextLibs.Ut.Diff
import PyLean.TextLibs.Sl.Diff
import PyLean.TextLibs.Hs.Diff
import PyLean.TextLibs.Tm.Diff
import PyLean.TextLibs.Fi.Diff
import PyLean.TextLibs.Sk.Diff
import PyLean.TextLibs.Wh.Diff
import PyLean.TextLibs.Ha.Diff
import PyLean.TextLibs.Sm.Diff
import PyLean.TextLibs.Os.Diff
import PyLean.TextLibs.Xr.Diff
import PyLean.TextLibs.Xs.Diff
import PyLean.TextLibs.Im.Diff
import PyLean.TextLibs.Po.Diff
import PyLean.TextLibs.Ft.Diff
import PyLean.TextLibs.Sv.Diff
import PyLean.TextLibs.Sx.Diff
import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Sc.Diff
import PyLean.TextLibs.Gw.Diff
import PyLean.TextLibs.Tn.Diff
import PyLean.TextLibs.Bw.Diff
import PyLean.TextLibs.Mp.Diff
import PyLean.TextLibs.Rt.DiffM
import PyLean.TextLibs.Wv.Diff
import PyLean.TextLibs.Lc.Diff
import PyLean.TextLibs.Cm.Diff
import PyLean.TextLibs.Za.Diff
import PyLean.TextLibs.Zf.Diff
import PyLean.TextLibs.Zm.Diff
import PyLean.TextLibs.Gz.Diff
import PyLean.TextLibs.Ta.ProcDiff
import PyLean.TextLibs.Tar.PutDiff
import PyLean.TextLibs.Mb.SingleDiff
import PyLean.TextLibs.Mb.MaildirDiff
import PyLean.TextLibs.Mb.MhDiff
import PyLean.TextLibs.Mb.Diff
import PyLean.TextLibs.Zp.Diff
import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Pl.Diff
import PyLean.TextLibs.Pl.GlobDiff
import PyLean.TextLibs.Op.Diff
import PyLean.TextLibs.Lg.Diff
import PyLean.TextLibs.Lh.Diff
import PyLean.TextLibs.Lf.Diff
import PyLean.TextLibs.EtC.Diff
import PyLean.TextLibs.Et.Diff
import PyLean.TextLibs.Tf.Diff
import PyLean.TextLibs.PathDiff
import PyLean.TextLibs.ShlexDiff
import PyLean.TextLibs.TextwrapDiff
import PyLean.TextLibs.QuopriDiff
import PyLean.TextLibs.HtmlDiff
import PyLean.TextLibs.DifflibDiff
import PyLean.TextLibs.EtreeDiff
import PyLean.TextLibs.UrlDiff
import PyLean.TextLibs.TomlDiff
import PyLean.TextLibs.Fs.Diff
import PyLean.TextLibs.EmailFoldDiff
import PyLean.TextLibs.EmailAccDiff
import PyLean.TextLibs.PlistDiff
import PyLean.TextLibs.SimpleQueueDiff
import PyLean.TextLibs.FnmatchDiff
import PyLean.TextLibs.GlobDiff
import PyLean.TextLibs.StringModDiff
import PyLean.TextLibs.MainDiff
import PyLean.TextLibs.EtreeSetstateDiff
import PyLean.TextLibs.Dt.Diff

/-! Differential-testing handler for `textlibs` cases (`"mod": "textlibs"`).
The function name's prefix (`struct.`, `binascii.`, ...) selects the sub-handler. -/

namespace PyLean.TextLibs

open Lean PyLean PyLean.Diff

def run (fn : String) (j : Json) : Except String Json :=
  if let some r := runMain fn j then r
  else if fn.startsWith "struct." then Struct.run fn j
  else if fn.startsWith "binascii." || fn.startsWith "base64." then Binascii.run fn j
  else if fn.startsWith "csv." then Csv.run fn j
  else if fn.startsWith "re." then Re.run fn j
  else if fn.startsWith "reany." then ReAny.runAny fn j
  else if fn.startsWith "genericpath." then Gp.run fn j
  else if fn.startsWith "puny." then Pun.run fn j
  else if fn.startsWith "idna." then Idn.run fn j
  else if fn.startsWith "cookies." then Ck.run fn j
  else if fn.startsWith "zipglob." then Zg.run fn j
  else if fn.startsWith "emp." then Em.Pt.run fn j
  else if fn.startsWith "emh." then Email.runHv fn j
  else if fn.startsWith "em." then Em.run fn j
  else if fn.startsWith "hp." then Hp.run fn j
  else if fn.startsWith "pp." then Pp.run fn j
  else if fn.startsWith "tb." then Tb.run fn j
  else if fn.startsWith "fc." then Fc.run fn j
  else if fn.startsWith "ws." then Ws.run fn j
  else if fn.startsWith "rt." then Rt.run fn j
  else if fn.startsWith "rtv." then Rt.runV fn j
  else if fn.startsWith "rtx." then Rt.runX fn j
  else if fn.startsWith "rty." then Rt.runY fn j
  else if fn.startsWith "dom.obj" then Dom.Easy.runObj j
  else if fn.startsWith "dom." then Dom.run fn j
  else if fn.startsWith "li." then Rt.Li.run fn j
  else if fn.startsWith "rtw." then Rt.runWeak fn j
  else if fn.startsWith "rta." then Rt.runAddr fn j
  else if fn.startsWith "sh." then Sh.run fn j
  else if fn == "fs.run" then Fs.run j
  else if fn.startsWith "plg." then PlGlob.runG j
  else if fn.startsWith "pl." then Pl.run fn j
  else if fn.startsWith "op." then Op.run fn j
  else if fn.startsWith "lg." then Lg.run fn j
  else if fn.startsWith "lh." then Lh.run fn j
  else if fn.startsWith "lf." then Lf.run fn j
  else if fn.startsWith "et." then Et.run fn j
  else if fn.startsWith "etc." then EtC.run fn j
  else if fn.startsWith "ut." then Pdb.Out.Dt.Ut.run fn j
  else if fn.startsWith "smtp." then Pdb.Out.Dt.Ut.Sl.run fn j
  else if fn.startsWith "httpd." then Pdb.Out.Dt.Ut.Sl.Hs.run fn j
  else if fn.startsWith "tracemalloc." then Pdb.Out.Dt.Ut.Sl.Tm.run fn j
  else if fn.startsWith "fileinput." then Pdb.Out.Dt.Ut.Sl.Fi.run fn j
  else if fn.startsWith "socket." then Pdb.Out.Dt.Ut.Sl.Sk.run fn j
  else if fn == "mpheap.run" then Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha.run j
  else if fn == "mpshlist.run" then Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm.run j
  else if fn.startsWith "wsgiref." then Pdb.Out.Dt.Ut.Sl.Sk.Wh.run fn j
  else if fn.startsWith "etcm." then EtC.More.run fn j
  else if fn.startsWith "tf." then Tf.run fn j
  else if fn.startsWith "wv." then Wv.run fn j
  else if fn.startsWith "lc." then Lc.run fn j
  else if fn.startsWith "cm." then Cm.run fn j
  else if fn.startsWith "za." then Za.run fn j
  else if fn.startsWith "zf." then Zf.run fn j
  else if fn.startsWith "zm." then Zm.run fn j
  else if fn.startsWith "gz." then Gz.run fn j
  else if fn.startsWith "dommend." then Dom.Mend.run fn j
  else if fn.startsWith "xb." then Dom.Xb.run' fn j
  else if fn.startsWith "pdb." then Pdb.run fn j
  else if fn.startsWith "pyd." then Pdb.Out.Dt.Pd.run fn j
  else if fn.startsWith "os." then Pdb.Out.Dt.Pd.Os.run fn j
  else if fn.startsWith "xr." then Pdb.Out.Dt.Pd.Xr.run fn j
  else if fn.startsWith "xs." then Pdb.Out.Dt.Pd.Xr.Xs.run fn j
  else if fn.startsWith "im." then Pdb.Out.Dt.Pd.Xr.Im.run fn j
  else if fn.startsWith "po." then Pdb.Out.Dt.Pd.Xr.Im.Po.run fn j
  else if fn.startsWith "ft." then Pdb.Out.Dt.Pd.Xr.Im.Ft.run fn j
  else if fn.startsWith "sv." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv.run fn j
  else if fn.startsWith "sx." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.run fn j
  else if fn.startsWith "pm." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.run fn j
  else if fn.startsWith "sc." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc.run fn j
  else if fn.startsWith "gw." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw.run fn j
  else if fn.startsWith "tn." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn.run fn j
  else if fn.startsWith "bw." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw.run fn j
  else if fn.startsWith "mp." then Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.run fn j
  else if fn.startsWith "dt." then Pdb.Out.Dt.run fn j
  else if fn.startsWith "bd." then Bd.Demo.run fn j
  else if fn.startsWith "domb." then Dom.Bld.run fn j
  else if fn.startsWith "domp." then Dom.Pull.run fn j
  else if fn.startsWith "lm." then Rt.Lm.run fn j
  else if fn.startsWith "tar." then Ta.run fn j
  else if fn.startsWith "tarf." then Taf.run fn j
  else if fn == "mb.msg" then Mb.runMsg j
  else if fn == "mb.box" then Mb.runBox j
  else if fn == "mb.sf" then Mb.runSf j
  else if fn == "mb.md" then Mb.Md.runMd j
  else if fn == "mb.mh" then Mb.Mh.runMh j
  else if fn.startsWith "mb." then Mb.run fn j
  else if fn.startsWith "tarx." then Taf.runX fn j
  else if fn.startsWith "tari." then Ta.irun fn j
  else if fn.startsWith "tarh." then return Lean.Json.mkObj [("ok", ← Ta.hrun fn j)]
  else if fn.startsWith "tarp." then return Lean.Json.mkObj [("ok", ← Ta.prun fn j)]
  else if fn.startsWith "chs." then Chs.Diff.run fn j
  else if fn.startsWith "chp." then Chs.Diff.runPlain fn j
  else if fn.startsWith "uuc." then Uuc.run fn j
  else if fn.startsWith "zp." then Zp.run fn j
  else if fn.startsWith "path." then Path.run fn j
  else if fn.startsWith "shlex." then Shlex.run fn j
  else if fn.startsWith "textwrap." then Textwrap.run fn j
  else if fn.startsWith "quopri." then Quopri.run fn j
  else if fn.startsWith "html." then Html.run fn j
  else if fn.startsWith "difflib." then Difflib.run fn j
  else if fn.startsWith "etree." then Etree.run fn j
  else if fn == "etreeset" then Setstate.run j
  else if fn.startsWith "etreepath." then Etree.pathRun fn j
  else if fn.startsWith "etreeattrib." then Etree.attribRun j
  else if fn.startsWith "etreecopy." then Etree.copyRun j
  else if fn.startsWith "url." then Url.run fn j
  else if fn.startsWith "toml." then Toml.run fn j
  else if fn.startsWith "email." then Email.run fn j
  else if fn.startsWith "emailfr." then Email.runFrames j
  else if fn.startsWith "emailmp." then Email.runMp j
  else if fn.startsWith "emailacc." then Email.runAcc fn j
  else if fn.startsWith "emr." then Email.runRefoldAny fn j
  else if fn.startsWith "emailfold." then Email.runFold fn j
  else if fn.startsWith "plist." then Plist.run fn j
  else if fn.startsWith "sq." then SQ.run fn j
  else if fn.startsWith "fnmatch." then Fnmatch.run fn j
  else if fn.startsWith "glob." then Glob.run fn j
  else if fn.startsWith "string." then StringMod.run fn j
  else throw s!"unknown fn {fn}"

def handler : Handler := fun fn j => some (run fn j)

end PyLean.TextLibs
