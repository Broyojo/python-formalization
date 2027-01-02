import PyLean.Registry
import PyLean.CoreLibs.Diff
import PyLean.CoreLibs.Coll
import PyLean.CoreLibs.CollAbc
import PyLean.CoreLibs.Functools
import PyLean.CoreLibs.Operator
import PyLean.CoreLibs.EnumDC
import PyLean.CoreLibs.Misc
import PyLean.CoreLibs.CalStat
import PyLean.CoreLibs.Rand
import PyLean.CoreLibs.Warn
import PyLean.CoreLibs.CBisect
import PyLean.CoreLibs.GetoptObj
import PyLean.CoreLibs.Colorsys
import PyLean.CoreLibs.SecretsLib
import PyLean.CoreLibs.StatLib
import PyLean.CoreLibs.Reprlib
import PyLean.CoreLibs.GettextMod
import PyLean.CoreLibs.MimeMod
import PyLean.CoreLibs.LineMod
import PyLean.CoreLibs.NetrcMod
import PyLean.CoreLibs.UuidMod
import PyLean.CoreLibs.ConfigMod
import PyLean.CoreLibs.ArgMod
import PyLean.CoreLibs.HttpMod
import PyLean.CoreLibs.InspectMod
import PyLean.CoreLibs.DisMod
import PyLean.CoreLibs.TypingMod
import PyLean.CoreLibs.AnnotLib
import PyLean.CoreLibs.EmailMod
import PyLean.CoreLibs.EmailRest
import PyLean.CoreLibs.SelectMod
import PyLean.CoreLibs.SockServMod
import PyLean.CoreLibs.ThreadMod
import PyLean.CoreLibs.FutMod
import PyLean.CoreLibs.NetMod
import PyLean.CoreLibs.ValMod
import PyLean.CoreLibs.Blt
import PyLean.CoreLibs.Mobj
import PyLean.CoreLibs.Dsc
import PyLean.CoreLibs.Fnc
import PyLean.CoreLibs.Hamt
import PyLean.CoreLibs.Cvar
import PyLean.CoreLibs.Wkr
import PyLean.CoreLibs.Uni
import PyLean.CoreLibs.Gal
import PyLean.CoreLibs.Sml
import PyLean.CoreLibs.Cll
import PyLean.CoreLibs.Tva
import PyLean.CoreLibs.Tal
import PyLean.CoreLibs.Osv
import PyLean.CoreLibs.Oat
import PyLean.CoreLibs.Exs
import PyLean.CoreLibs.Exm
import PyLean.CoreLibs.Unr
import PyLean.CoreLibs.Syn
import PyLean.CoreLibs.Tbo
import PyLean.CoreLibs.Tbp
import PyLean.CoreLibs.Tbd
import PyLean.CoreLibs.Gta
import PyLean.CoreLibs.Gkw
import PyLean.CoreLibs.Smb
import PyLean.CoreLibs.Msp
import PyLean.CoreLibs.Bvl
import PyLean.CoreLibs.Flp
import PyLean.CoreLibs.Frm
import PyLean.CoreLibs.Mdf
import PyLean.CoreLibs.Gcl
import PyLean.CoreLibs.Slt
import PyLean.CoreLibs.Mnw
import PyLean.CoreLibs.Lct
import PyLean.CoreLibs.Ckc
import PyLean.CoreLibs.Cwx
import PyLean.CoreLibs.Cln
import PyLean.CoreLibs.Ccd
import PyLean.CoreLibs.Cst
import PyLean.CoreLibs.Cin
import PyLean.CoreLibs.Cmk
import PyLean.CoreLibs.Cnw
import PyLean.CoreLibs.Cdl
import PyLean.CoreLibs.Sya
import PyLean.CoreLibs.Syh
import PyLean.CoreLibs.Syg
import PyLean.CoreLibs.Syw
import PyLean.CoreLibs.Syo
import PyLean.CoreLibs.Sau
import PyLean.CoreLibs.Stf
import PyLean.CoreLibs.Sfr
import PyLean.CoreLibs.Sqa
import PyLean.CoreLibs.Sag
import PyLean.CoreLibs.Sin
import PyLean.CoreLibs.Imd
import PyLean.CoreLibs.Imw
import PyLean.CoreLibs.Imf
import PyLean.CoreLibs.Ime
import PyLean.CoreLibs.Imr
import PyLean.CoreLibs.Iml
import PyLean.CoreLibs.Imx
import PyLean.CoreLibs.Imt
import PyLean.CoreLibs.Ilz
import PyLean.CoreLibs.Ibx
import PyLean.CoreLibs.Ixc
import PyLean.CoreLibs.Irx
import PyLean.CoreLibs.Itl
import PyLean.CoreLibs.Idl
import PyLean.CoreLibs.Lzo
import PyLean.CoreLibs.Cht
import PyLean.CoreLibs.Pex
import PyLean.CoreLibs.Rsc
import PyLean.CoreLibs.Rin
import PyLean.CoreLibs.Ptm
import PyLean.CoreLibs.Abq
import PyLean.CoreLibs.Qsm
import PyLean.CoreLibs.Sug
import PyLean.CoreLibs.Pcf
import PyLean.CoreLibs.Thr
import PyLean.CoreLibs.Tlk
import PyLean.CoreLibs.Tlo
import PyLean.CoreLibs.Thn
import PyLean.CoreLibs.Tmf
import PyLean.CoreLibs.Tst
import PyLean.CoreLibs.Tmc
import PyLean.CoreLibs.Tmk
import PyLean.CoreLibs.Sgt
import PyLean.CoreLibs.Sgh
import PyLean.CoreLibs.Lkc
import PyLean.CoreLibs.Ucd
import PyLean.CoreLibs.Ucg
import PyLean.CoreLibs.Ucn
import PyLean.CoreLibs.Ucf
import PyLean.CoreLibs.Una
import PyLean.CoreLibs.Ums
import PyLean.CoreLibs.Mrm
import PyLean.CoreLibs.Mrs
import PyLean.CoreLibs.SubprocMod
import PyLean.CoreLibs.PstatsMod
import PyLean.CoreLibs.ProfMod
import PyLean.CoreLibs.TraceMod
import PyLean.CoreLibs.SymMod
import PyLean.CoreLibs.LsprofMod
import PyLean.CoreLibs.Easy

/-!
Core libraries, CPython 3.15.2. One area per group of source files:
* `Coll`: Lib/collections/__init__.py (everything except OrderedDict)
* `CollAbc`: Lib/_collections_abc.py, Lib/collections/abc.py
* `Functools`: Lib/functools.py, Modules/_functoolsmodule.c
* `Operator`: Lib/operator.py, Modules/_operator.c, Lib/copy.py, Lib/abc.py
* `EnumDC`: Lib/enum.py, Lib/dataclasses.py
* `Misc`: Lib/contextlib.py, Lib/numbers.py, Lib/keyword.py, Lib/types.py, Lib/weakref.py, Lib/graphlib.py, Lib/sched.py, Lib/queue.py
* `CalStat`: Lib/calendar.py, Lib/statistics.py
* `Rand`: Lib/random.py, Modules/_randommodule.c
* `Warn`: Python/_warnings.c, Lib/_py_warnings.py (`warn_explicit`)
* `CBisect`: Modules/_bisectmodule.c on arbitrary objects
* `GetoptObj`: Lib/getopt.py
* `Colorsys`: Lib/colorsys.py
* `SecretsLib`: Lib/secrets.py
* `StatLib`: Lib/stat.py
* `Reprlib`: Lib/reprlib.py
* `GettextMod`: Lib/gettext.py
* `MimeMod`: Lib/mimetypes.py
* `LineMod`: Lib/linecache.py
* `NetrcMod`: Lib/netrc.py
* `UuidMod`: Lib/uuid.py
* `ConfigMod`: Lib/configparser.py
* `ArgMod`: Lib/argparse.py
* `HttpMod`: Lib/http/client.py
* `InspectMod`: Lib/inspect.py
* `DisMod`: Lib/dis.py
* `TypingMod`: Lib/typing.py
* `AnnotLib`: Lib/annotationlib.py
* `EmailMod`: Lib/email/_policybase.py, policy.py, message.py, feedparser.py, generator.py
* `EmailRest`: the other files of Lib/email
* `SubprocMod`: Lib/subprocess.py on POSIX
* `PstatsMod`: Lib/pstats.py
* `ProfMod`: Lib/profile.py, Lib/profiling/tracing/__init__.py and _utils.py
* `TraceMod`: Lib/trace.py
* `SymMod`: Lib/symtable.py
* `LsprofMod`: Modules/_lsprof.c
* `SelectMod`: Lib/selectors.py
* `Easy`: functions with a small body, of 49 files of Lib/ and 24 C files
-/

namespace PyLean.CoreLibs

open PyLean.Registry

def entries : List Entry :=
  Coll.entries ++
  CollAbc.entries ++
  Functools.entries ++
  Operator.entries ++
  EnumDC.entries ++
  Misc.entries ++
  CalStat.entries ++
  Rand.entries ++
  Warn.entries ++
  CBisect.entries ++
  GetoptObj.entries ++
  Colorsys.entries ++
  SecretsLib.entries ++
  StatLib.entries ++
  Reprlib.entries ++
  GettextMod.entries ++
  MimeMod.entries ++
  LineMod.entries ++
  NetrcMod.entries ++
  UuidMod.entries ++
  ConfigMod.entries ++
  ArgMod.entries ++
  HttpMod.entries ++
  InspectMod.entries ++
  DisMod.entries ++
  TypingMod.entries ++
  AnnotLib.entries ++
  EmailMod.entries ++
  EmailRest.entries ++
  SubprocMod.entries ++ PstatsMod.entries ++ ProfMod.entries ++ TraceMod.entries ++ SymMod.entries ++ LsprofMod.entries ++ SelectMod.entries ++ SockServMod.entries ++ ThreadMod.entries ++ FutMod.entries ++ NetMod.entries ++ ValMod.entries ++
  Easy.entries ++ Blt.entries ++ Mobj.entries ++ Dsc.entries ++ Fnc.entries ++ Hamt.entries ++ Cvar.entries ++ Wkr.entries ++ Uni.entries ++ Gal.entries ++ Sml.entries ++ Cll.entries ++ Tva.entries ++ Tal.entries ++ Osv.entries ++ Oat.entries ++ Exs.entries ++ Exm.entries ++ Unr.entries ++ Syn.entries ++ Tbo.entries ++ Tbp.entries ++ Tbd.entries ++ Gta.entries ++ Gkw.entries ++ Smb.entries ++ Msp.entries ++ Bvl.entries ++ Flp.entries ++ Frm.entries ++ Mdf.entries ++ Gcl.entries ++ Slt.entries ++ Mnw.entries ++ Lct.entries ++ Ckc.entries ++ Cwx.entries ++ Cln.entries ++ Ccd.entries ++ Cst.entries ++ Cin.entries ++ Cmk.entries ++ Cnw.entries ++ Cdl.entries ++ Sya.entries ++ Syh.entries ++ Syg.entries ++ Syw.entries ++ Syo.entries ++ Sau.entries ++ Stf.entries ++ Sfr.entries ++ Sqa.entries ++ Sag.entries ++ Sin.entries ++ Imd.entries ++ Imw.entries ++ Imf.entries ++ Ime.entries ++ Imr.entries ++ Iml.entries ++ Imx.entries ++ Imt.entries ++ Ilz.entries ++ Ibx.entries ++ Ixc.entries ++ Irx.entries ++ Itl.entries ++ Idl.entries ++ Lzo.entries ++ Cht.entries ++ Pex.entries ++ Rsc.entries ++ Rin.entries ++ Ptm.entries ++ Abq.entries ++ Qsm.entries ++ Sug.entries ++ Pcf.entries ++ Thr.entries ++ Tlk.entries ++ Tlo.entries ++ Thn.entries ++ Tmf.entries ++ Tst.entries ++ Tmc.entries ++ Tmk.entries ++ Sgt.entries ++ Sgh.entries ++ Lkc.entries ++ Ucd.entries ++ Ucg.entries ++ Ucn.entries ++ Ucf.entries ++ Una.entries ++ Ums.entries ++ Mrm.entries ++ Mrs.entries

end PyLean.CoreLibs
