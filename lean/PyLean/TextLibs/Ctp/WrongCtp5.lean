import PyLean.TextLibs.Ctp.WrongCtp

/-! Lib/ctypes/__init__.py: wrong functions that the laws of Ctp/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The text of wide characters -/
theorem ctpString_wrong3 : ¬Law (CtpString) (fun a => ctpWstring a) := refutedBy ctpString_iff (.obj 5, none) ctpW
/-- The memory is read only by default. -/
theorem ctpView_wrong1 : ¬Law (CtpView) (fun a => ctpView (a.1, a.2.1, some (.bool true))) := refutedBy ctpView_iff (.obj 5, .int 3, none) ctpW
/-- readonly is not made a bool. -/
theorem ctpView_wrong2 : ¬Law (CtpView) (fun a => fn "_memoryview_at" [a.1, a.2.1, a.2.2.getD .none]) := refutedBy ctpView_iff (.obj 5, .int 3, some (.int 7)) ctpW
theorem ctpView_wrong3 : ¬Law (CtpView) (fun a => ctpView (a.1, .int (-1), a.2.2)) := refutedBy ctpView_iff (.obj 5, .int 3, none) ctpW
theorem ctpWstring_wrong1 : ¬Law (CtpWstring) (fun a => ctpWstring (a.1, some (.int 0))) := refutedBy ctpWstring_iff (.obj 5, none) ctpW
theorem ctpWstring_wrong2 : ¬Law (CtpWstring) (fun a => ctpWstring (a.1, none)) := refutedBy ctpWstring_iff (.obj 5, some (.int 3)) ctpW
/-- The text of bytes -/
theorem ctpWstring_wrong3 : ¬Law (CtpWstring) (fun a => ctpString a) := refutedBy ctpWstring_iff (.obj 5, none) ctpW
/-- There is no warning. -/
theorem ctpModule_wrong1 : ¬Law (CtpModule) (fun a => return st "1.1.0") := refutedBy ctpModule_iff (st "__version__") ctpW
/-- The release that the warning names is another. -/
theorem ctpModule_wrong2 : ¬Law (CtpModule) (fun a => (do let _ ← fn "warnings._deprecated" [st "__version__"] [(cs "remove", V.list [.int 3, .int 19])]; return st "1.1.0")) := refutedBy ctpModule_iff (st "__version__") ctpW
theorem ctpModule_wrong3 : ¬Law (CtpModule) (fun a => fail (builtinX "AttributeError" [] (cs "module 'ctypes' has no attribute 'x'"))) := refutedBy ctpModule_iff (st "y") ctpW
theorem ctpModule_wrong4 : ¬Law (CtpModule) (fun a => (do let _ ← fn "warnings._deprecated" [st "__version__"] [(cs "remove", V.list [.int 3, .int 20])]; return st "1.2.0")) := refutedBy ctpModule_iff (st "__version__") ctpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
