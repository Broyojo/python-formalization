import PyLean.TextLibs.Hst.WrongHst
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Hst.WrongHst1

/-! Lib/http/__init__.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def HttpStatusMembers : Prop := Law HstStatus hstStatus ∧ Law HstInformational hstInformational ∧ Law HstSuccess hstSuccess ∧ Law HstRedirection hstRedirection ∧ Law HstClient hstClient ∧ Law HstServer hstServer
theorem httpStatusMembers : HttpStatusMembers := ⟨law hstStatus_iff, law hstInformational_iff, law hstSuccess_iff, law hstRedirection_iff, law hstClient_iff, law hstServer_iff⟩
def HttpMethodMembers : Prop := Law HstMethod hstMethod ∧ Law HstRepr hstRepr
theorem httpMethodMembers : HttpMethodMembers := ⟨law hstMethod_iff, law hstRepr_iff⟩

def hstFrame : String := " Limits that all entries of this file share: the class, int.__new__() and str.__new__() and the object that these give are of the outside. The tables of the codes and methods are data and not in these laws. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Where a parameter is left out, the law has the default. `None.` at the end of a sentence says what the function gives. "
def hstTried : String := " Difftest: difftest/textlibs_sitecodehash.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def hstEntries : List Entry := [
  { id := "http-status", pyFile := "Lib/http/__init__.py", pyFns := ["HTTPStatus.__new__", "HTTPStatus.is_informational", "HTTPStatus.is_success", "HTTPStatus.is_redirection", "HTTPStatus.is_client_error", "HTTPStatus.is_server_error"]
    statement := "HTTPStatus.__new__(cls, value, phrase, description=''): obj = int.__new__(cls, value); then obj._value_ = value, obj.phrase = phrase and obj.description = description; obj is the answer. For a member with the number n: is_informational is 100 <= n <= 199, is_success 200 <= n <= 299, is_redirection 300 <= n <= 399, is_client_error 400 <= n <= 499 and is_server_error 500 <= n <= 599, each of them True or False."
    source := "Lib/http/__init__.py:26-51", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.HttpStatusMembers, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.httpStatusMembers
    notes := "Hst/Model.lean. Once the class is made, enum has put its own __new__ in the place of this one, which is kept as _new_member_ and makes the members. A subclass of int that compares in its own way is not covered. Wrong functions refuted (Hst/WrongHst1.lean): hstStatus_wrong1 to 4, hstInformational_wrong1 to 3, hstSuccess_wrong1 to 3, hstRedirection_wrong1 to 3, hstClient_wrong1 to 3, hstServer_wrong1 to 3." ++ utFrame ++ whFrame ++ hstFrame ++ hstTried },
  { id := "http-method", pyFile := "Lib/http/__init__.py", pyFns := ["HTTPMethod.__new__", "HTTPMethod.__repr__"]
    statement := "HTTPMethod.__new__(cls, value, description): obj = str.__new__(cls, value); then obj._value_ = value and obj.description = description; obj is the answer. HTTPMethod.__repr__(self): '<CLASS.NAME>' with str() of self.__class__.__name__ and of self._name_."
    source := "Lib/http/__init__.py:196-203", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.HttpMethodMembers, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.httpMethodMembers
    notes := "Hst/Model.lean. Wrong functions refuted (Hst/WrongHst1.lean): hstMethod_wrong1 to 3, hstRepr_wrong1 to 3." ++ utFrame ++ whFrame ++ hstFrame ++ hstTried }
]
end PyLean.TextLibs
