import PyLean.CoreLibs.EmailMod.MsgTwo

/-! What the functions of Lib/email/message.py:418-983 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (while_is)
open PyLean.TextLibs.Op (over over_is over_congr Over fmt join OneOf oneOf_is)
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- A method of the policy that the message has now, with two arguments -/
abbrev ByPolicyIs (h : O → U → Prop) (m : String) (self a b : O) (s : U) (k : O → U → Prop) : Prop := after p := W.attr "policy" self; Go h (W.call m [p, a, b]) s k
theorem byPolicy_is {h : O → U → Prop} {m : String} {x a b : O} {s : U} {k : O → U → Prop} : Tries (byPolicy W m x a b s) k h ↔ ByPolicyIs W h m x a b s k := by part_e byPolicy ByPolicyIs []

/-! ### The headers as a mapping -/

/-- The number of all headers, repeated names included -/
def MsgLenIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_headers" self; after n := W.num "len(_)" [l]; gives (W.int n)
theorem msgLen_only : Only (fun a s R => MsgLenIs W a s (Ret R) (Err R)) (msgLen W) := by same_e msgLen MsgLenIs []
/-- What `get` gives for the name alone; so None, not KeyError, for a name that is not there. -/
def MsgGetitemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.get(_)" [a.1, a.2]) s k
theorem msgGetitem_only : Only (fun a s R => MsgGetitemIs W a s (Ret R) (Err R)) (msgGetitem W) := by same_e msgGetitem MsgGetitemIs []
/-- The headers are counted whose name is the same in lower case, and at the one that makes the number reach `max` a ValueError is raised, with `max` and the name as it was given. -/
def CountNamesIs (h : O → U → Prop) (n : Nat) (self name max : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.call "_.lower()" [name]; after hs := W.attr "_headers" self;
  OverP W h n hs (0 : Int) (fun c p s k => with b := (LowerIs W h p.1) l; if b = false then gives c else
    after b := W.test "_ >= _" [W.int (c + 1), max]; if b = true then (after m := W.call "_.format(_, _)" [W.s "There may be at most {} {} headers in a message", max, name]; h (W.exc "ValueError" [m]) s) else gives (c + 1)) s fun _ s => gives ()
theorem countNames_is {h : O → U → Prop} {n : Nat} {x a m : O} {s : U} {k : Unit → U → Prop} : Tries (countNames W n x a m s) k h ↔ CountNamesIs W h n x a m s k := by part_e countNames CountNamesIs []
/-- The policy says how many headers of the name there may be (`header_max_count`); if that is true they are counted, as said below. Then what `header_store_parse` of the policy gives for name and value is appended to the headers. No header is replaced. -/
def MsgSetitemIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let store (s : U) : Prop := after l := W.attr "_headers" a.1; with p := (ByPolicyIs W h "_.header_store_parse(_, _)" a.1 a.2.1) a.2.2; then! W.call "_.append(_)" [l, p]; gives ()
  after p := W.attr "policy" a.1; after m := W.call "_.header_max_count(_)" [p, a.2.1]; after b := W.truth m; if b = true then CountNamesIs W h n a.1 a.2.1 m s fun _ s => store s else store s
theorem msgSetitem_only (n : Nat) : Only (fun a s R => MsgSetitemIs W n a s (Ret R) (Err R)) (msgSetitem W n) := by same_e msgSetitem MsgSetitemIs [byPolicy_is, countNames_is]
/-- The headers become a new list of those, in their order, whose name in lower case differs from the given one in lower case. A name that is not there is no error. -/
def MsgDelitemIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.lower()" [a.2]; after hs := W.attr "_headers" a.1;
  OverP W h n hs [] (fun r p s k => after x := W.call "_.lower()" [p.1]; after b := W.test "_ != _" [x, l]; if b = true then gives (r ++ [W.tup [p.1, p.2]]) else gives r) s fun r s => put "_headers" a.1 (W.lst r); gives ()
theorem msgDelitem_only (n : Nat) : Only (fun a s R => MsgDelitemIs W n a s (Ret R) (Err R)) (msgDelitem W n) := by same_e msgDelitem MsgDelitemIs []
/-- True at the first header whose name is the same in lower case, False if there is none -/
def MsgContainsIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.lower()" [a.2]; after hs := W.attr "_headers" a.1;
  OverEP W h n hs () (fun _ p s k => after x := W.call "_.lower()" [p.1]; after b := W.test "_ == _" [l, x]; if b = true then gives (.inr (W.bool true)) else gives (.inl ())) (fun _ => W.bool false) s k
theorem msgContains_only (n : Nat) : Only (fun a s R => MsgContainsIs W n a s (Ret R) (Err R)) (msgContains W n) := by same_e msgContains MsgContainsIs []
/-- A generator: the name of each header, one after the other, repeated names included; the next header is asked for when the caller goes on. -/
def MsgIterIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after hs := W.attr "_headers" self; OverP W h n hs () (fun _ p s k => then! W.call "yield _" [p.1]; gives ()) s k
theorem msgIter_only (n : Nat) : Only (fun a s R => MsgIterIs W n a s (Ret R) (Err R)) (msgIter W n) := by same_e msgIter MsgIterIs []
/-- A new list with the name of each header, in order -/
def MsgKeysIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after hs := W.attr "_headers" self; OverP W h n hs [] (fun l p s k => gives (l ++ [p.1])) s fun l s => gives (W.lst l)
theorem msgKeys_only (n : Nat) : Only (fun a s R => MsgKeysIs W n a s (Ret R) (Err R)) (msgKeys W n) := by same_e msgKeys MsgKeysIs [eachHeader]
/-- A new list with what `header_fetch_parse` of the policy gives for each header, in order; the policy is read for each -/
def MsgValuesIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after hs := W.attr "_headers" self; OverP W h n hs [] (fun l p s k => with v := (ByPolicyIs W h "_.header_fetch_parse(_, _)" self p.1) p.2; gives (l ++ [v])) s fun l s => gives (W.lst l)
theorem msgValues_only (n : Nat) : Only (fun a s R => MsgValuesIs W n a s (Ret R) (Err R)) (msgValues W n) := by same_e msgValues MsgValuesIs [eachHeader, byPolicy_is]
/-- The same with pairs of the name and that value -/
def MsgItemsIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after hs := W.attr "_headers" self; OverP W h n hs [] (fun l p s k => with v := (ByPolicyIs W h "_.header_fetch_parse(_, _)" self p.1) p.2; gives (l ++ [W.tup [p.1, v]])) s fun l s => gives (W.lst l)
theorem msgItems_only (n : Nat) : Only (fun a s R => MsgItemsIs W n a s (Ret R) (Err R)) (msgItems W n) := by same_e msgItems MsgItemsIs [eachHeader, byPolicy_is]
/-- For the first header whose name is the same in lower case, what `header_fetch_parse` of the policy gives for its own name and value; `failobj`, or None if it is left out, if there is none -/
def MsgGetIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.lower()" [a.2.1]; after hs := W.attr "_headers" a.1;
  OverEP W h n hs () (fun _ p s k => with b := (LowerIs W h p.1) l; if b = true then (with v := (ByPolicyIs W h "_.header_fetch_parse(_, _)" a.1 p.1) p.2; gives (.inr v)) else gives (.inl ())) (fun _ => a.2.2.getD W.none) s k
theorem msgGet_only (n : Nat) : Only (fun a s R => MsgGetIs W n a s (Ret R) (Err R)) (msgGet W n) := by same_e msgGet MsgGetIs [byPolicy_is]
/-- The pair of name and value is appended to the headers as it is. The policy is not asked. -/
def SetRawIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_headers" a.1; then! W.call "_.append(_)" [l, W.tup [a.2.1, a.2.2]]; gives ()
theorem setRaw_only : Only (fun a s R => SetRawIs W a s (Ret R) (Err R)) (setRaw W) := by same_e setRaw SetRawIs []
/-- An iterator of a copy of the list of headers, made now -/
def RawItemsIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_headers" self; after c := W.call "_.copy()" [l]; Go h (W.call "iter(_)" [c]) s k
theorem rawItems_only : Only (fun a s R => RawItemsIs W a s (Ret R) (Err R)) (rawItems W) := by same_e rawItems RawItemsIs []
/-- A new list with what `header_fetch_parse` gives for each header whose name is the same in lower case, in order; if there is none, `failobj`, or None if it is left out -/
def GetAllIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.lower()" [a.2.1]; after hs := W.attr "_headers" a.1;
  OverP W h n hs [] (fun r p s k => with b := (LowerIs W h p.1) l; if b = true then (with v := (ByPolicyIs W h "_.header_fetch_parse(_, _)" a.1 p.1) p.2; gives (r ++ [v])) else gives r) s fun r s =>
  gives (if r.isEmpty = true then a.2.2.getD W.none else W.lst r)
theorem getAll_only (n : Nat) : Only (fun a s R => GetAllIs W n a s (Ret R) (Err R)) (getAll W n) := by same_e getAll GetAllIs [byPolicy_is]
/-- The value, unless it is None, and then each parameter, in the order of the call, are joined by `; ` and set as a header by `self[name] = ...`. A parameter is its name with `-` for each `_`; if its value is not None, `_formatparam` of that and the value. -/
def AddHeaderIs (a : O × O × O × List (O × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun l p s k => after x := W.call "_.replace(_, _)" [p.1, W.s "_", W.s "-"]; if W.isNone p.2 = true then gives (l ++ [x]) else after t := W.call "_formatparam(_, _)" [x, p.2]; gives (l ++ [t])) a.2.2.2 [] s fun l s =>
  after t := W.call "_.join(_)" [W.s "; ", W.lst (if W.isNone a.2.2.1 = true then l else a.2.2.1 :: l)]; then! W.call "_[_] = _" [a.1, a.2.1, t]; gives ()
theorem addHeader_only : Only (fun a s R => AddHeaderIs W a s (Ret R) (Err R)) (addHeader W) := by same_e addHeader AddHeaderIs []
/-- The first header whose name is the same in lower case is replaced, at its place in the list that the message has then, by what `header_store_parse` of the policy gives for the name that it has and the new value. No other header is touched. KeyError with the name in lower case if there is none among the first as many as there were at the start. -/
def ReplaceHeaderIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.lower()" [a.2.1]; after hs := W.attr "_headers" a.1; after len := W.num "len(_)" [hs]; after hs := W.attr "_headers" a.1; after it := W.call "iter(_)" [hs];
  While W h (fun (i : Int) s (k : Int ⊕ Bool → U → Prop) => if i ≥ len then gives (.inr false) else NextOr W h it (fun s => gives (.inr false)) (fun x s =>
      after p := W.pair x; with b := (LowerIs W h p.1) l; if b = true then
        (with v := (ByPolicyIs W h "_.header_store_parse(_, _)" a.1 p.1) a.2.2; after hs := W.attr "_headers" a.1; then! W.call "_[_] = _" [hs, W.int i, v]; gives (.inr true)) else gives (.inl (i + 1))) s) n 0 s fun found s =>
  if found = false then h (W.exc "KeyError" [l]) s else gives ()
theorem replaceHeader_only (n : Nat) : Only (fun a s R => ReplaceHeaderIs W n a s (Ret R) (Err R)) (replaceHeader W n) := by
  same_e replaceHeader ReplaceHeaderIs [byPolicy_is]

/-! ### The content type -/

/-- What `_splitparam` gives first for the value, in lower case -/
abbrev MainValueIs (h : O → U → Prop) (v : O) (s : U) (k : O → U → Prop) : Prop := after p := W.call "_splitparam(_)" [v]; after x := W.call "_[_]" [p, W.int 0]; Go h (W.call "_.lower()" [x]) s k
theorem mainValue_is {h : O → U → Prop} {v : O} {s : U} {k : O → U → Prop} : Tries (mainValue W v s) k h ↔ MainValueIs W h v s k := by part_e mainValue MainValueIs []
/-- Without a header content-type, what `get_default_type` gives. Else the value up to the first `;`, stripped and in lower case; `text/plain` if that has not exactly one `/`. -/
def ContentTypeIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" []; after v := W.call "_.get(_, _)" [self, W.s "content-type", m]; if W.same v m = true then Go h (W.call "_.get_default_type()" [self]) s k else
  with t := (MainValueIs W h) v; after n := W.num "_.count(_)" [t, W.s "/"]; if n = 1 then gives t else gives (W.s "text/plain")
theorem contentType_only : Only (fun a s R => ContentTypeIs W a s (Ret R) (Err R)) (contentType W) := by same_e contentType ContentTypeIs [mainValue_is, ne_eq, ite_not]
/-- `get_content_type()` split at `/`: get_content_maintype gives the first part, get_content_subtype the second. -/
def TypePartIs (i : Int) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "_.get_content_type()" [self]; after l := W.call "_.split(_)" [t, W.s "/"]; Go h (W.call "_[_]" [l, W.int i]) s k
theorem mainType_only : Only (fun a s R => TypePartIs W 0 a s (Ret R) (Err R)) (typePart W 0) := by same_e typePart TypePartIs []
theorem subType_only : Only (fun a s R => TypePartIs W 1 a s (Ret R) (Err R)) (typePart W 1) := by same_e typePart TypePartIs []

/-! ### The parameters -/

/-- The parameter is split at its first `=` into name and value, both stripped; if a ValueError comes up, as it does without a `=`, the name is all of it stripped and the value the empty text. -/
def NameValueIs (h : O → U → Prop) (p : O) (s : U) (k : O → U → Prop) : Prop :=
  let bare := Exc W "ValueError" (fun _ s => after x := W.call "_.strip()" [p]; gives (W.tup [x, W.s ""])) h
  Go bare (W.call "_.split(_, _)" [p, W.s "=", W.int 1]) s fun l s => Go bare (W.pair l) s fun q s => Go bare (W.call "_.strip()" [q.1]) s fun x s => Go bare (W.call "_.strip()" [q.2]) s fun y s => gives (W.tup [x, y])
theorem nameValue_is {h : O → U → Prop} {p : O} {s : U} {k : O → U → Prop} : Tries (nameValue W p s) k h ↔ NameValueIs W h p s k := by part_e nameValue NameValueIs []
/-- Without the header, `failobj`. Else what `utils.decode_params` gives for the list of the names and values of what `_parseparam` finds in the value, the main value first; the quotes stay. -/
def ParamsKeptIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" []; after v := W.call "_.get(_, _)" [a.1, a.2.2, m]; if W.same v m = true then gives a.2.1 else
  after l := W.call "_parseparam(_)" [v]; Over W h n l [] (fun r p s k => NameValueIs W h p s fun x s => gives (r ++ [x])) s fun r s => Go h (W.call "utils.decode_params(_)" [W.lst r]) s k
theorem paramsKept_only (n : Nat) : Only (fun a s R => ParamsKeptIs W n a s (Ret R) (Err R)) (paramsKept W n) := by same_e paramsKept ParamsKeptIs [nameValue_is]
/-- The parameters of the header (content-type if left out) by `_get_params_preserve`; without the header, `failobj`, or None if it is left out. If `unquote` is true, as it is when left out, a new list of pairs with each value through `_unquotevalue`; if not, the list itself. -/
def GetParamsIs (n : Nat) (a : ParamsArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" []; after l := W.call "_._get_params_preserve(_, _)" [a.self, m, a.header.getD (W.s "content-type")]; if W.same l m = true then gives (a.failobj.getD W.none) else
  after b := W.truth (a.unquote.getD (W.bool true)); if b = true then OverP W h n l [] (fun r p s k => after v := W.call "_unquotevalue(_)" [p.2]; gives (r ++ [W.tup [p.1, v]])) s fun r s => gives (W.lst r) else gives l
theorem getParams_only (n : Nat) : Only (fun a s R => GetParamsIs W n a s (Ret R) (Err R)) (getParams W n) := by same_e getParams GetParamsIs []
/-- `failobj` (None if left out) if the header (content-type if left out) is not there. Else the value of the first parameter whose name is the same in lower case, through `_unquotevalue` if `unquote` is true, as it is when left out; `failobj` if there is none. -/
def GetParamIs (n : Nat) (a : O × ParamsArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let hd := a.2.header.getD (W.s "content-type")
  let fo := a.2.failobj.getD W.none
  after b := W.test "_ in _" [hd, a.2.self]; if b = false then gives fo else after l := W.call "_._get_params_preserve(_, _)" [a.2.self, fo, hd];
  OverEP W h n l () (fun _ p s k => after x := W.call "_.lower()" [p.1]; after y := W.call "_.lower()" [a.1]; after b := W.test "_ == _" [x, y]; if b = true then
    (after b := W.truth (a.2.unquote.getD (W.bool true)); if b = true then (after v := W.call "_unquotevalue(_)" [p.2]; gives (.inr v)) else gives (.inr p.2)) else gives (.inl ())) (fun _ => fo) s k
theorem getParam_only (n : Nat) : Only (fun a s R => GetParamIs W n a s (Ret R) (Err R)) (getParam W n) := by same_e getParam GetParamIs []
/-- The new text of the header. A value that is no tuple becomes (charset, language, value) if `charset` is true. The old text is `text/plain` for a header content-type that is not there, else what `get` gives. If `get_param` gives nothing true for the parameter, it is added after `; `, or stands alone if the old text is empty or None. If it does, the text is made
anew of all parameters that `get_params` gives, in order, with the new value for each of that name. Each part is made by `_formatparam` with `requote`. -/
def ParamTextIs (h : O → U → Prop) (n : Nat) (a : SetArgs O) (s : U) (k : O → U → Prop) : Prop :=
  let hd := a.header.getD (W.s "Content-Type")
  let rq := a.requote.getD (W.bool true)
  let main (v old : O) (s : U) : Prop := ask b := "_.get_param(_, header=_)" [a.self, a.param, hd]; if b = false then
      after b := W.truth old; if b = false then Go h (W.call "_formatparam(_, _, _)" [a.param, v, rq]) s k else after p := W.call "_formatparam(_, _, _)" [a.param, v, rq]; Go h (W.call "_.join(_)" [W.s "; ", W.lst [old, p]]) s k
    else after l := W.call "_.get_params(header=_, unquote=_)" [a.self, hd, rq];
      OverP W h n l (W.s "") (fun t p s k => after x := W.call "_.lower()" [p.1]; after y := W.call "_.lower()" [a.param]; after b := W.test "_ == _" [x, y];
        let add (q : O) (s : U) : Prop := after b := W.truth t; if b = false then gives q else Go h (W.call "_.join(_)" [W.s "; ", W.lst [t, q]]) s k
        if b = true then after q := W.call "_formatparam(_, _, _)" [a.param, v, rq]; add q s else after q := W.call "_formatparam(_, _, _)" [p.1, p.2, rq]; add q s) s k
  let old (v : O) (s : U) : Prop :=
    let get (s : U) : Prop := after t := W.call "_.get(_)" [a.self, hd]; main v t s
    after b := W.test "_ in _" [hd, a.self]; if b = false then (with c := (LowerIs W h hd) (W.s "content-type"); if c = true then main v (W.s "text/plain") s else get s) else get s
  after b := W.test "isinstance(_, tuple)" [a.value]; if b = true then old a.value s else after b := W.truth (a.charset.getD W.none); if b = true then old (W.tup [a.charset.getD W.none, a.language.getD (W.s ""), a.value]) s else old a.value s
theorem paramText_is {h : O → U → Prop} {n : Nat} {a : SetArgs O} {s : U} {k : O → U → Prop} : Tries (paramText W n a s) k h ↔ ParamTextIs W h n a s k := by part_e paramText ParamTextIs [addPart, Bool.not_eq_true']
/-- The new text of the header (Content-Type if left out) is made as said below. If it differs from what `get` gives, `replace_header` is called if `replace` is true; if not, as when it is left out, all headers of the name are deleted and one with the text is set at the end. -/
def SetParamIs (n : Nat) (a : SetArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let hd := a.header.getD (W.s "Content-Type")
  ParamTextIs W h n a s fun t s => after o := W.call "_.get(_)" [a.self, hd]; after b := W.test "_ != _" [t, o]; if b = true then
    after b := W.truth (a.replace.getD (W.bool false)); if b = true then then! W.call "_.replace_header(_, _)" [a.self, hd, t]; gives () else
    then! W.call "del _[_]" [a.self, hd]; then! W.call "_[_] = _" [a.self, hd, t]; gives ()
  else gives ()
theorem setParam_only (n : Nat) : Only (fun a s R => SetParamIs W n a s (Ret R) (Err R)) (setParam W n) := by same_e setParam SetParamIs [paramText_is]
/-- Nothing happens without the header (content-type if left out). Else its text is made anew, by `_formatparam` with `requote` (True if left out), of all parameters that `get_params` gives but those of the name, in lower case; if that differs from what `get` gives, all headers of the name are deleted and one with the text is set at the end. -/
def DelParamIs (n : Nat) (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let hd := a.2.2.1.getD (W.s "content-type")
  let rq := a.2.2.2.getD (W.bool true)
  after b := W.test "_ in _" [hd, a.1]; if b = true then
    after l := W.call "_.get_params(header=_, unquote=_)" [a.1, hd, rq];
    OverP W h n l (W.s "") (fun t p s k => after x := W.call "_.lower()" [p.1]; after y := W.call "_.lower()" [a.2.1]; after b := W.test "_ != _" [x, y]; if b = false then gives t else
      after b := W.truth t; if b = false then Go h (W.call "_formatparam(_, _, _)" [p.1, p.2, rq]) s k else after q := W.call "_formatparam(_, _, _)" [p.1, p.2, rq]; Go h (W.call "_.join(_)" [W.s "; ", W.lst [t, q]]) s k) s fun t s =>
    after o := W.call "_.get(_)" [a.1, hd]; after b := W.test "_ != _" [t, o]; if b = true then then! W.call "del _[_]" [a.1, hd]; then! W.call "_[_] = _" [a.1, hd, t]; gives () else gives ()
  else gives ()
theorem delParam_only (n : Nat) : Only (fun a s R => DelParamIs W n a s (Ret R) (Err R)) (delParam W n) := by same_e delParam DelParamIs []
/-- A type that has not exactly one `/` is a ValueError without a text, and nothing changes. For the header content-type, in any case, all headers mime-version are deleted and MIME-Version 1.0 is set. If the header is not there, it is set to the type. If it is, it is deleted and set to the type, and then each of its old parameters but the first (the old
type) is set again by `set_param`, with the header and `requote`. -/
def SetTypeIs (n : Nat) (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let hd := a.2.2.1.getD (W.s "Content-Type")
  let rq := a.2.2.2.getD (W.bool true)
  let main (s : U) : Prop := after b := W.test "_ in _" [hd, a.1]; if b = false then then! W.call "_[_] = _" [a.1, hd, a.2.1]; gives () else
    after l := W.call "_.get_params(header=_, unquote=_)" [a.1, hd, rq]; then! W.call "del _[_]" [a.1, hd]; then! W.call "_[_] = _" [a.1, hd, a.2.1]; after l := W.call "_[_:]" [l, W.int 1];
    OverP W h n l () (fun _ p s k => then! W.call "_.set_param(_, _, _, _)" [a.1, p.1, p.2, hd, rq]; gives ()) s k
  after c := W.num "_.count(_)" [a.2.1, W.s "/"]; if c = 1 then
    with b := (LowerIs W h hd) (W.s "content-type"); if b = true then then! W.call "del _[_]" [a.1, W.s "mime-version"]; then! W.call "_[_] = _" [a.1, W.s "MIME-Version", W.s "1.0"]; main s else main s
  else h (W.exc "ValueError" []) s
theorem setType_only (n : Nat) : Only (fun a s R => SetTypeIs W n a s (Ret R) (Err R)) (setType W n) := by same_e setType SetTypeIs [ne_eq, ite_not]
/-- The parameter `filename` of content-disposition, or, if it is not there, `name` of content-type; through `utils.collapse_rfc2231_value` and stripped. Without both, `failobj`, or None if it is left out. -/
def GetFilenameIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" [];
  let main (f : O) (s : U) : Prop := if W.same f m = true then gives (a.2.getD W.none) else after t := W.call "utils.collapse_rfc2231_value(_)" [f]; Go h (W.call "_.strip()" [t]) s k
  after f := W.call "_.get_param(_, _, _)" [a.1, W.s "filename", m, W.s "content-disposition"]; if W.same f m = true then after f := W.call "_.get_param(_, _, _)" [a.1, W.s "name", m, W.s "content-type"]; main f s else main f s
theorem getFilename_only : Only (fun a s R => GetFilenameIs W a s (Ret R) (Err R)) (getFilename W) := by
  same_e getFilename GetFilenameIs []
/-- The parameter `boundary` of content-type through `utils.collapse_rfc2231_value`, stripped at its right only; `failobj`, or None if it is left out, without it -/
def GetBoundaryIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" []; after b := W.call "_.get_param(_, _)" [a.1, W.s "boundary", m]; if W.same b m = true then gives (a.2.getD W.none) else after t := W.call "utils.collapse_rfc2231_value(_)" [b]; Go h (W.call "_.rstrip()" [t]) s k
theorem getBoundary_only : Only (fun a s R => GetBoundaryIs W a s (Ret R) (Err R)) (getBoundary W) := by same_e getBoundary GetBoundaryIs []
/-- Each parameter named boundary, in any case, becomes `boundary` with the new value in quotes, at its place; if there is none, that comes at the end. All others stay as they are. -/
def WithBoundaryIs (h : O → U → Prop) (n : Nat) (params v : O) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  OverP W h n params ([], false) (fun r p s k => with b := (LowerIs W h p.1) (W.s "boundary"); if b = true then (after q := W.call "_ % _" [W.s "\"%s\"", v]; gives (r.1 ++ [(W.s "boundary", q)], true)) else gives (r.1 ++ [(p.1, p.2)], r.2)) s fun r s =>
  if r.2 = true then gives r.1 else after q := W.call "_ % _" [W.s "\"%s\"", v]; gives (r.1 ++ [(W.s "boundary", q)])
theorem withBoundary_is {h : O → U → Prop} {n : Nat} {p v : O} {s : U} {k : List (O × O) → U → Prop} : Tries (withBoundary W n p v s) k h ↔ WithBoundaryIs W h n p v s k := by part_e withBoundary WithBoundaryIs [boundaryPair]
/-- Name and value of each parameter as `name=value`, the name alone where the value is the empty text, joined by `; ` -/
def ParamsTextIs (h : O → U → Prop) (l : List (O × O)) (s : U) (k : O → U → Prop) : Prop :=
  Each (fun r p s k => after b := W.test "_ == _" [p.2, W.s ""]; if b = true then gives (r ++ [p.1]) else after q := W.call "_ % _" [W.s "%s=%s", W.tup [p.1, p.2]]; gives (r ++ [q])) l [] s fun r s => Go h (W.call "_.join(_)" [W.s "; ", W.lst r]) s k
theorem paramsText_is {h : O → U → Prop} {l : List (O × O)} {s : U} {k : O → U → Prop} : Tries (paramsText W l s) k h ↔ ParamsTextIs W h l s k := by part_e paramsText ParamsTextIs []
/-- HeaderParseError if there is no header content-type. Else the parameters get the new boundary as said below, and the headers become a new list with the same names in the same order, where each content-type, in any case, has what `header_store_parse` of the policy gives for its name and the text of the parameters. -/
def SetBoundaryIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "object()" []; after l := W.call "_._get_params_preserve(_, _)" [a.1, m, W.s "content-type"]; if W.same l m = true then raises "errors.HeaderParseError" (cs "No Content-Type header found") else
  WithBoundaryIs W h n l a.2 s fun ps s => after hs := W.attr "_headers" a.1;
  OverP W h n hs [] (fun r p s k => with b := (LowerIs W h p.1) (W.s "content-type"); if b = true then
    ParamsTextIs W h ps s fun t s => (with q := (ByPolicyIs W h "_.header_store_parse(_, _)" a.1 p.1) t; gives (r ++ [q])) else gives (r ++ [W.tup [p.1, p.2]])) s fun r s => put "_headers" a.1 (W.lst r); gives ()
theorem setBoundary_only (n : Nat) : Only (fun a s R => SetBoundaryIs W n a s (Ret R) (Err R)) (setBoundary W n) := by same_e setBoundary SetBoundaryIs [withBoundary_is, paramsText_is, byPolicy_is]
/-- A tuple is (charset, language, value): the value encoded as raw-unicode-escape is read with its charset, us-ascii if that is empty; the value itself after a LookupError or a UnicodeError. -/
def CharsetTextIs (h : O → U → Prop) (c : O) (s : U) (k : O → U → Prop) : Prop :=
  after p := W.call "_[_]" [c, W.int 0]; after b := W.truth p;
  let read (p : O) (s : U) : Prop :=
    let itself := ExcAny W ["LookupError", "UnicodeError"] (fun _ s => Go h (W.call "_[_]" [c, W.int 2]) s k) h
    Go itself (W.call "_[_]" [c, W.int 2]) s fun v s => Go itself (W.call "_.encode(_)" [v, W.s "raw-unicode-escape"]) s fun e s => Go itself (W.call "str(_, _)" [e, p]) s k
  if b = true then read p s else read (W.s "us-ascii") s
theorem charsetText_is {h : O → U → Prop} {c : O} {s : U} {k : O → U → Prop} : Tries (charsetText W c s) k h ↔ CharsetTextIs W h c s k := by part_e charsetText CharsetTextIs []
/-- The parameter `charset` of content-type in lower case. `failobj` (None if left out) if it is not there, or is not us-ascii (a UnicodeError when it is encoded). A tuple is read as said below. -/
def ContentCharsetIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let last (c : O) (s : U) : Prop := Go (Exc W "UnicodeError" (fun _ s => gives (a.2.getD W.none)) h) (W.call "_.encode(_)" [c, W.s "us-ascii"]) s fun _ s => Go h (W.call "_.lower()" [c]) s k
  after m := W.call "object()" []; after c := W.call "_.get_param(_, _)" [a.1, W.s "charset", m]; if W.same c m = true then gives (a.2.getD W.none) else
  after b := W.test "isinstance(_, tuple)" [c]; if b = true then CharsetTextIs W h c s last else last c s
theorem contentCharset_only : Only (fun a s R => ContentCharsetIs W a s (Ret R) (Err R)) (contentCharset W) := by same_e contentCharset ContentCharsetIs [charsetText_is]
/-- A new list with what `get_content_charset` gives, with `failobj` (None if left out), for each part that `walk()` gives, in order -/
def GetCharsetsIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after w := W.call "_.walk()" [a.1]; Over W h n w [] (fun r p s k => after c := W.call "_.get_content_charset(_)" [p, a.2.getD W.none]; gives (r ++ [c])) s fun r s => gives (W.lst r)
theorem getCharsets_only (n : Nat) : Only (fun a s R => GetCharsetsIs W n a s (Ret R) (Err R)) (getCharsets W n) := by same_e getCharsets GetCharsetsIs []
/-- None without a header content-disposition; else its value up to the first `;`, stripped and in lower case -/
def DispositionIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after v := W.call "_.get(_)" [self, W.s "content-disposition"]; if W.isNone v = true then gives W.none else MainValueIs W h v s k
theorem disposition_only : Only (fun a s R => DispositionIs W a s (Ret R) (Err R)) (disposition W) := by same_e disposition DispositionIs [mainValue_is]
end
end PyLean.CoreLibs.EmailMod
