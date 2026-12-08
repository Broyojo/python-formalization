import PyLean.TextLibs.EmailDiff
import PyLean.TextLibs.EmailAccess

/-! `emailacc.*` difftest cases (`EmailAccArea` in `difftest/textlibs_diff.py`): parse `v` with
the named function, then for the root `repr` and what `pprint()` writes, and for every token of
the tree in preorder `all_defects`, `comments`, `contains_token_type` of each of `EACC_TYS` and
of the first four together, `value`, and the accessors `EACC_ATTRS` (`{"v": value}` or
`{"e": [cls, msg]}`) and `repr`; for a terminal also `startswith_fws()`, `copy.copy`, `_pp()` and
what `pprint()` writes; for the root also `ppstr(ind)` and `pprint(ind)` at the case's indent and
`TokenList(g)` for a generator `g` over the root's elements that raises `ValueError('boom')` on
reaching index `rk` (never when `rk` is negative or past the end); for a
`MsgID` `fold(policy=policy.default)`. A value is `null` (None), `{"s": text}`, `{"n": int}`,
`{"b": bool}` or `{"l": [...]}` whose tokens are `{"t": repr}`. -/

namespace PyLean.TextLibs.Email

open Lean PyLean PyLean.Diff

def accTys : List String := ["cfws", "comment", "dot", "atext", "quoted-string", "mailbox", "vtext", "ptext",
  "None", "encoded-word", "invalid-mailbox"]

def vS (s : Str) : Json := Json.mkObj [("s", strJ s)]
def vOptS : Option Str → Json
  | none => Json.null
  | some s => vS s
def vOptStrs (xs : List (Option Str)) : Json := Json.mkObj [("l", Json.arr (xs.map vOptS).toArray)]
def vToks (xs : List Tok) : Json :=
  Json.mkObj [("l", Json.arr (xs.map (fun x => Json.mkObj [("t", strJ x.repr)])).toArray)]
def vAV : AV → Json
  | .s x => vS x
  | .n x => Json.mkObj [("n", toJson (toString x))]
  | .b x => Json.mkObj [("b", toJson x)]

def accResJ {α : Type} (f : α → Json) : EPy α → Json
  | .ok a => Json.mkObj [("v", f a)]
  | .error e => Json.mkObj [("e", excJ e)]

def accOf (x : Tok) : List Json :=
  let cls (cs : List LC) (attr : String) (f : List Tok → EPy Json) : EPy Json :=
    match x with
    | .node c _ ks _ _ => if cs.contains c then f ks else throw (attrErr x.clsName attr)
    | .term .. => throw (attrErr x.clsName attr)
  [accResJ vOptS x.dispName, accResJ vOptS x.localPart, accResJ vOptS x.domain,
   accResJ (fun r => match r with | none => Json.null | some l => vOptStrs l) x.route,
   accResJ vOptS x.addrSpec, accResJ vToks (x.mbs false), accResJ vToks (x.mbs true),
   accResJ id (cls [.addressList] "addresses" (fun ks => pure (vToks (addressesOf ks)))),
   accResJ vOptS (contentOf x),
   accResJ id (cls [.quotedString, .bareQuotedString] "quoted_value" (fun ks => vS <$> quotedValue ks)),
   accResJ id (cls [.domainLiteral] "ip" (fun ks => vOptS <$> domainIp ks)),
   accResJ id (match x with
     | .node .parameter .. | .node .invalidParameter .. =>
       (fun o => match o with | none => Json.null | some av => vAV av) <$> sectionNumberE x
     | _ => throw (attrErr x.clsName "section_number")),
   accResJ id (cls [.messageIdList] "message_ids" (fun ks => pure (vToks (messageIdsOf ks)))),
   accResJ vOptStrs (domainsOf x)]

def nodeJ (x : Tok) : Json :=
  let base : List (String × Json) :=
    [("ad", Json.arr (x.allDefects.map defectJ).toArray),
     ("cm", accResJ vOptStrs x.comments),
     ("ct", Json.arr ((accTys.map (fun ty => x.containsTy [ty])) ++ [x.containsTy (accTys.take 4)]
        |>.map toJson).toArray),
     ("val", accResJ vS x.value),
     ("acc", Json.arr (accOf x).toArray),
     ("rp", strJ x.repr)]
  let term : List (String × Json) := match x with
    | .term .. =>
      [("sw", match termStartsFws x with
          | some (.inr b) => Json.mkObj [("b", toJson b)]
          | some (.inl t) => vS (match t with | .term _ s' _ _ => s' | _ => [])
          | none => Json.null),
       ("cp", match termCopy x with
          | some (.term c' s' ty' ds') => Json.arr #[toJson c'.name, strJ s', toJson ty',
              Json.arr (ds'.map defectJ).toArray]
          | _ => Json.null),
       ("pp", strJ ((x.pp []).headD [])),
       ("tpp", strJ (pprintOut [] x))]
    | .node .. => []
  let fold : List (String × Json) := match x with
    | .node .msgId .. | .node .messageId .. | .node .invalidMessageId .. =>
      [("fold", Json.mkObj [("v", vS (msgIdFold [10] x))])]
    | _ => []
  Json.mkObj (base ++ term ++ fold)

def accParse (cfg : Cfg) (n : Nat) (fn : String) (v : Str) : Except String (EPy Tok) :=
  let p (r : EPy (Tok × Str)) : EPy Tok := (·.1) <$> r
  match fn with
  | "get_address_list" => pure (p (getAddressList cfg n v))
  | "get_mailbox" => pure (p (getMailbox cfg n v))
  | "get_mailbox_list" => pure (p (getMailboxList cfg n v))
  | "get_address" => pure (p (getAddress cfg n v))
  | "get_group" => pure (p (getGroup cfg n v))
  | "get_name_addr" => pure (p (getNameAddr cfg n v))
  | "get_angle_addr" => pure (p (getAngleAddr cfg n v))
  | "get_addr_spec" => pure (p (getAddrSpec cfg n v))
  | "get_local_part" => pure (p (getLocalPart cfg n v))
  | "get_obs_local_part" => pure (p (getObsLocalPart cfg n v))
  | "get_domain" => pure (p (getDomain cfg n v))
  | "get_domain_literal" => pure (p (getDomainLiteral n v))
  | "get_quoted_string" => pure (p (getQuotedString cfg n v))
  | "get_cfws" => pure (p (getCfws n v))
  | "get_phrase" => pure (p (getPhrase cfg n v))
  | "get_display_name" => pure (p (getDisplayName cfg n v))
  | "get_obs_route" => pure (p (getObsRoute cfg n v))
  | "get_parameter" => pure (p (getParameter cfg n v))
  | "get_unstructured" => pure (getUnstructured cfg n v)
  | "parse_message_id" => pure (parseMessageId cfg n v)
  | "parse_message_ids" => pure (parseMessageIds cfg n v)
  | "parse_mime_parameters" => pure (parseMimeParameters cfg n v)
  | "parse_content_type_header" => pure (parseContentTypeHeader cfg n v)
  | _ => throw s!"unknown fn {fn}"

def runAcc (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  let v ← natsJ (← field j "v")
  let n := 8 * v.length + 64
  match ← accParse cfg n ((fn.drop 9).toString) v with
  | .error e => return Json.mkObj [("ok", errJ e)]
  | .ok t =>
    let ind ← natsJ (← field j "ind")
    let rk ← getInt j "rk"
    let boom : EExc := .decRaise "ValueError" (S "boom")
    let ks := t.kids
    let steps : List (EPy Tok) :=
      if rk < 0 || rk.toNat > ks.length then ks.map pure
      else (ks.take rk.toNat).map pure ++ [.error boom]
    let init := match tokenListInit [(⟨pure (), pure (), steps⟩ : PyIterable Tok)] [] with
      | .ok (xs, ds) => Json.mkObj [("v", Json.arr #[strJ (Tok.node .plain "None" xs ds []).repr,
          Json.arr (ds.map defectJ).toArray])]
      | .error e => Json.mkObj [("e", excJ e)]
    return Json.mkObj [("ok", Json.mkObj [("repr", strJ t.repr), ("pp", strJ (pprintOut [] t)),
      ("psi", strJ (ppstr ind t)), ("ppi", strJ (pprintOut ind t)), ("init", init),
      ("nodes", Json.arr (t.sub.map nodeJ).toArray)])]

end PyLean.TextLibs.Email
