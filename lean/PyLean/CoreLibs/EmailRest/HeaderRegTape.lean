import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.HeaderReg

/-! The functions of Lib/email/headerregistry.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def headerregIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "headerregistry:Address.__init__" => unit (addressInit W (x.v 0, x.o 1, x.o 2, x.o 3, x.o 4))
  | "headerregistry:Address.display_name" => getDisplay W (x.v 0)
  | "headerregistry:Address.username" => getUsername W (x.v 0)
  | "headerregistry:Address.domain" => getDomain W (x.v 0)
  | "headerregistry:Address.addr_spec" => addrSpec W (x.v 0)
  | "headerregistry:Address.__repr__" => addressRepr W (x.v 0)
  | "headerregistry:Address.__str__" => addressStr W (x.v 0)
  | "headerregistry:Address.__eq__" => addressEq W (x.v 0, x.v 1)
  | "headerregistry:Group.__init__" => unit (groupInit W (x.v 0, x.o 1, x.o 2))
  | "headerregistry:Group.display_name" => getDisplay W (x.v 0)
  | "headerregistry:Group.addresses" => groupAddresses W (x.v 0)
  | "headerregistry:Group.__repr__" => groupRepr W (x.v 0)
  | "headerregistry:Group.__str__" => groupStr W EmailMod.fuel (x.v 0)
  | "headerregistry:Group.__eq__" => groupEq W (x.v 0, x.v 1)
  | "headerregistry:BaseHeader.__new__" => headerNew W (x.v 0, x.v 1, x.v 2)
  | "headerregistry:BaseHeader.init" => unit (baseInit' W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "headerregistry:BaseHeader.name" => getName W (x.v 0)
  | "headerregistry:BaseHeader.defects" => getDefects W (x.v 0)
  | "headerregistry:BaseHeader.__reduce__" => reduce W (x.v 0)
  | "headerregistry:BaseHeader._reconstruct" => reconstruct W (x.v 0, x.v 1)
  | "headerregistry:BaseHeader.fold" => foldHeader W (x.v 0, x.v 1)
  | "headerregistry:_reconstruct_header" => reconstructHeader W (x.v 0, x.v 1, x.v 2)
  | "headerregistry:UnstructuredHeader.parse" => unit (parseUnstructured W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:DateHeader.parse" => unit (parseDate W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:DateHeader.init" => unit (initDate W (x.v 0, x.v 1, kwIn (x.v 2)))
  | "headerregistry:DateHeader.datetime" => getDatetime W (x.v 0)
  | "headerregistry:AddressHeader.value_parser" => addressParser W (x.v 0)
  | "headerregistry:AddressHeader.parse" => unit (parseAddress W EmailMod.fuel (x.v 0, x.v 1, x.v 2))
  | "headerregistry:AddressHeader.init" => unit (initAddress W (x.v 0, x.v 1, kwIn (x.v 2)))
  | "headerregistry:AddressHeader.groups" => getGroups W (x.v 0)
  | "headerregistry:AddressHeader.addresses" => getAddresses W EmailMod.fuel (x.v 0)
  | "headerregistry:SingleAddressHeader.address" => getAddress W (x.v 0)
  | "headerregistry:MIMEVersionHeader.parse" => unit (parseVersion W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:MIMEVersionHeader.init" => unit (initVersion W (x.v 0, x.v 1, kwIn (x.v 2)))
  | "headerregistry:MIMEVersionHeader.major" => getMajor W (x.v 0)
  | "headerregistry:MIMEVersionHeader.minor" => getMinor W (x.v 0)
  | "headerregistry:MIMEVersionHeader.version" => getVersion W (x.v 0)
  | "headerregistry:ParameterizedMIMEHeader.parse" => unit (parseParams W EmailMod.fuel (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ParameterizedMIMEHeader.init" => unit (initParams W (x.v 0, x.v 1, kwIn (x.v 2)))
  | "headerregistry:ParameterizedMIMEHeader.params" => getParams W (x.v 0)
  | "headerregistry:ContentTypeHeader.init" => unit (initType W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ContentTypeHeader.maintype" => getMaintype W (x.v 0)
  | "headerregistry:ContentTypeHeader.subtype" => getSubtype W (x.v 0)
  | "headerregistry:ContentTypeHeader.content_type" => contentType W (x.v 0)
  | "headerregistry:ContentDispositionHeader.init" => unit (initDisposition W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ContentDispositionHeader.content_disposition" => getDisposition W (x.v 0)
  | "headerregistry:ContentTransferEncodingHeader.parse" => unit (parseCte W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ContentTransferEncodingHeader.init" => unit (initCte W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ContentTransferEncodingHeader.cte" => getCte W (x.v 0)
  | "headerregistry:MessageIDHeader.parse" => unit (parseMessageId W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:ReferencesHeader.parse" => unit (parseReferences W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:HeaderRegistry.__init__" => unit (registryInit W (x.v 0, x.o 1, x.o 2, x.o 3))
  | "headerregistry:HeaderRegistry.map_to_type" => unit (mapToType W (x.v 0, x.v 1, x.v 2))
  | "headerregistry:HeaderRegistry.__getitem__" => getClass W (x.v 0, x.v 1)
  | "headerregistry:HeaderRegistry.__call__" => makeHeaderObj W (x.v 0, x.v 1, x.v 2)
  | _ => none
end PyLean.CoreLibs.EmailRest
