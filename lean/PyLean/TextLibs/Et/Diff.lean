import PyLean.TextLibs.Sh.Diff
import PyLean.TextLibs.Et.Tape

/-! `et.*` difftest cases, see difftest/textlibs_etree.py. `et.sets` gives the constant sets and tables that the statements name. -/

namespace PyLean.TextLibs.Et

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def sets : Json := Json.mkObj [
  ("_CDATA_CONTENT_ELEMENTS", toJson ["iframe", "noembed", "noframes", "plaintext", "script", "style", "xmp"]),
  ("HTML_EMPTY", toJson ["area", "base", "basefont", "br", "col", "embed", "frame", "hr", "img", "input", "isindex", "link", "meta", "param", "plaintext", "source", "track", "wbr"]),
  ("_serialize", toJson ["html", "text", "xml"]),
  ("_namespace_map", toJson [["http://www.w3.org/XML/1998/namespace", "xml"], ["http://www.w3.org/1999/xhtml", "html"], ["http://www.w3.org/1999/02/22-rdf-syntax-ns#", "rdf"], ["http://schemas.xmlsoap.org/wsdl/", "wsdl"],
    ["http://www.w3.org/2001/XMLSchema", "xs"], ["http://www.w3.org/2001/XMLSchema-instance", "xsi"], ["http://purl.org/dc/elements/1.1/", "dc"]])]
def run (fn : String) (j : Json) : Except String Json := if fn = "et.sets" then return Json.mkObj [("ok", sets)] else runWith (tableIn eW) fn j
end PyLean.TextLibs.Et
