import PyLean.TextLibs.Et.WrongDefs
import PyLean.TextLibs.Et.ElemSpec
import PyLean.TextLibs.Et.C14nSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/xml/etree/ElementTree.py that it is named after. -/

namespace PyLean.TextLibs.Et
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_ gl)
open PyLean.CoreLibs.Cli (cs)

/-- `canonicalize`: takes the data for a file and the other way round -/
theorem etcanonicalize_wrong1 : Refuted (canonicalize_only eW) (fun (d, o, f, x) => canonicalize eW (f, o, d, x)) :=
  bad (canonicalize_only eW), (none, some (tx ""), some (.int 0), .at 1 [1]), { tape := [ok (.int 0), ok (tx ""), ok (ob 2), ok (ob 5)] }

/-- `canonicalize`: None in place of its value -/
theorem etcanonicalize_wrong2 : Refuted (canonicalize_only eW) (fun a => forget (canonicalize eW a)) :=
  bad (canonicalize_only eW), (none, some none_, some (ob 0), .int 0), { tape := [ok (ob 0), ok (.int 0), ok (ob 5), ok none_, ok (.int 0), ok (.int 0)] }

/-- `canonicalize`: without `io.StringIO()`, as if it gave None or 0 -/
theorem etcanonicalize_wrong3 : Refuted (canonicalize_only eW) (canonicalize (skip "io.StringIO()" eW)) :=
  bad (canonicalize_only eW), (none, none, some (ob 0), .int 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `canonicalize`: does all of it twice -/
theorem etcanonicalize_wrong4 : Refuted (canonicalize_only eW) (fun a => again (canonicalize eW a)) :=
  bad (canonicalize_only eW), (none, some (tx ""), some (.int 0), .at 1 [1]), { tape := [ok (.int 0), ok (tx ""), ok (ob 2), ok (ob 5)] }

/-- `C14NWriterTarget.__init__`: excludes the tags with the names of excluded attributes -/
theorem etC14NWriterTarget___init___wrong1 : Refuted (c14nInit_only eW) (fun (a, w, (x : C14nArgs V)) => c14nInit eW (a, w, { x with exTags := x.exAttrs })) :=
  bad (c14nInit_only eW), (ob 2, ob 5, ⟨some (ob 4), some (ob 1), none, some (.int 0), none, some none_, some (ob 0)⟩), { tape := [ok (ob 0), ok (.int 0), ok (.at 1 [1]), ok none_, ok (.at 1 [1]), ok (.at 1 [1]), { raise := some (errV "OSError" 0) }] }

/-- `C14NWriterTarget.__init__`: each truth is taken for its opposite -/
theorem etC14NWriterTarget___init___wrong2 : Refuted (c14nInit_only eW) (c14nInit (denyAll eW)) :=
  bad (c14nInit_only eW), (none_, ob 3, ⟨some (.at 1 [1]), none, none, some (tx ""), some none_, none, some (ob 4)⟩), { tape := [ok none_, ok (ob 0), ok none_, ok (ob 3), ok none_, { raise := some (errV "OSError" 2) }] }

/-- `C14NWriterTarget.__init__`: without `._write=` -/
theorem etC14NWriterTarget___init___wrong3 : Refuted (c14nInit_only eW) (c14nInit (skip "_write" eW)) :=
  bad (c14nInit_only eW), (ob 0, .at 1 [1], ⟨some (ob 3), some (.int 0), some (.at 1 [1]), some (.int 0), some (tx ""), some (.at 1 [1]), none⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `C14NWriterTarget.__init__`: does all of it twice -/
theorem etC14NWriterTarget___init___wrong4 : Refuted (c14nInit_only eW) (fun a => again (c14nInit eW a)) :=
  bad (c14nInit_only eW), (.int 0, ob 4, ⟨some (.at 1 [1]), some (ob 5), some (ob 3), some none_, none, none, none⟩), { tape := [ok none_, ok (tx "x"), ok (ob 5), ok (ob 1), ok (ob 5), ok none_, ok (.int 0), ok (ob 0), ok (.int 0), ok none_, ok (.at 1 [1]), ok (ob 1), ok none_, ok (ob 3), yes, ok (tx "x"), ok (.at 1 [1]), ok (.int 0), ok (.int 0), ok (ob 1), ok (tx ""), ok (ob 5), ok (tx ""), ok (ob 4), ok (.int 0), ok (ob 2)] }

/-- `C14NWriterTarget._iter_namespaces`: begins with the outermost element -/
theorem etC14NWriterTarget__iter_namespaces_wrong1 : Refuted (iterNamespaces_only eW fuel) (nsForward eW fuel) :=
  bad (iterNamespaces_only eW fuel), (.int 0, .int 0, none), { tape := [ok (.int 0), ok (ob 0), {}] }

/-- `C14NWriterTarget._iter_namespaces`: each truth is taken for its opposite -/
theorem etC14NWriterTarget__iter_namespaces_wrong2 : Refuted (iterNamespaces_only eW fuel) (iterNamespaces (denyAll eW) fuel) :=
  bad (iterNamespaces_only eW fuel), (ob 5, none_, none), { tape := [ok none_, ok none_, { stop := false, o := (.int 0) }, {}] }

/-- `C14NWriterTarget._iter_namespaces`: without `_(_)`, as if it gave None or 0 -/
theorem etC14NWriterTarget__iter_namespaces_wrong3 : Refuted (iterNamespaces_only eW fuel) (iterNamespaces (skip "_(_)" eW) fuel) :=
  bad (iterNamespaces_only eW fuel), (.int 0, .int 0, none), { tape := [ok (.int 0), ok (ob 0), {}] }

/-- `C14NWriterTarget._iter_namespaces`: does all of it twice -/
theorem etC14NWriterTarget__iter_namespaces_wrong4 : Refuted (iterNamespaces_only eW fuel) (fun a => again (iterNamespaces eW fuel a)) :=
  bad (iterNamespaces_only eW fuel), (.int 0, .int 0, none), { tape := [ok (.int 0), ok (ob 0), {}] }

/-- `C14NWriterTarget._resolve_prefix_name`: cuts at the last colon -/
theorem etC14NWriterTarget__resolve_prefix_name_wrong1 : Refuted (resolvePrefix_only eW fuel) (resolvePrefix (swap "_.split(_, _)" "_.rsplit(_, _)" eW) fuel) :=
  bad (resolvePrefix_only eW fuel), (tx "", .int 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `C14NWriterTarget._resolve_prefix_name`: the opposite of what `_ == _` says -/
theorem etC14NWriterTarget__resolve_prefix_name_wrong2 : Refuted (resolvePrefix_only eW fuel) (resolvePrefix (deny "_ == _" eW) fuel) :=
  bad (resolvePrefix_only eW fuel), (ob 3, ob 2), { tape := [ok (ob 2), ok (tupV [.int 0, tx "x"]), ok (ob 0), ok (tx "x"), ok (ob 0), { stop := false, o := (tupV [.int 0, .int 0]) }, yes] }

/-- `C14NWriterTarget._resolve_prefix_name`: None in place of its value -/
theorem etC14NWriterTarget__resolve_prefix_name_wrong3 : Refuted (resolvePrefix_only eW fuel) (fun a => forget (resolvePrefix eW fuel a)) :=
  bad (resolvePrefix_only eW fuel), (ob 3, ob 2), { tape := [ok (ob 2), ok (tupV [.int 0, tx "x"]), ok (ob 0), ok (tx "x"), ok (ob 0), { stop := false, o := (tupV [.int 0, .int 0]) }, yes] }

/-- `C14NWriterTarget._resolve_prefix_name`: without `_.split(_, _)`, as if it gave None or 0 -/
theorem etC14NWriterTarget__resolve_prefix_name_wrong4 : Refuted (resolvePrefix_only eW fuel) (resolvePrefix (skip "_.split(_, _)" eW) fuel) :=
  bad (resolvePrefix_only eW fuel), (tx "", .int 0), { tape := [{ raise := some (errV "OSError" 0) }] }

end PyLean.TextLibs.Et
