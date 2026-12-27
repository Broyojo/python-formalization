import PyLean.TextLibs.Et.C14n
import PyLean.TextLibs.Et.ParseSpec

/-! What canonicalize, the methods of C14NWriterTarget, the escapes of C14N and the `__getattr__` of the module do: every step in its order, with its arguments, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (failF Now)
open PyLean.TextLibs.Op (fmt over Over RaiseF)
open PyLean.CoreLibs.Cli (Tries cs tries_congr raise tryX finallyX)

section
variable {U O : Type} (W : World U O)

/-- One pass for the next item, or the end with the variables as they are -/
def SeekPass {α β : Type} (step : β → O → U → (β ⊕ α → U → Prop) → Prop) (b : β) (x : Option O) (s : U) (k : β ⊕ (β ⊕ α) → U → Prop) : Prop :=
  match x with
  | some x => step b x s fun r s => k (turn r) s
  | none => k (.inr (.inl b)) s
/-- The items of `o` one after the other, each asked for when the pass before has ended; a pass gives new variables, or ends the loop with a value. -/
def SeekOver {α β : Type} (h : O → U → Prop) (n : Nat) (o : O) (b : β) (step : β → O → U → (β ⊕ α → U → Prop) → Prop) (s : U) (k : β ⊕ α → U → Prop) : Prop :=
  after it := W.call "iter(_)" [o]; While W h (fun b s k => after x := W.next it; SeekPass step b x s k) n b s k
theorem seekOver_is {α β : Type} {h : O → U → Prop} {n : Nat} {o : O} {b : β} {body : β → O → M U O (β ⊕ α)} {s : U} {k : β ⊕ α → U → Prop} :
    Tries (seekOver W n o b body s) k h ↔ SeekOver W h n o b (fun b x s k => Tries (body b x s) k h) s k := by
  have e (b : β) (x : Option O) (s : U) (k : β ⊕ (β ⊕ α) → U → Prop) : Tries (seekPass body b x s) k h ↔ SeekPass (fun b x s k => Tries (body b x s) k h) b x s k := by
    cases x <;> (unfold seekPass SeekPass; push_e [])
  unfold seekOver SeekOver; push_e [e]

/-- ValueError if both the data and the file are None or left out. Without `out` a new StringIO takes the output. A new XMLParser gets as its target a C14NWriterTarget made from `out.write` and the options, all passed on. Data that is not None is fed to the parser, which is then closed, and a file is not looked at; else `parse` gets the file and
the parser. The result is all that the StringIO holds, or None if `out` was given. -/
def CanonicalizeIs (a : Option O × Option O × Option O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (data, out, file, options) := a
  let data := data.getD W.none; let file := file.getD W.none; let out := out.getD W.none
  if (W.isNone data && W.isNone file) = true then raises "ValueError" (cs "Either 'xml_data' or 'from_file' must be provided as input") else
  let go (o : O) (s : U) (k : U → Prop) : Prop :=
    get_ w := "write" o; after t := W.call "C14NWriterTarget(_, **_)" [w, options]; after p := W.call "XMLParser(target=_)" [t];
    if W.isNone data = false then (then! W.call "_.feed(_)" [p, data]; then! W.call "_.close()" [p]; k s) else (then! W.call "parse(_, parser=_)" [file, p]; k s)
  if W.isNone out = true then (after f := W.call "io.StringIO()" []; go f s fun s => Go h (W.call "_.getvalue()" [f]) s k) else go out s fun s => gives W.none
theorem canonicalize_only : Only (fun a s R => CanonicalizeIs W a s (Ret R) (Err R)) (canonicalize W) := by same_e CanonicalizeIs canonicalize []
/-- A new set of the items of a true value; None for a false one, so an empty collection counts as none given -/
abbrev SetOrNoneIs (h : O → U → Prop) (x : Option O) (s : U) (k : O → U → Prop) : Prop := if? (x.getD W.none) then Go h (W.call "set(_)" [x.getD W.none]) s k else gives W.none
theorem setOrNone_is {h : O → U → Prop} {x : Option O} {s : U} {k : O → U → Prop} : Tries (setOrNone W x s) k h ↔ SetOrNoneIs W h x s k := by unfold setOrNone; push_e []
/-- The namespaces, the prefixes and the flags: `_declared_ns_stack` is a list with a list with the one pair of the XML namespace and `xml`; `_ns_stack` a new list with, unless prefixes are rewritten, a list of the items of `_namespace_map`, and then an empty list; `_prefix_map` a new dict; `_preserve_space` a list with False; nothing pending, the root neither seen nor done, and the depth in excluded elements 0. -/
def InitStacksIs (h : O → U → Prop) (self rewrite : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.call "[[_]]" [W.tup [W.s "http://www.w3.org/XML/1998/namespace", W.s "xml"]]; then! W.setattr "_declared_ns_stack" self l; after l := W.call "[]" []; then! W.setattr "_ns_stack" self l;
  let rest (s : U) : Prop := get_ l := "_ns_stack" self; after x := W.call "[]" []; then! W.call "_.append(_)" [l, x];
    after d := W.call "{}" []; then! W.setattr "_prefix_map" self d; after l := W.call "[_]" [W.bool false]; then! W.setattr "_preserve_space" self l; then! W.setattr "_pending_start" self W.none;
    then! W.setattr "_root_seen" self (W.bool false); then! W.setattr "_root_done" self (W.bool false); then! W.setattr "_ignored_depth" self (W.int 0); gives ()
  after b := W.truth rewrite; if b = false then (get_ l := "_ns_stack" self; after i := W.call "_.items()" [W.glob "_namespace_map"]; after x := W.call "list(_)" [i]; then! W.call "_.append(_)" [l, x]; rest s) else rest s
theorem initStacks_is {h : O → U → Prop} {x r : O} {s : U} {k : Unit → U → Prop} : Tries (initStacks W x r s) k h ↔ InitStacksIs W h x r s k := by unfold initStacks InitStacksIs; push_e []
/-- `write` and a new list `_data`; `with_comments` and `strip_text` as given (False if left out); the sets of excluded attributes and of excluded tags; `rewrite_prefixes` as given (False); the set of tags with names in their text; for the attributes with names in their value `intersection` of a set of them, None for a false value; and then what InitStacksIs says -/
def C14nInitIs (a : O × O × C14nArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, write, a) := a
  then! W.setattr "_write" self write; after l := W.call "[]" []; then! W.setattr "_data" self l; then! W.setattr "_with_comments" self (a.comments.getD (W.bool false)); then! W.setattr "_strip_text" self (a.strip.getD (W.bool false));
  SetOrNoneIs W h a.exAttrs s fun x s => then! W.setattr "_exclude_attrs" self x; SetOrNoneIs W h a.exTags s fun x s => then! W.setattr "_exclude_tags" self x; then! W.setattr "_rewrite_prefixes" self (a.rewrite.getD (W.bool false));
  SetOrNoneIs W h a.qtags s fun x s => then! W.setattr "_qname_aware_tags" self x;
  let last (f : O) (s : U) : Prop := then! W.setattr "_find_qname_aware_attrs" self f; InitStacksIs W h self (a.rewrite.getD (W.bool false)) s k
  if? (a.qattrs.getD W.none) then (after x := W.call "set(_)" [a.qattrs.getD W.none]; get_ f := "intersection" x; last f s) else last W.none s
theorem c14nInit_only : Only (fun a s R => C14nInitIs W a s (Ret R) (Err R)) (c14nInit W) := by same_e C14nInitIs c14nInit [setOrNone_is, initStacks_is]
/-- The lists of the stack from the last to the first, as the function `_reversed` (the builtin `reversed`) gives them; all items of each true one are yielded. -/
def IterNamespacesIs (n : Nat) (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_(_)" [a.2.2.getD (W.glob "reversed"), a.2.1]; Over W h n r () (fun _ l s k => if? l then (then! W.call "yield from _" [l]; gives ()) else gives ()) s k
theorem iterNamespaces_only (n : Nat) : Only (fun a s R => IterNamespacesIs W n a s (Ret R) (Err R)) (iterNamespaces W n) := by same_e IterNamespacesIs iterNamespaces []
/-- The name is cut at its first colon. The first pair of `_iter_namespaces` of `_ns_stack` whose prefix is equal to that of the name gives `{<URI>}<local name>`; without one a ValueError that names both. -/
def ResolvePrefixIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name) := a
  after l := W.call "_.split(_, _)" [name, W.s ":", W.int 1]; Go h (W.pair l) s fun x s => get_ t := "_ns_stack" self; after g := W.call "_._iter_namespaces(_)" [self, t];
  SeekOver W h n g () (fun _ y s k => Go h (W.pair y) s fun y s => ift (W.test "_ == _" [y.2, x.1]) then (after p := W.text y.1; after q := W.text x.2; gives (.inr (W.str (cs "{" ++ p ++ cs "}" ++ q)))) else gives (.inl ())) s fun r s =>
  match r with
  | .inr v => gives v
  | .inl () => after p := W.text x.1; after q := W.text name; raises "ValueError" (cs "Prefix " ++ p ++ cs " of QName \"" ++ q ++ cs "\" is not declared in scope")
theorem resolvePrefix_only (n : Nat) : Only (fun a s R => ResolvePrefixIs W n a s (Ret R) (Err R)) (resolvePrefix W n) := by
  same_e ResolvePrefixIs resolvePrefix [seekOver_is]
  refine tries_congr (fun l s => tries_congr (fun x s => tries_congr (fun t s => tries_congr (fun g s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  apply iff_of_eq; congr 1; funext r s; cases r <;> (apply propext; push_e [])
/-- `<prefix>:<tag>` -/
abbrev ColonIs (h : O → U → Prop) (p t : O) (s : U) (k : O → U → Prop) : Prop := after a := W.text p; after b := W.text t; gives (W.str (a ++ cs ":" ++ b))
/-- The triple of the written name, the local name and the URI; the written name has the prefix if that is true. -/
abbrev NamedIs (h : O → U → Prop) (p t u : O) (s : U) (k : O → U → Prop) : Prop := if? p then ColonIs W h p t s (fun x s => gives (W.tup [x, t, u])) else gives (W.tup [t, t, u])
theorem named_is {h : O → U → Prop} {p t u : O} {s : U} {k : O → U → Prop} : Tries (named W p t u s) k h ↔ NamedIs W h p t u s k := by unfold named colon; push_e []
/-- The pair of URI and prefix is appended to the declarations of the innermost element. -/
abbrev DeclareIs (h : O → U → Prop) (self u p : O) (s : U) (k : U → Prop) : Prop := get_ d := "_declared_ns_stack" self; after l := W.call "_[-1]" [d]; then! W.call "_.append(_)" [l, W.tup [u, p]]; k s
theorem declare_is {h : O → U → Prop} {x u p : O} {s : U} {k : Unit → U → Prop} : Tries (declare W x u p s) k h ↔ DeclareIs W h x u p s (k ()) := by unfold declare; push_e []
/-- With a URI that is not None that and the name; else a name that begins with `{` is cut after the brace at its last `}`; any other has the URI `''`. -/
def SplitQnameIs (h : O → U → Prop) (q u : O) (s : U) (k : O × O → U → Prop) : Prop :=
  if W.isNone u = false then gives (u, q) else after c := W.call "_[:1]" [q]; ift (W.test "_ == _" [c, W.s "{"]) then (after r := W.call "_[1:]" [q]; after l := W.call "_.rsplit(_, _)" [r, W.s "}", W.int 1]; Go h (W.pair l) s k) else gives (W.s "", q)
theorem splitQname_is {h : O → U → Prop} {q u : O} {s : U} {k : O × O → U → Prop} : Tries (splitQname W q u s) k h ↔ SplitQnameIs W h q u s k := by unfold splitQname SplitQnameIs; push_e []
/-- The prefix that `_prefix_map` has for the URI, or else `n` and the number of its entries, which is then kept there; it is declared, and the name has it. -/
def RewrittenIs (h : O → U → Prop) (self u t : O) (s : U) (k : O → U → Prop) : Prop :=
  let go (p : O) (s : U) : Prop := DeclareIs W h self u p s fun s => ColonIs W h p t s fun x s => gives (W.tup [x, t, u])
  get_ m := "_prefix_map" self; IsIn W h u m s fun b s => if b = true then (get_ m := "_prefix_map" self; Idx W h m u s go) else
    (get_ m := "_prefix_map" self; after n := W.num "len(_)" [m]; after n := W.text (W.int n); get_ m := "_prefix_map" self; then! W.call "_[_] = _" [m, u, W.str (cs "n" ++ n)]; go (W.str (cs "n" ++ n)) s)
theorem rewritten_is {h : O → U → Prop} {x u t : O} {s : U} {k : O → U → Prop} : Tries (rewritten W x u t s) k h ↔ RewrittenIs W h x u t s k := by unfold rewritten RewrittenIs colon; push_e [declare_is]
/-- A name without URI needs no prefix as long as no empty prefix was seen. -/
def IsPlainIs (h : O → U → Prop) (seen u : O) (s : U) (k : Bool → U → Prop) : Prop := if? u then gives false else IsIn W h (W.s "") seen s fun b s => gives (!b)
theorem isPlain_is {h : O → U → Prop} {e u : O} {s : U} {k : Bool → U → Prop} : Tries (isPlain W e u s) k h ↔ IsPlainIs W h e u s k := by unfold isPlain IsPlainIs; push_e []
/-- What was found; if nothing was, a name without URI stays as it is, and any other gives a ValueError with the URI. -/
def NotFoundIs (h : O → U → Prop) (u t : O) (r : Unit ⊕ O) (s : U) (k : O → U → Prop) : Prop :=
  match r with
  | .inr v => gives v
  | .inl () => after b := W.truth u; if b = false then gives (W.tup [t, t, u]) else (after a := W.text u; raises "ValueError" (cs "Namespace \"" ++ a ++ cs "\" is not declared in scope"))
theorem notFound_is {h : O → U → Prop} {u t : O} {r : Unit ⊕ O} {s : U} {k : O → U → Prop} : Tries (notFound W u t r s) k h ↔ NotFoundIs W h u t r s k := by cases r <;> (unfold notFound NotFoundIs; push_e [])
/-- A name as IsPlainIs says stays without prefix. Else the first pair of `_iter_namespaces` of `_ns_stack` with this URI is declared, and the name has its prefix; if there is none, NotFoundIs says the rest. -/
def UndeclaredIs (h : O → U → Prop) (n : Nat) (self seen u t : O) (s : U) (k : O → U → Prop) : Prop :=
  IsPlainIs W h seen u s fun b s => if b = true then gives (W.tup [t, t, u]) else
  get_ l := "_ns_stack" self; after g := W.call "_._iter_namespaces(_)" [self, l];
  SeekOver W h n g () (fun _ y s k => Go h (W.pair y) s fun y s => ift (W.test "_ == _" [y.1, u]) then DeclareIs W h self u y.2 s (fun s => NamedIs W h y.2 t u s fun x s => gives (.inr x)) else gives (.inl ())) s fun r s => NotFoundIs W h u t r s k
theorem undeclared_is {h : O → U → Prop} {n : Nat} {x e u t : O} {s : U} {k : O → U → Prop} : Tries (undeclared W n x e u t s) k h ↔ UndeclaredIs W h n x e u t s k := by
  unfold undeclared UndeclaredIs; push_e [seekOver_is, declare_is, named_is, isPlain_is, notFound_is]
/-- The triple of the written name, the local name and the URI. URI and local name are as SplitQnameIs says. The pairs of `_iter_namespaces` of `_declared_ns_stack` are walked with a new set of the prefixes seen: the first pair with this URI whose prefix no pair before it had gives the name. If there is none: what RewrittenIs says if prefixes are rewritten,
else what UndeclaredIs says. -/
def C14nQnameIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, q, u) := a
  SplitQnameIs W h q (u.getD W.none) s fun x s => after seen := W.call "set()" []; get_ l := "_declared_ns_stack" self; after g := W.call "_._iter_namespaces(_)" [self, l];
  SeekOver W h n g () (fun _ y s k => Go h (W.pair y) s fun y s =>
    let next (s : U) : Prop := then! W.call "_.add(_)" [seen, y.2]; gives (.inl ())
    ift (W.test "_ == _" [y.1, x.1]) then (IsIn W h y.2 seen s fun b s => if b = false then NamedIs W h y.2 x.2 x.1 s (fun v s => gives (.inr v)) else next s) else next s) s fun r s =>
  match r with
  | .inr v => gives v
  | .inl () => get_ w := "_rewrite_prefixes" self; if? w then RewrittenIs W h self x.1 x.2 s k else UndeclaredIs W h n self seen x.1 x.2 s k
theorem c14nQname_only (n : Nat) : Only (fun a s R => C14nQnameIs W n a s (Ret R) (Err R)) (c14nQname W n) := by
  same_e C14nQnameIs c14nQname [seekOver_is, splitQname_is, named_is]
  apply iff_of_eq; congr 1; funext x s; apply propext
  refine tries_congr (fun e s => tries_congr (fun l s => tries_congr (fun g s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  apply iff_of_eq; congr 1
  · funext _ y s k; apply propext; refine tries_congr (fun y s => tries_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    cases b
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]; refine tries_congr (fun b s => ?_) fun _ _ => Iff.rfl; cases b <;> simp
  · funext r s; cases r <;> (apply propext; push_e [rewritten_is, undeclared_is])
/-- Whether the target is in an excluded element -/
abbrev IgnoredIs (h : O → U → Prop) (self : O) (s : U) (k : Bool → U → Prop) : Prop := get_ d := "_ignored_depth" self; Go h (W.truth d) s k
/-- `_flush` is called if there is data. -/
abbrev FlushDataIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop := get_ d := "_data" self; if? d then (then! W.call "_._flush()" [self]; k s) else k s
theorem ignored_is {h : O → U → Prop} {x : O} {s : U} {k : Bool → U → Prop} : Tries (ignored W x s) k h ↔ IgnoredIs W h x s k := by unfold ignored; push_e []
theorem flushData_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (flushData W x s) k h ↔ FlushDataIs W h x s (k ()) := by unfold flushData; push_e []
/-- The piece is appended to `_data`, unless the target is in an excluded element. -/
def C14nDataIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := IgnoredIs W h a.1 s fun b s => if b = false then (get_ l := "_data" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()) else gives ()
theorem c14nData_only : Only (fun a s R => C14nDataIs W a s (Ret R) (Err R)) (c14nData W) := by same_e C14nDataIs c14nData [ignored_is]
/-- White space around the text is taken off for a true `_strip_text`, unless the last item of `_preserve_space` is true. -/
def StrippedIs (h : O → U → Prop) (self d : O) (s : U) (k : O → U → Prop) : Prop :=
  get_ f := "_strip_text" self; after b := W.truth f; if b = false then gives d else get_ l := "_preserve_space" self; after p := W.call "_[-1]" [l]; if? p then gives d else Go h (W.call "_.strip(_)" [d, W.s " \t\r\n"]) s k
theorem stripped_is {h : O → U → Prop} {x d : O} {s : U} {k : O → U → Prop} : Tries (stripped W x d s) k h ↔ StrippedIs W h x d s k := by unfold stripped StrippedIs; push_e []
/-- If a start tag waits, it waits no more, and `_start` is called with its arguments and the text, if that is true and `_looks_like_prefix_name` says so, else None. The answer is whether the text went that way. -/
def PendingIs (h : O → U → Prop) (self d : O) (s : U) (k : Bool → U → Prop) : Prop :=
  get_ p := "_pending_start" self; if W.isNone p = true then gives false else get_ p := "_pending_start" self; then! W.setattr "_pending_start" self W.none;
  let go (q : O) (s : U) : Prop := then! W.call "_._start(*_, _)" [self, p, q]; gives (!W.isNone q)
  if? d then (ask b := "_looks_like_prefix_name(_)" [d]; if b = true then go d s else go W.none s) else go W.none s
theorem pending_is {h : O → U → Prop} {x d : O} {s : U} {k : Bool → U → Prop} : Tries (pending W x d s) k h ↔ PendingIs W h x d s k := by unfold pending PendingIs; push_e []
/-- The pieces of `_data` are joined and taken out of the list, the same one. White space goes as StrippedIs says. A start tag that waits is written as PendingIs says; if that took the text, nothing more happens. Else a true text is written, escaped, once the root was seen; before that it is dropped. -/
def C14nFlushIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, join) := a
  get_ l := "_data" self; after d := W.call "_(_)" [join.getD (W.glob "''.join"), l]; get_ l := "_data" self; then! W.call "del _[:]" [l]; StrippedIs W h self d s fun d s => PendingIs W h self d s fun b s =>
  if b = true then gives () else if? d then (get_ r := "_root_seen" self; if? r then (after x := W.call "_escape_cdata_c14n(_)" [d]; then! W.call "_._write(_)" [self, x]; gives ()) else gives ()) else gives ()
theorem c14nFlush_only : Only (fun a s R => C14nFlushIs W a s (Ret R) (Err R)) (c14nFlush W) := by same_e C14nFlushIs c14nFlush [stripped_is, pending_is]
/-- In an excluded element nothing. Else the data so far is flushed, and the pair of URI and prefix is appended to the last list of `_ns_stack`. -/
def C14nStartNsIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pre, uri) := a
  IgnoredIs W h self s fun b s => if b = true then gives () else FlushDataIs W h self s fun s => get_ t := "_ns_stack" self; after l := W.call "_[-1]" [t]; then! W.call "_.append(_)" [l, W.tup [uri, pre]]; gives ()
theorem c14nStartNs_only : Only (fun a s R => C14nStartNsIs W a s (Ret R) (Err R)) (c14nStartNs W) := by same_e C14nStartNsIs c14nStartNs [ignored_is, flushData_is]
/-- With a set of excluded tags: in an excluded element every tag, else those in the set -/
def ExcludedIs (h : O → U → Prop) (self tag : O) (s : U) (k : Bool → U → Prop) : Prop :=
  get_ x := "_exclude_tags" self; if W.isNone x = true then gives false else IgnoredIs W h self s fun b s => if b = true then gives true else get_ x := "_exclude_tags" self; IsIn W h tag x s k
theorem excluded_is {h : O → U → Prop} {x t : O} {s : U} {k : Bool → U → Prop} : Tries (excluded W x t s) k h ↔ ExcludedIs W h x t s k := by unfold excluded ExcludedIs; push_e [ignored_is]
/-- An excluded tag, as ExcludedIs says, only adds 1 to the depth. Else the data so far is flushed and a new list for declarations is put on `_declared_ns_stack`. A tag in the set of tags with names in their text waits, with its attributes and the list, for its text; any other goes to `_start` at once. -/
def C14nStartIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag, attrs) := a
  ExcludedIs W h self tag s fun b s => if b = true then (get_ d := "_ignored_depth" self; after d := W.call "_ += _" [d, W.int 1]; Go h (W.setattr "_ignored_depth" self d) s k) else
  FlushDataIs W h self s fun s => after new := W.call "[]" []; get_ t := "_declared_ns_stack" self; then! W.call "_.append(_)" [t, new];
  let now_ (s : U) : Prop := then! W.call "_._start(_, _, _)" [self, tag, attrs, new]; gives ()
  get_ q := "_qname_aware_tags" self; if W.isNone q = true then now_ s else get_ q := "_qname_aware_tags" self; IsIn W h tag q s fun b s => if b = true then Go h (W.setattr "_pending_start" self (W.tup [tag, attrs, new])) s k else now_ s
theorem c14nStart_only : Only (fun a s R => C14nStartIs W a s (Ret R) (Err R)) (c14nStart W) := by same_e C14nStartIs c14nStart [excluded_is, flushData_is]
/-- The attributes themselves without a set of excluded ones or if they are false, else a new dict of those whose name is not in the set -/
def KeptAttrsIs (h : O → U → Prop) (n : Nat) (self attrs : O) (s : U) (k : O → U → Prop) : Prop :=
  get_ x := "_exclude_attrs" self; if W.isNone x = true then gives attrs else after b := W.truth attrs; if b = false then gives attrs else
  after l := W.call "_.items()" [attrs]; after d := W.call "{}" []; Over W h n l () (fun _ y s k => Go h (W.pair y) s fun y s => get_ x := "_exclude_attrs" self; IsIn W h y.1 x s fun b s => if b = false then (then! W.call "_[_] = _" [d, y.1, y.2]; gives ()) else gives ()) s fun _ s => gives d
theorem keptAttrs_is {h : O → U → Prop} {n : Nat} {x a : O} {s : U} {k : O → U → Prop} : Tries (keptAttrs W n x a s) k h ↔ KeptAttrsIs W h n x a s k := by unfold keptAttrs KeptAttrsIs; push_e []
/-- `_resolve_prefix_name` gives the full name for the text; it is kept for the text in `resolved` and added to the names. -/
abbrev ResolveIntoIs (h : O → U → Prop) (self r q x : O) (s : U) (k : Unit → U → Prop) : Prop := after n := W.call "_._resolve_prefix_name(_)" [self, x]; then! W.call "_[_] = _" [r, x, n]; then! W.call "_.add(_)" [q, n]; k () s
theorem resolveInto_is {h : O → U → Prop} {x r q y : O} {s : U} {k : Unit → U → Prop} : Tries (resolveInto W x r q y s) k h ↔ ResolveIntoIs W h x r q y s k := by unfold resolveInto; push_e []
/-- None unless there is a set of attributes with names in their value and the attributes are true, or if `_find_qname_aware_attrs` finds none. Else what it finds; the value of each of them that looks like a name with a prefix is resolved. -/
def AwareAttrsIs (h : O → U → Prop) (n : Nat) (self attrs r q : O) (s : U) (k : O → U → Prop) : Prop :=
  get_ f := "_find_qname_aware_attrs" self; if W.isNone f = true then gives W.none else after b := W.truth attrs; if b = false then gives W.none else
  after a := W.call "_._find_qname_aware_attrs(_)" [self, attrs]; after b := W.truth a; if b = false then gives W.none else
  Over W h n a () (fun _ x s k => Idx W h attrs x s fun v s => ask b := "_looks_like_prefix_name(_)" [v]; if b = true then ResolveIntoIs W h self r q v s k else gives ()) s fun _ s => gives a
theorem awareAttrs_is {h : O → U → Prop} {n : Nat} {x a r q : O} {s : U} {k : O → U → Prop} : Tries (awareAttrs W n x a r q s) k h ↔ AwareAttrsIs W h n x a r q s k := by unfold awareAttrs AwareAttrsIs; push_e [resolveInto_is]
/-- A new dict with what `_qname` gives for each name, asked in the order of the names sorted by URI and local name: this order decides which prefix is declared first. -/
def ParsedQnamesIs (h : O → U → Prop) (n : Nat) (self q : O) (s : U) (k : O → U → Prop) : Prop :=
  get_ f := "_qname" self; after l := W.call "sorted(_, key=lambda n: n.split('}', 1))" [q]; after d := W.call "{}" []; Over W h n l () (fun _ x s k => after v := W.call "_(_)" [f, x]; then! W.call "_[_] = _" [d, x, v]; gives ()) s fun _ s => gives d
theorem parsedQnames_is {h : O → U → Prop} {n : Nat} {x q : O} {s : U} {k : O → U → Prop} : Tries (parsedQnames W n x q s) k h ↔ ParsedQnamesIs W h n x q s k := by unfold parsedQnames ParsedQnamesIs; push_e []
/-- A new list; for each new declaration the pair of `xmlns:<prefix>`, or `xmlns` for a false prefix, and the URI; sorted, if there are any -/
def DeclListIs (h : O → U → Prop) (n : Nat) (new : O) (s : U) (k : O → U → Prop) : Prop :=
  if? new then (after l := W.call "[]" []; Over W h n new () (fun _ x s k => Go h (W.pair x) s fun x s =>
    let go (y : O) (s : U) : Prop := then! W.call "_.append(_)" [l, W.tup [y, x.1]]; gives ()
    if? x.2 then Add W h (W.s "xmlns:") x.2 s go else go (W.s "xmlns") s) s fun _ s => then! W.call "_.sort()" [l]; gives l) else Go h (W.call "[]" []) s k
theorem declList_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : O → U → Prop} : Tries (declList W n x s) k h ↔ DeclListIs W h n x s k := by unfold declList DeclListIs; push_e []
/-- The pair of the written name and the value is appended to the list: the name with its prefix only if it has a URI; the value of an attribute with a name in it that was resolved is that name as it is written now. -/
def PutAttrIs (h : O → U → Prop) (a r p out x : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.pair x) s fun x s =>
  let go (v : O) (s : U) : Prop := Idx W h p x.1 s fun t s => Go h (W.triple t) s fun t s => after b := W.truth t.2.2; then! W.call "_.append(_)" [out, W.tup [if b = true then t.1 else t.2.1, v]]; gives ()
  if W.isNone a = true then go x.2 s else IsIn W h x.1 a s fun b s => if b = false then go x.2 s else IsIn W h x.2 r s fun b s => if b = true then (Idx W h r x.2 s fun n s => Idx W h p n s fun t s => Idx W h t (W.int 0) s go) else go x.2 s
theorem putAttr_is {h : O → U → Prop} {a r p out x : O} {s : U} {k : Unit → U → Prop} : Tries (putAttr W a r p out x s) k h ↔ PutAttrIs W h a r p out x s k := by
  unfold putAttr PutAttrIs; push_e []
/-- One more item for `_preserve_space`: whether the attribute `xml:space` is `preserve`, if it is true, else the last item again -/
def SpaceModeIs (h : O → U → Prop) (self attrs : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.call "_.get(_)" [attrs, W.s "{http://www.w3.org/XML/1998/namespace}space"]; get_ l := "_preserve_space" self;
  let go (x : O) (s : U) : Prop := then! W.call "_.append(_)" [l, x]; gives ()
  if? b then Go h (W.call "_ == _" [b, W.s "preserve"]) s go else (get_ m := "_preserve_space" self; Go h (W.call "_[-1]" [m]) s go)
theorem spaceMode_is {h : O → U → Prop} {x a : O} {s : U} {k : Unit → U → Prop} : Tries (spaceMode W x a s) k h ↔ SpaceModeIs W h x a s k := by unfold spaceMode SpaceModeIs; push_e []
/-- `<` and the written name of the tag; for a true list all its pairs in one call, each as ` <name>="<value, escaped>"`; `>`; and for a text that is a name with a prefix that name as it is written now, escaped -/
def WriteStartIs (h : O → U → Prop) (n : Nat) (w p tag out r q : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Idx W h p tag s fun t s => Idx W h t (W.int 0) s fun t s => Add W h (W.s "<") t s fun t s => Put W h w t s fun s =>
  let rest (s : U) : Prop := Put W h w (W.s ">") s fun s => if W.isNone q = false then (Idx W h r q s fun t s => Idx W h p t s fun t s => Idx W h t (W.int 0) s fun t s => after t := W.call "_escape_cdata_c14n(_)" [t]; Put W h w t s fun s => gives ()) else gives ()
  if? out then (Over W h n out ([] : T) (fun t x s k => Go h (W.pair x) s fun x s => after a := W.text x.1; after b := W.call "_escape_attrib_c14n(_)" [x.2]; after b := W.text b; gives (t ++ (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\""))) s fun t s => Put W h w (W.str t) s rest) else rest s
theorem writeStart_is {h : O → U → Prop} {n : Nat} {w p tag out r q : O} {s : U} {k : Unit → U → Prop} : Tries (writeStart W n w p tag out r q s) k h ↔ WriteStartIs W h n w p tag out r q s k := by unfold writeStart WriteStartIs; push_e []
/-- A text that is a name with a prefix is resolved; None is passed over. -/
def ResolveTextIs (h : O → U → Prop) (self r q t : O) (s : U) (k : Unit → U → Prop) : Prop := if W.isNone t = false then ResolveIntoIs W h self r q t s k else gives ()
theorem resolveText_is {h : O → U → Prop} {x r q t : O} {s : U} {k : Unit → U → Prop} : Tries (resolveText W x r q t s) k h ↔ ResolveTextIs W h x r q t s k := by unfold resolveText ResolveTextIs; push_e [resolveInto_is]
/-- For true attributes: their items, sorted, so by the full names, each as PutAttrIs says -/
def PutAttrsIs (h : O → U → Prop) (n : Nat) (attrs qa r p out : O) (s : U) (k : Unit → U → Prop) : Prop :=
  if? attrs then (after i := W.call "_.items()" [attrs]; after i := W.call "sorted(_)" [i]; Over W h n i () (fun _ x s k => PutAttrIs W h qa r p out x s k) s k) else gives ()
theorem putAttrs_is {h : O → U → Prop} {n : Nat} {a q r p out : O} {s : U} {k : Unit → U → Prop} : Tries (putAttrs W n a q r p out s) k h ↔ PutAttrsIs W h n a q r p out s k := by unfold putAttrs PutAttrsIs; push_e [putAttr_is]
/-- The attributes without the excluded ones; the set of the tag and all their names; the text and the values that are names with a prefix are resolved, and join the set; every name gets its written form, which can declare prefixes in `new_namespaces`; then the list of the declarations, sorted, and after them of the attributes, sorted by their full names;
`xml:space`; the tag is written; the root is seen; and a new empty list is put on `_ns_stack` for the namespaces that children declare. The parts are as the statements before say. -/
def C14nStartTagIs (n : Nat) (a : O × O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag, attrs, new, qtext) := a
  let qt := qtext.getD W.none
  KeptAttrsIs W h n self attrs s fun attrs s => after q := W.call "{_, *_}" [tag, attrs]; after r := W.call "{}" []; ResolveTextIs W h self r q qt s fun _ s =>
  AwareAttrsIs W h n self attrs r q s fun qa s => ParsedQnamesIs W h n self q s fun p s => DeclListIs W h n new s fun out s => PutAttrsIs W h n attrs qa r p out s fun _ s =>
  SpaceModeIs W h self attrs s fun _ s => get_ w := "_write" self; WriteStartIs W h n w p tag out r qt s fun _ s =>
  then! W.setattr "_root_seen" self (W.bool true); get_ l := "_ns_stack" self; after x := W.call "[]" []; then! W.call "_.append(_)" [l, x]; gives ()
theorem c14nStartTag_only (n : Nat) : Only (fun a s R => C14nStartTagIs W n a s (Ret R) (Err R)) (c14nStartTag W n) := by
  same_e C14nStartTagIs c14nStartTag [keptAttrs_is, resolveText_is, awareAttrs_is, parsedQnames_is, declList_is, putAttrs_is, spaceMode_is, writeStart_is]
/-- In an excluded element only the depth loses 1. Else the data so far is flushed and `</<written name>>` is written; `_preserve_space` loses its last item, the root is done if one item is left, and both stacks of namespaces lose their last list. -/
def C14nEndIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag) := a
  IgnoredIs W h self s fun b s => if b = true then (get_ d := "_ignored_depth" self; after d := W.call "_ -= _" [d, W.int 1]; Go h (W.setattr "_ignored_depth" self d) s k) else
  FlushDataIs W h self s fun s => after t := W.call "_._qname(_)" [self, tag]; Idx W h t (W.int 0) s fun t s => after t := W.text t; then! W.call "_._write(_)" [self, W.str (cs "</" ++ t ++ cs ">")];
  get_ l := "_preserve_space" self; then! W.call "_.pop()" [l]; get_ l := "_preserve_space" self; after c := W.num "len(_)" [l]; then! W.setattr "_root_done" self (W.bool (c == 1));
  get_ l := "_declared_ns_stack" self; then! W.call "_.pop()" [l]; get_ l := "_ns_stack" self; then! W.call "_.pop()" [l]; gives ()
theorem c14nEnd_only : Only (fun a s R => C14nEndIs W a s (Ret R) (Err R)) (c14nEnd W) := by same_e C14nEndIs c14nEnd [ignored_is, flushData_is]
/-- A newline after the root; within it the data so far is flushed; before it nothing -/
abbrev BeforeNodeIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  get_ d := "_root_done" self; if? d then (then! W.call "_._write(_)" [self, W.s "\n"]; k s) else (get_ d := "_root_seen" self; if? d then FlushDataIs W h self s k else k s)
theorem beforeNode_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (beforeNode W x s) k h ↔ BeforeNodeIs W h x s (k ()) := by unfold beforeNode; push_e [flushData_is]
/-- A newline before the root -/
abbrev AfterNodeIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop := get_ d := "_root_seen" self; after b := W.truth d; if b = false then (then! W.call "_._write(_)" [self, W.s "\n"]; k () s) else k () s
theorem afterNode_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (afterNode W x s) k h ↔ AfterNodeIs W h x s k := by unfold afterNode; push_e []
/-- Nothing without `with_comments` or in an excluded element. Else `<!--<text, escaped>-->` is written, after a root that is done with a newline before it, within the root after the data so far, and before the root with a newline after it. -/
def C14nCommentIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, text) := a
  get_ c := "_with_comments" self; after b := W.truth c; if b = false then gives () else IgnoredIs W h self s fun b s => if b = true then gives () else
  BeforeNodeIs W h self s fun s => after t := W.call "_escape_cdata_c14n(_)" [text]; after t := W.text t; then! W.call "_._write(_)" [self, W.str (cs "<!--" ++ t ++ cs "-->")]; AfterNodeIs W h self s k
theorem c14nComment_only : Only (fun a s R => C14nCommentIs W a s (Ret R) (Err R)) (c14nComment W) := by same_e C14nCommentIs c14nComment [ignored_is, beforeNode_is, afterNode_is]
/-- Nothing in an excluded element. Else `<?<target> <data, escaped>?>`, or `<?<target>?>` for false data, is written, with the newlines and the data so far as for a comment. -/
def C14nPiIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, target, data) := a
  IgnoredIs W h self s fun b s => if b = true then gives () else BeforeNodeIs W h self s fun s =>
  let out (t : T) (s : U) : Prop := then! W.call "_._write(_)" [self, W.str t]; AfterNodeIs W h self s k
  if? data then (after a := W.text target; after x := W.call "_escape_cdata_c14n(_)" [data]; after b := W.text x; out (cs "<?" ++ a ++ cs " " ++ b ++ cs "?>") s) else (after a := W.text target; out (cs "<?" ++ a ++ cs "?>") s)
theorem c14nPi_only : Only (fun a s R => C14nPiIs W a s (Ret R) (Err R)) (c14nPi W) := by same_e C14nPiIs c14nPi [ignored_is, beforeNode_is, afterNode_is]
/-- `&`, `<`, `>` become `&amp;`, `&lt;`, `&gt;`, and CR `&#xD;`. -/
theorem escapeCdataC14n_only : Only (fun a s R => EscapeIs W [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\r", "&#xD;")] a s (Ret R) (Err R)) (escapeCdataC14n W) := escapeWith_only W _
/-- `&`, `<`, `"` become `&amp;`, `&lt;`, `&quot;`, and tab, LF, CR `&#x9;`, `&#xA;`, `&#xD;`; `>` stays. -/
theorem escapeAttribC14n_only : Only (fun a s R => EscapeIs W [("&", "&amp;"), ("<", "&lt;"), ("\"", "&quot;"), ("\t", "&#x9;"), ("\n", "&#xA;"), ("\r", "&#xD;")] a s (Ret R) (Err R)) (escapeAttribC14n W) := escapeWith_only W _
/-- `1.3.0` for the name `VERSION`, after `warnings._deprecated` was called with the name and the version 3.20 of its removal; for any other name an AttributeError that names the module and the name -/
def ModuleAttrIs (name : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ift (W.test "_ == _" [name, W.s "VERSION"]) then (then! W.call "from warnings import _deprecated" []; then! W.call "_deprecated(_, remove=_)" [W.s "VERSION", W.tup [W.int 3, W.int 20]]; gives (W.s "1.3.0"))
  else (after m := W.call "__name__" []; after m := W.repr m; after n := W.repr name; raises "AttributeError" (cs "module " ++ m ++ cs " has no attribute " ++ n))
theorem moduleAttr_only : Only (fun a s R => ModuleAttrIs W a s (Ret R) (Err R)) (moduleAttr W) := by same_e ModuleAttrIs moduleAttr []
end
end PyLean.TextLibs.Et
