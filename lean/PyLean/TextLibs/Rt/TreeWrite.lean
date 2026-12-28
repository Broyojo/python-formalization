import PyLean.TextLibs.Et.LawBase
import PyLean.TextLibs.Rt.Val

/-! `xml.etree.ElementTree.ElementTree.write` (Lib/xml/etree/ElementTree.py:691-746) on every choice of its arguments: the method, the encoding, the declaration, and what is written by which function. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Tw

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Et
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-- What the functions that `write` calls do; any ones. `declared e`: the encoding that `_get_writer` gives with the writer for the encoding `e`. `names d`: the exception of `_namespaces(root, d)`, if any.
`ser m d short`: what the function of the method `m` writes for the root with the names of `_namespaces(root, d)`, and the exception that ends it, if any. `text`: the same for `_serialize_text`. -/
structure Parts where
  declared : T → T
  names : Option T → Option Z
  ser : T → Option T → Bool → T × Option Z
  text : T × Option Z
/-- The text that is written, and what was opened (with which encoding) and closed -/
abbrev Out := T × List (Option T)
def zo : Option T → Z | none => .none | some t => .str t
def oz : Z → Option T | .str t => some t | _ => none
def say (r : T × Option Z) : M (Q Out) Z Z := fun s => (match r.2 with | some e => .error e | none => .ok .none, ((s.1.1 ++ r.1, s.1.2), s.2))
/-- The keys of `_serialize`: `c14n`, which the docstring of `write` names too, is not there. -/
def methods : List T := ["xml", "html", "text"].map cs
def twW (P : Parts) (root : Z) : World (Q Out) Z := { Et.base Out with
  attr := fun m o => match m, o with | "_root", .self => give root | m, _ => no m
  repr := fun o => match o with | .str t => give (UnicodeObj.unicodeRepr t) | _ => no "repr"
  test := fun m a => match m, a with
    | "_ in _serialize", [.str t] => give (methods.contains t)
    | m, a => (Et.base Out).test m a
  call := fun m a => match m, a with
    | "_ % _", [.str f, .str t] => match pct f [.str t] with | some r => give (.str r) | none => no "%"
    | "_get_writer(_, _)", [.the "file", .str e] => give (.tup [.the "writer", .str e])
    | "_.__enter__()", [.tup [.the "writer", .str e]] => fun s => (.ok (.tup [.the "write", .str (P.declared e)]), ((s.1.1, s.1.2 ++ [some e]), s.2))
    | "_.__exit__()", [.tup [.the "writer", _]] => fun s => (.ok .none, ((s.1.1, s.1.2 ++ [none]), s.2))
    | "_(_)", [.the "write", .str t] => say (t, none)
    | "_.lower()", [.str t] => give (.str (lower t))
    | "_serialize_text(_, _)", [.the "write", .the "root"] => say P.text
    | "_namespaces(_, _)", [.the "root", d] => match P.names (oz d) with | some e => raise e | none => give (.tup [.tup [.the "qnames", d], .tup [.the "namespaces", d]])
    | "_serialize[_]", [m] => give (.tup [.the "serialize", m])
    | "_(_, _, _, _, short_empty_elements=_)", [.tup [.the "serialize", .str m], .the "write", .the "root", .tup [.the "qnames", d], .tup [.the "namespaces", d'], .bo short] =>
      if oz d = oz d' then say (P.ser m (oz d) short) else no "names"
    | m, _ => no m }
/-- The arguments behind the file: absent, or None or a text, a bool (or None for the declaration) -/
structure Args where
  encoding : Option (Option T) := none
  decl : Option (Option Bool) := none
  dflt : Option (Option T) := none
  method : Option (Option T) := none
  short : Option Bool := none
def bz : Option Bool → Z | none => .none | some b => .bo b
def Args.z (a : Args) : WriteArgs Z := ⟨a.encoding.map zo, a.decl.map bz, a.dflt.map zo, a.method.map zo, a.short.map .bo⟩
/-- An argument that is absent, None or an empty text says nothing. -/
def said : Option (Option T) → Option T | some (some (c :: t)) => some (c :: t) | _ => none
def usedMethod (a : Args) : T := (said a.method).getD (cs "xml")
def usedEncoding (a : Args) : T := (said a.encoding).getD (cs "us-ascii")
/-- Whether the text begins with a declaration: only for XML; if it was asked for; or if nothing was said and the bytes are not those of ASCII or UTF-8, and it is not a text that is wanted -/
def Declares (P : Parts) (a : Args) : Prop := usedMethod a = cs "xml" ∧ (a.decl = some (some true) ∨ a.decl.getD none = none ∧ lower (usedEncoding a) ≠ cs "unicode" ∧ lower (P.declared (usedEncoding a)) ∉ [cs "utf-8", cs "us-ascii"])
/-- What the serializer writes -/
def content (P : Parts) (a : Args) : T × Option Z :=
  if usedMethod a = cs "text" then P.text else match P.names (a.dflt.getD none) with | some e => ([], some e) | none => P.ser (usedMethod a) (a.dflt.getD none) (a.short.getD true)
abbrev TwFn := Parts → Z → Z × Z × WriteArgs Z → M (Q Out) Z Unit
/-- `f(self, file, args)`: without a root a TypeError, for a method that is none of the three a ValueError, and nothing is opened. Else the file is opened once with the encoding, the declaration (if there is one) and the content are written, and it is closed,
also after an exception of the serializer, which goes out. -/
def WriteLaw (f : TwFn) : Prop := ∀ (P : Parts) (a : Args) (s : Out) (r : List (List Z)),
  f P .none (.self, .the "file", a.z) (s, r) = (.error (.exc "TypeError" [.str (cs "ElementTree not initialized")]), (s, r)) ∧
  (usedMethod a ∉ methods → f P (.the "root") (.self, .the "file", a.z) (s, r) = (.error (.exc "ValueError" [.str (cs "unknown method " ++ UnicodeObj.unicodeRepr (usedMethod a))]), (s, r))) ∧
  (usedMethod a ∈ methods → ∃ head : T, (Declares P a → head = cs "<?xml version='1.0' encoding='" ++ P.declared (usedEncoding a) ++ cs "'?>\n") ∧ (¬Declares P a → head = []) ∧
    f P (.the "root") (.self, .the "file", a.z) (s, r) = (match (content P a).2 with | some e => .error e | none => .ok (), ((s.1 ++ head ++ (content P a).1, s.2 ++ [some (usedEncoding a), none]), r)))
def twReal : TwFn := fun P root => treeWrite (twW P root)
def WriteReal : Prop := WriteLaw twReal

theorem method_ok (P : Parts) (a : Args) (s : Q Out) : methodOf (twW P (.the "root")) ((a.method.map zo).getD .none) s =
    if usedMethod a ∈ methods then (.ok (.str (usedMethod a)), s) else (.error (.exc "ValueError" [.str (cs "unknown method " ++ UnicodeObj.unicodeRepr (usedMethod a))]), s) := by
  have hx : cs "xml" ∈ methods := by decide
  unfold methodOf usedMethod
  rcases a.method with _ | _ | _ | ⟨c, t⟩
  · show _ = if cs "xml" ∈ methods then _ else _; rw [if_pos hx]; rfl
  · show _ = if cs "xml" ∈ methods then _ else _; rw [if_pos hx]; rfl
  · show _ = if cs "xml" ∈ methods then _ else _; rw [if_pos hx]; rfl
  · show _ = if c :: t ∈ methods then _ else _
    refine (bind_ok (s' := s) (a := true) rfl).trans ?_
    rw [if_neg (by simp)]
    refine (bind_ok (s' := s) (a := methods.contains (c :: t)) rfl).trans ?_
    by_cases h : c :: t ∈ methods
    · rw [if_pos h, List.contains_iff_mem.2 h, if_neg (by simp)]; rfl
    · rw [if_neg h, show methods.contains (c :: t) = false from by simpa using h, if_pos rfl]
      refine (bind_ok (s' := s) (a := Z.str (cs "unknown method " ++ UnicodeObj.unicodeRepr (c :: t))) ?_).trans rfl
      show (match pct (cs "unknown method %r") [.str (c :: t)] with | some r => give (.str r) | none => no "%" : M (Q Out) Z Z) s = _
      rw [show cs "unknown method %r" = cs "unknown method " ++ [37, 114] by decide, pct_lit _ _ _ (by decide)]
      have : pct [37, 114] [.str (c :: t)] = some (UnicodeObj.unicodeRepr (c :: t)) := by simp [pct, reprV]
      rw [this]; rfl
theorem encoding_ok (P : Parts) (a : Args) (s : Q Out) (hm : usedMethod a ∈ methods) : encodingOf (twW P (.the "root")) (.str (usedMethod a)) ((a.encoding.map zo).getD .none) s = (.ok (.str (usedEncoding a)), s) := by
  have d : ∀ o : Z, o.truth = false → said a.encoding = none → encodingOf (twW P (.the "root")) (.str (usedMethod a)) o s = (.ok (.str (usedEncoding a)), s) := by
    intro o ho hs
    unfold encodingOf usedEncoding
    rw [hs]
    refine (bind_ok (s' := s) (a := false) (by show (Except.ok o.truth, s) = _; rw [ho])).trans ?_
    rw [if_neg (by simp)]
    refine (bind_ok (s' := s) (a := decide (usedMethod a = cs "c14n")) rfl).trans ?_
    have h : usedMethod a ≠ cs "c14n" := fun e => by rw [e] at hm; exact absurd hm (by decide)
    rw [if_neg (by simpa using h)]; rfl
  rcases he : a.encoding with _ | _ | _ | ⟨c, t⟩
  · exact d .none rfl (by rw [he]; rfl)
  · exact d .none rfl (by rw [he]; rfl)
  · exact d (.str []) rfl (by rw [he]; rfl)
  · unfold usedEncoding; rw [he]; rfl
instance (P : Parts) (a : Args) : Decidable (Declares P a) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∧ _ ∧ _)))
theorem declares_ok (P : Parts) (a : Args) (s : Q Out) : wantsDecl (twW P (.the "root")) (.str (usedMethod a)) ((a.decl.map bz).getD .none) (.str (usedEncoding a)) (.str (P.declared (usedEncoding a))) s = (.ok (decide (Declares P a)), s) := by
  unfold wantsDecl
  refine (bind_ok (s' := s) (a := decide (usedMethod a = cs "xml")) rfl).trans ?_
  by_cases h : usedMethod a = cs "xml"
  · rw [if_neg (by simpa using h)]
    have none_ : a.decl.getD none = none → a.decl ≠ some (some true) ∧ (a.decl.map bz).getD .none = .none := by
      rcases a.decl with _ | _ | b <;> intro h <;> simp at h ⊢ <;> rfl
    rcases hd : a.decl.getD none with _ | b
    · obtain ⟨n1, n2⟩ := none_ hd
      rw [n2]
      refine (bind_ok (s' := s) (a := false) rfl).trans ?_
      rw [if_neg (by simp), if_neg (by simp [show (twW P (.the "root")).isNone .none = true from rfl])]
      refine (bind_ok (s' := s) (a := Z.str (lower (usedEncoding a))) rfl).trans ?_
      refine (bind_ok (s' := s) (a := decide (lower (usedEncoding a) ≠ cs "unicode")) rfl).trans ?_
      by_cases u : lower (usedEncoding a) = cs "unicode"
      · rw [if_pos (by simp [u])]
        have : ¬Declares P a := by rintro ⟨_, h | ⟨_, h, _⟩⟩; exact n1 h; exact h u
        simp [this]; rfl
      · rw [if_neg (by simp [u])]
        refine (bind_ok (s' := s) (a := Z.str (lower (P.declared (usedEncoding a)))) rfl).trans ?_
        generalize hl : lower (P.declared (usedEncoding a)) = l
        have dd : Declares P a ↔ l ∉ [cs "utf-8", cs "us-ascii"] := by
          unfold Declares; rw [hl]; exact ⟨fun h => (h.2.resolve_left n1).2.2, fun q => ⟨h, .inr ⟨hd, u, q⟩⟩⟩
        have o : Op.oneOf (twW P (.the "root")) (.str l) ["utf-8", "us-ascii"] s = (.ok (decide (l ∈ [cs "utf-8", cs "us-ascii"])), s) := by
          unfold Op.oneOf
          by_cases h1 : l = cs "utf-8"
          · subst h1; rfl
          · by_cases h2 : l = cs "us-ascii"
            · subst h2; rfl
            · have q : ∀ u : String, (twW P (.the "root")).test "_ == _" [.str l, (twW P (.the "root")).s u] s = (.ok (decide (l = cs u)), s) := fun _ => rfl
              simp [seekX, bind_run, q, h1, h2, pure_run]
        refine (bind_ok o).trans ?_
        show (Except.ok _, s) = _
        congr 2
        by_cases q : l ∈ [cs "utf-8", cs "us-ascii"] <;> simp [dd, q]
    · have e : a.decl = some (some b) := by rcases h2 : a.decl with _ | _ | b' <;> rw [h2] at hd <;> simp at hd; rw [hd]
      rw [e]
      cases b with
      | true =>
        refine (bind_ok (s' := s) (a := true) rfl).trans ?_
        rw [if_pos rfl]; have : Declares P a := ⟨h, .inl e⟩; simp [this]; rfl
      | false =>
        have : ¬Declares P a := by rintro ⟨_, h | ⟨h, _⟩⟩ <;> rw [e] at h <;> cases h
        refine (bind_ok (s' := s) (a := false) rfl).trans ?_
        rw [if_neg (by simp)]; simp [this]; rfl
  · have : ¬Declares P a := fun d => h d.1
    rw [if_pos (by simpa using h)]; simp [this]; rfl
theorem writeReal_proven : WriteReal := by
  intro P a s r
  refine ⟨rfl, fun h => ?_, fun h => ⟨if Declares P a then cs "<?xml version='1.0' encoding='" ++ P.declared (usedEncoding a) ++ cs "'?>\n" else [], fun d => if_pos d, fun d => if_neg d, ?_⟩⟩
  · unfold twReal treeWrite; dsimp only
    refine (bind_ok (s' := (s, r)) (a := Z.the "root") rfl).trans ?_
    rw [if_neg (show ¬(twW P (.the "root")).isNone (.the "root") = true from Bool.false_ne_true), bind_run, show methodOf (twW P (.the "root")) (a.z.method.getD (twW P (.the "root")).none) (s, r) = _ from method_ok P a (s, r), if_neg h]
  · unfold twReal treeWrite; dsimp only
    refine (bind_ok (s' := (s, r)) (a := Z.the "root") rfl).trans ?_
    rw [if_neg (show ¬(twW P (.the "root")).isNone (.the "root") = true from Bool.false_ne_true)]
    refine (bind_ok ((method_ok P a (s, r)).trans (if_pos h))).trans ?_
    refine (bind_ok (encoding_ok P a (s, r) h)).trans ?_
    refine (bind_ok (s' := (s, r)) (a := Z.tup [.the "writer", .str (usedEncoding a)]) rfl).trans ?_
    unfold withX
    have en : (twW P (.the "root")).call "_.__enter__()" [.tup [.the "writer", .str (usedEncoding a)]] (s, r) = (.ok (Z.tup [.the "write", .str (P.declared (usedEncoding a))]), ((s.1, s.2 ++ [some (usedEncoding a)]), r)) := rfl
    refine (bind_ok en).trans ?_
    generalize hh : (if Declares P a then cs "<?xml version='1.0' encoding='" ++ P.declared (usedEncoding a) ++ cs "'?>\n" else []) = head
    have fin : ∀ (m : M (Q Out) Z Unit), m ((s.1, s.2 ++ [some (usedEncoding a)]), r) = (match (content P a).2 with | some e => .error e | none => .ok (), ((s.1 ++ head ++ (content P a).1, s.2 ++ [some (usedEncoding a)]), r)) →
        finallyX m (do_ (twW P (.the "root")) "_.__exit__()" [.tup [.the "writer", .str (usedEncoding a)]]) ((s.1, s.2 ++ [some (usedEncoding a)]), r) =
          (match (content P a).2 with | some e => .error e | none => .ok (), ((s.1 ++ head ++ (content P a).1, s.2 ++ [some (usedEncoding a), none]), r)) := by
      intro m hm
      unfold finallyX; rw [hm]
      cases (content P a).2 <;> (show (_, ((_, (s.2 ++ [some (usedEncoding a)]) ++ [none]), r)) = _; rw [show s.2 ++ [some (usedEncoding a)] ++ [none] = s.2 ++ [some (usedEncoding a), none] by simp])
    apply fin
    refine (bind_ok (s' := ((s.1, s.2 ++ [some (usedEncoding a)]), r)) (a := (Z.the "write", Z.str (P.declared (usedEncoding a)))) rfl).trans ?_
    dsimp only
    refine (bind_ok (declares_ok P a _)).trans ?_
    have rest : ∀ c : T, (do
        if (← isText (twW P (.the "root")) (.str (usedMethod a)) "text") = true then do_ (twW P (.the "root")) "_serialize_text(_, _)" [.the "write", ← (twW P (.the "root")).attr "_root" .self]
        else do
          let (qnames, namespaces) ← (twW P (.the "root")).pair (← (twW P (.the "root")).call "_namespaces(_, _)" [← (twW P (.the "root")).attr "_root" .self, (a.dflt.map zo).getD (twW P (.the "root")).none])
          let serialize ← (twW P (.the "root")).call "_serialize[_]" [.str (usedMethod a)]
          do_ (twW P (.the "root")) "_(_, _, _, _, short_empty_elements=_)" [serialize, .the "write", ← (twW P (.the "root")).attr "_root" .self, qnames, namespaces, (a.short.map Z.bo).getD ((twW P (.the "root")).bool true)] : M (Q Out) Z Unit)
        ((c, s.2 ++ [some (usedEncoding a)]), r) = (match (content P a).2 with | some e => .error e | none => .ok (), ((c ++ (content P a).1, s.2 ++ [some (usedEncoding a)]), r)) := by
      intro c
      refine (bind_ok (s' := ((c, s.2 ++ [some (usedEncoding a)]), r)) (a := decide (usedMethod a = cs "text")) rfl).trans ?_
      unfold content
      by_cases t : usedMethod a = cs "text"
      · rw [if_pos (by simpa using t), if_pos t]
        refine (bind_ok (s' := ((c, s.2 ++ [some (usedEncoding a)]), r)) (a := Z.the "root") rfl).trans ?_
        show ((say P.text >>= fun _ => pure ()) : M (Q Out) Z Unit) _ = _
        rw [bind_run]; unfold say; cases P.text.2 <;> rfl
      · rw [if_neg (by simpa using t), if_neg t]
        refine (bind_ok (s' := ((c, s.2 ++ [some (usedEncoding a)]), r)) (a := Z.the "root") rfl).trans ?_
        have dz : (a.dflt.map zo).getD (twW P (.the "root")).none = zo (a.dflt.getD none) := by rcases a.dflt with _ | _ | _ <;> rfl
        have oo : ∀ d, oz (zo d) = d := by intro d; cases d <;> rfl
        have sz : (a.short.map Z.bo).getD ((twW P (.the "root")).bool true) = .bo (a.short.getD true) := by rcases a.short with _ | _ <;> rfl
        rw [dz, sz]
        generalize a.dflt.getD none = d
        have nm : (twW P (.the "root")).call "_namespaces(_, _)" [.the "root", zo d] = match P.names d with | some e => raise e | none => give (.tup [.tup [.the "qnames", zo d], .tup [.the "namespaces", zo d]]) := by
          show (match P.names (oz (zo d)) with | some e => raise e | none => give (.tup [.tup [.the "qnames", zo d], .tup [.the "namespaces", zo d]]) : M (Q Out) Z Z) = _
          rw [oo]
        rw [nm]
        cases P.names d with
        | some e => show (Except.error e, ((c, _), r)) = (Except.error e, ((c ++ [], _), r)); rw [List.append_nil]
        | none =>
          show ((if oz (zo d) = oz (zo d) then say (P.ser (usedMethod a) (oz (zo d)) (a.short.getD true)) else no "names" : M (Q Out) Z Z) >>= fun _ => pure ()) _ = _
          rw [if_pos rfl, oo, bind_run]; unfold say; cases (P.ser (usedMethod a) d (a.short.getD true)).2 <;> rfl
    by_cases d : Declares P a
    · rw [if_pos d] at hh
      rw [if_pos (by simpa using d), ← hh]
      exact rest _
    · rw [if_neg d] at hh
      rw [if_neg (by simpa using d), ← hh]
      refine (rest s.1).trans ?_
      rw [List.append_nil]

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- The law leaves one outcome only. -/
theorem write_one {f g : TwFn} (h : WriteLaw f) (h' : WriteLaw g) (P : Parts) (a : Args) (s : Out) (r : List (List Z)) (m : usedMethod a ∈ methods) :
    f P (.the "root") (.self, .the "file", a.z) (s, r) = g P (.the "root") (.self, .the "file", a.z) (s, r) := by
  obtain ⟨x, x1, x2, e⟩ := (h P a s r).2.2 m
  obtain ⟨y, y1, y2, e'⟩ := (h' P a s r).2.2 m
  have : x = y := by by_cases d : Declares P a; rw [x1 d, y1 d]; rw [x2 d, y2 d]
  rw [e, e', this]
/-- A serializer that shows what it got -/
def P0 : Parts := ⟨fun e => if e = cs "unicode" then cs "utf-8" else e, fun _ => none, fun m d b => (m ++ [58] ++ d.getD [45] ++ [if b then 49 else 48], none), (cs "text", none)⟩
def wrote (r : Res (Q Out) Z Unit) : T × List (Option T) := r.2.1
theorem write_at {f : TwFn} (h : WriteLaw f) (a : Args) (m : usedMethod a ∈ methods) : wrote (f P0 (.the "root") (.self, .the "file", a.z) (([], []), [])) = wrote (twReal P0 (.the "root") (.self, .the "file", a.z) (([], []), [])) :=
  congrArg wrote (write_one h writeReal_proven P0 a _ _ m)
/-- UTF-8 in capitals gets a declaration; the encoding is UTF-8 by default; `xml_declaration=False` counts as None; the declaration names `unicode`; empty elements are long by default; the default namespace is forgotten; HTML gets a declaration too -/
theorem write_wrong :
    ¬WriteLaw (fun P r => treeWrite { twW P r with call := fun m a => match m, a with | "_.lower()", [x] => give x | m, a => (twW P r).call m a }) ∧
    ¬WriteLaw (fun P r a => treeWrite (twW P r) (a.1, a.2.1, { a.2.2 with encoding := some (match a.2.2.encoding.getD .none with | .str (c :: t) => .str (c :: t) | _ => .str (cs "utf-8")) })) ∧
    ¬WriteLaw (fun P r a => treeWrite (twW P r) (a.1, a.2.1, { a.2.2 with decl := match a.2.2.decl with | some (.bo false) => none | d => d })) ∧
    ¬WriteLaw (fun P => twReal { P with declared := id }) ∧
    ¬WriteLaw (fun P r a => treeWrite (twW P r) (a.1, a.2.1, { a.2.2 with short := some (a.2.2.short.getD (.bo false)) })) ∧
    ¬WriteLaw (fun P r a => treeWrite (twW P r) (a.1, a.2.1, { a.2.2 with dflt := none })) ∧
    ¬WriteLaw (fun P r => treeWrite { twW P r with test := fun m a => match m, a with | "_ == _", [.str t, .str u] => give (decide (t = u ∨ (t = cs "html" ∧ u = cs "xml"))) | m, a => (twW P r).test m a }) :=
  ⟨fun h => no (write_at h { encoding := some (some (cs "UTF-8")) } (by decide)), fun h => no (write_at h {} (by decide)),
   fun h => no (write_at h { encoding := some (some (cs "latin-1")), decl := some (some false) } (by decide)), fun h => no (write_at h { encoding := some (some (cs "unicode")), decl := some (some true) } (by decide)),
   fun h => no (write_at h {} (by decide)), fun h => no (write_at h { dflt := some (some (cs "u")) } (by decide)), fun h => no (write_at h { method := some (some (cs "html")), encoding := some (some (cs "latin-1")) } (by decide))⟩
end PyLean.TextLibs.Rt.Tw
