import PyLean.CoreLibs.ValMod.GnWrong

/-!
`Generator._handle_multipart` and `Generator._handle_message_delivery_status` on actual texts: Lib/email/generator.py:269-325, 338-357
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ValMod.Gn

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open Hd (self')
open Hl (Ends cut)
open Wo (joinT)
open Csv (back8 low8)

/-- The generator, and what the message has beside its payload -/
structure Mp where
  w : Wr
  mangle : Bool
  /-- What a clone of the generator writes for a part, or its exception -/
  flat : V → Except V T
  /-- `msg.get_boundary()`, None if there is none -/
  bound : V
  /-- `self._make_boundary(text)` -/
  mkB : T → T
  pre : V
  epi : V
/-- What the file has, the text in the buffer, and the boundary that was set in the message -/
structure Ms where
  out : T
  buf : T
  set : Option T
def Wr.txt (w : Wr) (t : T) : V := if w.bin = true then .byt t else .str t
/-- `t.split('\r\n')` -/
def crlf : T → List T
  | [] => [[]]
  | 13 :: 10 :: r => [] :: crlf r
  | c :: r => TextLibs.Url.consHead c (crlf r)
/-- `t.split(nl)` for a line end -/
def splitNl (nl t : T) : List T := if nl = [13, 10] then crlf t else ValMod.fields (nl.headD 0) t
def ofV : V → T | .str t => t | .byt t => t | _ => []
/-- What `get_payload()` gives for a text in a message without a charset -/
def given (t : T) : T := if sur t = true then shown t else t
def mpC (p : Mp) (pay : V) (n : String) (a : List V) : M Ms V V := match n, a with
  | "_.get_payload()", [_] => pure (match pay with | .str t => .str (given t) | v => v)
  | "_._new_buffer()", [_] => fun s => (.ok (.name "buffer"), { s with buf := [] })
  | "_.clone(_)", [_, _] => pure (.name "clone")
  | "_.flatten(_, unixfrom=_, linesep=_)", [_, part, _, _] => fun s => match p.flat part with | .ok t => (.ok .none, { s with buf := t }) | .error e => (.error e, s)
  | "_.getvalue()", [_] => fun s => (.ok (p.w.txt s.buf), s)
  | "_.get_boundary()", [_] => pure p.bound
  | "_.join(_)", [.str d, .lst l] => pure (.str (joinT d (l.map ofV)))
  | "_.join(_)", [.byt d, .lst l] => pure (.byt (joinT d (l.map ofV)))
  | "_._make_boundary(_)", [_, v] => pure (.str (p.mkB (ofV v)))
  | "_.set_boundary(_)", [_, .str b] => fun s => (.ok .none, { s with set := some b })
  | "fcre.sub(_, _)", [.str _, .str t] => pure (.str (fcre true t))
  | "_._write_lines(_)", [_, .str t] => fun s => match linesF p.w t s.out with | (.ok _, o) => (.ok .none, { s with out := o }) | (.error e, o) => (.error e, { s with out := o })
  | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
  | "_.write(_)", [.name "self", .str t] => fun s => match p.w.put t s.out with | (r, o) => (r, { s with out := o })
  | "_.write(_)", [.name "_fp", v] => fun s => (.ok .none, { s with out := s.out ++ ofV v })
  | "_.split(_)", [v, _] => pure (.lst ((splitNl p.w.nl (ofV v)).map p.w.txt))
  | "_[_]", [.lst l, .int (-1)] => pure (l.getLastD .none)
  | "_[:_]", [.lst l, .int (-1)] => pure (.lst l.dropLast)
  | _, _ => unmodelled
def Bmp (p : Mp) (pay : V) : World Ms V := { vW (fun _ _ => none) cmps with
  call := mpC p pay
  test := fun n a => match n, a with
    | "isinstance(_, str)", [.str _] => pure true
    | "isinstance(_, str)", [_] => pure false
    | "isinstance(_, list)", [.lst _] => pure true
    | "isinstance(_, list)", [_] => pure false
    | "_ == _", [a, b] => pure (ofV a == ofV b)
    | _, _ => unmodelled
  attr := fun n _ => match n with
    | "_NL" => pure (.str p.w.nl)
    | "_encoded_NL" => pure (p.w.txt p.w.nl)
    | "_encoded_EMPTY" => pure (p.w.txt [])
    | "_mangle_from_" => pure (.bool p.mangle)
    | "_fp" => pure (.name "_fp")
    | "preamble" => pure p.pre
    | "epilogue" => pure p.epi
    | _ => unmodelled }
def lenV : V → Nat | .lst l => l.length | _ => 0
def multiF (p : Mp) (pay : V) : Except V Unit × Ms := runG (genMultipart (gW (Bmp p pay)) (lenV pay + 1) (self', .name "msg")) ⟨[], [], none⟩
def statusF (p : Mp) (l : List V) : Except V Unit × Ms := runG (genStatus (gW (Bmp p (.lst l))) (l.length + 1) (self', .name "msg")) ⟨[], [], none⟩
/-- `t` is what the parts give, in order. -/
def Flat (p : Mp) : List V → List T → Prop
  | [], [] => True
  | v :: l, t :: ts => p.flat v = .ok t ∧ Flat p l ts
  | _, _ => False
/-- What a preamble or an epilogue gives: nothing for None, else the text with `>` before `From ` and the line ends of the generator -/
def Edge (p : Mp) (v : V) (o : T) : Prop := (v = .none ∧ o = []) ∨ ∃ t u, v = .str t ∧ (if p.mangle = true then Quoted t u else u = t) ∧ Lines p.w u o none
/-- The text can be written: for a BytesGenerator, it has only ASCII characters and escaped bytes. -/
def Can (p : Mp) (v : V) : Prop := v = .none ∨ ∃ t, v = .str t ∧ ∀ c ∈ t, p.w.ok c = true
def partsOf : V → List V | .none => [] | .lst l => l | v => [v]
/-- Of a text in the place of the parts, that is written as it is: `given t` is `t`, or, if it has surrogates and only bytes, `t` with U+FFFD for each byte that is not ASCII. -/
theorem given_is (t : T) : given t = if sur t = true ∧ t.all back8 = true then t.map (fun c => if c < 128 then c else 0xFFFD) else t := by
  unfold given shown; by_cases h : sur t = true <;> by_cases h2 : t.all back8 = true <;> simp [h, h2]
def MultiLaw (f : Mp → V → Except V Unit × Ms) : Prop := ∀ p, (∀ c ∈ p.w.nl, c < 128) →
  (∀ t, ((∀ c ∈ given t, p.w.ok c = true) → f p (.str t) = (.ok (), ⟨(given t).map p.w.low, [], none⟩)) ∧ ((∃ c ∈ given t, p.w.ok c = false) → f p (.str t) = (.error (p.w.err (given t)), ⟨[], [], none⟩))) ∧
  ∀ pay, (∀ t, pay ≠ .str t) →
    (∀ a v b ts e, partsOf pay = a ++ v :: b → Flat p a ts → p.flat v = .error e → (f p pay).1 = .error e ∧ (f p pay).2.out = [] ∧ (f p pay).2.set = none) ∧
    ∀ ts, Flat p (partsOf pay) ts → Can p p.pre → Can p p.epi → Can p p.bound → (∀ c ∈ p.mkB (joinT p.w.nl ts), p.w.ok c = true) →
      ∃ b b' o1 o2, ((p.bound = .str b ∧ b ≠ [] ∧ (f p pay).2.set = none) ∨ ((p.bound = .none ∨ p.bound = .str []) ∧ b = p.mkB (joinT p.w.nl ts) ∧ (f p pay).2.set = some b)) ∧
        b' = b.map p.w.low ∧ Edge p p.pre o1 ∧ Edge p p.epi o2 ∧ (f p pay).1 = .ok () ∧
        (f p pay).2.out = (if isNoneV p.pre = true then [] else o1 ++ p.w.nl) ++ cs "--" ++ b' ++ p.w.nl ++ joinT (p.w.nl ++ cs "--" ++ b' ++ p.w.nl) ts ++ p.w.nl ++ cs "--" ++ b' ++ cs "--" ++ p.w.nl ++ o2
/-- The blocks are the texts without the line end at the end of each, and there is a line end between two. -/
def StatusLaw (f : Mp → List V → Except V Unit × Ms) : Prop := ∀ p, p.w.nl = [10] ∨ p.w.nl = [13] ∨ p.w.nl = [13, 10] → ∀ l,
  (∀ a v b ts e, l = a ++ v :: b → Flat p a ts → p.flat v = .error e → (f p l).1 = .error e ∧ (f p l).2.out = []) ∧
  ∀ ts, Flat p l ts → ∃ bs : List T, bs.length = ts.length ∧ (∀ (i : Nat) (t b : T), ts[i]? = some t → bs[i]? = some b → t = b ++ p.w.nl ∨ (b = t ∧ ¬p.w.nl <:+ t)) ∧
    (f p l).1 = .ok () ∧ (f p l).2.out = joinT p.w.nl bs

/-! ### Splitting -/

theorem fields_pos (d : Nat) : ∀ t : T, ValMod.fields d t ≠ []
  | [] => by simp [ValMod.fields]
  | c :: t => by
    unfold ValMod.fields; split
    · simp
    · cases ValMod.fields d t <;> simp [TextLibs.Url.consHead]
theorem crlf_pos (t : T) : crlf t ≠ [] := by
  fun_induction crlf t with
  | case1 => simp
  | case2 => simp
  | case3 c r h ih => cases hq : crlf r <;> simp [TextLibs.Url.consHead]
theorem join_consHead (nl : T) (c : Nat) (l : List T) (h : l ≠ []) : joinT nl (TextLibs.Url.consHead c l) = c :: joinT nl l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a r => cases r with
    | nil => rfl
    | cons b r => show joinT nl ((c :: a) :: b :: r) = _; rw [Wo.joinW_cons nl (c :: a) (b :: r) (by simp), Wo.joinW_cons nl a (b :: r) (by simp)]; simp

/-! ### The parts -/

theorem ofV_txt (w : Wr) (t : T) : ofV (w.txt t) = t := by unfold Wr.txt; cases w.bin <;> rfl
theorem ofV_map (w : Wr) (l : List T) : (l.map w.txt).map ofV = l := by rw [List.map_map]; exact (List.map_congr_left (g := id) fun t _ => ofV_txt w t).trans (List.map_id _)
theorem join_run (p : Mp) (pay : V) (d : T) (l : List T) (s : Ms) : (Bmp p pay).call "_.join(_)" [p.w.txt d, .lst (l.map p.w.txt)] s = (.ok (p.w.txt (joinT d l)), s) := by
  have h := ofV_map p.w l
  unfold Wr.txt at h ⊢
  cases hb : p.w.bin <;> rw [hb] at h <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢
  · show ((.ok (.str (joinT d ((l.map _).map ofV))), s) : Except V V × Ms) = _; rw [h]
  · show ((.ok (.byt (joinT d ((l.map _).map ofV))), s) : Except V V × Ms) = _; rw [h]
theorem part_run (p : Mp) (pay v : V) (s : Ms) : flatPart (Bmp p pay) self' v s = match p.flat v with | .ok t => (.ok (p.w.txt t), { s with buf := t }) | .error e => (.error e, { s with buf := [] }) := by
  have a1 : (Bmp p pay).call "_._new_buffer()" [self'] s = (.ok (.name "buffer"), { s with buf := [] }) := rfl
  have a2 : ∀ s, (Bmp p pay).call "_.clone(_)" [self', .name "buffer"] s = (.ok (.name "clone"), s) := fun _ => rfl
  have a3 : ∀ s, (Bmp p pay).attr "_NL" self' s = (.ok (.str p.w.nl), s) := fun _ => rfl
  have a4 : ∀ s, (Bmp p pay).call "_.flatten(_, unixfrom=_, linesep=_)" [.name "clone", v, (Bmp p pay).bool false, .str p.w.nl] s = (match p.flat v with | .ok t => (.ok .none, { s with buf := t }) | .error e => (.error e, s)) := fun _ => rfl
  have a5 : ∀ s, (Bmp p pay).call "_.getvalue()" [.name "buffer"] s = (.ok (p.w.txt s.buf), s) := fun _ => rfl
  unfold flatPart do_
  simp only [bind_run, a1, a2, a3, a4]
  cases p.flat v with
  | error e => rfl
  | ok t => simp only [pure_run, a5]
def partStep (p : Mp) (pay : V) : List V → V → M Ms V (List V) := fun l v => do return l ++ [← flatPart (Bmp p pay) self' v]
theorem parts_ok (p : Mp) (pay : V) : ∀ (l : List V) (ts : List T) (acc : List V) (s : Ms), Flat p l ts → ∃ b, listF (partStep p pay) l acc s = (.ok (acc ++ ts.map p.w.txt), { s with buf := b })
  | [], [], acc, s, _ => ⟨s.buf, by rw [listF_nil]; simp [pure_run]⟩
  | v :: l, t :: ts, acc, s, h => by
    obtain ⟨b, ih⟩ := parts_ok p pay l ts (acc ++ [p.w.txt t]) { s with buf := t } h.2
    refine ⟨b, ?_⟩
    rw [listF_cons]; unfold partStep; rw [bind_run, part_run, h.1]
    show listF (partStep p pay) l (acc ++ [p.w.txt t]) { s with buf := t } = _
    rw [ih]; simp
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
theorem parts_bad (p : Mp) (pay : V) (a : List V) (v : V) (b : List V) (ts : List T) (e : V) (s : Ms) (h : Flat p a ts) (he : p.flat v = .error e) : ∃ q, listF (partStep p pay) (a ++ v :: b) [] s = (.error e, { s with buf := q }) := by
  obtain ⟨q, h1⟩ := parts_ok p pay a ts [] s h
  refine ⟨[], ?_⟩
  rw [listF_append, h1]; dsimp only
  rw [listF_cons]; unfold partStep; rw [bind_run, part_run, he]

/-! ### What is written -/

theorem emit_m (p : Mp) (pay : V) (t : T) (s : Ms) (h : ∀ c ∈ t, p.w.ok c = true) : emit (Bmp p pay) self' (.str t) s = (.ok (), { s with out := s.out ++ t.map p.w.low }) := by
  unfold emit do_
  rw [bind_run, show (Bmp p pay).call "_.write(_)" [self', .str t] s = (match p.w.put t s.out with | (r, o) => (r, { s with out := o })) from rfl]
  unfold Wr.put; rw [if_pos (List.all_eq_true.2 h)]; rfl
theorem edge_run (p : Mp) (hw : ∀ c ∈ p.w.nl, c < 128) (pay : V) (n : String) (v : V) (t : T) (hv : v = .str t) (hn : ∀ s, (Bmp p pay).attr n (.name "msg") s = (.ok v, s)) (hc : ∀ c ∈ t, p.w.ok c = true) (s : Ms) :
    ∃ o, Edge p v o ∧ edgeText (Bmp p pay) n self' (.name "msg") s = (.ok (), { s with out := s.out ++ o }) := by
  subst hv
  have h0 : ∀ s, (Bmp p pay).attr "_mangle_from_" self' s = (.ok (.bool p.mangle), s) := fun _ => rfl
  have h1 : ∀ s, (Bmp p pay).truth (.bool p.mangle) s = (.ok p.mangle, s) := fun _ => rfl
  have h2 : ∀ s, (Bmp p pay).call "fcre.sub(_, _)" [(Bmp p pay).s ">From ", .str t] s = (.ok (.str (fcre true t)), s) := fun _ => rfl
  have fc : ∀ (b : Bool) (t : T), (∀ c ∈ t, p.w.ok c = true) → ∀ c ∈ fcre b t, p.w.ok c = true := by
    intro b t; induction t generalizing b with
    | nil => intro _ c hc; cases hc
    | cons x r ih =>
      intro h c hc
      have h' : ∀ c ∈ r, p.w.ok c = true := fun c hc => h c (by simp [hc])
      unfold fcre at hc; split at hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · unfold Wr.ok back8; simp
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact h c (by simp)
          · exact ih _ h' c hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact h c (by simp)
        · exact ih _ h' c hc
  have hk : ∀ c ∈ (if p.mangle = true then fcre true t else t), p.w.ok c = true := by split; exact fc true t hc; exact hc
  obtain ⟨o, x, g1, g2⟩ := linesLaw_proven p.w (if p.mangle = true then fcre true t else t) s.out hw
  have hx : x = none := by
    rcases g1 with ⟨_, h, _⟩ | ⟨a, l, b, u, h3, _, _, ⟨c, hc, h4⟩, _⟩
    · exact h
    · rw [hk c (by rw [h3]; simp [hc])] at h4; cases h4
  subst hx
  have wl : do_ (Bmp p pay) "_._write_lines(_)" [self', .str (if p.mangle = true then fcre true t else t)] s = (.ok (), { s with out := s.out ++ o }) := by
    unfold do_
    rw [bind_run, show ∀ u, (Bmp p pay).call "_._write_lines(_)" [self', .str u] s = (match linesF p.w u s.out with | (.ok _, o) => (.ok .none, { s with out := o }) | (.error e, o) => (.error e, { s with out := o })) from fun _ => rfl, g2]
    rfl
  refine ⟨o, .inr ⟨t, _, rfl, ?_, g1⟩, ?_⟩
  · cases p.mangle with
    | true => exact fcre_ok t
    | false => rfl
  · unfold edgeText mangled
    cases hm : p.mangle <;> rw [hm] at h0 h1 wl <;> simp only [Bool.false_eq_true, ite_true, ite_false] at wl <;>
      simp only [bind_run, h0, h1, h2, hn, ite_true, ite_false, Bool.false_eq_true] <;> exact wl
theorem bound_run (p : Mp) (hw : ∀ c ∈ p.w.nl, c < 128) (pay : V) (b : T) (hb : ∀ c ∈ b, p.w.ok c = true) (last : Bool) (s : Ms) :
    EmailMod.bound (Bmp p pay) self' (.str b) last s = (.ok (), { s with out := s.out ++ (p.w.nl ++ cs "--" ++ b.map p.w.low ++ (if last = true then cs "--" else []) ++ p.w.nl) }) := by
  have nle := nl_ok p.w hw
  have low : ∀ c, c < 128 → p.w.ok c = true ∧ p.w.low c = c := by intro c h; unfold Wr.ok Wr.low back8 low8; simp [h]
  have a1 : ∀ s, (Bmp p pay).attr "_NL" self' s = (.ok (.str p.w.nl), s) := fun _ => rfl
  have a2 : ∀ a b s, add (Bmp p pay) (.str a) (.str b) s = (.ok (.str (a ++ b)), s) := fun _ _ _ => rfl
  have nl1 : ∀ c ∈ p.w.nl, p.w.ok c = true := List.all_eq_true.1 nle.1
  have dd : cs "--" = [45, 45] := by decide
  have d1 : (cs "--").map p.w.low = cs "--" := by rw [dd]; simp [(low 45 (by decide)).2]
  have d2 : ∀ c ∈ cs "--", p.w.ok c = true := by intro c hc; have : c = 45 := by simpa [dd] using hc
                                                 subst this; exact (low 45 (by decide)).1
  unfold EmailMod.bound
  cases last
  all_goals
    simp only [bind_run, a1, show (Bmp p pay).s "--" = V.str (cs "--") from rfl, a2, pure_run, ite_true, ite_false, Bool.false_eq_true]
    rw [emit_m]
    · simp [nle.2, d1]
    · intro c hc; simp only [List.mem_append] at hc
      have h5 : c ∈ p.w.nl ∨ c ∈ cs "--" ∨ c ∈ b := by grind
      rcases h5 with h | h | h
      · exact nl1 c h
      · exact d2 c h
      · exact hb c h
theorem fpw_run (p : Mp) (pay : V) (t : T) (s : Ms) : do_ (Bmp p pay) "_.write(_)" [.name "_fp", p.w.txt t] s = (.ok (), { s with out := s.out ++ t }) := by
  unfold do_; rw [bind_run, show ∀ v, (Bmp p pay).call "_.write(_)" [.name "_fp", v] s = (.ok .none, { s with out := s.out ++ ofV v }) from fun _ => rfl, ofV_txt]; rfl
theorem each_run (p : Mp) (hw : ∀ c ∈ p.w.nl, c < 128) (pay : V) (b : T) (hb : ∀ c ∈ b, p.w.ok c = true) : ∀ (ts : List T) (s : Ms),
    eachX (fun (_ : Unit) text => do EmailMod.bound (Bmp p pay) self' (.str b) false; do_ (Bmp p pay) "_.write(_)" [← (Bmp p pay).attr "_fp" self', text]) (ts.map p.w.txt) () s =
      (.ok (), { s with out := s.out ++ ts.flatMap fun t => (p.w.nl ++ cs "--" ++ b.map p.w.low ++ p.w.nl) ++ t })
  | [], s => by simp [eachX, pure_run]
  | t :: ts, s => by
    rw [List.map_cons, eachX, bind_run, bind_run, bound_run p hw pay b hb]; dsimp only
    rw [bind_run, show ∀ s, (Bmp p pay).attr "_fp" self' s = (.ok (.name "_fp"), s) from fun _ => rfl]; dsimp only
    rw [fpw_run]; dsimp only
    rw [each_run p hw pay b hb ts]; simp
theorem join_flat (d t : T) (ts : List T) : joinT d (t :: ts) = t ++ ts.flatMap (d ++ ·) := by
  induction ts generalizing t with
  | nil => simp [joinT, TextLibs.Url.joinWith]
  | cons x r ih => rw [Wo.joinW_cons _ _ _ (by simp), ih]; simp

theorem edge_one {p : Mp} {v : V} {o o' : T} {t : T} (h : Edge p v o) (h' : Edge p v o') (hv : v = .str t) (ht : ∀ c ∈ t, p.w.ok c = true) : o = o' := by
  subst hv
  rcases h with ⟨h, _⟩ | ⟨t1, u, h1, h2, h3⟩
  · cases h
  rcases h' with ⟨h, _⟩ | ⟨t2, u', h4, h5, h6⟩
  · cases h
  injection h1 with h1; subst h1; injection h4 with h4; subst h4
  have : u = u' := by
    cases hm : p.mangle <;> rw [hm] at h2 h5 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 h5
    · rw [h2, h5]
    · rw [quoted_one h2, quoted_one h5]
  subst this
  rcases h3 with ⟨_, _, w, a1, a2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, a3⟩
  · rcases h6 with ⟨_, _, w', b1, b2⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, b3⟩
    · rw [a2, b2, Hl.ends_one a1 b1]
    · cases b3
  · cases a3
theorem write_run (p : Mp) (hw : ∀ c ∈ p.w.nl, c < 128) (pay : V) (ts : List T) (s0 : T) (hp : Can p p.pre) (he : Can p p.epi) (hb : Can p p.bound) (hm : ∀ c ∈ p.mkB (joinT p.w.nl ts), p.w.ok c = true) :
    ∃ b b' o1 o2 set, ((p.bound = .str b ∧ b ≠ [] ∧ set = none) ∨ ((p.bound = .none ∨ p.bound = .str []) ∧ b = p.mkB (joinT p.w.nl ts) ∧ set = some b)) ∧ b' = b.map p.w.low ∧ Edge p p.pre o1 ∧ Edge p p.epi o2 ∧
      writeParts (Bmp p pay) self' (.name "msg") (ts.map p.w.txt) ⟨[], s0, none⟩ = (.ok (), ⟨(if isNoneV p.pre = true then [] else o1 ++ p.w.nl) ++ cs "--" ++ b' ++ p.w.nl ++ joinT (p.w.nl ++ cs "--" ++ b' ++ p.w.nl) ts ++ p.w.nl ++ cs "--" ++ b' ++ cs "--" ++ p.w.nl ++ o2, s0, set⟩) := by
  have nle := nl_ok p.w hw
  have low : ∀ c, c < 128 → p.w.ok c = true ∧ p.w.low c = c := by intro c h; unfold Wr.ok Wr.low back8 low8; simp [h]
  have dd : cs "--" = [45, 45] := by decide
  have d1 : (cs "--").map p.w.low = cs "--" := by rw [dd]; simp [(low 45 (by decide)).2]
  have d2 : ∀ c ∈ cs "--", p.w.ok c = true := by intro c hc; have : c = 45 := by simpa [dd] using hc
                                                 subst this; exact (low 45 (by decide)).1
  have nl1 : ∀ c ∈ p.w.nl, p.w.ok c = true := List.all_eq_true.1 nle.1
  have a1 : ∀ s, (Bmp p pay).attr "_NL" self' s = (.ok (.str p.w.nl), s) := fun _ => rfl
  have a2 : ∀ a b s, add (Bmp p pay) (.str a) (.str b) s = (.ok (.str (a ++ b)), s) := fun _ _ _ => rfl
  have a3 : ∀ s, (Bmp p pay).call "_.get_boundary()" [.name "msg"] s = (.ok p.bound, s) := fun _ => rfl
  have a4 : ∀ s, (Bmp p pay).attr "_encoded_NL" self' s = (.ok (p.w.txt p.w.nl), s) := fun _ => rfl
  have a5 : ∀ t s, (Bmp p pay).call "_._make_boundary(_)" [self', p.w.txt t] s = (.ok (.str (p.mkB t)), s) := fun t s => by
    show ((.ok (.str (p.mkB (ofV (p.w.txt t)))), s) : Except V V × Ms) = _; rw [ofV_txt]
  have a6 : ∀ b s, do_ (Bmp p pay) "_.set_boundary(_)" [.name "msg", .str b] s = (.ok (), { s with set := some b }) := fun _ _ => rfl
  have a7 : ∀ s, (Bmp p pay).attr "preamble" (.name "msg") s = (.ok p.pre, s) := fun _ => rfl
  have a8 : ∀ s, (Bmp p pay).attr "epilogue" (.name "msg") s = (.ok p.epi, s) := fun _ => rfl
  have a9 : ∀ s, (Bmp p pay).attr "_fp" self' s = (.ok (.name "_fp"), s) := fun _ => rfl
  have hb0 : ∃ b set, ((p.bound = .str b ∧ b ≠ [] ∧ set = none) ∨ ((p.bound = .none ∨ p.bound = .str []) ∧ b = p.mkB (joinT p.w.nl ts) ∧ set = some b)) ∧ (∀ c ∈ b, p.w.ok c = true) ∧
      (∀ (k : V → M Ms V Unit), ((Bmp p pay).truth p.bound >>= fun x => if x = false then ((Bmp p pay).attr "_encoded_NL" self' >>= fun nl => (Bmp p pay).call "_.join(_)" [nl, (Bmp p pay).lst (ts.map p.w.txt)] >>= fun j => (Bmp p pay).call "_._make_boundary(_)" [self', j] >>= fun b => do_ (Bmp p pay) "_.set_boundary(_)" [.name "msg", b] >>= fun _ => k b) else k p.bound) ⟨[], s0, none⟩ = k (.str b) ⟨[], s0, set⟩) := by
    have mk1 : (∀ (k : V → M Ms V Unit), ((Bmp p pay).attr "_encoded_NL" self' >>= fun nl => (Bmp p pay).call "_.join(_)" [nl, (Bmp p pay).lst (ts.map p.w.txt)] >>= fun j => (Bmp p pay).call "_._make_boundary(_)" [self', j] >>= fun b => do_ (Bmp p pay) "_.set_boundary(_)" [.name "msg", b] >>= fun _ => k b) ⟨[], s0, none⟩ = k (.str (p.mkB (joinT p.w.nl ts))) ⟨[], s0, some (p.mkB (joinT p.w.nl ts))⟩) := by
      intro k
      rw [bind_run, a4]; dsimp only
      rw [bind_run, show (Bmp p pay).lst = V.lst from rfl, join_run]; dsimp only
      rw [bind_run, a5]; dsimp only
      rw [bind_run, a6]
    rcases hb with h | ⟨t, h, h2⟩
    · refine ⟨_, _, .inr ⟨.inl h, rfl, rfl⟩, hm, fun k => ?_⟩
      rw [bind_run, h, show (Bmp p pay).truth .none ⟨[], s0, none⟩ = (.ok false, ⟨[], s0, none⟩) from rfl]; dsimp only
      rw [if_pos rfl]; exact mk1 k
    · cases t with
      | nil =>
        refine ⟨_, _, .inr ⟨.inr h, rfl, rfl⟩, hm, fun k => ?_⟩
        rw [bind_run, h, show (Bmp p pay).truth (.str []) ⟨[], s0, none⟩ = (.ok false, ⟨[], s0, none⟩) from rfl]; dsimp only
        rw [if_pos rfl]; exact mk1 k
      | cons c t =>
        refine ⟨_, _, .inl ⟨h, by simp, rfl⟩, h2, fun k => ?_⟩
        rw [bind_run, h, show (Bmp p pay).truth (.str (c :: t)) ⟨[], s0, none⟩ = (.ok true, ⟨[], s0, none⟩) from rfl]; dsimp only
        rw [if_neg (by simp)]
  obtain ⟨b, set, g1, g2, g3⟩ := hb0
  have en : ∀ s, emitNL (Bmp p pay) self' s = (.ok (), { s with out := s.out ++ p.w.nl }) := fun s => by
    unfold emitNL; rw [bind_run, a1]; dsimp only; rw [emit_m p pay _ _ nl1, nle.2]
  have hpre : ∃ o1, Edge p p.pre o1 ∧ ∀ (k : M Ms V Unit) s, ((Bmp p pay).attr "preamble" (.name "msg") >>= fun x => if (Bmp p pay).isNone x = false then (edgeText (Bmp p pay) "preamble" self' (.name "msg") >>= fun _ => emitNL (Bmp p pay) self' >>= fun _ => k) else k) s = k { s with out := s.out ++ if isNoneV p.pre = true then [] else o1 ++ p.w.nl } := by
    rcases hp with h | ⟨t, h, h2⟩
    · refine ⟨[], .inl ⟨h, rfl⟩, fun k s => ?_⟩
      rw [bind_run, a7, h]; simp [show (Bmp p pay).isNone .none = true from rfl, isNoneV]
    · have q := fun s => edge_run p hw pay "preamble" p.pre t h a7 h2 s
      obtain ⟨o, h3, _⟩ := q ⟨[], [], none⟩
      refine ⟨o, h3, fun k s => ?_⟩
      obtain ⟨o', h4, h5⟩ := q s
      have : o' = o := edge_one h4 h3 h h2
      subst this
      rw [bind_run, a7, h]; dsimp only
      rw [if_pos (show (Bmp p pay).isNone (.str t) = false from rfl), bind_run, h5]; dsimp only
      rw [bind_run, en]; simp [isNoneV]
  have hepi : ∃ o2, Edge p p.epi o2 ∧ ∀ s, ((Bmp p pay).attr "epilogue" (.name "msg") >>= fun x => if (Bmp p pay).isNone x = false then edgeText (Bmp p pay) "epilogue" self' (.name "msg") else pure ()) s = (.ok (), { s with out := s.out ++ o2 }) := by
    rcases he with h | ⟨t, h, h2⟩
    · refine ⟨[], .inl ⟨h, rfl⟩, fun s => ?_⟩
      rw [bind_run, a8, h]; simp [show (Bmp p pay).isNone .none = true from rfl, pure_run]
    · have q := fun s => edge_run p hw pay "epilogue" p.epi t h a8 h2 s
      obtain ⟨o, h3, _⟩ := q ⟨[], [], none⟩
      refine ⟨o, h3, fun s => ?_⟩
      obtain ⟨o', h4, h5⟩ := q s
      have : o' = o := edge_one h4 h3 h h2
      subst this
      rw [bind_run, a8, h]; dsimp only
      rw [if_pos (show (Bmp p pay).isNone (.str t) = false from rfl), h5]
  obtain ⟨o1, p1, p2⟩ := hpre
  obtain ⟨o2, e1, e2⟩ := hepi
  refine ⟨b, _, o1, o2, set, g1, rfl, p1, e1, ?_⟩
  unfold writeParts
  rw [bind_run, a3]
  dsimp only
  refine (g3 _).trans ?_
  refine (p2 _ _).trans ?_
  rw [bind_run, show (Bmp p pay).s "--" = V.str (cs "--") from rfl, a2]; dsimp only
  rw [bind_run, a1]; dsimp only
  rw [bind_run, a2]; dsimp only
  rw [bind_run, emit_m _ _ _ _ (by intro c hc; simp only [List.mem_append] at hc; rcases hc with (hc | hc) | hc; exact d2 c hc; exact g2 c hc; exact nl1 c hc)]
  dsimp only
  rw [List.map_append, List.map_append, d1, nle.2]
  cases ts with
  | nil =>
    rw [if_neg (by simp)]
    simp only [List.map_nil, List.tail_nil, eachX, bind_run, pure_run]
    rw [bound_run p hw pay b g2]; dsimp only
    refine (e2 _).trans ?_
    simp [joinT, TextLibs.Url.joinWith]
  | cons t ts =>
    rw [if_pos (by simp)]
    simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, bind_run, a9]
    rw [fpw_run]; dsimp only
    have er := each_run p hw pay b g2 ts
    rw [er]; dsimp only
    rw [bound_run p hw pay b g2]; dsimp only
    refine (e2 _).trans ?_
    rw [join_flat]
    simp

/-! ### The two methods -/

theorem sim_edge (p : Mp) (pay : V) (n : String) : Sim (edgeText (gW (Bmp p pay)) n self' (.name "msg")) (edgeText (Bmp p pay) n self' (.name "msg")) := by
  unfold edgeText mangled do_; sim
theorem sim_bound (p : Mp) (pay b : V) (l : Bool) : Sim (EmailMod.bound (gW (Bmp p pay)) self' b l) (EmailMod.bound (Bmp p pay) self' b l) := by
  unfold EmailMod.bound emit do_; sim
theorem sim_write (p : Mp) (pay : V) (l : List V) : Sim (writeParts (gW (Bmp p pay)) self' (.name "msg") l) (writeParts (Bmp p pay) self' (.name "msg") l) := by
  have e1 : ∀ x, Sim (emit (gW (Bmp p pay)) self' x) (emit (Bmp p pay) self' x) := fun x => by unfold emit do_; sim
  have e2 : Sim (emitNL (gW (Bmp p pay)) self') (emitNL (Bmp p pay) self') := by unfold emitNL emit do_; sim
  have e3 : ∀ x, Sim (do_ (gW (Bmp p pay)) "_.write(_)" x) (do_ (Bmp p pay) "_.write(_)" x) := fun x => by unfold do_; sim
  have e4 : ∀ x, Sim (do_ (gW (Bmp p pay)) "_.set_boundary(_)" x) (do_ (Bmp p pay) "_.set_boundary(_)" x) := fun x => by unfold do_; sim
  unfold writeParts
  repeat' (first
    | with_reducible exact sim_edge p pay _ | with_reducible exact sim_bound p pay _ _ | with_reducible exact e1 _ | with_reducible exact e2 | with_reducible exact e3 _ | with_reducible exact e4 _
    | with_reducible exact Sim.pure _ | (with_reducible apply Sim.ite) | (with_reducible refine Sim.eachX _ _ fun _ _ _ => ?_) | (with_reducible refine Sim.bind ?_ ?_) | (with_reducible intro _; try dsimp only) | (with_reducible refine Sim.bind ?_ ?_) | exact Sim.up _ | exact e3 _ | apply Sim.ite)
theorem sim_part (p : Mp) (pay v : V) : Sim (flatPart (gW (Bmp p pay)) self' v) (flatPart (Bmp p pay) self' v) := by unfold flatPart do_; sim
/-- `_handle_multipart` for the parts -/
def multi2 (p : Mp) (pay : V) : M Ms V Unit := listF (partStep p pay) (partsOf pay) [] >>= fun l => writeParts (Bmp p pay) self' (.name "msg") l
theorem multi_run (p : Mp) (pay : V) (h : ∀ t, pay ≠ .str t) : multiF p pay = multi2 p pay ⟨[], [], none⟩ := by
  unfold multiF
  have a1 : ∀ a c, (gW (Bmp p pay)).call "_.get_payload()" [.name "msg"] ⟨a, c⟩ = (.ok pay, ⟨a, c⟩) := by
    intro a c; cases pay with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  have a2 : ∀ a c, (gW (Bmp p pay)).test "isinstance(_, str)" [pay] ⟨a, c⟩ = (.ok false, ⟨a, c⟩) := by
    intro a c; cases pay with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  have key : SimAt (genMultipart (gW (Bmp p pay)) (lenV pay + 1) (self', .name "msg")) (multi2 p pay) ⟨[], [], none⟩ := by
    intro c
    unfold genMultipart; dsimp only
    rw [bind_run, a1]; dsimp only
    have one : (∀ l, pay ≠ .lst l) → pay ≠ .none → SimAt (do writeParts (gW (Bmp p pay)) self' (.name "msg") [← flatPart (gW (Bmp p pay)) self' pay]) (multi2 p pay) ⟨[], [], none⟩ := by
      intro h1 h2
      have hp : partsOf pay = [pay] := by
        cases pay with
        | none => exact absurd rfl h2
        | lst l => exact absurd rfl (h1 l)
        | _ => rfl
      have : multi2 p pay = (do writeParts (Bmp p pay) self' (.name "msg") [← flatPart (Bmp p pay) self' pay]) := by
        funext s
        unfold multi2; rw [hp, bind_run, listF_cons, bind_run]; unfold partStep; rw [bind_run]
        rcases flatPart (Bmp p pay) self' pay s with ⟨_ | _, _⟩ <;> rfl
      rw [this]
      exact Sim.at (Sim.bind (sim_part p pay pay) fun x => sim_write p pay [x]) _
    by_cases h0 : pay = .none
    · subst h0
      rw [if_pos (show (gW (Bmp p .none)).isNone .none = true from rfl)]
      exact sim_write p .none [] _ c
    · have hn : (gW (Bmp p pay)).isNone pay = false := by
        cases pay with
        | none => exact absurd rfl h0
        | _ => rfl
      rw [if_neg (by rw [hn]; simp), bind_run, a2]; dsimp only
      rw [if_neg (by simp), bind_run]
      by_cases hl : ∃ l, pay = .lst l
      · obtain ⟨l, rfl⟩ := hl
        rw [show (gW (Bmp p (.lst l))).test "isinstance(_, list)" [.lst l] ⟨⟨[], [], none⟩, c⟩ = (.ok true, ⟨⟨[], [], none⟩, c⟩) from rfl]; dsimp only
        rw [if_neg (by simp)]
        exact Sim.bind (sim_over (Bmp p (.lst l)) (l.length + 1) (.lst l) l rfl (by omega) [] fun b x _ => Sim.bind (sim_part p _ x) fun _ => Sim.pure _) (fun x => sim_write p _ x) _ c
      · rw [show (gW (Bmp p pay)).test "isinstance(_, list)" [pay] ⟨⟨[], [], none⟩, c⟩ = (.ok false, ⟨⟨[], [], none⟩, c⟩) from ?_]
        · dsimp only; rw [if_pos rfl]
          exact one (fun l hl' => hl ⟨l, hl'⟩) h0 c
        · cases pay with
          | lst l => exact absurd ⟨l, rfl⟩ hl
          | _ => rfl
  exact runG_at key
theorem multiLaw_proven : MultiLaw multiF := by
  intro p hw
  refine ⟨fun t => ?_, fun pay hp => ⟨fun a v b ts e h1 h2 h3 => ?_, fun ts h1 h2 h3 h4 h5 => ?_⟩⟩
  · have : Sim (genMultipart (gW (Bmp p (.str t))) 1 (self', .name "msg")) (emit (Bmp p (.str t)) self' (.str (given t))) := by
      intro a c
      have : Sim (emit (gW (Bmp p (.str t))) self' (.str (given t))) (emit (Bmp p (.str t)) self' (.str (given t))) := by unfold emit do_; sim
      exact this a c
    have h0 : multiF p (.str t) = _ := runG_sim this _
    rw [h0]
    refine ⟨fun ht => by rw [emit_m p _ _ _ ht]; simp, fun ⟨c, hc, h⟩ => ?_⟩
    unfold emit do_
    rw [bind_run, show (Bmp p (.str t)).call "_.write(_)" [self', .str (given t)] ⟨[], [], none⟩ = (match p.w.put (given t) [] with | (r, o) => (r, ⟨o, [], none⟩)) from rfl]
    unfold Wr.put
    rw [if_neg (fun h2 => by rw [List.all_eq_true.1 h2 c hc] at h; cases h)]
  · rw [multi_run p pay hp]; unfold multi2
    obtain ⟨q, h4⟩ := parts_bad p pay a v b ts e ⟨[], [], none⟩ h2 h3
    rw [h1, bind_run, h4]; exact ⟨rfl, rfl, rfl⟩
  · rw [multi_run p pay hp]; unfold multi2
    obtain ⟨q, h6⟩ := parts_ok p pay (partsOf pay) ts [] ⟨[], [], none⟩ h1
    rw [bind_run, h6]
    obtain ⟨b, b', o1, o2, set, g1, g2, g3, g4, g5⟩ := write_run p hw pay ts q h2 h3 h4 h5
    rw [List.nil_append]; dsimp only
    rw [g5]
    exact ⟨b, b', o1, o2, g1, g2, g3, g4, rfl, rfl⟩

/-- A split text put together again, and when its last part is empty -/
theorem fields_split (d : Nat) (t : T) : joinT [d] (ValMod.fields d t) = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    unfold ValMod.fields; split
    · rename_i h; subst h; rw [Wo.joinW_cons _ _ _ (fields_pos _ _), ih]; rfl
    · rw [join_consHead _ _ _ (fields_pos _ _), ih]
theorem crlf_split (t : T) : joinT [13, 10] (crlf t) = t := by
  fun_induction crlf t with
  | case1 => rfl
  | case2 r ih => rw [Wo.joinW_cons _ _ _ (crlf_pos _), ih]; rfl
  | case3 c r h ih => rw [join_consHead _ _ _ (crlf_pos _), ih]
theorem last_consHead (c : Nat) (l : List T) (h : l ≠ []) : (TextLibs.Url.consHead c l).getLastD [] = if l.length = 1 then c :: l.getLastD [] else l.getLastD [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a r => cases r with
    | nil => rfl
    | cons b r => rw [if_neg (by simp)]; rfl
theorem fields_end (d : Nat) (u : T) : (ValMod.fields d (u ++ [d])).getLastD [] = [] ∧ (ValMod.fields d (u ++ [d])).length ≠ 1 := by
  induction u with
  | nil => unfold ValMod.fields; simp [ValMod.fields]
  | cons c u ih =>
    rw [List.cons_append]; unfold ValMod.fields; split
    · cases hq : ValMod.fields d (u ++ [d]) with
      | nil => exact absurd hq (fields_pos _ _)
      | cons a r => rw [hq] at ih; exact ⟨ih.1, by simp⟩
    · rw [last_consHead _ _ (fields_pos _ _), if_neg ih.2]
      exact ⟨ih.1, by cases hq : ValMod.fields d (u ++ [d]) with
        | nil => exact absurd hq (fields_pos _ _)
        | cons a r => rw [hq] at ih; exact ih.2⟩
theorem crlf_end (u : T) : (crlf (u ++ [13, 10])).getLastD [] = [] ∧ (crlf (u ++ [13, 10])).length ≠ 1 := by
  fun_induction crlf u with
  | case1 => decide
  | case2 r ih =>
    show (([] : T) :: crlf (r ++ [13, 10])).getLastD [] = [] ∧ (([] : T) :: crlf (r ++ [13, 10])).length ≠ 1
    cases hq : crlf (r ++ [13, 10]) with
    | nil => exact absurd hq (crlf_pos _)
    | cons a l => rw [hq] at ih; exact ⟨ih.1, by simp⟩
  | case3 c r h ih =>
    have : crlf (c :: r ++ [13, 10]) = TextLibs.Url.consHead c (crlf (r ++ [13, 10])) := by
      rw [List.cons_append, crlf]
      intro r' h1 h2
      cases r with
      | nil => simp at h2
      | cons x r => simp at h2; exact h r h1 (by rw [h2.1])
    rw [this, last_consHead _ _ (crlf_pos _), if_neg ih.2]
    exact ⟨ih.1, by cases hq : crlf (r ++ [13, 10]) with
      | nil => exact absurd hq (crlf_pos _)
      | cons a l => rw [hq] at ih; exact ih.2⟩
theorem join_drop (nl : T) (l : List T) (h : l ≠ []) (h2 : l.getLastD [] = []) : joinT nl l = [] ∧ l.dropLast = [] ∨ joinT nl l = joinT nl l.dropLast ++ nl := by
  induction l with
  | nil => exact absurd rfl h
  | cons a r ih => cases r with
    | nil => left; simp at h2; subst h2; exact ⟨rfl, rfl⟩
    | cons b r =>
      right
      rw [Wo.joinW_cons _ _ _ (by simp)]
      rcases ih (by simp) h2 with ⟨h3, h4⟩ | h3
      · rw [h3]; have : r = [] := by cases r with | nil => rfl | cons _ _ => simp at h4
        subst this; simp [joinT, TextLibs.Url.joinWith]
      · rw [h3, show (a :: b :: r).dropLast = a :: (b :: r).dropLast from rfl]
        cases hq : (b :: r).dropLast with
        | nil =>
          rw [hq] at h3
          have : r = [] := by cases r with | nil => rfl | cons _ _ => simp at hq
          subst this; simp at h2; subst h2
          have : nl = [] := by simpa [joinT, TextLibs.Url.joinWith] using h3.symm
          subst this; simp [joinT, TextLibs.Url.joinWith]
        | cons x y => rw [Wo.joinW_cons nl a (x :: y) (by simp)]; simp
theorem split_ok (nl : T) (hn : nl = [10] ∨ nl = [13] ∨ nl = [13, 10]) (t : T) : joinT nl (splitNl nl t) = t ∧ splitNl nl t ≠ [] ∧ ((splitNl nl t).getLastD [] = [] → t = [] ∨ ∃ u, t = u ++ nl ∧ joinT nl (splitNl nl t).dropLast = u) ∧ (nl <:+ t → (splitNl nl t).getLastD [] = []) := by
  have h0 : joinT nl (splitNl nl t) = t := by
    unfold splitNl
    rcases hn with rfl | rfl | rfl
    · rw [if_neg (by decide)]; exact fields_split 10 t
    · rw [if_neg (by decide)]; exact fields_split 13 t
    · rw [if_pos rfl]; exact crlf_split t
  have h1 : splitNl nl t ≠ [] := by unfold splitNl; split; exact crlf_pos t; exact fields_pos _ t
  refine ⟨h0, h1, fun h => ?_, ?_⟩
  · rcases join_drop nl _ h1 h with ⟨h2, _⟩ | h2
    · left; rw [← h0, h2]
    · right; exact ⟨_, by rw [← h2, h0], rfl⟩
  · rintro ⟨u, rfl⟩
    unfold splitNl
    rcases hn with rfl | rfl | rfl
    · rw [if_neg (by decide)]; exact (fields_end 10 u).1
    · rw [if_neg (by decide)]; exact (fields_end 13 u).1
    · rw [if_pos rfl]; exact (crlf_end u).1

/-- A text without the line end at its end -/
def blockOf (nl t : T) : T := if (splitNl nl t).getLastD [] = [] then joinT nl (splitNl nl t).dropLast else t
theorem txt_last (w : Wr) (l : List T) : (l.map w.txt).getLastD .none = if l = [] then .none else w.txt (l.getLastD []) := by
  cases l with
  | nil => rfl
  | cons a r => rw [if_neg (by simp), List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast (by simp), List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]; rfl
theorem block_run (p : Mp) (hn : p.w.nl = [10] ∨ p.w.nl = [13] ∨ p.w.nl = [13, 10]) (pay v : V) (s : Ms) : statusBlock (Bmp p pay) self' v s = match p.flat v with | .ok t => (.ok (p.w.txt (blockOf p.w.nl t)), { s with buf := t }) | .error e => (.error e, { s with buf := [] }) := by
  unfold statusBlock
  rw [bind_run, part_run]
  cases p.flat v with
  | error e => rfl
  | ok t =>
    dsimp only
    obtain ⟨_, hne, _⟩ := split_ok p.w.nl hn t
    have a1 : ∀ s, (Bmp p pay).attr "_encoded_NL" self' s = (.ok (p.w.txt p.w.nl), s) := fun _ => rfl
    have a2 : ∀ x s, (Bmp p pay).call "_.split(_)" [p.w.txt t, x] s = (.ok (.lst ((splitNl p.w.nl t).map p.w.txt)), s) := fun x s => by
      show ((.ok (.lst ((splitNl p.w.nl (ofV (p.w.txt t))).map p.w.txt)), s) : Except V V × Ms) = _; rw [ofV_txt]
    have a3 : ∀ s, (Bmp p pay).truth (.lst ((splitNl p.w.nl t).map p.w.txt)) s = (.ok true, s) := fun s => by
      cases hq : splitNl p.w.nl t with
      | nil => exact absurd hq hne
      | cons a r => rfl
    have a4 : ∀ s, idx (Bmp p pay) (.lst ((splitNl p.w.nl t).map p.w.txt)) ((Bmp p pay).int (-1)) s = (.ok (p.w.txt ((splitNl p.w.nl t).getLastD [])), s) := fun s => by
      show ((.ok (((splitNl p.w.nl t).map p.w.txt).getLastD .none), s) : Except V V × Ms) = _; rw [txt_last, if_neg hne]
    have a5 : ∀ s, (Bmp p pay).attr "_encoded_EMPTY" self' s = (.ok (p.w.txt []), s) := fun _ => rfl
    have a6 : ∀ x s, (Bmp p pay).test "_ == _" [p.w.txt x, p.w.txt []] s = (.ok (x == []), s) := fun x s => by
      show ((.ok (ofV (p.w.txt x) == ofV (p.w.txt [])), s) : Except V Bool × Ms) = _; rw [ofV_txt, ofV_txt]
    have a7 : ∀ s, (Bmp p pay).call "_[:_]" [.lst ((splitNl p.w.nl t).map p.w.txt), (Bmp p pay).int (-1)] s = (.ok (.lst ((splitNl p.w.nl t).dropLast.map p.w.txt)), s) := fun s => by
      rw [List.map_dropLast]; rfl
    unfold blockOf andB
    by_cases h : (splitNl p.w.nl t).getLastD [] = []
    · simp only [bind_run, a1, a2, a3, a4, a5, a6, a7, h, ite_true, BEq.rfl, join_run]
    · have h' : ((splitNl p.w.nl t).getLastD [] == []) = false := by simpa using h
      simp only [bind_run, a1, a2, a3, a4, a5, a6, h, h', ite_true, ite_false, Bool.false_eq_true, pure_run]
def blockStep (p : Mp) (pay : V) : List V → V → M Ms V (List V) := fun l v => do return l ++ [← statusBlock (Bmp p pay) self' v]
theorem blocks_ok (p : Mp) (hn : p.w.nl = [10] ∨ p.w.nl = [13] ∨ p.w.nl = [13, 10]) (pay : V) : ∀ (l : List V) (ts : List T) (acc : List V) (s : Ms), Flat p l ts → ∃ b, listF (blockStep p pay) l acc s = (.ok (acc ++ (ts.map (blockOf p.w.nl)).map p.w.txt), { s with buf := b })
  | [], [], acc, s, _ => ⟨s.buf, by rw [listF_nil]; simp [pure_run]⟩
  | v :: l, t :: ts, acc, s, h => by
    obtain ⟨b, ih⟩ := blocks_ok p hn pay l ts (acc ++ [p.w.txt (blockOf p.w.nl t)]) { s with buf := t } h.2
    refine ⟨b, ?_⟩
    rw [listF_cons]; unfold blockStep; rw [bind_run, block_run p hn, h.1]
    show listF (blockStep p pay) l (acc ++ [p.w.txt (blockOf p.w.nl t)]) { s with buf := t } = _
    rw [ih]; simp
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
theorem statusLaw_proven : StatusLaw statusF := by
  intro p hn l
  have hs : ∀ v, Sim (statusBlock (gW (Bmp p (.lst l))) self' v) (statusBlock (Bmp p (.lst l)) self' v) := fun v => by
    unfold statusBlock andB
    refine Sim.bind (sim_part p _ v) fun _ => ?_
    unfold idx; sim
  have sm : SimAt (genStatus (gW (Bmp p (.lst l))) (l.length + 1) (self', .name "msg")) (do
      let l' ← listF (blockStep p (.lst l)) l []
      do_ (Bmp p (.lst l)) "_.write(_)" [.name "_fp", ← (Bmp p (.lst l)).call "_.join(_)" [p.w.txt p.w.nl, .lst l']]) ⟨[], [], none⟩ := by
    intro c
    unfold genStatus; dsimp only
    rw [bind_run, show (gW (Bmp p (.lst l))).call "_.get_payload()" [.name "msg"] ⟨⟨[], [], none⟩, c⟩ = (.ok (.lst l), ⟨⟨[], [], none⟩, c⟩) from rfl]; dsimp only
    refine Sim.bind (sim_over (Bmp p (.lst l)) (l.length + 1) (.lst l) l rfl (by omega) [] fun b x _ => Sim.bind (hs x) fun _ => Sim.pure _) (fun x => ?_) _ c
    intro a c; unfold do_
    exact (Sim.bind (Sim.up _) fun _ => Sim.bind (Sim.up _) fun _ => Sim.pure _ : Sim (((gW (Bmp p (.lst l))).call "_.join(_)" [p.w.txt p.w.nl, .lst x]) >>= fun j => (gW (Bmp p (.lst l))).call "_.write(_)" [.name "_fp", j] >>= fun _ => pure ()) _) a c
  have run : statusF p l = _ := runG_at sm
  rw [run]
  constructor
  · intro a v b ts e h1 h2 h3
    subst h1
    obtain ⟨q, h4⟩ := blocks_ok p hn (.lst (a ++ v :: b)) a ts [] ⟨[], [], none⟩ h2
    rw [bind_run, listF_append, h4]; dsimp only
    rw [listF_cons]; unfold blockStep; rw [bind_run, block_run p hn, h3]; exact ⟨rfl, rfl⟩
  · intro ts h1
    obtain ⟨q, h4⟩ := blocks_ok p hn (.lst l) l ts [] ⟨[], [], none⟩ h1
    rw [bind_run, h4]; dsimp only
    rw [List.nil_append, bind_run, join_run]; dsimp only
    rw [fpw_run]
    refine ⟨ts.map (blockOf p.w.nl), by simp, fun i t b h5 h6 => ?_, rfl, rfl⟩
    rw [List.getElem?_map, h5] at h6; injection h6 with h6; subst h6
    obtain ⟨g1, g2, g3, g4⟩ := split_ok p.w.nl hn t
    unfold blockOf
    by_cases h : (splitNl p.w.nl t).getLastD [] = []
    · rw [if_pos h]
      rcases g3 h with rfl | ⟨u, h7, h8⟩
      · right
        have : ∀ nl : T, (nl = [10] ∨ nl = [13] ∨ nl = [13, 10]) → joinT nl (splitNl nl []).dropLast = [] ∧ ¬nl <:+ [] := by
          rintro nl (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
        exact this _ hn
      · left; rw [h8]; exact h7
    · rw [if_neg h]; exact .inr ⟨rfl, fun h7 => h (g4 h7)⟩

/-! ### Wrong functions -/

/-- A generator for parts that are their texts -/
def mp0 (bound pre epi : V) : Mp := ⟨⟨[10], false⟩, false, fun v => .ok (ofV v), bound, fun _ => cs "new", pre, epi⟩
theorem flat0 (a b c : V) : ∀ ts : List T, Flat (mp0 a b c) (ts.map .str) ts
  | [] => trivial
  | t :: ts => ⟨rfl, flat0 a b c ts⟩
theorem edge0 (a : V) {b : V} {c : V} (o : T) : (Edge (mp0 a b c) .none o → o = []) ∧ ∀ t, (∀ x ∈ t, isEnd x = false) → Edge (mp0 a b c) (.str t) o → o = t := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, _, h, _⟩); exact h; cases h
  · intro t ht h
    refine edge_one h (.inr ⟨t, t, rfl, rfl, .inl ⟨fun _ _ => rfl, rfl, t, ?_, ?_⟩⟩) rfl (fun _ _ => rfl)
    · clear h
      induction t with
      | nil => exact .nil
      | cons x r ih =>
        have := ht x (by simp); simp [isEnd] at this
        exact .other this (ih fun y hy => ht y (by simp [hy]))
    · exact (List.map_id _).symm
/-- the output for the boundary `b`, with the preamble `o1` and the epilogue `o2` -/
def want0 (b o1 o2 : T) (ts : List T) : T := o1 ++ cs "--" ++ b ++ [10] ++ joinT ([10] ++ cs "--" ++ b ++ [10]) ts ++ [10] ++ cs "--" ++ b ++ cs "--" ++ [10] ++ o2
/-- only with a boundary, no preamble and an epilogue without a line end -/
theorem multi_no (f : Mp → V → Except V Unit × Ms) (b : T) (e : T) (ts : List T) (hb : b ≠ []) (he : ∀ x ∈ e, isEnd x = false)
    (h : (f (mp0 (.str b) .none (.str e)) (.lst (ts.map .str))).2.out ≠ want0 b [] e ts) : ¬MultiLaw f := by
  intro hf
  obtain ⟨b1, b', o1, o2, h1, h2, h3, h4, _, h5⟩ := ((hf (mp0 (.str b) .none (.str e)) (show ∀ c ∈ [10], c < 128 by decide)).2 (.lst (ts.map .str)) (fun _ h => by cases h)).2 ts (flat0 _ _ _ ts) (.inl rfl) (.inr ⟨e, rfl, fun _ _ => rfl⟩) (.inr ⟨b, rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)
  have hb1 : b1 = b := by
    rcases h1 with ⟨h, _⟩ | ⟨h | h, _⟩
    · injection h with h; exact h.symm
    · cases h
    · injection h with h; exact absurd h hb
  have ho := (edge0 (.str b) (b := .none) (c := .str e) o2).2 e he h4
  subst hb1; subst ho
  have hl : b' = b1 := by rw [h2]; exact List.map_id _
  subst hl
  rw [h5] at h; exact h rfl
/-- writes no line end before a boundary -/
def mu_w1 (p : Mp) (v : V) : Except V Unit × Ms := match v, p.bound with | .lst l, .str b => (.ok (), ⟨cs "--" ++ b ++ [10] ++ joinT (cs "--" ++ b ++ [10]) (l.map ofV) ++ cs "--" ++ b ++ cs "--" ++ [10] ++ ofV p.epi, [], none⟩) | _, _ => multiF p v
/-- writes the last boundary as the others -/
def mu_w2 (p : Mp) (v : V) : Except V Unit × Ms := match v, p.bound with | .lst l, .str b => (.ok (), ⟨cs "--" ++ b ++ [10] ++ joinT ([10] ++ cs "--" ++ b ++ [10]) (l.map ofV) ++ [10] ++ cs "--" ++ b ++ [10] ++ ofV p.epi, [], none⟩) | _, _ => multiF p v
/-- loses the epilogue -/
def mu_w3 (p : Mp) (v : V) : Except V Unit × Ms := multiF { p with epi := .none } v
/-- makes a new boundary always -/
def mu_w4 (p : Mp) (v : V) : Except V Unit × Ms := multiF { p with bound := .none } v
theorem mu_w1_no : ¬MultiLaw mu_w1 := multi_no _ (cs "b") [] [cs "x"] (by decide) (by simp) (by decide +kernel)
theorem mu_w2_no : ¬MultiLaw mu_w2 := multi_no _ (cs "b") [] [cs "x"] (by decide) (by simp) (by decide +kernel)
theorem mu_w3_no : ¬MultiLaw mu_w3 := multi_no _ (cs "b") (cs "e") [cs "x"] (by decide) (by decide) (by decide +kernel)
theorem mu_w4_no : ¬MultiLaw mu_w4 := multi_no _ (cs "b") [] [cs "x", cs "y"] (by decide) (by simp) (by decide +kernel)

theorem status_no (f : Mp → List V → Except V Unit × Ms) (ts : List T) (h : (f (mp0 .none .none .none) (ts.map .str)).2.out ≠ joinT [10] (ts.map (blockOf [10]))) : ¬StatusLaw f := by
  intro hf
  obtain ⟨bs, h1, h2, _, h3⟩ := (hf (mp0 .none .none .none) (.inl rfl) (ts.map .str)).2 ts (flat0 _ _ _ ts)
  have : bs = ts.map (blockOf [10]) := by
    apply List.ext_getElem?; intro i
    cases ht : ts[i]? with
    | none => rw [List.getElem?_eq_none_iff] at ht; rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by simpa using ht)]
    | some t =>
      have hi : i < bs.length := by have := (List.getElem?_eq_some_iff.1 ht).1; omega
      have hb := List.getElem?_eq_getElem hi
      rw [List.getElem?_map, ht, hb]
      have h4 : t = bs[i] ++ [10] ∨ (bs[i] = t ∧ ¬[10] <:+ t) := h2 i t _ ht hb
      obtain ⟨g1, g2, g3, g4⟩ := split_ok [10] (.inl rfl) t
      show some _ = some _; congr 1; unfold blockOf
      rcases h4 with h4 | ⟨h4, h5⟩
      · have h6 := g4 ⟨_, h4.symm⟩
        rw [if_pos h6]
        rcases g3 h6 with h7 | ⟨u, h7, h8⟩
        · rw [h7] at h4; simp at h4
        · rw [h8]; rw [h7] at h4; exact (List.append_cancel_right h4).symm
      · split
        · rename_i h6
          rcases g3 h6 with h7 | ⟨u, h7, _⟩
          · rw [h4]; subst h7; rfl
          · exact absurd ⟨u, h7.symm⟩ h5
        · exact h4
  rw [h3, this] at h; exact h rfl
/-- leaves the empty line at the end of each block -/
def st_w1 (p : Mp) (l : List V) : Except V Unit × Ms := (.ok (), ⟨joinT p.w.nl (l.map ofV), [], none⟩)
/-- puts nothing between the blocks -/
def st_w2 (p : Mp) (l : List V) : Except V Unit × Ms := (.ok (), ⟨joinT [] (l.map fun v => blockOf p.w.nl (ofV v)), [], none⟩)
/-- takes all line ends at the end of a block away -/
def st_w3 (p : Mp) (l : List V) : Except V Unit × Ms := (.ok (), ⟨joinT p.w.nl (l.map fun v => ((ofV v).reverse.dropWhile isEnd).reverse), [], none⟩)
theorem st_w1_no : ¬StatusLaw st_w1 := status_no _ [cs "A: b\n\n"] (by decide +kernel)
theorem st_w2_no : ¬StatusLaw st_w2 := status_no _ [cs "A: b\n\n", cs "C: d\n\n"] (by decide +kernel)
theorem st_w3_no : ¬StatusLaw st_w3 := status_no _ [cs "A: b\n\n"] (by decide +kernel)
def PartValues : Prop := MultiLaw multiF ∧ StatusLaw statusF
theorem partValues_proven : PartValues := ⟨multiLaw_proven, statusLaw_proven⟩
/-- A BytesGenerator writes a text in the place of the parts as the bytes that it stands for, as it does in a text part. -/
def BytesBack : Prop := ∀ p, p.w.bin = true → ∀ t, t.all back8 = true → (multiF p (.str t)).1 = .ok () ∧ (multiF p (.str t)).2.out = t.map low8
theorem bytesBack_refuted : ¬BytesBack := by
  intro h
  have h1 := (h ⟨⟨[10], true⟩, false, fun _ => .ok [], .none, id, .none, .none⟩ rfl [0xDCE9] (by decide)).2
  exact absurd h1 (by decide +kernel)
end PyLean.CoreLibs.ValMod.Gn
