import PyLean.CoreLibs.EmailRest.LawLoops
import PyLean.CoreLibs.EmailRest.SmallWrongDefs
import PyLean.CoreLibs.EmailRest.MimeWrongDefs
import PyLean.CoreLibs.EmailMod.WalkLaw

/-! Laws of iterators.py, encoders.py and mime/*.py: what `walk` yields for a tree, and the headers and the payload that a new message has. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over fmt)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)

/-! ### walk -/

/-- An outside for trees of messages. The state is the list of what has been yielded; `walk` says what the `walk()` of a part gives. -/
def outWith (walk : Val → Except Val Val) : Out' (List Val) := { mailOut with
    attr := fun _ _ _ => .none
    setattr := fun _ _ _ s => s
    num := fun _ _ _ => 0
    test := fun _ _ _ => false
    view := fun _ _ => none
    call := fun m a s => match m, a with
      | "yield _", [x] => (.ok .none, s ++ [x])
      | "yield from _", [.lst l] => (.ok .none, s ++ l)
      | "_.walk()", [p] => (walk p, s)
      | m, a => ((mailOut.call m a ()).1, s) }
/-- `p.walk()` gives all that the generator `f` yields for `p`, in the same outside, `d` parts deep. -/
def runOf (f : ∀ {U O : Type}, World U O → Nat → O → M U O Unit) (n : Nat) : Nat → Val → Except Val Val
  | 0 => fun _ => .error (.exc "RecursionError" [])
  | d + 1 => fun p => let r := f (outWith (runOf f n d)).W n p ⟨[], []⟩; match r.1 with | .ok _ => .ok (.lst r.2.s) | .error e => .error e
abbrev genOut (f : ∀ {U O : Type}, World U O → Nat → O → M U O Unit) (n d : Nat) : Out' (List Val) := outWith (runOf f n d)
theorem gen_leaf (w : Val → Except Val Val) (n nm : Nat) : walkGen (outWith w).W n (Mail.leaf nm).val ⟨[], []⟩ = (.ok (), ⟨[(Mail.leaf nm).val], []⟩) := rfl
theorem gen_multi (w : Val → Except Val Val) (n nm : Nat) (l : List Mail) : walkGen (outWith w).W n (Mail.multi nm l).val ⟨[], []⟩ =
    over (outWith w).W n (.lst (vals l)) () (fun _ p => do do_ (outWith w).W "yield from _" [← (outWith w).W.call "_.walk()" [p]]) ⟨[(Mail.multi nm l).val], []⟩ := rfl
/-- What the generator `f` yields for a message -/
def yields (f : ∀ {U O : Type}, World U O → Nat → O → M U O Unit) (n d : Nat) (m : Mail) : Except Val (List Val) := let r := f (genOut f n d).W n m.val ⟨[], []⟩; r.1.map fun _ => r.2.s
/-- The generator `f` yields the message at each place of the tree, once, before those inside it and before those of later parts. -/
def WalksInOrder (f : ∀ {U O : Type}, World U O → Nat → O → M U O Unit) : Prop := ∀ (m : Mail) (n d : Nat), m.wide < n → m.deep ≤ d → ∃ places : List (List Nat),
  yields f n d m = .ok (places.map fun p => ((m.at p).map Mail.val).getD .none) ∧ (∀ p, p ∈ places ↔ (m.at p).isSome) ∧ places.Nodup ∧ places.Pairwise before
theorem fold_yields (g : Val → List Val) : ∀ (l : List Val) (s : List Val), l.foldl (fun (q : Unit × List Val) x => ((), q.2 ++ g x)) ((), s) = ((), s ++ l.flatMap g)
  | [], s => by simp
  | x :: r, s => by simp [fold_yields g r]
theorem mem_vals : ∀ {l : List Mail} {x : Val}, x ∈ vals l → ∃ m ∈ l, m.val = x
  | [], _, h => by cases h
  | m :: r, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨m, List.mem_cons_self .., rfl⟩
    · obtain ⟨m', h1, h2⟩ := mem_vals h; exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩
theorem deep_le : ∀ {l : List Mail} {m : Mail}, m ∈ l → m.deep ≤ deeps l ∧ m.wide ≤ wides l
  | m :: r, m', h => by
    simp only [deeps, wides]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := deep_le h; omega
theorem vals_map : ∀ l : List Mail, vals l = l.map Mail.val
  | [] => rfl
  | m :: r => by simp [vals, vals_map r]
theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: r, h => by simp only [List.flatMap_cons]; rw [h x (List.mem_cons_self ..), flatMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem deep_pos (m : Mail) : 1 ≤ m.deep := by cases m <;> simp [Mail.deep]
theorem gen_visits (n : Nat) : ∀ (d : Nat) (m : Mail), m.deep ≤ d + 1 → m.wide < n → ∃ i, walkGen (genOut walkGen n d).W n m.val ⟨[], []⟩ = (.ok (), ⟨visited m, i⟩)
  | _, .leaf nm, _, _ => ⟨[], gen_leaf _ _ _⟩
  | d, .multi nm l, hd, hw => by
    simp only [Mail.deep, Mail.wide] at hd hw
    let g : Val → List Val := fun x => (walkGen (genOut walkGen n (d - 1)).W n x ⟨[], []⟩).2.s
    have key : ∀ m ∈ l, ∃ k, d = k + 1 ∧ ∃ i, walkGen (genOut walkGen n k).W n m.val ⟨[], []⟩ = (.ok (), ⟨visited m, i⟩) := by
      intro m hm
      have h0 := deep_pos m; have h1 := deep_le hm
      cases d with
      | zero => omega
      | succ d => exact ⟨d, rfl, gen_visits n d m (by omega) (by omega)⟩
    have hg : ∀ (b : Unit) (x : Val) (s : List Val) (i : List (List Val)), x ∈ vals l → (do do_ (genOut walkGen n d).W "yield from _" [← (genOut walkGen n d).W.call "_.walk()" [x]] : LM (List Val) Unit) ⟨s, i⟩ = (.ok (), ⟨s ++ g x, i⟩) := by
      intro b x s i hx
      obtain ⟨m, hm, rfl⟩ := mem_vals hx
      obtain ⟨k, rfl, j, hj⟩ := key m hm
      have h2 : runOf walkGen n (k + 1) m.val = .ok (.lst (visited m)) := by unfold runOf; dsimp only; rw [hj]
      have h3 : (genOut walkGen n (k + 1)).W.call "_.walk()" [m.val] ⟨s, i⟩ = (.ok (.lst (visited m)), ⟨s, i⟩) := by
        rw [call_eq _ (by decide)]; show (runOf walkGen n (k + 1) m.val, (⟨s, i⟩ : Store (List Val))) = _; rw [h2]
      have h4 : g m.val = visited m := by show (walkGen (genOut walkGen n k).W n m.val ⟨[], []⟩).2.s = _; rw [hj]
      rw [bind_run, h3, h4]; rfl
    have hs : (vals l).flatMap g = l.flatMap visited := by
      rw [vals_map, List.flatMap_map]
      apply flatMap_congr; intro m hm
      obtain ⟨k, rfl, j, hj⟩ := key m hm
      show (walkGen (genOut walkGen n k).W n m.val ⟨[], []⟩).2.s = _; rw [hj]
    have hlen : (vals l).length = l.length := by rw [vals_map]; simp
    refine ⟨[[]], (gen_multi _ _ _ _).trans ?_⟩
    rw [over_state (genOut walkGen n d) (f := fun q x => ((), q.2 ++ g x)) (fun b x s i hx => hg b x s i hx) (by omega) (iter_lst _ _ _ _) (), fold_yields, hs, visited_multi]; rfl
theorem walksInOrder_proven : WalksInOrder walkGen := by
  intro m n d hn hd
  have : 1 ≤ m.deep := by cases m <;> simp [Mail.deep]
  obtain ⟨i, h⟩ := gen_visits n d m (by omega) hn
  exact ⟨m.paths, by unfold yields; dsimp only; rw [h]; rfl, mem_paths m, List.nodup_iff_pairwise_ne.2 ((paths_sorted m).imp fun {a b} (h : before a b) (e : a = b) => before_irrefl b (e ▸ h)), paths_sorted m⟩
def WalkGenInOrder : Prop := WalksInOrder walkGen
theorem walkGenInOrder_proven : WalkGenInOrder := walksInOrder_proven
/-- A `walk` that yields the message after its parts is not in order. -/
theorem walkAfter_wrong : ¬WalksInOrder walkAfter := by
  intro h
  obtain ⟨l, h1, h2, _, h4⟩ := h (.multi 0 [.leaf 1]) 2 2 (by decide) (by decide)
  have e : yields walkAfter 2 2 (.multi 0 [.leaf 1]) = .ok [(Mail.leaf 1).val, (Mail.multi 0 [.leaf 1]).val] := by rfl
  rw [e] at h1
  match l, h1, h4 with
  | [], h1, _ => simp at h1
  | [_], h1, _ => simp at h1
  | _ :: _ :: _ :: _, h1, _ => simp at h1
  | [a, b], h1, h4 =>
    simp only [List.map_cons, List.map_nil, Except.ok.injEq, List.cons.injEq] at h1
    have hb : b = [] := by
      match b, h1.2.1 with
      | [], _ => rfl
      | 0 :: [], h => simp [Mail.at, Mail.val] at h
      | 0 :: _ :: _, h => simp [Mail.at, Mail.val] at h
      | (_ + 1) :: _, h => simp [Mail.at, Mail.val] at h
    subst hb
    have := (List.pairwise_cons.1 h4).1 [] (by simp)
    cases a <;> exact this

/-! ### The encoders and the classes of mime -/

/-- A message: its headers in order, its payload, its default type. A payload that is set together with a charset is the pair of both. -/
structure MM where
  heads : List (T × T) := []
  payload : Val := .none
  dtype : T := cs "text/plain"
def textV : Val → T | .str t => t | _ => []
/-- What the methods of Message do; `b64` and `qp` are the encoders of bytes, `par` the text that `add_header` makes of the parameters. A payload without a header `Content-Transfer-Encoding` is decoded to the bytes that were set; they and the text that `set_payload` makes of them by ascii with surrogateescape are one value here. -/
structure Codecs where
  b64 : T → T
  qp : T → T
  par : Val → T
def isAscii (t : T) : Bool := t.all (· < 128)
def msgCalls (K : Codecs) (n : String) (a : List Val) (s : MM) : Except Val Val × MM := match n, a with
  | "message.Message.__init__(_, policy=_)", _ => (.ok .none, {})
  | "_.add_header(_, _, **_)", [_, .str k, .str v, p] => (.ok .none, { s with heads := s.heads ++ [(k, v ++ K.par p)] })
  | "_[_] = _", [_, .str k, .str v] => (.ok .none, { s with heads := s.heads ++ [(k, v)] })
  | "_ % _", [_, .tup [.str a, .str b]] => (.ok (.str (a ++ 47 :: b)), s)
  | "_.set_payload(_)", [_, v] => (.ok .none, { s with payload := v })
  | "_.set_payload(_, _)", [_, v, c] => (.ok .none, { s with payload := .tup [v, c] })
  | "_.get_payload(decode=_)", _ => (.ok s.payload, s)
  | "_bencode(_)", [.str t] => (.ok (.str (K.b64 t)), s)
  | "_qencode(_)", [.str t] => (.ok (.str (K.qp t)), s)
  | "str(_, _)", [v, _] => (.ok v, s)
  | "_.decode(_)", [.str t, _] => (if isAscii t then .ok (.str t) else .error (.exc "UnicodeDecodeError" []), s)
  | "_.encode(_)", [.str t, _] => (if isAscii t then .ok (.str t) else .error (.exc "UnicodeEncodeError" []), s)
  | "message.Message.attach(_, _)", [_, m] => (.ok .none, { s with payload := match s.payload with | .lst l => .lst (l ++ [m]) | _ => .lst [m] })
  | "_.attach(_)", [_, m] => (.ok .none, { s with payload := match s.payload with | .lst l => .lst (l ++ [m]) | _ => .lst [m] })
  | "_.set_default_type(_)", [_, .str t] => (.ok .none, { s with dtype := t })
  | _, _ => (.ok .none, s)
/-- A message is an object `msg`; anything else is not one. -/
def newOut (K : Codecs) : Out' MM where
  attr _ _ _ := .none
  setattr n _ v s := if n = "_payload" then { s with payload := v } else s
  call := msgCalls K
  num _ _ _ := 0
  test n a _ := n == "isinstance(_, message.Message)" && (match a with | [.clo "msg" _] => true | _ => false)
  same _ _ := false
  isExc c e := match e with | .exc d _ => d == c || (c == "UnicodeError" && d == "UnicodeDecodeError") | _ => false
  view _ _ := none
def runIn {α : Type} (m : M (Store MM) Val α) (s : MM) : Except Val Val × MM := let r := m ⟨s, []⟩; (r.1.map fun _ => .none, r.2.s)
/-- The same with the functions of the package: the `__init__` of MIMEBase, which MIMENonMultipart has too, and the encoders are the mirrored bodies; `what` is what `_what` gives. -/
def mimeOut (K : Codecs) (what : Val → Val) : Out' MM := { newOut K with
  call := fun n a s => match n, a with
    | "MIMEBase.__init__(_, _, _, policy=_, **_)", [x, m, t, p, k] => runIn (baseInit (newOut K).W (x, m, t, some p, k)) s
    | "MIMENonMultipart.__init__(_, _, _, policy=_, **_)", [x, m, t, p, k] => runIn (baseInit (newOut K).W (x, m, t, some p, k)) s
    | "MIMENonMultipart.__init__(_, _, _, policy=_)", [x, m, t, p] => runIn (baseInit (newOut K).W (x, m, t, some p, .tup [])) s
    | "MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)", [x, m, t, p, c] => runIn (baseInit (newOut K).W (x, m, t, some p, .tup [c])) s
    | "_(_)", [.obj "encoders.encode_base64", x] => runIn (encodeBase64 (newOut K).W x) s
    | "_what(_)", [d] => (.ok (what d), s)
    | n, a => msgCalls K n a s }
def self : Val := .obj "self"
/-- The headers of a new message of this type -/
def typed (main sub par : T) : List (T × T) := [(cs "Content-Type", main ++ 47 :: sub ++ par), (cs "MIME-Version", cs "1.0")]
def cte (v : String) : T × T := (cs "Content-Transfer-Encoding", cs v)

/-- The law of the encoders, for any three functions: the payload becomes the base64 or quoted-printable text of what it was, and a header with the name of the encoding is added; the third changes no payload and says `7bit` for no payload or ascii, else `8bit`. -/
def EncodersOf (b64 qp bits : ∀ {U O : Type}, World U O → O → M U O Unit) : Prop := ∀ (K : Codecs) (h : List (T × T)) (d t : T),
  runIn (b64 (newOut K).W self) ⟨h, .str t, d⟩ = (.ok .none, ⟨h ++ [cte "base64"], .str (K.b64 t), d⟩) ∧
  runIn (qp (newOut K).W self) ⟨h, .str t, d⟩ = (.ok .none, ⟨h ++ [cte "quoted-printable"], .str (K.qp t), d⟩) ∧
  runIn (bits (newOut K).W self) ⟨h, .str t, d⟩ = (.ok .none, ⟨h ++ [cte (if isAscii t then "7bit" else "8bit")], .str t, d⟩) ∧
  runIn (bits (newOut K).W self) ⟨h, .none, d⟩ = (.ok .none, ⟨h ++ [cte "7bit"], .none, d⟩)
def EncodersLaw : Prop := EncodersOf encodeBase64 encodeQuopri encode7or8
theorem bits_run (K : Codecs) (h : List (T × T)) (d t : T) : runIn (encode7or8 (newOut K).W self) ⟨h, .str t, d⟩ = (.ok .none, ⟨h ++ [cte (if isAscii t then "7bit" else "8bit")], .str t, d⟩) := by
  have h1 : ∀ s : Store MM, (newOut K).W.call "_.decode(_)" [.str t, .str (cs "ascii")] s = (if isAscii t then .ok (.str t) else .error (.exc "UnicodeDecodeError" []), s) := by
    intro s; rcases s with ⟨s, i⟩; rw [call_eq _ (by decide)]; rfl
  unfold runIn encode7or8
  rw [bind_run, call_eq _ (by decide)]
  show (let r := (do let ascii ← PyLean.CoreLibs.Cli.tryX (do do_ (newOut K).W "_.decode(_)" [.str t, .str (cs "ascii")]; return true) (on (newOut K).W "UnicodeError" fun _ => return false); if ascii = false then putCte (newOut K).W self "8bit" else putCte (newOut K).W self "7bit" : LM MM Unit) ⟨⟨h, .str t, d⟩, []⟩; (r.1.map fun _ => Val.none, r.2.s)) = _
  rw [bind_run]
  unfold PyLean.CoreLibs.Cli.tryX do_
  rw [bind_run, bind_run, h1]
  cases ht : isAscii t <;> rfl
theorem encodersLaw_proven : EncodersLaw := fun K h d t => ⟨rfl, rfl, bits_run K h d t, rfl⟩
/-- `encode_base64` that sets the header first keeps the law, but one that takes the values the other way round does not. -/
theorem bitsSwapped_wrong : ¬EncodersOf encodeBase64 encodeQuopri bitsSwapped := by
  intro h
  have := congrArg (fun r => r.2.heads) (h ⟨id, id, fun _ => []⟩ [] [] [65]).2.2.1
  revert this; decide

/-- What a new message of the class of application holds, for any `__init__` -/
def ApplicationOf (f : ∀ {U O : Type}, World U O → DataArgs O → M U O Unit) : Prop := ∀ (K : Codecs) (what : Val → Val) (data sub : T) (params : Val) (s : MM),
  let run := fun sub => runIn (f (mimeOut K what).W ⟨self, .str data, sub, none, none, params⟩) s
  run none = (.ok .none, ⟨typed (cs "application") (cs "octet-stream") (K.par params) ++ [cte "base64"], .str (K.b64 data), cs "text/plain"⟩) ∧
  run (some (.str sub)) = (.ok .none, ⟨typed (cs "application") sub (K.par params) ++ [cte "base64"], .str (K.b64 data), cs "text/plain"⟩) ∧
  (run (some .none)).1 = .error (.exc "TypeError" [.str (cs "Invalid application MIME subtype")])
/-- The same for audio and image: without a subtype it is what `_what` says, and a TypeError if that is None. -/
def GuessedOf (main text : String) (f : ∀ {U O : Type}, World U O → DataArgs O → M U O Unit) : Prop := ∀ (K : Codecs) (what : Val → Val) (data sub : T) (params : Val) (s : MM),
  let run := fun sub => runIn (f (mimeOut K what).W ⟨self, .str data, sub, none, none, params⟩) s
  run (some (.str sub)) = (.ok .none, ⟨typed (cs main) sub (K.par params) ++ [cte "base64"], .str (K.b64 data), cs "text/plain"⟩) ∧
  ∀ o, o = none ∨ o = some .none → (∀ t, what (.str data) = .str t → run o = (.ok .none, ⟨typed (cs main) t (K.par params) ++ [cte "base64"], .str (K.b64 data), cs "text/plain"⟩)) ∧
    (what (.str data) = .none → run o = (.error (.exc "TypeError" [.str (cs text)]), s))
/-- A message in a message: the type, the one part, and the default type; for anything else a TypeError -/
def MessageOf (f : ∀ {U O : Type}, World U O → O × O × Option O × Option O → M U O Unit) : Prop := ∀ (K : Codecs) (what : Val → Val) (l : List Val) (sub x : T) (s : MM),
  let run := fun m sub => runIn (f (mimeOut K what).W (self, m, sub, none)) s
  run (.clo "msg" l) none = (.ok .none, ⟨typed (cs "message") (cs "rfc822") (K.par (.tup [])), .lst [.clo "msg" l], cs "message/rfc822"⟩) ∧
  run (.clo "msg" l) (some (.str sub)) = (.ok .none, ⟨typed (cs "message") sub (K.par (.tup [])), .lst [.clo "msg" l], cs "message/rfc822"⟩) ∧
  (run (.str x) none).1 = .error (.exc "TypeError" [.str (cs "Argument is not an instance of Message")])
/-- A text: the charset in the header is `us-ascii` if the text is ascii and `utf-8` if not, or the one that is given, and the payload is set with the same charset. -/
def TextOf (f : ∀ {U O : Type}, World U O → O × O × Option O × Option O × Option O → M U O Unit) : Prop := ∀ (K : Codecs) (what : Val → Val) (t sub c : T) (s : MM),
  let run := fun sub c => runIn (f (mimeOut K what).W (self, .str t, sub, c, none)) s
  let holds := fun sub c => ((.ok .none, ⟨typed (cs "text") sub (K.par (.tup [.str c])), .tup [.str t, .str c], cs "text/plain"⟩) : Except Val Val × MM)
  run none none = holds (cs "plain") (if isAscii t then cs "us-ascii" else cs "utf-8") ∧ run (some (.str sub)) (some (.str c)) = holds sub c
/-- A multipart: the payload is a list of the subparts in their order, empty if there are none. -/
def MultipartOf (f : ∀ {U O : Type}, World U O → Nat → MultiArgs O → M U O Unit) : Prop := ∀ (K : Codecs) (what : Val → Val) (l : List Val) (sub : T) (params : Val) (n : Nat) (s : MM), l.length < n →
  let run := fun sub parts => runIn (f (mimeOut K what).W n ⟨self, sub, none, parts, none, params⟩) s
  run none none = (.ok .none, ⟨typed (cs "multipart") (cs "mixed") (K.par params), .lst [], cs "text/plain"⟩) ∧
  run (some (.str sub)) (some (.lst l)) = (.ok .none, ⟨typed (cs "multipart") sub (K.par params), .lst l, cs "text/plain"⟩)
def MimeLaw : Prop := ApplicationOf applicationInit ∧ GuessedOf "audio" "Could not find audio MIME subtype" audioInit ∧ GuessedOf "image" "Could not guess image MIME subtype" imageInit ∧ MessageOf messageInit ∧ TextOf textInit ∧ MultipartOf multipartInit
theorem guessed (main text : String) : GuessedOf main text (fun W => guessInit W main text) := by
  intro K what data sub params s
  refine ⟨rfl, fun o ho => ?_⟩
  have key : runIn (guessInit (mimeOut K what).W main text ⟨self, .str data, o, none, none, params⟩) s =
      runIn (let sub := what (.str data); if (mimeOut K what).W.isNone sub = true then fail (mimeOut K what).W "TypeError" (cs text) else dataInit (mimeOut K what).W main ⟨self, .str data, o, none, none, params⟩ sub) s := by
    rcases ho with rfl | rfl <;> rfl
  dsimp only
  rw [key]
  exact ⟨fun t ht => by rw [ht]; rfl, fun ht => by rw [ht]; rfl⟩
theorem textOf_proven : TextOf textInit := by
  intro K what t sub c s
  refine ⟨?_, rfl⟩
  have h1 : ∀ s : Store MM, (mimeOut K what).W.call "_.encode(_)" [.str t, .str (cs "us-ascii")] s = (if isAscii t then .ok (.str t) else .error (.exc "UnicodeEncodeError" []), s) := by
    intro s; rcases s with ⟨s, i⟩; rw [call_eq _ (by decide)]; rfl
  let tail : Val → LM MM Unit := fun charset => do
    let c ← (mimeOut K what).W.text charset
    do_ (mimeOut K what).W "MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)" [self, .str (cs "text"), .str (cs "plain"), .none, .str c]
    do_ (mimeOut K what).W "_.set_payload(_, _)" [self, .str t, charset]
  have h2 : (PyLean.CoreLibs.Cli.tryX (do do_ (mimeOut K what).W "_.encode(_)" [.str t, .str (cs "us-ascii")]; return Val.str (cs "us-ascii")) (on (mimeOut K what).W "UnicodeEncodeError" fun _ => return Val.str (cs "utf-8")) : LM MM Val) ⟨s, []⟩ =
      (.ok (.str (if isAscii t then cs "us-ascii" else cs "utf-8")), ⟨s, []⟩) := by
    unfold PyLean.CoreLibs.Cli.tryX do_
    rw [bind_run, bind_run, h1]
    cases ht : isAscii t <;> rfl
  show (let r := (do tail (← (PyLean.CoreLibs.Cli.tryX (do do_ (mimeOut K what).W "_.encode(_)" [.str t, .str (cs "us-ascii")]; return Val.str (cs "us-ascii")) (on (mimeOut K what).W "UnicodeEncodeError" fun _ => return Val.str (cs "utf-8")) : LM MM Val)) : LM MM Unit) ⟨s, []⟩; (r.1.map fun _ => Val.none, r.2.s)) = _
  rw [bind_run, h2]; rfl
theorem fold_attach : ∀ (l a : List Val) (h : List (T × T)) (d : T), l.foldl (fun (q : Unit × MM) m => ((), { q.2 with payload := match q.2.payload with | .lst l => .lst (l ++ [m]) | _ => .lst [m] })) ((), ⟨h, .lst a, d⟩) = ((), ⟨h, .lst (a ++ l), d⟩)
  | [], a, h, d => by simp
  | x :: r, a, h, d => by rw [List.foldl_cons, fold_attach r (a ++ [x]) h d]; simp
theorem multipartOf_proven : MultipartOf multipartInit := by
  intro K what l sub params n s hn
  refine ⟨rfl, ?_⟩
  cases l with
  | nil => rfl
  | cons x r =>
    have h := over_state (mimeOut K what) (n := n) (o := .lst (x :: r)) (l := x :: r) (body := fun (_ : Unit) p => do_ (mimeOut K what).W "_.attach(_)" [self, p])
      (f := fun q m => ((), { q.2 with payload := match q.2.payload with | .lst l => .lst (l ++ [m]) | _ => .lst [m] })) (fun b x s i _ => rfl) hn (s := ⟨typed (cs "multipart") sub (K.par params), .lst [], cs "text/plain"⟩) (b := []) (iter_lst _ _ _ _) ()
    rw [fold_attach] at h
    show (let q := (do over (mimeOut K what).W n (.lst (x :: r)) () (fun _ p => do_ (mimeOut K what).W "_.attach(_)" [self, p]); if (← (mimeOut K what).W.truth .none) = true then do_ (mimeOut K what).W "_.set_boundary(_)" [self, .none] : LM MM Unit) ⟨⟨typed (cs "multipart") sub (K.par params), .lst [], cs "text/plain"⟩, []⟩; (q.1.map fun _ => Val.none, q.2.s)) = _
    rw [bind_run, h]; rfl
theorem mimeLaw_proven : MimeLaw := ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, guessed _ _, guessed _ _, fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, textOf_proven, multipartOf_proven⟩
/-- An application whose encoder runs before there is a payload breaks the law. -/
theorem appEarly_wrong : ¬ApplicationOf appEarly := by
  intro h
  have := congrArg (fun r => textV r.2.payload) (h ⟨fun t => 1 :: t, id, fun _ => []⟩ id [65] [66] .none {}).1
  revert this; decide +kernel
/-- A text that is always called ascii breaks the law. -/
theorem textAscii_wrong : ¬TextOf textAscii := by
  intro h
  have := congrArg (fun r => match r.2.payload with | .tup [_, c] => textV c | _ => []) (h ⟨id, id, fun _ => []⟩ id [200] [] [] {}).1
  revert this; decide +kernel
/-- A multipart that does not begin with an empty list has no list without subparts. -/
theorem multiNoList_wrong : ¬MultipartOf multiNoList := by
  intro h
  have := congrArg (fun r => r.2.payload.isNone) (h ⟨id, id, fun _ => []⟩ id [] [] .none 5 {} (by decide)).1
  revert this; decide +kernel
end PyLean.CoreLibs.EmailRest
