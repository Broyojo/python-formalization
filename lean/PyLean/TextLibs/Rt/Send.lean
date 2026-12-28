import PyLean.TextLibs.Rt.Opt2
import PyLean.TextLibs.Rt.Log2
import PyLean.TextLibs.Lh.Net

/-! The handlers that send a record away, on actual values: what they send, in which order, and what an error does. `SysLogHandler.emit`; the other two are in Send2.lean. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### UTF-8 and base64 -/

/-- The bytes `b` are the text `t` in UTF-8: a character below 128 is one byte; else the first byte tells the number of bytes, and the others have six bits each. The shortest form, no surrogates. -/
inductive Is8 : T → List Nat → Prop
  | nil : Is8 [] []
  | one {c : Nat} {t b} : c < 128 → Is8 t b → Is8 (c :: t) (c :: b)
  | two {x y : Nat} {t b} : 2 ≤ x → x < 32 → y < 64 → Is8 t b → Is8 ((x * 64 + y) :: t) ((192 + x) :: (128 + y) :: b)
  | three {x y z : Nat} {t b} : x < 16 → y < 64 → z < 64 → 2048 ≤ x * 4096 + y * 64 + z → ¬(55296 ≤ x * 4096 + y * 64 + z ∧ x * 4096 + y * 64 + z ≤ 57343) → Is8 t b → Is8 ((x * 4096 + y * 64 + z) :: t) ((224 + x) :: (128 + y) :: (128 + z) :: b)
  | four {x y z w : Nat} {t b} : y < 64 → z < 64 → w < 64 → 65536 ≤ x * 262144 + y * 4096 + z * 64 + w → x * 262144 + y * 4096 + z * 64 + w < 1114112 → Is8 t b → Is8 ((x * 262144 + y * 4096 + z * 64 + w) :: t) ((240 + x) :: (128 + y) :: (128 + z) :: (128 + w) :: b)
def isSur (c : Nat) : Bool := decide (55296 ≤ c ∧ c ≤ 57343)
/-- `t.encode('utf-8')`; none for a surrogate, which it cannot encode -/
def enc8 : T → Option (List Nat)
  | [] => some []
  | c :: t => if isSur c then none else (enc8 t).map fun b =>
    if c < 128 then c :: b else if c < 2048 then (192 + c / 64) :: (128 + c % 64) :: b else if c < 65536 then (224 + c / 4096) :: (128 + c / 64 % 64) :: (128 + c % 64) :: b
    else (240 + c / 262144) :: (128 + c / 4096 % 64) :: (128 + c / 64 % 64) :: (128 + c % 64) :: b
theorem enc8_is : ∀ (t : T) (b : List Nat), (∀ c ∈ t, c < 1114112) → enc8 t = some b → Is8 t b
  | [], b, _, h => by simp [enc8] at h; subst h; exact .nil
  | c :: t, b, hc, h => by
    unfold enc8 at h
    by_cases s : isSur c = true
    · rw [if_pos s] at h; cases h
    · rw [if_neg s] at h
      rcases e : enc8 t with _ | b'
      · rw [e] at h; cases h
      · rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h
        have ih := enc8_is t b' (fun x hx => hc x (by simp [hx])) e
        have s : ¬(55296 ≤ c ∧ c ≤ 57343) := by simpa [isSur] using s
        have hc := hc c (by simp)
        by_cases h1 : c < 128
        · rw [if_pos h1] at h; subst h; exact .one h1 ih
        rw [if_neg h1] at h
        by_cases h2 : c < 2048
        · rw [if_pos h2] at h; subst h
          have := Is8.two (x := c / 64) (y := c % 64) (by omega) (by omega) (by omega) ih
          rwa [show c / 64 * 64 + c % 64 = c by omega] at this
        rw [if_neg h2] at h
        by_cases h3 : c < 65536
        · rw [if_pos h3] at h; subst h
          have q : c / 4096 * 4096 + c / 64 % 64 * 64 + c % 64 = c := by omega
          have := Is8.three (x := c / 4096) (y := c / 64 % 64) (z := c % 64) (by omega) (by omega) (by omega) (by omega) (by omega) ih
          rwa [q] at this
        rw [if_neg h3] at h; subst h
        have q : c / 262144 * 262144 + c / 4096 % 64 * 4096 + c / 64 % 64 * 64 + c % 64 = c := by omega
        have := Is8.four (x := c / 262144) (y := c / 4096 % 64) (z := c / 64 % 64) (w := c % 64) (by omega) (by omega) (by omega) (by omega) (by omega) ih
        rwa [q] at this
theorem enc8_none : ∀ (t : T), enc8 t = none ↔ ∃ c ∈ t, 55296 ≤ c ∧ c ≤ 57343
  | [] => by simp [enc8]
  | c :: t => by
    unfold enc8; by_cases s : isSur c = true
    · rw [if_pos s]; simp only [true_iff]; exact ⟨c, by simp, by simpa [isSur] using s⟩
    · rw [if_neg s, Option.map_eq_none_iff, enc8_none t]
      have s : ¬(55296 ≤ c ∧ c ≤ 57343) := by simpa [isSur] using s
      simp [s]
/-- For one text there is only one such list of bytes. -/
theorem is8_one {t : T} {b b' : List Nat} (h : Is8 t b) (h' : Is8 t b') : b = b' := by
  induction h generalizing b' with
  | nil => cases h'; rfl
  | one h1 _ ih => generalize e : (_ :: _ : T) = u at h'; cases h' <;> simp at e <;> obtain ⟨e, rfl⟩ := e <;> first | (exfalso; omega) | (rw [ih ‹_›, e])
  | two h1 h2 h3 _ ih => generalize e : (_ :: _ : T) = u at h'; cases h' <;> simp at e <;> obtain ⟨e, rfl⟩ := e <;> first | (exfalso; omega) | (rw [ih ‹_›]; congr 1; (try omega); congr 1; omega)
  | three h1 h2 h3 h4 h5 _ ih => generalize e : (_ :: _ : T) = u at h'; cases h' <;> simp at e <;> obtain ⟨e, rfl⟩ := e <;> first | (exfalso; omega) | (rw [ih ‹_›]; congr 1; (try omega); congr 1; (try omega); congr 1; omega)
  | four h1 h2 h3 h4 h5 _ ih => generalize e : (_ :: _ : T) = u at h'; cases h' <;> simp at e <;> obtain ⟨e, rfl⟩ := e <;> first | (exfalso; omega) | (rw [ih ‹_›]; congr 1; (try omega); congr 1; (try omega); congr 1; (try omega); congr 1; omega)
def alpha64 : T := cs "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
def ch64 (n : Nat) : Nat := alpha64.getD n 0
/-- The text `t` is the bytes `b` in base64 (RFC 4648): four characters of six bits each are three bytes; at the end two characters and `==` are one byte, and three and `=` are two, where the bits that are left are 0. -/
inductive Is64 : List Nat → T → Prop
  | nil : Is64 [] []
  | one {x y : Nat} : x < 64 → y < 4 → Is64 [x * 4 + y] [ch64 x, ch64 (y * 16), 61, 61]
  | two {x y z : Nat} : x < 64 → y < 64 → z < 16 → Is64 [x * 4 + y / 16, y % 16 * 16 + z] [ch64 x, ch64 y, ch64 (z * 4), 61]
  | three {x y z w : Nat} {b t} : x < 64 → y < 64 → z < 64 → w < 64 → Is64 b t → Is64 ((x * 4 + y / 16) :: (y % 16 * 16 + z / 4) :: (z % 4 * 64 + w) :: b) (ch64 x :: ch64 y :: ch64 z :: ch64 w :: t)
def enc64 : List Nat → T
  | [] => []
  | [a] => [ch64 (a / 4), ch64 (a % 4 * 16), 61, 61]
  | [a, b] => [ch64 (a / 4), ch64 (a % 4 * 16 + b / 16), ch64 (b % 16 * 4), 61]
  | a :: b :: c :: r => ch64 (a / 4) :: ch64 (a % 4 * 16 + b / 16) :: ch64 (b % 16 * 4 + c / 64) :: ch64 (c % 64) :: enc64 r
theorem enc64_is : ∀ (b : List Nat), (∀ x ∈ b, x < 256) → Is64 b (enc64 b)
  | [], _ => .nil
  | [a], h => by
    have := h a (by simp)
    have := Is64.one (x := a / 4) (y := a % 4) (by omega) (by omega)
    rwa [show a / 4 * 4 + a % 4 = a by omega] at this
  | [a, b], h => by
    have := h a (by simp); have := h b (by simp)
    have := Is64.two (x := a / 4) (y := a % 4 * 16 + b / 16) (z := b % 16) (by omega) (by omega) (by omega)
    rwa [show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega, show (a % 4 * 16 + b / 16) % 16 * 16 + b % 16 = b by omega] at this
  | a :: b :: c :: r, h => by
    have := h a (by simp); have := h b (by simp); have := h c (by simp)
    have := Is64.three (x := a / 4) (y := a % 4 * 16 + b / 16) (z := b % 16 * 4 + c / 64) (w := c % 64) (by omega) (by omega) (by omega) (by omega) (enc64_is r fun x hx => h x (by simp [hx]))
    rwa [show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega, show (a % 4 * 16 + b / 16) % 16 * 16 + (b % 16 * 4 + c / 64) / 4 = b by omega, show (b % 16 * 4 + c / 64) % 4 * 64 + c % 64 = c by omega] at this

/-! ### Calls to the outside -/

/-- `x` is written behind the list of what was done: the attribute `log` of the object 7. -/
def noted (s : St) (x : V) : St := match s.heap 7 "log" with | some (.lst l) => { s with heap := s.heap.set 7 "log" (.lst (l ++ [x])) } | _ => s
@[rrun] theorem noted_get (s : St) (x : V) (k : Nat) (a : String) (h : a ≠ "log") : (noted s x).heap k a = s.heap k a := by unfold noted; split <;> simp [Heap.set, h]
theorem noted_log {s : St} {l : List V} (h : s.heap 7 "log" = some (.lst l)) (x : V) : (noted s x).heap 7 "log" = some (.lst (l ++ [x])) := by unfold noted; rw [h]; simp [Heap.set]
/-- A call to the outside: it is written down, and raises if `bad` says so. -/
def out (bad : String → List V → Option V) (n : String) (a : List V) (r : V) : Mv V := fun s => (match bad n a with | some e => .error e | none => .ok r, noted s (.tup (.str (cs n) :: a)))
@[rrun] theorem out_run (bad : String → List V → Option V) (n : String) (a : List V) (r : V) (s : St) : out bad n a r s = match bad n a with | some e => (.error e, noted s (.tup (.str (cs n) :: a))) | none => (.ok r, noted s (.tup (.str (cs n) :: a))) := by unfold out; cases bad n a <;> rfl
/-- These calls one after the other, until one raises; `last`: the exception that comes after them, if there is one. What was called, and the exception -/
def callsOf (bad : String → List V → Option V) (last : Option V) : List (String × List V) → List V × Option V
  | [] => ([], last)
  | (n, a) :: r => match bad n a with | some e => ([.tup (.str (cs n) :: a)], some e) | none => (.tup (.str (cs n) :: a) :: (callsOf bad last r).1, (callsOf bad last r).2)
/-- An `emit` made the calls `x.1` and then met the exception `x.2`, if there is one: an Exception is given to `handleError` with the record; another one goes on. -/
def Ended (x : List V × Option V) (record : V) (l : List V) (r : Except V Unit × St) : Prop := match x.2 with
  | none => r.1 = .ok () ∧ r.2.heap 7 "log" = some (.lst (l ++ x.1))
  | some e => if isExcV "Exception" e = true then r.1 = .ok () ∧ r.2.heap 7 "log" = some (.lst (l ++ x.1 ++ [.tup [.str (cs "handleError"), record]])) else r.1 = .error e ∧ r.2.heap 7 "log" = some (.lst (l ++ x.1))
/-- An `emit` made these calls: an exception ends them, and an Exception is given to `handleError` with the record; another one goes on. -/
def Emits (bad : String → List V → Option V) (last : Option V) (calls : List (String × List V)) (record : V) (l : List V) (r : Except V Unit × St) : Prop :=
  Ended (callsOf bad last calls) record l r

/-! ### `SysLogHandler.emit` -/

/-- The outside of `emit`: what `format` gives for the record or raises, what the two methods that connect leave in `socket`, `unixsocket` and `socktype`, and which calls raise -/
structure SysW where
  text : Except V T
  made : V × V × String
  again : V
  bad : String → List V → Option V
def sysT (w : SysW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.format(_)", [.obj _, _] => some (match w.text with | .ok t => pure (.str t) | .error e => raise e)
  | "_.encode(_)", [.str t, .str _] => some (match enc8 t with | some b => pure (.byt b) | none => raise (.exc "UnicodeEncodeError" []))
  | "_ + _", [.byt a, .byt b] => some (pure (.byt (a ++ b)))
  | "_.get(_, _)", [.dct l, .str t, d] => some (pure ((dictGetT t l).getD d))
  | "_.mapPriority(_)", [k, n] => some (Lh.mapPriority (vW mapT cmps) (k, n))
  | "_.encodePriority(_, _)", [k, f, p] => some (Lh.encodePriority Wy (k, f, p))
  | "_.createSocket()", [.obj k] => some do
    let _ ← out w.bad "createSocket" [] .none
    setV "socket" (.obj k) w.made.1; setV "unixsocket" (.obj k) w.made.2.1; setV "socktype" (.obj k) (.name w.made.2.2); return .none
  | "_._connect_unixsocket(_)", [.obj k, a] => some do let _ ← out w.bad "connect" [a] .none; setV "socket" (.obj k) w.again; return .none
  | "_.send(_)", [x, m] => some (out w.bad "send" [x, m] .none)
  | "_.sendto(_, _)", [x, m, a] => some (out w.bad "sendto" [x, m, a] .none)
  | "_.sendall(_)", [x, m] => some (out w.bad "sendall" [x, m] .none)
  | "_.close()", [x] => some (out w.bad "close" [x] .none)
  | "_.handleError(_)", [_, r] => some (out w.bad "handleError" [r] .none)
  | _, _ => none
where mapT : Tbl := fun n a => match n, a with
  | "_.get(_, _)", [.dct l, .str t, d] => some (pure ((dictGetT t l).getD d))
  | _, _ => none
def sysQ (n : String) (a : List V) : Option Bool := match n, a with
  | "_ == _", [.name a, .name b] => some (a == b)
  | _, _ => none
rtable sysT
rtable sysT.mapT
rtable sysQ
abbrev Wsys (w : SysW) : World St V := vW (also (sysT w) base) (alsoT sysQ cmps)
/-- The calls for a message in these bytes, with this socket: a Unix socket gets `send`, and after an OSError it is closed, a new one is connected, and the bytes are sent once more; datagrams are sent to the address; any other socket gets `sendall`. -/
def sending (w : SysW) (address : V) (bytes : List Nat) (sock unix : V) (type : String) : List (String × List V) :=
  if truthV unix = true then ("send", [sock, .byt bytes]) :: (match w.bad "send" [sock, .byt bytes] with
    | some e => if isExcV "OSError" e = true then [("close", [sock]), ("connect", [address]), ("send", [w.again, .byt bytes])] else []
    | none => [])
  else if type = "socket.SOCK_DGRAM" then [("sendto", [sock, .byt bytes, address])] else [("sendall", [sock, .byt bytes])]
/-- `callsOf`, but an OSError of the first `send` does not end the calls. -/
def tried (w : SysW) (l : List (String × List V)) : List V × Option V := match l with
  | ("send", a) :: x :: r => (.tup (.str (cs "send") :: a) :: (callsOf w.bad none (x :: r)).1, (callsOf w.bad none (x :: r)).2)
  | l => callsOf w.bad none l
/-- `emit(record)`: with a true socket, or after `createSocket()`, the bytes `<p>message` are sent, where `p` is 8 * facility + priority in decimal digits, and the message is the text that `format` gives, with a true `ident` before it and, for a true `append_nul`, one NUL behind it, in UTF-8. The priority is that of the name that `priority_map` has for the level, else that of `warning`. An error of `format`, or a surrogate in the message, comes before anything is sent. Each Exception goes to `handleError` with the record, which is the last thing done; another exception goes on. -/
def SysLaw (f : SysW → V × V → Mv Unit) : Prop := ∀ (w : SysW) (s : St) (k r : Nat) (ident : Option T) (nul fac address sock unix : V) (type : String) (level : T) (map : List (T × T)) (tf tp : List (T × Int)) (F P : Nat) (l : List V),
  let get := s.heap k
  s.heap 7 "log" = some (.lst l) → get "ident" = some ((ident.map V.str).getD .none) → get "append_nul" = some nul → get "facility" = some fac → get "address" = some address → get "socket" = some sock → get "unixsocket" = some unix → get "socktype" = some (.name type) →
  (∀ j, nul ≠ .obj j) → (∀ j, sock ≠ .obj j) → (∀ j, unix ≠ .obj j) → (∀ j, w.made.2.1 ≠ .obj j) → s.heap r "levelname" = some (.str level) →
  get "priority_map" = some (.dct (map.map fun p => (.str p.1, .str p.2))) → get "facility_names" = some (tabV tf) → get "priority_names" = some (tabV tp) → Means tf fac F → tp.lookup ((map.lookup level).getD (cs "warning")) = some (P : Int) → P < 8 →
  (∀ x, w.bad "handleError" x = none) →
  let done := f w (.obj k, .obj r) s
  let whole (t : T) : T := ident.getD [] ++ t ++ if truthV nul = true then [0] else []
  (∀ e, w.text = .error e → Emits w.bad (some e) [] (.obj r) l done) ∧
  (∀ t, w.text = .ok t → (∃ c ∈ whole t, 55296 ≤ c ∧ c ≤ 57343) → done.1 = .ok () ∧ done.2.heap 7 "log" = some (.lst (l ++ [.tup [.str (cs "handleError"), .obj r]]))) ∧
  ∀ t, w.text = .ok t → (∀ c ∈ whole t, c < 1114112 ∧ ¬(55296 ≤ c ∧ c ≤ 57343)) → ∃ b, Is8 (whole t) b ∧
    let bytes := cs "<" ++ dec (8 * F + P) ++ cs ">" ++ b
    let send (sock unix : V) (type : String) := tried w (sending w address bytes sock unix type)
    Ended (if truthV sock = true then send sock unix type else match w.bad "createSocket" [] with
      | some e => ([.tup [.str (cs "createSocket")]], some e)
      | none => let x := send w.made.1 w.made.2.1 w.made.2.2; (.tup [.str (cs "createSocket")] :: x.1, x.2)) (.obj r) l done
def SysReal : Prop := SysLaw fun w => Lh.sysEmit (Wsys w)

theorem enc8_app : ∀ (a b : T) (x y : List Nat), enc8 a = some x → enc8 b = some y → enc8 (a ++ b) = some (x ++ y)
  | [], b, x, y, h, h' => by simp [enc8] at h; subst h; exact h'
  | c :: a, b, x, y, h, h' => by
    unfold enc8 at h; rw [List.cons_append]; unfold enc8
    by_cases s : isSur c = true
    · rw [if_pos s] at h; cases h
    · rw [if_neg s] at h ⊢
      rcases e : enc8 a with _ | x'
      · rw [e] at h; cases h
      · rw [e] at h; rw [enc8_app a b x' y e h']; simp only [Option.map_some, Option.some.injEq] at h ⊢; subst h; (repeat' split) <;> rfl
theorem enc8_low : ∀ t : T, (∀ c ∈ t, c < 128) → enc8 t = some t
  | [], _ => rfl
  | c :: t, h => by
    have := h c (by simp)
    unfold enc8; rw [enc8_low t fun x hx => h x (by simp [hx]), if_neg (by simp [isSur]; omega)]; simp [this]
theorem lookup_txt (t : T) (d : V) : ∀ tab : List (T × T), (dictGetT t (tab.map fun p => (V.str p.1, V.str p.2))).getD d = ((tab.lookup t).map .str).getD d
  | [] => rfl
  | (a, n) :: l => by
    simp only [List.map_cons, dictGetT, List.lookup_cons]
    by_cases h : a = t
    · subst h; simp
    · rw [if_neg h, lookup_txt t d l]; have : (t == a) = false := by simpa using Ne.symm h
      rw [this]
theorem setV_run (n : String) (k : Nat) (v : V) (s : St) : setV n (.obj k) v s = (.ok (), { s with heap := s.heap.set k n v }) := rfl
theorem dec_low (n : Nat) : ∀ c ∈ dec n, c < 128 := by
  intro c h
  have e : dec n = cs (Nat.repr n) := rfl
  rw [e] at h; simp only [cs, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  have : x.isDigit = true := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa [Nat.repr] using hx)
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.1 this.2) (by decide)
theorem ends_run {w : SysW} (hb : ∀ x, w.bad "handleError" x = none) {m : Mv Unit} {s s' : St} {k r : Nat} {l : List V} {x : List V × Option V} (e : m s = (match x.2 with | none => .ok () | some e => .error e, s')) (hl : s'.heap 7 "log" = some (.lst (l ++ x.1))) :
    Ended x (.obj r) l (tryX m (on (Wsys w) "Exception" fun _ => do_ (Wsys w) "_.handleError(_)" [.obj k, .obj r]) s) := by
  unfold Ended tryX; rw [e]
  rcases x.2 with _ | e
  · exact ⟨rfl, hl⟩
  · dsimp only
    unfold on; vrun []
    rcases c : isExcV "Exception" e with _ | _
    · simp only [Bool.false_eq_true, if_false]; exact ⟨True.intro, hl⟩
    · simp only [if_true]; vrun [hb]; exact noted_log hl _
theorem send_run (w : SysW) (s : St) (k : Nat) (address sock unix : V) (type : String) (bytes : List Nat) (l : List V) (hl : s.heap 7 "log" = some (.lst l)) (h1 : s.heap k "address" = some address) (h2 : s.heap k "socket" = some sock) (h3 : s.heap k "unixsocket" = some unix)
    (h4 : s.heap k "socktype" = some (.name type)) (u : ∀ j, unix ≠ .obj j) (m : Mv Unit)
    (hm : m = (do
      if (← (Wsys w).truth (← (Wsys w).attr "unixsocket" (.obj k))) = true then
        tryX (do do_ (Wsys w) "_.send(_)" [← (Wsys w).attr "socket" (.obj k), .byt bytes]) (on (Wsys w) "OSError" fun _ => do
          do_ (Wsys w) "_.close()" [← (Wsys w).attr "socket" (.obj k)]
          do_ (Wsys w) "_._connect_unixsocket(_)" [.obj k, ← (Wsys w).attr "address" (.obj k)]
          do_ (Wsys w) "_.send(_)" [← (Wsys w).attr "socket" (.obj k), .byt bytes])
      else if (← (Wsys w).test "_ == _" [← (Wsys w).attr "socktype" (.obj k), (Wsys w).glob "socket.SOCK_DGRAM"]) = true then
        let x ← (Wsys w).attr "socket" (.obj k)
        do_ (Wsys w) "_.sendto(_, _)" [x, .byt bytes, ← (Wsys w).attr "address" (.obj k)]
      else do_ (Wsys w) "_.sendall(_)" [← (Wsys w).attr "socket" (.obj k), .byt bytes])) :
    let x := tried w (sending w address bytes sock unix type)
    ∃ s', m s = (match x.2 with | none => .ok () | some e => .error e, s') ∧ s'.heap 7 "log" = some (.lst (l ++ x.1)) := by
  subst hm; dsimp only
  have tu : truthM unix s = (.ok (truthV unix), s) := truthM_plain u s
  unfold sending
  cases ht : truthV unix with
  | true =>
    simp only [if_true]
    rcases b : w.bad "send" [sock, .byt bytes] with _ | e
    · refine ⟨noted s (.tup [.str (cs "send"), sock, .byt bytes]), ?_, ?_⟩
      · unfold tryX; vrun [h3, tu, ht, h2, b]; simp [tried, callsOf, b]
      · rw [noted_log hl]; simp [tried, callsOf, b]
    · by_cases c : isExcV "OSError" e = true
      · have l1 := noted_log (noted_log hl (.tup [.str (cs "send"), sock, .byt bytes])) (.tup [.str (cs "close"), sock])
        rcases b1 : w.bad "close" [sock] with _ | e1
        · rcases b2 : w.bad "connect" [address] with _ | e2
          · refine ⟨_, by
              unfold tryX on; vrun [h3, tu, ht, h2, b, c, b1, h1, b2]
              rcases b3 : w.bad "send" [w.again, .byt bytes] with _ | e3 <;> simp only [tried, callsOf, c, b1, b2, b3, if_true] <;> rfl, ?_⟩
            rw [noted_log (l := l ++ [.tup [.str (cs "send"), sock, .byt bytes], .tup [.str (cs "close"), sock], .tup [.str (cs "connect"), address]]) (by
              simp only [set_get]; rw [if_neg (by simp), noted_log l1]; simp)]
            rcases b3 : w.bad "send" [w.again, .byt bytes] with _ | e3 <;> simp [tried, callsOf, c, b1, b2, b3]
          · refine ⟨_, by unfold tryX on; vrun [h3, tu, ht, h2, b, c, b1, h1, b2]; simp only [tried, callsOf, c, b1, b2, if_true]; rfl, ?_⟩
            rw [noted_log l1]; simp [tried, callsOf, c, b1, b2]
        · refine ⟨_, by unfold tryX on; vrun [h3, tu, ht, h2, b, c, b1]; simp only [tried, callsOf, c, b1, if_true]; rfl, ?_⟩
          rw [l1]; simp [tried, callsOf, c, b1]
      · refine ⟨noted s (.tup [.str (cs "send"), sock, .byt bytes]), ?_, ?_⟩
        · unfold tryX on; vrun [h3, tu, ht, h2, b, c]; simp [tried, callsOf, b, c]
        · rw [noted_log hl]; simp [tried, callsOf, b, c]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    by_cases q : type = "socket.SOCK_DGRAM"
    · subst q
      rcases b : w.bad "sendto" [sock, .byt bytes, address] with _ | e <;>
      exact ⟨noted s (.tup [.str (cs "sendto"), sock, .byt bytes, address]), by vrun [h3, tu, ht, h4, beq_self_eq_true, h2, h1, b]; simp [tried, callsOf, b], by rw [noted_log hl]; simp [tried, callsOf, b]⟩
    · have q' : (type == "socket.SOCK_DGRAM") = false := by simpa using q
      rcases b : w.bad "sendall" [sock, .byt bytes] with _ | e <;>
      exact ⟨noted s (.tup [.str (cs "sendall"), sock, .byt bytes]), by vrun [h3, tu, ht, h4, q', h2, h1, b]; simp [tried, callsOf, b, q], by rw [noted_log hl]; simp [tried, callsOf, b, q]⟩
local macro "done_" : tactic => `(tactic| (simp only [if_true, if_false, Bool.false_eq_true, Option.getD_some, Option.getD_none, List.nil_append, List.append_nil, List.append_assoc]; generalize enc8 _ = q; cases q <;> vrun [List.append_assoc]))
theorem sysReal_proven : SysReal := by
  intro w s k r ident nul fac address sock unix type level map tf tp F P l
  dsimp only
  intro hl h1 h2 h3 h4 h5 h6 h7 n1 n2 n3 n4 h8 h9 h10 h11 hf hp hp8 hb
  have hm : Lh.mapPriority (vW sysT.mapT cmps) (.obj k, .str level) s = (.ok (.str ((map.lookup level).getD (cs "warning"))), s) := by
    unfold Lh.mapPriority; vrun [h9, lookup_txt]; cases map.lookup level <;> rfl
  obtain ⟨p, e1, _, e3⟩ := (priorityReal_proven s k tf tp fac (.str ((map.lookup level).getD (cs "warning"))) h10 h11).1 F P hf (.inr ⟨_, rfl, hp⟩)
  have e3 := e3 hp8
  subst e3
  have tn : truthM nul s = (.ok (truthV nul), s) := truthM_plain n1 s
  have pc : pct (cs "<%d>") [.int (8 * F + P : Nat)] = some (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">") := by simp [pct, cs]
  have pl : enc8 (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">") = some (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">") := enc8_low _ (by
    intro c hc; simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · revert c; decide
    · exact dec_low _ c hc
    · revert c; decide)
  have by_ : ∀ t, w.text = .ok t → Lh.sysBytes (Wsys w) (.obj k) (.obj r) s = match enc8 (ident.getD [] ++ t ++ if truthV nul = true then [0] else []) with
      | some b => (.ok (.byt (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">" ++ b)), s) | none => (.error (.exc "UnicodeEncodeError" []), s) := by
    intro t ht
    unfold Lh.sysBytes
    cases ident with
    | none =>
      cases hn : truthV nul with
      | false => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_none]; done_
      | true => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_none]; done_
    | some i =>
      cases i with
      | nil =>
        cases hn : truthV nul with
        | false => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_some, List.isEmpty_nil]; done_
        | true => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_some, List.isEmpty_nil]; done_
      | cons c i =>
        cases hn : truthV nul with
        | false => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_some, List.isEmpty_cons]; done_
        | true => vrun [ht, h1, h2, tn, hn, h3, h8, hm, e1, fmt, pctM, pc, pl, Option.map_some, List.isEmpty_cons]; done_
  refine ⟨fun e he => ?_, fun t ht hc => ?_, fun t ht hc => ?_⟩
  · refine ends_run hb (x := ([], some e)) (s' := s) ?_ (by simpa using hl)
    unfold Lh.sysBytes; vrun [he]
  · have hn := (enc8_none _).2 hc
    have := ends_run (k := k) (r := r) hb (x := ([], some (.exc "UnicodeEncodeError" []))) (s' := s) (m := do Lh.sysSend (Wsys w) (.obj k) (← Lh.sysBytes (Wsys w) (.obj k) (.obj r))) (by rw [bind_run, by_ t ht, hn]) (l := l) (by simpa using hl)
    unfold Ended at this; dsimp only at this; rw [if_pos (by decide)] at this; simp only [List.append_nil] at this; exact this
  · rcases hn : enc8 (ident.getD [] ++ t ++ if truthV nul = true then [0] else []) with _ | b
    · obtain ⟨c, m, q⟩ := (enc8_none _).1 hn; exact absurd q (hc c m).2
    refine ⟨b, enc8_is _ _ (fun c m => (hc c m).1) hn, ?_⟩
    have sb : ∀ m : Mv Unit, True := fun _ => trivial
    have ts : truthM sock s = (.ok (truthV sock), s) := truthM_plain n2 s
    rw [show ((8 * (F : Int) + P)) = ((8 * F + P : Nat) : Int) by simp]
    cases hs : truthV sock with
    | true =>
      obtain ⟨s', a1, a2⟩ := send_run w s k address sock unix type (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">" ++ b) l hl h4 h5 h6 h7 n3 _ rfl
      refine ends_run hb (s' := s') ?_ a2
      rw [bind_run, by_ t ht, hn]; dsimp only
      unfold Lh.sysSend; vrun [h5, ts, hs]; vrun [h5, ts, hs] at a1; exact a1
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rcases b1 : w.bad "createSocket" [] with _ | e
      · let s1 : St := { s with heap := (((noted s (.tup [.str (cs "createSocket")])).heap.set k "socket" w.made.1).set k "unixsocket" w.made.2.1).set k "socktype" (.name w.made.2.2) }
        obtain ⟨s', a1, a2⟩ := send_run w { (noted s (.tup [.str (cs "createSocket")])) with heap := (((noted s (.tup [.str (cs "createSocket")])).heap.set k "socket" w.made.1).set k "unixsocket" w.made.2.1).set k "socktype" (.name w.made.2.2) } k address w.made.1 w.made.2.1 w.made.2.2 (cs "<" ++ dec (8 * F + P : Nat) ++ cs ">" ++ b) (l ++ [.tup [.str (cs "createSocket")]])
          (by simp only [set_get]; simp [noted_log hl]) (by vrun [h4]) (by vrun []) (by vrun []) (by vrun []) n4 _ rfl
        refine ends_run hb (s' := s') ?_ (by simpa using a2)
        rw [bind_run, by_ t ht, hn]; dsimp only
        unfold Lh.sysSend; vrun [h5, ts, hs, b1, setV_run]; vrun [h5, ts, hs, b1, setV_run] at a1; exact a1
      · refine ends_run hb (s' := noted s (.tup [.str (cs "createSocket")])) ?_ (noted_log hl _)
        rw [bind_run, by_ t ht, hn]; dsimp only
        unfold Lh.sysSend; vrun [h5, ts, hs, b1]
end PyLean.TextLibs.Rt
