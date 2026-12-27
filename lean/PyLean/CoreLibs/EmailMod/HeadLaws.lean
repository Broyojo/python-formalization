import PyLean.CoreLibs.EmailMod.LawWorld
import PyLean.CoreLibs.EmailMod.MsgTwo

/-!
The headers of a Message as a multimap whose names do not look at the case, and which keeps the order. The world: the state is the list of the headers of one message, each a name and a value; `lower` is any function, and so are what the policy makes of a value when it is stored and when it is read, and how many headers of a name it allows. First each body of message.py is shown to
compute a function on that list; the laws are about these functions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run)

abbrev Heads := List (T × Val)
structure HeadPolicy where
  low : T → T
  most : T → Option Nat
  store : T → Val → Val
  fetch : T → Val → Val
def toTup (p : T × Val) : Val := .tup [.str p.1, p.2]
def ofTup : Val → Option (T × Val)
  | .tup [.str n, v] => some (n, v)
  | _ => none
def headOut (P : HeadPolicy) : Out' Heads where
  attr n _ _ := .obj n
  setattr _ _ v l := match v with | .lst x => x.filterMap ofTup | _ => l
  call n a l := match n, a with
    | "_.lower()", [.str t] => (.ok (.str (P.low t)), l)
    | "_.header_fetch_parse(_, _)", [_, .str n, v] => (.ok (P.fetch n v), l)
    | "_.header_store_parse(_, _)", [_, .str n, v] => (.ok (.tup [.str n, P.store n v]), l)
    | "_.header_max_count(_)", [_, .str n] => (.ok (match P.most n with | some m => .int m | none => .none), l)
    | "_.append(_)", [_, .tup [.str n, v]] => (.ok .none, l ++ [(n, v)])
    | "_[_] = _", [_, .int i, .tup [.str n, v]] => (.ok .none, l.set i.toNat (n, v))
    | _, _ => (.ok .none, l)
  num _ _ l := l.length
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => a == b
    | "_ != _", [.str a, .str b] => a != b
    | "_ >= _", [.int a, .int b] => decide (a ≥ b)
    | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view _ l := some (l.map toTup)

abbrev HW (P : HeadPolicy) : World (Store Heads) Val := (headOut P).W

section
variable (P : HeadPolicy)
@[local simp] theorem h_attr (n : String) (o : Val) (u : Store Heads) : (HW P).attr n o u = (.ok (.obj n), u) := rfl
@[local simp] theorem h_lower (t : T) (u : Store Heads) : (HW P).call "_.lower()" [.str t] u = (.ok (.str (P.low t)), u) := by rcases u with ⟨s, b⟩; rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_fetch (o : Val) (n : T) (v : Val) (u : Store Heads) : (HW P).call "_.header_fetch_parse(_, _)" [o, .str n, v] u = (.ok (P.fetch n v), u) := by rcases u with ⟨s, b⟩; rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_store (o : Val) (n : T) (v : Val) (u : Store Heads) : (HW P).call "_.header_store_parse(_, _)" [o, .str n, v] u = (.ok (.tup [.str n, P.store n v]), u) := by rcases u with ⟨s, b⟩; rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_most (o : Val) (n : T) (u : Store Heads) : (HW P).call "_.header_max_count(_)" [o, .str n] u = (.ok (match P.most n with | some m => .int m | none => .none), u) := by rcases u with ⟨s, b⟩; rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_append (o : Val) (n : T) (v : Val) (s : Heads) (b : List (List Val)) : (HW P).call "_.append(_)" [o, .tup [.str n, v]] ⟨s, b⟩ = (.ok .none, ⟨s ++ [(n, v)], b⟩) := by rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_put (o : Val) (i : Int) (n : T) (v : Val) (s : Heads) (b : List (List Val)) : (HW P).call "_[_] = _" [o, .int i, .tup [.str n, v]] ⟨s, b⟩ = (.ok .none, ⟨s.set i.toNat (n, v), b⟩) := by rw [call_eq _ (by decide)]; simp [headOut]
@[local simp] theorem h_eq (a b : T) (u : Store Heads) : (HW P).test "_ == _" [.str a, .str b] u = (.ok (a == b), u) := by show (_, _) = _; simp [headOut]
@[local simp] theorem h_ne (a b : T) (u : Store Heads) : (HW P).test "_ != _" [.str a, .str b] u = (.ok (a != b), u) := by show (_, _) = _; simp [headOut]
@[local simp] theorem h_ge (a b : Int) (u : Store Heads) : (HW P).test "_ >= _" [.int a, .int b] u = (.ok (decide (a ≥ b)), u) := by show (_, _) = _; simp [headOut]
@[local simp] theorem h_pair (p : T × Val) (u : Store Heads) : (HW P).pair (toTup p) u = (.ok (.str p.1, p.2), u) := rfl
theorem h_iter (s : Heads) (b : List (List Val)) : (HW P).call "iter(_)" [.obj "_headers"] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [s.map toTup]⟩) := iter_view _ b rfl (by simp)
@[local simp] theorem h_lst (l : List Val) : (HW P).lst l = .lst l := rfl
@[local simp] theorem h_tup (l : List Val) : (HW P).tup l = .tup l := rfl
@[local simp] theorem h_str (l : T) : (HW P).str l = .str l := rfl
@[local simp] theorem h_int (l : Int) : (HW P).int l = .int l := rfl
@[local simp] theorem h_bool (l : Bool) : (HW P).bool l = .bool l := rfl
@[local simp] theorem h_none : (HW P).none = .none := rfl
@[local simp] theorem h_len (a : List Val) (s : Heads) (b : List (List Val)) : (HW P).num "len(_)" a ⟨s, b⟩ = (.ok (s.length : Int), ⟨s, b⟩) := rfl
@[local simp] theorem h_set (n : String) (o : Val) (l : List Val) (u : Store Heads) : (HW P).setattr n o (.lst l) u = (.ok (), { u with s := l.filterMap ofTup }) := rfl
theorem back_tup (l : Heads) : (l.map toTup).filterMap ofTup = l := by
  rw [List.filterMap_map, show (ofTup ∘ toTup) = some from rfl, List.filterMap_some]
theorem toTup_tup (p : T × Val) : Val.tup [.str p.1, p.2] = toTup p := rfl

/-! ### What the bodies compute -/

/-- The names are the same but for the case -/
def isName (name : T) (p : T × Val) : Bool := P.low p.1 == P.low name
def allOf (name : T) (l : Heads) : List Val := (l.filter (isName P name)).map fun p => P.fetch p.1 p.2
def without (name : T) (l : Heads) : Heads := l.filter fun p => !isName P name p

theorem foldl_tup {β : Type} (f : β → Val → β) (g : β → T × Val → β) (h : ∀ b p, f b (toTup p) = g b p) (l : Heads) (b : β) : (l.map toTup).foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x r ih => simp only [List.map, List.foldl, h, ih]
theorem foldl_filter {α : Type} (p : T × Val → Bool) (f : T × Val → α) (l : Heads) (b : List α) : l.foldl (fun b x => if p x = true then b ++ [f x] else b) b = b ++ (l.filter p).map f := by
  induction l generalizing b with
  | nil => simp
  | cons x r ih => simp only [List.foldl, ih, List.filter]; split <;> simp_all
/-- A loop over the headers whose passes only compute -/
theorem heads_over {β : Type} {n : Nat} {s : Heads} {b : List (List Val)} {body : β → Val × Val → LM Heads β} (g : β → T × Val → β) (hn : s.length < n) (hb : ∀ v p u, body v (.str p.1, p.2) u = (.ok (g v p), u)) (v : β) :
    overP (HW P) n (.obj "_headers") v body ⟨s, b⟩ = (.ok (s.foldl g v), ⟨s, b ++ [[]]⟩) := by
  unfold overP
  have h : ∀ (v : β) (x : Val) (u : Store Heads), x ∈ s.map toTup → (do body v (← (HW P).pair x)) u = (.ok (match ofTup x with | some p => g v p | none => v), u) := by
    intro v x u hx; obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    rw [bind_run, h_pair]; exact hb v p u
  rw [over_pure (headOut P) h (by simpa using hn) (h_iter P s b), foldl_tup _ g (fun _ _ => rfl)]
/-- The same for a loop that a pass can end -/
def runH {β γ : Type} (f : β → T × Val → β ⊕ γ) (fin : β → γ) : Heads → β → γ
  | [], b => fin b
  | x :: r, b => match f b x with
    | .inl b => runH f fin r b
    | .inr c => c
theorem heads_overE {β γ : Type} {n : Nat} {s : Heads} {b : List (List Val)} {body : β → Val × Val → LM Heads (β ⊕ γ)} {fin : β → γ} (g : β → T × Val → β ⊕ γ) (hn : s.length < n) (hb : ∀ v p u, body v (.str p.1, p.2) u = (.ok (g v p), u)) (v : β) :
    ∃ r, overEP (HW P) n (.obj "_headers") v body fin ⟨s, b⟩ = (.ok (runH g fin s v), ⟨s, b ++ [r]⟩) := by
  unfold overEP
  have h : ∀ (v : β) (x : Val) (u : Store Heads), x ∈ s.map toTup → (do body v (← (HW P).pair x)) u = (.ok (match ofTup x with | some p => g v p | none => .inl v), u) := by
    intro v x u hx; obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    rw [bind_run, h_pair]; exact hb v p u
  refine ⟨(runE (fun v x => match ofTup x with | some p => g v p | none => .inl v) fin (s.map toTup) v).2, ?_⟩
  rw [overE_pure (headOut P) h (by simpa using hn) (h_iter P s b) v]
  suffices ∀ (s : Heads) v, (runE (fun v x => match ofTup x with | some p => g v p | none => .inl v) fin (s.map toTup) v).1 = runH g fin s v by rw [this]
  intro s; induction s with
  | nil => intro v; rfl
  | cons x r ih =>
    intro v; simp only [List.map, runE, runH]
    have : ofTup (toTup x) = some x := rfl
    rw [this]; dsimp only
    rcases g v x with w | c
    · exact ih w
    · rfl

variable {n : Nat} {self : Val} {name : T} {s : Heads} {b : List (List Val)}
/-- The value and the headers after a call -/
def run {α : Type} (m : LM Heads α) (s : Heads) : Except Val α × Heads := let r := m ⟨s, []⟩; (r.1, r.2.s)

theorem del_computes (hn : s.length < n) : run (msgDelitem (HW P) n (self, .str name)) s = (.ok (), without P name s) := by
  unfold run msgDelitem
  dsimp only
  rw [bind_run, h_lower]; dsimp only
  rw [bind_run, h_attr]; dsimp only; rw [bind_run]
  rw [heads_over P (fun l p => if (P.low p.1 != P.low name) = true then l ++ [toTup p] else l) hn (by intro v p u; simp only [bind_run, h_lower, h_ne]; rcases Bool.eq_false_or_eq_true (P.low p.1 != P.low name) with hc | hc <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false, pure_run] <;> rfl)]
  dsimp only
  rw [foldl_filter, h_lst, h_set, List.nil_append, back_tup]; rfl
theorem getAll_computes (hn : s.length < n) (o : Option Val) : run (getAll (HW P) n (self, .str name, o)) s = (.ok (if (allOf P name s).isEmpty = true then o.getD .none else .lst (allOf P name s)), s) := by
  unfold run getAll
  dsimp only
  rw [bind_run, h_lower]; dsimp only
  rw [bind_run, h_attr]; dsimp only; rw [bind_run]
  rw [heads_over P (fun l p => if isName P name p = true then l ++ [P.fetch p.1 p.2] else l) hn (by intro v p u; simp only [lowerIs, byPolicy, bind_run, h_lower, h_eq, h_attr, isName]; rcases Bool.eq_false_or_eq_true (P.low p.1 == P.low name) with hc | hc <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false, bind_run, pure_run, h_attr, h_fetch])]
  dsimp only
  rw [foldl_filter]
  simp only [List.nil_append]; unfold allOf; split <;> rfl
theorem get_computes (hn : s.length < n) (o : Option Val) : run (msgGet (HW P) n (self, .str name, o)) s = (.ok ((allOf P name s).head?.getD (o.getD .none)), s) := by
  unfold run msgGet
  dsimp only
  rw [bind_run, h_lower]; dsimp only
  rw [bind_run, h_attr]; dsimp only
  obtain ⟨r, hr⟩ := heads_overE P (n := n) (s := s) (b := []) (fin := fun _ : Unit => o.getD (HW P).none) (body := fun _ (k, v) => do if (← lowerIs (HW P) k (.str (P.low name))) = true then return .inr (← byPolicy (HW P) "_.header_fetch_parse(_, _)" self k v) else return .inl ())
    (fun _ p => if isName P name p = true then .inr (P.fetch p.1 p.2) else .inl ()) hn (by intro v p u; simp only [lowerIs, byPolicy, bind_run, h_lower, h_eq, h_attr, isName]; rcases Bool.eq_false_or_eq_true (P.low p.1 == P.low name) with hc | hc <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false, bind_run, pure_run, h_attr, h_fetch]) ()
  rw [hr]; dsimp only; congr 1
  clear hr hn; congr 1
  induction s with
  | nil => rfl
  | cons x t ih =>
    unfold runH allOf; unfold allOf at ih; simp only [List.filter]
    cases hx : isName P name x
    · simp only [Bool.false_eq_true, ite_false]; exact ih
    · rfl
theorem contains_computes (hn : s.length < n) : run (msgContains (HW P) n (self, .str name)) s = (.ok (.bool (s.any (isName P name))), s) := by
  unfold run msgContains
  dsimp only
  rw [bind_run, h_lower]; dsimp only
  rw [bind_run, h_attr]; dsimp only
  obtain ⟨r, hr⟩ := heads_overE P (n := n) (s := s) (b := []) (fin := fun _ : Unit => (HW P).bool false) (body := fun _ (k, _) => do if (← (HW P).test "_ == _" [.str (P.low name), ← (HW P).call "_.lower()" [k]]) = true then return .inr ((HW P).bool true) else return .inl ())
    (fun _ p => if isName P name p = true then .inr (.bool true) else .inl ()) hn (by intro v p u; simp only [bind_run, h_lower, h_eq, isName, Bool.beq_comm (a := P.low name)]; rcases Bool.eq_false_or_eq_true (P.low p.1 == P.low name) with hc | hc <;> simp only [hc, Bool.false_eq_true, ite_true, ite_false, bind_run, pure_run, h_attr, h_fetch] <;> rfl) ()
  rw [hr]; dsimp only; congr 1
  clear hr hn; congr 1
  induction s with
  | nil => rfl
  | cons x t ih => 
    unfold runH; simp only [List.any]; cases hx : isName P name x
    · simp only [Bool.false_eq_true, ite_false, Bool.false_or]; exact ih
    · rfl
theorem each_computes (hn : s.length < n) (f : Val → Val → LM Heads Val) (g : T × Val → Val) (hf : ∀ p u, f (.str p.1) p.2 u = (.ok (g p), u)) : run (eachHeader (HW P) n self f) s = (.ok (.lst (s.map g)), s) := by
  unfold run eachHeader
  rw [bind_run, h_attr]; dsimp only; rw [bind_run]
  rw [heads_over P (fun l p => l ++ [g p]) hn (by intro v p u; simp only [bind_run, hf]; rfl)]
  dsimp only
  have : ∀ (s : Heads) (l : List Val), s.foldl (fun l p => l ++ [g p]) l = l ++ s.map g := by intro s; induction s with
    | nil => simp
    | cons x r ih => intro l; simp [ih]
  rw [this]; rfl
theorem keys_computes (hn : s.length < n) : run (msgKeys (HW P) n self) s = (.ok (.lst (s.map fun p => .str p.1)), s) := each_computes P hn _ _ fun _ _ => rfl
theorem values_computes (hn : s.length < n) : run (msgValues (HW P) n self) s = (.ok (.lst (s.map fun p => P.fetch p.1 p.2)), s) := each_computes P hn _ _ fun _ _ => by simp only [byPolicy, bind_run, h_attr, h_fetch]
theorem items_computes (hn : s.length < n) : run (msgItems (HW P) n self) s = (.ok (.lst (s.map fun p => .tup [.str p.1, P.fetch p.1 p.2])), s) := each_computes P hn _ _ fun _ _ => by simp only [byPolicy, bind_run, h_attr, h_fetch]; rfl
/-- How many headers of the name there are when the policy refuses one more, if it ever does -/
def refuses (name : T) (l : Heads) : Bool := match P.most name with
  | some m => m != 0 && decide (m ≤ (l.filter (isName P name)).length)
  | none => false
theorem count_over {m : Nat} (hm : m ≠ 0) (body : Int → Val × Val → LM Heads Int) (e : Val)
    (hb : ∀ (i : Nat) (p : T × Val) u, body i (.str p.1, p.2) u = if isName P name p = true then (if m ≤ i + 1 then (.error e, u) else (.ok ((i + 1 : Nat) : Int), u)) else (.ok (i : Int), u)) :
    ∀ (l : Heads) (n i : Nat) (b : List (List Val)), l.length < n → i < m → (l.filter (isName P name)).length + i < m →
      forX (HW P) (fun b x => do body b (← (HW P).pair x)) (.iter b.length) n (i : Int) ⟨s, b ++ [l.map toTup]⟩ = (.ok (((l.filter (isName P name)).length + i : Nat) : Int), ⟨s, b ++ [[]]⟩)
  | [], n, i, b, hn, _, _ => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [forX, whileX, bind_run, List.map, next_nil]; simp [pure_run]
  | x :: r, n, i, b, hn, hi, hl => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold forX whileX
    simp only [bind_run, List.map, next_cons, h_pair, hb]
    cases hx : isName P name x
    · simp only [Bool.false_eq_true, ite_false, pure_run]
      have := count_over hm body e hb r n i b (by simp at hn; omega) hi (by simpa [List.filter, hx] using hl)
      unfold forX at this; rw [this]; simp [List.filter, hx]
    · have hl' : (r.filter (isName P name)).length + (i + 1) < m := by simp [List.filter, hx] at hl; omega
      simp only [ite_true, if_neg (show ¬m ≤ i + 1 by omega), pure_run]
      have := count_over hm body e hb r n (i + 1) b (by simp at hn; omega) (by omega) hl'
      unfold forX at this; rw [this]; simp [List.filter, hx]; omega
theorem count_stops {m : Nat} (hm : m ≠ 0) (body : Int → Val × Val → LM Heads Int) (e : Val)
    (hb : ∀ (i : Nat) (p : T × Val) u, body i (.str p.1, p.2) u = if isName P name p = true then (if m ≤ i + 1 then (.error e, u) else (.ok ((i + 1 : Nat) : Int), u)) else (.ok (i : Int), u)) :
    ∀ (l : Heads) (n i : Nat) (b : List (List Val)), l.length < n → i < m → m ≤ (l.filter (isName P name)).length + i →
      ∃ r, forX (HW P) (fun b x => do body b (← (HW P).pair x)) (.iter b.length) n (i : Int) ⟨s, b ++ [l.map toTup]⟩ = (.error e, ⟨s, b ++ [r]⟩)
  | [], n, i, b, hn, hi, hl => by simp at hl; omega
  | x :: r, n, i, b, hn, hi, hl => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold forX whileX
    simp only [bind_run, List.map, next_cons, h_pair, hb]
    cases hx : isName P name x
    · simp only [Bool.false_eq_true, ite_false, pure_run]
      have := count_stops hm body e hb r n i b (by simp at hn; omega) hi (by simpa [List.filter, hx] using hl)
      unfold forX at this; exact this
    · simp only [ite_true]
      by_cases h : m ≤ i + 1
      · simp only [if_pos h]; exact ⟨_, rfl⟩
      · simp only [if_neg h, pure_run]
        have := count_stops hm body e hb r n (i + 1) b (by simp at hn; omega) (by omega) (by simp [List.filter, hx] at hl; omega)
        unfold forX at this; exact this
theorem set_computes (hn : s.length < n) (v : Val) : ∃ m, run (msgSetitem (HW P) n (self, .str name, v)) s = if refuses P name s = true then (.error (.exc "ValueError" [m]), s) else (.ok (), s ++ [(name, P.store name v)]) := by
  unfold run msgSetitem refuses
  dsimp only
  simp only [bind_run, h_attr, h_most, do_, byPolicy]
  cases hm : P.most name with
  | none =>
    dsimp only
    rw [show (HW P).truth Val.none = pure false from rfl, pure_run]; dsimp only
    simp only [Bool.false_eq_true, ite_false, bind_run, pure_run, h_attr, h_store, h_append]
    exact ⟨.none, trivial⟩
  | some m =>
    dsimp only
    rw [show (HW P).truth (.int m) = pure ((m : Int) != 0) from rfl, pure_run]; dsimp only
    by_cases h0 : m = 0
    · subst h0
      simp only [bind_run, pure_run, h_attr, h_store, h_append, show (((0 : Nat) : Int) != 0) = false from rfl, Bool.false_eq_true, ite_false, show ((0 : Nat) != 0) = false from rfl, Bool.false_and]
      exact ⟨.none, trivial⟩
    · have h1 : ((m : Int) != 0) = true := by simp; exact h0
      have h2 : (m != 0) = true := by simp; exact h0
      simp only [h1, h2, ite_true, Bool.true_and, decide_eq_true_eq, countNames, bind_run, h_lower]
      obtain ⟨t, ht⟩ : ∃ t, ∀ u : Store Heads, (HW P).call "_.format(_, _)" [(HW P).s "There may be at most {} {} headers in a message", .int m, .str name] u = (.ok t, u) := ⟨.none, fun u => by rcases u with ⟨s, b⟩; rw [call_eq _ (by decide)]; simp [headOut]⟩
      refine ⟨t, ?_⟩
      generalize hB : (fun (found : Int) (x : Val × Val) => _) = body
      have hb : ∀ (i : Nat) (p : T × Val) u, body i (.str p.1, p.2) u = if isName P name p = true then (if m ≤ i + 1 then (.error (.exc "ValueError" [t]), u) else (.ok ((i + 1 : Nat) : Int), u)) else (.ok (i : Int), u) := by
        intro i p u; rw [← hB]; simp only [bind_run, lowerIs, h_lower, h_eq, isName]
        rcases Bool.eq_false_or_eq_true (P.low p.1 == P.low name) with hc | hc
        rotate_left
        · simp only [hc, ite_true, Bool.false_eq_true, ite_false, pure_run]
        · simp only [hc, Bool.true_eq_false, ite_false, ite_true, h_int, bind_run, h_ge, decide_eq_true_eq, failO, ht, raise_run]
          by_cases h : m ≤ i + 1
          · rw [if_pos (by omega), if_pos h, bind_run, ht]; rfl
          · rw [if_neg (by omega), if_neg h]; rfl
      simp only [h_attr, overP, PyLean.TextLibs.Op.over, bind_run, h_iter]
      by_cases h : m ≤ (s.filter (isName P name)).length
      · obtain ⟨r, hr⟩ := count_stops P (name := name) (s := s) h0 body _ hb s n 0 [] hn (by omega) (by simpa using h)
        rw [if_pos h]
        have hr : forX (HW P) (fun b x => do body b (← (HW P).pair x)) (.iter ([] : List (List Val)).length) n (0 : Int) ⟨s, [] ++ [s.map toTup]⟩ = _ := hr
        rw [hr]
      · have hr := count_over P (name := name) (s := s) h0 body _ hb s n 0 [] hn (by omega) (by simpa using h)
        rw [if_neg h]
        have hr : forX (HW P) (fun b x => do body b (← (HW P).pair x)) (.iter ([] : List (List Val)).length) n (0 : Int) ⟨s, [] ++ [s.map toTup]⟩ = _ := hr
        rw [hr]; simp only [pure_run, h_store, h_append]

/-! ### `replace_header` -/

/-- The first header of the name keeps its own name and its place, and gets the new value; None if there is none -/
def replaced (name : T) (v : Val) : Heads → Option Heads
  | [] => none
  | p :: r => if isName P name p = true then some ((p.1, P.store p.1 v) :: r) else (replaced name v r).map (p :: ·)
theorem replace_loop (v : Val) (G : Int → LM Heads (Int ⊕ Bool)) (b : List (List Val))
    (h1 : ∀ (i : Nat) (p : T × Val) (r : Heads), i < s.length → G i ⟨s, b ++ [(p :: r).map toTup]⟩ =
      if isName P name p = true then (.ok (.inr true), ⟨s.set i (p.1, P.store p.1 v), b ++ [r.map toTup]⟩) else (.ok (.inl ((i + 1 : Nat) : Int)), ⟨s, b ++ [r.map toTup]⟩))
    (h0 : ∀ u, G (s.length : Int) u = (.ok (.inr false), u)) :
    ∀ (r pre : Heads) (n : Nat), s = pre ++ r → r.length < n →
      ∃ b', whileX (HW P) G n (pre.length : Int) ⟨s, b ++ [r.map toTup]⟩ = (.ok (replaced P name v r).isSome, ⟨match replaced P name v r with | some r' => pre ++ r' | none => s, b'⟩)
  | [], pre, n, hs, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have : pre.length = s.length := by rw [hs]; simp
    unfold whileX; rw [this, bind_run, h0]; exact ⟨_, rfl⟩
  | p :: r, pre, n, hs, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold whileX; rw [bind_run, h1 pre.length p r (by rw [hs]; simp)]
    unfold replaced
    rcases Bool.eq_false_or_eq_true (isName P name p) with hc | hc
    · simp only [hc, ite_true]
      refine ⟨b ++ [r.map toTup], ?_⟩
      rw [pure_run]; dsimp only [Option.isSome]
      have : s.set pre.length (p.1, P.store p.1 v) = pre ++ (p.1, P.store p.1 v) :: r := by rw [hs]; simp
      rw [this]
    · simp only [hc, Bool.false_eq_true, ite_false]
      obtain ⟨b', h⟩ := replace_loop v G b h1 h0 r (pre ++ [p]) n (by rw [hs]; simp) (by simp at hn; omega)
      have hl : (((pre ++ [p]).length : Nat) : Int) = ((pre.length + 1 : Nat) : Int) := by simp
      rw [hl] at h; refine ⟨b', h.trans ?_⟩
      cases replaced P name v r <;> simp
theorem replace_computes (hn : s.length < n) (v : Val) : run (replaceHeader (HW P) n (self, .str name, v)) s = match replaced P name v s with
    | some l => (.ok (), l)
    | none => (.error (.exc "KeyError" [.str (P.low name)]), s) := by
  unfold run replaceHeader
  dsimp only
  rw [bind_run, h_lower]; dsimp only
  rw [bind_run, h_attr]; dsimp only
  rw [bind_run, h_len]; dsimp only
  rw [bind_run, h_attr]; dsimp only
  rw [bind_run, h_iter]; dsimp only
  rw [bind_run]
  generalize hG : (fun i : Int => _) = G
  obtain ⟨b', h⟩ := replace_loop P (s := s) (name := name) v G [] (by
      intro i p r hi; rw [← hG]
      simp only [ge_iff_le, if_neg (show ¬((s.length : Int) ≤ (i : Int)) by omega), nextOr, bind_run, List.map, next_cons, h_pair, lowerIs, h_lower, h_eq, isName]
      rcases Bool.eq_false_or_eq_true (P.low p.1 == P.low name) with hc | hc
      · simp only [hc, ite_true, bind_run, byPolicy, h_attr, h_store, putItem, do_, h_int, h_put, Int.toNat_natCast]; rfl
      · simp only [hc, Bool.false_eq_true, ite_false]; rfl) (by intro u; rw [← hG]; simp only [ge_iff_le, Int.le_refl, ite_true]; rfl) s [] n rfl hn
  have h : whileX (HW P) G n (0 : Int) ⟨s, [] ++ [s.map toTup]⟩ = _ := h
  rw [h]
  cases replaced P name v s <;> rfl

/-! ### The laws -/

variable {other : T} {v : Val} {l : Heads}
theorem isName_eq (h : P.low other = P.low name) : isName P other = isName P name := by funext p; simp only [isName, h]
theorem all_eq (h : P.low other = P.low name) (l : Heads) : allOf P other l = allOf P name l := by unfold allOf; rw [isName_eq P h]
theorem all_del (l : Heads) : allOf P other (without P name l) = if P.low other = P.low name then [] else allOf P other l := by
  unfold allOf without
  rw [List.filter_filter]
  split
  · rename_i h; rw [isName_eq P h]; simp
  · rename_i h; congr 1; apply List.filter_congr; intro p _
    simp only [isName]
    by_cases h' : P.low p.1 = P.low other
    · simp [h', h]
    · simp [h']
theorem all_add (l : Heads) (n : T) (x : Val) : allOf P other (l ++ [(n, x)]) = allOf P other l ++ if P.low n = P.low other then [P.fetch n x] else [] := by
  unfold allOf; rw [List.filter_append, List.map_append]; congr 1
  by_cases h : P.low n = P.low other <;> simp [isName, h]
theorem replaced_none (l : Heads) : replaced P name v l = none ↔ allOf P name l = [] := by
  induction l with
  | nil => simp [replaced, allOf]
  | cons p r ih =>
    unfold replaced
    rcases Bool.eq_false_or_eq_true (isName P name p) with hc | hc
    · simp [hc, allOf]
    · simp only [hc, Bool.false_eq_true, ite_false, Option.map_eq_none_iff, ih]; simp [allOf, hc]
/-- Names, order and all other names stay; of the name itself the first value is new and the others stay. -/
theorem replaced_all {l l' : Heads} (h : replaced P name v l = some l') : l'.map Prod.fst = l.map Prod.fst ∧ (∀ other, P.low other ≠ P.low name → allOf P other l' = allOf P other l) ∧
    ∃ n, P.low n = P.low name ∧ allOf P name l' = P.fetch n (P.store n v) :: (allOf P name l).tail := by
  induction l generalizing l' with
  | nil => simp [replaced] at h
  | cons p r ih =>
    unfold replaced at h
    rcases Bool.eq_false_or_eq_true (isName P name p) with hc | hc
    · simp only [hc, ite_true, Option.some.injEq] at h; subst h
      have hn : P.low p.1 = P.low name := by simpa [isName] using hc
      refine ⟨rfl, fun o ho => ?_, p.1, hn, ?_⟩
      · have : isName P o p = false := by simp [isName, hn]; exact fun h => ho h.symm
        have h2 : isName P o (p.1, P.store p.1 v) = false := this
        simp [allOf, List.filter, this, h2]
      · have h2 : isName P name (p.1, P.store p.1 v) = true := hc
        simp [allOf, List.filter, hc, h2]
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      cases hr : replaced P name v r with
      | none => rw [hr] at h; simp at h
      | some r' =>
        rw [hr] at h; simp at h; subst h
        obtain ⟨a, b, n, c, d⟩ := ih hr
        refine ⟨by simp [a], fun o ho => ?_, n, c, ?_⟩
        · have := b o ho; unfold allOf at this ⊢; simp only [List.filter]; split <;> simp [this]
        · unfold allOf at d ⊢; simp only [List.filter, hc]; exact d
end

/-- The bodies compute a multimap. For any headers of a message, any `lower`, any policy and more passes than headers: what each method gives or raises and what it leaves of the headers are these functions of the list. -/
def HeadersCompute : Prop := ∀ (P : HeadPolicy) (n : Nat) (self : Val) (name : T) (l : Heads), l.length < n →
  run (msgDelitem (HW P) n (self, .str name)) l = (.ok (), without P name l) ∧
  (∀ o, run (getAll (HW P) n (self, .str name, o)) l = (.ok (if (allOf P name l).isEmpty = true then o.getD .none else .lst (allOf P name l)), l)) ∧
  (∀ o, run (msgGet (HW P) n (self, .str name, o)) l = (.ok ((allOf P name l).head?.getD (o.getD .none)), l)) ∧
  run (msgContains (HW P) n (self, .str name)) l = (.ok (.bool (l.any (isName P name))), l) ∧
  run (msgKeys (HW P) n self) l = (.ok (.lst (l.map fun p => .str p.1)), l) ∧
  run (msgValues (HW P) n self) l = (.ok (.lst (l.map fun p => P.fetch p.1 p.2)), l) ∧
  run (msgItems (HW P) n self) l = (.ok (.lst (l.map fun p => .tup [.str p.1, P.fetch p.1 p.2])), l) ∧
  (∀ v, ∃ m, run (msgSetitem (HW P) n (self, .str name, v)) l = if refuses P name l = true then (.error (.exc "ValueError" [m]), l) else (.ok (), l ++ [(name, P.store name v)])) ∧
  ∀ v, run (replaceHeader (HW P) n (self, .str name, v)) l = match replaced P name v l with
    | some l' => (.ok (), l')
    | none => (.error (.exc "KeyError" [.str (P.low name)]), l)
theorem headersCompute_proven : HeadersCompute := fun P n self name l hn =>
  ⟨del_computes P hn, getAll_computes P hn, get_computes P hn, contains_computes P hn, keys_computes P hn, values_computes P hn, items_computes P hn, set_computes P hn, replace_computes P hn⟩
/-- The laws of the multimap: names that are the same but for the case have the same values; after a deletion none of the name are left, those of other names stay, and the rest is in its order; one that is added comes after all others of its name; `replace_header` refuses exactly a name that is not there, and else keeps all names and their order, all values of other names, and all values of the name but the first. -/
def HeadersMultimap : Prop := ∀ (P : HeadPolicy) (name other : T) (l : Heads) (v : Val),
  (P.low other = P.low name → allOf P other l = allOf P name l) ∧
  allOf P other (without P name l) = (if P.low other = P.low name then [] else allOf P other l) ∧ (without P name l).Sublist l ∧
  allOf P other (l ++ [(name, P.store name v)]) = allOf P other l ++ (if P.low name = P.low other then [P.fetch name (P.store name v)] else []) ∧
  (l.any (isName P name) = false ↔ allOf P name l = []) ∧
  (replaced P name v l = none ↔ allOf P name l = []) ∧
  ∀ l', replaced P name v l = some l' → l'.map Prod.fst = l.map Prod.fst ∧ (∀ other, P.low other ≠ P.low name → allOf P other l' = allOf P other l) ∧
    ∃ n, P.low n = P.low name ∧ allOf P name l' = P.fetch n (P.store n v) :: (allOf P name l).tail
theorem headersMultimap_proven : HeadersMultimap := fun P name other l v =>
  ⟨fun h => all_eq P h l, all_del P l, List.filter_sublist, all_add P l _ _, by simp [allOf], replaced_none P l, fun _ h => replaced_all P h⟩
end PyLean.CoreLibs.EmailMod
