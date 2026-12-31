import PyLean.CoreLibs.Osv.Laws
import PyLean.CoreLibs.Tva.Proofs

/-! Each of these functions of Objects/object.c gives what its law says. -/

namespace PyLean.CoreLibs.Osv

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step eq_iff')
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Cll (cut attempt_ Ev ev_gives ev_attempt)
open PyLean.CoreLibs.Tva (ok last)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
theorem named {α : Type} {Q : α → Prop} {A : (α → Prop) → Prop} : (∀ P : α → Prop, (∀ s, P s ↔ Q s) → A P) ↔ A Q :=
  ⟨fun h => h Q fun _ => Iff.rfl, fun h P e => by rw [show P = Q from funext fun s => propext (e s)]; exact h⟩
theorem named2 {α γ : Type} {Q : α → γ → Prop} {A : (α → γ → Prop) → Prop} : (∀ P : α → γ → Prop, (∀ a s, P a s ↔ Q a s) → A P) ↔ A Q :=
  ⟨fun h => h Q fun _ _ => Iff.rfl, fun h P e => by rw [show P = Q from funext fun a => funext fun s => propext (e a s)]; exact h⟩
theorem eqn {α : Type} {t : α} {A : α → Prop} : (∀ s, s = t → A s) ↔ A t := eq_iff' Iff.rfl
theorem opt_n {o : Option α} {A : Prop} {B : α → Prop} {p : L E S β} {q : α → L E S β} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : Opt o A B ↔ Gives (match o with | some a => q a | none => p) s y := by
  cases o with
  | none => exact (opt_none rfl).trans h1
  | some a => exact (opt_some rfl).trans (h2 a)

theorem digit_eq {n : Nat} (h : n < 16) : hexDigit n = digit n := (by decide : ∀ n < 16, hexDigit n = digit n) n h
theorem escape_iff {c : Nat} {t : List Nat} : Escaped c t ↔ t = escape_ c := by
  have m (n : Nat) : hexDigit (n % 16) = digit (n % 16) := digit_eq (Nat.mod_lt _ (by decide))
  have h2 : codes "\\x" ++ [digit (c / 16 % 16), digit (c % 16)] = 92 :: 120 :: hexs 2 c := by
    simp [hexs, List.range, List.range.loop, Nat.shiftRight_eq_div_pow, m]; rfl
  have h4 : codes "\\u" ++ [digit (c / 4096 % 16), digit (c / 256 % 16), digit (c / 16 % 16), digit (c % 16)] = 92 :: 117 :: hexs 4 c := by
    simp [hexs, List.range, List.range.loop, Nat.shiftRight_eq_div_pow, m]; rfl
  have h8 : codes "\\U" ++ [digit (c / 268435456 % 16), digit (c / 16777216 % 16), digit (c / 1048576 % 16), digit (c / 65536 % 16), digit (c / 4096 % 16), digit (c / 256 % 16), digit (c / 16 % 16), digit (c % 16)] = 92 :: 85 :: hexs 8 c := by
    simp [hexs, List.range, List.range.loop, Nat.shiftRight_eq_div_pow, m]; rfl
  unfold Escaped escape_; rw [h2, h4, h8]
  by_cases a : c < 128
  · rw [if_pos a]; exact ⟨fun h => h.1 a, fun h => ⟨fun _ => h, by omega, by omega, by omega⟩⟩
  · rw [if_neg a]
    by_cases b : c < 256
    · rw [if_pos b]; exact ⟨fun h => h.2.1 (by omega) b, fun h => ⟨by omega, fun _ _ => h, by omega, by omega⟩⟩
    · rw [if_neg b]
      by_cases d : c < 65536
      · rw [if_pos d]; exact ⟨fun h => h.2.2.1 (by omega) d, fun h => ⟨by omega, by omega, fun _ _ => h, by omega⟩⟩
      · rw [if_neg d]; exact ⟨fun h => h.2.2.2 (by omega), fun h => ⟨by omega, by omega, by omega, fun _ => h⟩⟩
theorem escapes {A : (Nat → List Nat) → Prop} : (∀ t : Nat → List Nat, (∀ c, Escaped c (t c)) → A t) ↔ A escape_ :=
  ⟨fun h => h _ fun _ => escape_iff.2 rfl, fun h t e => by rw [show t = escape_ from funext fun c => escape_iff.1 (e c)]; exact h⟩

theorem done_iff {fp : Nat} {we : Bool} {short : Prop} {y : Res E S Unit} (h : short ↔ we = true) : DoneAt W fp short s y ↔ Gives (done_ W fp we) s y := by
  unfold DoneAt done_ bad_
  refine w1 (if_iff ?_ ?_ |> Iff.trans (by rw [h]))
  · exact mb (sb (sb gives_throw))
  · exact s1
theorem badp {e : E} {y : Res E S Unit} : y = (.error (.out e), W.leave s) ↔ Gives (bad_ W e) s y := sb gives_throw
theorem str3 {a b c d e : String} : s!"{a}{b}{c}{d}{e}" = a ++ b ++ c ++ d ++ e := by simp [toString]
theorem print_iff {v : Option O} {fp : Nat} {f : Int} {y : Res E S Unit} : PrintAt W v fp f s y ↔ Gives (print_ W v fp f) s y := by
  refine ask_iff fun _ s => ask_iff fun _ s => eqn.trans (sb (opt_iff ?_ fun o => w1 ?_))
  · exact mb (done_iff (by simp))
  · refine Iff.trans (and_congr_right fun _ => imp_congr_left Int.not_le.symm) (if_iff (mb ?_) ?_)
    · rw [show s!"<refcnt {W.refcnt o (W.clearErr fp s)} at {W.addr (some o) (W.clearErr fp s)}>" = "<refcnt " ++ toString (W.refcnt o (W.clearErr fp s)) ++ " at " ++ W.addr (some o) (W.clearErr fp s) ++ ">" by simp [toString]]
      exact done_iff (by simp)
    · have key (g : Op E S O) (s : S) : (Try (g s) (fun e s => y = (.error (.out e), W.leave s)) fun r s => Try (W.utf8 r s) (fun e s => y = (.error (.out e), W.leave s)) fun t s => DoneAt W fp ((W.write fp t s).1 = false) (W.write fp t s).2 y) ↔
          Gives (try_ g >>= fun r => match r with | .error e => bad_ W e | .ok r => (try_ (W.utf8 r) >>= fun t => match t with | .error e => bad_ W e | .ok t => make (W.write fp t) >>= fun all => done_ W fp (!all))) s y :=
        try_iff (fun _ _ => badp) fun _ _ => try_iff (fun _ _ => badp) fun _ _ => mb (done_iff (by simp))
      rcases Int.emod_two_eq f with h | h
      · rw [if_neg (by omega)]
        exact Iff.trans ⟨fun g => g _ (fun q => by omega) (fun _ => rfl), fun g t _ e => by rw [e h]; exact g⟩ (key (W.reprOf (some o)) _)
      · rw [if_pos h]
        exact Iff.trans ⟨fun g => g _ (fun _ => rfl) (fun q => by omega), fun g t e _ => by rw [e h]; exact g⟩ (key (W.strOf (some o)) _)

theorem hashNot_iff {v : O} {y : Res E S Int} : y = (.error (.new "TypeError" ("unhashable type: '" ++ cut 200 (W.tpName v s) ++ "'")), s) ↔ Gives (hashNot_ W v) s y := by
  refine w1 ?_; rw [show s!"unhashable type: '{cut 200 (W.tpName v s)}'" = "unhashable type: '" ++ cut 200 (W.tpName v s) ++ "'" by simp [toString]]; exact gives_fail
theorem new_iff {a : List O} {k : List (O × O)} {x : O} {m : String} {y : Res E S O} : ((a = [] ∧ k = [] → y = (.ok x, s)) ∧ (¬(a = [] ∧ k = []) → y = (.error (.new "TypeError" m), s))) ↔ Gives (if a.length ≠ 0 ∨ k.length ≠ 0 then fail "TypeError" m else return x) s y :=
  and_comm.trans (ifc (d := a = [] ∧ k = []) (by simp only [ne_eq, List.length_eq_zero_iff]; exact Decidable.not_and_iff_or_not.symm) gives_fail ok)

variable [DecidableEq O]
theorem find_some {l : List O} {x : O} : ∀ {n i : Nat}, n ≤ l.length → findDown l x n = some i → i < n ∧ l[i]? = some x ∧ ∀ j, i < j → j < n → l[j]? ≠ some x
  | 0, _, _, h => by cases h
  | n + 1, i, hn, h => by
    unfold findDown at h; split at h
    · next e => cases h; exact ⟨by omega, e, fun j a b => by omega⟩
    · next e =>
      obtain ⟨a, b, c⟩ := find_some (by omega) h
      exact ⟨by omega, b, fun j p q => if r : j = n then by subst r; exact e else c j p (by omega)⟩
theorem find_none {l : List O} {x : O} : ∀ {n : Nat}, findDown l x n = none → ∀ j < n, l[j]? ≠ some x
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h, j, hj => by
    unfold findDown at h; split at h
    · cases h
    · next e => exact if r : j = n then by subst r; exact e else find_none h j (by omega)
theorem find_mem {l : List O} {x : O} : (findDown l x l.length).isSome = true ↔ x ∈ l := by
  cases h : findDown l x l.length with
  | none => simp only [Option.isSome_none]; exact ⟨nofun, fun m => by obtain ⟨j, hj, e⟩ := List.getElem_of_mem m; exact absurd (by rw [List.getElem?_eq_getElem hj, e]) (find_none h j hj)⟩
  | some i => simp only [Option.isSome_some, true_iff]; exact List.mem_of_getElem? (find_some (Nat.le_refl _) h).2.1
theorem find_last {l : List O} {x : O} {i : Nat} (h : findDown l x l.length = some i) : LastAt l x i := by
  obtain ⟨a, b, c⟩ := find_some (Nat.le_refl _) h
  refine ⟨l.take i, l.drop (i + 1), ?_, fun m => ?_, by simp; omega⟩
  · have e : l[i] = x := by rw [List.getElem?_eq_getElem a] at b; exact Option.some.inj b
    rw [← e, List.getElem_cons_drop, List.take_append_drop]
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    rw [List.getElem_drop] at e
    have hj' : i + 1 + j < l.length := by rw [List.length_drop] at hj; omega
    exact c (i + 1 + j) (by omega) hj' (by rw [List.getElem?_eq_getElem hj', e])
omit [DecidableEq O] in
theorem last_one {l : List O} {x : O} {i j : Nat} (h : LastAt l x i) (g : LastAt l x j) : i = j := by
  obtain ⟨a, b, e, n, rfl⟩ := h
  obtain ⟨c, d, f, m, rfl⟩ := g
  rw [e] at f
  rcases Nat.lt_trichotomy a.length c.length with h | h | h
  · exfalso; rcases List.append_eq_append_iff.1 f with ⟨t, p, q⟩ | ⟨t, p, q⟩
    · cases t with
      | nil => simp at p; rw [p] at h; exact absurd h (Nat.lt_irrefl _)
      | cons z t => simp at q; exact n (by rw [q.2]; simp)
    · rw [p] at h; simp at h; omega
  · exact h
  · exfalso; rcases List.append_eq_append_iff.1 f with ⟨t, p, q⟩ | ⟨t, p, q⟩
    · rw [p] at h; simp at h; omega
    · cases t with
      | nil => simp at p; rw [p] at h; exact absurd h (Nat.lt_irrefl _)
      | cons z t => simp at q; exact m (by rw [q.2]; simp)
theorem guard_iff {d : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ l s, K l s ↔ Gives (k l) s y) :
    GuardAt W d s y K ↔ Gives ((op (W.dictGet d "Py_Repr") >>= fun l => match l with | some l => return l | none => make W.newList >>= fun l => op (W.dictSet d "Py_Repr" l) >>= fun _ => return l) >>= k) s y := by
  refine bb (ask_iff fun l s => ?_)
  cases l with
  | some l => exact (opt_some rfl).trans (pb (h _ _))
  | none => exact (opt_none rfl).trans (bb (md fun _ _ => bb (ask_iff fun _ _ => pb (h _ _))))
end

theorem dump_iff {O E S : Type} (W : World O E S) (v : Option O) (s : S) (y : Res E S Unit) : (∀ put : String → S → S, (∀ t s, put t s = (W.write W.stderr (u8 t) s).2) → ∀ fl : S → S, fl = W.flush W.stderr →
    (W.isFreed v s = true → y = (.ok (), fl (put ("<object at " ++ W.addr v s ++ " is freed>\n") s))) ∧
    (W.isFreed v s = false → ∀ n s1, (v = none → n = 0) → (∀ o, v = some o → n = W.refcnt o s) → s1 = fl (put "object repr     : " (put ("object type name: " ++ (W.className v s).getD "NULL" ++ "\n") (put ("object type     : " ++ W.typeAddr v s ++ "\n") (fl (put ("object refcount : " ++ toString n ++ "\n") (put ("object address  : " ++ W.addr v s ++ "\n") s)))))) →
      ∃ r, PrintAt W v W.stderr 0 (W.setExc none s1) r ∧ y = (.ok (), fl (put "\n" (W.setExc (W.exc s1) (fl r.2)))))) ↔ Gives (dump_ W v) s y := by
  have e1 (a : String) : s!"<object at {a} is freed>\n" = "<object at " ++ a ++ " is freed>\n" := by simp [toString]
  have e2 (a : String) : s!"object address  : {a}\n" = "object address  : " ++ a ++ "\n" := by simp [toString]
  have e3 (a : Int) : s!"object refcount : {a}\n" = "object refcount : " ++ toString a ++ "\n" := by simp [toString]
  have e4 (a : String) : s!"object type     : {a}\n" = "object type     : " ++ a ++ "\n" := by simp [toString]
  have e5 (a : String) : s!"object type name: {a}\n" = "object type name: " ++ a ++ "\n" := by simp [toString]
  refine Iff.trans (b := (W.isFreed v s = true → _) ∧ (W.isFreed v s = false → _)) ⟨fun h => h (fun t s => (W.write W.stderr (u8 t) s).2) (fun _ _ => rfl) _ rfl, fun h put hp fl hf => by
    have : put = fun t s => (W.write W.stderr (u8 t) s).2 := funext fun t => funext fun s => hp t s
    subst this hf; exact h⟩ ?_
  unfold dump_
  refine w1 (bf ?_ ?_)
  · rw [e1]; exact mb s1
  · rw [e2, e3, e4, e5]
    refine mb (mb (sb (mb (mb (mb (sb (wb (pb (sb ?_)))))))))
    refine Iff.trans ?_ (Iff.trans ev_attempt ev_gives)
    have n0 : ∀ n : Int, ((v = none → n = 0) ∧ ∀ o, v = some o → n = W.refcnt o s) ↔ n = (match v with | some o => W.refcnt o s | none => 0) := fun n => by cases v <;> simp
    constructor
    · intro h
      obtain ⟨r, a, b⟩ := h _ _ ((n0 _).2 rfl).1 ((n0 _).2 rfl).2 rfl
      exact ⟨r, print_iff.1 a, ev_gives.2 (sb (sb (mb (k := fun _ => step (W.flush W.stderr)) s1)) |>.1 b)⟩
    · rintro ⟨r, a, b⟩ n s1' h1 h2 rfl
      have := (n0 n).1 ⟨h1, h2⟩; subst this
      exact ⟨r, print_iff.2 a, (sb (sb (mb (k := fun _ => step (W.flush W.stderr)) s1))).2 (ev_gives.1 b)⟩

theorem const_iff {O E S : Type} (W : World O E S) (i : Nat) (s : S) (y : Res E S O) : ((∀ h : i < 10, y = (.ok (match (⟨i, h⟩ : Fin 10) with | 0 => W.none | 1 => W.false_ | 2 => W.true_ | 3 => W.ellipsis | 4 => W.notImpl | 5 => W.zero | 6 => W.one | 7 => W.emptyStr | 8 => W.emptyBytes | 9 => W.emptyTuple), s)) ∧
    (10 ≤ i → y = (.error (.new "SystemError" (W.file ++ ":3475: bad argument to internal function")), s))) ↔ Gives (getConstant_ W i) s y := by
  unfold getConstant_
  by_cases h : i < 10
  · refine Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, by omega⟩⟩ ?_
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact ok
  · rw [show (constants W)[i]? = none from List.getElem?_eq_none (show 10 ≤ i by omega)]
    refine Iff.trans ⟨fun g => g.2 (by omega), fun g => ⟨fun q => absurd q h, fun _ => g⟩⟩ ?_
    show _ ↔ Gives (fail "SystemError" s!"{W.file}:3475: bad argument to internal function") s y
    rw [show s!"{W.file}:3475: bad argument to internal function" = W.file ++ ":3475: bad argument to internal function" by simp [toString]]
    exact gives_fail

theorem law : Law fns where
  ascii W v s y := by
    refine ask_iff fun r s => w1 (ifd (d := ∀ c ∈ W.chars r s, c < 128) (by simp) ok ml |> Iff.trans (and_congr_right fun _ => ?_))
    rw [escapes]; exact imp_congr_left (by simp)
  bytes W v s y := by
    show _ ↔ Gives (bytes_ W v) s y
    unfold bytes_
    refine opt_iff ml fun x => w1 (bf ok (ask_iff fun f s => opt_n ask_last fun f => ask_iff fun r s => w1 (and_comm.trans (bf' ?_ ok))))
    rw [show s!"{W.fullName x s}.__bytes__() must return a bytes, not {W.fullName r s}" = W.fullName x s ++ ".__bytes__() must return a bytes, not " ++ W.fullName r s by simp [toString]]
    exact gives_fail
  functionStr := by
    intro O E S _ W x s y
    refine ask_iff fun q s => opt_iff ask_last fun q => ?_
    have plain (s : S) : (TextAt W q s y fun b s => Made (W.str (b ++ codes "()") s) fun r s => y = (.ok r, s)) ↔ Gives (op (W.strOf (some q)) >>= fun b => withS fun s => make (W.str (W.chars b s ++ codes "()"))) s y := ask_iff fun _ _ => w1 ml
    refine ask_iff fun m s => named.trans ?_
    cases m with
    | none => exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ (plain s)
    | some m =>
      show _ ↔ Gives (if m = W.none then _ else _) s y
      by_cases e : m = W.none
      · rw [if_pos e]; exact Iff.trans ⟨fun g => g.1 (.inr (by rw [e])), fun g => ⟨fun _ => g, fun _ a b => absurd ((Option.some.inj a).symm.trans e) b⟩⟩ (plain s)
      · rw [if_neg e]
        refine Iff.trans ⟨fun g => g.2 m rfl e, fun g => ⟨fun a => (a.elim nofun fun a => absurd (Option.some.inj a) e), fun _ a _ => (by cases a; exact g)⟩⟩ (ask_iff fun ne s => and_comm.trans (bf ?_ (plain s)))
        exact ask_iff fun _ _ => wb (pb (ask_iff fun _ _ => w1 ml))
  print _ _ _ _ _ _ := print_iff
  dump := dump_iff
  hashNot _ _ _ _ := hashNot_iff
  hash W v s y := by
    refine named.trans ?_
    show _ ↔ Gives (hash_ W v) s y
    unfold hash_; dsimp only
    refine w1 ?_
    cases W.hashSlot v s with
    | some f => exact (opt_some rfl).trans ask_last
    | none =>
      refine (opt_none rfl).trans (and_comm.trans (bf' (ask_iff fun _ s => w1 ?_) hashNot_iff))
      cases W.hashSlot v s with
      | some f => exact (opt_some rfl).trans ask_last
      | none => exact (opt_none rfl).trans hashNot_iff
  not W v s y := ask_iff fun b s => by cases b <;> simp <;> exact ok
  callable W v s := by cases v <;> simp [fns, callable_]
  isAbstract _ v _ _ := by
    show _ ↔ Gives (isAbstract_ _ v) _ _
    unfold isAbstract_
    exact opt_iff ok fun x => ask_iff fun a s => opt_iff ok fun _ => ask_last
  selfIter _ _ _ _ := ok
  nextNot W v s y := by
    refine w1 ?_; rw [show s!"'{cut 200 (W.tpName v s)}' object is not iterable" = "'" ++ cut 200 (W.tpName v s) ++ "' object is not iterable" by simp [toString]]; exact gives_fail
  dirLocals := by
    intro O E S W s y
    refine named2.trans (w1 ?_); dsimp only
    have key (l : O) (s : S) : (Ask (W.keys l s) y fun n s => (W.isList n s = true → ListedAt W n s y) ∧ (W.isList n s = false → y = (.error (.new "TypeError" ("dir(): expected keys() of locals to be a list, not '" ++ cut 200 (W.tpName n s) ++ "'")), s))) ↔
        Gives (op (W.keys l) >>= fun n => withS fun s => if W.isList n s = false then fail "TypeError" s!"dir(): expected keys() of locals to be a list, not '{cut 200 (W.tpName n s)}'" else (op (W.sort n) >>= fun _ => return n)) s y := by
      refine ask_iff fun n s => w1 (and_comm.trans (bf' ?_ (ask_iff fun _ _ => ok)))
      rw [show s!"dir(): expected keys() of locals to be a list, not '{cut 200 (W.tpName n s)}'" = "dir(): expected keys() of locals to be a list, not '" ++ cut 200 (W.tpName n s) ++ "'" by simp [toString]]; exact gives_fail
    rw [ite_bind]
    exact bf (ask_iff key) (bb (ask_iff fun g s => by
      cases g with
      | none => exact (opt_none rfl).trans (ask_iff key)
      | some g => exact (opt_some rfl).trans (pb (key _ _))))
  dirObject W v s y := ask_iff fun f s => opt_iff gives_fail fun f => ask_iff fun r s => ask_iff fun l s => ask_iff fun _ _ => ok
  dir _ _ _ := ⟨Iff.rfl, fun _ => Iff.rfl⟩
  noneRepr _ _ _ _ := ml
  noneNew _ _ _ _ _ := new_iff
  noneBool _ _ _ _ := ok
  noneHash _ _ _ _ := ok
  niRepr _ _ _ _ := ml
  niReduce _ _ _ _ := ml
  niNew _ _ _ _ _ := new_iff
  niBool _ _ _ _ := gives_fail
  enter W x s y := w1 (opt_iff ok fun d => guard_iff fun l s => w1 (ifd (d := x ∈ W.items l s) find_mem ok (ask_iff fun _ _ => ok)))
  leave W x s y := by
    refine named.trans (eqn.trans (w1 (sb (w1 (opt_iff s1 fun d => try_iff (fun _ _ => s1) fun l t => ?_)))))
    cases l with
    | none => exact (opt_none rfl).trans s1
    | some l =>
      refine (opt_some rfl).trans (w1 ?_)
      by_cases h : W.isList l t = false
      · rw [if_pos h]; exact Iff.trans ⟨fun g => g.1 (.inl h), fun g => ⟨fun _ => g, fun q => by rw [h] at q; cases q⟩⟩ s1
      · rw [if_neg h]; have h : W.isList l t = true := (Bool.not_eq_false _).mp h
        cases f : findDown (W.items l t) x (W.items l t).length with
        | none =>
          have n : x ∉ W.items l t := fun m => by have := find_mem.2 m; rw [f] at this; cases this
          exact Iff.trans ⟨fun g => g.1 (.inr n), fun g => ⟨fun _ => g, fun _ i ⟨a, b, e, _⟩ => absurd (by rw [e]; simp) n⟩⟩ s1
        | some i =>
          have m : x ∈ W.items l t := find_mem.1 (by rw [f]; rfl)
          refine Iff.trans ⟨fun g => g.2 h i (find_last f), fun g => ⟨fun q => (q.elim (fun q => by rw [h] at q; cases q) fun q => absurd m q), fun _ j q => by rw [last_one q (find_last f)]; exact g⟩⟩ ?_
          refine Iff.trans ?_ (try_iff (Kx := fun _ t => y = (.ok (), W.setExc (W.exc s) t)) (K := fun _ t => y = (.ok (), W.setExc (W.exc s) t)) (fun _ _ => s1) fun _ _ => s1)
          rcases W.delAt l i t with ⟨_ | _, _⟩ <;> exact Iff.rfl
  is _ _ _ := decide_eq_true_iff
  isNone _ _ := decide_eq_true_iff
  isTrue _ _ := decide_eq_true_iff
  isFalse _ _ := decide_eq_true_iff
  getConstant := const_iff
  getBorrowed := const_iff
  callFinalizer W x s y := by
    show _ ↔ Gives (callFinalizer_ W x) s y
    unfold callFinalizer_
    refine w1 ?_
    cases W.finalize x s with
    | none => exact (opt_none rfl).trans ok
    | some f =>
      refine (opt_some rfl).trans ?_
      cases g : W.isGc x s with
      | false => simp; exact sb ok
      | true =>
        cases h : W.finalized x s with
        | true => simp; exact ok
        | false => simp; exact sb s1
  fromDealloc := by
    intro O E S W x s y
    show _ ↔ Gives (fromDealloc_ W x) s y
    unfold fromDealloc_
    have fine (t : S) : ∃ u, Gives (callFinalizer_ W x) t (.ok (), u) := by
      unfold callFinalizer_
      cases a : W.finalize x t with
      | none => exact ⟨t, w1 Iff.rfl |>.1 (by rw [a]; exact ok.1 rfl)⟩
      | some f =>
        refine ⟨if W.isGc x t = true ∧ W.finalized x t = true then t else if W.isGc x t = true then W.setFinalized x (f t) else f t, w1 Iff.rfl |>.1 ?_⟩
        rw [a]; show Gives (if _ then _ else _) _ _
        split
        · exact ok.1 rfl
        · refine (sb (A := _) Iff.rfl).1 ?_; split
          · exact s1.1 rfl
          · exact ok.1 rfl
    refine w1 (Iff.trans (and_congr_right fun _ => imp_congr_left Decidable.not_not.symm) (if_iff gives_fail (sb ?_)))
    obtain ⟨u, hu⟩ := fine (W.resurrectStart x s)
    refine Iff.trans ⟨fun g => g u hu, fun g t ht => by have := gives_one hu ht; cases this; exact g⟩ (Iff.trans ?_ gives_bind.symm)
    refine Iff.trans ?_ (Iff.symm (⟨fun ⟨r, a, b⟩ => by cases gives_one hu a; exact b, fun g => ⟨_, hu, g⟩⟩ : Behind (Gives (callFinalizer_ W x) (W.resurrectStart x s)) y (fun _ s => Gives (make (W.resurrectEnd x)) s y) ↔ Gives (make (W.resurrectEnd x)) u y))
    exact Iff.trans ⟨fun h a t e => (by rw [e] at h; exact h), fun h => h _ _ rfl⟩ ml
  setImmortal W x s y := by
    show _ ↔ Gives (setImmortal_ W x) s y
    unfold setImmortal_
    refine w1 ?_
    by_cases a : W.refcnt x s ≠ 1 ∨ W.isStr x s = true
    · rw [if_pos a]
      exact Iff.trans ⟨fun g => g.1 a, fun g => ⟨fun _ => g, fun p q => (a.elim (absurd p) fun a => by rw [q] at a; cases a)⟩⟩ ok
    · rw [if_neg a]
      have p : W.refcnt x s = 1 := Decidable.byContradiction fun q => a (.inl q)
      have q : W.isStr x s = false := (Bool.not_eq_true _).mp fun q => a (.inr q)
      refine Iff.trans ⟨fun g => g.2 p q (if W.tracked x s = true then W.untrack x s else s) (fun e => if_pos e) (fun e => if_neg (by rw [e]; decide)), fun g => ⟨fun b => absurd b a, fun _ _ s1 h1 h2 => ?_⟩⟩ (sb (sb ?_))
      · have : s1 = if W.tracked x s = true then W.untrack x s else s := by
          cases h : W.tracked x s
          · exact h2 h
          · exact h1 h
        subst this; exact g
      · generalize (if W.tracked x s = true then W.untrack x s else s) = s1
        cases h : immortal (W.refcnt x s1)
        · simp; exact ok
        · simp; exact ok

end PyLean.CoreLibs.Osv
