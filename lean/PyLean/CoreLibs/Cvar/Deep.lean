import PyLean.CoreLibs.Cvar.Proofs
import PyLean.CoreLibs.Hamt.ObjLaws

/-!
What the functions of Python/context.c mean for a program: the cache of a variable gives what a lookup in the mapping gives, a value that is set is found again, in this context and no other,
a token puts the old value back once, a copy is independent, and a context that is left gives its place back.
-/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {O E S α β γ : Type}

/-! ### Words for the statements -/
/-- `==` of two variables is identity: their type has no `__eq__` of its own. -/
def same [DecidableEq O] (a b : O) : Bool := decide (a = b)
/-- The objects of one kind are the same before and behind, and each but x has the same fields. -/
def Fix (is : O → S → Bool) (get : O → S → α) (x : Option O) (s s' : S) : Prop := ∀ o, is o s' = is o s ∧ (is o s = true → some o ≠ x → get o s' = get o s)
/-- o is a new object of the kind, with the fields a, and nothing else is changed. -/
def Adds (is : O → S → Bool) (get : O → S → α) (o : O) (a : α) (s s' : S) : Prop :=
  is o s = false ∧ is o s' = true ∧ get o s' = a ∧ ∀ o', o' ≠ o → is o' s' = is o' s ∧ (is o' s = true → get o' s' = get o' s)
/-- A step that leaves the hamts, the contexts but xc, the variables but xv, the tokens but xt and the thread as they are -/
structure Kp (W : World O E S) (xc xv xt : Option O) (s s' : S) : Prop where
  hamt : Keeps W.H s s'
  ctx : Fix W.isCtx W.ctx xc s s'
  var : Fix W.isVar W.var xv s s'
  tok : Fix W.isTok W.tok xt s s'
  ts : W.ts s' = W.ts s
section
variable [DecidableEq O]
/-- What the mapping of the context c has for v: a lookup without any cache -/
def mapOf (W : World O E S) (c : O) (s : S) (v : O) : Option O := (W.ctx c s).vars.bind fun m => valueOf same v (items W.H m s)
/-- The same for the context of the thread -/
def now (W : World O E S) (s : S) (v : O) : Option O := (W.ts s).context.bind fun c => mapOf W c s v
/-- The cache of v counts: it has a value, of this thread and of this number of switches. -/
def Valid (W : World O E S) (v : O) (s : S) : Prop := (W.var v s).cached ≠ none ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver
/-- What holds between two calls. -/
structure Inv (W : World O E S) (h : O → H32) (K : O → Prop) (s : S) : Prop where
  cur : ∀ c, (W.ts s).context = some c → W.isCtx c s = true
  maps : ∀ c, W.isCtx c s = true → ∃ m, (W.ctx c s).vars = some m ∧ Wf W.H h same K m s
  prev : ∀ c p, W.isCtx c s = true → (W.ctx c s).prev = some p → W.isCtx p s = true
  keys : ∀ v, W.isVar v s = true → K v
  cache : ∀ v y, W.isVar v s = true → Valid W v s → (W.var v s).cached = some y → now W s v = some y
  past : ∀ v, W.isVar v s = true → (W.var v s).cached ≠ none → (W.var v s).tsid = (W.ts s).id → (W.var v s).tsver ≤ (W.ts s).ver
/-- What is there stays there, with the same fields. -/
def Stay (is : O → S → Bool) (get : O → S → α) (s s' : S) : Prop := ∀ o, is o s = true → is o s' = true ∧ get o s' = get o s
/-- The variables stay with their name, their default and their hash; a cache can be another one. -/
def VarStay (W : World O E S) (s s' : S) : Prop := ∀ v, W.isVar v s = true → W.isVar v s' = true ∧ (W.var v s').name = (W.var v s).name ∧ (W.var v s').dflt = (W.var v s).dflt ∧ (W.var v s').hash = (W.var v s).hash
/-- What a piece of a program may do that sets no variable, resets none, and enters and leaves no context: it can read variables, which writes their caches, and make new objects. The contexts and the tokens stay as they are, and Inv holds behind it when it did before. -/
structure Mild (W : World O E S) (h : O → H32) (K : O → Prop) (s s' : S) : Prop where
  inv : Inv W h K s → Inv W h K s'
  hamt : Keeps W.H s s'
  ctx : Stay W.isCtx W.ctx s s'
  var : VarStay W s s'
  tok : Stay W.isTok W.tok s s'
  ts : W.ts s' = W.ts s
/-- The outside does what the names of its fields say: a step that writes a field writes this one, a new object was not there before, and hash() and `==` of variables change nothing. A watcher, the report of
an exception, a repr(), the hash of the name of a new variable, the making of an exception and an object that is given back, with its finalizer, can read variables but set none (Mild). Nothing is asked of hash() and `==` of other objects. h is the folded hash of a variable and K holds for the variables. -/
structure Sane (W : World O E S) (h : O → H32) (K : O → Prop) : Prop where
  frozen : Frozen W.H
  good : Good W.H h same K
  hash : ∀ k s, K k → Kp W none none none s (W.H.hash k s).2
  eq : ∀ a b s, K a → K b → Kp W none none none s (W.H.eq a b s).2
  /-- hash() of a variable and `==` of two do not raise. -/
  hashOk : ∀ k s, K k → ∃ i, (W.H.hash k s).1 = .ok i
  eqOk : ∀ a b s, K a → K b → ∃ r, (W.H.eq a b s).1 = .ok r
  newTree : ∀ t c s, Kp W none none none s (W.H.newTree t c s).2
  putCtx : ∀ c x s, W.isCtx c s = true → Kp W (some c) none none s (W.putCtx c x s) ∧ W.ctx c (W.putCtx c x s) = x
  /-- The hash of a variable is never written again. -/
  putVar : ∀ v x s, W.isVar v s = true → x.hash = (W.var v s).hash → Kp W none (some v) none s (W.putVar v x s) ∧ W.var v (W.putVar v x s) = x
  putTok : ∀ t x s, W.isTok t s = true → Kp W none none (some t) s (W.putTok t x s) ∧ W.tok t (W.putTok t x s) = x
  newCtx : ∀ x s, Adds W.isCtx W.ctx (W.newCtx x s).1 x s (W.newCtx x s).2 ∧ Keeps W.H s (W.newCtx x s).2 ∧ Fix W.isVar W.var none s (W.newCtx x s).2 ∧ Fix W.isTok W.tok none s (W.newCtx x s).2 ∧ W.ts (W.newCtx x s).2 = W.ts s
  newTok : ∀ x s, Adds W.isTok W.tok (W.newTok x s).1 x s (W.newTok x s).2 ∧ Keeps W.H s (W.newTok x s).2 ∧ Fix W.isCtx W.ctx none s (W.newTok x s).2 ∧ Fix W.isVar W.var none s (W.newTok x s).2 ∧ W.ts (W.newTok x s).2 = W.ts s
  putTs : ∀ x s, Keeps W.H s (W.putTs x s) ∧ Fix W.isCtx W.ctx none s (W.putTs x s) ∧ Fix W.isVar W.var none s (W.putTs x s) ∧ Fix W.isTok W.tok none s (W.putTs x s) ∧ W.ts (W.putTs x s) = x
  drop : ∀ o s, Mild W h K s (W.drop o s)
  repr : ∀ o s, Mild W h K s (W.repr o s).2
  err : ∀ c o s, Mild W h K s (W.H.setObject c o s).2
  hashName : ∀ n s, W.isStr n s = true → Mild W h K s (W.H.hash n s).2
  /-- A new variable: its address, then the object with its fields; its hash is the one that contextvar_generate_hash() made. -/
  memVar : ∀ s, Kp W none none none s (W.memVar s).2 ∧ ∀ n, W.isStr n (W.memVar s).2 = W.isStr n s
  newVar : ∀ n x s, Adds W.isVar W.var (W.newVar n x s).1 x s (W.newVar n x s).2 ∧ K (W.newVar n x s).1 ∧ Keeps W.H s (W.newVar n x s).2 ∧ Fix W.isCtx W.ctx none s (W.newVar n x s).2 ∧ Fix W.isTok W.tok none s (W.newVar n x s).2 ∧ W.ts (W.newVar n x s).2 = W.ts s
  callback : ∀ cb n x s, Mild W h K s (W.callback cb n x s).2
  unraisable : ∀ e m x s, Mild W h K s (W.unraisable e m x s)
/-- What a program can see of the other objects is the same: of each context whether it is entered, its previous one, and, but for xc, each value; of each variable the name, the default and the hash;
each token but xt; and the thread and the number of its switches. New objects can be there. -/
structure Else (W : World O E S) (xc xt : Option O) (s s' : S) : Prop where
  ctx : ∀ c, W.isCtx c s = true → W.isCtx c s' = true ∧ (W.ctx c s').prev = (W.ctx c s).prev ∧ (W.ctx c s').entered = (W.ctx c s).entered ∧ (some c ≠ xc → ∀ v, mapOf W c s' v = mapOf W c s v)
  var : ∀ v, W.isVar v s = true → W.isVar v s' = true ∧ (W.var v s').name = (W.var v s).name ∧ (W.var v s').dflt = (W.var v s).dflt ∧ (W.var v s').hash = (W.var v s).hash
  tok : ∀ t, W.isTok t s = true → W.isTok t s' = true ∧ (some t ≠ xt → W.tok t s' = W.tok t s)
  thread : (W.ts s').id = (W.ts s).id ∧ (W.ts s').ver = (W.ts s).ver
end

/-! ### Small lemmas -/
theorem does_ok {p : L E S α} {k : α → L E S β} {s a s1} {Q : Res E S β → Prop} (h : Gives p s (.ok a, s1)) (g : Does (k a) s1 Q) : Does (p >>= k) s Q := does_bind (P := fun y => y = (.ok a, s1)) ⟨_, h, rfl⟩ fun y e => by rw [e]; exact g
theorem does_step {f : S → S} {k : Unit → L E S β} {s} {Q : Res E S β → Prop} (g : Does (k ()) (f s) Q) : Does (step f >>= k) s Q := does_ok ⟨0, rfl⟩ g
theorem does_make {f : S → α × S} {k : α → L E S β} {s} {Q : Res E S β → Prop} (g : Does (k (f s).1) (f s).2 Q) : Does (make f >>= k) s Q := does_ok ⟨0, rfl⟩ g
theorem does_pure {a : α} {s : S} {Q : Res E S α → Prop} (q : Q (.ok a, s)) : Does (pure a) s Q := ⟨_, gives_pure.1 rfl, q⟩
theorem does_pureb {a : α} {k : α → L E S β} {s} {Q : Res E S β → Prop} (g : Does (k a) s Q) : Does (pure a >>= k) s Q := does_ok (gives_pure.1 rfl) g
theorem does_withS {f : S → L E S α} {k : α → L E S β} {s} {Q : Res E S β → Prop} (g : Does (f s >>= k) s Q) : Does (withS f >>= k) s Q := by obtain ⟨y, a, b⟩ := g; exact ⟨y, withS_bind.2 a, b⟩
theorem does_assoc {p : L E S α} {f : α → L E S β} {k : β → L E S γ} {s} {Q : Res E S γ → Prop} (g : Does (p >>= fun a => f a >>= k) s Q) : Does ((p >>= f) >>= k) s Q := by obtain ⟨y, a, b⟩ := g; exact ⟨y, bind_bind.2 a, b⟩
theorem does_check {b : O → S → Bool} {o msg} {k : Unit → L E S β} {s} {Q : Res E S β → Prop} (h : b o s = true) (g : Does (k ()) s Q) : Does (tcheck b o msg >>= k) s Q := does_ok (a := ()) (s1 := s) ⟨0, by show (if b o s = true then _ else _ : L E S Unit).run 0 s = _; rw [ite_eq_left h]; rfl⟩ g
theorem Fix.refl {is : O → S → Bool} {get : O → S → α} {x s} : Fix is get x s s := fun _ => ⟨rfl, fun _ _ => rfl⟩
theorem Fix.trans {is : O → S → Bool} {get : O → S → α} {x s s' s''} (a : Fix is get x s s') (b : Fix is get x s' s'') : Fix is get x s s'' := fun o =>
  ⟨(b o).1.trans (a o).1, fun i n => ((b o).2 ((a o).1.trans i) n).trans ((a o).2 i n)⟩
theorem Fix.weak {is : O → S → Bool} {get : O → S → α} {x s s'} (a : Fix is get none s s') : Fix is get x s s' := fun o => ⟨(a o).1, fun i _ => (a o).2 i nofun⟩
theorem Keeps.refl {W : Hamt.World O E S} {s} : Keeps W s s := fun _ i => ⟨i, rfl⟩
variable {W : World O E S}
theorem Kp.refl {c v t s} : Kp W c v t s s := ⟨Keeps.refl, .refl, .refl, .refl, rfl⟩
theorem Kp.trans {c v t s s' s''} (a : Kp W c v t s s') (b : Kp W c v t s' s'') : Kp W c v t s s'' := ⟨Hamt.Keeps.trans a.hamt b.hamt, a.ctx.trans b.ctx, a.var.trans b.var, a.tok.trans b.tok, b.ts.trans a.ts⟩
theorem Kp.weak {c v t s s'} (a : Kp W none none none s s') : Kp W c v t s s' := ⟨a.hamt, a.ctx.weak, a.var.weak, a.tok.weak, a.ts⟩
variable [DecidableEq O] {h : O → H32} {K : O → Prop}
theorem like_same {a b : O} : Like same a b ↔ a = b := by unfold Like same; simp
theorem Else.refl {c t s} : Else W c t s s := ⟨fun _ i => ⟨i, rfl, rfl, fun _ _ => rfl⟩, fun _ i => ⟨i, rfl, rfl, rfl⟩, fun _ i => ⟨i, fun _ => rfl⟩, rfl, rfl⟩
theorem Else.trans {c t s s' s''} (a : Else W c t s s') (b : Else W c t s' s'') : Else W c t s s'' where
  ctx o i := by obtain ⟨i1, a1, a2, a3⟩ := a.ctx o i; obtain ⟨i2, b1, b2, b3⟩ := b.ctx o i1; exact ⟨i2, b1.trans a1, b2.trans a2, fun n v => (b3 n v).trans (a3 n v)⟩
  var o i := by obtain ⟨i1, a1, a2, a3⟩ := a.var o i; obtain ⟨i2, b1, b2, b3⟩ := b.var o i1; exact ⟨i2, b1.trans a1, b2.trans a2, b3.trans a3⟩
  tok o i := by obtain ⟨i1, a1⟩ := a.tok o i; obtain ⟨i2, b1⟩ := b.tok o i1; exact ⟨i2, fun n => (b1 n).trans (a1 n)⟩
  thread := ⟨b.thread.1.trans a.thread.1, b.thread.2.trans a.thread.2⟩
theorem Else.weak {c t s s'} (a : Else W none none s s') : Else W c t s s' := ⟨fun o i => by obtain ⟨i1, a1, a2, a3⟩ := a.ctx o i; exact ⟨i1, a1, a2, fun _ => a3 nofun⟩, a.var, fun o i => ⟨(a.tok o i).1, fun _ => (a.tok o i).2 nofun⟩, a.thread⟩

/-- The value of a mapping that is still there -/
theorem map_keeps {c s s'} (m0 : ∃ m, (W.ctx c s).vars = some m ∧ Wf W.H h same K m s) (k : Keeps W.H s s') (e : (W.ctx c s').vars = (W.ctx c s).vars) : mapOf W c s' = mapOf W c s := by
  obtain ⟨m, a, b⟩ := m0
  funext v; unfold mapOf; rw [e, a]; show valueOf _ _ _ = valueOf _ _ _; rw [(wf_keeps b k).2]
/-- A step behind which the invariant holds again: the mappings and the previous contexts are the ones of before, and each cache that counts has the value of the mapping. -/
theorem move (i : Inv W h K s) {s'} (kh : Keeps W.H s s') (kc : ∀ c, W.isCtx c s' = W.isCtx c s) (kv : ∀ v, W.isVar v s' = W.isVar v s)
    (km : ∀ c, W.isCtx c s = true → (W.ctx c s').vars = (W.ctx c s).vars ∧ ∀ p, (W.ctx c s').prev = some p → W.isCtx p s = true) (ct : ∀ c, (W.ts s').context = some c → W.isCtx c s = true)
    (vc : ∀ v, W.isVar v s = true → (Valid W v s' → ∀ y, (W.var v s').cached = some y → ((W.ts s').context.bind fun c => mapOf W c s v) = some y) ∧ ((W.var v s').cached ≠ none → (W.var v s').tsid = (W.ts s').id → (W.var v s').tsver ≤ (W.ts s').ver)) :
    Inv W h K s' ∧ ∀ c, W.isCtx c s = true → mapOf W c s' = mapOf W c s := by
  have mo : ∀ c, W.isCtx c s = true → mapOf W c s' = mapOf W c s := fun c j => map_keeps (i.maps c j) kh (km c j).1
  refine ⟨⟨fun c e => (kc c).trans (ct c e), fun c j => ?_, fun c p j e => (kc p).trans ((km c (by rw [← kc]; exact j)).2 p e), fun v j => i.keys v (by rw [← kv]; exact j), fun v y j a e => ?_, fun v j => (vc v (by rw [← kv]; exact j)).2⟩, mo⟩
  · rw [kc] at j; obtain ⟨m, a, b⟩ := i.maps c j; exact ⟨m, (km c j).1.trans a, (wf_keeps b kh).1⟩
  · rw [kv] at j; have := (vc v j).1 a y e
    unfold now; cases z : (W.ts s').context with
    | none => rw [z] at this; exact this
    | some c => rw [z] at this; show mapOf W c s' v = _; rw [mo c (ct c z)]; exact this
omit [DecidableEq O] in
theorem valid_iff {v s s'} (a : W.var v s' = W.var v s) (b : W.ts s' = W.ts s) : Valid W v s' ↔ Valid W v s := by unfold Valid; rw [a, b]
/-- A step that changes nothing but a token or the cache of a variable, which is right behind it -/
theorem keepx (i : Inv W h K s) {s' xv xt} (k : Kp W none xv xt s s')
    (vx : ∀ v, some v = xv → W.isVar v s = true → ((W.var v s').name = (W.var v s).name ∧ (W.var v s').dflt = (W.var v s).dflt ∧ (W.var v s').hash = (W.var v s).hash) ∧
      (Valid W v s' → ∀ y, (W.var v s').cached = some y → now W s v = some y) ∧ ((W.var v s').cached ≠ none → (W.var v s').tsid = (W.ts s).id → (W.var v s').tsver ≤ (W.ts s).ver)) :
    Inv W h K s' ∧ Else W none xt s s' ∧ now W s' = now W s := by
  obtain ⟨a, b⟩ := move i k.hamt (fun c => (k.ctx c).1) (fun v => (k.var v).1) (fun c j => by rw [(k.ctx c).2 j nofun]; exact ⟨rfl, fun p e => i.prev c p j e⟩) (fun c e => i.cur c (by rw [← k.ts]; exact e)) fun v j => by
    rw [k.ts]
    by_cases x : some v = xv
    · exact (vx v x j).2
    · have e := (k.var v).2 j x
      rw [valid_iff e k.ts, e]; exact ⟨fun a y => i.cache v y j a, i.past v j⟩
  refine ⟨a, ⟨fun c j => ?_, fun v j => ?_, fun t j => ⟨(k.tok t).1.trans j, (k.tok t).2 j⟩, by rw [k.ts], by rw [k.ts]⟩, ?_⟩
  · rw [(k.ctx c).2 j nofun]; exact ⟨(k.ctx c).1.trans j, rfl, rfl, fun _ v => by rw [b c j]⟩
  · refine ⟨(k.var v).1.trans j, ?_⟩
    by_cases x : some v = xv
    · exact (vx v x j).1
    · rw [(k.var v).2 j x]; exact ⟨rfl, rfl, rfl⟩
  · funext v; unfold now; rw [k.ts]; cases z : (W.ts s).context with
    | none => rfl
    | some c => show mapOf W c s' v = mapOf W c s v; rw [b c (i.cur c z)]
theorem keep (i : Inv W h K s) {s'} (k : Kp W none none none s s') : Inv W h K s' ∧ Else W none none s s' ∧ now W s' = now W s := keepx i k nofun
theorem Kp.mild {s s'} (k : Kp W none none none s s') : Mild W h K s s' := ⟨fun i => (keep i k).1, k.hamt, fun o j => ⟨(k.ctx o).1.trans j, (k.ctx o).2 j nofun⟩, fun o j => ⟨(k.var o).1.trans j, by rw [(k.var o).2 j nofun]; exact ⟨rfl, rfl, rfl⟩⟩, fun o j => ⟨(k.tok o).1.trans j, (k.tok o).2 j nofun⟩, k.ts⟩
omit [DecidableEq O] in
theorem Stay.trans {is : O → S → Bool} {get : O → S → α} {s s' s''} (a : Stay is get s s') (b : Stay is get s' s'') : Stay is get s s'' := fun o j => ⟨(b o (a o j).1).1, (b o (a o j).1).2.trans (a o j).2⟩
omit [DecidableEq O] in
theorem VarStay.trans {s s' s''} (a : VarStay W s s') (b : VarStay W s' s'') : VarStay W s s'' := fun o j => by obtain ⟨j1, a1, a2, a3⟩ := a o j; obtain ⟨j2, b1, b2, b3⟩ := b o j1; exact ⟨j2, b1.trans a1, b2.trans a2, b3.trans a3⟩
theorem Mild.trans {s s' s''} (a : Mild W h K s s') (b : Mild W h K s' s'') : Mild W h K s s'' := ⟨fun i => b.inv (a.inv i), Hamt.Keeps.trans a.hamt b.hamt, a.ctx.trans b.ctx, a.var.trans b.var, a.tok.trans b.tok, b.ts.trans a.ts⟩
/-- Behind such a piece of a program each variable has the value of before. -/
theorem soft (i : Inv W h K s) {s'} (m : Mild W h K s s') : Inv W h K s' ∧ Else W none none s s' ∧ now W s' = now W s := by
  have mo : ∀ c, W.isCtx c s = true → mapOf W c s' = mapOf W c s := fun c j => map_keeps (i.maps c j) m.hamt (by rw [(m.ctx c j).2])
  refine ⟨m.inv i, ⟨fun c j => ⟨(m.ctx c j).1, by rw [(m.ctx c j).2], by rw [(m.ctx c j).2], fun _ v => by rw [mo c j]⟩, m.var, fun t j => ⟨(m.tok t j).1, fun _ => (m.tok t j).2⟩, by rw [m.ts], by rw [m.ts]⟩, ?_⟩
  funext v; unfold now; rw [m.ts]; cases z : (W.ts s).context with
  | none => rfl
  | some c => show mapOf W c s' v = mapOf W c s v; rw [mo c (i.cur c z)]
theorem asks_kp (a : Sane W h K) {H A s s'} (hh : ∀ k, H k → K k) (ha : ∀ x y, A x y → K x ∧ K y) (x : Asks W.H.toKeys H A s s') : Kp W none none none s s' := by
  induction x with
  | refl => exact .refl
  | hash _ m e ih => rename_i s1 k _ _ _; have := a.hash k s1 (hh _ m); rw [e] at this; exact ih.trans this
  | eq _ m e ih => rename_i s1 b c _ _ _; have := a.eq b c s1 (ha _ _ m).1 (ha _ _ m).2; rw [e] at this; exact ih.trans this
theorem no_fails (a : Sane W h K) {H A s} {y : Res E S β} (hh : ∀ k, H k → K k) (ha : ∀ x y, A x y → K x ∧ K y) (f : Fails W.H H A s y) : False := by
  obtain ⟨e, s0, s', _, _, c⟩ := f
  rcases c with ⟨k, hk, c⟩ | ⟨x, z, hk, c⟩
  · obtain ⟨i, g⟩ := a.hashOk k s0 (hh k hk); rw [c] at g; cases g
  · obtain ⟨i, g⟩ := a.eqOk x z s0 (ha _ _ hk).1 (ha _ _ hk).2; rw [c] at g; cases g
theorem find_ok (a : Sane W h K) {m v s} (w : Wf W.H h same K m s) (kv : K v) : ∃ s', Gives (find_ W.H m v) s (.ok (valueOf same v (items W.H m s)), s') ∧ Kp W none none none s s' := by
  obtain ⟨y, g, f⟩ := find_does a.good a.frozen w kv
  by_cases e : items W.H m s = []
  · rw [f.1 e] at g; exact ⟨s, by rw [e]; exact g, .refl⟩
  · rcases f.2 e with x | ⟨r, s', rfl, x, _⟩
    · exact (no_fails a (fun k e => by rw [e]; exact kv) (fun x z ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact kv, by rw [← e2]; exact w.keys p m⟩) x).elim
    · have := find_value a.good w kv f; subst this; exact ⟨s', g, asks_kp a (fun k e => by rw [e]; exact kv) (fun x z ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact kv, by rw [← e2]; exact w.keys p m⟩) x⟩
theorem assoc_ok (a : Sane W h K) {m v x s} (w : Wf W.H h same K m s) (kv : K v) : ∃ m' s', Gives (assoc_ W.H m v x) s (.ok m', s') ∧ Kp W none none none s s' ∧ Wf W.H h same K m' s' ∧
    ∀ u, K u → valueOf same u (items W.H m' s') = if u = v then some x else valueOf same u (items W.H m s) := by
  obtain ⟨y, g, f⟩ := assoc_does (v := x) a.good a.frozen w kv
  rcases id f with z | ⟨m', s1, s', rfl, z, _, wf, r⟩
  · exact (no_fails a (fun k e => by
      rcases e with e | ⟨p, m, e⟩
      · rw [e]; exact kv
      · rw [← e]; exact w.keys p m) (fun x z ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact kv, by rw [← e2]; exact w.keys p m⟩) z).elim
  · refine ⟨m', s', g, (asks_kp a (fun k e => by
      rcases e with e | ⟨p, m, e⟩
      · rw [e]; exact kv
      · rw [← e]; exact w.keys p m) (fun x z ⟨e, p, m, e2⟩ => ⟨by rw [e]; exact kv, by rw [← e2]; exact w.keys p m⟩) z).trans ?_, wf, fun u ku => ?_⟩
    · have nt : (∃ t c, (m', s') = W.H.newTree t c s1) → Kp W none none none s1 s' := fun ⟨t, c, e⟩ => by have := a.newTree t c s1; rw [← e] at this; exact this
      rcases r with ⟨_, rfl, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact .refl
      · exact nt e
      · exact nt e
    · have := (assoc_value a.good a.frozen w kv f).2.1 u ku
      rw [this]; by_cases e : u = v
      · rw [ite_eq_left (like_same.2 e.symm), ite_eq_left e]
      · rw [ite_eq_right (fun z => e (like_same.1 z).symm), ite_eq_right e]
theorem without_ok (a : Sane W h K) {m v s} (w : Wf W.H h same K m s) (kv : K v) : ∃ m' s', Gives (without_ W.H m v) s (.ok m', s') ∧ Kp W none none none s s' ∧ Wf W.H h same K m' s' ∧
    (∀ u, K u → valueOf same u (items W.H m' s') = if u = v then none else valueOf same u (items W.H m s)) ∧ (valueOf same v (items W.H m s) ≠ none → m ≠ m') := by
  obtain ⟨y, g, f⟩ := without_does a.good a.frozen w kv
  rcases id f with z | ⟨m', s1, s', rfl, z, _, wf, r⟩
  · exact (no_fails a (fun k e => by rw [e]; exact kv) (fun x z e => by
      rcases e with ⟨e, p, m, e2⟩ | ⟨e, p, m, e2⟩ <;> rw [e, ← e2]
      · exact ⟨kv, w.keys p m⟩
      · exact ⟨w.keys p m, kv⟩) z).elim
  · have val := without_value a.good a.frozen w kv f
    refine ⟨m', s', g, (asks_kp a (fun k e => by rw [e]; exact kv) (fun x z e => by
      rcases e with ⟨e, p, m, e2⟩ | ⟨e, p, m, e2⟩ <;> rw [e, ← e2]
      · exact ⟨kv, w.keys p m⟩
      · exact ⟨w.keys p m, kv⟩) z).trans ?_, wf, fun u ku => ?_, fun n e => ?_⟩
    · rcases r with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨⟨t, c, e⟩, _⟩
      · exact .refl
      · exact .refl
      · have := a.newTree t c s1; rw [← e] at this; exact this
    · rw [val.2.1 u ku]; by_cases e : u = v
      · rw [ite_eq_left (like_same.2 e.symm), ite_eq_left e]
      · rw [ite_eq_right (fun z => e (like_same.1 z).symm), ite_eq_right e]
    · subst e
      have := val.2.1 v kv
      rw [ite_eq_left (like_same.2 rfl), val.1] at this; exact n this

/-- A new context with the mapping m -/
theorem new_does (a : Sane W h K) (i : Inv W h K s) {m} (w : Wf W.H h same K m s) : ∃ c s', Gives (newFromVars_ W m) s (.ok c, s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ now W s' = now W s ∧ W.ts s' = W.ts s ∧
    W.isCtx c s = false ∧ W.isCtx c s' = true ∧ W.ctx c s' = ⟨some m, none, false⟩ ∧ ∀ v, mapOf W c s' v = valueOf same v (items W.H m s) := by
  obtain ⟨⟨n0, n1, n2, n3⟩, nh, nv, nt, ns⟩ := a.newCtx ⟨none, none, false⟩ s
  generalize e : W.newCtx ⟨none, none, false⟩ s = r at n0 n1 n2 n3 nh nv nt ns
  obtain ⟨c, s1⟩ := r
  obtain ⟨k, p⟩ := a.putCtx c { W.ctx c s1 with vars := some m } s1 n1
  dsimp only at n0 n1 n2 n3 nh nv nt ns
  generalize e2 : W.putCtx c { W.ctx c s1 with vars := some m } s1 = s' at k p
  rw [n2] at p
  have ho := Hamt.Keeps.trans nh k.hamt
  have old : ∀ c', W.isCtx c' s = true → W.isCtx c' s' = true ∧ W.ctx c' s' = W.ctx c' s := fun c' j => by
    have ne : c' ≠ c := fun z => by rw [z, n0] at j; cases j
    obtain ⟨x, y⟩ := n3 c' ne
    exact ⟨(k.ctx c').1.trans (x.trans j), ((k.ctx c').2 (x.trans j) fun z => ne (Option.some.inj z)).trans (y j)⟩
  have back : ∀ c', W.isCtx c' s' = true → c' = c ∨ W.isCtx c' s = true := fun c' j => by
    by_cases ne : c' = c
    · exact .inl ne
    · rw [(k.ctx c').1, (n3 c' ne).1] at j; exact .inr j
  have vs : Fix W.isVar W.var none s s' := nv.trans k.var
  have tse : W.ts s' = W.ts s := k.ts.trans ns
  have mo : ∀ c', W.isCtx c' s = true → mapOf W c' s' = mapOf W c' s := fun c' j => map_keeps (i.maps c' j) ho (by rw [(old c' j).2])
  have nw : now W s' = now W s := by
    funext v; unfold now; rw [tse]; cases z : (W.ts s).context with
    | none => rfl
    | some c' => show mapOf W c' s' v = mapOf W c' s v; rw [mo c' (i.cur c' z)]
  refine ⟨c, s', ⟨0, by rw [← e2]; show some (_, _) = _; rw [show (W.newCtx ⟨none, none, false⟩ s) = (c, s1) from e]⟩, ⟨fun c' z => (old c' (i.cur c' (by rw [← tse]; exact z))).1, fun c' j => ?_, fun c' q j z => ?_, fun v j => i.keys v (by rw [← (vs v).1]; exact j), fun v y j => ?_, fun v j => ?_⟩,
    ⟨fun c' j => ⟨(old c' j).1, by rw [(old c' j).2], by rw [(old c' j).2], fun _ v => by rw [mo c' j]⟩, fun v j => ⟨(vs v).1.trans j, by rw [(vs v).2 j nofun], by rw [(vs v).2 j nofun], by rw [(vs v).2 j nofun]⟩,
      fun t j => ⟨((nt.trans k.tok) t).1.trans j, fun _ => ((nt.trans k.tok) t).2 j nofun⟩, by rw [tse], by rw [tse]⟩, nw, tse, n0, (k.ctx c).1.trans n1, p, fun v => ?_⟩
  · rcases back c' j with z | z
    · subst z; exact ⟨m, by rw [p], (wf_keeps w ho).1⟩
    · obtain ⟨m', x, y⟩ := i.maps c' z; exact ⟨m', by rw [(old c' z).2]; exact x, (wf_keeps y ho).1⟩
  · rcases back c' j with x | x
    · subst x; rw [p] at z; cases z
    · rw [(old c' x).2] at z; exact (old q (i.prev c' q x z)).1
  · rw [(vs v).1] at j; rw [valid_iff ((vs v).2 j nofun) tse, (vs v).2 j nofun, nw]; exact i.cache v y j
  · rw [(vs v).1] at j; rw [(vs v).2 j nofun, tse]; exact i.past v j
  · unfold mapOf; rw [p]; show valueOf _ _ _ = _; rw [(wf_keeps w ho).2]
/-- The context of the thread, a new empty one when there was none -/
theorem current_does (a : Sane W h K) (i : Inv W h K s) : ∃ c s', Gives (current_ W) s (.ok c, s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ (∀ v, now W s' v = now W s v) ∧ (W.ts s').context = some c ∧
    ((W.ts s).context = none → W.isCtx c s = false) ∧ ∀ c0, (W.ts s).context = some c0 → c = c0 ∧ s' = s := by
  cases z : (W.ts s).context with
  | some c => exact ⟨c, s, ⟨0, by show (match (W.ts s).context with | some c => _ | none => _ : L E S O).run 0 s = _; rw [z]; rfl⟩, i, .refl, fun _ => rfl, z, nofun, fun _ e => ⟨Option.some.inj e, rfl⟩⟩
  | none =>
    obtain ⟨c, s1, g, i1, e1, n1, t1, f, j, _, mc⟩ := new_does a i (empty_wf a.frozen s)
    obtain ⟨kh, kc, kv, kt, p⟩ := a.putTs { W.ts s1 with context := some c } s1
    generalize e2 : W.putTs { W.ts s1 with context := some c } s1 = s' at kh kc kv kt p
    have em : ∀ v, mapOf W c s1 v = none := fun v => by rw [mc v]; unfold items; rw [(a.frozen.empty s).2, pairs_empty]; rfl
    have tn : (W.ts s1).context = none := by rw [t1]; exact z
    have va : ∀ v, W.isVar v s1 = true → ¬Valid W v s1 := fun v j a => by
      cases y : (W.var v s1).cached with
      | none => exact a.1 y
      | some y' => have := i1.cache v y' j a y; unfold now at this; rw [tn] at this; cases this
    have vv : ∀ v, W.isVar v s1 = true → (Valid W v s' ↔ Valid W v s1) := fun v j => by unfold Valid; rw [(kv v).2 j nofun, p]
    obtain ⟨i2, mo⟩ := move i1 kh (fun c => (kc c).1) (fun v => (kv v).1) (fun c j => by rw [(kc c).2 j nofun]; exact ⟨rfl, fun p e => i1.prev c p j e⟩) (fun c' e => by rw [p] at e; cases e; exact j) fun v j =>
      ⟨fun a => absurd ((vv v j).1 a) (va v j), by rw [(kv v).2 j nofun, p]; exact i1.past v j⟩
    refine ⟨c, s', ?_, i2, e1.trans ⟨fun c j => ⟨(kc c).1.trans j, by rw [(kc c).2 j nofun], by rw [(kc c).2 j nofun], fun _ v => by rw [mo c j]⟩, fun v j => ⟨(kv v).1.trans j, by rw [(kv v).2 j nofun], by rw [(kv v).2 j nofun], by rw [(kv v).2 j nofun]⟩,
      fun t j => ⟨(kt t).1.trans j, fun _ => (kt t).2 j nofun⟩, by rw [p], by rw [p]⟩, fun v => ?_, by rw [p], fun _ => f, nofun⟩
    · show Gives (match (W.ts s).context with | some c => _ | none => _ : L E S O) s _
      rw [z]; refine gives_bind.2 ⟨_, (gives_congr fun _ _ => rfl).1 g, ?_⟩
      exact ⟨0, by rw [← e2]; rfl⟩
    · unfold now; rw [p, z]; show mapOf W c s' v = none; rw [mo c j]; exact em v
/-- The mapping of the current context is exchanged, and the cache of v is right for the new one. -/
theorem store_at (a : Sane W h K) (i : Inv W h K s) {c m v b s1} {f : O → Option O} (cu : (W.ts s).context = some c) (wf : Wf W.H h same K m s) (fv : ∀ u, K u → valueOf same u (items W.H m s) = f u) (fo : ∀ u, u ≠ v → f u = now W s u) (jv : W.isVar v s = true)
    (k : Kp W none (some v) none s s1) (p : W.var v s1 = b) (b0 : b.name = (W.var v s).name ∧ b.dflt = (W.var v s).dflt ∧ b.hash = (W.var v s).hash) (b1 : ∀ y, b.cached = some y → f v = some y) (b2 : b.cached ≠ none → b.tsid = (W.ts s).id → b.tsver ≤ (W.ts s).ver) :
    ∃ s', Gives (setVars_ W c m) s1 (.ok (), s') ∧ Inv W h K s' ∧ Else W (some c) none s s' ∧ W.ts s' = W.ts s ∧ ∀ u, K u → now W s' u = f u := by
  have jc := i.cur c cu
  have jc1 : W.isCtx c s1 = true := (k.ctx c).1.trans jc
  obtain ⟨k2, p2⟩ := a.putCtx c { W.ctx c s1 with vars := some m } s1 jc1
  generalize e2 : W.putCtx c { W.ctx c s1 with vars := some m } s1 = s2 at k2 p2
  obtain ⟨m0, v0, _⟩ := i.maps c jc
  have v1 : (W.ctx c s1).vars = some m0 := by rw [(k.ctx c).2 jc nofun]; exact v0
  have ho := Hamt.Keeps.trans k.hamt k2.hamt
  have tse : W.ts s2 = W.ts s := k2.ts.trans k.ts
  have kc : ∀ o, W.isCtx o s2 = W.isCtx o s := fun o => (k2.ctx o).1.trans (k.ctx o).1
  have kv : ∀ o, W.isVar o s2 = W.isVar o s := fun o => (k2.var o).1.trans (k.var o).1
  have co : ∀ o, W.isCtx o s = true → o ≠ c → W.ctx o s2 = W.ctx o s := fun o j n => ((k2.ctx o).2 ((k.ctx o).1.trans j) fun z => n (Option.some.inj z)).trans ((k.ctx o).2 j nofun)
  have cc : W.ctx c s2 = { W.ctx c s with vars := some m } := by rw [p2, (k.ctx c).2 jc nofun]
  have vo : ∀ o, W.isVar o s = true → o ≠ v → W.var o s2 = W.var o s := fun o j n => ((k2.var o).2 ((k.var o).1.trans j) nofun).trans ((k.var o).2 j fun z => n (Option.some.inj z))
  have vc : W.var v s2 = b := ((k2.var v).2 ((k.var v).1.trans jv) nofun).trans p
  have mc : ∀ u, mapOf W c s2 u = valueOf same u (items W.H m s) := fun u => by unfold mapOf; rw [cc]; show valueOf _ _ _ = _; rw [(wf_keeps wf ho).2]
  have mo : ∀ o, W.isCtx o s = true → o ≠ c → mapOf W o s2 = mapOf W o s := fun o j n => map_keeps (i.maps o j) ho (by rw [co o j n])
  have nw : ∀ u, K u → now W s2 u = f u := fun u ku => by unfold now; rw [tse, cu]; show mapOf W c s2 u = _; rw [mc, fv u ku]
  have i2 : Inv W h K s2 := by
    refine ⟨fun o e => (kc o).trans (i.cur o (by rw [← tse]; exact e)), fun o j => ?_, fun o q j e => ?_, fun u j => i.keys u (by rw [← kv]; exact j), fun u y j va e => ?_, fun u j => ?_⟩
    · rw [kc] at j; by_cases n : o = c
      · subst n; exact ⟨m, by rw [cc], (wf_keeps wf ho).1⟩
      · obtain ⟨m', x, y⟩ := i.maps o j; exact ⟨m', by rw [co o j n]; exact x, (wf_keeps y ho).1⟩
    · rw [kc] at j; refine (kc q).trans (i.prev o q j ?_)
      by_cases n : o = c
      · subst n; rw [cc] at e; exact e
      · rw [co o j n] at e; exact e
    · rw [kv] at j; rw [nw u (i.keys u j)]
      by_cases n : u = v
      · subst n; rw [vc] at e; exact b1 y e
      · rw [fo u n]; rw [vo u j n] at e; exact i.cache u y j ((valid_iff (vo u j n) tse).1 va) e
    · rw [kv] at j; rw [tse]; by_cases n : u = v
      · subst n; rw [vc]; exact b2
      · rw [vo u j n]; exact i.past u j
  have el : Else W (some c) none s s2 := ⟨fun o j => by
      by_cases n : o = c
      · subst n; exact ⟨(kc _).trans j, by rw [cc], by rw [cc], fun z => absurd rfl z⟩
      · exact ⟨(kc o).trans j, by rw [co o j n], by rw [co o j n], fun _ u => by rw [mo o j n]⟩, fun o j => ⟨(kv o).trans j, by
      by_cases n : o = v
      · subst n; rw [vc]; exact b0
      · rw [vo o j n]; exact ⟨rfl, rfl, rfl⟩⟩, fun t j => ⟨(k2.tok t).1.trans ((k.tok t).1.trans j), fun _ => ((k2.tok t).2 ((k.tok t).1.trans j) nofun).trans ((k.tok t).2 j nofun)⟩, by rw [tse], by rw [tse]⟩
  have k3 := a.drop m0 s2
  obtain ⟨i3, e3, n3⟩ := soft i2 k3
  refine ⟨W.drop m0 s2, ⟨0, ?_⟩, i3, el.trans e3.weak, k3.ts.trans tse, fun u ku => by rw [n3]; exact nw u ku⟩
  show (withS _).run 0 s1 = _
  show ((step _ >>= fun _ => match (W.ctx c s1).vars with | some o => step (W.drop o) | none => return ()) : L E S Unit).run 0 s1 = _
  rw [v1, ← e2]; rfl


/-! ### The laws -/
/-- What the value of a variable is, by the documentation: the one of the context, else the argument, else the default of the variable -/
def answer (W : World O E S) (s : S) (v : O) (d : Option O) : Option O := match now W s v with | some x => some x | none => match d with | some d => some d | none => (W.var v s).dflt
theorem get_does (a : Sane W h K) (i : Inv W h K s) {v} (d : Option O) (j : W.isVar v s = true) : ∃ s', Gives (varGet_ W v d) s (.ok (answer W s v d), s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.ts s' = W.ts s ∧ now W s' = now W s := by
  suffices Does (varGet_ W v d) s fun y => ∃ s', y = (.ok (answer W s v d), s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.ts s' = W.ts s ∧ now W s' = now W s by
    obtain ⟨_, g, s', rfl, r⟩ := this; exact ⟨s', g, r⟩
  unfold varGet_
  refine does_check j ?_
  have an : ∀ {s' x}, x = now W s v → (W.var v s').dflt = (W.var v s).dflt → (match x with | some x => some x | none => match d with | some d => some d | none => (W.var v s').dflt) = answer W s v d := fun e f => by rw [e, f]; rfl
  show Does (match (W.ts s).context with | none => _ | some c => _ : L E S (Option O)) s _
  cases z : (W.ts s).context with
  | none =>
    refine does_pure ⟨s, ?_, i, .refl, rfl, rfl⟩
    rw [← an (s' := s) (x := none) (by unfold now; rw [z]; rfl) rfl]; cases d <;> rfl
  | some c =>
    dsimp only
    by_cases va : (W.var v s).cached ≠ none ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver
    · rw [ite_eq_left va]
      cases y : (W.var v s).cached with
      | none => exact absurd y va.1
      | some y' => refine does_pure ⟨s, ?_, i, .refl, rfl, rfl⟩; unfold answer; rw [i.cache v y' j va y]
    · rw [ite_eq_right va]
      obtain ⟨m, vm, wf⟩ := i.maps c (i.cur c z)
      have nv : valueOf same v (items W.H m s) = now W s v := by unfold now mapOf; rw [z]; show _ = Option.bind (W.ctx c s).vars _; rw [vm]; rfl
      refine does_ok (a := m) (s1 := s) ⟨0, by show (match (W.ctx c s).vars with | some v => _ | none => _ : L E S O).run 0 s = _; rw [vm]; rfl⟩ ?_
      obtain ⟨s1, g, k⟩ := find_ok a wf (i.keys v j)
      refine does_ok g ?_
      obtain ⟨i1, e1, n1⟩ := keep i k
      have j1 := (k.var v).1.trans j
      rw [nv]
      cases y : now W s v with
      | none =>
        refine does_pure (s := s1) ⟨s1, ?_, i1, e1, k.ts, n1⟩
        rw [← an (s' := s1) y.symm (by rw [(k.var v).2 j nofun])]; cases d <;> rfl
      | some x =>
        obtain ⟨k2, p2⟩ := a.putVar v { W.var v s1 with cached := some x, tsid := (W.ts s1).id, tsver := (W.ts s1).ver } s1 j1 rfl
        obtain ⟨i2, e2, n2⟩ := keepx i1 k2 fun u e _ => by
          cases e; rw [p2]; exact ⟨⟨rfl, rfl, rfl⟩, fun _ q z => by cases z; rw [n1]; exact y, fun _ _ => Nat.le_refl _⟩
        refine does_step (does_pure ⟨_, ?_, i2, e1.trans e2, k2.ts.trans k.ts, n2.trans n1⟩)
        unfold answer; rw [y]
/-- The cache of v is emptied. -/
theorem forget_does (a : Sane W h K) (i : Inv W h K s) {v} (j : W.isVar v s = true) : let s' := W.putVar v { W.var v s with cached := none } s
    Inv W h K s' ∧ Else W none none s s' ∧ now W s' = now W s ∧ W.isVar v s' = true ∧ (W.var v s').cached = none ∧ W.ts s' = W.ts s := by
  obtain ⟨k, p⟩ := a.putVar v { W.var v s with cached := none } s j rfl
  obtain ⟨i1, e1, n1⟩ := keepx i k fun u e _ => by cases e; rw [p]; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun n => absurd rfl n⟩
  exact ⟨i1, e1, n1, (k.var v).1.trans j, by rw [p], k.ts⟩
/-- What set() and reset() leave: the values f in the context c, which is the one of the thread, and all others as before -/
def Stored (W : World O E S) (h : O → H32) (K : O → Prop) (xt : Option O) (f : O → Option O) (s s' : S) : Prop := Inv W h K s' ∧ (∀ u, K u → now W s' u = f u) ∧ ∃ c, (W.ts s').context = some c ∧ Else W (some c) xt s s' ∧
  ((W.ts s).context = none → W.isCtx c s = false) ∧ ∀ c0, (W.ts s).context = some c0 → c = c0
theorem setVar_does (a : Sane W h K) (i : Inv W h K s) {v x} (j : W.isVar v s = true) : ∃ s', Gives (setVar_ W v x) s (.ok (), s') ∧ Stored W h K none (fun u => if u = v then some x else now W s u) s s' := by
  suffices Does (setVar_ W v x) s fun y => ∃ s', y = (.ok (), s') ∧ Stored W h K none (fun u => if u = v then some x else now W s u) s s' by obtain ⟨_, g, s', rfl, r⟩ := this; exact ⟨s', g, r⟩
  unfold setVar_
  obtain ⟨i1, e1, n1, j1, _, t1⟩ := forget_does a i j
  refine does_step ?_
  obtain ⟨c, s2, g2, i2, e2, n2, cu, f1, f2⟩ := current_does a i1
  refine does_ok g2 ?_
  obtain ⟨m, vm, wf⟩ := i2.maps c (i2.cur c cu)
  refine does_ok (a := m) (s1 := s2) ⟨0, by show (match (W.ctx c s2).vars with | some v => _ | none => _ : L E S O).run 0 s2 = _; rw [vm]; rfl⟩ ?_
  have j2 := (e2.var v j1).1
  obtain ⟨m', s3, g3, k3, w3, val⟩ := assoc_ok a (x := x) wf (i2.keys v j2)
  refine does_ok g3 ?_
  obtain ⟨i3, e3, n3⟩ := keep i2 k3
  have nn : ∀ u, now W s3 u = now W s u := fun u => by rw [n3, n2, n1]
  have mn : ∀ u, valueOf same u (items W.H m s2) = now W s u := fun u => by rw [← nn, n3]; unfold now mapOf; rw [cu]; show _ = Option.bind (W.ctx c s2).vars _; rw [vm]; rfl
  obtain ⟨s4, g4, i4, e4, t4, n4⟩ := store_at a i3 (c := c) (m := m') (v := v) (f := fun u => if u = v then some x else now W s u)
    (by rw [k3.ts]; exact cu) w3 (fun u ku => by rw [val u ku, mn]) (fun u n => by rw [ite_eq_right n, nn]) ((k3.var v).1.trans j2) (a.putVar v { W.var v s3 with cached := some x, tsid := (W.ts s3).id, tsver := (W.ts s3).ver } s3 ((k3.var v).1.trans j2) rfl).1 (a.putVar v { W.var v s3 with cached := some x, tsid := (W.ts s3).id, tsver := (W.ts s3).ver } s3 ((k3.var v).1.trans j2) rfl).2 ⟨rfl, rfl, rfl⟩ (fun y e => by rw [ite_eq_left rfl]; exact e) fun _ _ => Nat.le_refl _
  refine does_step ⟨_, g4, s4, rfl, i4, n4, c, by rw [t4, k3.ts]; exact cu, ((e1.trans e2).trans e3).weak.trans e4, fun z => ?_, fun c0 z => (f2 c0 (by rw [t1]; exact z)).1⟩
  have := f1 (by rw [t1]; exact z)
  cases q : W.isCtx c s with
  | false => rfl
  | true => rw [(e1.ctx c q).1] at this; cases this
theorem delVar_does (a : Sane W h K) (i : Inv W h K s) {v} (j : W.isVar v s = true) (there : now W s v ≠ none) : ∃ s', Gives (delVar_ W v) s (.ok (), s') ∧ Stored W h K none (fun u => if u = v then none else now W s u) s s' := by
  suffices Does (delVar_ W v) s fun y => ∃ s', y = (.ok (), s') ∧ Stored W h K none (fun u => if u = v then none else now W s u) s s' by obtain ⟨_, g, s', rfl, r⟩ := this; exact ⟨s', g, r⟩
  unfold delVar_
  obtain ⟨i1, e1, n1, j1, c1, t1⟩ := forget_does a i j
  refine does_step ?_
  obtain ⟨c, s2, g2, i2, e2, n2, cu, f1, f2⟩ := current_does a i1
  refine does_ok g2 ?_
  have s21 : s2 = W.putVar v { W.var v s with cached := none } s := by
    cases z : (W.ts s).context with
    | none => unfold now at there; rw [z] at there; exact absurd rfl there
    | some c0 => exact (f2 c0 (by rw [t1]; exact z)).2
  obtain ⟨m, vm, wf⟩ := i2.maps c (i2.cur c cu)
  refine does_ok (a := m) (s1 := s2) ⟨0, by show (match (W.ctx c s2).vars with | some v => _ | none => _ : L E S O).run 0 s2 = _; rw [vm]; rfl⟩ ?_
  have j2 := (e2.var v j1).1
  obtain ⟨m', s3, g3, k3, w3, val, ne⟩ := without_ok a wf (i2.keys v j2)
  refine does_ok g3 ?_
  obtain ⟨i3, e3, n3⟩ := keep i2 k3
  have nn : ∀ u, now W s3 u = now W s u := fun u => by rw [n3, n2, n1]
  have mn : ∀ u, valueOf same u (items W.H m s2) = now W s u := fun u => by rw [← nn, n3]; unfold now mapOf; rw [cu]; show _ = Option.bind (W.ctx c s2).vars _; rw [vm]; rfl
  have j3 := (k3.var v).1.trans j2
  have c3 : (W.var v s3).cached = none := by rw [(k3.var v).2 j2 nofun, s21]; exact c1
  rw [ite_eq_right (ne (by rw [mn]; exact there))]
  obtain ⟨s4, g4, i4, e4, t4, n4⟩ := store_at a i3 (c := c) (m := m') (v := v) (f := fun u => if u = v then none else now W s u)
    (by rw [k3.ts]; exact cu) w3 (fun u ku => by rw [val u ku, mn]) (fun u n => by rw [ite_eq_right n, nn]) j3 .refl rfl ⟨rfl, rfl, rfl⟩ (fun y e => by rw [c3] at e; cases e) fun n => absurd c3 n
  refine ⟨_, g4, s4, rfl, i4, n4, c, by rw [t4, k3.ts]; exact cu, ((e1.trans e2).trans e3).weak.trans e4, fun z => ?_, fun c0 z => (f2 c0 (by rw [t1]; exact z)).1⟩
  have := f1 (by rw [t1]; exact z)
  cases q : W.isCtx c s with
  | false => rfl
  | true => rw [(e1.ctx c q).1] at this; cases this
/-- set(): a new token with this context, this variable and the old value, not used -/
theorem varSet_does (a : Sane W h K) (i : Inv W h K s) {v x} (j : W.isVar v s = true) : ∃ t s', Gives (varSet_ W v x) s (.ok t, s') ∧ Stored W h K none (fun u => if u = v then some x else now W s u) s s' ∧
    W.isTok t s = false ∧ W.isTok t s' = true ∧ ∀ c, (W.ts s').context = some c → W.tok t s' = ⟨c, v, now W s v, false⟩ := by
  suffices Does (varSet_ W v x) s fun y => ∃ t s', y = (.ok t, s') ∧ Stored W h K none (fun u => if u = v then some x else now W s u) s s' ∧
    W.isTok t s = false ∧ W.isTok t s' = true ∧ ∀ c, (W.ts s').context = some c → W.tok t s' = ⟨c, v, now W s v, false⟩ by obtain ⟨_, g, t, s', rfl, r⟩ := this; exact ⟨t, s', g, r⟩
  unfold varSet_
  refine does_check j ?_
  obtain ⟨c, s2, g2, i2, e2, n2, cu, f1, f2⟩ := current_does a i
  refine does_ok g2 ?_
  obtain ⟨m, vm, wf⟩ := i2.maps c (i2.cur c cu)
  refine does_ok (a := m) (s1 := s2) ⟨0, by show (match (W.ctx c s2).vars with | some v => _ | none => _ : L E S O).run 0 s2 = _; rw [vm]; rfl⟩ ?_
  have j2 := (e2.var v j).1
  obtain ⟨s3, g3, k3⟩ := find_ok a wf (i2.keys v j2)
  refine does_ok g3 ?_
  obtain ⟨i3, e3, n3⟩ := keep i2 k3
  have mn : valueOf same v (items W.H m s2) = now W s v := by rw [← n2]; unfold now mapOf; rw [cu]; show _ = Option.bind (W.ctx c s2).vars _; rw [vm]; rfl
  rw [mn]
  obtain ⟨⟨n0, n4, n5, n6⟩, nh, nc, nv, ns⟩ := a.newTok ⟨c, v, now W s v, false⟩ s3
  refine does_make ?_
  generalize e : W.newTok ⟨c, v, now W s v, false⟩ s3 = r at n0 n4 n5 n6 nh nc nv ns ⊢
  obtain ⟨t, s4⟩ := r
  dsimp only at n0 n4 n5 n6 nh nc nv ns ⊢
  obtain ⟨i4, mo⟩ := move i3 nh (fun c => (nc c).1) (fun v => (nv v).1) (fun c j => by rw [(nc c).2 j nofun]; exact ⟨rfl, fun p e => i3.prev c p j e⟩) (fun c e => i3.cur c (by rw [← ns]; exact e)) fun v j => by
    rw [ns, valid_iff ((nv v).2 j nofun) ns, (nv v).2 j nofun]; exact ⟨fun a y => i3.cache v y j a, i3.past v j⟩
  have e4 : Else W none none s3 s4 := ⟨fun c j => ⟨(nc c).1.trans j, by rw [(nc c).2 j nofun], by rw [(nc c).2 j nofun], fun _ v => by rw [mo c j]⟩, fun v j => ⟨(nv v).1.trans j, by rw [(nv v).2 j nofun], by rw [(nv v).2 j nofun], by rw [(nv v).2 j nofun]⟩,
    fun t' j => by
      have ne : t' ≠ t := fun z => by rw [z, n0] at j; cases j
      exact ⟨(n6 t' ne).1.trans j, fun _ => (n6 t' ne).2 j⟩, by rw [ns], by rw [ns]⟩
  have cu4 : (W.ts s4).context = some c := by rw [ns, k3.ts]; exact cu
  have nn : ∀ u, now W s4 u = now W s u := fun u => by
    have : now W s4 u = now W s3 u := by unfold now; rw [ns, k3.ts, cu]; show mapOf W c s4 u = mapOf W c s3 u; rw [mo c (i3.cur c (by rw [k3.ts]; exact cu))]
    rw [this, n3, n2]
  obtain ⟨s5, g5, i5, v5, c5, cu5, e5, _, h5⟩ := setVar_does a i4 (x := x) (e4.var v ((k3.var v).1.trans j2)).1
  have cc : c5 = c := h5 c cu4
  subst cc
  refine does_ok g5 (does_pure ⟨t, s5, rfl, ⟨i5, fun u ku => by rw [v5 u ku]; dsimp only; rw [nn], c5, cu5, ((e2.trans e3).trans e4).weak.trans e5, f1, fun c0 z => (f2 c0 z).1⟩, ?_, (e5.tok t n4).1, fun c' z => ?_⟩)
  · cases q : W.isTok t s with
    | false => rfl
    | true => have := (e3.tok t (e2.tok t q).1).1; rw [this] at n0; cases n0
  · rw [cu5] at z; cases z; rw [(e5.tok t n4).2 nofun, n5]
/-- reset(): the token counts as used, and the old value is back. -/
theorem reset_does (a : Sane W h K) (i : Inv W h K s) {v t} (j : W.isVar v s = true) (jt : W.isTok t s = true) (fresh : (W.tok t s).used = false) (own : (W.tok t s).var = v) (here : (W.ts s).context = some (W.tok t s).ctx)
    (there : (W.tok t s).old = none → now W s v ≠ none) : ∃ s', Gives (varReset_ W v t) s (.ok (), s') ∧ Stored W h K (some t) (fun u => if u = v then (W.tok t s).old else now W s u) s s' ∧ W.tok t s' = { W.tok t s with used := true } := by
  suffices Does (varReset_ W v t) s fun y => ∃ s', y = (.ok (), s') ∧ Stored W h K (some t) (fun u => if u = v then (W.tok t s).old else now W s u) s s' ∧ W.tok t s' = { W.tok t s with used := true } by
    obtain ⟨_, g, s', rfl, r⟩ := this; exact ⟨s', g, r⟩
  unfold varReset_
  refine does_check j (does_check jt ?_)
  show Does (if (W.tok t s).used = true then _ else _ : L E S Unit) s _
  rw [ite_eq_right (by rw [fresh]; decide), ite_eq_right (not_not_intro own.symm)]
  refine does_ok (a := (W.tok t s).ctx) (s1 := s) ⟨0, by show (match (W.ts s).context with | some c => _ | none => _ : L E S O).run 0 s = _; rw [here]; rfl⟩ ?_
  show Does (if (W.tok t s).ctx ≠ (W.tok t s).ctx then _ else _ : L E S Unit) s _
  rw [ite_eq_right (not_not_intro rfl)]
  obtain ⟨k, p⟩ := a.putTok t { W.tok t s with used := true } s jt
  refine does_step ?_
  generalize W.putTok t { W.tok t s with used := true } s = s1 at k p ⊢
  obtain ⟨i1, e1, n1⟩ := keepx i k nofun
  have j1 := (k.var v).1.trans j
  have jt1 := (k.tok t).1.trans jt
  have fin : ∀ {f s'}, Stored W h K none f s1 s' → Stored W h K (some t) f s s' ∧ W.tok t s' = { W.tok t s with used := true } := fun ⟨x1, x2, c, x3, x4, x5, x6⟩ =>
    ⟨⟨x1, x2, c, x3, ⟨fun o j => by obtain ⟨b1, b2, b3, b4⟩ := e1.ctx o j; obtain ⟨d1, d2, d3, d4⟩ := x4.ctx o b1; exact ⟨d1, d2.trans b2, d3.trans b3, fun n v => (d4 n v).trans (b4 nofun v)⟩,
      fun o j => by obtain ⟨b1, b2, b3, b4⟩ := e1.var o j; obtain ⟨d1, d2, d3, d4⟩ := x4.var o b1; exact ⟨d1, d2.trans b2, d3.trans b3, d4.trans b4⟩,
      fun o j => by obtain ⟨b1, b2⟩ := e1.tok o j; obtain ⟨d1, d2⟩ := x4.tok o b1; exact ⟨d1, fun n => (d2 nofun).trans (b2 n)⟩, x4.thread.1.trans e1.thread.1, x4.thread.2.trans e1.thread.2⟩,
      fun z => (by rw [here] at z; cases z), fun c0 z => x6 c0 (by rw [k.ts]; exact z)⟩, ((x4.tok t jt1).2 nofun).trans p⟩
  show Does (match (W.tok t s1).old with | none => _ | some x => _ : L E S Unit) s1 _
  rw [p]; dsimp only
  cases o : (W.tok t s).old with
  | none =>
    obtain ⟨s2, g, st⟩ := delVar_does a i1 j1 (by rw [n1]; exact there o)
    rw [n1] at st
    refine ⟨_, g, s2, rfl, ?_⟩
    have := fin st; exact ⟨this.1, this.2.trans (by dsimp only; rw [o])⟩
  | some x =>
    obtain ⟨s2, g, st⟩ := setVar_does a i1 (x := x) j1
    rw [n1] at st
    refine ⟨_, g, s2, rfl, ?_⟩
    have := fin st; exact ⟨this.1, this.2.trans (by dsimp only; rw [o])⟩
/-- copy(): a new context, not entered, with the same values; by setVar_does and `Else` a later set() in one of the two is not seen in the other. -/
theorem copy_does (a : Sane W h K) (i : Inv W h K s) {c} (j : W.isCtx c s = true) : ∃ c' s', Gives (copyOf_ W c) s (.ok c', s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.ts s' = W.ts s ∧
    W.isCtx c' s = false ∧ W.isCtx c' s' = true ∧ (W.ctx c' s').entered = false ∧ ∀ v, mapOf W c' s' v = mapOf W c s v := by
  obtain ⟨m, vm, wf⟩ := i.maps c j
  obtain ⟨c', s', g, i', e, _, t, f, j', p, mc⟩ := new_does a i wf
  refine ⟨c', s', gives_bind.2 ⟨(.ok m, s), ⟨0, by show (match (W.ctx c s).vars with | some v => _ | none => _ : L E S O).run 0 s = _; rw [vm]; rfl⟩, g⟩, i', e, t, f, j', by rw [p], fun v => ?_⟩
  rw [mc]; unfold mapOf; rw [vm]; rfl
theorem notify_kp (a : Sane W h K) {ev x} : ∀ (n bits i : Nat) (s : S), ∃ s', Gives (notifyLoop W ev x n bits i) s (.ok (), s') ∧ Mild W h K s s'
  | 0, _, _, s => ⟨s, ⟨0, rfl⟩, Kp.refl.mild⟩
  | n + 1, bits, i, s => by
    unfold notifyLoop
    by_cases b0 : bits = 0
    · rw [ite_eq_left b0]; exact ⟨s, ⟨0, rfl⟩, Kp.refl.mild⟩
    · rw [ite_eq_right b0]; by_cases b1 : bits % 2 = 1
      · rw [ite_eq_left b1]
        suffices ∃ s', Gives (match W.watcher i s with | none => _ | some cb => _ : L E S Unit) s (.ok (), s') ∧ Mild W h K s s' from this
        cases W.watcher i s with
        | none => exact notify_kp a n _ _ s
        | some cb =>
          have k := a.callback cb ev x s
          rcases e : W.callback cb ev x s with ⟨er | u, s1⟩ <;> rw [e] at k
          · have k2 := a.unraisable er s!"Exception ignored in {eventName_ ev} watcher callback for %R" x s1
            obtain ⟨s', g, k3⟩ := notify_kp a (ev := ev) (x := x) n (bits / 2) (i + 1) (W.unraisable er s!"Exception ignored in {eventName_ ev} watcher callback for %R" x s1)
            refine ⟨s', gives_bind.2 ⟨(.ok (.error er), s1), ⟨0, ?_⟩, gives_bind.2 ⟨(.ok (), _), ⟨0, rfl⟩, g⟩⟩, (k.trans k2).trans k3⟩
            show some (Except.ok (W.callback cb ev x s).1, (W.callback cb ev x s).2) = _; rw [e]
          · obtain ⟨s', g, k3⟩ := notify_kp a (ev := ev) (x := x) n (bits / 2) (i + 1) s1
            refine ⟨s', gives_bind.2 ⟨(.ok (.ok u), s1), ⟨0, ?_⟩, g⟩, k.trans k3⟩
            show some (Except.ok (W.callback cb ev x s).1, (W.callback cb ev x s).2) = _; rw [e]
      · rw [ite_eq_right b1]; exact notify_kp a n _ _ s
/-- The thread gets the context p (or none) and one switch more: no cache counts any more. s1 is the state right before the number grows. -/
theorem switch_does (a : Sane W h K) (i : Inv W h K s) {s1} (few : (W.ts s).ver + 1 < 2 ^ 64) (kh : Keeps W.H s s1) (kc : ∀ c, W.isCtx c s1 = W.isCtx c s) (kv : Fix W.isVar W.var none s s1) (kt : Fix W.isTok W.tok none s s1)
    (km : ∀ c, W.isCtx c s = true → (W.ctx c s1).vars = (W.ctx c s).vars ∧ ∀ p, (W.ctx c s1).prev = some p → W.isCtx p s = true) (ct : ∀ c, (W.ts s1).context = some c → W.isCtx c s = true) (idv : (W.ts s1).id = (W.ts s).id ∧ (W.ts s1).ver = (W.ts s).ver) :
    ∃ s', Gives (switched_ W) s1 (.ok (), s') ∧ Inv W h K s' ∧ (∀ c, W.isCtx c s = true → W.isCtx c s' = true ∧ W.ctx c s' = W.ctx c s1 ∧ mapOf W c s' = mapOf W c s) ∧ W.ts s' = ⟨(W.ts s).id, (W.ts s1).context, (W.ts s).ver + 1⟩ ∧
      VarStay W s s' ∧ Stay W.isTok W.tok s s' := by
  obtain ⟨h2, c2, v2, t2, p⟩ := a.putTs { W.ts s1 with ver := ((W.ts s1).ver + 1) % 2 ^ 64 } s1
  generalize e : W.putTs { W.ts s1 with ver := ((W.ts s1).ver + 1) % 2 ^ 64 } s1 = s2 at h2 c2 v2 t2 p
  rw [idv.2, Nat.mod_eq_of_lt few] at p
  dsimp only at p; rw [idv.1] at p
  have vv := kv.trans v2
  have co : ∀ c, W.isCtx c s = true → W.ctx c s2 = W.ctx c s1 := fun c j => (c2 c).2 ((kc c).trans j) nofun
  obtain ⟨i2, mo⟩ := move i (Hamt.Keeps.trans kh h2) (fun c => (c2 c).1.trans (kc c)) (fun v => (vv v).1) (fun c j => by rw [co c j]; exact km c j) (fun c z => ct c (by rw [p] at z; exact z)) fun v j => by
    have pa := i.past v j
    unfold Valid; rw [(vv v).2 j nofun, p]
    refine ⟨fun ⟨n, x, y⟩ => ?_, fun n x => Nat.le_succ_of_le (pa n x)⟩
    have := pa n x; dsimp only at y; omega
  obtain ⟨s3, g, k⟩ := notify_kp a (ev := 1) (x := (W.ts s2).context.getD W.H.none) 8 (W.bits s2) 0 s2
  obtain ⟨i3, _, _⟩ := soft i2 k
  have tt := kt.trans t2
  refine ⟨s3, gives_bind.2 ⟨(.ok (), s2), ⟨0, by rw [← e]; rfl⟩, g⟩, i3, fun c j => ?_, k.ts.trans p, VarStay.trans (fun o j => ⟨(vv o).1.trans j, by rw [(vv o).2 j nofun]; exact ⟨rfl, rfl, rfl⟩⟩) k.var, Stay.trans (fun o j => ⟨(tt o).1.trans j, (tt o).2 j nofun⟩) k.tok⟩
  have j2 := (c2 c).1.trans ((kc c).trans j)
  exact ⟨(k.ctx c j2).1, (k.ctx c j2).2.trans (co c j), by rw [← mo c j]; exact map_keeps (i2.maps c j2) k.hamt (by rw [(k.ctx c j2).2])⟩
/-- Entering: the context is the one of the thread, and it knows the one before. -/
theorem enter_does (a : Sane W h K) (i : Inv W h K s) {c} (j : W.isCtx c s = true) (out : (W.ctx c s).entered = false) (few : (W.ts s).ver + 1 < 2 ^ 64) : ∃ s', Gives (enter_ W c) s (.ok (), s') ∧ Inv W h K s' ∧
    W.ts s' = ⟨(W.ts s).id, some c, (W.ts s).ver + 1⟩ ∧ W.ctx c s' = ⟨(W.ctx c s).vars, (W.ts s).context, true⟩ ∧
    (∀ o, W.isCtx o s = true → W.isCtx o s' = true ∧ (o ≠ c → W.ctx o s' = W.ctx o s) ∧ mapOf W o s' = mapOf W o s) ∧ VarStay W s s' ∧ Stay W.isTok W.tok s s' := by
  obtain ⟨k1, p1⟩ := a.putCtx c { W.ctx c s with entered := true } s j
  generalize e1 : W.putCtx c { W.ctx c s with entered := true } s = s1 at k1 p1
  obtain ⟨k2, p2⟩ := a.putCtx c { W.ctx c s1 with prev := (W.ts s1).context } s1 ((k1.ctx c).1.trans j)
  generalize e2 : W.putCtx c { W.ctx c s1 with prev := (W.ts s1).context } s1 = s2 at k2 p2
  rw [p1, k1.ts] at p2
  obtain ⟨h3, c3, v3, t3, p3⟩ := a.putTs { W.ts s2 with context := some c } s2
  generalize e3 : W.putTs { W.ts s2 with context := some c } s2 = s3 at h3 c3 v3 t3 p3
  have k := k1.trans k2
  rw [k.ts] at p3
  have kc : ∀ o, W.isCtx o s3 = W.isCtx o s := fun o => (c3 o).1.trans (k.ctx o).1
  have co : ∀ o, W.isCtx o s = true → o ≠ c → W.ctx o s3 = W.ctx o s := fun o j n => ((c3 o).2 ((k.ctx o).1.trans j) nofun).trans ((k.ctx o).2 j fun z => n (Option.some.inj z))
  have cc : W.ctx c s3 = ⟨(W.ctx c s).vars, (W.ts s).context, true⟩ := ((c3 c).2 ((k.ctx c).1.trans j) nofun).trans p2
  obtain ⟨s4, g, i4, o4, t4, v4, q4⟩ := switch_does a i few (Hamt.Keeps.trans k.hamt h3) kc (k.var.trans v3) (k.tok.trans t3) (fun o j => by
    by_cases n : o = c
    · subst n; rw [cc]; exact ⟨rfl, fun p z => i.cur p z⟩
    · rw [co o j n]; exact ⟨rfl, fun p z => i.prev o p j z⟩) (fun o z => by rw [p3] at z; cases z; exact j) (by rw [p3]; exact ⟨rfl, rfl⟩)
  rw [p3] at t4
  refine ⟨s4, ?_, i4, t4, (o4 c j).2.1.trans cc, fun o jo => ⟨(o4 o jo).1, fun n => (o4 o jo).2.1.trans (co o jo n), (o4 o jo).2.2⟩, v4, q4⟩
  suffices Does (enter_ W c) s fun y => y = (.ok (), s4) by obtain ⟨_, x, rfl⟩ := this; exact x
  unfold enter_
  refine does_check j ?_
  show Does (step _ >>= fun _ => (if (W.ctx c s).entered = true then _ else _ : L E S Unit)) s _
  refine does_step ?_
  rw [ite_eq_right (by rw [out]; decide), e1]
  refine does_step ?_
  rw [e2]
  refine does_step ?_
  rw [e3]; exact ⟨_, g, rfl⟩
/-- Leaving: the thread has the context back that was there before, and the context can be entered again. -/
theorem exit_does (a : Sane W h K) (i : Inv W h K s) {c} (inside : (W.ctx c s).entered = true) (top : (W.ts s).context = some c) (few : (W.ts s).ver + 1 < 2 ^ 64) : ∃ s', Gives (exit_ W c) s (.ok (), s') ∧ Inv W h K s' ∧
    W.ts s' = ⟨(W.ts s).id, (W.ctx c s).prev, (W.ts s).ver + 1⟩ ∧ W.ctx c s' = ⟨(W.ctx c s).vars, none, false⟩ ∧
    (∀ o, W.isCtx o s = true → W.isCtx o s' = true ∧ (o ≠ c → W.ctx o s' = W.ctx o s) ∧ mapOf W o s' = mapOf W o s) ∧ VarStay W s s' ∧ Stay W.isTok W.tok s s' := by
  have j := i.cur c top
  obtain ⟨h1, c1, v1, t1, p1⟩ := a.putTs { W.ts s with context := (W.ctx c s).prev } s
  generalize e1 : W.putTs { W.ts s with context := (W.ctx c s).prev } s = s1 at h1 c1 v1 t1 p1
  have j1 := (c1 c).1.trans j
  obtain ⟨k2, p2⟩ := a.putCtx c { W.ctx c s1 with prev := none } s1 j1
  generalize e2 : W.putCtx c { W.ctx c s1 with prev := none } s1 = s2 at k2 p2
  obtain ⟨k3, p3⟩ := a.putCtx c { W.ctx c s2 with entered := false } s2 ((k2.ctx c).1.trans j1)
  generalize e3 : W.putCtx c { W.ctx c s2 with entered := false } s2 = s3 at k3 p3
  have k := k2.trans k3
  rw [p2, (c1 c).2 j nofun] at p3
  have kc : ∀ o, W.isCtx o s3 = W.isCtx o s := fun o => (k.ctx o).1.trans (c1 o).1
  have co : ∀ o, W.isCtx o s = true → o ≠ c → W.ctx o s3 = W.ctx o s := fun o j n => ((k.ctx o).2 ((c1 o).1.trans j) fun z => n (Option.some.inj z)).trans ((c1 o).2 j nofun)
  have ts3 := k.ts.trans p1
  obtain ⟨s4, g, i4, o4, t4, v4, q4⟩ := switch_does a i few (Hamt.Keeps.trans h1 k.hamt) kc (v1.trans k.var) (t1.trans k.tok) (fun o j => by
    by_cases n : o = c
    · subst n; rw [p3]; exact ⟨rfl, nofun⟩
    · rw [co o j n]; exact ⟨rfl, fun p z => i.prev o p j z⟩) (fun o z => by rw [ts3] at z; exact i.prev c o j z) (by rw [ts3]; exact ⟨rfl, rfl⟩)
  rw [ts3] at t4
  refine ⟨s4, ?_, i4, t4, (o4 c j).2.1.trans p3, fun o jo => ⟨(o4 o jo).1, fun n => (o4 o jo).2.1.trans (co o jo n), (o4 o jo).2.2⟩, v4, q4⟩
  suffices Does (exit_ W c) s fun y => y = (.ok (), s4) by obtain ⟨_, x, rfl⟩ := this; exact x
  unfold exit_
  refine does_check j ?_
  show Does (if ¬(W.ctx c s).entered = true then _ else _ : L E S Unit) _ _
  rw [ite_eq_right (not_not_intro inside), ite_eq_right (not_not_intro top)]
  refine does_step ?_
  rw [e1]
  refine does_step ?_
  rw [e2]
  refine does_step ?_
  rw [e3]; exact ⟨_, g, rfl⟩
/-- run(): inside the call the context is the one of the thread; behind it, by an answer or by an exception, the thread has the context of before, when the call left the contexts as it found them. -/
theorem run_does (a : Sane W h K) (i : Inv W h K s) {c f rest kw} (j : W.isCtx c s = true) (out : (W.ctx c s).entered = false) (few : (W.ts s).ver + 1 < 2 ^ 64) :
    ∃ s1, Inv W h K s1 ∧ (W.ts s1).context = some c ∧ W.ctx c s1 = ⟨(W.ctx c s).vars, (W.ts s).context, true⟩ ∧ (∀ o, W.isCtx o s = true → mapOf W o s1 = mapOf W o s) ∧
      ∀ r s2, W.call f rest kw s1 = (r, s2) → Inv W h K s2 → (W.ts s2).context = some c → (W.ctx c s2).entered = true → (W.ctx c s2).prev = (W.ts s).context → (W.ts s2).ver + 1 < 2 ^ 64 →
      ∃ s3, Gives (run_ W c (f :: rest) kw) s (match r with | .ok x => (.ok x, s3) | .error e => (.error (.out e), s3)) ∧ Inv W h K s3 ∧ (W.ts s3).context = (W.ts s).context ∧ (W.ctx c s3).entered = false ∧
        ∀ o, W.isCtx o s2 = true → mapOf W o s3 = mapOf W o s2 := by
  obtain ⟨s1, g1, i1, t1, c1, o1, _, _⟩ := enter_does a i j out few
  refine ⟨s1, i1, by rw [t1], c1, fun o jo => (o1 o jo).2.2, fun r s2 e i2 top inn pre few2 => ?_⟩
  obtain ⟨s3, g3, i3, t3, c3, o3, _, _⟩ := exit_does a i2 inn top few2
  refine ⟨s3, gives_bind.2 ⟨_, g1, ?_⟩, i3, by rw [t3]; exact pre, by rw [c3], fun o jo => (o3 o jo).2.2⟩
  have tr : Gives (try_ (W.call f rest kw)) s1 (.ok r, s2) := ⟨0, by show some (Except.ok (W.call f rest kw s1).1, (W.call f rest kw s1).2) = _; rw [e]⟩
  refine gives_bind.2 ⟨_, tr, gives_bind.2 ⟨_, g3, ?_⟩⟩
  cases r with
  | ok x => exact gives_pure.1 rfl
  | error e => exact gives_throw.1 rfl
/-- ContextVar(): a new variable without a value in the cache, with the name, the default and the hash that was made -/
theorem newVar_does (a : Sane W h K) (i : Inv W h K s) {n d} (st : W.isStr n s = true) : (∃ e s', (W.H.hash n (W.memVar s).2) = (.error e, s') ∧ Gives (newVar_ W n d) s (.error (.out e), s') ∧ Inv W h K s') ∨
    ∃ v s' hv, Gives (newVar_ W n d) s (.ok v, s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.isVar v s = false ∧ W.isVar v s' = true ∧ W.var v s' = ⟨n, d, none, 0, 0, hv⟩ := by
  have k1 := (a.memVar s).1
  have k2 := a.hashName n (W.memVar s).2 (((a.memVar s).2 n).trans st)
  have go : ∀ {y}, Gives (varHash_ W (W.memVar s).1 n >>= fun h => make (W.newVar (W.memVar s).1 ⟨n, d, none, 0, 0, h⟩)) (W.memVar s).2 y → Gives (newVar_ W n d) s y := fun g => by
    unfold newVar_; exact gives_bind.2 ⟨(.ok (), s), ⟨0, by show (if W.isStr n s = true then _ else _ : L E S Unit).run 0 s = _; rw [ite_eq_left st]; rfl⟩, gives_bind.2 ⟨(.ok (W.memVar s).1, (W.memVar s).2), ⟨0, rfl⟩, g⟩⟩
  rcases e : W.H.hash n (W.memVar s).2 with ⟨er | hn, s2⟩
  · rw [e] at k2
    refine .inl ⟨er, s2, rfl, go (gives_bind.2 ⟨(.error (.out er), s2), gives_bind.2 ⟨(.error (.out er), s2), ⟨0, ?_⟩, rfl⟩, rfl⟩), (soft i (k1.mild.trans k2)).1⟩
    show some (up (W.H.hash n (W.memVar s).2)) = _; rw [e]; rfl
  · rw [e] at k2
    obtain ⟨i2, e2, _⟩ := soft i (k1.mild.trans k2)
    generalize hh : (if (BitVec.ofInt 64 (W.hashPtr (W.memVar s).1) ^^^ BitVec.ofInt 64 hn).toInt = -1 then -2 else (BitVec.ofInt 64 (W.hashPtr (W.memVar s).1) ^^^ BitVec.ofInt 64 hn).toInt : Int) = hv
    obtain ⟨⟨n0, n1, n2, n3⟩, nk, nh, nc, nt, ns⟩ := a.newVar (W.memVar s).1 ⟨n, d, none, 0, 0, hv⟩ s2
    refine .inr ⟨_, _, hv, go (gives_bind.2 ⟨(.ok hv, s2), gives_bind.2 ⟨(.ok hn, s2), ⟨0, ?_⟩, gives_pure.1 (by rw [← hh])⟩, ⟨0, rfl⟩⟩), ?_⟩
    · show some (up (W.H.hash n (W.memVar s).2)) = _; rw [e]; rfl
    generalize W.newVar (W.memVar s).1 ⟨n, d, none, 0, 0, hv⟩ s2 = r at n0 n1 n2 n3 nk nh nc nt ns ⊢
    obtain ⟨v, s3⟩ := r
    dsimp only at n0 n1 n2 n3 nk nh nc nt ns ⊢
    have ne : ∀ {u}, W.isVar u s2 = true → u ≠ v := fun j z => by rw [z, n0] at j; cases j
    have mo : ∀ c, W.isCtx c s2 = true → mapOf W c s3 = mapOf W c s2 := fun c j => map_keeps (i2.maps c j) nh (by rw [(nc c).2 j nofun])
    have nw : now W s3 = now W s2 := by
      funext u; unfold now; rw [ns]; cases z : (W.ts s2).context with
      | none => rfl
      | some c => show mapOf W c s3 u = mapOf W c s2 u; rw [mo c (i2.cur c z)]
    refine ⟨⟨fun c z => (nc c).1.trans (i2.cur c (by rw [← ns]; exact z)), fun c j => ?_, fun c p j z => ?_, fun u j => ?_, fun u y j va z => ?_, fun u j n z => ?_⟩,
      e2.trans ⟨fun c j => ⟨(nc c).1.trans j, by rw [(nc c).2 j nofun], by rw [(nc c).2 j nofun], fun _ u => by rw [mo c j]⟩, fun u j => ⟨(n3 u (ne j)).1.trans j, by rw [(n3 u (ne j)).2 j], by rw [(n3 u (ne j)).2 j], by rw [(n3 u (ne j)).2 j]⟩,
        fun t j => ⟨(nt t).1.trans j, fun _ => (nt t).2 j nofun⟩, by rw [ns], by rw [ns]⟩, ?_, n1, n2⟩
    · rw [(nc c).1] at j; obtain ⟨m, x, y⟩ := i2.maps c j; exact ⟨m, by rw [(nc c).2 j nofun]; exact x, (wf_keeps y nh).1⟩
    · rw [(nc c).1] at j; rw [(nc c).2 j nofun] at z; exact (nc p).1.trans (i2.prev c p j z)
    · by_cases x : u = v
      · rw [x]; exact nk
      · exact i2.keys u (by rw [← (n3 u x).1]; exact j)
    · by_cases x : u = v
      · rw [x, n2] at z; cases z
      · rw [(n3 u x).1] at j; rw [nw]; have e := (n3 u x).2 j; rw [e] at z; exact i2.cache u y j ((valid_iff e ns).1 va) z
    · by_cases x : u = v
      · rw [x, n2] at n; exact absurd rfl n
      · rw [(n3 u x).1] at j; have e := (n3 u x).2 j; rw [e] at n z ⊢; rw [ns] at z ⊢; exact i2.past u j n z
    · cases q : W.isVar v s with
      | false => rfl
      | true => have := (e2.var v q).1; rw [n0] at this; cases this

/-- The meaning of the functions, for each outside that is Sane and each state for which Inv holds; both have an instance, the world of the difftest (CoreLibs/Cvar/Real). -/
structure Deep (F : Fns) : Prop where
  /-- get() gives the value in the mapping of the current context, else the argument, else the default of the variable, whatever the cache has; it changes nothing that a program can see. -/
  get : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s v d, Sane W h K → Inv W h K s → W.isVar v s = true →
    ∃ s', Gives (F.varGet W v d) s (.ok (answer W s v d), s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.ts s' = W.ts s ∧ now W s' = now W s
  /-- The same call with the cache emptied before gives the same value: the cache is not seen. -/
  noCache : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s v d, Sane W h K → Inv W h K s → W.isVar v s = true →
    ∃ r s1 s2, Gives (F.varGet W v d) s (.ok r, s1) ∧ Gives (F.varGet W v d) (W.putVar v { W.var v s with cached := none } s) (.ok r, s2)
  /-- set(): this variable has the value in this context; the other variables and the other contexts are as before. The token is a new one, with the old value. -/
  set : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s v x, Sane W h K → Inv W h K s → W.isVar v s = true →
    ∃ t s', Gives (F.varSet W v x) s (.ok t, s') ∧ Stored W h K none (fun u => if u = v then some x else now W s u) s s' ∧ W.isTok t s = false ∧ W.isTok t s' = true ∧ ∀ c, (W.ts s').context = some c → W.tok t s' = ⟨c, v, now W s v, false⟩
  /-- reset() with a token that is right: the old value is back, or the variable has no value again, and the token counts as used. -/
  reset : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s v t, Sane W h K → Inv W h K s → W.isVar v s = true → W.isTok t s = true → (W.tok t s).used = false → (W.tok t s).var = v → (W.ts s).context = some (W.tok t s).ctx →
    ((W.tok t s).old = none → now W s v ≠ none) → ∃ s', Gives (F.varReset W v t) s (.ok (), s') ∧ Stored W h K (some t) (fun u => if u = v then (W.tok t s).old else now W s u) s s' ∧ W.tok t s' = { W.tok t s with used := true }
  /-- set() and then reset() with its token: each variable has the value of before. -/
  back : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s v x t s1, Sane W h K → Inv W h K s → W.isVar v s = true → Gives (F.varSet W v x) s (.ok t, s1) →
    ∃ s2, Gives (F.varReset W v t) s1 (.ok (), s2) ∧ Inv W h K s2 ∧ (∀ u, K u → now W s2 u = now W s u) ∧ (W.tok t s2).used = true
  copy : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s c, Sane W h K → Inv W h K s → W.isCtx c s = true → ∃ c' s', Gives (F.copy W c) s (.ok c', s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.ts s' = W.ts s ∧
    W.isCtx c' s = false ∧ W.isCtx c' s' = true ∧ (W.ctx c' s').entered = false ∧ ∀ v, mapOf W c' s' v = mapOf W c s v
  current : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s, Sane W h K → Inv W h K s → ∃ c s', Gives (F.current W) s (.ok c, s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ (∀ v, now W s' v = now W s v) ∧ (W.ts s').context = some c ∧
    ((W.ts s).context = none → W.isCtx c s = false) ∧ ∀ c0, (W.ts s).context = some c0 → c = c0 ∧ s' = s
  enter : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s c, Sane W h K → Inv W h K s → W.isCtx c s = true → (W.ctx c s).entered = false → (W.ts s).ver + 1 < 2 ^ 64 → ∃ s', Gives (F.enter W c) s (.ok (), s') ∧ Inv W h K s' ∧
    W.ts s' = ⟨(W.ts s).id, some c, (W.ts s).ver + 1⟩ ∧ W.ctx c s' = ⟨(W.ctx c s).vars, (W.ts s).context, true⟩ ∧
    (∀ o, W.isCtx o s = true → W.isCtx o s' = true ∧ (o ≠ c → W.ctx o s' = W.ctx o s) ∧ mapOf W o s' = mapOf W o s) ∧ VarStay W s s' ∧ Stay W.isTok W.tok s s'
  exit : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s c, Sane W h K → Inv W h K s → (W.ctx c s).entered = true → (W.ts s).context = some c → (W.ts s).ver + 1 < 2 ^ 64 → ∃ s', Gives (F.exit W c) s (.ok (), s') ∧ Inv W h K s' ∧
    W.ts s' = ⟨(W.ts s).id, (W.ctx c s).prev, (W.ts s).ver + 1⟩ ∧ W.ctx c s' = ⟨(W.ctx c s).vars, none, false⟩ ∧
    (∀ o, W.isCtx o s = true → W.isCtx o s' = true ∧ (o ≠ c → W.ctx o s' = W.ctx o s) ∧ mapOf W o s' = mapOf W o s) ∧ VarStay W s s' ∧ Stay W.isTok W.tok s s'
  run : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s c f rest kw, Sane W h K → Inv W h K s → W.isCtx c s = true → (W.ctx c s).entered = false → (W.ts s).ver + 1 < 2 ^ 64 →
    ∃ s1, Inv W h K s1 ∧ (W.ts s1).context = some c ∧ W.ctx c s1 = ⟨(W.ctx c s).vars, (W.ts s).context, true⟩ ∧ (∀ o, W.isCtx o s = true → mapOf W o s1 = mapOf W o s) ∧
      ∀ r s2, W.call f rest kw s1 = (r, s2) → Inv W h K s2 → (W.ts s2).context = some c → (W.ctx c s2).entered = true → (W.ctx c s2).prev = (W.ts s).context → (W.ts s2).ver + 1 < 2 ^ 64 →
      ∃ s3, Gives (F.run W c (f :: rest) kw) s (match r with | .ok x => (.ok x, s3) | .error e => (.error (.out e), s3)) ∧ Inv W h K s3 ∧ (W.ts s3).context = (W.ts s).context ∧ (W.ctx c s3).entered = false ∧
        ∀ o, W.isCtx o s2 = true → mapOf W o s3 = mapOf W o s2
  newVar : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s n d, Sane W h K → Inv W h K s → W.isStr n s = true → (∃ e s', (W.H.hash n (W.memVar s).2) = (.error e, s') ∧ Gives (F.newVar W n d) s (.error (.out e), s') ∧ Inv W h K s') ∨
    ∃ v s' hv, Gives (F.newVar W n d) s (.ok v, s') ∧ Inv W h K s' ∧ Else W none none s s' ∧ W.isVar v s = false ∧ W.isVar v s' = true ∧ W.var v s' = ⟨n, d, none, 0, 0, hv⟩
theorem deep : Deep fns where
  get _ _ _ _ _ d a i j := get_does a i d j
  noCache W h K s v d a i j := by
    obtain ⟨s1, g1, _⟩ := get_does a i d j
    obtain ⟨i2, e2, n2, j2, _, _⟩ := forget_does a i j
    obtain ⟨s2, g2, _⟩ := get_does a i2 d j2
    refine ⟨_, s1, s2, g1, ?_⟩
    have : answer W (W.putVar v { W.var v s with cached := none } s) v d = answer W s v d := by unfold answer; rw [n2, (e2.var v j).2.2.1]
    rw [← this]; exact g2
  set _ _ _ _ _ _ a i j := varSet_does a i j
  reset _ _ _ _ _ _ a i j jt fr own here there := reset_does a i j jt fr own here there
  back W h K s v x t s1 a i j g := by
    obtain ⟨t', s', g', ⟨i1, n1, c, cu, e1, _, _⟩, _, jt, tk⟩ := varSet_does a i (x := x) j
    cases gives_one g g'
    have tk := tk c cu
    have kv := i.keys v j
    obtain ⟨s2, g2, ⟨i2, n2, _⟩, u⟩ := reset_does a i1 (e1.var v j).1 jt (by rw [tk]) (by rw [tk]) (by rw [tk]; exact cu) (fun _ => by rw [n1 v kv]; dsimp only; rw [ite_eq_left rfl]; nofun)
    refine ⟨s2, g2, i2, fun u ku => ?_, by rw [u]⟩
    rw [n2 u ku, tk]; dsimp only
    by_cases z : u = v
    · rw [ite_eq_left z, z]
    · rw [ite_eq_right z, n1 u ku]; dsimp only; rw [ite_eq_right z]
  copy _ _ _ _ _ a i j := by
    obtain ⟨c', s', g, r⟩ := copy_does a i j
    refine ⟨c', s', ?_, r⟩
    suffices Does (copy_ _ _) _ fun y => y = (.ok c', s') by obtain ⟨_, x, rfl⟩ := this; exact x
    exact does_check j ⟨_, g, rfl⟩
  current _ _ _ _ a i := current_does a i
  enter _ _ _ _ _ a i j o f := enter_does a i j o f
  exit _ _ _ _ _ a i j o f := exit_does a i j o f
  run _ _ _ _ _ _ _ _ a i j o f := run_does a i j o f
  newVar _ _ _ _ _ _ a i j := newVar_does a i j
end PyLean.CoreLibs.Cvar
