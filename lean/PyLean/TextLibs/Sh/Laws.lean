import PyLean.TextLibs.Sh.CopySpec
import PyLean.TextLibs.Sh.TreeSpec
import PyLean.TextLibs.Sh.ArchSpec

/-! Laws of Lib/shutil.py that do not speak of its code: what is copied, that a move loses nothing, what `which` finds, and that `rmtree` stays in its tree -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O α β : Type}

theorem tries_of {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} (H : ∀ a s', m s = (.ok a, s') → k a s') (E : ∀ e s', m s = (.error e, s') → h e s') : Tries (m s) k h := by
  rcases x : m s with ⟨e | a, s'⟩
  · rw [tries_error]; exact E e s' x
  · rw [tries_ok]; exact H a s' x
/-- A step that gives a value -/
theorem tries_step {m : M U O α} {s s' : U} {a : α} {k : α → U → Prop} {h : O → U → Prop} (H : m s = (.ok a, s')) (K : k a s') : Tries (m s) k h := by rw [H, tries_ok]; exact K

/-! ### copyfileobj and the copy by the kernel -/

/-- What a world has to be so that `src` is a stream that gives its data in pieces, cut in any way, and `dst` one that takes them: `rest` are the pieces that are still to come, `got` what has been written, and `data` the
bytes of an object. -/
structure Streams (W : World U O) (src dst r w : O) (data : O → T) (rest : U → List T) (got : U → T) : Prop where
  read : ∀ s, W.attr "read" src s = (.ok r, s)
  write : ∀ s, W.attr "write" dst s = (.ok w, s)
  length : ∀ o s, ∃ b, W.truth o s = (.ok b, s) ∧ (b = true ↔ data o ≠ [])
  take : ∀ n s, ∃ b s', W.call "_(_)" [r, n] s = (.ok b, s') ∧ data b = (rest s).headD [] ∧ rest s' = (rest s).tail ∧ got s' = got s
  put : ∀ b s, ∃ x s', W.call "_(_)" [w, b] s = (.ok x, s') ∧ rest s' = rest s ∧ got s' = got s ++ data b
/-- The target has all bytes of the source after what it had, however they are cut into pieces and whatever the length is. -/
theorem copyfileobj_all (W : World U O) (src dst r w : O) (data : O → T) (rest : U → List T) (got : U → T) (h : Streams W src dst r w data rest got) (length : Option O) (n : Nat) (s : U)
    (full : ∀ p ∈ rest s, p ≠ []) (hn : (rest s).length < n) : ∃ s', copyfileobj W n src dst length s = (.ok (), s') ∧ got s' = got s ++ (rest s).flatten := by
  suffices H : Tries (copyfileobj W n src dst length s) (fun _ s' => got s' = got s ++ (rest s).flatten) fun _ _ => False by
    rcases x : copyfileobj W n src dst length s with ⟨e | ⟨⟩, s'⟩
    · rw [x, tries_error] at H; exact H.elim
    · rw [x, tries_ok] at H; exact ⟨s', rfl, H⟩
  unfold copyfileobj; push []
  obtain ⟨b, hb, _⟩ := h.length (length.getD (W.int 0)) s
  refine tries_step hb (tries_step (h.read s) (tries_step (h.write s) ?_))
  generalize (if b = true then length.getD (W.int 0) else bufsize W) = len
  suffices L : ∀ (n : Nat) (s0 : U), (∀ p ∈ rest s0, p ≠ []) → (rest s0).length < n → got s0 ++ (rest s0).flatten = got s ++ (rest s).flatten →
      Tries (whileX W (bufPass W r w len) n () s0) (fun _ s' => got s' = got s ++ (rest s).flatten) fun _ _ => False by
    exact L n s full hn rfl
  intro n
  induction n with
  | zero => intro s0 _ hl; omega
  | succ n ih =>
    intro s0 hf hl he
    unfold whileX; push [bufPass]
    obtain ⟨b, s1, h1, h2, h3, h4⟩ := h.take len s0
    refine tries_step h1 ?_
    obtain ⟨t, ht, ht'⟩ := h.length b s1
    refine tries_step ht ?_
    rcases hr : rest s0 with _ | ⟨p, ps⟩
    · have : t ≠ true := fun x => ht'.1 x (by rw [h2, hr]; rfl)
      rw [ite_eq_right this]; rw [hr] at he; rw [h4, ← he]; simp
    · have : t = true := ht'.2 (by rw [h2, hr]; exact hf p (by rw [hr]; exact List.mem_cons_self))
      rw [ite_eq_left this]
      obtain ⟨x, s2, h5, h6, h7⟩ := h.put b s1
      refine tries_step h5 (ih s2 ?_ ?_ ?_)
      · intro q hq; rw [h6, h3, hr] at hq; exact hf q (by rw [hr]; exact List.mem_cons_of_mem _ hq)
      · rw [h6, h3, hr]; rw [hr] at hl; simpa using hl
      · rw [h6, h7, h3, h4, h2, hr, ← he, hr]; simp
/-- A world for the kernel's `sendfile`: from any offset it sends some bytes, at least one while there are any -/
structure Sends (W : World U O) (src dst a b : O) (file : T) (got : U → T) : Prop where
  source : ∀ s, W.call "_.fileno()" [src] s = (.ok a, s)
  target : ∀ s, W.call "_.fileno()" [dst] s = (.ok b, s)
  size : ∀ s, ∃ n, W.num "_determine_linux_fastcopy_blocksize(_)" [a] s = (.ok n, s)
  send : ∀ (o : Nat) z s, ∃ (k : Nat) (s' : U), W.num "os.sendfile(_, _, _, _)" [b, a, W.int o, z] s = (.ok (k : Int), s') ∧ got s' = got s ++ (file.drop o).take k ∧ (k = 0 ↔ file.length ≤ o) ∧ o + k ≤ max o file.length
/-- `_fastcopy_sendfile` sends the whole file, each byte once, however much the kernel takes at a time. -/
theorem sendfile_all (W : World U O) (src dst a b : O) (file : T) (got : U → T) (h : Sends W src dst a b file got) (n : Nat) (s : U) (hn : file.length < n) :
    ∃ s', sendfile W n src dst s = (.ok (), s') ∧ got s' = got s ++ file := by
  suffices H : Tries (sendfile W n src dst s) (fun _ s' => got s' = got s ++ file) fun _ _ => False by
    rcases x : sendfile W n src dst s with ⟨e | ⟨⟩, s'⟩
    · rw [x, tries_error] at H; exact H.elim
    · rw [x, tries_ok] at H; exact ⟨s', rfl, H⟩
  unfold sendfile filenos; push []
  refine tries_step (h.source s) (tries_step (h.target s) ?_)
  obtain ⟨z, hz⟩ := h.size s
  refine tries_step hz ?_
  suffices L : ∀ (n o : Nat) (s0 : U), o ≤ file.length → file.length - o < n → got s0 = got s ++ file.take o → Tries (whileX W (sendPass W src dst a b z) n (o : Int) s0) (fun _ s' => got s' = got s ++ file) fun _ _ => False by
    exact L n 0 s (Nat.zero_le _) (by omega) (by simp)
  intro n
  induction n with
  | zero => intro o s0 _ hl; omega
  | succ n ih =>
    intro o s0 ho hl he
    unfold whileX; push [sendPass]
    obtain ⟨k, s1, h1, h2, h3, h4⟩ := h.send o (W.int z) s0
    refine tries_step h1 ?_
    by_cases hk : k = 0
    · have := h3.1 hk
      have e : o = file.length := by omega
      subst hk; simp only [Int.natCast_zero, ite_true]
      rw [h2, he, e]; simp
    · rw [ite_eq_right (by omega)]
      have := mt h3.2 hk
      have e := ih (o + k) s1 (by omega) (by omega) (by rw [h2, he, List.append_assoc, List.take_add])
      simpa using e

/-! ### move -/

/-- The world of a move: `Intact` says that the source is as it was, `Done` that all of it is at the target. Only a removal can harm the source, and only of the source; a copy or a `rename` that gives a value has done all,
and one that raises has not harmed the source; and no step takes back what is at the target. -/
structure Moves (W : World U O) (src copy : O) (Intact Done : U → Prop) : Prop where
  call : ∀ n a s, n ≠ "rmtree(_)" → n ≠ "os.unlink(_)" → n ≠ "os.rename(_, _)" → (Intact s → Intact (W.call n a s).2) ∧ (Done s → Done (W.call n a s).2)
  removed : ∀ n a s, Done s → Done (W.call n a s).2
  renamed : ∀ a s, Intact s → match W.call "os.rename(_, _)" a s with | (.ok _, s') => Done s' | (.error _, s') => Intact s'
  copied : ∀ n a s, (n = "os.symlink(_, _)" ∨ n = "copytree(_, _, copy_function=_, symlinks=_)" ∨ (n = "_(_, _)" ∧ a.head? = some copy)) → Intact s → ∀ x s', W.call n a s = (.ok x, s') → Done s'
  truth : ∀ o s, (Intact s → Intact (W.truth o s).2) ∧ (Done s → Done (W.truth o s).2)
  text : ∀ o s, (Intact s → Intact (W.text o s).2) ∧ (Done s → Done (W.text o s).2)
  test : ∀ n a s, (Intact s → Intact (W.test n a s).2) ∧ (Done s → Done (W.test n a s).2)
/-- In whatever way a move ends, the source is as it was or all of it is at the target; and it is there if the move gives a value. So after a copy that failed nothing is removed. -/
theorem move_keeps (W : World U O) (src dst : O) (copy : Option O) (Intact Done : U → Prop) (h : Moves W src (copy.getD (W.glob "copy2")) Intact Done) (s : U) (hs : Intact s) :
    Tries (move W src dst copy s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s' := by
  have C {n : String} {a : List O} {s : U} {k : O → U → Prop} (h1 : n ≠ "rmtree(_)") (h2 : n ≠ "os.unlink(_)") (h3 : n ≠ "os.rename(_, _)") (hi : Intact s) (K : ∀ x s', Intact s' → k x s') :
      Tries (W.call n a s) k fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => K x s' (by have := (h.call n a s h1 h2 h3).1 hi; rwa [e] at this)) fun x s' e => .inl (by have := (h.call n a s h1 h2 h3).1 hi; rwa [e] at this)
  have B {o : O} {s : U} {k : Bool → U → Prop} (hi : Intact s) (K : ∀ x s', Intact s' → k x s') : Tries (W.truth o s) k fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => K x s' (by have := (h.truth o s).1 hi; rwa [e] at this)) fun x s' e => .inl (by have := (h.truth o s).1 hi; rwa [e] at this)
  have X {o : O} {s : U} {k : T → U → Prop} (hi : Intact s) (K : ∀ x s', Intact s' → k x s') : Tries (W.text o s) k fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => K x s' (by have := (h.text o s).1 hi; rwa [e] at this)) fun x s' e => .inl (by have := (h.text o s).1 hi; rwa [e] at this)
  have Y {n : String} {a : List O} {s : U} {k : Bool → U → Prop} (hi : Intact s) (K : ∀ x s', Intact s' → k x s') : Tries (W.test n a s) k fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => K x s' (by have := (h.test n a s).1 hi; rwa [e] at this)) fun x s' e => .inl (by have := (h.test n a s).1 hi; rwa [e] at this)
  have R {n : String} {a : List O} {s : U} (hd : Done s) : Tries (W.call n a s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => by have := h.removed n a s hd; rwa [e] at this) fun x s' e => .inr (by have := h.removed n a s hd; rwa [e] at this)
  have P {n : String} {a : List O} {s : U} {k : O → U → Prop} (h1 : n ≠ "rmtree(_)") (h2 : n ≠ "os.unlink(_)") (h3 : n ≠ "os.rename(_, _)")
      (hc : n = "os.symlink(_, _)" ∨ n = "copytree(_, _, copy_function=_, symlinks=_)" ∨ (n = "_(_, _)" ∧ a.head? = some (copy.getD (W.glob "copy2")))) (hi : Intact s) (K : ∀ x s', Done s' → k x s') :
      Tries (W.call n a s) k fun _ s' => Intact s' ∨ Done s' :=
    tries_of (fun x s' e => K x s' (h.copied n a s hc hi x s' e)) fun x s' e => .inl (by have := (h.call n a s h1 h2 h3).1 hi; rwa [e] at this)
  have G (real : O) (s : U) (hi : Intact s) : Tries (byCopy W src dst real (copy.getD (W.glob "copy2")) s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s' := by
    unfold byCopy; push [Bool.false_eq_true, ite_false, ite_true]
    have locked (s : U) (hi : Intact s) : Tries (W.text src s) (fun a s => Tries (W.text src s) (fun b s => Intact s ∨ Done s) fun _ s => Intact s ∨ Done s) fun _ s => Intact s ∨ Done s := X hi fun _ s hi => X hi fun _ s hi => .inl hi
    have tree (s : U) (hi : Intact s) : Tries (W.call "copytree(_, _, copy_function=_, symlinks=_)" [src, real, copy.getD (W.glob "copy2"), W.bool true] s) (fun _ s => Tries (W.call "rmtree(_)" [src] s) (fun _ s => Done s) fun _ s => Intact s ∨ Done s)
        fun _ s => Intact s ∨ Done s := P (by decide) (by decide) (by decide) (.inr (.inl rfl)) hi fun _ s hd => R hd
    refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
    split
    · exact C (by decide) (by decide) (by decide) hi fun x s hi => P (by decide) (by decide) (by decide) (.inl rfl) hi fun _ s hd => R hd
    · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
      split
      · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
        split
        · exact X hi fun _ s hi => X hi fun _ s hi => .inl hi
        · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
          split
          · exact locked s hi
          · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
            split
            · exact tree s hi
            · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
              split
              · refine Y hi fun b s hi => ?_
                split
                · exact locked s hi
                · exact tree s hi
              · exact tree s hi
      · exact P (by decide) (by decide) (by decide) (.inr (.inr ⟨rfl, rfl⟩)) hi fun _ s hd => R hd
  have N (real : O) (s : U) (hi : Intact s) : Tries (W.call "os.rename(_, _)" [src, real] s) (fun _ s' => Done s') fun e s =>
      if W.isExc "OSError" e = true then Tries (byCopy W src dst real (copy.getD (W.glob "copy2")) s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s' else Intact s ∨ Done s :=
    tries_of (fun x s' e => by have := h.renamed [src, real] s hi; rwa [e] at this) fun x s' e => by
      have : Intact s' := by have := h.renamed [src, real] s hi; rwa [e] at this
      split
      · exact G real s' this
      · exact .inl this
  unfold move; push [Bool.false_eq_true, ite_false, Bool.not_eq_true']
  have inner (s : U) (hi : Intact s) : Tries (W.call "_basename(_)" [src] s) (fun a s => Tries (W.call "os.path.join(_, _)" [dst, a] s) (fun real s => Tries (W.call "os.path.exists(_)" [real] s) (fun b s => Tries (W.truth b s) (fun b s =>
      if b = true then Tries (W.text real s) (fun _ s => Intact s ∨ Done s) fun _ s => Intact s ∨ Done s else Tries (W.call "os.rename(_, _)" [src, real] s) (fun _ s' => Done s') fun e s =>
      if W.isExc "OSError" e = true then Tries (byCopy W src dst real (copy.getD (W.glob "copy2")) s) (fun _ s' => Done s') fun _ s' => Intact s' ∨ Done s' else Intact s ∨ Done s) fun _ s => Intact s ∨ Done s) fun _ s => Intact s ∨ Done s)
      fun _ s => Intact s ∨ Done s) fun _ s => Intact s ∨ Done s := by
    refine C (by decide) (by decide) (by decide) hi fun n s hi => C (by decide) (by decide) (by decide) hi fun real s hi => C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
    split
    · exact X hi fun _ s hi => .inl hi
    · exact N real s hi
  refine C (by decide) (by decide) (by decide) hs fun _ s hi => C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
  split
  · exact N dst s hi
  · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
    split
    · refine C (by decide) (by decide) (by decide) hi fun x s hi => B hi fun b s hi => ?_
      split
      · exact tries_of (fun x s' e => by have := h.renamed [src, dst] s hi; rwa [e] at this) fun x s' e => .inl (by have := h.renamed [src, dst] s hi; rwa [e] at this)
      · exact inner s hi
    · exact inner s hi

/-! ### which -/

/-- A world that does not change, with directories, names and access as functions -/
structure Fixed (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) : Prop where
  norms : ∀ d, W.call "os.path.normcase(_)" [d] s = (.ok (norm d), s)
  joins : ∀ d f, W.call "os.path.join(_, _)" [d, f] s = (.ok (join d f), s)
  goods : ∀ p, ∃ x, W.call "_access_check(_, _)" [p, mode] s = (.ok x, s) ∧ W.truth x s = (.ok (good p), s)
  same : ∀ a b, W.same (norm a) (norm b) = true → ∀ f, good (join a f) = good (join b f)
theorem seek_find (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (d : O) : ∀ files, (seekX (fun (_ : Unit) f => do
    let name ← W.call "os.path.join(_, _)" [d, f]
    if (← asks W "_access_check(_, _)" [name, mode]) = true then return .inr name else return .inl ()) files () : M U O (Option O)) s = (.ok ((files.map (join d)).find? good), s)
  | [] => rfl
  | f :: r => by
    obtain ⟨x, h1, h2⟩ := h.goods (join d f)
    have := seek_find W mode norm join good s h d r
    unfold seekX; simp only [asks, PyLean.CoreLibs.Cli.bind_run, h.joins, h1, h2, List.map_cons, List.find?_cons]
    cases good (join d f)
    · simp only [Bool.false_eq_true, ite_false, PyLean.CoreLibs.Cli.pure_run]; exact this
    · rfl
theorem search_run (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (files seen : List O) (d : O) :
    search W mode files seen d s = (.ok (if seen.any (W.same (norm d)) = true then .inl seen else match (files.map (join d)).find? good with | some p => .inr p | none => .inl (norm d :: seen)), s) := by
  unfold search; simp only [PyLean.CoreLibs.Cli.bind_run, h.norms]
  by_cases c : seen.any (W.same (norm d)) = true
  · rw [ite_eq_left c, ite_eq_left c]; rfl
  · rw [ite_eq_right c, ite_eq_right c, PyLean.CoreLibs.Cli.bind_run, seek_find W mode norm join good s h d files]
    cases (files.map (join d)).find? good <;> rfl
/-- The loop finds the first path in the order of the directories, and in each of the names, that passes the check. That a directory is not searched again does not matter. -/
theorem search_first (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (files : List O) : ∀ (dirs seen : List O),
    (∀ n ∈ seen, ∃ d, n = norm d ∧ (files.map (join d)).find? good = none) → seekX (search W mode files) dirs seen s = (.ok ((dirs.flatMap fun d => files.map (join d)).find? good), s)
  | [], _, _ => rfl
  | d :: r, seen, hs => by
    unfold seekX; simp only [PyLean.CoreLibs.Cli.bind_run, search_run W mode norm join good s h files seen d, List.flatMap_cons, List.find?_append]
    by_cases c : seen.any (W.same (norm d)) = true
    · obtain ⟨n, hn, e⟩ := List.any_eq_true.1 c
      obtain ⟨d', rfl, e'⟩ := hs n hn
      have : (files.map (join d)).find? good = none := by
        rw [List.find?_eq_none] at e' ⊢; intro x hx; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        rw [h.same d d' e f]; exact e' _ (List.mem_map_of_mem hf)
      rw [ite_eq_left c, this, Option.none_or]
      exact search_first W mode norm join good s h files r seen hs
    · rw [ite_eq_right c]
      rcases x : (files.map (join d)).find? good with _ | p
      · rw [Option.none_or]
        refine search_first W mode norm join good s h files r _ fun n hn => ?_
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨d, rfl, x⟩
        · exact hs n hn
      · rfl
/-- `which` gives the first path that passes, or None: for the directories and names that it takes from its arguments. -/
theorem which_first (W : World U O) (cmd mode path dir name pr : O) (bytes : Bool) (dirs files : List O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s)
    (h1 : W.test "isinstance(_, bytes)" [cmd] s = (.ok bytes, s)) (h2 : W.call "os.path.split(_)" [cmd] s = (.ok pr, s)) (h3 : W.pair pr s = (.ok (dir, name), s)) (h4 : dirsOf W bytes dir name mode path s = (.ok (some dirs), s))
    (h5 : filesOf W bytes name mode s = (.ok files, s)) : which W cmd mode path s = (.ok (((dirs.flatMap fun d => files.map (join d)).find? good).getD W.none), s) := by
  unfold which
  simp only [PyLean.CoreLibs.Cli.bind_run, h1, h2, h3, h4, h5, search_first W mode norm join good s h files dirs [] (fun _ h => nomatch h)]; rfl
end
end PyLean.TextLibs.Sh
