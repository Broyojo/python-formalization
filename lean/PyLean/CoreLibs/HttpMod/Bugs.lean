import PyLean.CoreLibs.HttpMod.ConnWrong
import PyLean.CoreLibs.HttpMod.RespWrong

/-! Statements that do not hold; each is refuted by a run in the small outside. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- The chunk that `_send_output` makes of an item whose buffer has `n` bytes has the size `n`, if `b'' + item` is these bytes. -/
def ChunkSizeIsBytes : Prop := ∀ (ω U : Type) (W : World ω U) (u : U) (n : Nat) (v : V U) (s s' : CS ω U), W.nbytes u = some n → (∀ e b e', W.raw u e = (.ok b, e') → b.length = n) → frame W (.other u) s = (.ok v, s') →
  ∃ b, b.length = n ∧ v = .bytes (hexText n ++ [13, 10] ++ b ++ [13, 10])
theorem chunkSizeIsBytes_refuted : ¬ ChunkSizeIsBytes := fun h => by
  have run : frame T (.other 22) (cs0) = (.ok (.bytes (hexText 2 ++ [13, 10] ++ [65, 66, 67, 68] ++ [13, 10])), (frame T (.other 22) (cs0)).2) := rfl
  obtain ⟨b, h1, h2⟩ := h Sm Nat T 22 4 _ _ _ rfl (fun e b e' g => by
    unfold T op at g; dsimp only at g; split at g <;> cases g; rfl) run
  injection h2 with h2
  have := congrArg (List.take 1) h2
  revert this; simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by decide +kernel), List.take_append_of_le_length (by decide +kernel)]; decide +kernel

/-- If `_get_chunk_left` tells a chunk of `n` bytes, and `_safe_read(n)` raises an IncompleteRead with the bytes `b`, then `read()` raises one with `b` too. -/
def ShortChunkKept : Prop := ∀ (ω U : Type) (W : World ω U) (s s1 s2 : RS ω U) (n : Nat) (b : Bytes) (x : Option Int), s.r.fp ≠ none → s.r.chunked = some true → s.r.method ≠ some (cs "HEAD") → getChunkLeft W s = (.ok (some (n : Int)), s1) → safeRead W n s1 = (.error (.incomplete b x), s2) →
  ∃ y s3, readR W none s = (.error (.incomplete b y), s3)
theorem shortChunkKept_refuted : ¬ ShortChunkKept := fun h => by
  let s := rs0 [cs "3\r\n", cs "c"] chunky
  obtain ⟨y, s3, g⟩ := h Sm Nat T s (getChunkLeft T s).2 (safeRead T 3 (getChunkLeft T s).2).2 3 (cs "c") (some 2) (by decide) rfl (by decide)
    (Prod.ext (by have : valOf (getChunkLeft T s).1 = some (some 3) := by decide +kernel
                  revert this; cases (getChunkLeft T s).1 <;> simp [valOf]) rfl)
    (Prod.ext (by have : excOf (safeRead T 3 (getChunkLeft T s).2).1 = some (.incomplete (cs "c") (some 2)) := by decide +kernel
                  revert this; cases (safeRead T 3 (getChunkLeft T s).2).1 <;> simp [excOf]) rfl)
  have k : excOf (readR T none s).1 = some (.incomplete [] none) := by decide +kernel
  rw [g] at k; simp only [excOf, Option.some.injEq, Exc.incomplete.injEq] at k
  exact absurd k.1 (by decide)

/-- If `print` never raises, a debug level does not make the framing of a body fail. -/
def DebugOnlyPrints : Prop := ∀ (ω U : Type) (W : World ω U) (m : PStr) (body : V U) (s s' : CS ω U) (c : Bool) (n : Int), (∀ t e, (W.print t e).1 = .ok ()) → framed W m body [] false s = (.ok c, s') →
  ∃ s2, framed W m body [] false { s with c := { s.c with debug := n } } = (.ok c, s2)
theorem debugOnlyPrints_refuted : ¬ DebugOnlyPrints := fun h => by
  -- an outside in which no call fails
  let W : World Sm Nat := { T with print := fun _ e => (.ok (), e) }
  obtain ⟨s2, g⟩ := h Sm Nat W G (.other 26) (st0) (framed W G (.other 26) [] false (st0)).2 true 1 (fun _ _ => rfl)
    (Prod.ext (by have : valOf (framed W G (.other 26) [] false (st0)).1 = some true := by decide +kernel
                  revert this; cases (framed W G (.other 26) [] false (st0)).1 <;> simp [valOf]) rfl)
  have k : valOf (framed W G (.other 26) [] false { (st0) with c := { (st0).c with debug := 1 } }).1 = none := by decide +kernel
  rw [g] at k; cases k

/-- The Host header that `set_tunnel` adds is the host, in brackets if it has a ':', and the port. -/
def TunnelHostBrackets : Prop := ∀ (ω U : Type) (W : World ω U) (host e : PStr) (port : Int) (x : ω) (s s' : CS ω U), W.idna host s.ext = (.ok e, x) → host.head? ≠ some 91 → setTunnel W host (some port) [] s = (.ok (), s') →
  s'.c.tunnelHeaders = [(cs "Host", .str (wrap6 e ++ cs ":" ++ intText port))]
theorem tunnelHostBrackets_refuted : ¬ TunnelHostBrackets := fun h => by
  have g := h Sm Nat T (cs "::1") (cs "::1!") 443 _ cold (setTunnel T (cs "::1") (some 443) [] cold).2 (Prod.ext rfl rfl) (by decide)
    (Prod.ext (by have : valOf (setTunnel T (cs "::1") (some 443) [] cold).1 = some () := by decide +kernel
                  revert this; cases (setTunnel T (cs "::1") (some 443) [] cold).1 <;> simp [valOf]) rfl)
  revert g; decide +kernel

end PyLean.CoreLibs.HttpMod
