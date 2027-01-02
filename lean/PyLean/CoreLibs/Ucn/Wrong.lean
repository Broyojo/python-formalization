import PyLean.CoreLibs.Ucn.Proofs

/-! Wrong functions that the laws refute. -/

namespace PyLean.CoreLibs.Ucn
set_option maxRecDepth 40000

/-- The class is the tens of a number below 1000, and the byte for the quick check is what is left of it above 1000. -/
def T0 : Table := ⟨fun c => c % 1000 / 10, fun c => c / 1000⟩
/-- NFC MAYBE and NO, and NFD NO -/
def maybe : Nat := 16000
def no : Nat := 32000
def W0 : Forms := fun nfc _ k s => .ok (if nfc then 7 :: s else if k then s else s ++ [8])
/-- The older database gives something else. -/
def W2 : Forms := fun _ o _ s => .ok (if o = .ucd320 then s else 9 :: s)
def W1 : Forms := fun _ _ _ _ => .error ("MemoryError", "")
def R0 : List Reindex := [⟨5, 2, 0⟩, ⟨10, 0, 3⟩, ⟨20, 3, 4⟩]
theorem order0 : InOrder R0 := by unfold InOrder; decide +kernel
abbrev F0 : Fns := fns
/-- A statement with two sides of which one is true and the other false -/
theorem sides {p q : Prop} (h : p ↔ q) (k : ¬ (p ↔ q)) : False := k h
theorem insertion_wrong1 : ¬ Law { F0 with insertion := fun T d a b => d } := fun q => absurd (q.insertion T0 [5] [39, 20, 31] [1]) (by decide +kernel)
theorem insertion_wrong2 : ¬ Law { F0 with insertion := fun T d a b => Ucn.insertion T d a (b + 1) } := fun q => absurd (q.insertion T0 [5] [39, 20, 31] [1]) (by decide +kernel)
theorem insertion_wrong3 : ¬ Law { F0 with insertion := fun T d a b => Ucn.insertion T d 0 b } := fun q => absurd (q.insertion T0 [55] [39, 20, 31] [1]) (by decide +kernel)
theorem insertion_wrong4 : ¬ Law { F0 with insertion := fun T d a b => let s := Ucn.insertion T d a b; if s = [5, 39, 31, 1] then [5, 31, 39, 1] else s } := fun q => absurd (q.insertion T0 [5] [39, 31] [1]) (by decide +kernel)
theorem insertion_wrong5 : ¬ Law { F0 with insertion := fun T d a b => place T a d (a + 1) } := fun q => absurd (q.insertion T0 [5] [39, 20, 10] [1]) (by decide +kernel)
theorem findIndex_wrong1 : ¬ Law { F0 with findIndex := fun l c => Ucn.findIndex (l.map fun r => { r with count := r.count - 1 }) c } := fun q => absurd (q.found R0 7 ⟨5, 2, 0⟩ order0 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem findIndex_wrong2 : ¬ Law { F0 with findIndex := fun l c => match l.find? fun r => r.start ≤ c ∧ c ≤ r.start + r.count with | some r => r.index | none => -1 } := fun q => absurd (q.found R0 22 ⟨20, 3, 4⟩ order0 (by decide) (by decide) (by decide)) (by decide +kernel)
theorem findIndex_wrong3 : ¬ Law { F0 with findIndex := fun l c => if l.any (fun r => r.start ≤ c) then max 0 (Ucn.findIndex l c) else -1 } := fun q => absurd (q.notFound R0 8 order0 (by decide)) (by decide +kernel)
theorem findIndex_wrong4 : ¬ Law { F0 with findIndex := fun l c => match l.find? fun r => r.start ≤ c ∧ c ≤ r.start + r.count with | some r => (r.index + (c - r.start) : Nat) | none => -1 } := fun q => absurd (q.notFound R0 0 order0 (by decide)) (by decide +kernel)
theorem quickcheck_wrong1 : ¬ Law { F0 with quickcheck := fun T o s n k y => Ucn.quickcheck T false s n k y } := fun q => absurd (q.quickOlder T0 [200] true true true) (by decide +kernel)
theorem quickcheck_wrong2 : ¬ Law { F0 with quickcheck := fun T o s n k y => if o then 1 else quickLoop T (bits n k) y s 0 0 } := fun q => absurd (q.quickAscii T0 [20, 10] true true true (by unfold Ascii; decide)) (by decide +kernel)
theorem quickcheck_wrong3 : ¬ Law { F0 with quickcheck := fun T o s n k y => Ucn.quickcheck T o s n (!k) y } := fun q => sides (q.quickAll T0 [no] true false (by unfold Ascii; decide)).1 (fun h => absurd (h.2 (.inr ⟨no, by decide, by decide⟩)) (by decide +kernel))
theorem quickcheck_wrong4 : ¬ Law { F0 with quickcheck := fun T o s n k y => if Ucn.quickcheck T o s n k y = 2 then 2 else 0 } := fun q => sides (q.quickAll T0 [maybe] true false (by unfold Ascii; decide)).2.1 (fun h => absurd (h.2 ⟨fun ⟨i, a, b, h, _, g, n, _⟩ => by rcases i with _ | i; exact absurd h (by decide); simp at g, by decide, maybe, by decide, by decide⟩) (by decide +kernel))
theorem quickcheck_wrong5 : ¬ Law { F0 with quickcheck := fun T o s n k y => Ucn.quickcheck T o s (!n) k y } := fun q => sides (q.quickYes T0 [maybe] true false (by unfold Ascii; decide)).1 (fun h => absurd ((h.1 (by decide +kernel)).2 maybe (by decide)) (by decide +kernel))
theorem isNormalized_wrong1 : ¬ Law { F0 with isNormalized := fun T W o f s => if f ∈ ["NFC", "NFKC", "NFD", "NFKD"] then Ucn.isNormalized T W o f s else .error "ValueError" "invalid normalization form" } := fun q => absurd (q.emptyIs T0 W0 .module "x") (by decide +kernel)
theorem isNormalized_wrong2 : ¬ Law { F0 with isNormalized := fun T W o f s => .bool (Ucn.quickcheck T o.older s true false false == 0 || true) } := fun q => absurd (q.isNormalized T0 W0 .ucd320 "NFC" true false [65] (by decide) rfl) (by decide +kernel)
theorem isNormalized_wrong3 : ¬ Law { F0 with isNormalized := fun T W o f s => Ucn.isNormalized T (fun n o _ => W n o false) o f s } := fun q => absurd (q.isNormalized T0 W0 .ucd320 "NFKD" false true [65] (by decide) rfl) (by decide +kernel)
theorem isNormalized_wrong4 : ¬ Law { F0 with isNormalized := fun T W o f s => match Ucn.isNormalized T W o f s with | .error "MemoryError" _ => .bool false | x => x } := fun q => absurd (q.isNormalized T0 W1 .ucd320 "NFD" false false [65] (by decide) rfl) (by decide +kernel)
theorem isNormalized_wrong5 : ¬ Law { F0 with isNormalized := fun T W o f s => Ucn.isNormalized T W o (if f = "nfc" then "NFC" else f) s } := fun q => absurd (q.otherIs T0 W0 .module "nfc" [65] (by decide) (by decide)) (by decide +kernel)
theorem normalize_wrong1 : ¬ Law { F0 with normalize := fun T W o f s => if f ∈ ["NFC", "NFKC", "NFD", "NFKD"] then Ucn.normalize T W o f s else .error "ValueError" "invalid normalization form" } := fun q => absurd (q.emptyNormalize T0 W0 .module "x") (by decide +kernel)
theorem normalize_wrong2 : ¬ Law { F0 with normalize := fun T W o f s => Ucn.normalize T W .ucd320 f s } := fun q => absurd (q.normalize T0 W0 .module "NFC" true false [65] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong3 : ¬ Law { F0 with normalize := fun T W o f s => Ucn.normalize T (fun n o k => W (!n) o k) o f s } := fun q => absurd (q.normalize T0 W0 .ucd320 "NFC" true false [65] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong4 : ¬ Law { F0 with normalize := fun T W o f s => Ucn.normalize T (fun n o _ => W n o false) o f s } := fun q => absurd (q.normalize T0 W0 .ucd320 "NFKD" false true [65] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong5 : ¬ Law { F0 with normalize := fun T W o f s => match Ucn.normalize T W o f s with | .error "MemoryError" _ => .input | x => x } := fun q => absurd (q.normalize T0 W1 .ucd320 "NFC" true false [65] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong6 : ¬ Law { F0 with normalize := fun T W o f s => if f.startsWith "NFKC" then Ucn.normalize T W o "NFKC" s else Ucn.normalize T W o f s } := fun q => absurd (q.otherNormalize T0 W0 .module "NFKCD" [65] (by decide) (by decide)) (by decide +kernel)
theorem isNormalized_wrong6 : ¬ Law { F0 with isNormalized := fun T W o f s => Ucn.isNormalized T (fun n _ k => W n .module k) o f s } := fun q => absurd (q.isNormalized T0 W2 .ucd320 "NFC" true false [200] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong7 : ¬ Law { F0 with normalize := fun T W o f s => Ucn.normalize T (fun n _ k => W n .module k) o f s } := fun q => absurd (q.normalize T0 W2 .ucd320 "NFC" true false [200] (by decide) rfl) (by decide +kernel)
theorem normalize_wrong8 : ¬ Law { F0 with normalize := fun T W o f s => Ucn.normalize T (fun n _ k => W n .null k) o f s } := fun q => absurd (q.normalize T0 W2 .ucd320 "NFC" true false [200] (by decide) rfl) (by decide +kernel)

end PyLean.CoreLibs.Ucn
