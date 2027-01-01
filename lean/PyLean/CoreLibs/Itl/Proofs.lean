import PyLean.CoreLibs.Itl.Laws

/-! The functions of Itl do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Itl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Thread)

section
variable {O S : Type} {W : World O S}
theorem works_iff {c : Int × St O S} {fails next : St O S → Prop} : Works c fails next ↔ if c.1 < 0 then fails c.2 else next c.2 := by
  unfold Works
  by_cases h : c.1 < 0
  · have : ¬0 ≤ c.1 := by omega
    simp [h, this]
  · have : 0 ≤ c.1 := by omega
    simp [h, this]
theorem put_iff {i : Nat} {f : Field} {v : Option O} {s u : St O S} : Put i f v s u ↔ u = put i f v s := by
  unfold Put put
  constructor
  · rintro ⟨a, b, c, d, e, f', g⟩
    cases u; cases s; simp only at a b c d e f' g; subst c d e f' g
    congr 1; funext j g
    by_cases h : j = i ∧ g = f
    · rw [ite_eq_left h, h.1, h.2]; exact a
    · rw [ite_eq_right h]; exact b j g (by by_cases k : j = i <;> simp_all)
  · rintro rfl
    refine ⟨by simp, fun j g h => ?_, rfl, rfl, rfl, rfl, rfl⟩
    have : ¬(j = i ∧ g = f) := by rintro ⟨rfl, rfl⟩; simp at h
    simp [this]
theorem said_iff {v : Int} {b : Bool} {t : T} {s : St O S} {next : St O S → Prop} : Said W v b t s next ↔ next (say W v b t s) := by
  unfold Said say; by_cases h : v = 0 <;> simp [h]
theorem off_iff {i : Nat} {v : Int} {n t : T} {s : St O S} {next : St O S → Prop} : Off W i v n t s next ↔ next (clearSys W i v n t s) := by
  unfold Off clearSys; simp only [works_iff]
  by_cases h : (W.num (.clearAttr i n v) s).1 < 0 <;> simp [h]
theorem clears_iff {i : Nat} : ∀ {l : List Field} {s r : St O S}, Clears W i l s r ↔ r = clearAll W i l s
  | [], _, _ => Iff.rfl
  | f :: l, s, r => by
    unfold Clears clearAll
    simp only [put_iff, forall_eq, clears_iff]
    rcases s.imports i f with _ | o <;> simp
theorem boot_iff {t : Thread} {s : St O S} {r} : BootSays W t s r ↔ r = boot_ W t s := by
  unfold BootSays boot_ Then
  simp only [works_iff]
  rcases h0 : W.call (.text (cs "_imp")) s with ⟨_ | n, s1⟩
  · simp
  rcases h1 : W.call (.attrs (cs "name") n) s1 with ⟨_ | a, u⟩
  · simp [h1]
  rcases h2 : W.call (.namespace' a) u with ⟨_ | p, v⟩
  · simp [h1, h2]
  rcases h3 : W.call (.createBuiltin t n p none) v with ⟨_ | m, w⟩
  · simp [h1, h2, h3]
  by_cases h : (W.num (.exec m) w).1 < 0 <;> simp [h1, h2, h3, h]
theorem external_iff {i : Nat} {s : St O S} {r} : ExternalSays W i s r ↔ r = initLibExternal_ W i s := by
  unfold ExternalSays initLibExternal_ Then
  rcases W.call (.method (s.imports i .importlib) (cs "_install_external_importers") []) s with ⟨_ | n, s⟩ <;> simp
theorem zip_iff {t : Thread} {v : Int} {s : St O S} {r} : ZipSays W v s r ↔ r = initZip_ W t v s := by
  unfold ZipSays initZip_ Then
  simp only [works_iff, said_iff]
  rcases W.call (.sysAttr (cs "path_hooks")) s with ⟨_ | n, s⟩
  · simp
  rcases h2 : W.call (.importAttr (cs "zipimport") (cs "zipimporter")) (say W v false (cs "# installing zipimport hook\n") s) with ⟨_ | p, u⟩
  · simp [h2]
  · by_cases h : (W.num (.insert n 0 p) u).1 < 0 <;> simp [h2, h]
theorem lib_iff {t : Thread} {m : O} {s : St O S} {r} : LibSays fns W t m s r ↔ r = initLib_ W t m s := by
  unfold LibSays initLib_ Then
  simp only [works_iff, said_iff, put_iff, forall_eq, fns]
  generalize W.verbose t.interp s.out = v
  rcases W.num (.importFrozen (cs "_frozen_importlib")) (say W v true (cs "import _frozen_importlib # frozen\n") s) with ⟨a, s⟩
  by_cases h : a ≤ 0
  · have : ¬0 < a := by omega
    simp [h, this]
  have h' : 0 < a := by omega
  simp only [h, h', false_imp_iff, true_and, forall_const, ite_false]
  rcases W.call (.addModule (cs "_frozen_importlib")) s with ⟨_ | l, s⟩
  · simp
  rcases h2 : boot_ W t (say W v true (cs "import _imp # builtin\n") (put t.interp .importlib (some l) s)) with ⟨_ | i, u⟩
  · simp [h2]
  by_cases k : (W.num (.setModule (cs "_imp") i) u).1 < 0
  · simp [h2, k]
  · rcases h3 : W.call (.method (some l) (cs "_install") [m, i]) (W.num (.setModule (cs "_imp") i) u).2 with ⟨_ | x, w⟩ <;> simp [h2, k, h3]
theorem initExternal_iff {t : Thread} {s : St O S} {r} : InitExternalSays fns W t s r ↔ r = initExternal_ W t s := by
  unfold InitExternalSays initExternal_
  simp only [fns]
  by_cases h : (initLibExternal_ W t.interp s).1 = 0
  · by_cases k : (initZip_ W t (W.verbose t.interp s.out) (initLibExternal_ W t.interp s).2).1 = 0 <;> simp [h, k]
  · simp [h]
end

theorem law : Law fns where
  boot _ _ _ := boot_iff.2 rfl
  initLib _ _ _ _ := lib_iff.2 rfl
  initLibExternal _ _ _ := external_iff.2 rfl
  init W s := by
    simp only [fns]
    unfold init_
    refine ⟨fun h => by simp [h], fun h => ⟨fun k => by simp [h, k], fun k => by simp [h, k]⟩⟩
  fini _ _ := rfl
  fini2 _ _ := rfl
  initCore W t m s := by
    refine ⟨rfl, fun n h => works_iff.2 ?_⟩
    show if (initLib_ W t m s).1 < 0 then initCore_ W t m n s = (_, (initLib_ W t m s).2) else initCore_ W t m n s = (_, (initLib_ W t m s).2)
    unfold initCore_
    by_cases k : (initLib_ W t m s).1 < 0 <;> simp [h, k]
  isInit i s := by
    show (_ → isInit_ i s = _) ∧ (_ → isInit_ i s = _)
    unfold isInit_
    exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  clearCore _ _ _ := clears_iff.2 rfl
  finiCore _ _ _ := by simp only [off_iff]; rfl
  initZip _ t _ _ := (zip_iff (t := t)).2 rfl
  initExternal _ _ _ := initExternal_iff.2 rfl
  finiExternal _ _ _ := by simp only [off_iff]; rfl

/-! A function with the laws gives the same answers. -/
section
variable {F : Fns} {O S : Type} (q : Law F) (W : World O S)
include q
theorem boot_det (t : Thread) (s : St O S) : F.boot W t s = boot_ W t s := boot_iff.1 (q.boot W t s)
theorem initLib_det (t : Thread) (m : O) (s : St O S) : F.initLib W t m s = initLib_ W t m s := by
  have h := q.initLib W t m s
  unfold LibSays at h; simp only [boot_det q W] at h
  exact lib_iff.1 h
theorem initLibExternal_det (i : Nat) (s : St O S) : F.initLibExternal W i s = initLibExternal_ W i s := external_iff.1 (q.initLibExternal W i s)
theorem init_det (s : St O S) : F.init W s = init_ W s := by
  have a := q.init W s
  have b := law.init W s
  by_cases h : s.inittab = none
  · by_cases k : (W.num .initTable s).1 = 0
    · rw [(a.2 h).2 k]; exact ((b.2 h).2 k).symm
    · rw [(a.2 h).1 k]; exact ((b.2 h).1 k).symm
  · rw [a.1 h]; exact (b.1 h).symm
theorem fini_det (s : St O S) : F.fini W s = fini_ W s := q.fini W s
theorem fini2_det (s : St O S) : F.fini2 W s = fini2_ W s := q.fini2 W s
theorem initCore_det (t : Thread) (m : O) (n : Int) (s : St O S) : F.initCore W t m n s = initCore_ W t m n s := by
  by_cases h : n = 0
  · subst h; exact (q.initCore W t m s).1
  · have a := works_iff.1 ((q.initCore W t m s).2 n h)
    rw [initLib_det q W] at a
    unfold initCore_
    by_cases k : (initLib_ W t m s).1 < 0
    · rw [ite_eq_left k] at a; rw [a]; simp [h, k]
    · rw [ite_eq_right k] at a; rw [a]; simp [h, k]
omit W in
theorem isInit_det (i : Nat) (s : St O S) : F.isInit i s = isInit_ i s := by
  unfold isInit_
  by_cases h : s.imports i .modules = none
  · rw [(q.isInit i s).1 h, ite_eq_left h]
  · rw [(q.isInit i s).2 h, ite_eq_right h]
theorem clearCore_det (i : Nat) (s : St O S) : F.clearCore W i s = clearCore_ W i s := clears_iff.1 (q.clearCore W i s)
theorem finiCore_det (i : Nat) (s : St O S) : F.finiCore W i s = finiCore_ W i s := by
  have h := q.finiCore W i s
  simp only [off_iff, clearCore_det q W] at h; exact h
theorem initZip_det (t : Thread) (v : Int) (s : St O S) : F.initZip W t v s = initZip_ W t v s := zip_iff.1 (q.initZip W t v s)
theorem initExternal_det (t : Thread) (s : St O S) : F.initExternal W t s = initExternal_ W t s := by
  have h := q.initExternal W t s
  unfold InitExternalSays at h; simp only [initLibExternal_det q W, initZip_det q W] at h
  exact initExternal_iff.1 h
theorem finiExternal_det (i : Nat) (s : St O S) : F.finiExternal W i s = finiExternal_ W i s := by
  have h := q.finiExternal W i s
  simp only [off_iff] at h; exact h
end
end PyLean.CoreLibs.Itl
