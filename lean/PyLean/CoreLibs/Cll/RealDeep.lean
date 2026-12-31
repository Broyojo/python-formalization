import PyLean.CoreLibs.Cll.Deep
import PyLean.CoreLibs.Cll.Wrong

/-! The three laws of Deep in the world of the difftest: c0(), c1(1, 2, k=5) and o.fun(1), where fun is a function of the class -/

namespace PyLean.CoreLibs.Cll.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Cll

theorem noArgs : ∃ s1, Gives (fns.callNoArgs W0 (.c 0)) s0 (.ok (.i 8), s1) := ⟨_, deep.noArgs W0 (.c 0) (.i 8) s0 _ (by decide) (by decide) rfl⟩
theorem slot : ∃ s1, Gives (fns.call W0 (.c 1) (.t 1) (some (.d 0))) s0 (.ok (.val (.i 8)), s1) := ⟨_, deep.slot W0 (.c 1) (.t 1) (some (.d 0)) (.i 8) s0 _ _ (by decide) (by decide) rfl rfl⟩
theorem method : ∃ s1, Gives (fns.methodObjArgs W0 none (some .h) (some (.str "fun")) [.i 1]) s0 (.ok (.i 7), s1) := ⟨_, deep.method W0 .h (.str "fun") [.i 1] (.f 2) (.i 7) _ s0 _ _ _ rfl rfl (by decide) (by decide) rfl⟩
end PyLean.CoreLibs.Cll.Real
