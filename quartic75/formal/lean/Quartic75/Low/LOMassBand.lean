import Quartic75.Low.LOMass
import Quartic75.Low.LOEnd

/-! # Density estimates at the actual wall contacts -/
namespace LowChord
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem window_u (hf : Window F) :
    -14717/10^6 ≤ X true (x false F) ∧ X true (x false F) ≤ -14710/10^6 ∧
      935914/10^6 ≤ X true (x true F) ∧ X true (x true F) ≤ 935918/10^6 := by
  have h := (Bounds.XF true (Bounds.stripF (hf.mem false))).range (-14717) (-14710) (10^6)
    (by decide +kernel)
  have k := (Bounds.XF true (Bounds.stripF (hf.mem true))).range 935914 935918 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

theorem Window.u_bound (hf : Window F) :
    0 ≤ axisMass D true F ∧ axisMass D true F ≤ 3 ∧
      |axisMass A true F - axisMass D true F| ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := window_u hf
  unfold axisMass
  exact Mid.u_bound (by linarith only [hf.2])
    ⟨by linarith only [ha],by linarith only [hb]⟩
    ⟨by linarith only [hc],by linarith only [hd]⟩

theorem Window.w_bound (hf : Window F) (ht : Real.exp F ≤ 3/1000) :
    |axisMass D false F - (∫ s in X false (x false F)..X false (x true F), Mid.W₀ s)| ≤ 1 ∧
      |axisMass A false F - axisMass D false F| ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := window_w hf
  unfold axisMass
  exact Mid.w_bound ht (by linarith only [ha]) (by linarith only [hd]) (by linarith only [hb,hc])

end
end LowChord
