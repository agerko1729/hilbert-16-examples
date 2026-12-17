import Quartic75.Full.FOSizeBase

namespace Full75.Table.Label
open Level MidChord CertReal
noncomputable section
set_option autoImplicit false
variable {T : Table.Label}

structure Sized (T : Table.Label) : Prop where
  b : wt T.b ≤ 10000*S
  V : 10^20*wt T.V ≤ S
  ρ : 10^20*wt T.ρ ≤ S
  β : wt T.β ≤ 1*S
  V₀ : 10^320*Poly.wt (atT T.V 0) ≤ S
  V₁ : 10^320*Poly.wt (atT (dy T.V) 0) ≤ S
  β₀ : 10^41*Poly.wt (atT T.β 0) ≤ S
  β₁ : 10^41*Poly.wt (atT (dy T.β) 0) ≤ S
  ρlo : S ≤ 10^22*((atT T.ρ 0).headD 0-Poly.wt (atT T.ρ 0).tail)

theorem Sized.bound (h : T.Sized) : LabelBound T.real := by
  have hz : |(0:ℝ)| ≤ 1 := by norm_num
  refine ⟨?_,major_D h.V hz,major_D h.ρ hz,?_⟩
  · exact major_N (N:=10000) h.b hz
  · simpa only [Nat.cast_one,Label.real] using major_N (N:=1) h.β hz

theorem Sized.valid (h : T.Sized) : T.real.Valid := by
  have hb := h.bound
  refine ⟨label_smooth _,label_smooth _,label_smooth _,label_smooth _,?_,?_,?_,?_,?_⟩
  · intro w hw
    rw [show (10:ℝ)^4 = 10000 by norm_num]
    exact hb.b.real_size (dom_wide hw)
  · exact fun _ hw => size_at (dom_wide hw) h.V₀ h.V₁
  · exact fun _ hw => hb.ρ.real_size (dom_wide hw)
  · exact fun _ hw => lower_at (dom_wide hw) h.ρlo
  · exact fun _ hw => size_at (dom_wide hw) h.β₀ h.β₁

end
end Full75.Table.Label

