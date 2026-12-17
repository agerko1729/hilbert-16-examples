import Quartic75.Exterior.PEPanelEllipseTail
import Quartic75.Exterior.PEPanel
import Quartic75.Exterior.PEScoreBase

/-! # Stable recovery of the ellipse power ratio -/
namespace PeakEarly.Verify.Ell
noncomputable section
open Quartic75
set_option autoImplicit false
local notation "m" => Chart.m

private theorem reciprocal {x y : ℝ} (hx : 1/10^10 ≤ x) (he : |x-y| ≤ tol) :
    |x⁻¹| ≤ 10^10 ∧ |x⁻¹-y⁻¹| ≤ 1/10^80 := by
  have hy : 1/10^11 ≤ y := by
    unfold tol at he
    linarith only [hx,(abs_le.mp he).2]
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have yp : 0 < y := lt_of_lt_of_le (by norm_num) hy
  constructor
  · rw [abs_of_pos (inv_pos.mpr xp),←one_div,div_le_iff₀ xp]
    linarith only [hx]
  · have ha : 1/10^21 ≤ x*y := by
      linarith only [mul_le_mul hx hy (by norm_num) xp.le]
    rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos xp yp),
      abs_sub_comm y,div_le_iff₀ (mul_pos xp yp)]
    unfold tol at he
    linarith only [ha,he]

theorem ratio_error {F R : ℝ} (h : Good F) (hr : Ratio F R) :
    |R| ≤ 10^10 ∧ |R-(Yp/Z F)^m| ≤ 1/10^80 := by
  have hp := div_pos (pos Yp_mem) h.Zp
  rcases hr with ⟨hz,jf,v,p,hj,rfl⟩ | ⟨hz,rfl⟩
  · have ho : (ratioC F).ordered := ⟨show 1/20 ≤ Z F by linarith only [(Z_mem h).1],hz⟩
    have hm := p.marker ho
    have he : (ratioC F).phase 1 = ((Yp/Z F)^m)⁻¹ := by
      change 1*((Yp+(Z F-Yp)*0)/(Yp+(Z F-Yp)*1))^(-m) = _
      rw [one_mul,mul_zero,add_zero,mul_one,show Yp+(Z F-Yp)=Z F by ring,Real.rpow_neg hp.le]
    rw [he] at hm
    simpa only [inv_inv] using reciprocal hj hm
  · refine ⟨by norm_num,?_⟩
    rw [zero_sub,abs_neg,abs_of_pos (Real.rpow_pos_of_pos hp m)]
    exact decay hp.le ((div_le_iff₀ h.Zp).mpr (by linarith only [hz,h.Zp]))

end
end PeakEarly.Verify.Ell
