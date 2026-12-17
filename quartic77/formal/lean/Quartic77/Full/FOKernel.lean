import Quartic77.Full.FOData

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

/-- The pole pair on the two projective charts of the circle. -/
def kernel (β ρ t : ℝ) := ρ/((t-β)^2+ρ^2)+ρ/((1+β*t)^2+ρ^2*t^2)

variable {β ρ t : ℝ}

private lemma kd_pos (hb : |β| < 1) (ht : t ∈ Icc (-1:ℝ) 1) : 0 < 1+β*t := by
  have hh : |β*t| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ht)).trans_lt hb
  linarith only [(abs_lt.mp hh).1]

theorem continuousOn_kernel (hb : |β| < 1) (hr : 0 < ρ) : ContinuousOn (kernel β ρ) (Icc (-1:ℝ) 1) := by
  intro t ht
  have hp := kd_pos hb ht
  have h₁ : (t-β)^2+ρ^2 ≠ 0 := by positivity
  have h₂ : (1+β*t)^2+ρ^2*t^2 ≠ 0 := by positivity
  unfold kernel
  fun_prop

private def prim (β ρ t : ℝ) := Real.arctan ((t-β)/ρ)+Real.arctan (ρ*t/(1+β*t))

private lemma kernel_prim (hb : |β| < 1) (hr : 0 < ρ) (ht : t ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (prim β ρ) (kernel β ρ t) t := by
  have hp := kd_pos hb ht
  have hd := hasDerivAt_id' t
  have ha := ((hd.sub_const β).div_const ρ).arctan
  have hg := ((hd.const_mul ρ).div ((hd.const_mul β).const_add 1) hp.ne').arctan
  apply (ha.add hg).congr_deriv
  unfold kernel
  dsimp
  apply congrArg₂ (· + ·)
  · field_simp
    ring
  · have hq : 0 < 1+t*β := by rwa [mul_comm]
    field_simp
    ring

theorem kernel_eq (hb : |β| < 1) (hr : 0 < ρ) :
    (∫ t in (-1:ℝ)..1, kernel β ρ t) = Real.pi := by
  have h : (-1:ℝ) ≤ 1 := by norm_num
  have hc := (continuousOn_kernel hb hr).intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => kernel_prim hb hr (by rwa [uIcc_of_le h] at ht)) hc]
  have hx : 0 < 1+β := by linarith only [(abs_lt.mp hb).1]
  have hy : 0 < 1-β := by linarith only [(abs_lt.mp hb).2]
  have hu := Real.arctan_inv_of_pos (div_pos hx hr)
  have hv := Real.arctan_inv_of_pos (div_pos hy hr)
  rw [inv_div] at hu hv
  unfold prim
  simp only [mul_one,mul_neg,neg_div,Real.arctan_neg,←sub_eq_add_neg]
  rw [show -1-β = -(1+β) by ring,neg_div,Real.arctan_neg]
  linarith only [hu,hv]

#print axioms kernel_eq

end
end Full77
