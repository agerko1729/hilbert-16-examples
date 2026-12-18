import Quartic77.Upper.Low.Basic

/-! # The two polynomial fluxes after multiplication by the exponential weight -/
namespace Lower77.Low
open Quartic77.Fixed Set Low77.Fine
open Low77 (H P beta weight)
noncomputable section
set_option autoImplicit false
variable {F z : ℝ} {i : Bool}

def pol (i : Bool) (z : ℝ) := Low77.a i + Low77.b i*z + Low77.c i*z^2+beta i*z^2
def flux (i : Bool) (z : ℝ) := z^2787*H i z

theorem P_eq (i : Bool) (z : ℝ) : P i z = z^2788*pol i z := by
  rw [P,Chart.m_eq,show (2789:ℝ)-1=(2788:ℕ) by norm_num,Real.rpow_natCast]
  rfl

theorem P_has (i : Bool) (hz : 0 < z) : HasDerivAt (P i) (flux i z) z := by
  have ht := Low77.P_der i hz
  rw [Chart.m_eq,show (2789:ℝ)-2=(2787:ℕ) by norm_num,Real.rpow_natCast] at ht
  exact ht

theorem flux_c (i : Bool) : Continuous (flux i) := (continuous_id.pow _).mul (Low77.H_cont i)

theorem flux_eq (i : Bool) (hz : 0 < z) :
    weight F * (H i z/(z^2*kAt F z)) = flux i z := by
  rw [← power F hz,show z^2789=z^2787*z^2 by rw [←pow_add]]
  unfold flux
  have hp := Peak77.Nominal.kAt_pos F z
  field_simp

theorem u_eq (hz : 0 < z) : weight F * uD F z = uAbs F z * flux true z := by
  rw [← flux_eq true hz]
  change weight F * (H true z*uAbs F z/(z^2*kAt F z)) = _
  ring

theorem w_eq (hz : 0 < z) : weight F * wD F z = wAbs F z * flux false z := by
  rw [← flux_eq false hz]
  change weight F * (H false z*wAbs F z/(z^2*kAt F z)) = _
  ring

theorem coeffs (i : Bool) : if i then
    ((11/1000:ℝ) ≤ Low77.a i ∧ Low77.a i ≤ 12/1000) ∧
    (-25/1000 ≤ Low77.b i ∧ Low77.b i ≤ -24/1000) ∧
    (13/1000 ≤ Low77.c i ∧ Low77.c i ≤ 14/1000)
  else
    (46/100 ≤ Low77.a i ∧ Low77.a i ≤ 47/100) ∧
    (43/10 ≤ Low77.b i ∧ Low77.b i ≤ 44/10) ∧
    (99/100 ≤ Low77.c i ∧ Low77.c i ≤ 101/100) := by
  cases i
  · have a := a0F.range 46 47 100 (by decide +kernel)
    have b := a1F.range 43 44 10 (by decide +kernel)
    have c := a2F.range 99 101 100 (by decide +kernel)
    push_cast at a b c
    exact ⟨a,b,c⟩
  · have a := a3F.range 11 12 1000 (by decide +kernel)
    have b := a4F.range (-25) (-24) 1000 (by decide +kernel)
    have c := a5F.range 13 14 1000 (by decide +kernel)
    push_cast at a b c
    exact ⟨a,b,c⟩

theorem HU (hz : z ∈ Icc (0:ℝ) 1) : 30-70*z ≤ H true z ∧ H true z ≤ 34 := by
  obtain ⟨a,b,c⟩ := coeffs true
  rw [Low77.H_eq,Chart.m_eq]
  have hi : z^2 ≤ z := by nlinarith only [hz.1,hz.2]
  constructor
  · linarith only [a.1,mul_le_mul_of_nonneg_right b.1 hz.1,
      mul_le_mul_of_nonneg_right c.1 (sq_nonneg z),hz.1,sq_nonneg z]
  · linarith only [a.2,mul_le_mul_of_nonneg_right b.2 hz.1,
      mul_le_mul_of_nonneg_right c.2 (sq_nonneg z),hi,hz.1]

theorem HW (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ H false z ∧ H false z ≤ 17000 := by
  obtain ⟨a,b,c⟩ := coeffs false
  rw [Low77.H_eq,Chart.m_eq]
  have hi : z^2 ≤ z := by nlinarith only [hz.1,hz.2]
  constructor
  · linarith only [a.1,mul_le_mul_of_nonneg_right b.1 hz.1,
      mul_le_mul_of_nonneg_right c.1 (sq_nonneg z),hz.1,sq_nonneg z]
  · linarith only [a.2,mul_le_mul_of_nonneg_right b.2 hz.1,
      mul_le_mul_of_nonneg_right c.2 (sq_nonneg z),hi,hz.2]

def edgeBand := Icc (0:ℝ) (1/20)
theorem small_unit (hz : z ∈ edgeBand) : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (by norm_num)⟩

theorem low_flux (i : Bool) (hz : z ∈ edgeBand) : 0 ≤ flux i z := by
  refine mul_nonneg (pow_nonneg hz.1 _) ?_
  cases i
  · exact (HW (small_unit hz)).1
  · linarith only [(HU (small_unit hz)).1,hz.2]

theorem low_pol (i : Bool) (hz : z ∈ edgeBand) :
    0 ≤ pol i z ∧ pol i z ≤ if i then 2/100 else 8/10 := by
  have hi : z^2 ≤ 1/400 := by nlinarith only [hz.1,hz.2]
  unfold pol beta
  rw [Chart.m_eq]
  have he := coeffs i
  cases i <;> obtain ⟨a,b,c⟩ := he <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [a.1,a.2,hz.1,hz.2,sq_nonneg z,hi,
      mul_le_mul_of_nonneg_right b.1 hz.1,mul_le_mul_of_nonneg_right b.2 hz.1,
      mul_le_mul_of_nonneg_right c.1 (sq_nonneg z),mul_le_mul_of_nonneg_right c.2 (sq_nonneg z)]

end
end Lower77.Low
