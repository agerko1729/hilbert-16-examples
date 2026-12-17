import Quartic75.Exterior.EPShapeSize
import Quartic75.Exterior.EPPolarDeriv

/-! # Tilt of the radial tangent in nominal peak coordinates -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma slopeN (y : ℝ) : deriv (stretch false) y/stretch false 1 = 3*(max y 0)^2 := by
  rw [stretch_deriv_nominal,stretch_nominal]
  norm_num

lemma v_lower (hv : vmin ≤ v) : (2/3)*l ≤ v-u0 := by
  linarith only [vmin_bounds.1,hv,u0_bounds.2,l_bounds.2]

lemma tilt_neg (hv : vmin ≤ v) (hy : y ≤ 1) :
    U false false v y ≤ 0 ∧ -l ≤ l*(z false y-1) - (y-1)*Uy false false v y := by
  have hl : 0 ≤ l := by linarith only [l_bounds.1]
  have ht : 0 ≤ v-u0 := by linarith only [hl,v_lower hv]
  have hz : 0 ≤ z false y := by rw [zN]; positivity
  have hu : z false y ≤ 1 := by
    rw [zN]
    exact pow_le_one₀ (le_max_right _ _) (max_le hy zero_le_one)
  have hd : 0 ≤ Uy false false v y := by
    change 0 ≤ (v-u0)*(deriv (stretch false) y/stretch false 1)
    rw [slopeN]
    positivity
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hu)
  · linarith only [mul_nonneg hl hz, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd]

lemma tilt_pos (hv : vmin ≤ v) (hy : 1 ≤ y) :
    0 ≤ U false false v y ∧ l*(z false y-1) - (y-1)*Uy false false v y ≤ l := by
  have hl : 0 ≤ l := by linarith only [l_bounds.1]
  have ht : 0 ≤ v-u0 := by linarith only [hl,v_lower hv]
  have hz : z false y = y^3 := by rw [zN,max_eq_left (zero_le_one.trans hy)]
  have hd : Uy false false v y = (v-u0)*(3*y^2) := by
    simp only [Uy,Bool.false_eq_true,if_false,slopeN,max_eq_left (zero_le_one.trans hy)]
  have h : y^3-2 ≤ 2*y^2*(y-1) := by
    have h₁ : 0 ≤ (y-4/3)^2*(y+2/3) := by positivity
    nlinarith only [h₁]
  constructor
  · change 0 ≤ (v-u0)*(z false y-1)
    rw [hz]
    exact mul_nonneg ht (sub_nonneg.mpr (one_le_pow₀ hy))
  · rw [hz,hd]
    have h₁ := mul_le_mul_of_nonneg_left h hl
    have h₂ := mul_le_mul_of_nonneg_right (v_lower hv)
      (show 0 ≤ 3*y^2*(y-1) from mul_nonneg (by positivity) (sub_nonneg.mpr hy))
    linarith only [h₁,h₂]

lemma tilt_eq (s r : ℝ) : X false false s r-r*Xr false false s r =
    l*(z false (Y s r)-1) - (Y s r-1)*Uy false false (V s r) (Y s r) := by
  simp only [X,U,Xr,Uv,Bool.false_eq_true,if_false,V,Y,l]
  ring

lemma tangentX (j : Bool) (hv : vmin ≤ V s r) :
    (X j false s r)^2 - l^2 ≤ 2*X j false s r*(r*Xr j false s r) := by
  cases j
  · have he := tilt_eq s r
    rcases le_total (Y s r) 1 with hy | hy
    · obtain ⟨h₁,h₂⟩ := tilt_neg hv hy
      change X false false s r ≤ 0 at h₁
      rw [←he] at h₂
      nlinarith only [mul_le_mul_of_nonpos_left h₂ h₁,sq_nonneg (X false false s r+l)]
    · obtain ⟨h₁,h₂⟩ := tilt_pos hv hy
      change 0 ≤ X false false s r at h₁
      rw [←he] at h₂
      nlinarith only [mul_le_mul_of_nonneg_left h₂ h₁,sq_nonneg (X false false s r-l)]
  · have he : r*Xr true false s r = X true false s r := by
      simp only [X,U,Y,Xr,Uv,Uy,if_true]
      ring
    rw [he]
    nlinarith only [sq_nonneg l,sq_nonneg (X true false s r)]

lemma tangentY (j : Bool) (y : ℝ) : depth j false y ≤ (y-1)*depthY j false y := by
  cases j
  · simp only [depthN,depthY,Bool.false_eq_true,if_false,stretch_deriv_nominal,ep]
    rcases le_total 0 y with hy|hy
    · rw [max_eq_left hy]; ring_nf; exact le_rfl
    · rw [max_eq_right hy]
      nlinarith only [sq_nonneg y,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy]
  · simp [depth,depthY]

end Shape

end
end Peak75
