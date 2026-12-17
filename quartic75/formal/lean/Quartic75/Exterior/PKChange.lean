import Quartic75.Exterior.PKGeometry
import Quartic75.Exterior.EPNominalArc

/-! # Substitution along the two exterior arcs -/
namespace PKChord
noncomputable section
open Quartic75 Set MeasureTheory
open Peak75.Nominal (uD wD uAbs wAbs uD_cont wD_cont prim_diff)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem uTerm_eq (l s : ℝ) : uTerm l s =
    -tau l*(uD (F l) (z l s)*(-6*(b l-a l)*t s)) := by
  unfold uTerm weight uD uAbs U D
  rw [kAt_eq]
  unfold k
  rw [div_eq_mul_inv (Dyadic.ChordForm.H₂ _ * _),mul_inv_rev,inv_div]
  field_simp [(tau_pos l).ne']

theorem wTerm_eq (l s : ℝ) : wTerm l s =
    -tau l*(wD (F l) (z l s)*(-6*(b l-a l)*t s)) := by
  unfold wTerm weight wD wAbs W
  rw [kAt_eq]
  unfold k
  rw [div_eq_mul_inv (Dyadic.ChordForm.H₁ _ * _),mul_inv_rev,inv_div]
  field_simp [(tau_pos l).ne']

namespace Good
variable (ht : Good l)
include ht

theorem uTerm_cont (hs : s ∈ I) : ContinuousAt (uTerm l) s := by
  rw [show uTerm l = _ from funext (uTerm_eq l)]
  exact continuousAt_const.mul (((uD_cont _ (ht.z_pos hs)).comp (z_der l s).continuousAt).mul
    (by unfold t; fun_prop))

theorem wTerm_cont (hs : s ∈ I) : ContinuousAt (wTerm l) s := by
  rw [show wTerm l = _ from funext (wTerm_eq l)]
  exact continuousAt_const.mul (((wD_cont _ (ht.z_pos hs)).comp (z_der l s).continuousAt).mul
    (by unfold t; fun_prop))

theorem density_cont (sym : Bool) (hs : s ∈ I) : ContinuousAt (density sym l) s := by
  cases sym
  · exact (ht.uTerm_cont hs).add (ht.wTerm_cont hs)
  · exact continuousAt_const.mul (ht.uTerm_cont hs)

private theorem pull {v w : ℝ} (hv : v ∈ I) (hw : w ∈ I) (G g : ℝ → ℝ)
    (hc : ∀ {x}, 0 < x → ContinuousAt G x)
    (hg : ∀ s, g s = -tau l*(G (z l s)*(-6*(b l-a l)*t s))) :
    (∫ s in v..w, g s) = tau l*(∫ x in z l w..z l v, G x) := by
  have he : ContinuousOn G (z l '' uIcc v w) := by
    rintro _ ⟨s,hs,rfl⟩
    exact (hc (ht.z_pos (uIcc_subset_Icc hv hw hs))).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (fun s _ => z_der l s)
    (show ContinuousOn (fun s => -6*(b l-a l)*t s) (uIcc v w) by unfold t; fun_prop) he
  simp only [Function.comp_apply] at h
  rw [funext hg,intervalIntegral.integral_const_mul,h,
    intervalIntegral.integral_symm (z l w) (z l v)]
  ring

theorem whole_eq : whole l = 2*tau l*(∫ z in a l..b l, uD (F l) z) := by
  unfold whole
  change (∫ s in (0:ℝ)..1, 2*uTerm l s) = _
  rw [intervalIntegral.integral_const_mul,
    ht.pull (by norm_num : (0:ℝ) ∈ I) (by norm_num : (1:ℝ) ∈ I) _ _
      (uD_cont (F l)) (uTerm_eq l),z_zero,z_one]
  ring

theorem patch_eq : patch l = tau l*((∫ z in Q (x false l)..Q (x true l), wD (F l) z) -
    (∫ z in Q (x false l)..Q (x true l), uD (F l) z)) := by
  have hm := uIcc_subset_Icc (ht.y_mem true) (ht.y_mem false)
  have hw : IntervalIntegrable (wTerm l) volume (y true l) (y false l) :=
    ContinuousOn.intervalIntegrable fun _ hs => (ht.wTerm_cont (hm hs)).continuousWithinAt
  have hu : IntervalIntegrable (uTerm l) volume (y true l) (y false l) :=
    ContinuousOn.intervalIntegrable fun _ hs => (ht.uTerm_cont (hm hs)).continuousWithinAt
  unfold patch
  rw [intervalIntegral.integral_sub hw hu,
    ht.pull (ht.y_mem true) (ht.y_mem false) _ _ (uD_cont (F l)) (uTerm_eq l),
    ht.pull (ht.y_mem true) (ht.y_mem false) _ _ (wD_cont (F l)) (wTerm_eq l),
    ht.marks,ht.marks,mul_sub]

end Good
end
end PKChord
