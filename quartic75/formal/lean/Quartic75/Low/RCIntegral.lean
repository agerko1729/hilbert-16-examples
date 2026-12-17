import Quartic75.Low.RCSolve

/-! # Rounded area and change of variable on an ellipse panel -/
namespace EllipseRef
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {α C R : ℝ} {i j : ℤ}

theorem Good.continuous (hg : Good α C R i j) : Continuous (FF α C R) := by
  have hq : Continuous (Q C R) := by unfold Q; fun_prop
  exact continuous_const.mul (hq.rpow_const (fun _ => .inr hg.alpha.le))

theorem Good.integrable (hg : Good α C R i j) :
    IntervalIntegrable (FF α C R) volume ((i:ℝ)/32) ((j:ℝ)/32) :=
  hg.continuous.intervalIntegrable _ _

theorem Inv.integral {s : State} {f g : ℝ → ℝ}
    (h : Inv (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j) s f g)
    (hr : Range (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j))
    (hs : s.Accepted) (hg : Good α C R i j) :
    |((j:ℝ)-i)*(s.area:ℝ) - 32*(∫ t in ((i:ℝ)/32)..((j:ℝ)/32), FF α C R t)| ≤
      32*(|(s.lo:ℝ) - FF α C R ((i:ℝ)/32)|+201*(budget:ℝ)) := by
  let F := fun t => FF α C R (T i j t)
  let e := |(s.lo:ℝ) - FF α C R ((i:ℝ)/32)|
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (h.der t).continuousAt
  have hT : Continuous (T i j) := by unfold T; fun_prop
  have hF : Continuous F := hg.continuous.comp hT
  have hb : ∀ t ∈ uIoc (-1:ℝ) 1, ‖f t - F t‖ ≤ e+200*(budget:ℝ) := by
    intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht'
    exact h.solve hr hs hg t ht'
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _),show |(1:ℝ) - (-1)| = 2 by norm_num] at H
  have hn : (s.n:ℝ) ≤ (budget:ℝ) := by exact_mod_cast hs.2
  have he : |2*(s.area:ℝ) - (∫ t in (-1:ℝ)..1, F t)| ≤ 2*(e+201*(budget:ℝ)) := by
    have ha := h.area
    rw [abs_sub_comm] at ha
    linarith only [ha,H,hn,abs_sub_le (2*(s.area:ℝ)) (∫ t in (-1:ℝ)..1, f t)
      (∫ t in (-1:ℝ)..1, F t)]
  have hv : EllipseRef.step i j * (∫ t in (-1:ℝ)..1, F t) =
      ∫ t in ((i:ℝ)/32)..((j:ℝ)/32), FF α C R t := by
    rw [← T_lo i j, ← T_hi i j]
    exact intervalIntegral.smul_integral_comp_add_mul (FF α C R) (EllipseRef.step i j) (mid i j)
  have hw : |((j:ℝ)-i)/2| ≤ 16 := by
    have hi : 0 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 32 := by exact_mod_cast hg.i
    have hj : 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 32 := by exact_mod_cast hg.j
    rw [abs_le]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  rw [← hv]
  change _ ≤ 32*(e+201*(budget:ℝ))
  convert prod hw he using 1
  · congr 1
    unfold EllipseRef.step
    ring
  · ring

#print axioms Inv.integral

end
end EllipseRef
