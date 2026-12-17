import Quartic75.Exterior.EACoordsBand
import Quartic75.Exterior.EATile
import Quartic75.Exterior.EAThetaBase

/-!
# The ray coordinate and the orientation of the fan

Increasing w increases the circle conic and decreases the distance
from the ray origin. Increasing u turns the unit ray counterclockwise
on either sheet.
-/
namespace Annular75.Physical
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {w u : ℝ}

theorem Z_growth (j : Bool) (w u : ℝ) :
    1 ≤ d1 (Z j) w u ∧ HasDerivAt (fun z => Z j z u) (d1 (Z j) w u) w := by
  have hs := ((stretch_smooth false).differentiable (by norm_num) (step w)).hasDerivAt
  have hd : HasDerivAt step (1/(M-cut)) w := ((hasDerivAt_id' w).sub_const cut).div_const _
  have hh : HasDerivAt (fun z => Z j z u)
      (1 + (R0 j u-M)*(deriv (stretch false) (step w)*(1/(M-cut)))) w :=
    (hasDerivAt_id' w).add ((hs.comp w hd).const_mul _)
  rw [d1,hh.deriv]
  refine ⟨le_add_of_nonneg_right ?_,hh⟩
  have hM : 0 ≤ R0 j u-M := by unfold M; linarith only [(Coords.R0_bounds j u).1]
  have hN : 0 < M-cut := by norm_num [M,cut]
  rw [stretch_deriv_nominal]
  positivity

theorem Z_mono (j : Bool) (u : ℝ) : StrictMono (fun w => Z j w u) :=
  strictMono_of_deriv_pos (fun w => lt_of_lt_of_le (by norm_num) (Z_growth j w u).1)

theorem lam_D (hw : w ∈ Icc 0 M) :
    HasDerivAt (fun t => lam j t u) (-d1 (Z j) w u/(2*D j w u)) w := by
  have h := (Z_growth j w u).2.const_sub (1-d^2+d^2*(ny j u)^2)
  have hn : 1-d^2+d^2*(ny j u)^2-Z j w u ≠ 0 := by
    rw [← Coords.D_sq hw]
    exact pow_ne_zero _ (lt_of_lt_of_le (by norm_num) (Coords.D_bounds hw).1).ne'
  exact (h.sqrt hn).const_add _

theorem lam_neg (hw : w ∈ Icc 0 M) : d1 (lam j) w u < 0 := by
  rw [d1,(lam_D hw).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_lt_of_le (by norm_num) (Z_growth _ _ _).1))
    (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (Coords.D_bounds hw).1))

theorem nx_D (j : Bool) (u : ℝ) : HasDerivAt (nx j) (-2*ny j u/(1+u^2)) u := by
  have hn : 1+u^2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' u)
  apply (((h.const_mul (-2)).const_mul (sgn j)).div ((h.pow 2).const_add 1) hn).congr_deriv
  simp only [ny,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  field_simp
  ring

theorem ny_D (j : Bool) (u : ℝ) : HasDerivAt (ny j) (2*nx j u/(1+u^2)) u := by
  have hn : 1+u^2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' u).pow 2
  apply (((h.const_sub 1).const_mul (sgn j)).div (h.const_add 1) hn).congr_deriv
  simp only [nx,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  field_simp
  ring

theorem firsts (hw : w ∈ Icc 0 M) :
    d1 (xCoord j) w u = d1 (lam j) w u*nx j u ∧
    d1 (yCoord j) w u = d1 (lam j) w u*ny j u := by
  have h := (lam_D (j:=j) (u:=u) hw).differentiableAt.hasDerivAt
  exact ⟨(h.mul_const (nx j u)).deriv, ((h.mul_const (ny j u)).const_add (-d)).deriv⟩

def jac (j : Bool) (w u : ℝ) :=
  d1 (xCoord j) w u*d2 (yCoord j) w u - d2 (xCoord j) w u*d1 (yCoord j) w u

theorem jac_eq (hw : w ∈ Icc 0 M) (h : DifferentiableAt ℝ (Function.uncurry (lam j)) (w,u)) :
    jac j w u = d1 (lam j) w u*lam j w u*(2/(1+u^2)) := by
  have hx : d2 (xCoord j) w u = d2 (lam j) w u*nx j u + lam j w u*(-2*ny j u/(1+u^2)) :=
    ((d2_has h).mul (nx_D j u)).deriv
  have hy : d2 (yCoord j) w u = d2 (lam j) w u*ny j u + lam j w u*(2*nx j u/(1+u^2)) :=
    (((d2_has h).mul (ny_D j u)).const_add (-d)).deriv
  rw [jac,(firsts hw).1,(firsts hw).2,hx,hy]
  linear_combination d1 (lam j) w u*lam j w u*(2/(1+u^2)) * Coords.unit j u

theorem jac_neg (hw : w ∈ Icc 0 M) (h : DifferentiableAt ℝ (Function.uncurry (lam j)) (w,u)) :
    jac j w u < 0 := by
  rw [jac_eq hw h]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lam_neg hw)
    (lt_of_lt_of_le (by norm_num) (Coords.lam_bounds hw).1)) (by positivity)

#print axioms jac_neg
end
end Annular75.Physical
