import Quartic75.Exterior.EPPhysicalPlane
import Quartic75.Exterior.EPCoordsDer
import Quartic75.Exterior.EPPolarDeriv
import Quartic75.Exterior.EPThetaBase

/-! # Both charts preserve orientation in the auxiliary plane -/
namespace Peak75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

def push (j : Bool) (v u α β : ℝ) : Plane :=
  let w' := Wv j v u*α + Wu j v u*β
  (c*β + e*w', -e*β + c*w')

def radial (j : Bool) (s r : ℝ) :=
  push j (V s r) (X j true s r) (Real.cos s) (Xr j true s r)
def tangent (j : Bool) (s r b : ℝ) :=
  push j (V s r) (X j true s r) (-r*Real.sin s+Real.cos s*b)
    (Xs j true s r+Xr j true s r*b)
def det (j : Bool) (s r : ℝ) :=
  -(Wv j (V s r) (X j true s r) * Uy j true (V s r) (Y s r))*r
def speed (j : Bool) (s r : ℝ) :=
  Aux.L (cart j s r).2 ^ 2 * det j s r / form (cart j s r) (radial j s r)

theorem push_D {v u : ℝ → ℝ} {t α β : ℝ} (ht : tile j (v t) (u t))
    (hv : HasDerivAt v α t) (hu : HasDerivAt u β t) :
    HasDerivAt (fun z => point j (v z) (u z)) (push j (v t) (u t) α β) t := by
  have hw := along ((Coords.W_smooth ht).differentiableAt (by norm_num)) hv hu
  exact ((hu.const_mul c).add (hw.const_mul e)).prodMk
    ((hu.const_mul (-e)).add (hw.const_mul c))

theorem radial_D (ht : On j s r) : HasDerivAt (cart j s) (radial j s r) r :=
  push_D ht (Polar.Vr s r) (Polar.Xr_der j true s r)

theorem tangent_D {u : ℝ → ℝ} {b : ℝ} (ht : On j s (u s)) (hu : HasDerivAt u b s) :
    HasDerivAt (fun z => cart j z (u z)) (tangent j s (u s) b) s := by
  have hv : HasDerivAt (fun z => V z (u z)) (-u s*Real.sin s+Real.cos s*b) s := by
    apply ((hu.mul (Real.hasDerivAt_cos s)).const_add v0).congr_deriv
    ring
  have hy : HasDerivAt (fun z => Y z (u z)) (u s*Real.cos s+Real.sin s*b) s := by
    apply ((hu.mul (Real.hasDerivAt_sin s)).const_add 1).congr_deriv
    ring
  have hx : HasDerivAt (fun z => X j true z (u z)) (Xs j true s (u s)+Xr j true s (u s)*b) s := by
    apply (Polar.U_der j true hv hy).congr_deriv
    unfold Xs Xr
    ring
  exact push_D ht hv hx

theorem push_wedge (j : Bool) (v u α β γ δ : ℝ) :
    wedge (push j v u α β) (push j v u γ δ) = -Wv j v u*(α*δ-β*γ) := by
  have he : c^2+e^2=1 := Chart.unit_rotation
  dsimp only [push,wedge]
  linear_combination -Wv j v u*(α*δ-β*γ)*he

theorem det_eq (j : Bool) (s r b : ℝ) :
    wedge (radial j s r) (tangent j s r b) = det j s r := by
  rw [radial,tangent,push_wedge]
  unfold Xs Xr det
  linear_combination
    -Wv j (V s r) (X j true s r)*Uy j true (V s r) (Y s r)*r * Real.sin_sq_add_cos_sq s

theorem Wv_sign {v u : ℝ} (ht : tile j v u) :
    if j then 0 < Wv j v u else Wv j v u < 0 := by
  have hv : 0 < v := lt_trans (by linarith only [vmin_bounds.1]) ht.1
  rw [Wv, Coords.Wv ht]
  have hn := mul_pos Coords.a_pos hv
  have hd := mul_pos Coords.q_pos (Coords.w_pos v u)
  cases j
  · simp only [Bool.false_eq_true,if_false,W,sgn,neg_one_mul,mul_neg]
    exact div_neg_of_pos_of_neg hn (neg_neg_of_pos hd)
  · simp only [if_true,W,sgn,one_mul]
    exact div_pos hn hd

theorem Wv_ne {v u : ℝ} (ht : tile j v u) : Wv j v u ≠ 0 := by
  cases j
  · exact ne_of_lt (Wv_sign ht)
  · exact ne_of_gt (Wv_sign ht)

theorem det_pos (ht : On j s r) (hr : 0 < r) : 0 < det j s r := by
  apply mul_pos _ hr
  apply neg_pos.mpr
  cases j
  · have h : 0 < V s r-u0 := lt_of_lt_of_le (by norm_num) (Coords.v_gap ht.1.le)
    exact mul_neg_of_neg_of_pos (Wv_sign ht)
      (mul_pos h (div_pos (stretch_deriv_pos _) (stretch_pos 1)))
  · exact mul_neg_of_pos_of_neg (Wv_sign ht) (by norm_num [Uy])

theorem speed_pos (ht : On j s r) (hr : 0 < r) (hf : 0 < form (cart j s r) (radial j s r)) :
    0 < speed j s r :=
  div_pos (mul_pos (sq_pos_of_ne_zero (L_ne ht)) (det_pos ht hr)) hf

theorem location_D {u : ℝ → ℝ} {b : ℝ} (ht : On j s (u s)) (hu : HasDerivAt u b s)
    (hr : 0 < form (cart j s (u s)) (radial j s (u s)))
    (hz : form (cart j s (u s)) (tangent j s (u s) b) = 0) :
    HasDerivAt (fun z => location j z (u z))
      (speed j s (u s) • field (location j s (u s))) s := by
  have hp := physical_deriv (tangent_D ht hu) (L_ne ht) hr.ne' hz
  rw [det_eq] at hp
  exact hp

theorem push_theta (j : Bool) (v u α β : ℝ) :
    Aux.theta (point j v u).1 (point j v u).2 (push j v u α β).1 (push j v u α β).2 =
      P j true v u*α + T j true v u*β := by
  have hx : (push j v u α β).1 = α*(e*Wv j v u)+β*(c+e*Wu j v u) := by dsimp [push]; ring
  have hy : (push j v u α β).2 = α*(c*Wv j v u)+β*(-e+c*Wu j v u) := by dsimp [push]; ring
  rw [hx,hy,Cap75.theta_linear]
  change α*P j true v u + β*T j true v u = _
  ring

theorem radial_theta (j : Bool) (s r : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (radial j s r).1 (radial j s r).2 =
      rad j true s r := push_theta _ _ _ _ _

theorem tangent_theta (j : Bool) (s r b : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (tangent j s r b).1 (tangent j s r b).2 =
      rad j true s r*b + ang j true s r := by
  rw [cart,tangent,push_theta]
  unfold rad ang
  ring

#print axioms speed_pos
#print axioms location_D

end
end Peak75.Physical
