import Quartic75.Exterior.EAPhysicalPlane
import Quartic75.Exterior.EAPhysicalRay
import Quartic75.Exterior.EAEnergyDiff
import Quartic75.Exterior.EAPolarDeriv
import Quartic75.Exterior.EAThetaBase

/-! # Both charts preserve orientation in the auxiliary plane -/
namespace Annular75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

private theorem nx_smooth (j : Bool) : ContDiff ℝ 2 (nx j) := by
  unfold nx
  fun_prop (disch := intros; positivity)

private theorem ny_smooth (j : Bool) : ContDiff ℝ 2 (ny j) := by
  unfold ny
  fun_prop (disch := intros; positivity)

theorem lam_smooth {w u : ℝ} (ht : tile j w u) :
    ContDiffAt ℝ 2 (Function.uncurry (lam j)) (w,u) := by
  have hn : 1-d^2+d^2*(ny j u)^2-Z j w u ≠ 0 := by
    rw [← Coords.D_sq (tile_strip ht)]
    exact pow_ne_zero _ (lt_of_lt_of_le (by norm_num) (Coords.D_bounds (tile_strip ht)).1).ne'
  have hz := (Energy.args_smooth (b:=true) ht).1
  have hy : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => ny j x.2) (w,u) :=
    ((ny_smooth j).comp contDiff_snd).contDiffAt
  exact (contDiffAt_const.mul hy).add
    (((contDiffAt_const.add (contDiffAt_const.mul (hy.pow 2))).sub hz).sqrt hn)

theorem x_smooth {w u : ℝ} (ht : tile j w u) :
    ContDiffAt ℝ 2 (Function.uncurry (xCoord j)) (w,u) :=
  (lam_smooth ht).mul ((nx_smooth j).comp contDiff_snd).contDiffAt

theorem y_smooth {w u : ℝ} (ht : tile j w u) :
    ContDiffAt ℝ 2 (Function.uncurry (yCoord j)) (w,u) :=
  contDiffAt_const.add ((lam_smooth ht).mul ((ny_smooth j).comp contDiff_snd).contDiffAt)

def push (j : Bool) (v u α β : ℝ) : Plane :=
  (d1 (xCoord j) v u*α + d2 (xCoord j) v u*β, d1 (yCoord j) v u*α + d2 (yCoord j) v u*β)

def radial (j : Bool) (s r : ℝ) :=
  push j (V s r) (X j true s r) (-Real.cos s) (Xr j true s r)
def tangent (j : Bool) (s r b : ℝ) :=
  push j (V s r) (X j true s r) (r*Real.sin s-Real.cos s*b)
    (Xs j true s r+Xr j true s r*b)
def det (j : Bool) (s r : ℝ) :=
  -jac j (V s r) (X j true s r) * fanY true (Y s r)*r
def speed (j : Bool) (s r : ℝ) :=
  Aux.L (cart j s r).2 ^ 2 * det j s r / form (cart j s r) (radial j s r)

theorem push_D {v u : ℝ → ℝ} {t α β : ℝ} (ht : tile j (v t) (u t))
    (hv : HasDerivAt v α t) (hu : HasDerivAt u β t) :
    HasDerivAt (fun z => point j (v z) (u z)) (push j (v t) (u t) α β) t := by
  exact (along ((x_smooth ht).differentiableAt (by norm_num)) hv hu).prodMk
    (along ((y_smooth ht).differentiableAt (by norm_num)) hv hu)

theorem radial_D (ht : On j s r) : HasDerivAt (cart j s) (radial j s r) r :=
  push_D ht (Polar.Vr s r) (Polar.Xr_der j true s r)

theorem tangent_D {u : ℝ → ℝ} {b : ℝ} (ht : On j s (u s)) (hu : HasDerivAt u b s) :
    HasDerivAt (fun z => cart j z (u z)) (tangent j s (u s) b) s := by
  have hv : HasDerivAt (fun z => V z (u z)) (u s*Real.sin s-Real.cos s*b) s := by
    apply ((hu.mul (Real.hasDerivAt_cos s)).const_sub w0).congr_deriv
    ring
  have hy : HasDerivAt (fun z => Y z (u z)) (u s*Real.cos s+Real.sin s*b) s := by
    apply (hu.mul (Real.hasDerivAt_sin s)).congr_deriv
    ring
  have hx : HasDerivAt (fun z => X j true z (u z)) (Xs j true s (u s)+Xr j true s (u s)*b) s := by
    apply ((Fan.der true _).comp s hy).congr_deriv
    unfold Xs Xr
    ring
  exact push_D ht hv hx

theorem push_wedge (j : Bool) (v u α β γ δ : ℝ) :
    wedge (push j v u α β) (push j v u γ δ) = jac j v u*(α*δ-β*γ) := by
  dsimp only [push,wedge,jac]
  ring

theorem det_eq (j : Bool) (s r b : ℝ) :
    wedge (radial j s r) (tangent j s r b) = det j s r := by
  rw [radial,tangent,push_wedge]
  unfold Xs Xr det
  linear_combination
    -jac j (V s r) (X j true s r)*fanY true (Y s r)*r * Real.sin_sq_add_cos_sq s

theorem det_pos (ht : On j s r) (hr : 0 < r) : 0 < det j s r := by
  have hh := jac_neg (tile_strip ht) ((lam_smooth ht).differentiableAt (by norm_num))
  exact mul_pos (mul_pos (neg_pos.mpr hh) (Fan.pos _)) hr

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
  have hx : (push j v u α β).1 = α*d1 (xCoord j) v u+β*d2 (xCoord j) v u := by dsimp [push]; ring
  have hy : (push j v u α β).2 = α*d1 (yCoord j) v u+β*d2 (yCoord j) v u := by dsimp [push]; ring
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
end Annular75.Physical
