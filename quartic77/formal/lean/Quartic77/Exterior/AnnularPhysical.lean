import Quartic77.Exterior.AnnularTile
import Quartic77.Exterior.AnnularBasis
import Quartic77.Flow.PhysicalPlane
import Quartic77.Exterior.AnnularEnergy
import Quartic77.Exterior.AnnularScalar
import Quartic77.Exterior.AnnularCompare

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAPhysicalPlane, EAPhysicalRay, EAPhysicalPolar, EAPhysicalSection, EAPhysicalSpeed, EAPhysicalOrbit, EAPhysical. -/

/-! # Physical energy and location on the two half-annuli -/

namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {v u y s r : ℝ}

export Cap77.Physical (field_from form form_cont physical_deriv segment_pos)

def base (_j : Bool) := 2*eps*Real.log eps
def deficit (j : Bool) (x : Plane) :=
  base j - (Aux.fstar x.1 x.2 + eps*Real.log (Aux.L x.2))

theorem deficit_energy (j : Bool) (x : Plane) (hl : Aux.L x.2 ≠ 0) :
    deficit j x = base j - Chart.energy (Aux.fromPlane x) := by
  rw [Chart.energy, Aux.energy, Aux.to_from _ hl, Real.log_abs]
  rfl

theorem deficit_form {x : ℝ → Plane} {d : ℝ} {w : Plane}
    (hx : HasDerivAt x w s) (he : HasDerivAt (fun t => deficit j (x t)) d s)
    (hl : Aux.L (x s).2 ≠ 0)
    (hq : Chart.Q (x s).1 (x s).2 ≠ 0) (hk : Chart.Kstar (x s).1 (x s).2 ≠ 0)
    (ht : Aux.thetaDen (x s).1 (x s).2 ≠ 0) :
    form (x s) w = -Aux.thetaDen (x s).1 (x s).2 *
      (d + sigma * Aux.theta (x s).1 (x s).2 w.1 w.2) := by
  have h1 : HasDerivAt (fun t => (x t).1) w.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivAt s hx
  have h2 : HasDerivAt (fun t => (x t).2) w.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x s)).comp_hasDerivAt s hx
  have hL : HasDerivAt (fun t => Aux.L (x t).2) w.2 s := h2.add_const _
  have hf := (Aux.fstar_derivative h1 h2 hq hk).add ((hL.log hl).const_mul eps)
  have h := he.unique (hf.const_sub (base j))
  rw [form, Cap77.alpha_eq _ _ _ _ hq hk ht, h]
  change _ * (_ + eps * _ - sigma * _) = _
  ring

theorem Q_eq (ht : tile j v u) : Chart.Q (point j v u).1 (point j v u).2 = Z j v u := by
  rw [Chart.Q, Coords.Uid, Coords.Wid, Coords.Qid (tile_strip ht)]

theorem K_eq (ht : tile j v u) : Chart.K (point j v u).1 (point j v u).2 = -k j v u := by
  rw [Chart.K, Coords.Uid, Coords.Wid, Coords.Kid (tile_strip ht)]

theorem Kstar_eq (ht : tile j v u) :
    Chart.Kstar (point j v u).1 (point j v u).2 = -K j true v u := by
  rw [Chart.Kstar, Coords.Uid, Coords.Wid, Aux.Kstar, Coords.Kid (tile_strip ht)]
  change -k j v u + eps*_ = -(k j v u - eps*_)
  ring

theorem fstar_eq (ht : tile j v u) :
    Aux.fstar (point j v u).1 (point j v u).2 =
      Real.log (Z j v u) + Real.log (K j true v u)/Chart.m := by
  change Real.log (Chart.Q _ _) + (Data.nu:ℝ)*Real.log |Chart.Kstar _ _| = _
  rw [Q_eq ht, Kstar_eq ht, abs_neg, Real.log_abs]
  simp only [Data.nu, Chart.m, Rat.cast_div, Rat.cast_one]
  ring

def cart (j : Bool) (s r : ℝ) := point j (V s r) (X j true s r)
def location (j : Bool) (s r : ℝ) := Aux.fromPlane (cart j s r)
abbrev On (j : Bool) (s r : ℝ) := tile j (V s r) (X j true s r)

theorem wall_value (j : Bool) (v y : ℝ) :
    Aux.L (point j v (fan true y)).2 =
      sgn j * (Jlog j v (fan true y)*plus true y*minus true y/(plus true y+minus true y)^2) := by
  have hs := (Fan.sum_pos true y).ne'
  have hf : 1-(fan true y)^2 = 4*plus true y*minus true y/(plus true y+minus true y)^2 := by
    unfold fan
    field_simp
    ring
  simp only [Aux.L,point,Jlog,ny,hf]
  change -d + _ + d = _
  ring

theorem wall_sign (ht : On j s r) :
    if j then 0 < Aux.L (cart j s r).2 else Aux.L (cart j s r).2 < 0 := by
  have hJ : 0 < Jlog j (V s r) (fan true (Y s r)) :=
    lt_of_lt_of_le (by norm_num) (Coords.range (b:=true) ht).2.2
  have hp : 0 < plus true (Y s r) := stretch_pos _
  have hn : 0 < minus true (Y s r) := stretch_pos _
  have hx := div_pos (mul_pos (mul_pos hJ hp) hn) (sq_pos_of_pos (add_pos hp hn))
  rw [cart,X,wall_value]
  cases j
  · exact mul_neg_of_neg_of_pos (by norm_num [sgn]) hx
  · exact mul_pos (by norm_num [sgn]) hx

theorem L_ne (ht : On j s r) : Aux.L (cart j s r).2 ≠ 0 := by
  cases j
  · exact ne_of_lt (wall_sign ht)
  · exact ne_of_gt (wall_sign ht)

theorem stretch_deficit (ht : tile j v (fan true y)) :
    deficit j (point j v (fan true y)) = B j true v (fan true y) + depth true y := by
  have hp : plus true y ≠ 0 := (stretch_pos _).ne'
  have hn : minus true y ≠ 0 := (stretch_pos _).ne'
  have hs := (Fan.sum_pos true y).ne'
  have hl := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100) (Coords.range (b:=true) ht).2.2).ne'
  have hsign (t : ℝ) : Real.log (sgn j*t) = Real.log t := by
    cases j <;> simp [sgn]
  have hP := stretch_eq (1+y)
  have hN := stretch_eq (1-y)
  rw [Center77.eta,Real.log_div (stretch_pos _).ne' eps_pos.ne'] at hP hN
  rw [deficit,fstar_eq ht,Coords.B_eq ht,wall_value,hsign,
    Real.log_div (mul_ne_zero (mul_ne_zero hl hp) hn) (pow_ne_zero _ hs),
    Real.log_mul (mul_ne_zero hl hp) hn,Real.log_mul hl hp,Real.log_pow]
  simp only [base,depth,plus,minus,ep,if_true,Nat.cast_ofNat]
  linarith only [hP,hN]

theorem deficit_eq (ht : On j s r) : deficit j (cart j s r) = A j true s r :=
  stretch_deficit ht

theorem energy (ht : On j s r) : Chart.energy (location j s r) = base j - A j true s r := by
  have he := deficit_energy j (cart j s r) (L_ne ht)
  rw [deficit_eq ht] at he
  unfold location
  linarith only [he]

theorem side (ht : On j s r) :
    (if j then 0 < (location j s r).2 else (location j s r).2 < 0) ∧
      Chart.ellipse (location j s r) < 0 := by
  constructor
  · cases j
    · exact one_div_neg.mpr (wall_sign ht)
    · exact one_div_pos.mpr (wall_sign ht)
  · change Chart.K (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2 < 0
    rw [location, Aux.to_from _ (L_ne ht), cart, K_eq ht]
    exact neg_neg_of_pos ((one_div_pos.mpr G_pos).trans_le (Coords.k_lower ht))

theorem location_period (j : Bool) (r : ℝ) :
    location j (2*Real.pi) r = location j 0 r := by simp [location, cart, X, V, Y]

end
end Annular77.Physical

/-!
# The ray coordinate and the orientation of the fan

Increasing w increases the circle conic and decreases the distance
from the ray origin. Increasing u turns the unit ray counterclockwise
on either sheet.
-/
namespace Annular77.Physical
open Quartic77.Fixed Set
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

end
end Annular77.Physical

/-! # Both charts preserve orientation in the auxiliary plane -/
namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics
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
  rw [hx,hy,Cap77.theta_linear]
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

end
end Annular77.Physical

/-! # The outer half of the section on the line X = 0 -/
namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

theorem X_zero (j : Bool) (r : ℝ) : X j true 0 r = 0 := by simp [X,Y,Fan.zero]

theorem Xr_zero (j : Bool) (r : ℝ) : Xr j true 0 r = 0 := by simp [Xr]

private theorem sgn_ne (j : Bool) : sgn j ≠ 0 := by cases j <;> norm_num [sgn]

theorem radial_zero (ht : On j 0 r) :
    radial j 0 r = (0, -(d1 (lam j) (V 0 r) 0*sgn j)) := by
  obtain ⟨hx,hy⟩ := firsts (j:=j) (u:=0) (tile_strip ht)
  simp [radial,push,X_zero,Xr_zero,hx,hy,nx,ny]

def sectionZ (j : Bool) (r : ℝ) := 1/Aux.L (cart j 0 r).2
def direction : Plane := (0,1)
def lineFor (j : Bool) (r : ℝ → ℝ) : Line := ⟨0,direction,sectionZ j ∘ r⟩

theorem sectionZ_smooth (ht : On j 0 r) : ContDiffAt ℝ 1 (sectionZ j) r := by
  have hc : ContDiffAt ℝ 1 (fun t : ℝ => (V 0 t,X j true 0 t)) r := by
    simp only [X_zero,V]
    fun_prop
  have hd : ContDiffAt ℝ 1 (fun t => Aux.L (cart j 0 t).2) r :=
    (((y_smooth ht).of_le (by norm_num)).comp r hc).add contDiffAt_const
  exact contDiffAt_const.div hd (L_ne ht)

theorem sectionZ_regular (ht : On j 0 r) : deriv (sectionZ j) r ≠ 0 := by
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := cart j 0 r)).comp_hasDerivAt r (radial_D ht)
  have hl : HasDerivAt (fun t => Aux.L (cart j 0 t).2) (radial j 0 r).2 r := hy.add_const _
  have hd : HasDerivAt (sectionZ j) (-(radial j 0 r).2/(Aux.L (cart j 0 r).2)^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div hl (L_ne ht)).congr_deriv
    simp
  have hv := (lam_neg (j:=j) (u:=0) (tile_strip ht)).ne
  rw [hd.deriv,radial_zero ht]
  simp only [neg_neg]
  exact div_ne_zero (mul_ne_zero hv (sgn_ne j)) (pow_ne_zero _ (L_ne ht))

theorem zero_line (j : Bool) (r : ℝ) : (cart j 0 r).1 = 0 := by
  simp [cart,X_zero,point,nx]

theorem mark {f : ℝ → ℝ} {x : ℝ} (_ht : On j 0 (f x)) :
    (lineFor j f).mark x = location j 0 (f x) := by
  ext
  · change 0 + _*0 = (cart j 0 (f x)).1 / Aux.L (cart j 0 (f x)).2
    rw [mul_zero,add_zero,zero_line,zero_div]
  · change 0 + sectionZ j (f x) * 1 = sectionZ j (f x)
    ring

theorem X_of_line (ht : On j s r) (he : (cart j s r).1 = 0) : X j true s r = 0 := by
  have hp : 0 < lam j (V s r) (X j true s r) :=
    lt_of_lt_of_le (by norm_num) (Coords.lam_bounds (tile_strip ht)).1
  change lam j (V s r) (X j true s r) * nx j (X j true s r) = 0 at he
  have h := (mul_eq_zero.mp he).resolve_left hp.ne'
  have hd : 1+(X j true s r)^2 ≠ 0 := by positivity
  rw [nx,div_eq_iff hd,zero_mul,mul_eq_zero,or_iff_right (sgn_ne j)] at h
  linarith only [h]

theorem avoids {t : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : On j s r) (ht : On j 0 t)
    (hrp : 0 < r) (htp : 0 < t) : location j s r ≠ location j 0 t := by
  intro he
  have hc := congrArg Aux.toPlane he
  simp only [location,Aux.to_from _ (L_ne hr),Aux.to_from _ (L_ne ht)] at hc
  have hx := X_of_line hr ((congrArg Prod.fst hc).trans (zero_line j t))
  have hq := congrArg (fun p : Plane => Chart.Q p.1 p.2) hc
  simp only [cart,Q_eq hr,Q_eq ht] at hq
  rw [hx,X_zero] at hq
  have hv := (Z_mono j 0).injective hq
  have hz : r*Real.sin s = 0 := Fan.mono.injective (hx.trans (Fan.zero true).symm)
  have hs' := (mul_eq_zero.mp hz).resolve_left hrp.ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with h | h | h
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 h).ne' hs').elim
    · exact h
    · have hl := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.2])
      rw [Real.sin_sub_pi, hs', neg_zero] at hl
      exact (lt_irrefl _ hl).elim
  simp only [V,hp,Real.cos_zero,Real.cos_pi,mul_neg_one,mul_one] at hv
  linarith only [hv,hrp,htp]

theorem transverse (ht : On j 0 r) (hf : 0 < form (cart j 0 r) (radial j 0 r)) :
    wedge (field (location j 0 r)) direction ≠ 0 := by
  have hl := L_ne ht
  have hx := zero_line j r
  have ha : Aux.alphaY (cart j 0 r).1 (cart j 0 r).2 ≠ 0 := by
    intro he
    rw [form,Aux.alpha_linear,he,radial_zero ht] at hf
    simp at hf
  rw [location,field_from _ hl]
  have hid : ∀ b c l : ℝ, wedge
      ((1/l)^4*(-0*b-l*c),(1/l)^4*(-b)) direction = -(1/l)^4*l*c := by
    intros
    unfold wedge direction
    ring
  rw [hx,hid]
  rw [hx] at ha
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (one_div_ne_zero hl))) hl) ha

end
end Annular77.Physical

/-! # Continuity of the change of time -/
namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ} {u : ℝ → ℝ}

private theorem X_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => X j true z (u z)) s := by
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  exact (Fan.smooth true).continuous.continuousAt.comp hy

private theorem comp_three {f : ℝ → ℝ → ℝ} {v x : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (v s,x s))
    (hv : ContinuousAt v s) (hx : ContinuousAt x s) :
    ContinuousAt (fun z => f (v z) (x z)) s ∧
    ContinuousAt (fun z => d1 f (v z) (x z)) s ∧
    ContinuousAt (fun z => d2 f (v z) (x z)) s := by
  have h := hv.prodMk hx
  exact ⟨hf.continuousAt.comp_of_eq h rfl, (d1_smooth hf).continuousAt.comp_of_eq h rfl,
    (d2_smooth hf).continuousAt.comp_of_eq h rfl⟩

theorem speed_cont (hu : ContinuousAt u s) (ht : On j s (u s))
    (hf : form (cart j s (u s)) (radial j s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed j z (u z)) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hfan : Continuous (fanY true) := by
    have he : fanY true = deriv (fan true) := funext (fun t => (Fan.der true t).deriv.symm)
    rw [he]
    exact (Fan.smooth true).continuous_deriv (by norm_num)
  have hY : ContinuousAt (fun z => fanY true (Y z (u z))) s := hfan.continuousAt.comp hy
  have hx := X_cont j hu
  obtain ⟨hx0,hx1,hx2⟩ := comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (x_smooth ht) hv hx
  obtain ⟨hy0,hy1,hy2⟩ := comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (y_smooth ht) hv hx
  have hp : ContinuousAt (fun z => cart j z (u z)) s := hx0.prodMk hy0
  have hR : ContinuousAt (fun z => Xr j true z (u z)) s := hY.mul Real.continuous_sin.continuousAt
  have hC : ContinuousAt (fun z => -Real.cos z) s := Real.continuous_cos.continuousAt.neg
  have hr : ContinuousAt (fun z => radial j z (u z)) s :=
    ((hx1.mul hC).add (hx2.mul hR)).prodMk ((hy1.mul hC).add (hy2.mul hR))
  have hdet : ContinuousAt (fun z => det j z (u z)) s :=
    ((((hx1.mul hy2).sub (hx2.mul hy1)).neg).mul hY).mul hu
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_ne ht)) hf

end
end Annular77.Physical

/-! # Trajectories of the angular scalar equation follow the physical field -/
namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r h : ℝ}

structure Valid (j : Bool) (s r : ℝ) : Prop where
  positive : 0 < r
  inside : On j s r
  near : ∀ᶠ z in 𝓝 (s,r), On j z.1 z.2
  smooth : DifferentiableAt ℝ (Function.uncurry (A j true)) (s,r)
  growth : 0 < d2 (A j true) s r
  margin : 0 < Denom j true s r

theorem R_valid (s : ℝ) (hh : h ∈ Scalar.strip j) :
    Valid j s (R j true s h) := by
  let r := R j true s h
  have hr := R_mem (b:=true) (s:=s) hh
  have he : A j true s r < hi j := (A_R hh).trans_lt hh.2
  have hc := (R_A_smooth (b:=true) (s:=s) hh).differentiableAt (by norm_num)
  refine ⟨lt_trans (by norm_num) hr.1, R_tile hh, ?_, hc,
    lt_of_lt_of_le (by norm_num) (R_lower hh), R_denom_pos hh⟩
  have hv : ∀ᶠ z in 𝓝 (s,r), z.2 ∈ Ioo (1/10^6:ℝ) 6 :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hr)
  filter_upwards [hv,hc.continuousAt.eventually (gt_mem_nhds he)] with z hz ha
  exact shape_est.A_tile (Ioo_subset_Icc_self hz) ha.le

private theorem domain (ht : On j s r) :
    Chart.Q (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Chart.Kstar (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Aux.thetaDen (cart j s r).1 (cart j s r).2 < 0 := by
  rw [cart,Q_eq ht,Kstar_eq ht]
  have hp := Coords.inside (b:=true) ht
  exact ⟨((one_div_pos.mpr (pow_pos G_pos 2)).trans hp.1).ne',
    neg_ne_zero.mpr ((one_div_pos.mpr (pow_pos G_pos 2)).trans hp.2.1).ne',thetaDen_neg ht⟩

theorem radial_form (hr : Valid j s r) :
    form (cart j s r) (radial j s r) =
      -Aux.thetaDen (cart j s r).1 (cart j s r).2 * Denom j true s r := by
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hD : HasDerivAt (fun u => deficit j (cart j s u)) (d2 (A j true) s r) r := by
    apply (d2_has hr.smooth).congr_of_eventuallyEq
    have h : ContinuousAt (fun u => (s,u)) r := continuousAt_const.prodMk continuousAt_id
    exact (h.eventually hr.near).mono (fun _ hz => deficit_eq hz)
  rw [deficit_form (radial_D hr.inside) hD (L_ne hr.inside) hq hk ht.ne,radial_theta]
  rfl

theorem radial_pos (hr : Valid j s r) : 0 < form (cart j s r) (radial j s r) := by
  rw [radial_form hr]
  exact mul_pos (neg_pos.mpr (domain hr.inside).2.2) hr.margin

theorem multiplier_pos (hr : Valid j s r) : 0 < speed j s r :=
  speed_pos hr.inside hr.positive (radial_pos hr)

private theorem slope_cancel (u z p w rho : ℝ) (hz : z ≠ 0) (hq : z+rho*p ≠ 0) :
    let d := (rho*((p*u-w*z)/(z+rho*p))-u)/z
    u+z*d+rho*(p*d+w) = 0 := by
  dsimp
  field_simp
  ring

theorem trajectory {g : ℝ → ℝ} (hg : g s ∈ Scalar.strip j)
    (hd : HasDerivAt g (sigma * H j true s (g s)) s) :
    HasDerivAt (fun t => location j t (R j true t (g t)))
      (speed j s (R j true s (g s)) • field (location j s (R j true s (g s)))) s := by
  let u := fun t => R j true t (g t)
  let d := (sigma*H j true s (g s)-d1 (A j true) s (u s)) / d2 (A j true) s (u s)
  have hr : Valid j s (u s) := R_valid s hg
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hh : HasDerivAt (fun t => deficit j (cart j t (u t)))
      (d1 (A j true) s (u s) + d2 (A j true) s (u s)*d) s := by
    have hv := along hr.smooth (hasDerivAt_id' s) hu
    simp only [mul_one] at hv
    apply hv.congr_of_eventuallyEq
    exact ((continuousAt_id.prodMk hu.continuousAt).eventually hr.near).mono
      (fun _ hz => deficit_eq hz)
  have hc : d1 (A j true) s (u s) + d2 (A j true) s (u s)*d +
      sigma*(rad j true s (u s)*d+ang j true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hr.growth.ne' hr.margin.ne'
  have hz : form (cart j s (u s)) (tangent j s (u s) d) = 0 := by
    rw [deficit_form (tangent_D hr.inside hu) hh (L_ne hr.inside) hq hk ht.ne, tangent_theta,
      hc,mul_zero]
  exact location_D hr.inside hu (radial_pos hr) hz

end
end Annular77.Physical

/-!
# Forward first returns on both half-annuli

Physical time increases with angle. The radial coordinate at angle
zero identifies the outer half of the section, so the other crossing
of the full line lies outside the marked set.
-/
namespace Annular77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
local notation "D" => (2*Real.pi)
variable {j : Bool} {s h : ℝ}

def line (j : Bool) := lineFor j (R j true 0)
def radius (j : Bool) (h s : ℝ) := R j true s (Scalar.flow (H j) h s)
def path (j : Bool) (h s : ℝ) := location j s (radius j h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_valid (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) (hs : s ∈ Icc 0 D) :
    Valid j s (radius j h s) := R_valid s (Scalar.mem C hh (time_mem hs))

theorem line_mark (hh : h ∈ Scalar.strip j) :
    (line j).mark h = location j 0 (R j true 0 h) := mark (R_tile hh)

theorem mark_energy (hh : h ∈ Scalar.strip j) :
    Chart.energy ((line j).mark h) = 2*eps*Real.log eps - h := by
  rw [line_mark hh,energy (R_tile hh),A_R hh,base]

theorem path_initial (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h 0 = (line j).mark h := by
  rw [path,radius,Scalar.initial C hh,line_mark (Scalar.launch_subset hh)]

theorem path_terminal (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h D = (line j).mark (Scalar.ret (H j) h) := by
  have hm := Scalar.mem C hh Scalar.end_time
  have he := R_period (b:=true) (s:=0) hm
  rw [zero_add] at he
  rw [path,radius,he,location_period,Scalar.ret,line_mark hm]

theorem first_segment (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    ∃ a : Segment field, a.path 0 = (line j).mark h ∧
      a.path a.T = (line j).mark (Scalar.ret (H j) h) ∧
      a.path '' Ioo 0 a.T = path j h '' Ioo 0 D := by
  let l := fun s => speed j s (radius j h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hv := radius_valid C hh hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (b:=true) hm hd).continuousAt hv.inside
      (radial_pos hv).ne').continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, 0 < l s := fun _ hs => multiplier_pos (radius_valid C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path j h) (l s • field (path j h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  obtain ⟨a,h0,hD,he⟩ := segment_pos full_turn hc hp hd
  exact ⟨a,h0.trans (path_initial C hh),hD.trans (path_terminal C hh),he⟩

theorem line_regular (hh : h ∈ Scalar.strip j) :
    ContDiffAt ℝ 1 (line j).param h ∧ deriv (line j).param h ≠ 0 := by
  have hv := R_valid 0 hh
  have hs : ContDiffAt ℝ 1 (R j true 0) h :=
    (R_smooth (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  have hf := sectionZ_smooth hv.inside
  refine ⟨hf.comp h hs, ?_⟩
  have hd := (hf.differentiableAt_one.hasDerivAt.comp h (R_h (b:=true) (s:=0) hh)).deriv
  change deriv (sectionZ j ∘ R j true 0) h ≠ 0
  rw [hd]
  exact mul_ne_zero (sectionZ_regular hv.inside) (inv_ne_zero hv.growth.ne')

theorem line_injective (j : Bool) : InjOn (line j).param (Scalar.strip j) := by
  intro x hx y hy he
  have hm : (line j).mark x = (line j).mark y := by rw [Line.mark,Line.mark,he]
  have hv := congrArg Chart.energy hm
  rw [mark_energy hx,mark_energy hy] at hv
  exact sub_right_inj.mp hv

def band (C : Scalar.Bounds j (H j)) : Band field (Scalar.launch j) (Scalar.ret (H j)) where
  line := line j
  backward := false
  segment := fun _ hh => (first_segment C hh).choose
  initial := fun _ hh => (first_segment C hh).choose_spec.1
  terminal := fun _ hh => (first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨q,hq,he⟩
    have hmem : (line j).mark q ∈ path j h '' Ioo 0 D :=
      (first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,hs'⟩ := hmem
    have hv := radius_valid C hh (Ioo_subset_Icc_self hs)
    have hz := R_valid 0 (Scalar.launch_subset hq)
    rw [line_mark (Scalar.launch_subset hq),path] at hs'
    exact avoids hs hv.inside hz.inside hv.positive hz.positive hs'
  isOpen := isOpen_Ioo
  injective := (line_injective j).mono Scalar.launch_subset
  regular := fun _ hh => (line_regular (Scalar.launch_subset hh)).1.contDiffWithinAt
  transverse := by
    intro h hh
    have hs := Scalar.launch_subset hh
    have hv := R_valid 0 hs
    refine ⟨(line_regular hs).2, ?_⟩
    rw [line_mark hs]
    exact transverse hv.inside (radial_pos hv)

theorem band_point (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path j h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨0,⟨le_rfl,full_turn.le⟩,
      (first_segment C hh).choose_spec.1.trans (path_initial C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨D,⟨full_turn.le,le_rfl⟩,
      (first_segment C hh).choose_spec.2.1.trans (path_terminal C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path j h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    (if j then 0 < (((band C).segment h hh).path t).2 else (((band C).segment h hh).path t).2 < 0) ∧
      Chart.ellipse (((band C).segment h hh).path t) < 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side (radius_valid C hh hs).inside

theorem band_energy (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy ((line j).mark h)| ≤ tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm,base,
    mark_energy (Scalar.launch_subset hh),sub_sub_sub_cancel_left,abs_sub_comm]
  exact Scalar.drift C hh (time_mem hs)

theorem base_bounds (j : Bool) : -(1/2) < base j ∧ base j ≤ 0 := by
  have hs : eps ≤ 1/10^16 := by
    have h := pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num : (1/100:ℝ) ≤ 1)) (by decide : 1 ≤ 10)
    rw [pow_one] at h
    exact (eps_small.le.trans h).trans (tiny_le 16 (by decide))
  have hl : -(2*10^9) ≤ Real.log eps := by
    rw [eps_power,Real.log_pow]
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
    norm_num at he ⊢
    linarith only [he]
  have h1 := mul_le_mul_of_nonneg_left hl eps_pos.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos eps_pos.le
    (Real.log_nonpos eps_pos.le (hs.trans (by norm_num)))
  unfold base
  constructor <;> linarith only [h1,h2,hs]

theorem band_height (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    Chart.energy (((band C).segment h hh).path t) ∈ Ioo (-53) (-5) := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm]
  have hu : hi j ≤ 30 := le_rfl
  constructor <;> linarith only [hm.1,hm.2,hu,(base_bounds j).1,(base_bounds j).2]

end
end Annular77.Physical
