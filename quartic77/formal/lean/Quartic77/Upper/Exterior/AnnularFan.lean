import Quartic77.Upper.Exterior.RayEnergy

/-!
# Covering the auxiliary exterior by the annular coordinates

The point (0,−d) is strictly inside the ellipse. On each ray from
there, the positive ellipse root precedes every exterior point, and
the circle coordinate is strictly decreasing from the root onwards.
-/
namespace Annular77.Access
open Quartic77.Fixed Quartic77.Upper Set
open Clear (Safe)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {j : Bool} {x y z u v w : ℝ}

private theorem stereo (x z : ℝ) (hz : 0 < z) :
    ∃ u v : ℝ, |u| < 1 ∧ 0 < v ∧ x=v*(-2*u)/(1+u^2) ∧ z=v*(1-u^2)/(1+u^2) := by
  let v := Real.sqrt (x^2+z^2)
  have hp : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have he : v^2=x^2+z^2 := Real.sq_sqrt (by positivity)
  have hd := add_pos hp hz
  let u := -x/(v+z)
  have h₁ : u*(v+z) = -x := div_mul_cancel₀ _ hd.ne'
  have h₂ : u^2*(v+z) = v-z := by
    apply mul_right_cancel₀ hd.ne'
    rw [show u^2*(v+z)*(v+z)=(u*(v+z))^2 by ring,h₁]
    linarith only [he]
  have h₃ : (1+u^2)*(v+z)=2*v := by linarith only [h₂]
  have hu : u^2 < 1 := lt_of_mul_lt_mul_right (by linarith only [h₂,hz]) hd.le
  have hf : 1+u^2 ≠ 0 := by positivity
  refine ⟨u,v,abs_lt.mpr ⟨by nlinarith only [hu],by nlinarith only [hu]⟩,hp,?_,?_⟩
  · apply (eq_div_iff hf).mpr
    linear_combination (1+u^2)*h₁-u*h₃
  · apply (eq_div_iff hf).mpr
    linarith only [h₂]

structure Ray (j : Bool) (x y u v : ℝ) : Prop where
  angle : |u| < 1
  positive : 0 < v
  horiz : x = v*nx j u
  vert : y = -d+v*ny j u

theorem directions (hs : 0 < sgn j*Aux.L y) : ∃ u v, Ray j x y u v := by
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ := stereo (sgn j*x) (sgn j*Aux.L y) hs
  have hx : sgn j*x = v*(-2*u)/(1+u^2) := h₁
  have hy : sgn j*(y+d) = v*(1-u^2)/(1+u^2) := h₂
  refine ⟨u,v,hu,hv,?_,?_⟩ <;> cases j <;>
    simp only [nx,ny,sgn,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,div_eq_mul_inv] at hx hy ⊢ <;>
    linarith only [hx,hy]

namespace Ray
variable (h : Ray j x y u v)
include h

theorem coord :
    Aux.U x y = d*e+v*nu j u ∧ Aux.W x y = -(d*c)+v*nw j u := by
  rw [h.horiz,h.vert]
  change c*(v*nx j u)-e*(-d+v*ny j u) = _ ∧ e*(v*nx j u)+c*(-d+v*ny j u) = _
  unfold nu nw
  constructor <;> ring

theorem Q_eq : Chart.Q x y=1-d^2+2*d*ny j u*v-v^2 := by
  change 1-Aux.U x y^2-Aux.W x y^2 = _
  rw [h.coord.1,h.coord.2]
  linarith only [Coords.radial_sq j u v]

theorem K_eq : -Chart.K x y=a j u*(v-lam0 j u)*(v+lam1 j u) := by
  change -(1-p*Aux.U x y^2-q*Aux.W x y^2) = _
  rw [h.coord.1,h.coord.2,Coords.factor]
  linarith only [Coords.ellipse_poly j u v]

theorem order (hk : Chart.K x y < 0) : lam0 j u < v := by
  have ht := neg_pos.mpr hk
  rw [h.K_eq] at ht
  have hp := pos_of_mul_pos_left ht (add_pos h.positive (Coords.lam_pos j u).2).le
  exact sub_pos.mp (pos_of_mul_pos_right hp (by linarith only [(Coords.a_bounds j u).1]))

theorem Z_ok (hk : Chart.K x y < 0) :
    0 < v-d*ny j u ∧ Chart.Q x y < R0 j u := by
  have hp : 0 < D0 j u := by linarith only [(Coords.D0_bounds j u).1]
  have he : D0 j u < v-d*ny j u := sub_lt_sub_right (h.order hk) _
  refine ⟨hp.trans he,?_⟩
  rw [h.Q_eq]
  nlinarith only [Coords.D0_sq j u,he,hp]

theorem point_eq (hk : Chart.K x y < 0) (hw : w ∈ Icc 0 M) (he : Z j w u=Chart.Q x y) :
    point j w u = (x,y) := by
  have hp := (h.Z_ok hk).1
  have hr := Coords.D_sq (j:=j) (u:=u) hw
  rw [he,h.Q_eq] at hr
  have hf : lam j w u = v := by
    unfold lam
    nlinarith only [hr,hp,(Coords.D_bounds (j:=j) (u:=u) hw).1]
  unfold point
  rw [hf,h.horiz,h.vert]

end Ray

private theorem exists_Z (j : Bool) (u : ℝ) (h : 0 ≤ z) (hq : z ≤ R0 j u) :
    ∃ w ∈ Icc 0 M, Z j w u=z := by
  have hz : Continuous (fun w => Z j w u) := by
    have he := (stretch_smooth false).continuous
    unfold Z step
    fun_prop
  have h₀ : Z j 0 u = 0 := Coords.Z_small (by norm_num [cut])
  have h₁ : Z j M u = R0 j u := by
    rw [Coords.Z_large (by norm_num [cut,M]),step,div_self (by norm_num [M,cut])]
    ring
  obtain ⟨w,hp,he⟩ := intermediate_value_Icc (show 0 ≤ M by norm_num [M]) hz.continuousOn
    ⟨h₀.le.trans h,hq.trans h₁.ge⟩
  exact ⟨w,hp,he⟩

theorem represent (hs : 0 < sgn j*Aux.L y) (hq : 0 < Chart.Q x y) (hk : Chart.K x y < 0) :
    ∃ w ∈ Icc 0 M, ∃ u, |u| < 1 ∧ point j w u = (x,y) := by
  obtain ⟨u,v,hv⟩ := directions (x:=x) hs
  obtain ⟨w,hw,he⟩ := exists_Z j u hq.le (hv.Z_ok hk).2.le
  exact ⟨w,hw,u,hv.angle,hv.point_eq hk hw he⟩

end
end Annular77.Access
