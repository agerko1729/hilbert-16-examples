import Quartic77.Upper.TouchSpeed
import Quartic77.Upper.TouchSmooth

/-! Derivative of the periodic gauge with the logarithm kept unexpanded. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
def smooth (t h : ℝ) := (χ false t h+χ true t h*speed t h)/(r t h*b t h)
def coeffZ (t h : ℝ) := (ka t h+d2 κ t h*speed t h)/(b t h)^2
def rate (t h : ℝ) := smooth t h+Z t h*coeffZ t h
def ideal (t h : ℝ) := χ false t h+Z t h*ka t h

variable (t : ℝ) {h : ℝ} (hh : h ∈ band) (hl : 0 < L t h)
include hh hl

theorem motion :
    r t h*(speed t h+eps*(ang.ell false t h+ang.ell true t h*speed t h)) =
      H false t h+H true t h*speed t h := by
  have hu : speed t h*V t h=N t h := div_mul_cancel₀ _ (vp t hh hl).ne'
  unfold V N at hu
  change r t h*(speed t h+eps*(ang.dy false t h/L t h+
    ang.dy true t h/L t h*speed t h)) = _
  field_simp
  linear_combination hu

theorem motionZ : b t h*speed t h + eps*(d1 Z t h+d2 Z t h*speed t h) =
    sigma*eps*(χ false t h+χ true t h*speed t h)/r t h := by
  have he := motion t hh hl
  rw [eq_div_iff (ru t hh).pos.ne']
  change (b t h*speed t h+eps*(part false Z t h+part true Z t h*speed t h))*r t h=_
  rw [dz t hh hl.ne' false,dz t hh hl.ne' true]
  simp only [b,r,χ,H,tag,Bool.false_eq_true,if_false,if_true,sig_eq] at he ⊢
  linear_combination he

omit hh hl in
private theorem rate_id {b r c w z a D U e s : ℝ} (hb : b ≠ 0) (hr : r ≠ 0)
    (he : b*w+e*D=s*e*c/r) :
    w*a+(e*(D*a)*b-e*z*(-s*(U*a)))/b^2 = s*e*(c/(r*b)+z*(U/b^2))*a := by
  rw [eq_div_iff hr] at he
  field_simp
  linear_combination a*b*he

omit hh hl in
theorem rate_der {u a : ℝ} {θ z : ℝ → ℝ} (hv : z u ∈ band) (hp : 0 < L (θ u) (z u))
    (ha : HasDerivAt θ a u) (hw : HasDerivAt z (speed (θ u) (z u)*a) u) :
    HasDerivAt (fun i => G (θ i) (z i)) (sigma*eps*rate (θ u) (z u)*a) u := by
  let t := θ u
  let h := z u
  let c := χ false t h+χ true t h*speed t h
  let D := d1 Z t h+d2 Z t h*speed t h
  let U := ka t h+d2 κ t h*speed t h
  have hz : HasDerivAt (fun i => Z (θ i) (z i)) (D*a) u := by
    apply (Full77.along (zd (θ u) hv hp.ne') ha hw).congr_deriv
    unfold D t h;ring
  have hk : HasDerivAt (fun i => κ (θ i) (z i)) (U*a) u := by
    apply (Full77.along (kd (θ u) hv) ha hw).congr_deriv
    unfold U t h
    rw [ka_eq (θ u) hv]
    ring
  have hb : HasDerivAt (fun i => b (θ i) (z i)) (-sigma*(U*a)) u := by
    apply ((hk.const_mul sigma).const_sub 1).congr_deriv
    ring
  have hg := (bu t hv).pos.ne'
  have hj := (ru t hv).pos.ne'
  apply (hw.add ((hz.const_mul eps).div hb hg)).congr_deriv
  exact rate_id (a:=a) (U:=U) (z:=Z t h) (c:=c) (D:=D) hg hj (motionZ t hv hp)

theorem ideal_der : HasDerivAt (fun u => Φ u h) (ideal t h-F false t h) t := by
  have k' := (d1_has (kd t hh)).congr_deriv (ka_eq t hh)
  have z' := (d1_has (zd t hh hl.ne')).congr_deriv (dz t hh hl.ne' false)
  have s' : HasDerivAt (fun u => ang.shift u h) (ang.ds false t h) t := ang_good.shift_has t hh false
  apply ((k'.mul z').add ((s'.pow 2).div_const (2*gamma*Chart.m))).congr_deriv
  simp only [ideal,F,D,denom,drive,move,extra,factor,step,tag,Bool.false_eq_true,if_false,
    zero_mul,sub_zero,add_zero,mul_one,div_one,mul_zero,χ,bias,v,P,κ,w,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [gp.ne',Chart.m_pos.ne',(ang_good.ab_pos t hh).ne']
  ring

end
end Full77.Touch
