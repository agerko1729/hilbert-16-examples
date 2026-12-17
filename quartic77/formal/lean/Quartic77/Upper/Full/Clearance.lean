import Quartic77.Full.FORealStable

/-! # Quadratic clearance at the tangent ray -/
namespace Full77.Upper
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Clearance
private abbrev Q₀ := Aux.Q U0 W0
private abbrev K₀ := Aux.K U0 W0
private abbrev sx := (q-p)*c*e*d - (p*c^2+q*e^2)*xi
private abbrev sy := e*p*U0-c*q*W0
private def slope := 2*d/Q₀+2*sy/(K₀*Chart.m)

private theorem sy_bounds : 0 ≤ sy ∧ sy ≤ 10 := by
  obtain ⟨hl,hr⟩ := Quartic77.Fixed.Dyadic.ChordForm.xi_range
  have h : 0 ≤ xi := by linarith only [hl]
  have cp : 0 ≤ c := by linarith only [c_bounds.1]
  have ep : 0 ≤ e := by linarith only [e_bounds.1]
  have dp : 0 ≤ d := by linarith only [d_bounds.1]
  have pp : 0 ≤ p := by linarith only [p_bounds.1]
  have qp : 0 ≤ q := by linarith only [q_bounds.1]
  have hu : 0 ≤ U0 := by
    change 0 ≤ c*xi-e*(-d)
    linarith only [mul_nonneg cp h, mul_nonneg ep dp]
  have hw : W0 ≤ 0 := by
    change e*xi+c*(-d) ≤ 0
    have h₁ := mul_le_mul e_bounds.2.le hr.le h (by norm_num)
    have h₂ := mul_le_mul c_bounds.1.le d_bounds.1.le (by norm_num) cp
    change e*xi ≤ _ at h₁
    linarith only [h₁,h₂]
  have hn := J0_bounds.2
  unfold J0 at hn
  have hu' : U0 ≤ 1/2 := by nlinarith only [hn,sq_nonneg W0]
  have hw' : -W0 ≤ 1/2 := by nlinarith only [hn,sq_nonneg U0]
  unfold sy
  have ep' := mul_nonneg ep pp
  have cq' := mul_nonneg cp qp
  have epu := mul_le_mul (mul_le_mul e_bounds.2.le p_bounds.2.le pp (by norm_num))
    hu' hu (by norm_num)
  have cqw := mul_le_mul (mul_le_mul c_bounds.2.le q_bounds.2.le qp (by norm_num))
    hw' (neg_nonneg.mpr hw) (by norm_num)
  constructor
  · linarith only [mul_nonneg ep' hu, mul_nonpos_of_nonneg_of_nonpos cq' hw]
  · linarith only [epu,cqw]

private theorem Qp : 0 < Q₀ := lt_of_lt_of_le (by norm_num) pointQ.1
private theorem Kp : 0 < K₀ := lt_of_lt_of_le (by norm_num) pointK.1

private theorem slope_bounds : 0 < slope ∧ slope < 1 := by
  have h := mul_pos Kp Chart.m_pos
  have h₁ : 0 < 2*d/Q₀ := div_pos (by linarith only [d_bounds.1]) Qp
  have h₂ := div_nonneg (show 0 ≤ 2*sy by linarith only [sy_bounds.1]) h.le
  have h₃ : 2*d/Q₀ < 7/10 := (div_lt_iff₀ Qp).mpr (by
    have hz : 919/1000 ≤ Q₀ := pointQ.1
    linarith only [hz,d_bounds.2])
  have h₄ : 2*sy/(K₀*Chart.m) < 3/10 := (div_lt_iff₀ h).mpr (by
    have hz : 1/10 ≤ K₀ := pointK.1
    have hr := mul_le_mul hz Chart.m_bounds.1.le (by norm_num) Kp.le
    linarith only [hr,sy_bounds.2])
  unfold slope
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem qt (x y : ℝ) : Chart.Q x y-Q₀ ≤ -2*xi*(x-xi)+2*d*(y+d) - ((x-xi)^2+(y+d)^2) := by
  change Chart.Q x y-Chart.Q xi (-d) ≤ _
  rw [Chart.Q_formula, Chart.Q_formula]
  nlinarith only [sq_nonneg (x-xi),sq_nonneg (y+d)]

private theorem kt (x y : ℝ) : Chart.K x y-K₀ ≤ 2*sx*(x-xi)+2*sy*(y+d) := by
  have he : Chart.K x y-K₀ =
      2*sx*(x-xi)+2*sy*(y+d) - (p*(Aux.U x y-U0)^2+q*(Aux.W x y-W0)^2) := by
    unfold K₀ sx sy U0 W0 Chart.K Aux.K Aux.U Aux.W
    change 1-p*(c*x-e*y)^2-q*(e*x+c*y)^2-(1-p*(c*xi-e*(-d))^2-q*(e*xi+c*(-d))^2) =
      2*((q-p)*c*e*d-(p*c^2+q*e^2)*xi)*(x-xi)+2*(e*p*(c*xi-e*(-d))-c*q*(e*xi+c*(-d)))*(y+d) -
      (p*(c*x-e*y-(c*xi-e*(-d)))^2+q*(e*x+c*y-(e*xi+c*(-d)))^2)
    ring
  rw [he]
  have hp : 0 < p := lt_trans (by norm_num) p_bounds.1
  have hq : 0 < q := lt_trans (by norm_num) q_bounds.1
  exact sub_le_self _ (by positivity)

private theorem lg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y-Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

private theorem tangent (x y : ℝ) (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y) :
    Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m-Chart.T ≤ slope*(y+d) - ((x-xi)^2+(y+d)^2) := by
  have hi : Real.log Q₀+Real.log K₀/Chart.m = Chart.T := Quartic77.Fixed.Dyadic.Contact.xi_height
  have hs : Q₀*sx-Chart.m*xi*K₀=0 := by
    have ht := Quartic77.Fixed.Dyadic.Contact.xi_stationary
    change Chart.m*xi*K₀+Q₀*(p*c*(c*xi-e*(-d))+q*e*(e*xi+c*(-d)))=0 at ht
    unfold sx
    linear_combination -ht
  have ha := (lg Qp hq).trans (div_le_div_of_nonneg_right (qt x y) Qp.le)
  have hb := (lg Kp hk).trans (div_le_div_of_nonneg_right (kt x y) Kp.le)
  calc
    _ = (Real.log (Chart.Q x y)-Real.log Q₀) +
      (Real.log (Chart.K x y)-Real.log K₀)/Chart.m := by rw [← hi]; ring
    _ ≤ _ := add_le_add ha (div_le_div_of_nonneg_right hb Chart.m_pos.le)
    _ = slope*(y+d) - ((x-xi)^2+(y+d)^2)/Q₀ := by
      unfold slope
      field_simp [Qp.ne',Kp.ne',Chart.m_pos.ne']
      linear_combination 2*(x-xi)*hs
    _ ≤ _ := by
      gcongr
      exact le_div_self (by positivity) Qp (by unfold Q₀ Aux.Q; nlinarith [sq_nonneg U0,sq_nonneg W0])

theorem bound (x y : ℝ) (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y)
    {h : ℝ} (hp : 0 < h) (he : Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m=Chart.T+h) :
    h+((x-xi)^2+(y+d)^2) ≤ y+d := by
  have ht := tangent x y hq hk
  rw [he,add_sub_cancel_left] at ht
  have hv : h ≤ slope*(y+d) := by nlinarith only [ht,sq_nonneg (x-xi),sq_nonneg (y+d)]
  have hl : 0 < y+d := (mul_pos_iff_of_pos_left slope_bounds.1).mp (lt_of_lt_of_le hp hv)
  linarith only [ht, mul_le_of_le_one_left hl.le slope_bounds.2.le]

theorem two (x y : ℝ) (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y)
    {h : ℝ} (hp : 0 < h) (he : Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m=Chart.T+h) :
    h+((x-xi)^2+(y+d)^2) ≤ y+d ∧ h+((x+xi)^2+(y-d)^2) ≤ d-y := by
  have heq : Chart.Q (-x) (-y) = Chart.Q x y := by rw [Chart.Q_formula, Chart.Q_formula]; ring
  have hek : Chart.K (-x) (-y) = Chart.K x y := by unfold Chart.K Aux.K Aux.U Aux.W; ring
  refine ⟨bound x y hq hk hp he, ?_⟩
  have hz := bound (-x) (-y) (heq.symm ▸ hq) (hek.symm ▸ hk) hp (by rw [heq,hek];exact he)
  linarith only [hz]

theorem plane (x y : ℝ) (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y) :
    Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m-Chart.T ≤
      max (y+d) 0 - ((x-xi)^2+(y+d)^2) := by
  have h := tangent x y hq hk
  have hx := mul_le_mul_of_nonneg_left (le_max_left (y+d) 0) slope_bounds.1.le
  have hy := mul_le_of_le_one_left (le_max_right (y+d) 0) slope_bounds.2.le
  linarith only [h,hx,hy]

end Clearance

open CertReal

theorem rat_x (t h : ℝ) : rat.x t h = rat.lam t h*(xi*(1-t^2)+2*d*t) := by
  change c*(rat.lam t h*(U0*(1-t^2)-2*W0*t)) + e*(rat.lam t h*(W0*(1-t^2)+2*U0*t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination rat.lam t h*(xi*(1-t^2)+2*d*t)*rot

theorem rat_y (t h : ℝ) : rat.y t h = rat.lam t h*(-d*(1-t^2)+2*xi*t) := by
  change -e*(rat.lam t h*(U0*(1-t^2)-2*W0*t)) + c*(rat.lam t h*(W0*(1-t^2)+2*U0*t)) = _
  unfold U0 W0 Aux.U Aux.W
  linear_combination rat.lam t h*(-d*(1-t^2)+2*xi*t)*rot

theorem ray_lower {t h : ℝ} (ht : t ∈ span) (hh : h ∈ band) :
    1/5 ≤ (rat.lam t h)^2 := by
  rw [rat_good.lam_sq t hh,le_div_iff₀ (rat_good.pos t)]
  have hj := (J_range ht).2
  rw [J_eq] at hj
  linarith only [(Radius.spec (rat_good.C_bounds t) hh).1.1,hj]

theorem ray_dist {t h : ℝ} (ht : t ∈ span) (hh : h ∈ band) (u : ℝ) :
    t^2/20 ≤ (rat.x t h-u*xi)^2+(rat.y t h+u*d)^2 := by
  have he : (rat.x t h-u*xi)^2+(rat.y t h+u*d)^2 =
      J0*((rat.lam t h*(1-t^2)-u)^2 + 4*(rat.lam t h)^2*t^2) := by
    rw [rat_x,rat_y,norm_eq]; ring
  rw [he]
  have hl := mul_le_mul J0_bounds.1.le (ray_lower ht hh) (by norm_num) J0_pos.le
  nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg t),sq_nonneg t,
    mul_nonneg J0_pos.le (sq_nonneg (rat.lam t h*(1-t^2)-u))]

theorem sides {r : Rays} (g : r.Regular) (t : ℝ) {h : ℝ} (hh : h ∈ band) (hp : 0 < h) :
    h+((r.x t h-xi)^2+(r.y t h+d)^2) ≤ r.y t h+d ∧
    h+((r.x t h+xi)^2+(r.y t h-d)^2) ≤ d-r.y t h := by
  apply Clearance.two (r.x t h) (r.y t h) _ _ hp
  · simp only [Chart.Q,Chart.K,r.Uid,r.Wid]; exact g.height t hh
  · simp only [Chart.Q,r.Uid,r.Wid]; exact g.Q_pos t hh
  · simp only [Chart.K,r.Uid,r.Wid]; exact g.K_pos t hh

theorem wall_lower {t h : ℝ} (ht : t ∈ span) (hh : h ∈ band) (hp : 0 < h) :
    (h+t^2)/100 ≤ d^2-(rat.y t h)^2 := by
  have hl := ray_dist ht hh 1
  have hr := ray_dist ht hh (-1)
  obtain ⟨hla,hra⟩ := sides rat_good t hh hp
  have ha : h+t^2/20 ≤ d+rat.y t h := by linarith only [hl,hla]
  have hb : h+t^2/20 ≤ d-rat.y t h := by linarith only [hr,hra]
  have hd : 1/5 ≤ d := by linarith only [d_bounds.1]
  rcases le_total (rat.y t h) 0 with hy|hy
  · have hh := mul_le_mul ha (show 1/5 ≤ d-rat.y t h by linarith) (by norm_num)
      ((by positivity : 0 ≤ h+t^2/20).trans ha)
    linarith only [hh,hp]
  · have hh := mul_le_mul hb (show 1/5 ≤ d+rat.y t h by linarith) (by norm_num)
      ((by positivity : 0 ≤ h+t^2/20).trans hb)
    linarith only [hh,hp]

end
end Full77.Upper
