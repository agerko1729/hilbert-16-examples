import Quartic75.Full.FOCart

/-! # Supporting hyperplane at the tangency and clearance of the wall -/
namespace Full75
open Quartic75 Set LowChord.Bounds
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Clearance
private abbrev Q₀ := Aux.Q U0 W0
private abbrev K₀ := Aux.K U0 W0
private abbrev sx := Dyadic.Contact.b - Dyadic.Contact.a*xi
private abbrev sy := e*p*U0-c*q*W0
private def slope := 2*d/Q₀+2*sy/(K₀*Chart.m)

private theorem sy_bounds : 0 ≤ sy ∧ sy ≤ 10 := by
  have ha := XF true Dyadic.Contact.xi_within
  have hb := XF false Dyadic.Contact.xi_within
  have hh := (((eF.mul pF).mul ha).sub ((cF.mul qF).mul hb)).range 0 10 1 (by decide +kernel)
  push_cast at hh
  simp only [div_one] at hh
  exact hh

private theorem Qp : 0 < Q₀ := lt_of_lt_of_le (by norm_num) pointQ.1
private theorem Kp : 0 < K₀ := lt_of_lt_of_le (by norm_num) pointK.1

private theorem slope_bounds : 0 < slope ∧ slope < 1 := by
  have h := mul_pos Kp Chart.m_pos
  have h₁ : 0 < 2*d/Q₀ := div_pos (by linarith only [d_bounds.1]) Qp
  have h₂ := div_nonneg (show 0 ≤ 2*sy by linarith only [sy_bounds.1]) h.le
  have h₃ : 2*d/Q₀ < 6/10 := (div_lt_iff₀ Qp).mpr (by
    have hz : 933/1000 ≤ Q₀ := pointQ.1
    linarith only [hz,d_bounds.2])
  have h₄ : 2*sy/(K₀*Chart.m) < 4/10 := (div_lt_iff₀ h).mpr (by
    have hz : 26/100 ≤ K₀ := pointK.1
    have hr := mul_le_mul hz Chart.m_bounds.1.le (by norm_num) Kp.le
    linarith only [hr,sy_bounds.2])
  unfold slope
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem qt (x y : ℝ) : Chart.Q x y-Q₀ ≤ -2*xi*(x-xi)+2*d*(y+d) := by
  change Chart.Q x y-Chart.Q xi (-d) ≤ _
  rw [Chart.Q_formula, Chart.Q_formula]
  nlinarith only [sq_nonneg (x-xi),sq_nonneg (y+d)]

private theorem kt (x y : ℝ) : Chart.K x y-K₀ ≤ 2*sx*(x-xi)+2*sy*(y+d) := by
  have he : Chart.K x y-K₀ =
      2*sx*(x-xi)+2*sy*(y+d) - (p*(Aux.U x y-U0)^2+q*(Aux.W x y-W0)^2) := by
    unfold K₀ sx sy U0 W0 Dyadic.Contact.a Dyadic.Contact.b Chart.K Aux.K Aux.U Aux.W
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
    Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m-Chart.T ≤ slope*(y+d) := by
  have hi : Real.log Q₀+Real.log K₀/Chart.m = Chart.T := Dyadic.Contact.xi_height
  have hs : Q₀*sx-Chart.m*xi*K₀=0 := Dyadic.Contact.xi_stationary
  have ha := (lg Qp hq).trans (div_le_div_of_nonneg_right (qt x y) Qp.le)
  have hb := (lg Kp hk).trans (div_le_div_of_nonneg_right (kt x y) Kp.le)
  calc
    _ = (Real.log (Chart.Q x y)-Real.log Q₀) +
      (Real.log (Chart.K x y)-Real.log K₀)/Chart.m := by rw [← hi]; ring
    _ ≤ _ := add_le_add ha (div_le_div_of_nonneg_right hb Chart.m_pos.le)
    _ = slope*(y+d) := by
      unfold slope
      field_simp [Qp.ne',Kp.ne',Chart.m_pos.ne']
      linear_combination (x-xi)*hs

theorem bound (x y : ℝ) (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y)
    {h : ℝ} (hp : 0 < h) (he : Real.log (Chart.Q x y)+Real.log (Chart.K x y)/Chart.m=Chart.T+h) :
    h ≤ Aux.L y := by
  have ht := tangent x y hq hk
  rw [he,add_sub_cancel_left] at ht
  have hl : 0 < y+d := (mul_pos_iff_of_pos_left slope_bounds.1).mp (lt_of_lt_of_le hp ht)
  exact ht.trans (mul_le_of_le_one_left hl.le slope_bounds.2.le)
end Clearance

theorem Rays.Regular.clear {r : Rays} (G : r.Regular) (t : ℝ) {h : ℝ} (hh : h ∈ strip) :
    h ≤ Aux.L (r.y t h) := by
  have hb := strip_band hh
  apply Clearance.bound (r.x t h) (r.y t h) _ _ (lt_trans (by positivity) hh.1)
  · simp only [Chart.Q,Chart.K,r.Uid,r.Wid]
    exact G.height t hb
  · simp only [Chart.Q,r.Uid,r.Wid]
    exact G.Q_pos t hb
  · simp only [Chart.K,r.Uid,r.Wid]
    exact G.K_pos t hb

#print axioms Rays.Regular.clear
end
end Full75
