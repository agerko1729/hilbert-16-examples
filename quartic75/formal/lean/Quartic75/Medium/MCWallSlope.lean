import Quartic75.Medium.MCWallDeriv
import Quartic75.Medium.MCIntegrandBase

/-!
# Secant slopes of the wall height derivative

Differencing the two logarithmic derivatives directly gives a
coefficient between 2 and 2.30 throughout the interval.
-/
namespace MidChord
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false
variable {x y : ℝ}
local notation "ξ" => Contact.xi

namespace Wall
private def P (x : ℝ) := Contact.b - Contact.a*x

private theorem P_range (hx : x ∈ domain) : 0 ≤ P x ∧ P x ≤ 11/10 := by
  have hp : 0 ≤ x := by linarith only [hx.1]
  unfold P
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a_bound hp,hx.2,b_bound.1]
  · linarith only [mul_nonneg Contact.a_pos.le hp,b_bound.2]

private def slope (x y : ℝ) :=
  2 / Q y + 2*x*(x+y) / (Q x * Q y) + 2*Contact.a / (Chart.m * K y) +
    2*P x*(P x + P y) / (Chart.m * K x * K y)

private theorem diff_eq (hx : x ∈ domain) (hy : y ∈ domain) :
    df x - df y = slope x y * (y-x) := by
  have eq : Q y = Q x - (y-x)*(x+y) := by
    simp only [Q,Contact.Q,Chart.Q_formula]; ring
  have ek : K y = K x + (y-x)*(P x + P y) := by
    unfold K Contact.K Chart.K Aux.K Aux.W Aux.U P Contact.a Contact.b
    ring
  have ep : P y = P x - Contact.a*(y-x) := by unfold P; ring
  change -2*x/Q x + 2*P x/(Chart.m*K x) - (-2*y/Q y + 2*P y/(Chart.m*K y)) = _
  unfold slope
  field_simp [(Q_pos hx).ne', (Q_pos hy).ne', (K_pos hx).ne', (K_pos hy).ne', Chart.m_pos.ne']
  rw [eq,ek,ep]
  ring

private theorem slope_bounds (hx : x ∈ domain) (hy : y ∈ domain) :
    2 ≤ slope x y ∧ slope x y ≤ 23/10 := by
  have hxl : 0 ≤ x := by linarith only [hx.1]
  have hyl : 0 ≤ y := by linarith only [hy.1]
  have hxu : x ≤ 1/100 := by linarith only [hx.2]
  have hyu : y ≤ 1/100 := by linarith only [hy.2]
  have hxq := (Q_range hx).1
  have hyq := (Q_range hy).1
  have hxk := (K_range hx).1
  have hyk := (K_range hy).1
  have hqx := Q_pos hx
  have hqy := Q_pos hy
  have hkx := K_pos hx
  have hky := K_pos hy
  have hm := Chart.m_bounds.1
  have hm' := Chart.m_pos
  have ha := a_bound
  have ha' := Contact.a_pos
  obtain ⟨hpx,hpx'⟩ := P_range hx
  obtain ⟨hpy,hpy'⟩ := P_range hy
  unfold slope
  constructor
  · have ht : 2 ≤ 2 / Q y := (le_div_iff₀ hqy).mpr (by linarith only [(Q_bounds hy).2])
    exact ((ht.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · calc
      _ ≤ (2:ℝ)/(933/1000) + 2*(1/100)*(1/100+1/100)/((933/1000)*(933/1000)) +
          2*3/(735*(1/4)) + 2*(11/10)*(11/10+11/10)/(735*(1/4)*(1/4)) := by gcongr
      _ ≤ _ := by norm_num

theorem drop (hx : x ∈ domain) (hy : y ∈ domain) (hxy : x ≤ y) :
    2*(y-x) ≤ df x - df y ∧ df x - df y ≤ (23/10)*(y-x) := by
  rw [diff_eq hx hy]
  obtain ⟨hl,hu⟩ := slope_bounds hx hy
  exact ⟨mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxy)⟩

theorem df_lip (hx : x ∈ domain) (hy : y ∈ domain) :
    |df x-df y| ≤ 3*|x-y| := by
  obtain ⟨hl,hu⟩ := slope_bounds hx hy
  rw [diff_eq hx hy,abs_mul,abs_sub_comm y x,abs_of_nonneg (show 0 ≤ slope x y by linarith only [hl])]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _)

/-- Apply Cauchy's mean value theorem relative to the squared distance
    from tangency to transfer the derivative estimate to the height. -/
theorem height (hx : x ∈ domain) :
    (x-ξ)^2 ≤ Chart.T - f x ∧ Chart.T - f x ≤ 23/20*(x-ξ)^2 := by
  have he : f ξ = Chart.T := Contact.xi_height
  by_cases heq : x = ξ
  · rw [heq,he]; norm_num
  have aux {a b : ℝ} (ha : a ∈ domain) (hb : b ∈ domain) (hab : a < b) :
      ∃ z ∈ Ioo a b, ((b-ξ)^2-(a-ξ)^2)*df z = (f b-f a)*(2*(z-ξ)) := by
    have H : Icc a b ⊆ domain := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
    refine exists_ratio_hasDerivAt_eq_ratio_slope f df hab
      (fun _ ht => (f_der (H ht)).continuousAt.continuousWithinAt)
      (fun _ ht => f_der (H (Ioo_subset_Icc_self ht)))
      (fun z => (z-ξ)^2) (fun z => 2*(z-ξ)) (by fun_prop) ?_
    intro z _
    simpa using ((hasDerivAt_id z).sub_const ξ).pow 2
  have hz : ∃ z ∈ domain, z ≠ ξ ∧ (x-ξ)^2*df z = (f x-Chart.T)*(2*(z-ξ)) := by
    rcases lt_or_gt_of_ne heq with hl|hr
    · obtain ⟨z,hz,h⟩ := aux hx xi_mem hl
      rw [he] at h
      exact ⟨z,⟨hx.1.trans hz.1,hz.2.trans xi_mem.2⟩,hz.2.ne,by linear_combination -h⟩
    · obtain ⟨z,hz,h⟩ := aux xi_mem hx hr
      rw [he] at h
      exact ⟨z,⟨xi_mem.1.trans hz.1,hz.2.trans hx.2⟩,hz.1.ne',by linear_combination h⟩
  obtain ⟨z,hz,hn,hm⟩ := hz
  have hd := diff_eq xi_mem hz
  rw [stationary] at hd
  have ht : 2*(Chart.T-f x) = slope ξ z * (x-ξ)^2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hm + (x-ξ)^2*hd
  obtain ⟨hl,hu⟩ := slope_bounds xi_mem hz
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_right hl (sq_nonneg (x-ξ))]
  · linarith only [ht,mul_le_mul_of_nonneg_right hu (sq_nonneg (x-ξ))]

theorem right_slope (hx : x ∈ right) : -(1/100) ≤ df x ∧ df x ≤ -(1/1000) := by
  have k := drop xi_mem (right_sub hx) (by linarith only [turning.2,hx.1])
  rw [stationary] at k
  exact ⟨by linarith only [k.2,turning.1,hx.2],by linarith only [k.1,turning.2,hx.1]⟩

end Wall

theorem left_slope (hx : x ∈ left) : 1/1000 ≤ df x := by
  have k := (Wall.drop (left_sub hx) Wall.xi_mem (by linarith only [Wall.turning.1,hx.2])).1
  rw [Wall.stationary] at k
  linarith only [k,Wall.turning.1,hx.2]

end
end MidChord
