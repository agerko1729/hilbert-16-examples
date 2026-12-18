import Quartic77.Model.Local

/-! # Extension at the degenerate chord -/
namespace Quartic77.Chord
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

variable {i : Bool} {h x : ℝ}

theorem stationarity : Contact.R ξ = 0 := by
  unfold Contact.R Contact.a Contact.b
  have hs := Contact.xi_stationary
  unfold Fixed.Aux.U Fixed.Aux.W at hs
  linear_combination -hs

/-- Retain the quadratic term of the tangent inequality at the wall maximum. -/
theorem parabolic (hq' : 0 < Contact.Q x) (hk' : 0 < Contact.K x)
    (he : Contact.height x = Chart.T-h) : (x-ξ)^2 ≤ h := by
  have hq : 0 < Contact.Q ξ := lt_of_lt_of_le (by norm_num) Contact.xi_Q.1
  have hk : 0 < Contact.K ξ := lt_of_lt_of_le (by norm_num) Contact.xi_K.1
  have hm := Chart.m_pos
  have ha := Contact.a_pos
  have qp : Contact.Q x = Contact.Q ξ - 2*ξ*(x-ξ) - (x-ξ)^2 := by
    simp only [Contact.Q, Chart.Q_formula]
    ring
  have kp : Contact.K x = Contact.K ξ + 2*(Contact.b-Contact.a*ξ)*(x-ξ) -
      Contact.a*(x-ξ)^2 := by
    unfold Contact.K Chart.K Fixed.Aux.K Fixed.Aux.U Fixed.Aux.W Contact.a Contact.b
    ring
  have hid : (Contact.Q x / Contact.Q ξ - 1) + (Contact.K x / Contact.K ξ - 1) / Chart.m =
      (x-ξ) * (2 * Contact.R ξ / (Contact.Q ξ * Contact.K ξ * Chart.m)) -
      (x-ξ)^2 * (1 / Contact.Q ξ + Contact.a / (Contact.K ξ * Chart.m)) := by
    rw [qp,kp,Contact.R]
    field_simp
    ring
  have hp : 1 ≤ 1 / Contact.Q ξ + Contact.a / (Contact.K ξ * Chart.m) := by
    have hq₁ : 1 ≤ 1/Contact.Q ξ := (le_div_iff₀ hq).mpr (by linarith only [Contact.xi_Q.2])
    exact hq₁.trans (le_add_of_nonneg_right (by positivity))
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq' hq)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hk' hk)
  rw [Real.log_div hq'.ne' hq.ne'] at h1
  rw [Real.log_div hk'.ne' hk.ne'] at h2
  have hh := add_le_add h1 (div_le_div_of_nonneg_right h2 hm.le)
  rw [hid,stationarity,mul_zero,zero_div,mul_zero,sub_div] at hh
  rw [←Contact.contact_eq] at he
  unfold Contact.height at he
  linarith only [hh,he,mul_le_mul_of_nonneg_left hp (sq_nonneg (x-ξ))]

theorem Endpoints.tiny {t : ℝ} (e : Endpoints i h) (ht : 0 < t) (hh : h < t^2) :
    ξ - t < L h ∧ R h < ξ + t := by
  have hl := parabolic e.contacts.apos.1 e.contacts.apos.2 e.contacts.left
  have hr := parabolic e.contacts.bpos.1 e.contacts.bpos.2 e.contacts.right
  constructor <;> nlinarith only [ht,hh,hl,hr]

def test0 (h : ℝ) := if 0 < h then test h else 0

theorem at_zero : test0 0 = 0 := by simp [test0]
theorem test_pos (hp : 0 < h) : test0 h = test h := if_pos hp

theorem deriv_pos (hh : h ∈ band i) : HasDerivAt test0 (deriv test h) h := by
  have he : test0 =ᶠ[𝓝 h] test := by
    filter_upwards [eventually_gt_nhds hh.1] with z hz
    exact test_pos hz
  exact (local_deriv hh).differentiableAt.hasDerivAt.congr_of_eventuallyEq he

theorem continuous_zero : ContinuousAt test0 0 := by
  have h0 : Rect true 0 ξ := by
    refine ⟨?_,?_⟩
    · rw [abs_zero]; exact sq_pos_of_pos (rad_pos true)
    · rw [sub_self,abs_zero]; exact rad_pos true
  let C := |E true 0 ξ| + 1
  have hp : 0 < C := by unfold C;positivity
  have he : ∀ᶠ p in 𝓝 ((0:ℝ),ξ), |E true p.1 p.2| < C :=
    h0.E_smooth.continuousAt.abs.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp he
  rw [Metric.continuousAt_iff]
  intro ε hε
  let t := min (rad true) (min d (ε/(2*C)))
  have ht : 0 < t := lt_min (rad_pos true) (lt_min hd (by positivity))
  have ht₀ : t ≤ rad true := min_le_left _ _
  have ht₁ : t ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : t*(2*C) ≤ ε := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min d (t^2),lt_min hd (sq_pos_of_pos ht),?_⟩
  intro h hdist
  rw [Real.dist_eq,sub_zero,lt_min_iff] at hdist
  rw [at_zero,Real.dist_eq,sub_zero]
  by_cases hh : 0 < h
  swap
  · rw [test0,if_neg hh,abs_zero];exact hε
  have hlt : h < t^2 := (le_abs_self h).trans_lt hdist.2
  have hm : h ∈ band true := ⟨hh,hlt.trans_le (pow_le_pow_left₀ ht.le ht₀ _)⟩
  have hs := endpoints hm
  have hab := hs.contacts.ab.le
  obtain ⟨hl,hr⟩ := hs.tiny ht hlt
  have hi (x : ℝ) (hx : x ∈ uIoc (L h) (R h)) : ‖E true h x‖ ≤ C := by
    rw [uIoc_of_le hab] at hx
    have ha : |x-ξ| < d := abs_lt.mpr (by constructor <;> linarith only [hl,hr,hx.1,hx.2,ht₁])
    have hu : dist (h,x) (0,ξ) < d := by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨hdist.1,ha⟩
    exact (hd' hu).le
  have hc := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [abs_of_nonneg (sub_nonneg.mpr hab),Real.norm_eq_abs] at hc
  rw [test_pos hh,local_eq hm,Leibniz.integral]
  have ht' := mul_lt_mul_of_pos_left (show R h-L h < 2*t by linarith only [hl,hr]) hp
  linarith only [hc,ht',ht₂]

end
end Quartic77.Chord
