import Quartic75.Exterior.PKData

/-! # Monotonicity of the peak height at the large-Q turn -/
namespace PKChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l : ℝ}

theorem b_der (l : ℝ) : HasDerivAt b (-tau l/q) l :=
  ((Real.hasDerivAt_exp l).const_sub (q-1)).div_const q

theorem F_der (hb : 0 < b l) : HasDerivAt F (1/Chart.m - tau l/(q*b l)) l := by
  apply (((b_der l).log hb.ne').add ((hasDerivAt_id' l).div_const Chart.m)).congr_deriv
  ring

theorem h_der (hb : 0 < b l) : HasDerivAt h (-(1/Chart.m - tau l/(q*b l))) l :=
  (F_der hb).const_sub Peak75.F0

theorem b_pos_of_scale (ht : tau l < 7/1000) : 0 < b l := by
  apply div_pos _ Peak75.Coords.q_pos
  linarith only [ht,Chart.q_bounds.1]

theorem rate_bounds (ht : tau l < 7/1000) :
    1/2000 < 1/Chart.m - tau l/(q*b l) ∧ 1/Chart.m - tau l/(q*b l) ≤ 1 := by
  have hq : 11 ≤ q*b l := by linarith only [qb l,ht,Chart.q_bounds.1]
  have hp : 0 < q*b l := lt_of_lt_of_le (by norm_num) hq
  have hs := div_le_div₀ (show (0:ℝ) ≤ 7/1000 by positivity) ht.le (by norm_num) hq
  have ha := one_div_le_one_div_of_le Chart.m_pos Chart.m_bounds.2.le
  have hb := one_div_le_one_div_of_le (show (0:ℝ)<735 by positivity) Chart.m_bounds.1.le
  constructor <;> linarith only [ha,hb,hs,div_pos (tau_pos l) hp]

theorem h_anti : StrictAntiOn h {l | tau l < 7/1000} := by
  intro x _ y hy hxy
  have hr {s} (hs : s ∈ Icc x y) : tau s < 7/1000 :=
    (Real.exp_le_exp.mpr hs.2).trans_lt hy
  have hh : StrictAntiOn h (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hs => (h_der (b_pos_of_scale (hr hs))).continuousAt.continuousWithinAt)
    intro s hs
    have ht := hr (interior_subset hs)
    rw [(h_der (b_pos_of_scale ht)).deriv]
    linarith only [(rate_bounds ht).1]
  exact hh ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

theorem Good.h_slope (ht : Good l) : |deriv h l| ≤ 1 := by
  rw [(h_der (b_pos_of_scale ht.scale)).deriv,abs_neg,
    abs_of_pos (lt_trans (by positivity) (rate_bounds ht.scale).1)]
  exact (rate_bounds ht.scale).2

end
end PKChord

