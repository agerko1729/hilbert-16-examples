import Quartic77.Upper.Fast
import Quartic77.Upper.Arc

/-! A low-energy closed orbit must meet the narrow ellipse band. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear
theorem q_cont : Continuous (fun z : Plane => Q z.1 z.2) := by
  unfold Q Fixed.Chart.Q Fixed.Aux.Q Fixed.Aux.U Fixed.Aux.W;fun_prop
theorem k_cont : Continuous (fun z : Plane => K z.1 z.2) := by
  unfold K Fixed.Chart.K Fixed.Aux.K Fixed.Aux.U Fixed.Aux.W;fun_prop
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
theorem sign : ∃ s : ℝ, s^2 = 1 ∧ ∀ t, 0 < s*L (l.y t) := by
  obtain ⟨w,hw⟩ := l.one_side
  obtain hh|hh := lt_or_ge w 0
  · exact ⟨-1,by norm_num,fun t => by
      have hi := neg_of_mul_pos_right (hw t) hh.le
      change L (l.y t) < 0 at hi
      linarith only [hi]⟩
  · exact ⟨1,by norm_num,fun t => by rw [one_mul];exact pos_of_mul_pos_right (hw t) hh⟩

theorem quick (hl : l.small) {t : ℝ} (hk : band ≤ |K (l.x t) (l.y t)|)
    (hq : 1/1000 ≤ Q (l.x t) (l.y t)) : 10^8 < |l.u t| := by
  obtain ⟨s,hs,hL⟩ := l.sign
  obtain ⟨r,hr,he⟩ := choose_sign (K (l.x t) (l.y t))
  have hi := (hl t).fast (l.inside t) hs hr (hL t) (he.symm ▸ hk) hq
  rw [mul_assoc] at hi
  have hb := hi.trans_le (le_abs_self _)
  rw [unsign hs,unsign hr] at hb
  rwa [u,abs_neg]

theorem enters (hp : PeriodicOrbit Concrete.system Γ) (hl : l.small) :
    ∃ t, |K (l.x t) (l.y t)| ≤ band := by
  by_contra! hn
  have orient : (∀ t, 0 < K (l.x t) (l.y t)) ∨ (∀ t, K (l.x t) (l.y t) < 0) := by
    by_contra! he
    obtain ⟨⟨i,h₁⟩,⟨j,h₂⟩⟩ := he
    obtain ⟨t,ht⟩ := intermediate_value_univ i j (k_cont.comp l.toLoop.continuous) ⟨h₁,h₂⟩
    change K (l.x t) (l.y t) = 0 at ht
    have hu := hn t
    rw [ht,abs_zero] at hu
    exact band_pos.le.not_gt hu
  rcases orient with hh|hh
  · obtain ⟨t,ht⟩ := l.max_all continuous_fst.continuousOn
    have he : 1*l.u t = 0 := l.stationary ht (l.step_x t 1)
    rw [one_mul] at he
    have hq := gapQ ((show -1/10000 ≤ (0:ℝ) by norm_num).trans (hh t).le)
    have hu := l.quick hl (hn t).le ((show (1/1000:ℝ) ≤ 1/100 by norm_num).trans hq)
    rw [he,abs_zero] at hu
    norm_num at hu
  obtain ⟨t,ht⟩ := l.max_all q_cont.continuousOn
  have he := l.stationary (f:=fun r => Q (l.x r) (l.y r)) ht (l.step_q t 1)
  rw [one_mul,one_mul,dq_eq] at he
  obtain ⟨i,hi⟩ := l.in_unit hp
  have hq : 1/1000 ≤ Q (l.x t) (l.y t) := hi.trans (ht i)
  have hu := l.quick hl (hn t).le hq
  have hL := (hl t).pressed (l.inside t) (hn t).le hq
  have hx := xaway (hh t).le (le_trans hL.le (by linarith only [cut_reg,cut_le]))
  have hj : |l.y t*l.v t| ≤ 2000 :=
    (Cap77.Geom.prod (l.inside t).right (slow (l.inside t))).trans (by norm_num)
  have hb : |l.x t*l.u t| ≤ 2000 := by
    rw [show l.x t*l.u t = -(l.y t*l.v t) by linarith only [he],abs_neg]
    exact hj
  rw [abs_mul] at hb
  linarith only [hb,mul_le_mul hx hu.le (show (0:ℝ) ≤ 10^8 by norm_num) (abs_nonneg _)]
end ChartLoop

end
end Quartic77.Upper
