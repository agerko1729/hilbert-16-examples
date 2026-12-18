import Quartic77.Full.FORays
import Quartic77.LogCheck
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The radius of the ovals above the central contact -/
namespace Full77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {C h : ℝ}

theorem pointQ : 919/1000 ≤ Aux.Q U0 W0 ∧ Aux.Q U0 W0 ≤ 920/1000 := by
  have h := J0_bounds
  unfold J0 at h
  unfold Aux.Q
  constructor <;> linarith only [h.1,h.2]

theorem pointK : 1/10 ≤ Aux.K U0 W0 ∧ Aux.K U0 W0 ≤ 1 := Quartic77.Fixed.Dyadic.Contact.xi_K

theorem T_bounds : -86/1000 < Chart.T ∧ Chart.T < -83/1000 := by
  have hp : Low77.LogOK 919 920 1000 (-846) (-831) 10000 := by decide +kernel
  have hq : Low77.LogOK 1 10 10 (-24) 0 10 := by decide +kernel
  have hl := hp.bounds (x:=Aux.Q U0 W0) (by push_cast; exact pointQ)
  have hr := hq.bounds (x:=Aux.K U0 W0) (by push_cast; norm_num; exact pointK)
  push_cast at hl hr
  have he : Real.log (Aux.Q U0 W0) + Real.log (Aux.K U0 W0)/Chart.m = Chart.T :=
    Quartic77.Fixed.Dyadic.Contact.xi_height
  rw [Chart.m_eq] at he
  constructor <;> linarith only [he,hl.1,hl.2,hr.1,hr.2]

namespace Radius

theorem conics (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc (77/1000) (84/1000)) :
    91/100 < 1-r ∧ 1-r ≤ 1 ∧ 7/100 < 1-C*r ∧ 1-C*r ≤ 1 := by
  have hl := mul_le_mul hc.2.le hr.2 (show 0 ≤ r by linarith only [hr.1]) (by norm_num)
  have hu := mul_nonneg (show 0 ≤ C by linarith only [hc.1]) (show 0 ≤ r by linarith only [hr.1])
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hr.1,hr.2]

private theorem lower (hc : C ∈ Ioo 1 11) : -82/1000 < energy C (77/1000) := by
  have ha := (show Low77.LogOK 923 923 1000 (-81) (-80) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  have hb := (show Low77.LogOK 15 15 100 (-20) (-18) 10 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at ha hb
  have ht := Real.log_le_log (show (0:ℝ) < 15/100 by norm_num)
    (show 15/100 ≤ 1-C*(77/1000) by linarith only [hc.2])
  have he : -1/1000 < Real.log (1-C*(77/1000))/Chart.m :=
    (lt_div_iff₀ Chart.m_pos).mpr (by linarith only [hb.1,ht,Chart.m_bounds.1])
  rw [energy,show (1:ℝ)-77/1000 = 923/1000 by ring]
  linarith only [ha.1,he]

private theorem upper (hc : C ∈ Ioo 1 11) : energy C (84/1000) ≤ -87/1000 := by
  have ha := (show Low77.LogOK 916 916 1000 (-88) (-87) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at ha
  have ht : Real.log (1-C*(84/1000))/Chart.m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith only [hc.2]) (by linarith only [hc.1]))
      Chart.m_pos.le
  rw [energy,show (1:ℝ)-84/1000 = 916/1000 by ring]
  linarith only [ha.2,ht]

theorem deriv (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc (77/1000) (84/1000)) :
    HasDerivAt (energy C) (-1/(1-r)-C/(1-C*r)/Chart.m) r := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have h := hasDerivAt_id' r
  apply (((h.const_sub 1).log hz.ne').add ((((h.const_mul C).const_sub 1).log hk.ne').div_const Chart.m)).congr_deriv
  ring

theorem negative (hc : C ∈ Ioo 1 11) {r : ℝ} (hr : r ∈ Icc (77/1000) (84/1000)) :
    -1/(1-r)-C/(1-C*r)/Chart.m < 0 := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have hp : 0 < C := zero_lt_one.trans hc.1
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (by norm_num) hz).trans (div_pos (div_pos hp hk) Chart.m_pos))

theorem anti (hc : C ∈ Ioo 1 11) : StrictAntiOn (energy C) (Icc (77/1000) (84/1000)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (deriv hc hs).continuousAt.continuousWithinAt)
  intro t ht
  rw [(deriv hc (interior_subset ht)).deriv]
  exact negative hc (interior_subset ht)

theorem spec (hc : C ∈ Ioo 1 11) (hh : h ∈ band) :
    z C h ∈ radii ∧ energy C (z C h) = Chart.T+h := by
  apply Classical.epsilon_spec (p:=fun r => r ∈ radii ∧ energy C r = Chart.T+h)
  have hu : Chart.T+h < energy C (77/1000) := by linarith only [T_bounds.2,hh.2,lower hc]
  have hl : energy C (84/1000) < Chart.T+h := by linarith only [T_bounds.1,hh.1,upper hc]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (77:ℝ)/1000 ≤ 84/1000 by norm_num)
    (fun _ ht => (deriv hc ht).continuousAt.continuousWithinAt) ⟨hl.le,hu.le⟩
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by intro h;rw [h,he] at hu;exact hu.false),
    lt_of_le_of_ne hx.2 (by intro h;rw [← h,he] at hl;exact hl.false)⟩,he⟩

theorem unique (hc : C ∈ Ioo 1 11) (hh : h ∈ band) {x : ℝ}
    (hx : x ∈ radii) (he : energy C x = Chart.T+h) : z C h = x :=
  (anti hc).injOn (Ioo_subset_Icc_self (spec hc hh).1) (Ioo_subset_Icc_self hx) ((spec hc hh).2.trans he.symm)

end Radius
end
end Full77
