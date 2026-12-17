import Quartic75.Full.FOData
import Quartic75.Low.LOEndBase
import Quartic75.Low.LOLog

/-! # Uniform range of the squared radius on the band of full ovals -/
namespace Full75
open Quartic75 Set LowChord.Bounds
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {C h : ℝ}

theorem pointQ : 933/1000 ≤ Aux.Q U0 W0 ∧ Aux.Q U0 W0 ≤ 934/1000 := by
  have hh := (QF Dyadic.Contact.xi_within).range 933 934 1000 (by decide +kernel)
  push_cast at hh
  exact hh

theorem pointK : 26/100 ≤ Aux.K U0 W0 ∧ Aux.K U0 W0 ≤ 29/100 := by
  have ha := XF true Dyadic.Contact.xi_within
  have hb := XF false Dyadic.Contact.xi_within
  have hh := ((oneF.sub (pF.mul ha.sq)).sub (qF.mul hb.sq)).range 26 29 100 (by decide +kernel)
  push_cast at hh
  exact hh

theorem T_bounds : -72/1000 < Chart.T ∧ Chart.T < -67/1000 := by
  have hp : LowChord.LogOK 933 934 1000 (-695) (-680) 10000 := by decide +kernel
  have hq : LowChord.LogOK 26 29 100 (-14) (-12) 10 := by decide +kernel
  have hl := hp.bounds (x:=Aux.Q U0 W0) (by push_cast; exact pointQ)
  have hr := hq.bounds (x:=Aux.K U0 W0) (by push_cast; exact pointK)
  push_cast at hl hr
  have he : Real.log (Aux.Q U0 W0) + Real.log (Aux.K U0 W0)/Chart.m = Chart.T :=
    Dyadic.Contact.xi_height
  have ha : -2/1000 ≤ Real.log (Aux.K U0 W0)/Chart.m :=
    (le_div_iff₀ Chart.m_pos).mpr (by linarith only [Chart.m_bounds.1,hr.1])
  have hb := div_nonpos_of_nonpos_of_nonneg (show Real.log (Aux.K U0 W0) ≤ 0 by linarith only [hr.2])
    Chart.m_pos.le
  constructor <;> linarith only [he,hl.1,hl.2,ha,hb]

namespace Radius

theorem conics (hc : C ∈ Ioo 1 13) {r : ℝ} (hr : r ∈ Icc (61/1000) (71/1000)) :
    92/100 < 1-r ∧ 1-r ≤ 1 ∧ 7/100 < 1-C*r ∧ 1-C*r ≤ 1 := by
  have hl := mul_le_mul hc.2.le hr.2 (show 0 ≤ r by linarith only [hr.1]) (by norm_num)
  have hu := mul_nonneg (show 0 ≤ C by linarith only [hc.1]) (show 0 ≤ r by linarith only [hr.1])
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hr.1,hr.2]

private theorem lower (hc : C ∈ Ioo 1 13) : -66/1000 < energy C (61/1000) := by
  have ha := (show LowChord.LogOK 939 939 1000 (-63) (-62) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  have hb := (show LowChord.LogOK 2 2 10 (-17) (-15) 10 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at ha hb
  have ht := Real.log_le_log (show (0:ℝ) < 2/10 by norm_num)
    (show 2/10 ≤ 1-C*(61/1000) by linarith only [hc.2])
  have he : -3/1000 < Real.log (1-C*(61/1000))/Chart.m :=
    (lt_div_iff₀ Chart.m_pos).mpr (by linarith only [hb.1,ht,Chart.m_bounds.1])
  rw [energy,show (1:ℝ)-61/1000 = 939/1000 by ring]
  linarith only [ha.1,he]

private theorem upper (hc : C ∈ Ioo 1 13) : energy C (71/1000) ≤ -73/1000 := by
  have ha := (show LowChord.LogOK 929 929 1000 (-74) (-73) 1000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at ha
  have ht : Real.log (1-C*(71/1000))/Chart.m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith only [hc.2]) (by linarith only [hc.1]))
      Chart.m_pos.le
  rw [energy,show (1:ℝ)-71/1000 = 929/1000 by ring]
  linarith only [ha.2,ht]

theorem deriv (hc : C ∈ Ioo 1 13) {r : ℝ} (hr : r ∈ Icc (61/1000) (71/1000)) :
    HasDerivAt (energy C) (-1/(1-r)-C/(1-C*r)/Chart.m) r := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have h := hasDerivAt_id' r
  apply (((h.const_sub 1).log hz.ne').add ((((h.const_mul C).const_sub 1).log hk.ne').div_const Chart.m)).congr_deriv
  ring

theorem negative (hc : C ∈ Ioo 1 13) {r : ℝ} (hr : r ∈ Icc (61/1000) (71/1000)) :
    -1/(1-r)-C/(1-C*r)/Chart.m < 0 := by
  have hs := conics hc hr
  have hz : 0 < 1-r := lt_trans (by positivity) hs.1
  have hk : 0 < 1-C*r := lt_trans (by positivity) hs.2.2.1
  have hp : 0 < C := zero_lt_one.trans hc.1
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (by norm_num) hz).trans (div_pos (div_pos hp hk) Chart.m_pos))

theorem anti (hc : C ∈ Ioo 1 13) : StrictAntiOn (energy C) (Icc (61/1000) (71/1000)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (deriv hc hs).continuousAt.continuousWithinAt)
  intro t ht
  rw [(deriv hc (interior_subset ht)).deriv]
  exact negative hc (interior_subset ht)

theorem spec (hc : C ∈ Ioo 1 13) (hh : h ∈ band) :
    z C h ∈ radii ∧ energy C (z C h) = Chart.T+h := by
  apply Classical.epsilon_spec (p:=fun r => r ∈ radii ∧ energy C r = Chart.T+h)
  have hu : Chart.T+h < energy C (61/1000) := by linarith only [T_bounds.2,hh.2,lower hc]
  have hl : energy C (71/1000) < Chart.T+h := by linarith only [T_bounds.1,hh.1,upper hc]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (61:ℝ)/1000 ≤ 71/1000 by norm_num)
    (fun _ ht => (deriv hc ht).continuousAt.continuousWithinAt) ⟨hl.le,hu.le⟩
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by intro h;rw [h,he] at hu;exact hu.false),
    lt_of_le_of_ne hx.2 (by intro h;rw [← h,he] at hl;exact hl.false)⟩,he⟩

theorem unique (hc : C ∈ Ioo 1 13) (hh : h ∈ band) {x : ℝ}
    (hx : x ∈ radii) (he : energy C x = Chart.T+h) : z C h = x :=
  (anti hc).injOn (Ioo_subset_Icc_self (spec hc hh).1) (Ioo_subset_Icc_self hx) ((spec hc hh).2.trans he.symm)

end Radius
end
end Full75

