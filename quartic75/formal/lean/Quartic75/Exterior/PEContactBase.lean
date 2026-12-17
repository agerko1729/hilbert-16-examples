import Quartic75.Exterior.PEData
import Quartic75.Low.LOEndBase
import Quartic75.Exterior.PKContactBase
import Quartic75.Exterior.EPConstants

/-! # Location estimates for the two earlier peak windows -/
namespace PeakEarly
noncomputable section
open Quartic75 Dyadic Set
set_option autoImplicit false
set_option exponentiation.threshold 1000
variable {F s : ℝ}
local notation "m" => Chart.m

namespace Locate
def left := Icc (-91/100:ℝ) (-5/10)
def right := Icc (epX false-1/10^85) (epX false)

theorem contact_a : 2 ≤ Contact.a := by
  have hp := LowChord.Bounds.aF.range 2 3 1 (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using hp.1

theorem Kfact (s : ℝ) : -K s = Contact.a*(epX false-s)*(epX true-s) := by
  rw [LowChord.K_split]
  ring

theorem kl (hs : s ∈ left) : 1 < -K s ∧ -K s ≤ 6 := by
  have h1 : 38/100 ≤ epX false-s := by linarith only [hs.2,LowChord.ep_left.1]
  have h2 : 14/10 ≤ epX true-s := by linarith only [hs.2,LowChord.ep_right.1]
  have h3 : epX false-s ≤ 1 := by linarith only [hs.1,LowChord.ep_left.2]
  have h4 : epX true-s ≤ 2 := by linarith only [hs.1,LowChord.ep_right.2]
  have hp : 0 ≤ epX false-s := by linarith only [h1]
  have hq : 0 ≤ epX true-s := by linarith only [h2]
  rw [Kfact]
  have ht := mul_le_mul contact_a h1 (by norm_num) Contact.a_pos.le
  have hu := mul_le_mul MidChord.Wall.a_bound h3 hp (by norm_num)
  constructor
  · exact lt_of_lt_of_le (by norm_num) (mul_le_mul ht h2 (by norm_num) (mul_nonneg Contact.a_pos.le hp))
  · linarith only [mul_le_mul hu h4 hq (by norm_num)]

theorem kr (hs : s ∈ right) : (epX false-s) ≤ -K s ∧ -K s ≤ 6/10^85 := by
  have h1 := sub_nonneg.mpr hs.2
  have h2 : epX false-s ≤ 1/10^85 := by linarith only [hs.1]
  have h3 : 1 ≤ epX true-s := by linarith only [hs.2,LowChord.ep_left.2,LowChord.ep_right.1]
  have h4 : epX true-s ≤ 2 := by linarith only [hs.1,LowChord.ep_left.1,LowChord.ep_right.2]
  have hp := mul_nonneg Contact.a_pos.le h1
  have hq := mul_le_mul MidChord.Wall.a_bound h2 h1 (by norm_num)
  rw [Kfact]
  constructor
  · exact (le_mul_of_one_le_left h1 (by linarith only [contact_a])).trans (le_mul_of_one_le_right hp h3)
  · linarith only [mul_le_mul hq h4 (show 0 ≤ epX true-s by linarith only [h3]) (by positivity)]

theorem ql (hs : s ∈ left) : 1/10 < Q s ∧ Q s < 1 := by
  rw [LowChord.Q_eq]
  change 1/10 < 1-d^2-s^2 ∧ 1-d^2-s^2 < 1
  constructor <;> nlinarith only [hs.1,hs.2,Peak75.d_bounds.1,Peak75.d_bounds.2]

theorem qr (hs : s ∈ right) : 919/1000 < Q s ∧ Q s < 9201/10000 := by
  have ha : -117/1000 ≤ s := by linarith only [hs.1,LowChord.ep_left.1]
  have hb : s ≤ -1167/10000 := by linarith only [hs.2,LowChord.ep_left.2]
  rw [LowChord.Q_eq]
  change 919/1000 < 1-d^2-s^2 ∧ 1-d^2-s^2 < 9201/10000
  constructor <;> nlinarith only [ha,hb,Peak75.d_sharp.1,Peak75.d_sharp.2]

theorem crest : 9201/10000 < A-1/10^100 ∧ A < 1 := by
  have hl := one_div_le_one_div_of_le (show (0:ℝ)<1253/100 by norm_num) Peak75.q_bounds.1.le
  have hu := one_div_pos.mpr Peak75.Coords.q_pos
  change 9201/10000 < 1-1/q-1/10^100 ∧ 1-1/q < 1
  constructor <;> linarith only [hl,hu]

theorem gap_eq (s : ℝ) : PKChord.Move.gap s = q*(A-s) := by
  change q*(1-s)-1 = q*(1-1/q-s)
  field_simp [Peak75.Coords.q_pos.ne']
  ring

theorem interior (hs : s ∈ left) : 0 < PKChord.Move.gap (Q s)+K s := by
  have hu : wallU s < 0 := by
    rw [show wallU s = c*s+e*d by unfold wallU Aux.U c e d; ring]
    nlinarith only [Peak75.c_bounds.1,hs.2,Peak75.d_bounds.1,Peak75.d_bounds.2,Peak75.e_bounds.2]
  have hd : PKChord.Move.gap (Q s)+K s = delta*(wallU s)^2 := by
    unfold PKChord.Move.gap PKChord.q Peak75.q Q K Contact.Q Contact.K Chart.Q Chart.K Aux.Q Aux.K
      delta wallU
    ring
  rw [hd]
  exact mul_pos ChordForm.delta_pos (sq_pos_of_neg hu)

theorem height {s : ℝ} (he : -K s = kAt F (Q s)) : Contact.height s = F := by
  change Real.log (Q s) + Real.log (K s)/m = _
  rw [←Real.log_neg_eq_log (K s),he,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

theorem small (hf : Window F) (hs : 919/1000 ≤ s) : kAt F s < 1/10^106 := by
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hv : Real.exp F / s ≤ 71/100 := (div_le_iff₀ hp).mpr (by linarith only [hf.2,hs])
  have he := Real.log_le_log (div_pos (Real.exp_pos F) hp) hv
  rw [Real.log_div (Real.exp_pos F).ne' hp.ne',Real.log_exp] at he
  have hh : m*(F-Real.log s) ≤ (730:ℕ)*Real.log (71/100) :=
    (mul_le_mul_of_nonneg_left he Chart.m_pos.le).trans
    (mul_le_mul_of_nonpos_right (by push_cast; linarith only [Chart.m_bounds.1])
      (Real.log_nonpos (by norm_num) (by norm_num)))
  have hu := Real.exp_le_exp.mpr hh
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<71/100)] at hu
  exact hu.trans_lt (by norm_num)

theorem large (hf : Window F) (hp : 0 < s) (hs : s ≤ 11/100) : 13 < kAt F s := by
  have hv : 112/110 ≤ Real.exp F / s := (le_div_iff₀ hp).mpr (by linarith only [hf.1,hs])
  have he := Real.log_le_log (by norm_num : (0:ℝ)<112/110) hv
  rw [Real.log_div (Real.exp_pos F).ne' hp.ne',Real.log_exp] at he
  have hx := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<112/110 by norm_num)
  have h₁ : 1/56 ≤ F - Real.log s := by linarith only [hx,he]
  have h₂ := mul_le_mul Chart.m_bounds.1.le h₁ (by norm_num) Chart.m_pos.le
  unfold kAt
  linarith only [h₂,Real.add_one_le_exp (m*(F-Real.log s))]

end Locate
end
end PeakEarly
