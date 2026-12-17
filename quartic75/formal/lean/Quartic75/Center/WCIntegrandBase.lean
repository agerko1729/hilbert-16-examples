import Quartic75.Medium.MCIntegrandBase
import Quartic75.Center.WCWallContact

/-! # The wide level segment stays away from both coordinate axes -/
namespace WideChord
open Quartic75 Dyadic Function
noncomputable section
set_option autoImplicit false
export MidChord (delta_range)
variable {x z b : ℝ}

theorem wallU_pos (hx : x ∈ domain) : 0 < ChordForm.wallU x := by
  obtain ⟨hc,hc',he,he'⟩ := Chart.rotation_bounds
  have h := mul_le_mul_of_nonneg_left hx.1.le (show 0 ≤ (Data.c:ℝ) by linarith)
  have l := mul_le_mul he.le Chart.d_bounds.1.le (by norm_num)
    (show 0 ≤ (Data.e:ℝ) by linarith)
  unfold ChordForm.wallU Aux.U
  linarith only [h,l,hc']

theorem wallW_neg (hx : x ∈ domain) : ChordForm.wallW x < 0 := by
  obtain ⟨hc,hc',he,he'⟩ := Chart.rotation_bounds
  have h := mul_le_mul_of_nonneg_left hx.2.le (show 0 ≤ (Data.e:ℝ) by linarith)
  have l := mul_le_mul hc.le Chart.d_bounds.1.le (by norm_num)
    (show 0 ≤ (Data.c:ℝ) by linarith)
  unfold ChordForm.wallW Aux.W
  linarith only [h,l,he']

namespace Dens
def U (z b : ℝ) := ((Data.q:ℝ)*(1-z)-1+k z b) / ChordForm.delta
def W (z b : ℝ) := (1-(Data.p:ℝ)*(1-z)-k z b) / ChordForm.delta

theorem U_range (hz : z ∈ span) (hb : b ∈ right) :
    1/10000 ≤ U z b ∧ U z b ≤ 1 := by
  have hq : (1252/100:ℝ) ≤ Data.q := by
    have h : (1252/100:ℚ) ≤ Data.q := by linarith only [Data.q_bounds.1]
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    exact h'
  have h₁ := mul_le_mul hq (show 7273/100000 ≤ 1-z by linarith only [hz.2])
    (by norm_num) (show (0:ℝ) ≤ Data.q by linarith only [hq])
  have h₂ := mul_le_mul Chart.q_bounds.2.le (show 1-z ≤ 1/10 by linarith only [hz.1])
    (by linarith only [hz.2]) (by norm_num)
  obtain ⟨h₃,h₄⟩ := k_bounds hz hb
  unfold U
  rw [le_div_iff₀ ChordForm.delta_pos,div_le_iff₀ ChordForm.delta_pos]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,delta_range.1,delta_range.2]

theorem W_range (hz : z ∈ span) (hb : b ∈ right) :
    1/10000 ≤ W z b ∧ W z b ≤ 1 := by
  have h₁ := mul_nonneg (show 0 ≤ (Data.p:ℝ) by linarith only [Chart.p_bounds.1])
    (show 0 ≤ 1-z by linarith only [hz.2])
  have h₂ := mul_le_mul Chart.p_bounds.2.le (show 1-z ≤ 1/10 by linarith only [hz.1])
    (by linarith only [hz.2]) (by norm_num)
  obtain ⟨h₃,h₄⟩ := k_bounds hz hb
  unfold W
  rw [le_div_iff₀ ChordForm.delta_pos,div_le_iff₀ ChordForm.delta_pos]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,delta_range.1,delta_range.2]
end Dens

theorem u_bounds (hz : z ∈ span) (hb : b ∈ right) : 1/100 ≤ u z b ∧ u z b ≤ 1 :=
  MidChord.Dens.rad (Dens.U_range hz hb)

theorem w_bounds (hz : z ∈ span) (hb : b ∈ right) : -1 ≤ w z b ∧ w z b ≤ -1/100 := by
  obtain ⟨h,h'⟩ := MidChord.Dens.rad (Dens.W_range hz hb)
  change -1 ≤ -Real.sqrt (Dens.W z b) ∧ -Real.sqrt (Dens.W z b) ≤ -1/100
  constructor <;> linarith

theorem u_sq (hz : z ∈ span) (hb : b ∈ right) :
    (u z b)^2 = ((Data.q:ℝ)*(1-z)-1+k z b) / ChordForm.delta :=
  Real.sq_sqrt (le_trans (by norm_num) (Dens.U_range hz hb).1)

theorem w_sq (hz : z ∈ span) (hb : b ∈ right) :
    (w z b)^2 = (1-(Data.p:ℝ)*(1-z)-k z b) / ChordForm.delta := by
  rw [w,neg_sq]
  exact Real.sq_sqrt (le_trans (by norm_num) (Dens.W_range hz hb).1)

private theorem smooth_Q : ContDiff ℝ 2 Q := by
  unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
  fun_prop

private theorem smooth_K : ContDiff ℝ 2 K := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
  fun_prop

theorem k_smooth (hz : z ∈ span) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry k) (z,b) := by
  have hf : ContDiffAt ℝ 2 f b :=
    (smooth_Q.contDiffAt.log (Q_pos (right_sub hb)).ne').add
      ((smooth_K.contDiffAt.log (K_pos (right_sub hb)).ne').div_const Chart.m)
  have hq : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.log p.1) (z,b) :=
    contDiffAt_fst.log (show z ≠ 0 by linarith only [hz.1])
  exact (contDiffAt_const.mul ((hf.comp (z,b) contDiffAt_snd).sub hq)).exp

theorem u_smooth (hz : z ∈ span) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry u) (z,b) := by
  have h : ContDiffAt ℝ 2 (uncurry Dens.U) (z,b) :=
    (((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).sub contDiffAt_const).add
      (k_smooth hz hb)).div_const _
  exact h.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (Dens.U_range hz hb).1))

theorem w_smooth (hz : z ∈ span) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry w) (z,b) := by
  have h : ContDiffAt ℝ 2 (uncurry Dens.W) (z,b) :=
    ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))).sub
      (k_smooth hz hb)).div_const _
  exact (h.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (Dens.W_range hz hb).1))).neg

theorem arc_smooth (hz : z ∈ span) (hb : b ∈ right) :
    ContDiffAt ℝ 2 (uncurry arc) (z,b) := by
  have h₁ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ChordForm.H₁ p.1) (z,b) := by
    unfold ChordForm.H₁ ChordForm.H
    fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ChordForm.H₂ p.1) (z,b) := by
    unfold ChordForm.H₂ ChordForm.H
    fun_prop
  have hn : z^2 * k z b ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (show z ≠ 0 by linarith only [hz.1])) (Real.exp_ne_zero _)
  exact ((h₂.mul (u_smooth hz hb)).sub (h₁.mul (w_smooth hz hb))).div
    ((contDiffAt_fst.pow 2).mul (k_smooth hz hb)) hn

theorem wall_smooth (hx : x ∈ domain) : ContDiffAt ℝ 2 wall x := by
  have hn : ContDiff ℝ 2 num := by
    unfold num Q K Contact.Q Contact.K Chart.Q Chart.K ChordForm.E ChordForm.wallU
      ChordForm.wallW Aux.U Aux.W Aux.Q Aux.K Aux.A1 Aux.A2 Aux.T ChordForm.H₁ ChordForm.H₂
      ChordForm.H
    fun_prop
  have hd : ContDiff ℝ 2 den :=
    (contDiff_const.mul (smooth_Q.pow 2)).mul (smooth_K.pow 2)
  exact hn.contDiffAt.div hd.contDiffAt
    (mul_pos (mul_pos Chart.m_pos (pow_pos (Q_pos hx) 2)) (pow_pos (K_pos hx) 2)).ne'

theorem wall_cont : ContinuousOn wall domain :=
  fun _ hx => (wall_smooth hx).continuousAt.continuousWithinAt

theorem arc_cont (hb : b ∈ right) : ContinuousOn (fun z => arc z b) span := by
  intro z hz
  exact ((arc_smooth hz hb).comp (f:=fun z => (z,b)) z (by fun_prop)).continuousAt.continuousWithinAt

end
end WideChord
