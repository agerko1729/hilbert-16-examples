import Quartic75.Exterior.PKWallEq
import Quartic75.Exterior.PKWallSize

/-! # Wall estimates after multiplication by tau -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Set MeasureTheory WallSize LateChord.ArcSize
open LateChord (Q' K' R corrected)
set_option autoImplicit false

variable {l t a b : ℝ}

theorem R_eq : R t = radial t/K t := by rw [R,radial,div_mul_eq_div_div]

theorem Safe.ratio (ht : Safe l t) : |tau l/K t| ≤ 2 := by
  rw [abs_div,abs_of_pos (tau_pos _),abs_of_neg ht.kn,div_le_iff₀ (neg_pos.mpr ht.kn)]
  linarith only [ht.2]

theorem Safe.R_size (ht : Safe l t) : |tau l*R t| ≤ 2*10^6 := by
  rw [R_eq,show tau l*(radial t/K t) = (tau l/K t)*radial t by ring]
  exact prod ht.ratio (radstep ht.1).val

theorem Safe.corrected_size {c : ℝ} (ht : Safe l t) (hl : tau l ≤ 1)
    (hc : |c| ≤ 10) : |tau l*corrected c t| ≤ 10^7 := by
  have ha : |tau l| ≤ 1 := by rwa [abs_of_pos (tau_pos _)]
  have hA := prod ht.ratio (kstep ht.1).val
  have hB := prod (prod (prod ha m_size) (qstep ht.1).val) (iqjet ht.1).val
  rw [show tau l*corrected c t = tau l*R t-
    c*((tau l/K t)*K' t+tau l*Chart.m*Q' t*(Q t)⁻¹) by unfold corrected; ring]
  exact (minus ht.R_size (prod hc (plus hA hB))).trans (by norm_num)

theorem Safe.corrected_int (c : ℝ) (ha : Safe l a) (hb : Safe l b) :
    IntervalIntegrable (fun t => tau l*corrected c t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have hs := ha.useg hb ht
  exact ((corrected_cont c (Qp hs.1) hs.kn).const_mul _).continuousWithinAt

theorem Safe.corrected_bound {c : ℝ} (ha : Safe l a) (hb : Safe l b)
    (hl : tau l ≤ 1) (hc : |c| ≤ 10) :
    |∫ t in a..b, tau l*corrected c t| ≤ 10^7*|b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*corrected c t)
    (fun _ ht => (ha.useg hb (uIoc_subset_uIcc ht)).corrected_size hl hc)

end
end PKChord
