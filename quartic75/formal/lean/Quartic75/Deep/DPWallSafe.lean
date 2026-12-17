import Quartic75.Deep.DPWallMarker

/-! # Weighted estimates on intervals between wall contacts -/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set MeasureTheory WallSize LateChord.ArcSize
set_option autoImplicit false

variable {l t a b : ℝ}

def Safe (l t : ℝ) := t ∈ band ∧ tau l/2 ≤ K t

theorem Safe.seg (ha : Safe l a) (hb : Safe l b) (ht : t ∈ Icc a b) : Safe l t := by
  refine ⟨⟨ha.1.1.trans ht.1,ht.2.trans hb.1.2⟩,?_⟩
  rcases (ht.1.trans ht.2).eq_or_lt with he|he
  · have hh : a = t := by linarith only [he,ht.1,ht.2]
    exact hh ▸ ha.2
  have hid : (b-a)*K t - ((b-t)*K a+(t-a)*K b) = (b-a)*(t-a)*(b-t)*Contact.a := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a
    ring
  have h1 := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr ht.1)
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le)
    (sub_nonneg.mpr ht.1)) (sub_nonneg.mpr ht.2)) Contact.a_pos.le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hid,h1,h2,hp]

theorem Safe.useg (ha : Safe l a) (hb : Safe l b) (ht : t ∈ uIcc a b) : Safe l t := by
  rcases le_total a b with hl|hr
  · exact ha.seg hb (uIcc_of_le hl ▸ ht)
  · exact hb.seg ha (uIcc_of_ge hr ▸ ht)

theorem Safe.kp (ht : Safe l t) : 0 < K t := lt_of_lt_of_le (half_pos (tau_pos _)) ht.2

theorem Good.endpoint_safe (ht : Good l) (i : Bool) : Safe l (x i l) := by
  refine ⟨ht.x_mem i,?_⟩
  rw [← ht.k_end i,k]
  have hy := ht.y_size i
  have hh := J_le_one (s:=y i l) (abs_lt.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩)
  exact div_le_div_of_nonneg_left (tau_pos _).le (J_pos _) (hh.trans (by norm_num))

theorem R_eq : R t = radial t/K t := by rw [R,radial,div_mul_eq_div_div]

theorem Safe.ratio (ht : Safe l t) : |tau l/K t| ≤ 2 := by
  rw [abs_of_pos (div_pos (tau_pos _) ht.kp),div_le_iff₀ ht.kp]
  linarith only [ht.2]

theorem Safe.R_size (ht : Safe l t) : |tau l*R t| ≤ 2*10^6 := by
  rw [R_eq,show tau l*(radial t/K t) = (tau l/K t)*radial t by ring]
  exact prod ht.ratio (radstep ht.1 ht.kp).val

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
  exact ((corrected_cont c (Wall.Qp hs.1) hs.kp).const_mul _).continuousWithinAt

theorem Safe.corrected_bound {c : ℝ} (ha : Safe l a) (hb : Safe l b)
    (hl : tau l ≤ 1) (hc : |c| ≤ 10) :
    |∫ t in a..b, tau l*corrected c t| ≤ 10^7*|b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*corrected c t)
    (fun _ ht => (ha.useg hb (uIoc_subset_uIcc ht)).corrected_size hl hc)

end
end DeepChord
