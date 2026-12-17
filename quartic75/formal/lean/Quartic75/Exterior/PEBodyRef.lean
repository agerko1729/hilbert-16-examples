import Quartic75.Exterior.PEBodyJet
import Quartic75.Low.LOEndBand
import Quartic75.Flow.LMForm

/-! # Size of the normalized ellipse reference -/
namespace PeakEarly.Body
open Quartic75 Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F z y C : ℝ}

theorem B_right : |B (epX true)| ≤ 10^5 := by
  let x := epX true
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    unfold x
    constructor <;> linarith only [LowChord.ep_right.1,LowChord.ep_right.2]
  have hv : 1/10 ≤ Q x := show 1/10 ≤ Yp by linarith only [Yp_bounds.1]
  have hy : |Q x| ≤ 1 := show |Yp| ≤ 1 by
    rw [abs_le]; constructor <;> linarith only [Yp_bounds.1,Yp_bounds.2]
  have hc : 1/10 ≤ 1-(wallU x)^2-(wallW x)^2 := hv
  have hu : |wallU x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc,sq_nonneg (wallW x)]
  have hw : |wallW x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc,sq_nonneg (wallU x)]
  have hy2 : |(Q x)^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have h₁ : |Aux.A1 (Q x)| ≤ 18 :=
    (plus (plus a0_size (prod a1_size hy)) (prod a2_size hy2)).trans (by norm_num)
  have h₂ : |Aux.A2 (Q x)| ≤ 18 :=
    (plus (plus a3_size (prod a4_size hy)) (prod a5_size hy2)).trans (by norm_num)
  have hE := minus (prod h₁ hw) (prod h₂ hu)
  have hd : 1/1 ≤ Chart.m*Q x := by
    have := mul_le_mul Chart.m_bounds.1.le hv (by norm_num) Chart.m_pos.le
    linarith only [this]
  unfold B
  rw [div_eq_mul_inv]
  exact (prod (minus (prod m_size hE) (Cap75.Form.T_size hx)) (inv_bound (by norm_num) hd)).trans
    (by norm_num)

theorem yp_power (h : Window F) : Yp^Chart.m ≤ 10^13*weight F := by
  have hv := Real.exp_pos F
  have hp : 0 ≤ Yp := by linarith only [Yp_bounds.1]
  have hr : Yp/Real.exp F ≤ 29/28 := (div_le_iff₀ hv).mpr (by linarith only [Yp_bounds.2,h.1])
  have hh : (Yp/Real.exp F)^Chart.m ≤ 10^13 := by
    calc
      _ ≤ (29/28:ℝ)^Chart.m := Real.rpow_le_rpow (div_nonneg hp hv.le) hr Chart.m_pos.le
      _ ≤ (29/28:ℝ)^((750:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num; linarith only [Chart.m_bounds.2])
      _ ≤ _ := by
        rw [Real.rpow_natCast,show (750:ℕ)=75*10 by decide,pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (show (29/28:ℝ)^75 ≤ 14 by norm_num) 10).trans
          (by norm_num)
  rw [Real.div_rpow hp hv.le,← LowChord.weight_exp] at hh
  exact (div_le_iff₀ (LowChord.weight_pos F)).mp hh

theorem z_power (h : Good F) : (Z F)^Chart.m ≤ weight F := by
  rw [← weight_eq F h.Zp]
  exact le_mul_of_one_le_right (Real.rpow_nonneg h.Zp.le _) (k_lower h h.Zp le_rfl)

theorem ref_size (hl : L ≤ z) (hu : z ≤ 1) (hc : z^Chart.m ≤ C) : |eU z| + |eW z| ≤ 10^9*C := by
  have hp : 0 < z := by linarith only [hl,L_range.1]
  have hz := (abs_of_pos hp).le.trans hu
  have hi := inv_bound (d:=50) (by norm_num) (show 1/50 ≤ z by linarith only [hl,L_range.1])
  have ht : |z^(Chart.m-2:ℝ)| ≤ C*2500 := by
    rw [Real.rpow_sub hp,Real.rpow_two,div_eq_mul_inv,← inv_pow,pow_two]
    exact prod ((abs_of_nonneg (Real.rpow_nonneg hp.le _)).le.trans hc)
      ((prod hi hi).trans (by norm_num))
  have he : |ue z| ≤ 2 := (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (ue_upper hp.le)
  have hw : |we z| ≤ 2 := (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (we_upper hu)
  have h1 : |eW z| ≤ C*2500*18000*2 := prod (prod ht (H_size a0_size a1_size a2_size hz)) hw
  have h2 : |eU z| ≤ C*2500*18000*2 := prod (prod ht (H_size a3_size a4_size a5_size hz)) he
  linarith only [h1,h2,hc,Real.rpow_nonneg hp.le Chart.m]

theorem ref_mass {f : ℝ → ℝ} (hl : L ≤ y) (hu : y ≤ 1) (hc : y^Chart.m ≤ C)
    (hf : ∀ z, |f z| ≤ |eU z|+|eW z|) : |∫ z in L..y, f z| ≤ 10^9*C := by
  have hp : 0 ≤ L := by linarith only [L_range.1]
  have hb : |∫ z in L..y, f z| ≤ 10^9*C*|y-L| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    intro t ht
    have hq := uIoc_subset_uIcc ht
    rw [uIcc_of_le hl] at hq
    exact (hf t).trans (ref_size hq.1 (hq.2.trans hu)
      ((Real.rpow_le_rpow (hp.trans hq.1) hq.2 Chart.m_pos.le).trans hc))
  have hv : 0 ≤ C := (Real.rpow_nonneg (hp.trans hl) _).trans hc
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hb
  exact hb.trans (mul_le_of_le_one_right (by positivity) (by linarith only [hp,hu]))

end
end PeakEarly.Body
