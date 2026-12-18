import Quartic77.Early.Integrals
import Quartic77.Flow.Base

/- Adapted from Quartic75.Exterior PEBodyRef, PEBody. -/


/-! # Size of the normalized ellipse reference -/
namespace Early77.Body
open Quartic77.Fixed Set Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F z y C : ℝ}

theorem B_right : |B (epX true)| ≤ 10^6 := by
  let x := epX true
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    unfold x
    constructor <;> linarith only [Low77.ep_right.1,Low77.ep_right.2]
  have hv : 1/25 ≤ Q x := show 1/25 ≤ Yp by linarith only [Yp_bounds.1]
  have hy : |Q x| ≤ 1 := show |Yp| ≤ 1 by
    rw [abs_le]; constructor <;> linarith only [Yp_bounds.1,Yp_bounds.2]
  have hc : 1/25 ≤ 1-(wallU x)^2-(wallW x)^2 := hv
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
  exact (prod (minus (prod m_size hE) (Cap77.Form.T_size hx)) (inv_bound (by norm_num) hd)).trans
    (by norm_num)

theorem weight_exp (F : ℝ) : weight F = (Real.exp F)^Chart.m := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,weight,mul_comm]

theorem yp_power (h : Window F) : Yp^Chart.m ≤ 10^10*weight F := by
  have hv := Real.exp_pos F
  have hp : 0 ≤ Yp := by linarith only [Yp_bounds.1]
  have hr : Yp/Real.exp F ≤ 493/490 := (div_le_iff₀ hv).mpr (by linarith only [Yp_bounds.2,h.1])
  have hh : (Yp/Real.exp F)^Chart.m ≤ 10^10 := by
    calc
      _ ≤ (493/490:ℝ)^Chart.m := Real.rpow_le_rpow (div_nonneg hp hv.le) hr Chart.m_pos.le
      _ ≤ (493/490:ℝ)^((2800:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num; linarith only [Chart.m_bounds.2])
      _ ≤ _ := by
        rw [Real.rpow_natCast,show (2800:ℕ)=140*20 by decide,pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (show (493/490:ℝ)^140 ≤ 3 by norm_num) 20).trans
          (by norm_num)
  rw [Real.div_rpow hp hv.le,← weight_exp] at hh
  exact (div_le_iff₀ (Low77.weight_pos F)).mp hh

theorem z_power (h : Good F) : (Z F)^Chart.m ≤ 2*weight F := by
  rw [← weight_eq F h.Zp]
  nlinarith only [mul_le_mul_of_nonneg_left (k_lower h h.Zp le_rfl) (Real.rpow_nonneg h.Zp.le Chart.m)]

theorem ref_size (hl : L ≤ z) (hu : z ≤ 1) (hc : z^Chart.m ≤ C) : |eU z| + |eW z| ≤ 10^10*C := by
  have hp : 0 < z := by linarith only [hl,L_range.1]
  have hz := (abs_of_pos hp).le.trans hu
  have hi := inv_bound (d:=100) (by norm_num) (show 1/100 ≤ z by linarith only [hl,L_range.1])
  have ht : |z^(Chart.m-2:ℝ)| ≤ C*10000 := by
    rw [Real.rpow_sub hp,Real.rpow_two,div_eq_mul_inv,← inv_pow,pow_two]
    exact prod ((abs_of_nonneg (Real.rpow_nonneg hp.le _)).le.trans hc)
      ((prod hi hi).trans (by norm_num))
  have he : |ue z| ≤ 2 := (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (ue_upper hp.le)
  have hw : |we z| ≤ 2 := (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (we_upper hu)
  have h1 : |eW z| ≤ C*10000*54000*2 := prod (prod ht (H_size a0_size a1_size a2_size hz)) hw
  have h2 : |eU z| ≤ C*10000*54000*2 := prod (prod ht (H_size a3_size a4_size a5_size hz)) he
  linarith only [h1,h2,hc,Real.rpow_nonneg hp.le Chart.m]

theorem ref_mass {f : ℝ → ℝ} (hl : L ≤ y) (hu : y ≤ 1) (hc : y^Chart.m ≤ C)
    (hf : ∀ z, |f z| ≤ |eU z|+|eW z|) : |∫ z in L..y, f z| ≤ 10^10*C := by
  have hp : 0 ≤ L := by linarith only [L_range.1]
  have hb : |∫ z in L..y, f z| ≤ 10^10*C*|y-L| := by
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
end Early77.Body

/-! # Curvature bound for the normalized peak body -/
namespace Early77
open Quartic77.Fixed Late77.ArcSize Body Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem Good.base_size (h : Good F) : |base F| ≤ 10^11 := by
  have hb := ref_mass (show L ≤ Z F by linarith only [h.small,h.lower,L_range.2])
    (axis_Z h).hi (z_power h) (fun z => abs_add_le (eU z) (eW z))
  rw [base,abs_div,abs_of_pos (Low77.weight_pos F),div_le_iff₀ (Low77.weight_pos F)]
  exact hb.trans (by linarith only [Low77.weight_pos F])

theorem Good.base_jet (h : Good F) : Jet base F (10^11) (10^15) (10^19) := by
  have hz := derive_step (axis_Z h).jet
  have hv := (flux_step h).mul hz
  have hu : Step base F (10^11) (10^15) :=
    ⟨h.base_size,_,(minus hv.val (prod m_size h.base_size)).trans (by norm_num),base_has h⟩
  have hh := hv.sub (hu.scale m_size)
  exact ⟨hu.val,_,hh.mono (by norm_num) (by norm_num),h.eventually.mono (fun _ ht => base_has ht)⟩

theorem Window.jump_size (h : Window F) : |jump F| ≤ 10^23 := by
  have hz : 0 ≤ Yp := by linarith only [Yp_bounds.1]
  have hl : L ≤ Yp := by linarith only [L_range.2,Yp_bounds.1]
  have hu : Yp ≤ 1 := by linarith only [Yp_bounds.2]
  have hp := yp_power h
  have hU := ref_mass (f:=eU) hl hu hp (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  have hW := ref_mass (f:=eW) hl hu hp (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  have hb : |eu (epX true)| ≤ (10^10*weight F)*10^6 :=
    prod ((abs_of_nonneg (Real.rpow_nonneg hz _)).le.trans hp) B_right
  have he := minus (plus hb hU) hW
  have hw := Low77.weight_pos F
  rw [jump,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact he.trans (by linarith only [hw])

theorem Window.jump_jet (h : Window F) : Jet jump F (10^23) (10^27) (10^31) := by
  have hn := (abs_neg Chart.m).le.trans m_size
  have hh : Step jump F (10^23) (10^27) :=
    ⟨h.jump_size,_,(prod hn h.jump_size).trans (by norm_num),jump_has F⟩
  exact ⟨hh.val,_,(hh.scale hn).mono (by norm_num) (by norm_num),Eventually.of_forall jump_has⟩

theorem Window.body_jet (h : Window F) : Jet body F (10^32) (10^32) (10^32) := by
  have ht := h.good
  have hh := ((h.jump_jet.add (low_jet ht)).sub ht.base_jet).add (patch_jet ht)
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

theorem Window.body_diff (h : Window F) : DifferentiableAt ℝ body F :=
  h.body_jet.step.der.choose_spec.2.differentiableAt

theorem Window.body_der_diff (h : Window F) : DifferentiableAt ℝ (deriv body) F :=
  (derive_step h.body_jet).der.choose_spec.2.differentiableAt

theorem Window.body_bound (h : Window F) : |deriv (deriv body) F| ≤ 10^32 :=
  h.body_jet.second

end
end Early77
