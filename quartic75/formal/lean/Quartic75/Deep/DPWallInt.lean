import Quartic75.Deep.DPWallSize

/-! # A logarithmic majorant for the integral up to a near-ellipse contact -/
namespace DeepChord.WallSize
open Quartic75 Dyadic Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {t a b : ℝ}

private theorem sl (ht : t ∈ band) (hp : 0 < K t) :
    1 ≤ 60*K t + K' t := by
  rcases le_total t 0 with hh|hh
  · unfold K'
    linarith only [mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le hh,
      WideChord.Wall.b_range.1,hp]
  · have he : K t = K 0 + (2*Contact.b - Contact.a*t)*t := by
      unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
      ring
    have hf : 0 ≤ 2*Contact.b - Contact.a*t := by
      linarith only [WideChord.Wall.b_range.1, ht.2,
        mul_le_mul_of_nonneg_right MidChord.Wall.a_bound hh]
    have hk : 1/10 < K 0 := Chart.wall_at_zero.2
    linarith only [he,hk,mul_nonneg hf hh,(abs_le.mp (kstep ht).val).1]

private def M (t : ℝ) := 10^6*(60*t+Real.log (K t))
private def M' (t : ℝ) := 10^6*(60+K' t / K t)
private theorem M_der (hk : 0 < K t) : HasDerivAt M (M' t) t :=
  ((hasDerivAt_const_mul (60:ℝ)).add ((K_der t).log hk.ne')).const_mul _

private theorem M_size (ht : t ∈ band) (hk : 1/10^116 ≤ K t) : |M t| ≤ 2*10^9 := by
  have hp : 0 < K t := lt_of_lt_of_le (by positivity) hk
  have ha := Real.log_le_log (show (0:ℝ)<1/10^116 by positivity) hk
  rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat] at ha
  have h10 := Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)
  have hb := Real.log_nonpos hp.le (show K t ≤ 1 from Chart.K_upper _ _)
  unfold M
  rw [abs_le]
  constructor <;> linarith only [ha,h10,hb,ht.1,ht.2]

private theorem R_le (ht : t ∈ band) (hk : 0 < K t) : |R t| ≤ M' t := by
  have hh := (radstep ht hk).val
  rw [show R t = radial t / K t by rw [R,radial,div_mul_eq_div_div],
    abs_div,abs_of_pos hk,div_le_iff₀ hk]
  have he : M' t * K t = 10^6*(60*K t+K' t) := by
    unfold M'
    field_simp
  rw [he]
  linarith only [hh,sl ht hk]

private theorem oriented (hab : a ≤ b) (h : ∀ t ∈ Icc a b, t ∈ band ∧ 1/10^116 ≤ K t) :
    |∫ t in a..b, R t| ≤ 10^10 := by
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : t ∈ band ∧ 0 < K t := by
    obtain ⟨hp,hk⟩ := h t (uIcc_of_le hab ▸ ht)
    exact ⟨hp,lt_of_lt_of_le (by positivity) hk⟩
  have hi : IntervalIntegrable R volume a b :=
    ContinuousOn.intervalIntegrable (fun t ht =>
      (R_cont (Wall.Qp (hpos t ht).1) (hpos t ht).2).continuousWithinAt)
  have hj : IntervalIntegrable M' volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    obtain ⟨ht,hk⟩ := hpos t ht
    have h1 := (kstep ht).der.choose_spec.2.continuousAt
    exact (continuousAt_const.mul (continuousAt_const.add
      (h1.div (K_der t).continuousAt hk.ne'))).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    M_der (hpos t ht).2) hj
  have hh (t : ℝ) (ht : t ∈ Icc a b) := R_le (h t ht).1
    (lt_of_lt_of_le (show (0:ℝ) < 1/10^116 by positivity) (h t ht).2)
  have hr := intervalIntegral.integral_mono_on hab hi hj (fun t ht => (abs_le.mp (hh t ht)).2)
  have hl := intervalIntegral.integral_mono_on hab hj.neg hi (fun t ht => (abs_le.mp (hh t ht)).1)
  rw [he] at hr
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,he] at hl
  have ha := h a ⟨le_rfl,hab⟩
  have hb := h b ⟨hab,le_rfl⟩
  rw [abs_le]
  constructor <;> linarith only [hl,hr,(abs_le.mp (M_size ha.1 ha.2)).1,
    (abs_le.mp (M_size hb.1 hb.2)).2]

theorem log_bound (h : ∀ t ∈ uIcc a b, t ∈ band ∧ 1/10^116 ≤ K t) :
    |∫ t in a..b, R t| ≤ 10^10 := by
  rcases le_total a b with hl|hl
  · rw [uIcc_of_le hl] at h
    exact oriented hl h
  · rw [uIcc_of_ge hl] at h
    rw [intervalIntegral.integral_symm,abs_neg]
    exact oriented hl h

#print axioms log_bound
end
end DeepChord.WallSize
