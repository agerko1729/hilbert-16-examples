import Quartic77.Upper.Exterior.WholeKernel

/-! # The kernel period equals the whole-oval test up to a positive factor and orientation -/
namespace Peak77.Whole
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F x a b : ℝ}

def height (F : ℝ) := Real.exp (Chart.m*F)/q
def scale (F : ℝ) := Real.exp (Chart.m*F)/(2*Real.sqrt (q/delta))

theorem height_pos (F : ℝ) : 0 < height F := div_pos (Real.exp_pos _) Coords.q_pos
theorem scale_pos (F : ℝ) : 0 < scale F :=
  div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos Coords.q_pos delta_pos)))
theorem height_mono : Monotone height := by
  intro a b hab
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hab Chart.m_pos.le)) Coords.q_pos.le

theorem exp_pow (x : ℝ) : Real.exp (Chart.m*x) = (Real.exp x)^2789 := by
  rw [Chart.m_eq,←Real.exp_nat_mul]
  norm_num

theorem k_eq (hx : 0 < x) : Nominal.kAt F x = q*height F/x^2789 := by
  unfold Nominal.kAt height
  rw [mul_sub,Real.exp_sub,exp_pow (Real.log x),Real.exp_log hx]
  field_simp [Coords.q_pos.ne']

theorem turn_iff (hx : 0 < x) : q*(1-x)-1=Nominal.kAt F x ↔ B x = height F := by
  rw [k_eq hx,eq_div_iff (pow_pos hx _).ne']
  have h : (q*(1-x)-1)*x^2789=q*B x := by
    unfold B A
    field_simp [Coords.q_pos.ne']
    ring
  rw [h]
  exact ⟨mul_left_cancel₀ Coords.q_pos.ne',congrArg (q*·)⟩

theorem turns_pair (ht : Nominal.Turns F a b) :
    a < C ∧ C < b ∧ b < A ∧ B a = height F ∧ B b = height F := by
  have hb := ht.pos.trans ht.order
  have hu := (turn_iff ht.pos).mp ht.lo
  have hv := (turn_iff hb).mp ht.hi
  have hc : b < A := sub_pos.mp (pos_of_mul_pos_right
    (show 0 < b^2789*(A-b) from (height_pos F).trans_eq hv.symm) (pow_nonneg hb.le _))
  obtain ⟨hl,hr⟩ := B_pair ht.pos.le hc.le ht.order (hu.trans hv.symm)
  exact ⟨hl,hr,hc,hu,hv⟩

theorem range_height (ht : Nominal.Turns F a b) (hx : x ∈ Icc a b) : height F ≤ B x := by
  obtain ⟨hl,hr,hb,hu,hv⟩ := turns_pair ht
  rcases le_total x C with h|h
  · rw [←hu]
    exact B_inc.monotoneOn ⟨ht.pos.le,hl.le⟩ ⟨ht.pos.le.trans hx.1,h⟩ hx.1
  · rw [←hv]
    exact B_dec.antitoneOn ⟨h,hx.2.trans hb.le⟩ ⟨hr.le,hb.le⟩ hx.2

private theorem root_eq (hx : 0 < x) (ha : x < A) (he : height F ≤ B x) :
    Nominal.uAbs F x = Real.sqrt (q/delta)*Real.sqrt (A-x)*ker (height F) (B x) := by
  have hq := Coords.q_pos
  have hl := sub_pos.mpr ha
  have hδ := delta_pos
  unfold Nominal.uAbs ker
  rw [max_eq_right he, k_eq hx, ←Real.sqrt_mul (div_pos hq hδ).le,
    ←Real.sqrt_mul (mul_pos (div_pos hq hδ) hl).le]
  congr 1
  unfold B
  field_simp [hq.ne',hx.ne',hδ.ne',hl.ne']
  unfold A
  field_simp [hq.ne']
  ring

theorem raw_eq (ht : Nominal.Turns F a b) (hx : x ∈ Icc a b) :
    2*scale F*Nominal.uD F x = raw (height F) x := by
  have hp := ht.pos.trans_le hx.1
  have hu := hx.2.trans_lt (turns_pair ht).2.2.1
  rw [Nominal.uD,root_eq hp hu (range_height ht hx),k_eq hp]
  change 2*scale F*(E x*(Real.sqrt (q/delta)*Real.sqrt (A-x)*ker (height F) (B x))/
    (x^2*(q*height F/x^2789))) = _
  have hδ := Real.sqrt_pos.mpr (div_pos Coords.q_pos delta_pos)
  have he : q*height F = Real.exp (Chart.m*F) := mul_div_cancel₀ _ Coords.q_pos.ne'
  rw [he]
  unfold scale raw coeff
  field_simp [hδ.ne',hp.ne']

theorem cropped (ht : Nominal.Turns F a b) :
    period (height F) = ∫ x in a..b, raw (height F) x := by
  have hp := height_pos F
  obtain ⟨hl,hr,hb,hu,hv⟩ := turns_pair ht
  have h : ∀ x y, IntervalIntegrable (raw (height F)) volume x y :=
    (raw_cont hp).intervalIntegrable
  have hz {x : ℝ} (hx : B x ≤ height F) : raw (height F) x = 0 := by
    rw [raw,ker_zero hp hx,mul_zero]
  have he : (∫ x in (0:ℝ)..a, raw (height F) x) = 0 := by
    calc
      _ = (∫ _x in (0:ℝ)..a, (0:ℝ)) := intervalIntegral.integral_congr (by
        rw [uIcc_of_le ht.pos.le]
        intro x hx
        exact hz ((B_inc.monotoneOn ⟨hx.1,hx.2.trans hl.le⟩ ⟨ht.pos.le,hl.le⟩ hx.2).trans_eq hu))
      _ = 0 := by simp
  have hf : (∫ x in b..A, raw (height F) x) = 0 := by
    calc
      _ = (∫ _x in b..A, (0:ℝ)) := intervalIntegral.integral_congr (by
        rw [uIcc_of_le hb.le]
        intro x hx
        exact hz ((B_dec.antitoneOn ⟨hr.le,hb.le⟩ ⟨hr.le.trans hx.1,hx.2⟩ hx.1).trans_eq hv))
      _ = 0 := by simp
  unfold period
  rw [←intervalIntegral.integral_add_adjacent_intervals (h 0 b) (h b A),
    ←intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a b),he,hf,add_zero,zero_add]

theorem period_eq (ht : Nominal.Turns F a b) :
    period (height F) = -scale F*Nominal.upper F a b := by
  rw [cropped ht,Nominal.upper]
  have he : (∫ x in a..b, raw (height F) x) = (∫ x in a..b, 2*scale F*Nominal.uD F x) :=
    intervalIntegral.integral_congr (by
      rw [uIcc_of_le ht.order.le]
      exact fun x hx => (raw_eq ht hx).symm)
  rw [he,intervalIntegral.integral_const_mul]
  ring

theorem period_test {j : Bool} {h : ℝ} (hh : h ∈ Scalar.strip j) :
    period (height (F0-h)) = -scale (F0-h)*Nominal.test true h :=
  period_eq (Nominal.turns_spec hh)

end
end Peak77.Whole
