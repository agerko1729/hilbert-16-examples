import Quartic77.Upper.Low.Composite
import Quartic77.Upper.Low.Remainder

/-! # The axis integrals left beyond the outer contacts -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (weight B P)
open Peak77.Nominal (uD_cont wD_cont)
noncomputable section
set_option autoImplicit false
variable {F a b z i o x y : ℝ} {j : Bool}

theorem P_int (j : Bool) (hx : 0 < x) (hy : 0 < y) :
    (∫ z in x..y, flux j z) = P j y - P j x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht =>
    P_has j ((lt_min hx hy).trans_le ht.1)) ((flux_c j).intervalIntegrable _ _)

theorem P_low (j : Bool) (hz : z ∈ edgeBand) : 0 ≤ P j z ∧ P j z ≤ z^2788 := by
  rw [P_eq]
  have ht := low_pol j hz
  have hu : pol j z ≤ 1 := ht.2.trans (by split <;>norm_num)
  exact ⟨mul_nonneg (pow_nonneg hz.1 _) ht.1, mul_le_of_le_one_right (pow_nonneg hz.1 _) hu⟩

theorem primitive_bound {f : ℝ → ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ∈ edgeBand)
    (hc : IntervalIntegrable f volume x y)
    (hv : ∀ z ∈ Icc x y, 0 ≤ f z ∧ f z ≤ 2*flux j z) :
    0 ≤ (∫ z in x..y,f z) ∧ (∫ z in x..y,f z) ≤ 2*y^2788 := by
  refine ⟨intervalIntegral.integral_nonneg hxy (fun z hz => (hv z hz).1),?_⟩
  have hi := intervalIntegral.integral_mono_on hxy hc
    (((flux_c j).intervalIntegrable x y).const_mul (2:ℝ)) (fun z hz => (hv z hz).2)
  rw [intervalIntegral.integral_const_mul,P_int j hx (hx.trans_le hxy)] at hi
  linarith only [hi,(P_low j ⟨hx.le,hxy.trans hy.2⟩).1,(P_low j hy).2]

theorem minorU (F : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ∈ edgeBand) :
    0 ≤ (∫ z in x..y, uD F z) ∧ weight F*(∫ z in x..y, uD F z) ≤ 2*y^2788 := by
  have hh := primitive_bound (j:=true) hx hxy hy
    ((integrable (fun _ h => uD_cont F h) hx (hx.trans_le hxy)).const_mul (weight F))
    (fun z hz => by
      have h : z ∈ edgeBand := ⟨hx.le.trans hz.1,hz.2.trans hy.2⟩
      have hl := low_flux true h
      rw [u_eq (hx.trans_le hz.1)]
      exact ⟨mul_nonneg (Real.sqrt_nonneg _) hl,
        mul_le_mul_of_nonneg_right ((U_le _ _).trans (radic_le true (small_unit h))) hl⟩)
  rw [intervalIntegral.integral_const_mul] at hh
  exact ⟨nonneg_of_mul_nonneg_right hh.1 (Low77.weight_pos F),hh.2⟩

theorem at_zeroW (hz : z ≤ B false 0) : int0 false z = 0 := by
  have h (u : ℝ) (hu : u ∈ uIcc (B false 0) z) : mean false u = 0 := by
    rw [uIcc_of_ge hz] at hu
    have hw : rad0 false u ≤ 0 := by
      rw [rad_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Low77.C_pos _).le (sub_nonpos.mpr hu.2))
        Quartic77.Fixed.Dyadic.ChordForm.delta_pos.le
    rw [mean,radic,Real.sqrt_eq_zero_of_nonpos hw,zero_mul]
  rw [int0,intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) h,intervalIntegral.integral_zero]

theorem at_edgeW (hz : z ∈ edgeBand) : 0 ≤ int0 false z ∧ int0 false z ≤ 2*z^2788 := by
  rcases le_total z (B false 0) with he|he
  · rw [at_zeroW he]
    exact ⟨le_rfl,mul_nonneg (by norm_num) (pow_nonneg hz.1 _)⟩
  apply primitive_bound (j:=false) (zero_pos false) he hz ((mean_c false).intervalIntegrable _ _)
  intro v hv
  have ht : v ∈ edgeBand := ⟨(zero_pos false).le.trans hv.1,hv.2.trans hz.2⟩
  have hn := low_flux false ht
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) hn,mul_le_mul_of_nonneg_right
    (radic_le false (small_unit ht)) hn⟩

theorem Site.tail (h : Site j F i o) (ht : Turns F a b) : |Low.tail F a o| ≤ 6*10^6 := by
  have hm := h.outerPow
  have hw := Low77.weight_pos F
  have hh := minorU F ht.pos (h.first ht) h.edge
  have hk := at_edgeW h.edge
  have ha : (∫ z in a..Q o, uD F z) ≤ 6*10^6 :=
    le_of_mul_le_mul_left (by linarith only [hh.2,hm]) hw
  have hb : int0 false (Q o)/weight F ≤ 6*10^6 := (div_le_iff₀ hw).mpr (by linarith only [hk.2,hm])
  rw [Low.tail,abs_le];constructor <;>linarith only [ha,hb,hh.1,div_nonneg hk.1 hw.le]

theorem Site.noTail (h : Site j F i o) (ht : Turns F a b) (he : Real.exp F ≤ 130/10000) :
    Low.tail F a o ≤ 0 := by
  rw [Low.tail,at_zeroW (by linarith only [h.outerQ he,starts.2.2.1]),zero_div]
  exact sub_nonpos.mpr (minorU F ht.pos (h.first ht) h.edge).1

end
end Lower77.Low
