import Quartic75.Exterior.PEMassBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Convexity and exact rationalization on the overlap with the ellipse -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

open Dyadic.ChordForm (delta_pos)
open Peak75.Nominal (kAt_pos)
variable {F z : ℝ}

lemma k_chord (F : ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    kAt F (t*a+(1-t)*b) ≤ t*kAt F a+(1-t)*kAt F b := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 ha hb ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at h
  let x := Chart.m*(F-Real.log a)
  let y := Chart.m*(F-Real.log b)
  have he : Chart.m*(F-Real.log (t*a+(1-t)*b)) ≤ t*x+(1-t)*y := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left h Chart.m_pos.le]
  exact (Real.exp_le_exp.mpr he).trans
    (convexOn_exp.2 (mem_univ x) (mem_univ y) ht.1 (sub_nonneg.mpr ht.2) (by ring))

lemma interpolate {a b : ℝ} (hab : a < b) (hz : z ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, z=t*a+(1-t)*b := by
  have hd := sub_pos.mpr hab
  exact ⟨(b-z)/(b-a),⟨div_nonneg (sub_nonneg.mpr hz.2) hd.le,
    (div_le_one hd).mpr (by linarith only [hz.1])⟩,by field_simp;ring⟩

lemma Good.u_nonneg (ht : Good F) (hz : z ∈ Icc (a F) (b F)) : 0 ≤ q*(1-z)-1-kAt F z := by
  obtain ⟨u,hu,he⟩ := interpolate ht.turns.order hz
  have hk := k_chord F ht.turns.pos (ht.turns.pos.trans ht.turns.order) hu
  rw [←ht.turns.lo,←ht.turns.hi] at hk
  rw [he]
  linarith only [hk]

lemma Good.u_eq (ht : Good F) (hz : z ∈ Icc (a F) (b F)) :
    uD F z = eU z/weight F - EU F z := by
  have hv := ht.u_nonneg hz
  have hp := kAt_pos F z
  have hd := delta_pos
  have he : 0 < (q*(1-z)-1)/delta := div_pos (by linarith only [hv,hp]) hd
  have hf : 0 ≤ (q*(1-z)-1-kAt F z)/delta := div_nonneg hv hd.le
  have hx : 0 < ue z+uAbs F z :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr he) (Real.sqrt_nonneg _)
  have hq : delta*((ue z)^2-(uAbs F z)^2)=kAt F z := by
    rw [ue,uAbs,Real.sq_sqrt he.le,Real.sq_sqrt hf]
    field_simp
    ring
  have hs := ht.turns.pos.trans_le hz.1
  rw [uD,eU,EU,←weight_eq F hs,Real.rpow_sub hs,Real.rpow_two]
  field_simp
  linear_combination -H₂ z * hq

lemma Good.w_eq (ht : Good F) (hz : a F ≤ z) :
    wD F z = eW z/weight F + EW F z := by
  have hp := kAt_pos F z
  have hd := delta_pos
  have hv : 0 < 1-p+p*z := by
    nlinarith only [ht.small,hz,Peak75.p_bounds.1,Peak75.p_bounds.2]
  have he := div_pos hv hd
  have hf := div_pos (add_pos hv hp) hd
  have hx : 0 < we z+wAbs F z := add_pos (Real.sqrt_pos.mpr he) (Real.sqrt_pos.mpr hf)
  have hq : delta*((wAbs F z)^2-(we z)^2)=kAt F z := by
    rw [we,wAbs,Real.sq_sqrt he.le,Real.sq_sqrt hf.le]
    field_simp
    ring
  have hs := ht.turns.pos.trans_le hz
  rw [wD,eW,EW,←weight_eq F hs,Real.rpow_sub hs,Real.rpow_two]
  field_simp
  linear_combination H₁ z * hq

end
end PeakEarly
