import Quartic75.Exterior.ARTest
import Quartic75.Exterior.ARValue
import Quartic75.Exterior.ARRef
import Quartic75.Exterior.ARBasic
import Quartic75.Exterior.ARProbes
import Quartic75.Exterior.ARInnerMass
import Quartic75.Exterior.AROuterMass

/-!
# Scaled bounds for the annular return and its slope

Scale by exp F to keep the bounds useful close to the circle.
The height derivative is taken before scaling.
-/
namespace RingChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {F : ℝ}
local notation "m" => Chart.m
local notation "t" => Real.exp F

private theorem v_eq (hf : F ∈ band) :
    t*test F=t*(basic F-ref F+mass true D F)+mass false (Outer.scaled false) F := by
  have h := inner_eq hf
  rw [neg_div] at h
  rw [Estimates.scaled_v]
  unfold test piece basic
  rw [outer_eq hf]
  linear_combination t * h

def residue (F : ℝ) := dsInner F + mass true (A true) F - mass true D F

theorem residue_bounds (hf : F ∈ band) : -26 ≤ residue F ∧ residue F ≤ -7 := by
  obtain ⟨h,k⟩ := dsInner_bounds hf
  obtain ⟨hl,hr⟩ := abs_le.mp (Mean.slope hf)
  unfold residue
  constructor <;> linarith only [h,k,hl,hr]

private theorem d_eq (hf : F ∈ band) :
    t*deriv test F = m*t*(ds F-dsInner F) + m*t*(ref F+residue F) - mass false (Outer.scaled true) F := by
  rw [Estimates.scaled_d hf,(test_der hf).deriv,(piece_has true hf).deriv,(piece_has false hf).deriv,outer_eq hf]
  have h := inner_eq hf
  rw [neg_div] at h
  unfold residue ds diff at *
  linear_combination - m * t * h

theorem value_small (hf : F ∈ band) (ht : t ≤ 1/10^5) :
    t*(-83447-13977*F)-t*ref F-(73/100) < t*test F ∧
    t*test F < t*(-83104-13977*F)-t*ref F-(45/100) := by
  obtain ⟨ha,hb⟩ := basic_small hf ht
  obtain ⟨hl,hr⟩ := Mean.value hf
  have hu := mul_le_mul_of_nonneg_left hl (Real.exp_pos F).le
  have hv := mul_le_mul_of_nonneg_left hr (Real.exp_pos F).le
  obtain ⟨hc,hd⟩ := Outer.small false hf ht
  rw [v_eq hf]
  constructor <;> linarith only [ha,hb,hu,hv,hc,hd]

theorem slope_small (hf : F ∈ band) (ht : t ≤ 1/10^5) :
    45/100+m*t*(ref F+residue F) < t*deriv test F ∧
    t*deriv test F < 73/100+m*t*(ref F+residue F) := by
  obtain ⟨ha,hb⟩ := ds_small hf ht
  obtain ⟨hc,hd⟩ := Outer.small true hf ht
  rw [d_eq hf]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem value_large (hf : F ∈ band) (he : -7 ≤ F) (ht : t ≤ 3/1000) :
    t*(-83447-13977*F)-t*ref F-(31/10) < t*test F ∧
    t*test F < t*(-83104-13977*F)-t*ref F-(-25/10) := by
  obtain ⟨ha,hb⟩ := basic_large hf he ht
  obtain ⟨hl,hr⟩ := Mean.value hf
  have hu := mul_le_mul_of_nonneg_left hl (Real.exp_pos F).le
  have hv := mul_le_mul_of_nonneg_left hr (Real.exp_pos F).le
  obtain ⟨hc,hd⟩ := Outer.large false hf ht
  rw [v_eq hf]
  constructor <;> linarith only [ha,hb,hu,hv,hc,hd]

theorem slope_large (hf : F ∈ band) (he : -7 ≤ F) (ht : t ≤ 3/1000) :
    -15/10+m*t*(ref F+residue F) < t*deriv test F ∧
    t*deriv test F < 26/10+m*t*(ref F+residue F) := by
  obtain ⟨ha,hb⟩ := ds_large hf he ht
  obtain ⟨hc,hd⟩ := Outer.large true hf ht
  rw [d_eq hf]
  constructor <;> linarith only [ha,hb,hc,hd]

#print axioms slope_small
end
end RingChord
