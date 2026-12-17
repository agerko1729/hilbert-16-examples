import Quartic77.Exterior.RingMass
import Quartic77.Exterior.RingShift

/-! # Uniform signed bounds on the scaled annular test -/

namespace Ring77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F : ℝ}
local notation "m" => Chart.m
local notation "t" => Real.exp F

def leading (F : ℝ) := diff true cut F + shift true F - shift false F +
  mass true D F - diff false OuterEnd.rest F
def residue (F : ℝ) := -(shift true F - shift false F + diff true (fun s => (Data.g:ℝ)/Q s) F) +
  mass true (A true) F - mass true D F
def bonus (F : ℝ) := -(Real.exp F * ref F)
def tail (u : Bool) (F : ℝ) :=
  diff false (if u then OuterEnd.rate F else OuterEnd.lead F) F + mass false (Outer.scaled u) F

theorem leading_bounds (hf : F ∈ band) :
    -1052000-185764*F ≤ leading F ∧ leading F ≤ -1040000-185764*F := by
  obtain ⟨hc,hd⟩ := abs_le.mp (InnerCut.cut_bounds hf)
  obtain ⟨hu,hv⟩ := Mean.value hf
  obtain ⟨ha,hb⟩ := abs_le.mp (OuterEnd.rest_diff hf)
  obtain ⟨hl,hr⟩ := shift_bounds hf
  unfold leading
  constructor <;> linarith only [hc,hd,hu,hv,ha,hb,hl,hr,hf.1]

theorem residue_bounds (hf : F ∈ band) : -70 ≤ residue F ∧ residue F ≤ -63 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (Mean.slope hf)
  obtain ⟨hl,hr⟩ := slope_bounds hf
  unfold residue
  constructor <;> linarith only [ha,hb,hl,hr]

theorem tail_small (hf : F ∈ band) (ht : t ≤ 1/10^7) (u : Bool) :
    -(52/1000) ≤ tail u F ∧ tail u F ≤ -(2/100) := by
  obtain ⟨ha,hb⟩ := Outer.small u hf ht
  cases u
  · obtain ⟨hl,hr⟩ := OuterEnd.lead_small hf ht
    simp only [tail,Bool.false_eq_true,if_false]
    constructor <;> linarith only [ha,hb,hl,hr]
  · obtain ⟨hl,hr⟩ := OuterEnd.rate_small hf ht
    simp only [tail,if_true]
    constructor <;> linarith only [ha,hb,hl,hr]

theorem tail_large (hf : F ∈ band) (ht : t ≤ 39/10^4) :
    |tail false F| ≤ 20 ∧ |tail true F| ≤ 50 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (Outer.large false hf ht)
  obtain ⟨hc,hd⟩ := abs_le.mp (Outer.large true hf ht)
  obtain ⟨hl,hr⟩ := OuterEnd.lead_large hf
  obtain ⟨hu,hv⟩ := OuterEnd.rate_large hf
  simp only [tail,Bool.false_eq_true,↓reduceIte,abs_le] at ha hb hc hd ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [ha,hb,hc,hd,hl,hr,hu,hv]

theorem value_eq (hf : F ∈ band) :
    t*test F=t*leading F + bonus F + tail false F := by
  have h := inner_eq hf
  rw [neg_div] at h
  simp only [tail,Bool.false_eq_true,↓reduceIte,Estimates.scaled_v]
  unfold leading bonus test piece
  rw [outer_eq hf]
  simp only [diff,OuterEnd.lead,OuterEnd.cut_eq]
  simp only [div_eq_mul_inv,mul_inv_rev] at h ⊢
  linear_combination t*h

theorem deriv_eq (hf : F ∈ band) :
    t*deriv test F = m*t*residue F - m*bonus F - tail true F := by
  have h := inner_eq hf
  rw [neg_div] at h
  simp only [tail,↓reduceIte,Estimates.scaled_d hf]
  rw [(test_der hf).deriv,(piece_has true hf).deriv,(piece_has false hf).deriv,outer_eq hf]
  unfold bonus residue OuterEnd.rate diff
  simp only [div_eq_mul_inv,mul_inv_rev] at h ⊢
  linear_combination -m*t*h

end
end Ring77
