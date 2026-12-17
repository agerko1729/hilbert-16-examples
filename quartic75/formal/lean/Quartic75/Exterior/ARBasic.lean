import Quartic75.Exterior.AROuterCut
import Quartic75.Exterior.ARShift

/-! # The wall and endpoint contributions to the annular return test -/
namespace RingChord
open Quartic75
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

def basic (F : ℝ) := diff true cut F + shift true F - shift false F -
  diff false cut F + diff false (fun s => core s/(Q s*(-K s))) F
def dsInner (F : ℝ) := -(shift true F - shift false F + diff true (fun s => (Data.g:ℝ)/Q s) F)
def ds (F : ℝ) := -(shift true F - shift false F + diff true (fun s => (Data.g:ℝ)/Q s) F +
  diff false (fun s => core s/(Q s*(-K s)) - (Data.g:ℝ)/Q s) F)

private def adjust (F : ℝ) :=
  diff true cut F + shift true F - shift false F + 27245 + 13977*F - diff false OuterEnd.rest F

private theorem adjust_bound (hf : F ∈ band) : |adjust F| ≤ 260-40*F := by
  obtain ⟨hc,hd⟩ := InnerCut.cut_bounds hf
  obtain ⟨hp,hq⟩ := shift_bounds hf
  obtain ⟨hu,hv⟩ := abs_le.mp (OuterEnd.rest_diff hf)
  rw [adjust,abs_le]
  constructor <;> linarith only [hc,hd,hp,hq,hu,hv,hf.1,hf.2]

private theorem basic_eq (F : ℝ) :
    Real.exp F*(basic F + 27245 + 13977*F) = diff false (OuterEnd.lead F) F + Real.exp F*adjust F := by
  unfold basic adjust diff OuterEnd.lead
  rw [OuterEnd.cut_eq (x false true F),OuterEnd.cut_eq (x false false F)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem ds_eq (F : ℝ) : Chart.m*Real.exp F*(ds F-dsInner F) = -diff false (OuterEnd.rate F) F := by
  unfold ds dsInner diff OuterEnd.rate
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem dsInner_bounds (hf : F ∈ band) : -25 < dsInner F ∧ dsInner F < -8 := by
  obtain ⟨ha,hb⟩ := slope_bounds hf
  unfold dsInner
  constructor <;> linarith only [ha,hb]

theorem basic_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^5) :
    173/100 < Real.exp F*(basic F + 27245 + 13977*F) ∧
    Real.exp F*(basic F + 27245 + 13977*F) < 185/100 := by
  have hg : |adjust F| ≤ 2400 := by linarith only [adjust_bound hf,hf.1]
  have ha : |Real.exp F*adjust F| ≤ (1/10^5)*2400 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hs hg (abs_nonneg _) (by norm_num)
  obtain ⟨ha,hb⟩ := abs_le.mp ha
  obtain ⟨hc,hd⟩ := OuterEnd.lead_small hf hs
  rw [basic_eq]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem ds_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^5) :
    -185/100 < Chart.m*Real.exp F*(ds F-dsInner F) ∧
    Chart.m*Real.exp F*(ds F-dsInner F) < -173/100 := by
  obtain ⟨ha,hb⟩ := OuterEnd.rate_small hf hs
  rw [ds_eq]
  constructor <;> linarith only [ha,hb]

theorem basic_large (hf : F ∈ band) (he : -7 ≤ F) (hs : Real.exp F ≤ 3/1000) :
    0 < Real.exp F*(basic F + 27245 + 13977*F) ∧ Real.exp F*(basic F + 27245 + 13977*F) < 4 := by
  have hg : |adjust F| ≤ 540 := by linarith only [adjust_bound hf,he]
  have ha : |Real.exp F*adjust F| ≤ (3/1000)*540 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hs hg (abs_nonneg _) (by norm_num)
  obtain ⟨ha,hb⟩ := abs_le.mp ha
  obtain ⟨hc,hd⟩ := OuterEnd.lead_large hf
  rw [basic_eq]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem ds_large (hf : F ∈ band) (_he : -7 ≤ F) (_hs : Real.exp F ≤ 3/1000) :
    -3 < Chart.m*Real.exp F*(ds F-dsInner F) ∧ Chart.m*Real.exp F*(ds F-dsInner F) < -1/2 := by
  obtain ⟨ha,hb⟩ := OuterEnd.rate_large hf
  rw [ds_eq]
  constructor <;> linarith only [ha,hb]

#print axioms dsInner_bounds
#print axioms basic_small
#print axioms ds_small
#print axioms basic_large
#print axioms ds_large
end
end RingChord
