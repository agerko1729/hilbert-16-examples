import Quartic75.Exterior.ARScale

/-! # Three simple annular windows -/
namespace RingChord
open Set Quartic75
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {F : ℝ}

private theorem value00 : 1 < test (Real.log (22/10000)) := by
  let F : ℝ := Real.log (22/10000)
  have h : Real.exp F = 22/10000 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log00
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_large hf (by linarith only [hz.1]) (by rw [h];norm_num)).1
  have he := (Ref.small (F:=F) (by rw [h];norm_num)).2
  rw [h] at hv
  change 1 < test F
  linarith only [hv,hz.1,hz.2,he]

private theorem value01 : test (Real.log (29/10000)) < -1 := by
  let F : ℝ := Real.log (29/10000)
  have h : Real.exp F = 29/10000 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log01
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_large hf (by linarith only [hz.1]) (by rw [h];norm_num)).2
  have he := (Ref.small (F:=F) (by rw [h];norm_num)).1
  rw [h] at hv
  change test F < -1
  linarith only [hv,hz.1,hz.2,he]

private theorem value10 : test (Real.log (5/10^6)) < -1 := by
  let F : ℝ := Real.log (5/10^6)
  have h : Real.exp F = 5/10^6 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log10
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_small hf (by rw [h];norm_num)).2
  have he := (Ref.small (F:=F) (by rw [h];norm_num)).1
  rw [h] at hv
  change test F < -1
  linarith only [hv,hz.1,hz.2,he]

private theorem value11 : 1 < test (Real.log (1/10^5)) := by
  let F : ℝ := Real.log (1/10^5)
  have h : Real.exp F = 1/10^5 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log11
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_small hf (by rw [h])).1
  have he := (Ref.small (F:=F) (by rw [h];norm_num)).2
  rw [h] at hv
  change 1 < test F
  linarith only [hv,hz.1,hz.2,he]

private theorem value20 : 1 < test (Real.log (1469/10^25)) := by
  let F : ℝ := Real.log (1469/10^25)
  have h : Real.exp F = 1469/10^25 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log20
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_small hf (by rw [h];norm_num)).1
  have he := Ref.first h
  rw [h] at hv he
  change 1 < test F
  linarith only [hv,hz.1,hz.2,he]

private theorem value21 : test (Real.log (1472/10^25)) < -1 := by
  let F : ℝ := Real.log (1472/10^25)
  have h : Real.exp F = 1472/10^25 := Real.exp_log (by norm_num)
  have hz : _ ≤ F ∧ F ≤ _ := log21
  have hf : F ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hv := (value_small hf (by rw [h];norm_num)).2
  have he := Ref.second h
  rw [h] at hv he
  change test F < -1
  linarith only [hv,hz.1,hz.2,he]

theorem signs (j : Fin 3) :
    direction j * test (Real.log (start j)) < -1 ∧ 1 < direction j * test (Real.log (stop j)) := by
  fin_cases j
  · change (-1:ℝ)*test (Real.log (22/10000)) < -1 ∧ 1 < (-1:ℝ)*test (Real.log (29/10000))
    constructor <;> linarith only [value00,value01]
  · change (1:ℝ)*test (Real.log (5/10^6)) < -1 ∧ 1 < (1:ℝ)*test (Real.log (1/10^5))
    constructor <;> linarith only [value10,value11]
  · change (-1:ℝ)*test (Real.log (1469/10^25)) < -1 ∧ 1 < (-1:ℝ)*test (Real.log (1472/10^25))
    constructor <;> linarith only [value20,value21]

local notation "t" => Real.exp F
local notation "m" => Chart.m
theorem slopes (j : Fin 3) {F : ℝ} (h : Real.exp F ∈ Icc (start j) (stop j)) :
    1 < direction j * deriv test F := by
  have hf := in_band h
  obtain ⟨hl,hu⟩ := residue_bounds hf
  have hp := (Real.exp_pos F).le
  have hm := Chart.m_pos.le
  have hm' := mul_nonneg hm hp
  fin_cases j
  · change 22/10000 ≤ Real.exp F ∧ Real.exp F ≤ 29/10000 at h
    change 1 < (-1:ℝ)*deriv test F
    have hr := Ref.small (F:=F) (by linarith only [h.1])
    have hf' : -7 ≤ F := by
      have hd := Real.log_le_log (by norm_num) h.1
      rw [Real.log_exp] at hd
      linarith only [log00.1,hd]
    have hd := (slope_large hf hf' (by linarith only [h.2])).2
    have hk := mul_le_mul_of_nonneg_left (show ref F + residue F ≤ -7 by linarith only [hr.2,hu]) hm'
    have hv := mul_le_mul Chart.m_bounds.1.le h.1 (by norm_num) hm
    by_contra! hh
    linarith only [hd,hk,hv,h.2,mul_le_mul_of_nonneg_left hh hp]
  · change 5/10^6 ≤ Real.exp F ∧ Real.exp F ≤ 1/10^5 at h
    change 1 < (1:ℝ)*deriv test F
    have hr := Ref.small (F:=F) (by linarith only [h.1])
    have hd := (slope_small hf h.2).1
    have hk := mul_le_mul_of_nonneg_left (show -27 ≤ ref F + residue F by linarith only [hr.1,hl]) hm'
    have hv := mul_le_mul Chart.m_bounds.2.le h.2 hp (by norm_num)
    by_contra! hh
    linarith only [hd,hk,hv,h.2,mul_le_mul_of_nonneg_left hh hp]
  · change 1469/10^25 ≤ Real.exp F ∧ Real.exp F ≤ 1472/10^25 at h
    change 1 < (-1:ℝ)*deriv test F
    have hr := mul_le_mul_of_nonneg_left (Ref.both h.1 h.2) hm
    have hd := (slope_small hf (by linarith only [h.2])).2
    have hk := mul_nonpos_of_nonneg_of_nonpos hm' (show residue F ≤ 0 by linarith only [hu])
    by_contra! hh
    linarith only [hr,hd,hk,Chart.m_bounds.1,h.2,mul_le_mul_of_nonneg_left hh hp]

#print axioms signs
#print axioms slopes
end
end RingChord
