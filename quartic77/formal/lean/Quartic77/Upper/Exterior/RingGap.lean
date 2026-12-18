import Quartic77.Upper.Exterior.Bridge
import Quartic77.Exterior.RingCert

/-!
# No further annular zeros in the regular band

Write the scaled period as the sum of the calibrated reference,
the inner contribution and the outer contribution. We use a positive
lower bound on the scaled period between the second and third windows,
subdividing where the size of the outer error changes.
-/
namespace Ring77.Upper
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F : ℝ}
local notation "t" => Real.exp F

private theorem expTen (n : ℕ) : Real.exp (-((n:ℝ)*Real.log 10)) = 1/10^n := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]

private theorem bonus_l : bonus z₀ = 1 := by rw [bonus_exp,sub_self,mul_zero,Real.exp_zero]
private theorem bonus_r : bonus z₁ = 1/1000 := by
  rw [bonus_exp,show 2788*(z₀-z₁) = -((3:ℕ)*Real.log 10) by unfold z₁; push_cast; ring,expTen]
  norm_num

private theorem bonus_pos (F : ℝ) : 0 < bonus F := by rw [bonus_exp]; exact Real.exp_pos _
private theorem by₀ : -5810/1000 ≤ y₀ ∧ y₀ ≤ -5808/1000 := by
  have h := (show Low77.LogOK 3 3 1000 (-5810) (-5808) 1000 by decide +kernel).bounds
    (x:=3/1000) (by norm_num)
  push_cast at h
  exact h
private theorem ey₀ : Real.exp y₀ = 3/1000 := Real.exp_log (by norm_num)


private theorem by₁ : -5548/1000 ≤ y₁ ∧ y₁ ≤ -5545/1000 := by
  have h := (show Low77.LogOK 39 39 10000 (-5548) (-5545) 1000 by decide +kernel).bounds
    (x:=39/10000) (by norm_num)
  push_cast at h
  exact h
private theorem ey₁ : Real.exp y₁ = 39/10000 := Real.exp_log (by norm_num)


private theorem bw₀ : -21000/1000 ≤ w₀ ∧ w₀ ≤ -20000/1000 := by
  have h := (show Low77.LogOK 1 1 1000000000 (-21000) (-20000) 1000 by decide +kernel).bounds
    (x:=1/1000000000) (by norm_num)
  push_cast at h
  exact h
private theorem ew₀ : Real.exp w₀ = 1/1000000000 := Real.exp_log (by norm_num)


private theorem bw₁ : -17000/1000 ≤ w₁ ∧ w₁ ≤ -16000/1000 := by
  have h := (show Low77.LogOK 5 5 100000000 (-17000) (-16000) 1000 by decide +kernel).bounds
    (x:=5/100000000) (by norm_num)
  push_cast at h
  exact h
private theorem ew₁ : Real.exp w₁ = 5/100000000 := Real.exp_log (by norm_num)


private theorem weak_bonus (hf : z₁ ≤ F) : bonus F ≤ 1/1000 := by
  rw [←bonus_r,bonus_exp,bonus_exp,Real.exp_le_exp]
  linarith only [hf]

private theorem little (hf : F ≤ w₀) : t ≤ 1/10^9 := by
  have hp := Real.exp_le_exp.mpr hf
  rw [ew₀] at hp
  linarith only [hp]

theorem bottom (hf : F ∈ band) (ht : F ≤ z₀) : 1 < test F := by
  have hz : z₀ < z₁ := (labels 2).2.1
  have hu : z₁ < w₀ := apart (i:=1) (j:=2) (by decide)
  have hq := little (ht.trans (hz.trans hu).le)
  have he := value_eq hf
  have hr := (tail_small hf (hq.trans (by norm_num)) false).1
  have hb : 1 ≤ bonus F := by
    rw [←bonus_l,bonus_exp,bonus_exp,Real.exp_le_exp]
    linarith only [ht]
  have hm : 1 ≤ leading F := by linarith only [(leading_bounds hf).1,ht,hz,hu,bw₀.2]
  have hp := Real.exp_pos F
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he,hr,hb,mul_le_mul_of_nonneg_left hm hp.le]

theorem lower_gap (hf : F ∈ band) (ht : z₁ ≤ F) (hu : F ≤ w₀) : test F < -1 := by
  have he := value_eq hf
  have hq := little hu
  have hr := (tail_small hf (hq.trans (by norm_num)) false).2
  have hb := weak_bonus ht
  have hm : leading F ≤ 5000000 := by linarith only [(leading_bounds hf).2,hf.1]
  have hp := Real.exp_pos F
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he,hr,hb,mul_le_mul_of_nonneg_left hm hp.le,hq]

theorem top (hf : F ∈ band) (ht : y₁ ≤ F) : test F < -1 := by
  have hz : z₁ < y₀ := apart (i:=0) (j:=2) (by decide)
  have hu : y₀ < y₁ := (labels 0).2.1
  have hq := Real.exp_le_exp.mpr ht
  rw [ey₁] at hq
  have he := value_eq hf
  have hr := (abs_le.mp (tail_all hf)).2
  have hb := weak_bonus ((hz.trans hu).le.trans ht)
  have hm : leading F ≤ -8000 := by linarith only [(leading_bounds hf).2,ht,by₁.1]
  have hp := Real.exp_pos F
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he,hr,hb,mul_le_mul_of_nonneg_left hm hp.le,hq]

private theorem from_bounds (hf : F ∈ band) {A B : ℝ} (ht : -B ≤ tail false F)
    (hl : A+1 ≤ leading F) (hp : B ≤ t*A) : 1 < test F := by
  have hr := Real.exp_pos F
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [ht,hp,value_eq hf,bonus_pos F,mul_le_mul_of_nonneg_left hl hr.le]

private theorem when_small (hf : F ∈ band) (ht : t ≤ 1/10^7) (hl : w₁ ≤ F) :
    1 < test F := by
  have hy := (show Low77.LogOK 1 1 10000000 (-17) (-16) 1 by decide +kernel).bounds
    (x:=1/10^7) (by norm_num)
  have hx := (Real.le_log_iff_exp_le (by norm_num)).mpr ht
  push_cast at hy
  have hu := Real.exp_le_exp.mpr hl
  rw [ew₁] at hu
  exact from_bounds (A:=1700000) hf (tail_small hf ht false).1
    (by linarith only [hx,hy.2,(leading_bounds hf).1]) (by linarith only [hu])

private theorem when_mid (hf : F ∈ band) (ht : 1/10^7 ≤ t) (hk : t ≤ 4/10^5) :
    1 < test F := by
  rcases le_total F (-12) with ha|ha
  · exact from_bounds (A:=1100000) hf (tail_mid hf hk)
      (by linarith only [ha,(leading_bounds hf).1]) (by linarith only [ht])
  · have hp := (show Low77.LogOK 1 1 1000000 (-14) (-12) 1 by decide +kernel).bounds
      (x:=1/10^6) (by norm_num)
    have hq := (show Low77.LogOK 4 4 100000 (-11) (-10) 1 by decide +kernel).bounds
      (x:=4/10^5) (by norm_num)
    push_cast at hp hq
    have hx : 1/10^6 ≤ t := (Real.log_le_iff_le_exp (by norm_num)).mp
      (by linarith only [hp.2,ha])
    have hz := (Real.le_log_iff_exp_le (by norm_num)).mpr hk
    exact from_bounds (A:=700000) hf (tail_mid hf hk)
      (by linarith only [hz,hq.2,(leading_bounds hf).1]) (by linarith only [hx])

private theorem when_high (hf : F ∈ band) (ht : 4/10^5 ≤ t) (hk : F ≤ y₀) :
    1 < test F := by
  have hr := (abs_le.mp (tail_all hf)).1
  rcases le_total F (-7) with ha|ha
  · exact from_bounds (A:=230000) hf hr
      (by linarith only [ha,(leading_bounds hf).1]) (by linarith only [ht])
  · have hp := (show Low77.LogOK 8 8 10000 (-8) (-7) 1 by decide +kernel).bounds
      (x:=8/10000) (by norm_num)
    push_cast at hp
    have hx : 8/10000 ≤ t := (Real.log_le_iff_le_exp (by norm_num)).mp
      (by linarith only [hp.2,ha])
    exact from_bounds (A:=20000) hf hr
      (by linarith only [hk,by₀.2,(leading_bounds hf).1]) (by linarith only [hx])

theorem upper_gap (hf : F ∈ band) (ht : w₁ ≤ F) (hu : F ≤ y₀) : 1 < test F := by
  rcases le_total t (1/10^7) with h|h
  · exact when_small hf h ht
  rcases le_total t (4/10^5) with k|k
  · exact when_mid hf h k
  · exact when_high hf k hu

theorem small_period (hf : F ∈ band) (hs : |test F| ≤ 1) :
    ∃ i : Fin 3, F ∈ Ioo (left i) (right i) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  have ht : z₀ < F := lt_of_not_ge (fun h => hr.not_gt (bottom hf h))
  rcases lt_or_ge F z₁ with hx | hx
  · exact ⟨2,ht,hx⟩
  have hu : w₀ < F := lt_of_not_ge (fun h => hl.not_gt (lower_gap hf hx h))
  rcases lt_or_ge F w₁ with hy | hy
  · exact ⟨1,hu,hy⟩
  have hv : y₀ < F := lt_of_not_ge (fun h => hr.not_gt (upper_gap hf hy h))
  exact ⟨0,hv,lt_of_not_ge (fun h => hl.not_gt (top hf h))⟩

end
end Ring77.Upper
