import Quartic75.Low.LOWIntegral

/-! # Uniform sign margins for the W contribution to the slope -/

namespace LowChord.West
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m
local notation "p" => C false
local notation "δ" => d false
local notation "a₀" => a false
local notation "b₀" => b false
local notation "B₀" => B false
local notation "Z₀" => Z false
local notation "k₀" => k false
variable {s F : ℝ}

variable {r : ℝ}

lemma low_mid (ht : 36/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 44/1000)
    (hr : 45/1000 ≤ r) : 27/2 ≤ ∫ s in 0..r, gap F s := by
  have h := tail_lower (a:=10) (b:=46/10) (K:=764) (x:=2/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
    (by linarith only [dmBounds.2]) (V02 ht (by linarith only [hu])) (U045 hu)
    (by linarith only [(bBoundsAt (45/1000)).2,aBounds.1]) bBounds.1
  linarith only [h]

lemma low_high (ht : 11/100 ≤ Real.exp F) (hu : Real.exp F ≤ 11413/10^5)
    (hr : 89995/10^6 ≤ r) : 38/10 ≤ ∫ s in 0..r, gap F s := by
  have h := tail_lower (a:=42/10) (b:=46/10) (K:=1530) (x:=76/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
    (by linarith only [dmBounds.2]) (V076 ht (by linarith only [hu])) (U089 hu)
    (by linarith only [(bBoundsAt (89995/10^6)).2,aBounds.1]) bBounds.1
  linarith only [h]

lemma gap_box {x y u : ℝ} (hx : 0 < x) (hu : 0 < u) (hl : x ≤ Z₀ F s)
    (hh : Z₀ F s ≤ y) (hk : u ≤ k₀ F s) :
    gap F s ≤ (103/100*(49/100 + 461/100*y + 101/100*y^2)/u + 49/100/x)/(735*u) := by
  have hy := (hx.trans_le hl).trans_le hh
  have ha := ap
  have hb := bpos
  have hc := cp
  have hp := pp
  have hz := Z_pos false F s
  have hv := k_pos false F s
  have hd : 735*u ≤ p*Z₀ F s+m*k₀ F s := (mul_le_mul mBounds.1 hk hu.le Chart.m_pos.le).trans
    (le_add_of_nonneg_left (by positivity))
  have hpc : p ≤ 103/100 := by linarith only [pBounds.2]
  have h₀ := aBounds.2
  have h₁ := bBounds.2
  have h₂ := cBounds.2
  refine (gap_up F s).trans ?_
  gcongr

lemma head_mid (ht : 36/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 44/1000)
    (hs : s ∈ Icc (0:ℝ) (2/100)) : gap F s ≤ 50 := by
  have hb : B₀ s ≤ 3/100 := (bMono hs.1 hs.2).trans (by linarith only [(bBoundsAt (2/100)).2])
  have hh : Real.exp F ≤ 1/5 := by linarith only [hu]
  have h := gap_box (y:=5/100) (u:=6/1000) (by norm_num) (by norm_num)
    (ht.trans (zl hh s)) (zup (by linarith only [hb]) (by linarith only [hu]))
    (k_lower hh (by linarith only [ht,hb]))
  linarith only [h]

lemma head_high (ht : 11/100 ≤ Real.exp F) (hu : Real.exp F ≤ 11413/10^5)
    (hs : s ∈ Icc (0:ℝ) (76/1000)) : gap F s ≤ 5 := by
  have hb : B₀ s ≤ 9/100 := (bMono hs.1 hs.2).trans (by linarith only [(bBoundsAt (76/1000)).2])
  have hh : Real.exp F ≤ 1/5 := by linarith only [hu]
  have h := gap_box (y:=12/100) (u:=2/100) (by norm_num) (by norm_num)
    (ht.trans (zl hh s)) (zup (by linarith only [hb]) (by linarith only [hu]))
    (k_lower hh (by linarith only [ht,hb]))
  linarith only [h]

lemma int_upper {v u : ℝ} {f : ℝ → ℝ} (hv : 0 ≤ v) (hc : Continuous f)
    (hu : ∀ s ∈ Icc 0 v, f s ≤ u) : (∫ s in 0..v, f s) ≤ v*u := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hv (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hu
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

lemma B_upper (hs : 0 ≤ s) (hu : s ≤ 284/1000) : B₀ s ≤ 94/100 :=
  (bMono hs hu).trans (by linarith only [(bBoundsAt (284/1000)).2])

private lemma bmax (hl : 0 ≤ r) (hr : r ≤ 284/1000) : b₀+c₀*B₀ r ≤ 56/10 := by
  have h := mul_le_mul cBounds.2 (B_upper hl hr) (bp r).le (by norm_num)
  linarith only [h,bBounds.2]

lemma up_mid (ht : 36/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 44/1000)
    (hl : 2/100 ≤ r) (hr : r ≤ 284/1000) : (∫ s in 0..r, gap F s) ≤ 55 := by
  have h := tail_upper (a:=17) (b:=56/10) (K:=338) (F:=F)
    (by norm_num) (by norm_num) (by norm_num) hl (by linarith only [dmBounds.1])
    (by linarith only [(bBoundsAt (2/100)).1,aBounds.2]) (bmax (by linarith only [hl]) hr)
  have g := int_upper (v:=2/100) (by norm_num) (gap_cont F) (fun s hs => head_mid ht hu hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gap_cont F).intervalIntegrable 0 (2/100)) ((gap_cont F).intervalIntegrable _ r)]
  linarith only [h,g]

lemma up_high (ht : 11/100 ≤ Real.exp F) (hu : Real.exp F ≤ 11413/10^5)
    (hl : 76/1000 ≤ r) (hr : r ≤ 284/1000) : (∫ s in 0..r, gap F s) ≤ 7 := by
  have h := tail_upper (a:=55/10) (b:=56/10) (K:=1285) (F:=F)
    (by norm_num) (by norm_num) (by norm_num) hl (by linarith only [dmBounds.1])
    (by linarith only [(bBoundsAt (76/1000)).1,aBounds.2]) (bmax (by linarith only [hl]) hr)
  have g := int_upper (v:=76/1000) (by norm_num) (gap_cont F) (fun s hs => head_high ht hu hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gap_cont F).intervalIntegrable 0 (76/1000)) ((gap_cont F).intervalIntegrable _ r)]
  linarith only [h,g]

lemma gap_split (L R F : ℝ) :
    (∫ s in L..R, D false F s) - (∫ s in L..R, A false F s) =
      (∫ s in 0..R, gap F s) + (∫ s in 0..-L, gap F s) := by
  rw [← split (gap_cont F) (gap_even F)]
  exact (intervalIntegral.integral_sub ((Ds_cont false F).intervalIntegrable _ _)
    ((As_cont false F).intervalIntegrable _ _)).symm

theorem gap_mid {L R : ℝ} (h : Ends L R) (ht : 36/1000 ≤ Real.exp F)
    (hu : Real.exp F ≤ 44/1000) : 27 ≤ (∫ s in L..R, D false F s) - ∫ s in L..R, A false F s := by
  rcases h with ⟨_,hl,hr,_⟩
  rw [gap_split]
  have h₁ := low_mid (r:=R) ht hu (by linarith only [hr])
  have h₂ := low_mid (r:=-L) ht hu (by linarith only [hl])
  linarith only [h₁,h₂]

theorem gap_high {L R : ℝ} (h : Ends L R) (ht : 11/100 ≤ Real.exp F)
    (hu : Real.exp F ≤ 11413/10^5) : (∫ s in L..R, D false F s) - (∫ s in L..R, A false F s) ≤ 14 := by
  rcases h with ⟨hl,hl',hr,hr'⟩
  rw [gap_split]
  have h₁ := up_high (r:=R) ht hu (by linarith only [hr]) (by linarith only [hr'])
  have h₂ := up_high (r:=-L) ht hu (by linarith only [hl']) (by linarith only [hl])
  linarith only [h₁,h₂]

end
end LowChord.West
