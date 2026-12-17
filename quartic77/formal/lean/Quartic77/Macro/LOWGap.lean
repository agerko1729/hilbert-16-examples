import Quartic77.Macro.LOWIntegral

/-! # Uniform sign margins for the W contribution to the slope -/

namespace Low77.West
open Quartic77.Fixed Set MeasureTheory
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

lemma gap_box {x y u : ℝ} (hx : 0 < x) (hu : 0 < u) (hl : x ≤ Z₀ F s)
    (hh : Z₀ F s ≤ y) (hk : u ≤ k₀ F s) :
    gap F s ≤ (103/100*(47/100 + 44/10*y + 101/100*y^2)/u + 47/100/x)/(2789*u) := by
  have hy := (hx.trans_le hl).trans_le hh
  have ha := ap
  have hb := bpos
  have hc := cp
  have hp := pp
  have hz := Z_pos false F s
  have hv := k_pos false F s
  have hd : 2789*u ≤ p*Z₀ F s+m*k₀ F s := (mul_le_mul mBounds.1 hk hu.le Chart.m_pos.le).trans
    (le_add_of_nonneg_left (by positivity))
  have hpc : p ≤ 103/100 := by linarith only [pBounds.2]
  have h₀ := aBounds.2
  have h₁ := bBounds.2
  have h₂ := cBounds.2
  refine (gap_up F s).trans ?_
  gcongr

lemma head_mid (ht : 18/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 18/1000)
    (hs : s ∈ Icc (0:ℝ) (15/1000)) : gap F s ≤ 60 := by
  have hb : B₀ s ≤ 16/1000 := (bMono hs.1 hs.2).trans (by linarith only [(bBoundsAt (15/1000)).2])
  have hh : Real.exp F ≤ 1/5 := by linarith only [hu]
  have h := gap_box (y:=2/100) (u:=2/1000) (by norm_num) (by norm_num)
    (ht.trans (zl hh s)) (zup (by linarith only [hb]) (by linarith only [hu]))
    (k_lower hh (by linarith only [ht,hb]))
  linarith only [h]

lemma head_high (ht : 44/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 485/10000)
    (hs : s ∈ Icc (0:ℝ) (48/1000)) : gap F s ≤ 7 := by
  have hb : B₀ s ≤ 36/1000 := (bMono hs.1 hs.2).trans (by linarith only [(bBoundsAt (48/1000)).2])
  have hh : Real.exp F ≤ 1/5 := by linarith only [hu]
  have h := gap_box (y:=5/100) (u:=8/1000) (by norm_num) (by norm_num)
    (ht.trans (zl hh s)) (zup (by linarith only [hb]) (by linarith only [hu]))
    (k_lower hh (by linarith only [ht,hb]))
  linarith only [h]

lemma int_upper {v u : ℝ} {f : ℝ → ℝ} (hv : 0 ≤ v) (hc : Continuous f)
    (hu : ∀ s ∈ Icc 0 v, f s ≤ u) : (∫ s in 0..v, f s) ≤ v*u := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hv (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hu
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

lemma B_upper (hs : 0 ≤ s) (hu : s ≤ 31/100) : B₀ s ≤ 94/100 :=
  (bMono hs hu).trans (by linarith only [(bBoundsAt (31/100)).2])

private lemma bmax (hl : 0 ≤ r) (hr : r ≤ 31/100) : b₀+c₀*B₀ r ≤ 56/10 := by
  have h := mul_le_mul cBounds.2 (B_upper hl hr) (bp r).le (by norm_num)
  linarith only [h,bBounds.2]

lemma up_mid (ht : 18/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 18/1000)
    (hl : 15/1000 ≤ r) (hr : r ≤ 31/100) : (∫ s in 0..r, gap F s) ≤ 135 := by
  have h := tail_upper (a:=32) (b:=56/10) (K:=790) (F:=F)
    (by norm_num) (by norm_num) (by norm_num) hl (by linarith only [dmBounds.1])
    (by linarith only [(bBoundsAt (15/1000)).1,aBounds.2]) (bmax (by linarith only [hl]) hr)
  have g := int_upper (v:=15/1000) (by norm_num) (gap_cont F) (fun s hs => head_mid ht hu hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gap_cont F).intervalIntegrable 0 (15/1000)) ((gap_cont F).intervalIntegrable _ r)]
  linarith only [h,g]

lemma up_high (ht : 44/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 485/10000)
    (hl : 48/1000 ≤ r) (hr : r ≤ 31/100) : (∫ s in 0..r, gap F s) ≤ 23 := by
  have h := tail_upper (a:=14) (b:=56/10) (K:=2520) (F:=F)
    (by norm_num) (by norm_num) (by norm_num) hl (by linarith only [dmBounds.1])
    (by linarith only [(bBoundsAt (48/1000)).1,aBounds.2]) (bmax (by linarith only [hl]) hr)
  have g := int_upper (v:=48/1000) (by norm_num) (gap_cont F) (fun s hs => head_high ht hu hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gap_cont F).intervalIntegrable 0 (48/1000)) ((gap_cont F).intervalIntegrable _ r)]
  linarith only [h,g]

lemma gap_split (L R F : ℝ) :
    (∫ s in L..R, D false F s) - (∫ s in L..R, A false F s) =
      (∫ s in 0..R, gap F s) + (∫ s in 0..-L, gap F s) := by
  rw [← split (gap_cont F) (gap_even F)]
  exact (intervalIntegral.integral_sub ((Ds_cont false F).intervalIntegrable _ _)
    ((As_cont false F).intervalIntegrable _ _)).symm

lemma low_mid (ht : 14/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 18/1000)
    (hr : 25/1000 ≤ r) : 55 ≤ ∫ s in 0..r, gap F s := by
  have ha : V (ratio F 0) ≤ 16 :=
    UVleft (by linarith only [hu]) (by norm_num) (by linarith only [ht,(bBoundsAt 0).2])
  have hl := (bBoundsAt (25/1000)).1
  have hk : k₀ F (25/1000) ≤ 1/10^17 := Mid.k_small (by linarith only [hu,hl])
  have hj := j_bound (s:=25/1000) (F:=F) (u:=1/10^6)
    (by norm_num) (by linarith only [hl,hk])
  have hb := UVright (s:=25/1000) (F:=F) (u:=2781) (by norm_num) (by linarith only [hj])
  have h := tail_lower (a:=24) (b:=43/10) (K:=1325) (x:=0)
    (by norm_num) (by norm_num) le_rfl (by norm_num) hr
    (by linarith only [dmBounds.2]) ha hb
    (by linarith only [(bBoundsAt (25/1000)).2,aBounds.1]) bBounds.1
  linarith only [h]

end
end Low77.West
