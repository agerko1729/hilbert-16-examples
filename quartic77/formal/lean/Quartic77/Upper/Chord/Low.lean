import Quartic77.Upper.Chord.Far

/-! # Signs between the first four crossings -/
namespace Low77.Exact
open Center77.Upper Quartic77.Fixed Set West Mid
noncomputable section
variable {F s r : ℝ}
set_option maxRecDepth 65536

theorem low_negative (hl : -5 ≤ F) (ht : F ≤ f3) : test F ≤ -1 := by
  have hu := (Real.exp_le_exp.mpr ht).trans_eq exp_f3
  have h := low_of (F:=F) (by linarith only [hl]) (hu.trans (by norm_num))
  have he := (abs_le.mp h.value_band).2
  by_cases hb : Real.exp F ≤ 1/100
  · linarith only [he,hl,ref_neg F,(Mid.smallW h hb).1.1]
  · have hz := Turn.LogOK.bounds (l:=1) (r:=1) (n:=100) (u:= -462) (v:=0) (m:=100)
      (by decide +kernel) (x:=1/100) (by norm_num)
    push_cast at hz
    have ha := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1/100)).mpr (le_of_not_ge hb)
    have hh := (bBoundsAt (113/10000)).1
    have hw : w F 0 ≤ 113/10000 :=
      w_le (by norm_num) (zup (by linarith only [hh,(bBoundsAt 0).2]) (by linarith only [hh,hu]))
    linarith only [he,hz.1,ha,ref_neg F,lower h,monoPV hw,Mid.Prim.mark14]

theorem gap_head (ht : 18/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 44/1000)
    (hs : s ∈ Icc (0:ℝ) (15/1000)) : gap F s ≤ 80 := by
  have hb : B false s ≤ 16/1000 :=
    (bMono hs.1 hs.2).trans (by linarith only [(bBoundsAt (15/1000)).2])
  have hh : Real.exp F ≤ 1/5 := by linarith only [hu]
  have h := gap_box (y:=6/100) (u:=2/1000) (by norm_num) (by norm_num)
    (ht.trans (zl hh s)) (zup (by linarith only [hb]) (by linarith only [hu]))
    (k_lower hh (by linarith only [ht,hb]))
  linarith only [h]

theorem gap_bound (ht : 18/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 44/1000)
    (hr : r ∈ Icc (6/100:ℝ) (31/100)) : (∫ s in 0..r, gap F s) ≤ 150 := by
  have hl : 15/1000 ≤ r := by linarith only [hr.1]
  have hb := mul_le_mul cBounds.2 (B_upper (s:=r) (by linarith only [hl]) hr.2) (bp r).le (by norm_num)
  have h := tail_upper (a:=32) (b:=56/10) (K:=790) (F:=F)
    (by norm_num) (by norm_num) (by norm_num) hl (by linarith only [dmBounds.1])
    (by linarith only [(bBoundsAt (15/1000)).1,aBounds.2]) (by linarith only [hb,bBounds.2])
  have g := int_upper (v:=15/1000) (by norm_num) (gap_cont F) (fun s hs => gap_head ht hu hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gap_cont F).intervalIntegrable 0 (15/1000)) ((gap_cont F).intervalIntegrable _ r)]
  linarith only [h,g]

theorem mass_upper {t w₀ c₀ : ℝ} (h : Low F) (ht : 18/1000 ≤ t) (hl : t ≤ Real.exp F)
    (hu : Real.exp F ≤ 44/1000) (hw : 0 < w₀) (hc : 0 ≤ c₀)
    (hs : 13045/10^6+935469/10^5*w₀^2 ≤ t)
    (hm : (2789*(47/100)/t+2789*(44/10)+2790*(101/100))/(2789*(94/10)*w₀^2) ≤ c₀) :
    total D false F ≤ 511800 - 2*Prim.V w₀ + c₀ := by
  have hz (s : ℝ) := hl.trans (zl (F:=F) (by linarith only [hu]) s)
  have hg (s : ℝ) : w₀ ≤ w F s := le_w hw.le (((bBoundsAt w₀).2.trans hs).trans (hz s))
  have bound := upper h hu hc
    (fun s hs => (corr_box hs h.ceiling (by linarith only [ht]) hw (hz s) (hg s)).trans hm)
    (fun _ hr => gap_bound (ht.trans hl) hu hr)
  linarith only [bound,monoPV (hg 0)]

end
end Low77.Exact
