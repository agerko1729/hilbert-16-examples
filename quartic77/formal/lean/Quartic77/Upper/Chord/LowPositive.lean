import Quartic77.Upper.Chord.Low

/-! # A positive lower bound on the gap from 0.018 to 0.044 -/
namespace Low77.Exact
open Set
open LowChord.Mid.Prim (poly appr)
noncomputable section
variable {F : ℝ}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem positive_interval {u d : ℤ} {t w₀ c₀ : ℝ}
    (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : t ≤ Real.exp F) (hu : Real.exp F ≤ (u:ℝ)/100000)
    (hb : Turn.LogOK u u 100000 (-5000) d 1000)
    (ht : 18/1000 ≤ t) (hw : 0 < w₀) (hc : 0 ≤ c₀)
    (hs : 13045/10^6+935469/10^5*w₀^2 ≤ t)
    (hm : (2789*(47/100)/t+2789*(44/10)+2790*(101/100))/(2789*(94/10)*w₀^2) ≤ c₀)
    (hi : 1/5 ≤ Mid.Prim.lo*w₀) (hj : Mid.Prim.hi*w₀ ≤ 2)
    (hv : 1 ≤ -534122-185764*((d:ℝ)/1000)-1-511800+2*Mid.Prim.vL w₀ w₀-c₀-280) :
    1 ≤ test F := by
  have hr := (Real.exp_le_exp.mpr he).trans_eq exp_f4
  have ha : -10 ≤ F := by linarith only [f3_left,third_width,hh]
  have h := low_of (F:=F) (by linarith only [ha]) (hr.trans (by norm_num))
  have hn := (Turn.LogOK.bounds hb (x:=(u:ℝ)/100000) (by push_cast;exact ⟨le_rfl,le_rfl⟩)).2
  push_cast at hn
  have he' := (Real.le_log_iff_exp_le ((Real.exp_pos F).trans_le hu)).mpr hu
  have hm' := mass_upper h ht hl hr hw hc hs hm
  have hp := (Mid.Prim.bound (x:=w₀) ⟨le_rfl,le_rfl⟩ hi (Or.inl hj)).1
  linarith only [(abs_le.mp h.value_band).1,hm',hp,ref_small ha,he',hn,hv]

private theorem sub0 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 1800/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 1900/100000) : 1 ≤ test F := by
  apply positive_interval (u:=1900) (d:= -3963) (w₀:=2300/100000) (c₀:=6358)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub1 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 1900/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 2120/100000) : 1 ≤ test F := by
  apply positive_interval (u:=2120) (d:= -3853) (w₀:=2522/100000) (c₀:=5058)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub2 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 2120/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 2550/100000) : 1 ≤ test F := by
  apply positive_interval (u:=2550) (d:= -3669) (w₀:=2951/100000) (c₀:=3381)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub3 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 2550/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 3200/100000) : 1 ≤ test F := by
  apply positive_interval (u:=3200) (d:= -3442) (w₀:=3647/100000) (c₀:=1915)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub4 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 3200/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 3860/100000) : 1 ≤ test F := by
  apply positive_interval (u:=3860) (d:= -3254) (w₀:=4500/100000) (c₀:=1061)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub5 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 3860/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 4310/100000) : 1 ≤ test F := by
  apply positive_interval (u:=4310) (d:= -3144) (w₀:=5225/100000) (c₀:=689)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

private theorem sub6 (hh : g3 ≤ F) (he : F ≤ f4)
    (hl : 4310/100000 ≤ Real.exp F) (hr : Real.exp F ≤ 4400/100000) : 1 ≤ test F := by
  apply positive_interval (u:=4400) (d:= -3123) (w₀:=5667/100000) (c₀:=544)
    hh he hl (by push_cast; exact hr) (by decide +kernel)
  all_goals norm_num [Mid.Prim.vL,Mid.Prim.lo,Mid.Prim.hi,Mid.Prim.tangentApprox,appr,poly]

theorem low_positive (hh : g3 ≤ F) (he : F ≤ f4) : 1 ≤ test F := by
  have hl : 1800/100000 ≤ Real.exp F := by linarith only [Real.exp_le_exp.mpr hh,exp_g3]
  have hu : Real.exp F ≤ 4400/100000 := by linarith only [Real.exp_le_exp.mpr he,exp_f4]
  rcases le_total (Real.exp F) (1900/100000) with hr | hl
  · exact sub0 hh he hl hr
  rcases le_total (Real.exp F) (2120/100000) with hr | hl
  · exact sub1 hh he hl hr
  rcases le_total (Real.exp F) (2550/100000) with hr | hl
  · exact sub2 hh he hl hr
  rcases le_total (Real.exp F) (3200/100000) with hr | hl
  · exact sub3 hh he hl hr
  rcases le_total (Real.exp F) (3860/100000) with hr | hl
  · exact sub4 hh he hl hr
  rcases le_total (Real.exp F) (4310/100000) with hr | hl
  · exact sub5 hh he hl hr
  exact sub6 hh he hl hu

end
end Low77.Exact
