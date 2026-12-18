import Quartic77.Upper.Low.Amount
import Quartic77.Macro.EllipseMass

/-! # Lower bounds on the outer-axis mass away from its turn -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (B X epX)
open Low77.Mid (W₀)
open Low77.Mid.Prim (V)
noncomputable section
set_option autoImplicit false
variable {F x y s r i o l m : ℝ} {j : Bool}

theorem nearby.loose (h : nearby j x) : |x-epX j| ≤ 1/10^12 := h.trans (by norm_num)

theorem Bwidth (s : ℝ) : B false 0 + 8*s^2 ≤ B false s ∧ B false s ≤ B false 0 + 10*s^2 := by
  have he : B false s = B false 0 + (delta/p)*s^2 := by
    rw [←route_W s,route]
    change B false 0 + 1*(delta*s^2/p) = _
    ring
  have hp : 0 < p := by linarith only [pq.1]
  have hl : 8 ≤ delta/p := (le_div_iff₀ hp).mpr (by linarith only [gap.1,pq.2.1])
  have hr : delta/p ≤ 10 := (div_le_iff₀ hp).mpr (by linarith only [gap.2,pq.1])
  rw [he]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg s),
    mul_le_mul_of_nonneg_right hr (sq_nonneg s)]

def pad := Icc (0:ℝ) (31/100)

theorem Bpad (hs : s ∈ pad) : B false s ∈ Icc (13/1000:ℝ) 1 :=
  ⟨by linarith only [(Bwidth s).1,starts.2.2.1,sq_nonneg s],
   by nlinarith only [(Bwidth s).2,starts.2.2.2,hs.1,hs.2]⟩

theorem prim_lip (hx : x ∈ pad) (hy : y ∈ pad) : |V x-V y| ≤ 9*10^6*|x-y| := by
  have hd (s : ℝ) (hs : s ∈ pad) : ‖deriv V s‖ ≤ 9*10^6 := by
    have he := Bpad hs
    rw [(Low77.Mid.Prim.derivative s).deriv,Real.norm_eq_abs]
    change |density false (B false s)| ≤ _
    rw [abs_of_nonneg (density_pos ⟨by linarith only [he.1],he.2⟩)]
    exact density_max he.1 he.2
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Low77.Mid.Prim.derivative x).differentiableAt) hd (convex_Icc _ _) hy hx

theorem nearby.pads (h : nearby j x) : sg j*X false x ∈ pad ∧ radic false (Q x) ∈ pad := by
  have he := (Low77.Fine.XF false h.fit).range (-309) 309 1000 (by cases j <;>decide +kernel)
  push_cast at he
  have hu : sg j*X false x ≤ 309/1000 := by
    cases j <;> simp only [sg,Bool.false_eq_true,if_false,if_true] <;> linarith only [he.1,he.2]
  have hv := (h.coord false).1
  exact ⟨⟨by linarith only [hv],by linarith only [hu]⟩,Real.sqrt_nonneg _,
    by linarith only [hu,(abs_le.mp (h.error false)).2]⟩

theorem nearby.primitive (h : nearby j x) :
    V (sg j*X false x) - 1 ≤ V (radic false (Q x)) := by
  have he := (abs_le.mp (prim_lip h.pads.2 h.pads.1)).1
  linarith only [he,h.error false]

structure Crop (F r : ℝ) : Prop where
  lo : 1/100000 ≤ r
  hi : r ≤ 6/1000
  mark : Real.exp F ≤ (98/100)*(1304/100000+8*r^2)

theorem Crop.sharp (h : Crop F r) (hs : s ∈ pad) (hl : r ≤ s) :
    (999/1000)*W₀ s ≤ along false true (W F) s := by
  have hv := Bpad hs
  have hp : 0 < B false s := by linarith only [hv.1]
  have ht : Real.exp F / B false s ≤ 98/100 := by
    rw [div_le_iff₀ hp]
    linarith only [h.mark,starts.2.2.1,(Bwidth s).1,
      pow_le_pow_left₀ (by linarith only [h.lo] : 0 ≤ r) hl 2]
  have hk : kAt F (B false s) ≤ 1/10^17 := by
    rw [ratio F hp]
    refine (pow_le_pow_left₀ (by positivity) ht _).trans ?_
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show (98:ℤ)^2789*10^17 ≤ 100^2789 by decide +kernel)
  rw [along,route_W]
  exact Wsharp (h.lo.trans hl) hp hv.2 (radB false s) hk

theorem Site.mass (h : Site j F i o) (ht : Real.exp F ≤ 130/10000) (hr : Crop F r) :
    (999/1000)*(V (sg j*X false i)-1-9*10^6*r) ≤ lowerGain F i o := by
  let v := radic false (Q i)
  have hv : v ∈ pad := h.near.pads.2
  have hp : r ∈ pad := ⟨by linarith only [hr.lo],by linarith only [hr.hi]⟩
  have hrv : r ≤ v := by
    have hu := h.near.span.1
    change (if j then 62/1000 else 308/1000) ≤ v at hu
    split at hu <;> linarith only [hu,hr.hi]
  have he : route false true v = Q i := (route_W _).trans (h.near.model false)
  have hh := change_axis (i:=false) (b:=true) (fun _ hu => W_cont F hu) hv.1 (by rw [he];exact h.inn.pos)
  rw [he,show sg true = 1 by rfl,one_mul] at hh
  have hg : (∫ t in 0..v, along false true (W F) t) ≤ lowerGain F i o := by
    rw [hh.2,lowerGain]
    have e := intervalIntegral.integral_add_adjacent_intervals
      (integrable (fun _ hz => W_cont F hz) h.out.pos (zero_pos false))
      (integrable (fun _ hz => W_cont F hz) (zero_pos false) h.inn.pos)
    have hb : Q o ≤ B false 0 := by linarith only [h.outerQ ht,starts.2.2.1]
    have hn : 0 ≤ ∫ t in Q o..B false 0, W F t := intervalIntegral.integral_nonneg hb
      (fun z hz => W_pos F (h.out.pos.trans_le hz.1) (by linarith only [hz.2,starts.2.2.2]))
    linarith only [e,hn]
  let f := along false true (W F)
  have hf : ContinuousOn f (Icc 0 v) := hh.1
  have hl := (hf.mono (Icc_subset_Icc_right hrv)).intervalIntegrable_of_Icc (μ:=volume) hp.1
  have hu := (hf.mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc (μ:=volume) hrv
  have hm : 0 ≤ ∫ s in 0..r, f s := by
    apply intervalIntegral.integral_nonneg hp.1
    intro s hs
    have hw := Bpad (show s ∈ pad from ⟨hs.1,hs.2.trans hp.2⟩)
    unfold f along;rw [route_W]
    exact mul_nonneg (W_pos _ (by linarith only [hw.1]) hw.2) (rate_pos _ hs.1)
  have ha := intervalIntegral.integral_mono_on hrv
    ((Low77.Mid.Prim.cont.intervalIntegrable r v).const_mul (999/1000:ℝ)) hu
    (fun s hs => hr.sharp ⟨hp.1.trans hs.1,hs.2.trans hv.2⟩ hs.1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Low77.Mid.Prim.derivative t) (Low77.Mid.Prim.cont.intervalIntegrable _ _)] at ha
  have ha' : V r ≤ 9*10^6*r := by
    have hw := (abs_le.mp (prim_lip hp (show (0:ℝ) ∈ pad by norm_num [pad]))).2
    rw [show V 0 = 0 by simp [V],sub_zero,sub_zero,abs_of_nonneg hp.1] at hw
    exact hw
  change (∫ t in 0..v, f t) ≤ _ at hg
  have hm' : V (sg j*X false i) - 1 ≤ V v := h.near.primitive
  linarith only [ha,ha',hm,hm',hg,intervalIntegral.integral_add_adjacent_intervals hl hu]

theorem total_mass (a : Site false F i l) (b : Site true F m o) (ht : Real.exp F ≤ 130/10000) :
    (if Real.exp F ≤ 9/1000 then 510000 else 400000) ≤ lowerGain F i l+lowerGain F m o := by
  have ha (r : ℝ) (hr : Crop F r) :
      (999/1000)*(511300-2-18*10^6*r) ≤ lowerGain F i l+lowerGain F m o := by
    have h := a.mass ht hr
    have g := b.mass ht hr
    simp only [sg,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,Low77.Mid.Prim.odd] at h g
    linarith only [h,g,(Low77.Mid.w_ends a.near.loose b.near.loose).1]
  split
  · rename_i hh
    linarith only [ha (1/100000) ⟨le_rfl,by norm_num,by linarith only [hh]⟩]
  · linarith only [ha (6/1000) ⟨by norm_num,le_rfl,by linarith only [ht]⟩]

end
end Lower77.Low
