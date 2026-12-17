import Quartic75.Exterior.PEBodyAxis

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace LowPhase
variable {F x y z s err : ℝ}

def phase (x z : ℝ) := (q*(1-x)-1)*(x/z)^Chart.m

lemma kin (F : ℝ) (hx : 0 < x) (hz : 0 < z) :
    kAt F x*(x/z)^Chart.m = kAt F z := by
  rw [Real.div_rpow hx.le hz.le,←mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos hz _).ne']
  rw [mul_comm (kAt _ x),mul_comm (kAt _ z),weight_eq F hx,weight_eq F hz]

private lemma kd (F : ℝ) (hx : 0 < x) :
    HasDerivAt (kAt F) (-(Chart.m*kAt F x/x)) x := by
  have h := (((Real.hasDerivAt_log hx.ne').const_sub F).const_mul Chart.m).exp
  convert h using 1
  unfold kAt
  ring

lemma rate (ht : Good F) (hx : 1/10 ≤ x) (hy : y ≤ Z F) (hxy : x ≤ y)
    (hk : kAt F x ≤ 20) :
    20*(y-x) ≤ kAt F x - kAt F y ∧ kAt F x - kAt F y ≤ 10^6*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | ho
  · simp
  have hp : 0 < x := by linarith only [hx]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (kAt F)
    (fun z => -(Chart.m*kAt F z/z)) ho
    (fun _ hu => (kd F (hp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => kd F (hp.trans hu.1))
  have hlo := Body.k_lower ht (hp.trans hu.1) (hu.2.le.trans hy)
  have hhi := (Body.k_anti F hp hu.1.le).trans hk
  have hq : 20 ≤ Chart.m*kAt F u/u := (le_div_iff₀ (hp.trans hu.1)).mpr (by
    linarith only [Chart.m_bounds.1,mul_le_mul_of_nonneg_left hlo Chart.m_pos.le,hu.2,hy,ht.zl])
  have hr : Chart.m*kAt F u/u ≤ 10^6 := (div_le_iff₀ (hp.trans hu.1)).mpr (by
    linarith only [Chart.m_bounds.2,mul_le_mul_of_nonneg_left hhi Chart.m_pos.le,hu.1,hx])
  rw [eq_div_iff (sub_pos.mpr ho).ne'] at he
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hxy)],
         by linarith only [he,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)]⟩

lemma start (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err) :
    kAt F x ≤ 20 ∧ |kAt F x-(q*(1-x)-1)| ≤ 20*err := by
  have hz : 1 ≤ kAt F (Z F) := Body.k_lower ht ht.Zp le_rfl
  have hp : 0 < x := by linarith only [hx.1]
  have hh := kin F hp ht.Zp
  have hq : q*(1-x)-1 ≤ 13 := by linarith only [Peak75.q_bounds.2,mul_pos Peak75.Coords.q_pos hp]
  have hv : 1/20 ≤ (x/(Z F))^Chart.m := by
    have hm := mul_le_mul_of_nonneg_right hq
      (Real.rpow_nonneg (div_pos hp ht.Zp).le Chart.m)
    unfold phase at he
    linarith only [hz,(abs_le.mp he).1,hs,hm]
  have hu : |kAt F x-(q*(1-x)-1)| ≤ 20*err := by
    have hm := mul_le_mul_of_nonneg_left hv (abs_nonneg (kAt F x-(q*(1-x)-1)))
    have hd : (kAt F x-(q*(1-x)-1))*(x/(Z F))^Chart.m = kAt F (Z F)-phase x (Z F) := by
      rw [sub_mul,hh];rfl
    rw [abs_sub_comm,←hd,abs_mul,abs_of_nonneg (Real.rpow_nonneg (div_pos hp ht.Zp).le Chart.m)] at he
    linarith only [hm,he]
  exact ⟨by linarith only [(abs_le.mp hu).2,hq,hs],hu⟩

lemma near (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err) : |x-a F| ≤ 20*err := by
  obtain ⟨hk,hd⟩ := start ht hx hs he
  have hq : q ≤ 19 := by linarith only [Peak75.q_bounds.2]
  rcases le_total x (a F) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh := (rate ht hx.1 ht.lower.le h hk).1
    linarith only [hh,(abs_le.mp hd).2,ht.turns.lo,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hlo : 1/10 ≤ a F := by linarith only [ht.small]
    have hi : kAt F (a F) ≤ 20 := (Body.k_upper ht le_rfl).trans (by norm_num)
    have hh := (rate ht hlo hx.2 h hi).1
    linarith only [hh,(abs_le.mp hd).1,ht.turns.lo,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)]


lemma osc (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F)) (hy : y ∈ Icc (1/10:ℝ) (Z F))
    (hx' : kAt F x ≤ 20) (hy' : kAt F y ≤ 20) :
    |kAt F x-kAt F y| ≤ 10^6*|x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm (kAt F x),abs_sub_comm x]
    exact this hy hx hy' hx' (le_of_not_ge h)
  have hv := rate ht hx.1 hy.2 h hx'
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (show 0 ≤ kAt F x-kAt F y by linarith only [hv.1,h])]
  linarith only [hv.2]

lemma transfer (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err)
    (hz : z ∈ Icc x (Z F)) (hy : y ∈ Icc (a F) (Z F)) (hd : |z-y| ≤ 20*err) :
    |phase x z-kAt F y| ≤ 10^8*err := by
  obtain ⟨hk,hv⟩ := start ht hx hs he
  have hp : 0 < x := by linarith only [hx.1]
  have hq : 0 < z := hp.trans_le hz.1
  have hb : |(x/z)^Chart.m| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (div_pos hp hq) _)]
    exact Real.rpow_le_one (div_pos hp hq).le ((div_le_one hq).mpr hz.1) Chart.m_pos.le
  have hu : |phase x z-kAt F z| ≤ 20*err := by
    rw [phase,← kin F hp hq,←sub_mul,abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hv
  have hh := osc ht (x:=z) (y:=y) ⟨hx.1.trans hz.1,hz.2⟩
    ⟨by linarith only [ht.small,hy.1],hy.2⟩ ((Body.k_anti F hp hz.1).trans hk)
    ((Body.k_upper ht hy.1).trans (by norm_num))
  have hn := (abs_nonneg _).trans he
  linarith only [hn,hd,hu,hh,abs_sub_le (phase x z) (kAt F z) (kAt F y)]

end LowPhase

end
end PeakEarly
