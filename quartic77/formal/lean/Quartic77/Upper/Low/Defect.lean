import Quartic77.Upper.Low.Radicals

/-! # Bounds for the second axis across the saddle, including negative radicands -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (H B C)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
open Peak77.Nominal (kAt_pos)
noncomputable section
set_option autoImplicit false
variable {F z s : ℝ}

def under (s : ℝ) := 2*B false 0 - B false s

theorem rad_under (s : ℝ) : rad0 false (under s) = -s^2 := by
  rw [rad_zero,under,←radB false s,rad_zero]
  ring

theorem clamp (hs : 0 ≤ s) (h : rad0 false z = s^2 ∨ rad0 false z = -s^2) :
    (wAbs F z-radic false z)*s ≤ kAt F z/delta := by
  let k := kAt F z/delta
  have hk := div_pos (kAt_pos F z) delta_pos
  rcases h with h|h
  · have hh : radic false z=s := by rw [radic,h,Real.sqrt_sq hs]
    have hm := W_le F z
    rw [hh] at hm ⊢
    have he : (wAbs F z)^2 = s^2 + k := by
      rw [W_rad,h,Real.sq_sqrt (by linarith only [sq_nonneg s,hk])]
    change _ ≤ k
    linarith only [he,mul_nonneg (sub_nonneg.mpr hm) (hs.trans hm)]
  · have hh : radic false z=0 := by rw [radic,h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
    rw [hh,sub_zero,W_rad,h]
    change Real.sqrt (-s^2+k)*s ≤ k
    rcases le_total 0 (-s^2+k) with hp|hp
    · nlinarith only [Real.sq_sqrt hp,sq_nonneg (Real.sqrt (-s^2+k)-s),sq_nonneg s,
        sq_nonneg (Real.sqrt (-s^2+k))]
    · rw [Real.sqrt_eq_zero_of_nonpos hp,zero_mul]
      exact hk.le

theorem Wrate (hp : 0 < z) :
    W F z*rate false s =
      2*((wAbs F z-radic false z)*s*delta/kAt F z)*density false z := by
  rw [W_eq hp];unfold rate density;ring

theorem density_pos (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ density false z :=
  div_nonneg (HW hz).1 (mul_nonneg (Low77.C_pos false).le (sq_nonneg _))

theorem Wlarge (hs : 0 ≤ s) (hz : 389/100000 ≤ z) (hu : z ≤ 1)
    (h : rad0 false z = s^2 ∨ rad0 false z = -s^2) :
    W F z*rate false s ≤ 3*10^9 := by
  have hp : 0 < z := by linarith only [hz]
  have hr := clamp (F:=F) hs h
  have hd := density_pos ⟨hp.le,hu⟩
  have he := (div_le_one (kAt_pos F z)).mpr ((le_div_iff₀ delta_pos).mp hr)
  rw [Wrate hp]
  have hm : density false z ≤ 15*10^8 := by
    have hw := mul_le_mul pq.1 (pow_le_pow_left₀ (show (0:ℝ) ≤ 389/100000 by norm_num) hz 2)
      (by norm_num) (by linarith only [pq.1])
    change H false z/(p*z^2) ≤ _
    rw [div_le_iff₀ (mul_pos (by linarith only [pq.1]) (sq_pos_of_pos hp))]
    linarith only [hw,(HW ⟨hp.le,hu⟩).2]
  linarith only [hm,mul_le_mul_of_nonneg_right he hd]

theorem density_max (hz : 13/1000 ≤ z) (_hu : z ≤ 1) : density false z ≤ 9*10^6 := by
  have hp : 0 < z := by linarith only [hz]
  obtain ⟨a,b,c⟩ := coeffs false
  change H false z/(p*z^2) ≤ _
  rw [div_le_iff₀ (mul_pos (by linarith only [pq.1]) (sq_pos_of_pos hp)),Low77.H_eq,Chart.m_eq]
  have hm := mul_le_mul_of_nonneg_right hz hp.le
  linarith only [a.2,mul_le_mul_of_nonneg_right b.2 hp.le,
    mul_le_mul_of_nonneg_right c.2 (sq_nonneg z),
    mul_le_mul_of_nonneg_right pq.1 (sq_nonneg z),hm,hz]

theorem Wsharp (hs : 1/100000 ≤ s) (hp : 0 < z) (hu : z ≤ 1)
    (h : rad0 false z = s^2) (hk : kAt F z ≤ 1/10^17) :
    (999/1000)*density false z ≤ W F z*rate false s := by
  have hd := density_pos ⟨hp.le,hu⟩
  have hpos : 0 < s := by linarith only [hs]
  have hv : radic false z = s := by rw [radic,h,Real.sqrt_sq hpos.le]
  let w := wAbs F z
  have hn := (W_le F z)
  rw [hv] at hn
  have hw : w^2 = s^2+kAt F z/delta := by
    unfold w;rw [W_rad,h,Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (kAt_pos _ _).le delta_pos.le))]
  have hk' : kAt F z/delta ≤ 1/10^17 :=
    (div_le_self (kAt_pos F z).le (by linarith only [gap.1])).trans hk
  have hb : w ≤ (1001/1000)*s := by nlinarith only [hw,hk',hs]
  have ha : (999/1000)*(w+s) ≤ 2*s := by linarith only [hb,hpos]
  have hm : (999/1000)*kAt F z/delta ≤ 2*(w-s)*s := by
    have ht := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hn)
    change (999/1000)*(w+s)*(w-s) ≤ 2*s*(w-s) at ht
    rw [mul_div_assoc]
    linarith only [hw,ht]
  have hf : 999/1000 ≤ 2*((w-s)*s*delta/kAt F z) := by
    rw [←mul_div_assoc,le_div_iff₀ (kAt_pos F z)]
    linarith only [(div_le_iff₀ delta_pos).mp hm]
  rw [Wrate hp,hv]
  exact mul_le_mul_of_nonneg_right hf hd

end
end Lower77.Low
