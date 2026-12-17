import Quartic77.Upper.Low.Radicals

/-! # Linear envelopes for both radicals along the right cut -/
namespace Lower77.Low
open Quartic77.Fixed Set Low77.Fine
open Low77 (X weight)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F x z i o : ℝ}

def top (i z : ℝ) := X true i + 1/10^8 + 2*(Q i-z)
def bot (i z : ℝ) := X false i - 1/10^8 - 2*(Q i-z)

private theorem spread {u v k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hs : k ≤ u+v)
    (hd : u^2-v^2 ≤ 2*k*t) : u-v ≤ 2*t := by
  by_contra! hn
  have a := mul_lt_mul_of_pos_right hn hk
  have b := mul_le_mul_of_nonneg_left hs (show 0 ≤ u-v by linarith only [hn,ht])
  linarith only [a,b,hd]

theorem top_rad (h : nearby true i) (hz : z ≤ Q i) : radic true z ≤ top i z := by
  have hp := sub_nonneg.mpr hz
  have hb : 95/100 ≤ radic true (Q i) := by
    have hx := (XF true h.fit).range 96 100 100 (by decide +kernel)
    push_cast at hx
    have he := (abs_le.mp (h.error true)).1
    simp only [sg,if_true,one_mul] at he
    linarith only [hx.1,he]
  have hv : radic true (Q i)^2 = rad0 true (Q i) := by
    exact Real.sq_sqrt (Real.sqrt_pos.mp (by linarith only [hb] : 0 < radic true (Q i))).le
  have hw : rad0 true z-rad0 true (Q i) = q/delta*(Q i-z) := by
    simp only [rad0,if_true];ring
  have hu : radic true z^2 = rad0 true z := by
    apply Real.sq_sqrt
    have he := mul_nonneg (div_nonneg Peak77.Coords.q_pos.le delta_pos.le) hp
    change 0 ≤ q/delta*(Q i-z) at he
    linarith only [he,hv,hw,sq_nonneg (radic true (Q i))]
  have he : q/delta ≤ 2*(95/100) := (div_le_iff₀ delta_pos).mpr (by linarith only [pq.2.2.2,gap.1])
  have hg := spread (u:=radic true z) (v:=radic true (Q i)) (k:=95/100) (by norm_num) hp
    (by linarith only [hb,show 0 ≤ radic true z from Real.sqrt_nonneg _])
    (by rw [hu,hv,hw];exact mul_le_mul_of_nonneg_right he hp)
  have hf := (abs_le.mp (h.error true)).2
  simp only [sg,if_true,one_mul] at hf
  unfold top;linarith only [hf,hg]

theorem bot_rad (h : nearby true i) (hz : z ≤ Q i) : bot i z ≤ radic false z := by
  have hp := sub_nonneg.mpr hz
  have hb : 62/1000 ≤ radic false (Q i) := h.span.1
  have hv : radic false (Q i)^2 = rad0 false (Q i) :=
    Real.sq_sqrt (Real.sqrt_pos.mp (by linarith only [hb] : 0 < radic false (Q i))).le
  have hw : rad0 false (Q i)-rad0 false z = p/delta*(Q i-z) := by
    simp only [rad0,Bool.false_eq_true,if_false];ring
  have hu : rad0 false z ≤ radic false z^2 := by
    rcases le_total (rad0 false z) 0 with hn|hn
    · exact hn.trans (sq_nonneg _)
    · exact (Real.sq_sqrt hn).ge
  have he : p/delta ≤ 2*(62/1000) := (div_le_iff₀ delta_pos).mpr (by linarith only [pq.2.1,gap.1])
  have hg := spread (u:=radic false (Q i)) (v:=radic false z) (k:=62/1000) (by norm_num) hp
    (by linarith only [hb,show 0 ≤ radic false z from Real.sqrt_nonneg _])
    (by linarith only [hu,hv,hw,mul_le_mul_of_nonneg_right he hp])
  have hf := (abs_le.mp (h.error false)).1
  simp only [sg,if_true,one_mul] at hf
  unfold bot;linarith only [hf,hg]

theorem Site.under (h : Site true F i o) (hz : z ∈ Icc (Q o) (Q i)) :
    weight F*endflux F z ≤ top i z * flux true z - bot i z * flux false z := by
  have hp := h.out.pos.trans_le hz.1
  have hm : z ∈ edgeBand := ⟨hp.le,hz.2.trans h.near.right⟩
  rw [endflux,mul_sub,u_eq hp,w_eq hp]
  exact sub_le_sub
    (mul_le_mul_of_nonneg_right ((U_le _ _).trans (top_rad h.near hz.2)) (low_flux true hm))
    (mul_le_mul_of_nonneg_right ((bot_rad h.near hz.2).trans (W_le _ _)) (low_flux false hm))

theorem nearby.core (h : nearby true i) : 5/100000 ≤ Low77.core i ∧ Low77.core i ≤ 1 := by
  have hc := (coreF h.fit).range 5 100000 100000 (by decide +kernel)
  push_cast at hc
  constructor <;>linarith only [hc.1,hc.2]

end
end Lower77.Low
