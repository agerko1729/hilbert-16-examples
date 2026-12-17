import Quartic77.Upper.Low.Envelope
import Quartic77.Upper.Low.Tails

/-! # A one-sided primitive bounding the right minor -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (X P weight)
open Peak77.Nominal (minor flux_cont)
noncomputable section
set_option autoImplicit false
variable {F z i o : ℝ}

def barrier (i z : ℝ) := top i z*P true z - bot i z*P false z + 2*z^2789/2789
def barD (i z : ℝ) := top i z*flux true z - bot i z*flux false z +
  2*z^2788*(1-pol true z-pol false z)

theorem barrier_has (i : ℝ) (hp : 0 < z) : HasDerivAt (barrier i) (barD i z) z := by
  have he := ((hasDerivAt_const z (Q i)).sub (hasDerivAt_id' z)).const_mul 2
  have hi := (hasDerivAt_const z (X true i+1/10^8)).add he
  have hl := (hasDerivAt_const z (X false i-1/10^8)).sub he
  apply (((hi.mul (P_has true hp)).sub (hl.mul (P_has false hp))).add
    ((((hasDerivAt_id' z).pow 2789).const_mul 2).div_const 2789)).congr_deriv
  simp only [P_eq,barD,top,bot,Pi.add_apply,Pi.sub_apply,Nat.cast_ofNat,show 2789-1=2788 from rfl]
  ring

theorem barD_c (i : ℝ) : Continuous (barD i) := by
  have hh := flux_c false
  have hg := flux_c true
  unfold barD top bot pol
  fun_prop

theorem Site.below (h : Site true F i o) :
    weight F*(∫ z in Q o..Q i,endflux F z) ≤ barrier i (Q i)-barrier i (Q o) := by
  have hv := (barD_c i).intervalIntegrable (μ:=volume) (Q o) (Q i)
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => barrier_has i ((lt_min h.out.pos h.inn.pos).trans_le hz.1)) hv]
  apply intervalIntegral.integral_mono_on h.order
    ((integrable (fun _ hz => flux_cont F hz) h.out.pos h.inn.pos).const_mul _) hv
  intro z hz
  have he : z ∈ edgeBand := ⟨h.out.pos.le.trans hz.1,hz.2.trans h.near.right⟩
  have hu : pol true z ≤ 2/100 := (low_pol true he).2
  have hw : pol false z ≤ 8/10 := (low_pol false he).2
  unfold barD
  exact (h.under hz).trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg he.1 _)) (by linarith only [hw,hu])))

theorem nearby.innerBar (h : nearby true i) :
    boundary i + barrier i (Q i) ≤ -(1/10^5)*Q i^2788 := by
  have hz : Q i ∈ edgeBand := ⟨by linarith only [h.Qrange.1],h.right⟩
  have hh : pol true (Q i) ≤ 2/100 := (low_pol true hz).2
  have hg : pol false (Q i) ≤ 8/10 := (low_pol false hz).2
  have hb : -Low77.core i + (pol true (Q i)+pol false (Q i))/10^8 + 2*Q i/2789 ≤ -(1/10^5) := by
    linarith only [h.core.1,h.right,hh,hg]
  rw [boundary,atom_eq,barrier,P_eq,P_eq,top,bot,show Q i^2789=Q i^2788*Q i by rw [←pow_succ]]
  linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hz.1 2788)]

theorem Site.outerBar (h : Site true F i o) : -(3*10^6)*weight F ≤ barrier i (Q o) := by
  have hv : 0 ≤ top i (Q o) := (Real.sqrt_nonneg _).trans (top_rad h.near h.order)
  have hu : bot i (Q o) ≤ 1 := by
    have he := (h.near.coord false).2
    simp only [sg,if_true,one_mul] at he
    unfold bot; linarith only [he,h.order]
  unfold barrier
  linarith only [h.outerPow,mul_nonneg hv (P_low true h.edge).1,(P_low false h.edge).2,
    mul_le_mul_of_nonneg_right hu (P_low false h.edge).1,pow_nonneg h.out.pos.le 2789]

theorem Site.wall_eq (h : Site true F i o) :
    weight F * minor F i o = (Ring77.cut i-pot o)*weight F + boundary i +
      weight F*(∫ z in Q o..Q i,endflux F z) := by
  rw [minor,min_eq_right h.order,max_eq_left h.order,h.inn.wal]
  field_simp [(Low77.weight_pos F).ne']
  ring

theorem Site.innerPow (h : Site true F i o) : 10^20*weight F ≤ Q i^2788 := by
  have hk := h.inn.inner h.band h.high
  have hd : dK i ≤ 1/10^20 := by
    unfold dK
    linarith only [mul_le_mul h.near.right hk (neg_pos.mpr h.inn.neg).le (by norm_num)]
  rw [←h.inn.dpow]
  linarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg h.inn.pos.le 2788)]

theorem Site.cut_gap (h : Site true F i o) : |Ring77.cut i-pot o| ≤ 2*10^7 :=
  (abs_sub _ _).trans (by linarith only [h.rightCut,h.outerCut])

theorem Site.right_neg (h : Site true F i o) : minor F i o ≤ -(10^12) := by
  have hp := Low77.weight_pos F
  apply le_of_mul_le_mul_left _ hp
  rw [h.wall_eq]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h.cut_gap).2 hp.le,hp,
    h.below,h.near.innerBar,h.outerBar,h.innerPow]

end
end Lower77.Low
