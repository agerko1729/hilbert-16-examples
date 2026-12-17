import Quartic77.Upper.Low.Cut

/-! # Uniform errors at the outer contacts -/
namespace Lower77.Low
open Quartic77.Fixed Set Low77.Fine
open Low77 (weight)
open Low77.Fractions (l0 l1)
open Ring77 (cut)
open Ring77.OuterEnd (rest cut_eq)
noncomputable section
set_option autoImplicit false
variable {F x i o l m : ℝ} {j : Bool}

def dK (x : ℝ) := Q x * (-K x)
theorem Hit.dpos (h : Hit F x) : 0 < dK x := mul_pos h.pos (neg_pos.mpr h.neg)
theorem Hit.dpow (h : Hit F x) : Q x^2788*dK x = weight F := by
  rw [dK,←mul_assoc,←pow_succ,h.pow]
theorem Hit.dinv (h : Hit F x) : Q x^2788/weight F = 1/dK x := by
  rw [div_eq_div_iff (Low77.weight_pos F).ne' h.dpos.ne',one_mul,h.dpow]

theorem Site.amount (h : Site j F i o) : 1/(3*10^6) ≤ dK o := by
  have hm := mul_le_mul h.floor h.far.Kbounds.1 (by norm_num) h.out.pos.le
  unfold dK;linarith only [hm]

theorem Site.outerPow (h : Site j F i o) : Q o^2788 ≤ 3*10^6*weight F := by
  rw [←div_le_iff₀ (Low77.weight_pos F),h.out.dinv,div_le_iff₀ h.out.dpos]
  linarith only [h.amount]

theorem Site.edge (h : Site j F i o) : Q o ∈ edgeBand :=
  ⟨h.out.pos.le,by linarith only [h.low]⟩

theorem Site.atom (h : Site j F i o) : |Low.atom o| ≤ if j then 1/10 else 1 := by
  have hu : |Low77.X true o| ≤ 101/100 := by
    have hh := (XF true h.far.fit).range (-101) 101 100 (by cases j <;>decide +kernel)
    push_cast at hh
    rw [abs_le]; constructor <;> linarith only [hh.1,hh.2]
  have hw : |Low77.X false o| ≤ if j then 8/100 else 1 := by
    cases j
    · have hh := (XF false h.far.fit).range (-1) 1 1 (by decide +kernel)
      push_cast at hh
      simp only [Bool.false_eq_true,if_false,abs_le];constructor <;> linarith only [hh.1,hh.2]
    · have hh := (XF false h.far.fit).range (-8) 8 100 (by decide +kernel)
      push_cast at hh
      simp only [if_true,abs_le];constructor <;> linarith only [hh.1,hh.2]
  have hc := (coreF h.far.fit).range (-1) 1 100 (by cases j <;>decide +kernel)
  push_cast at hc
  have he (k : Bool) : |pol k (Q o)| ≤ if k then 2/100 else 8/10 := by
    rw [abs_of_nonneg (low_pol k h.edge).1]
    exact (low_pol k h.edge).2
  have ha := abs_le.mp (product hu (he true))
  have hb := abs_le.mp (product hw (he false))
  rw [atom_eq,abs_le]
  cases j <;> simp only [Bool.false_eq_true,if_true,if_false] at ha hb ⊢ <;>
    constructor <;>linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem Site.res (h : Site j F i o) : |pot o - cut o| ≤ 3*10^6 := by
  rw [h.out.pot,add_sub_cancel_left,abs_div,abs_of_pos (show 0 < Q o*(-K o) from h.out.dpos)]
  change |Low.atom o|/dK o ≤ _
  rw [div_le_iff₀ h.out.dpos]
  have ha := h.atom
  split at ha <;> linarith only [h.amount,ha]

theorem Site.tight (h : Site j F i o) (ht : Real.exp F ≤ 130/10000) : |pot o - cut o| ≤ 1000 := by
  rw [h.out.pot,add_sub_cancel_left,abs_div,abs_of_pos (show 0 < Q o*(-K o) from h.out.dpos),
    div_le_iff₀ (mul_pos h.out.pos (neg_pos.mpr h.out.neg))]
  cases j
  · have hh := ((KF h.far.fit).neg.range 1 5 1 (by decide +kernel)).1
    push_cast at hh
    have hm := mul_le_mul h.floor hh (by norm_num) h.out.pos.le
    have ha : |Low.atom o| ≤ 1 := h.atom
    linarith only [ha,hm]
  · have hm := mul_le_mul h.floor (h.outerK ht) (by norm_num) h.out.pos.le
    have ha : |Low.atom o| ≤ 1/10 := h.atom
    linarith only [ha,hm]

theorem Hit.rational (h : Hit F x) (hx : 389/100000 ≤ Q x) : |(l0*x+l1)/Q x| ≤ 300000 := by
  rw [abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos]
  linarith only [hx,abs_add_le (l0*x) l1,product l_bounds.1 h.width,l_bounds.2]

theorem Site.rightCut (h : Site true F i o) : |cut i| ≤ 10^7 := by
  have hx : 389/100000 ≤ Q i := by linarith only [h.high]
  rw [cut_eq]
  linarith only [abs_add_le ((l0*i+l1)/Q i) (rest i),h.inn.rational hx,
    rest_bound h.inn hx h.plus_logs.1 h.plus_logs.2]

theorem Site.outerCut (h : Site j F i o) : |pot o| ≤ 10^7 := by
  have hv := abs_le.mp h.res
  have hu := abs_le.mp (rest_bound h.out h.floor h.far.logs.1 h.far.logs.2)
  have ht := abs_le.mp (h.out.rational h.floor)
  rw [cut_eq] at hv
  rw [abs_le];constructor <;> linarith only [hv.1,hv.2,hu.1,hu.2,ht.1,ht.2]

theorem Site.outerLead (h : Site j F i o) (ht : Real.exp F ≤ 130/10000) :
    |pot o - l1/Q o| ≤ 2600 := by
  have hv := abs_le.mp (h.tight ht)
  have hu := abs_le.mp (rest_bound h.out h.floor h.far.logs.1 h.far.logs.2)
  have hw : |l0*o/Q o| ≤ 260 := by
    rw [abs_div,abs_of_pos h.out.pos,div_le_iff₀ h.out.pos]
    linarith only [product l_bounds.1 h.out.width,h.floor]
  rw [cut_eq,add_div] at hv
  rw [abs_le];constructor <;> linarith only [hv.1,hv.2,hu.1,hu.2,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem outer_diff (h : Site false F i l) (g : Site true F m o) (ht : Real.exp F ≤ 130/10000) :
    |pot o-pot l| ≤ 6000 := by
  have he : |Real.exp F/Q o - Real.exp F/Q l| ≤ 25/10000 := by
    rw [abs_le];constructor <;>linarith only [h.rat_lower ht,h.span.2,g.rat_lower ht,g.span.2]
  have ha := product l_bounds.2 he
  rw [show l1*(Real.exp F/Q o-Real.exp F/Q l)=Real.exp F*(l1/Q o-l1/Q l) by ring,
    abs_mul,abs_of_pos (Real.exp_pos F)] at ha
  have hp := mul_le_mul_of_nonneg_right h.band.positive (abs_nonneg (l1/Q o-l1/Q l))
  have hb : |l1/Q o-l1/Q l| ≤ 800 := by linarith only [ha,hp]
  have hv := abs_le.mp (h.outerLead ht)
  have hw := abs_le.mp (g.outerLead ht)
  rw [abs_le];constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end
end Lower77.Low
