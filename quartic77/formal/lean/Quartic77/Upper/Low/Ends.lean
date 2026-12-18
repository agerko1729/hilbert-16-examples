import Quartic77.Upper.Low.Sites
import Quartic77.Exterior.RingOuterEnd

/-! # Quantitative bounds on the outer contacts -/
namespace Lower77.Low
open Quartic77.Fixed Set Low77.Fine
noncomputable section
set_option autoImplicit false
variable {F i o : ℝ} {j : Bool}
local notation "t" => Real.exp F

theorem remote.Kbounds (h : remote j o) : 1/10000 ≤ -K o ∧ -K o ≤ 5 := by
  have hk := ((KF h.fit).neg.range 1 50000 10000 (by cases j <;> decide +kernel))
  push_cast at hk
  constructor <;>linarith only [hk.1,hk.2]

theorem Hit.rat (h : Hit F o) : (t/Q o)^2789 = -K o := by rw [←ratio F h.pos,h.k]

theorem Site.span (h : Site j F i o) : 996/1000 ≤ t/Q o ∧ t/Q o ≤ 1001/1000 := by
  have hk := h.far.Kbounds
  have hl : (996/1000:ℝ)^2789 < 1/10000 := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show (996:ℤ)^2789*10000 < 1000^2789 by decide +kernel)
  have hu : (5:ℝ) < (1001/1000)^2789 := by
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 5*(1000:ℤ)^2789 < 1001^2789 by decide +kernel)
  have hv : 0 < t / Q o := div_pos (Real.exp_pos _) h.out.pos
  constructor
  · by_contra! hn
    have hh := pow_le_pow_left₀ hv.le hn.le 2789
    rw [h.out.rat] at hh
    exact hl.not_ge (hk.1.trans hh)
  · by_contra! hn
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 1001/1000 by norm_num) hn.le 2789
    rw [h.out.rat] at hh
    exact hu.not_ge (hh.trans hk.2)

theorem Site.floor (h : Site j F i o) : 389/100000 ≤ Q o := by
  linarith only [h.band.positive,(div_le_iff₀ h.out.pos).mp h.span.2]

def littleI (j : Bool) := if j then intI 951 960 1000 else intI (-960) (-951) 1000

theorem Site.smaller (h : Site j F i o) (he : t ≤ 130/10000) : Fit (littleI j) o := by
  have hb : Q o ≤ 14/1000 := by linarith only [(le_div_iff₀ h.out.pos).mp h.span.1,he]
  have hp := (QF (numF 0)).range 91960 92100 (10^5) (by decide +kernel)
  push_cast at hp
  rw [Low77.Fractions.Qpoly] at hp hb
  have hm := h.far
  cases j <;> simp only [remote,littleI,Bool.false_eq_true,if_false,if_true] at hm ⊢ <;>
    apply intF _ _ _ (by norm_num) <;>push_cast <;>
      constructor <;>nlinarith only [hp.1,hb,hm.1,hm.2]

theorem Site.outerK (h : Site j F i o) (he : t ≤ 130/10000) : 4/100 ≤ -K o := by
  have ha := ((KF (h.smaller he)).neg.range 4 500 100 (by cases j <;>decide +kernel)).1
  push_cast at ha
  exact ha

theorem Site.rat_lower (h : Site j F i o) (he : t ≤ 130/10000) : 9985/10000 ≤ t/Q o := by
  have hk := h.outerK he
  have hl : (9985/10000:ℝ)^2789 < 4/100 := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (9985:ℤ)^2789*100 < 4*10000^2789 by decide +kernel)
  by_contra! hn
  have hh := pow_le_pow_left₀ (div_pos (Real.exp_pos _) h.out.pos).le hn.le 2789
  rw [h.out.rat] at hh
  exact hl.not_ge (hk.trans hh)

theorem Site.outerQ (h : Site j F i o) (he : t ≤ 130/10000) : Q o ≤ 1303/100000 := by
  linarith only [(le_div_iff₀ h.out.pos).mp (h.rat_lower he),he]

end
end Lower77.Low
