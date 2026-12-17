import Quartic75.Exterior.PELowPhase
import Quartic75.Exterior.PEPanelData
import Quartic75.Flow.LMPair

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace LowPhase
open Cap75 (PairBound)
open Verify
variable {F s z y d j v f h h' : ℝ}

private lemma hpair (hz : PairBound (1/10^80) 1 z y) :
    PairBound (1/10^80) (10^6) (H₂ z) (H₂ y) := by
  open LateChord.ArcSize in
  have he : (0:ℝ) ≤ 1/10^80 := by positivity
  have ha := PairBound.equal he (prod m1 a3_size)
  have hb := PairBound.equal he (prod m_size a4_size)
  have hc := PairBound.equal he (prod m2 a5_size)
  unfold H₂ Dyadic.ChordForm.H
  rw [pow_two z,pow_two y]
  exact ((ha.add (hb.mul hz)).add (hc.mul (hz.mul hz))).mono he (by norm_num)

/-- The moment includes a factor of the parameter. This controls the square
root error linearly, even at the turning point where the radical vanishes. -/
lemma weighted (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) (hy : y=lowZ F s)
    (hz : |z-y| ≤ 1/10^90) (hj : |j-kAt F y| ≤ 1/10^90)
    (hp : Turn s z h j v f) :
    PairBound (1/10^80) 4 (s^2*v) (s*uAbs F y) := by
  have hm : y ∈ Icc (a F) (Z F) := hy.symm ▸ Body.low_mem ht hs
  have hpos := ht.turns.pos.trans_le hm.1
  have hu := (Body.u_le_e F y).trans (Body.ue_upper hpos.le)
  have hl : 3/10*s ≤ uAbs F y := hy.symm ▸ ht.low_u hs
  have ho : 0 ≤ uAbs F y := Real.sqrt_nonneg _
  have hv : 0 ≤ s*v := mul_nonneg hs.1 hp.vp
  have hq : |q*(z-y)| ≤ 13*(1/10^90:ℝ) := LateChord.ArcSize.prod
    (by rw [abs_of_pos Peak75.Coords.q_pos]; linarith only [Peak75.q_bounds.2]) hz
  have hsqr : delta*(uAbs F y)^2 = q*(1-y)-1-kAt F y := by
    have hn := ht.u_nonneg ⟨hm.1,hm.2.trans (ht.ZY.trans ht.upper).le⟩
    rw [uAbs,Real.sq_sqrt (div_nonneg hn Dyadic.ChordForm.delta_pos.le),
      mul_div_cancel₀ _ Dyadic.ChordForm.delta_pos.ne']
  have hr : |delta*(s*v+uAbs F y)*(s*v-uAbs F y)| ≤ 1/10^85 := by
    have hh := abs_le.mp hp.u
    unfold tol at hh
    rw [abs_le]
    constructor <;> linarith only [hsqr,hh.1,hh.2,(abs_le.mp hq).1,(abs_le.mp hq).2,
      (abs_le.mp hj).1,(abs_le.mp hj).2]
  have hd : s ≤ delta*(s*v+uAbs F y) := by
    have hh := mul_le_mul_of_nonneg_right PKChord.delta_range.1.le (add_nonneg hv ho)
    linarith only [hh,hv,hl,hs.1]
  have he : |s^2*v-s*uAbs F y| ≤ 1/10^85 := by
    rw [show s^2*v-s*uAbs F y = s*(s*v-uAbs F y) by ring,abs_mul,abs_of_nonneg hs.1]
    rw [abs_mul,abs_of_nonneg (hs.1.trans hd)] at hr
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hr
  have hb : |s*uAbs F y| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 ho)]
    exact (mul_le_of_le_one_left ho hs.2).trans hu
  exact ⟨by linarith only [he,hb,abs_sub_abs_le_abs_sub (s^2*v) (s*uAbs F y)],
    hb.trans (by norm_num),he.trans (by norm_num)⟩

lemma point (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) (hy : y=lowZ F s)
    (hz : |z-y| ≤ 1/10^90) (hj : |j-kAt F y| ≤ 1/10^90)
    (hh : PairBound (1/10^80) 1 h (d*(Z F-a F))) (hp : Turn s z h j v f) :
    |f-d*Dlo F s| ≤ 1/10^54 := by
  have hm : y ∈ Icc (a F) (Z F) := hy.symm ▸ Body.low_mem ht hs
  have hpos := ht.turns.pos.trans_le hm.1
  have hlo := Body.k_lower ht hpos hm.2
  have hhi := Body.k_upper ht hm.1
  have hzp : PairBound (1/10^80) 1 z y := by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,hz.trans (by norm_num)⟩
    · linarith only [hpos,(abs_le.mp hz).1]
    · linarith only [hm.2,ht.zl,(abs_le.mp hz).2]
    · rw [abs_of_pos hpos]; linarith only [hm.2,ht.zl]
  have hjp : PairBound (1/10^80) 20 j (kAt F y) := by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,hj.trans (by norm_num)⟩
    · linarith only [hlo,(abs_le.mp hj).1]
    · linarith only [hhi,(abs_le.mp hj).2]
    · rw [abs_of_pos (Peak75.Nominal.kAt_pos ..)]; linarith only [hhi]
  have he : (0:ℝ) ≤ 1/10^80 := by positivity
  have h1 := ((((hzp.mul hzp).mul hjp).mul (PairBound.equal he hp.bound)).close)
  have h2 := ((hh.mul (weighted ht hs hy hz hj hp)).mul (hpair hzp)).close
  have h3 := abs_le.mp hp.val
  unfold tol at h3
  have hl : 1/100 ≤ y^2*kAt F y := by
    nlinarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg y),ht.small,hm.1]
  have heq : (y^2*kAt F y)*(d*Dlo F s) = 4*(d*(Z F-a F))*(s*uAbs F y)*H₂ y := by
    rw [Dlo,←hy,uD]
    field_simp [hpos.ne',(Peak75.Nominal.kAt_pos F y).ne']
  have he' : |(y^2*kAt F y)*(f-d*Dlo F s)| ≤ 1/10^60 := by
    rw [mul_sub,heq,abs_le]
    constructor <;> linarith only [h3.1,h3.2,(abs_le.mp h1).1,(abs_le.mp h1).2,
      (abs_le.mp h2).1,(abs_le.mp h2).2]
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hl)] at he'
  linarith only [he',mul_le_mul_of_nonneg_right hl (abs_nonneg (f-d*Dlo F s))]

end LowPhase

end
end PeakEarly
