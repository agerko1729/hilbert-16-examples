import Quartic77.Upper.Low.Motion

/-! # Lifting a short Q interval to an off-cut quadrant -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
open Cap77.Geom (prod)
noncomputable section
set_option autoImplicit false
namespace Narrow
variable {F a b x y z w : ℝ} {j : Bool}

theorem k_close (h : Spot F x y) (g : Spot F z w)
    (hy : clip ≤ |L y|) (hw : clip ≤ |L w|) (hq : |Q x y-Q z w| ≤ 1/10^96) :
    |K x y-K z w| ≤ 1/10^68 := by
  have ht := log_close (n:=76) h.area.lowerQ g.area.lowerQ
    (by rw [dec_inv];exact hq)
  rw [dec_inv] at ht
  have ha := abs_le.mp (h.reg (tiny.trans hy))
  have hb := abs_le.mp (g.reg (tiny.trans hw))
  simp only [f,Chart.m_eq] at ha hb
  have hf : |Real.log (-K x y)-Real.log (-K z w)| ≤ 1/10^70 := by
    rw [Real.log_neg_eq_log,Real.log_neg_eq_log,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,db',(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hh : |-K x y| ≤ 60 := by rw [abs_neg]; exact h.disk.rot.Kb
  have hg : |-K z w| ≤ 60 := by rw [abs_neg]; exact g.disk.rot.Kb
  have ku := neg_pos.mpr h.negative
  have kv := neg_pos.mpr g.negative
  rw [abs_le]
  constructor <;> linarith only [log_line ku kv,log_line kv ku,
    (abs_le.mp (prod hh hf)).2,(abs_le.mp (prod hg hf)).1]

theorem axis_sq (j : Bool) (hq : |Q x y-Q z w| ≤ 1/10^96)
    (hk : |K x y-K z w| ≤ 1/10^68) :
    |(transverse j x y)^2-(transverse j z w)^2| ≤ 1/10^66 := by
  have hd : 1 ≤ |gap j| := by
    cases j
    · have he : gap false = -gap true := by
        simp only [gap,Bool.not_true,Bool.not_false];ring
      rw [he,abs_neg];exact gp.1.trans (le_abs_self _)
    · exact gp.1.trans (le_abs_self _)
  have hp : |(par j:ℝ)| ≤ 11 := by
    rw [abs_le];constructor <;> linarith only [(par_b j).1,(par_b j).2]
  let t := (transverse j x y)^2-(transverse j z w)^2
  have he : gap j*t = K x y-K z w - (par j:ℝ)*(Q x y-Q z w) := by
    unfold t;linarith only [decomp j x y,decomp j z w]
  have hv := Cap77.Geom.minus hk (prod hp hq)
  rw [←he,abs_mul] at hv
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans (hv.trans (by norm_num))

theorem signed_close (hab : 0 ≤ a*b) (hs : |a^2-b^2| ≤ 1/10^66) : |a-b| ≤ 1/10^32 := by
  have hw : |a-b| ≤ |a+b| := by
    rw [←sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    linarith only [hab]
  have ht := mul_le_mul_of_nonneg_left hw (abs_nonneg (a-b))
  rw [←pow_two,←abs_mul,show (a-b)*(a+b)=a^2-b^2 by ring] at ht
  nlinarith only [ht,hs]

theorem lift (h : Spot F x y) (g : Spot F z w)
    (hy : clip ≤ |L y|) (hw : clip ≤ |L w|) (hq : |Q x y-Q z w| ≤ 1/10^96)
    (hu : 0 ≤ U x y*U z w) (hv : 0 ≤ W x y*W z w) :
    |x-z| ≤ 1/10^30 ∧ |y-w| ≤ 1/10^30 := by
  have hk := k_close h g hy hw hq
  have ha := signed_close hu (axis_sq true hq hk)
  have hb := signed_close hv (axis_sq false hq hk)
  obtain ⟨ax,ay⟩ := coords x y
  obtain ⟨bx,by'⟩ := coords z w
  have hx := abs_le.mp (Cap77.Geom.plus (prod ca ha) (prod ea hb))
  have hh := abs_le.mp (Cap77.Geom.minus (prod ca hb) (prod ea ha))
  constructor
  · rw [abs_le];constructor <;> linarith only [ax,bx,hx.1,hx.2]
  · rw [abs_le];constructor <;> linarith only [ay,by',hh.1,hh.2]

end Narrow
end
end Quartic77.Upper.Detect
