import Quartic77.Upper.Full.FocusOrder
import Quartic77.Upper.Full.FocusCurl

/-! Strict sign of the cofactor throughout the innermost square. -/
namespace Whole77.Focus
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem cube_eq : tau^3=scale 2040 := by
  rw [show tau^3=tau*tau*tau by ring,tau,scale_prod,scale_prod]
theorem fourth_eq : tau^4=scale 2720 := by
  rw [show tau^4=tau^3*tau by ring,cube_eq,tau,scale_prod]
theorem factor_small : 2*core < tau := by
  have h : 100*core ≤ tau := (separated_scale 689).trans (scale_anti (by decide))
  linarith only [h,core_pos]

theorem Jet.Good.offset {x : Jet} {n : ℕ} (hx : Jet.Good n x) (hn : n ≤ 100) :
    |x.eval-x.a| ≤ 1/1000 := by
  have hg := hx.mono hn
  have hm (j : ℕ) (hj : 1 ≤ j) (a : ℝ) (ha : |a| ≤ G^100) : |a*tau^j| ≤ 1/10^20 := by
    rw [abs_mul,abs_of_pos (pow_pos tp _)]
    have hh : tau^j ≤ tau := by simpa only [pow_one] using pow_le_pow_of_le_one tp.le tl hj
    exact ((mul_le_mul ha hh (pow_pos tp _).le (pow_pos G_pos _).le).trans
      (shrink (n:=1) (by decide))).trans (scale_tiny (by decide))
  have hb := abs_le.mp (hm 1 (by decide) x.b hg.b)
  have hc := abs_le.mp (hm 2 (by decide) x.c hg.c)
  have hd := abs_le.mp (hm 3 (by decide) x.d hg.d)
  have he := abs_le.mp (hm 4 (by decide) x.e hg.e)
  rw [pow_one] at hb
  rw [Jet.eval,abs_le]
  constructor <;> linarith only [hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,he.1,he.2]

theorem tiny_rem {j : Jet} (hr : Jet.Good 59 j) : |j.e*tau^4| ≤ eps*(1/10^20) := by
  rw [abs_mul,abs_of_pos (pow_pos tp _),fourth_eq]
  calc
    _ ≤ G^59*scale 2720 := mul_le_mul_of_nonneg_right hr.e (scale_pos _).le
    _ ≤ scale 2501 := shrink (by decide)
    _ = eps*scale 1 := by rw [eps_eq];exact (scale_prod 2500 1).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_tiny (by decide)) eps_pos.le

def span := Set.Icc (-tau) tau
structure Signed (u w : ℝ) : Prop where
  wall : 0 < Fn.ll eps u w
  regular : 0 < Fn.D eps u w
  speed : Fn.speed eps u w < 0
  curl : Fn.C eps u w < 0

theorem signed {u w : ℝ} (hu : u∈span) (hw : w∈span) : Signed u w := by
  let E := eps/tau^3
  let U := u/tau
  let W := w/tau
  have vE : E*tau^3=eps := div_mul_cancel₀ _ (pow_pos tp _).ne'
  have vU : U*tau=u := div_mul_cancel₀ _ tp.ne'
  have vW : W*tau=w := div_mul_cancel₀ _ tp.ne'
  have h : J.Size E U W := by
    refine ⟨?_,?_,?_⟩
    · rw [show E=eps/tau^3 from rfl,abs_of_pos (div_pos eps_pos (pow_pos tp _)),div_le_one (pow_pos tp _),cube_eq,eps_eq]
      exact scale_anti (by decide : 2040 ≤ 2500)
    · rw [show U=u/tau from rfl,abs_div,abs_of_pos tp,div_le_one tp];exact abs_le.mpr hu
    · rw [show W=w/tau from rfl,abs_div,abs_of_pos tp,div_le_one tp];exact abs_le.mpr hw
  have hl := (abs_le.mp (h.goodll.offset (by decide))).1
  have hd := (abs_le.mp (h.goodD.offset (by decide))).1
  have hv := (abs_le.mp (h.goodspeed.offset (by decide))).2
  have hc := J.C_law E U W
  rw [J.evalll,J.ll_start,vE,vU,vW] at hl
  rw [J.evalD,J.D_start,vE,vU,vW] at hd
  rw [J.evalspeed,J.speed_start,vE,vU,vW] at hv
  rw [J.evalC,vE,vU,vW] at hc
  have hf : (H.foc:ℝ) < -(1/10^10) := by
    have ht : (H.foc:ℝ) < ((-(1/10^10):ℚ):ℝ) := Rat.cast_lt.mpr H.focal
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using ht
  have hu' : (1:ℝ) ≤ H.fu := by
    have hz : (1:ℚ) ≤ H.fu := by decide +kernel
    exact_mod_cast hz
  have hb : (1/5:ℝ) < (Data.d:ℝ) := by linarith only [d_bounds.1]
  refine ⟨by linarith only [hl,hb],by linarith only [hd,hb],?_,?_⟩
  · nlinarith only [hb,hv,mul_le_mul_of_nonneg_left hu' (sq_nonneg (Data.d:ℝ))]
  · have hr := (le_abs_self _).trans (tiny_rem h.goodC)
    linarith only [hc,hr,mul_lt_mul_of_pos_left hf eps_pos,eps_pos]

end
end Whole77.Focus
