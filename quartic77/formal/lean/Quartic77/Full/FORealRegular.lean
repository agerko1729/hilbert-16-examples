import Quartic77.Full.FORealMargin
import Quartic77.Full.FORealIntegral

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter MeasureTheory
open scoped Topology
variable {k : Label} {w t : ℝ}

def Label.pole (k : Label) (t w : ℝ) := w*k.V w*k.ρ w*(1/k.left t w+1/k.right t w)
def regular (k : Label) (t w : ℝ) :=
  density t (H w) - k.b w*logTerm t (H w) - k.pole t w

def Inside (k : Label) (w : ℝ) : Prop :=
  H w∈strip ∧ 0 < w ∧ 0 < k.ρ w ∧ |k.β w| < 1

lemma Label.Valid.inside (hv : k.Valid) (hw : w∈dom) : Inside k w :=
  ⟨H_strip hw,dom_pos hw,hv.rho_pos hw,hv.beta_small hw⟩

lemma Label.Valid.event (hv : k.Valid) (hw : Inside k w) : ∀ᶠ z in 𝓝 w, Inside k z := by
  filter_upwards [H_event hw.1,lt_mem_nhds hw.2.1,
    hv.ρ_smooth.continuous.continuousAt.eventually (lt_mem_nhds hw.2.2.1),
    hv.β_smooth.continuous.abs.continuousAt.eventually (gt_mem_nhds hw.2.2.2)] with z ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

lemma Inside.pos (hw : Inside k w) (t : ℝ) : 0 < k.left t w ∧ 0 < k.right t w := by
  have hp := hw.2.1
  have hr := hw.2.2.1
  simp only [Label.left,Label.right,Coeff.D1,Coeff.D2,Coeff.sq,← pow_two]
  constructor
  · positivity
  · by_cases he : t=0
    · simp [he]
    · positivity

lemma Inside.kernel (hw : Inside k w) (t : ℝ) :
    k.pole t w = (Real.sqrt w*k.V w)*Full77.kernel (k.β w) (Real.sqrt w*k.ρ w) t := by
  have hs := Real.sq_sqrt hw.2.1.le
  unfold Label.pole Full77.kernel
  rw [mul_pow,hs]
  simp only [Label.left,Label.right,Coeff.D1,Coeff.D2,Coeff.sq,←pow_two]
  generalize (t-k.β w)^2+w*(k.ρ w)^2 = x
  generalize (1+k.β w*t)^2+w*(k.ρ w)^2*t^2 = y
  rw [show w*k.V w*k.ρ w = (Real.sqrt w*k.V w)*(Real.sqrt w*k.ρ w) by
    rw [show (Real.sqrt w*k.V w)*(Real.sqrt w*k.ρ w) = (Real.sqrt w)^2*k.V w*k.ρ w by ring,hs]]
  ring

lemma Label.Valid.pole_smooth (hv : k.Valid) (hw : Inside k w) : Smooth k.pole w := by
  have hβ : ContDiff ℝ 1 k.β := hv.β_smooth.of_le (by norm_num)
  have hρ : ContDiff ℝ 1 k.ρ := hv.ρ_smooth.of_le (by norm_num)
  have hv' : ContDiff ℝ 1 k.V := hv.V_smooth.of_le (by norm_num)
  filter_upwards [hv.event hw] with z hz t
  have ha : ContDiffAt ℝ 1 (uncurry k.left) (t,z) := by
    unfold uncurry Label.left Coeff.D1 Coeff.sq
    fun_prop
  have hb : ContDiffAt ℝ 1 (uncurry k.right) (t,z) := by
    unfold uncurry Label.right Coeff.D2 Coeff.sq
    fun_prop
  have hc : ContDiffAt ℝ 1 (fun v : ℝ×ℝ => v.2*k.V v.2*k.ρ v.2) (t,z) := by fun_prop
  exact hc.mul ((contDiffAt_const.div ha (hz.pos t).1.ne').add (contDiffAt_const.div hb (hz.pos t).2.ne'))

lemma Label.Valid.smooth (hv : k.Valid) (hw : Inside k w) : Smooth (regular k) w := by
  have hb : ContDiff ℝ 1 (fun v : ℝ×ℝ => k.b v.2) := (hv.b_smooth.of_le (by norm_num)).comp contDiff_snd
  have hg := Smooth.level (fun t _ hh => density_smooth t hh) hw.1
  have hl := Smooth.level (fun t _ hh => logTerm_smooth t hh) hw.1
  filter_upwards [hg,hl,hv.pole_smooth hw] with z hz he hu t
  exact ((hz t).sub (hb.contDiffAt.mul (he t))).sub (hu t)

/-- Remove the common logarithmic coefficient and integrate the pole exactly. -/
lemma Label.Valid.period (hv : k.Valid) (hw : Inside k w) :
    arc (regular k) (-1) 1 w = Full77.period (H w) - Real.pi*(Real.sqrt w*k.V w) := by
  have ha := (density_cont hw.1).intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hb := ((logTerm_cont hw.1).intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (k.b w)
  have hc := (hv.pole_smooth hw).cont.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  unfold arc regular
  rw [intervalIntegral.integral_sub (ha.sub hb) hc,intervalIntegral.integral_sub ha hb,
    intervalIntegral.integral_const_mul,logTerm_eq hw.1,mul_zero,sub_zero]
  simp_rw [hw.kernel]
  rw [intervalIntegral.integral_const_mul, kernel_eq hw.2.2.2 (mul_pos (Real.sqrt_pos.mpr hw.2.1) hw.2.2.1)]
  unfold Full77.period
  ring

end CertReal

end
end Full77
