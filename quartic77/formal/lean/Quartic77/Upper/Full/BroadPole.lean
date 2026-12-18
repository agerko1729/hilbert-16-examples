import Quartic77.Upper.Full.BroadValue
import Quartic77.Full.FOKernel

/-! The normalized primitive and the projective pole pair. -/
namespace Whole77.Broad
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false

structure Label where
  b : ℝ
  ρ : ℝ
  β : ℝ
  V : ℝ
  bsize : |b| ≤ 2000
  lower : 1/4 ≤ ρ
  upper : ρ ≤ 2
  shift : |β| ≤ 1/2
  size : |V| ≤ 1

namespace Label
variable (a : Label) (h t : ℝ)

def left := Coeff.D1 t (r h) a.β a.ρ
def right := Coeff.D2 t (r h) a.β a.ρ
def pole := Full77.kernel a.β (Real.sqrt (r h)*a.ρ) t
def residue := Real.sqrt (r h)*a.V
def signal := smooth t h a.b-a.residue h*a.pole h t

def test (v vd A Ad H : ℝ) :=
  (k h).score t 1 v vd A Ad a.b (r h) a.V a.ρ a.β H
def prim :=
  ((∫ z in (-1:ℝ)..t, density z h) - a.b*(Real.log (d+rat.y t h)+Real.log (d-rat.y t h)))/l h^2 -
    a.residue h*(∫ z in (-1:ℝ)..t, a.pole h z)

variable {h t} (hh : h∈strip)
include hh

theorem root : 0 < Real.sqrt (r h)*a.ρ := mul_pos (Real.sqrt_pos.mpr (hcompressed hh)) (by linarith only [a.lower])
theorem continuous_pole : Continuous (a.pole h) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp := a.root hh
  have ha : (t-a.β)^2+(Real.sqrt (r h)*a.ρ)^2 ≠ 0 := by positivity
  have hb : (1+a.β*t)^2+(Real.sqrt (r h)*a.ρ)^2*t^2 ≠ 0 := by
    by_cases hj : t=0
    · rw [hj];norm_num
    · positivity
  unfold pole Full77.kernel
  fun_prop

theorem end_eq : a.prim h 1-a.prim h (-1) = period h/l h^2-a.residue h*Real.pi := by
  have he : ∫ z in (-1:ℝ)..1, a.pole h z = Real.pi :=
    Full77.kernel_eq (by linarith only [a.shift]) (a.root hh)
  rw [prim,prim,he,intervalIntegral.integral_same,intervalIntegral.integral_same,rat_y_end,sub_neg_eq_add,←sub_eq_add_neg]
  unfold period;ring
theorem rate (t : ℝ) : HasDerivAt (a.prim h) (a.signal h t) t := by
  have integral (f : ℝ→ℝ) (hf : Continuous f) :
      HasDerivAt (fun s => ∫ z in (-1:ℝ)..s, f z) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hd : HasDerivAt (fun z => rat.y z h) (rat.dy false t h) t := rat_good.dy_has t (strip_band hh) false
  have he := ((hd.const_add d).log (sides t hh).1).add ((hd.const_sub d).log (sides t hh).2)
  have hm := ((integral _ (density_cont hh)).sub (he.const_mul a.b)).div_const (l h^2)
  apply (hm.sub ((integral _ (a.continuous_pole hh)).const_mul (a.residue h))).congr_deriv
  unfold signal smooth dlog
  ring

theorem factors (ht : t∈span) : r h/16 ≤ a.left h t ∧ a.left h t ≤ 10 ∧
    1/4 ≤ a.right h t ∧ a.right h t ≤ 10 := by
  have hθ : |a.β*t| ≤ 1/2 := by
    simpa only [mul_one] using Full77.ArcSize.prod a.shift (abs_le.mpr ht)
  have hβ := abs_le.mp a.shift
  have hv := abs_le.mp hθ
  have hp := hcompressed hh
  have h₁ : 1/16 ≤ a.ρ^2 := by nlinarith only [a.lower]
  have h₂ : a.ρ^2 ≤ 4 := by nlinarith only [a.lower,a.upper]
  have hu := mul_le_mul (range hh).2.2.1.le h₂ (sq_nonneg a.ρ) (by norm_num)
  have hl := mul_le_mul_of_nonneg_left h₁ hp.le
  have hz : t^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
  have hs : (t-a.β)^2 ≤ 4 := by
    have hd : -2 ≤ t-a.β ∧ t-a.β ≤ 2 := by constructor <;> linarith only [ht.1,ht.2,hβ.1,hβ.2]
    nlinarith only [hd.1,hd.2]
  have hw : (1+a.β*t)^2 ≤ 4 ∧ 1/4 ≤ (1+a.β*t)^2 := by
    constructor <;> nlinarith only [hv.1,hv.2]
  unfold left right Coeff.D1 Coeff.D2 Coeff.sq
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hs,hw.1,hw.2,sq_nonneg (t-a.β),
    mul_nonneg (mul_nonneg hp.le (sq_nonneg a.ρ)) (sq_nonneg t),
    mul_le_mul hu hz (sq_nonneg t) (by norm_num)]

theorem pole_pair (ht : t∈span) :
    a.left h t*a.right h t*(a.residue h*a.pole h t) =
      r h*a.V*a.ρ*(a.left h t+a.right h t) := by
  have hs := Real.sq_sqrt (hcompressed hh).le
  have ha : (t-a.β)^2+(Real.sqrt (r h)*a.ρ)^2=a.left h t := by
    rw [mul_pow,hs,left,Coeff.D1];unfold Coeff.sq;ring
  have hb : (1+a.β*t)^2+(Real.sqrt (r h)*a.ρ)^2*t^2=a.right h t := by
    rw [mul_pow,hs,right,Coeff.D2];unfold Coeff.sq;ring
  obtain ⟨h₁,_,h₂,_⟩ := a.factors hh ht
  have hl : a.left h t ≠ 0 := (lt_of_lt_of_le (div_pos (hcompressed hh) (by norm_num)) h₁).ne'
  have hr : a.right h t ≠ 0 := (lt_of_lt_of_le (by norm_num) h₂).ne'
  rw [residue,pole,Full77.kernel,ha,hb]
  field_simp
  rw [hs]
  ring

theorem test_eq (ht : t∈span) (H : ℝ) :
    a.test h t (m t h) (md t h) (g t h) (gd t h) H=
      (rat.Q t h*rat.K t h^2*(d^2-rat.y t h^2)*a.left h t*a.right h t)*(H-a.signal h t) := by
  have he := numerator t hh a.b
  rw [test,Coeff.score,←show a.left h t=Coeff.D1 t (r h) a.β a.ρ from rfl,
    ←show a.right h t=Coeff.D2 t (r h) a.β a.ρ from rfl,one_mul,←a.pole_pair hh ht,←he,
    cQ t hh,cK t hh,cD t hh,signal]
  unfold Coeff.sq
  ring

theorem test_lower (ht : t∈span) (H : ℝ) :
    (r h)^2/10^7*|H-a.signal h t| ≤ |a.test h t (m t h) (md t h) (g t h) (gd t h) H| := by
  have hq := rat_good.QK_bounds t (strip_band hh)
  have hp := hcompressed hh
  have hf := a.factors hh ht
  have hm : r h^2/10^7 ≤ rat.Q t h*rat.K t h^2*(d^2-rat.y t h^2)*a.left h t*a.right h t := by
    calc
      _ ≤ 91/100*(7/100)^2*(r h/100)*(r h/16)*(1/4) := by nlinarith only [sq_nonneg (r h)]
      _ ≤ _ := by
        have hQ := rat_good.Q_pos t (strip_band hh)
        have hD := (div_pos hp (by norm_num : (0:ℝ)<100)).trans_le (wall hh t)
        have hl := (div_pos hp (by norm_num : (0:ℝ)<16)).trans_le hf.1
        gcongr
        · exact hq.1.le
        · exact hq.2.2.1.le
        · exact wall hh t
        · exact hf.1
        · exact hf.2.2.1
  rw [a.test_eq hh ht,abs_mul]
  exact mul_le_mul_of_nonneg_right (hm.trans (le_abs_self _)) (abs_nonneg _)

end Label
end
end Whole77.Broad
