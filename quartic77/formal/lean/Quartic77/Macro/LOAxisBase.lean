import Quartic77.Macro.LOPower
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Dependence of each axis on the height

After translating the unknown logarithm by mF/(m+1), the defining
order isomorphism no longer depends on F.
-/
namespace Low77
open Quartic77.Fixed Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def logZ (i : Bool) (F s : ℝ) := Source.logQ F (d i) (C_pos i) s

theorem conic (i : Bool) (F s : ℝ) : C i*Z i F s-k i F s = C i-1+d i*s^2 :=
  (Source.iso F (C_pos i)).apply_symm_apply _

theorem Z_eq (i : Bool) (F s : ℝ) : Z i F s = B i s + k i F s / C i := by
  rw [B_eq,← add_div,eq_div_iff (C_pos i).ne']
  linarith only [conic i F s]

theorem weight_eq (i : Bool) (F s : ℝ) : (Z i F s)^Chart.m * k i F s = weight F := by
  change (Real.exp (logZ i F s))^Chart.m * Real.exp (Chart.m*(F-logZ i F s)) = Real.exp (Chart.m*F)
  rw [← Real.exp_mul,← Real.exp_add]
  congr 1
  ring

private def shiftF (F : ℝ) := Chart.m*F/(Chart.m+1)
private def invBal (i : Bool) (x : ℝ) := (Source.iso 0 (C_pos i)).symm x

private theorem invBal_diff (i : Bool) : Differentiable ℝ (invBal i) := by
  intro x
  let y := invBal i x
  have hc : ContinuousAt (invBal i) x := (Source.iso 0 (C_pos i)).symm.continuous.continuousAt
  have hd : HasDerivAt (Source.balance 0 (C i))
      (C i*Real.exp y + Chart.m*Real.exp (Chart.m*(0-y))) y := by
    apply (((Real.hasDerivAt_exp y).const_mul (C i)).sub
      ((((hasDerivAt_id' y).const_sub 0).const_mul Chart.m).exp)).congr_deriv
    ring
  have hn : C i*Real.exp y + Chart.m*Real.exp (Chart.m*(0-y)) ≠ 0 :=
    (add_pos (mul_pos (C_pos i) (Real.exp_pos _)) (mul_pos Chart.m_pos (Real.exp_pos _))).ne'
  exact (hd.of_local_left_inverse hc hn
    (Filter.Eventually.of_forall ((Source.iso 0 (C_pos i)).apply_symm_apply))).differentiableAt

private theorem logZ_eq (i : Bool) (F s : ℝ) :
    logZ i F s = shiftF F + invBal i ((C i-1+d i*s^2)/Real.exp (shiftF F)) := by
  let t := shiftF F
  let y := invBal i ((C i-1+d i*s^2)/Real.exp t)
  have hm : Chart.m+1 ≠ 0 := by linarith only [Chart.m_pos]
  have ht : Chart.m*(F-(t+y)) = t + Chart.m*(0-y) := by
    dsimp only [t,shiftF]
    field_simp
    ring
  have hy : Source.balance 0 (C i) y = (C i-1+d i*s^2)/Real.exp t :=
    (Source.iso 0 (C_pos i)).apply_symm_apply _
  apply (Source.increasing F (C_pos i)).injective
  change C i*Z i F s-k i F s = Source.balance F (C i) (t+y)
  rw [conic,Source.balance,ht,Real.exp_add,Real.exp_add]
  rw [Source.balance,eq_div_iff (Real.exp_pos _).ne'] at hy
  linear_combination -hy

theorem logZ_diff (i : Bool) : Differentiable ℝ (Function.uncurry (logZ i)) := by
  have hd : Differentiable ℝ (fun p : ℝ×ℝ => shiftF p.1) := by
    unfold shiftF; fun_prop
  have hc : Differentiable ℝ (fun p : ℝ×ℝ => C i-1+d i*p.2^2) := by fun_prop
  have he : Function.uncurry (logZ i) =
      fun p : ℝ×ℝ => shiftF p.1 + invBal i ((C i-1+d i*p.2^2)/Real.exp (shiftF p.1)) :=
    funext (fun p => logZ_eq i _ _)
  rw [he]
  simp only [div_eq_mul_inv,← Real.exp_neg]
  exact hd.add ((invBal_diff i).comp (hc.mul hd.neg.exp))

theorem Z_diff (i : Bool) : Differentiable ℝ (Function.uncurry (Z i)) := (logZ_diff i).exp

theorem k_diff (i : Bool) : Differentiable ℝ (Function.uncurry (k i)) :=
  ((differentiable_fst.sub (logZ_diff i)).const_mul Chart.m).exp

theorem Z_cont (i : Bool) : Continuous (Function.uncurry (Z i)) := (Z_diff i).continuous
theorem k_cont (i : Bool) : Continuous (Function.uncurry (k i)) := (k_diff i).continuous

theorem weight_der (F : ℝ) : HasDerivAt weight (weight F*Chart.m) F :=
  (hasDerivAt_const_mul Chart.m).exp

theorem weight_cont : Continuous weight :=
  continuous_iff_continuousAt.mpr (fun t => (weight_der t).continuousAt)

theorem den_pos (i : Bool) (F s : ℝ) : 0 < C i*Z i F s+Chart.m*k i F s :=
  add_pos (mul_pos (C_pos i) (Z_pos ..)) (mul_pos Chart.m_pos (k_pos ..))

theorem A_cont (i : Bool) : Continuous (Function.uncurry (A i)) :=
  ((H_cont i).comp (Z_cont i)).div
    ((Z_cont i).mul ((continuous_const.mul (Z_cont i)).add (continuous_const.mul (k_cont i))))
    (fun _ => (mul_pos (Z_pos ..) (den_pos ..)).ne')

theorem D_cont (i : Bool) : Continuous (Function.uncurry (D i)) :=
  (((P_cont i).comp (Z_cont i)).sub (((P_cont i).comp (B_cont i)).comp continuous_snd)).div
    (weight_cont.comp continuous_fst) (fun _ => (weight_pos _).ne')

theorem Zs_cont (i : Bool) (F : ℝ) : Continuous (Z i F) :=
  (Z_cont i).comp (f:=fun s => (F,s)) (continuous_const.prodMk continuous_id)
theorem ks_cont (i : Bool) (F : ℝ) : Continuous (k i F) :=
  (k_cont i).comp (f:=fun s => (F,s)) (continuous_const.prodMk continuous_id)
theorem As_cont (i : Bool) (F : ℝ) : Continuous (A i F) :=
  (A_cont i).comp (f:=fun s => (F,s)) (continuous_const.prodMk continuous_id)
theorem Ds_cont (i : Bool) (F : ℝ) : Continuous (D i F) :=
  (D_cont i).comp (f:=fun s => (F,s)) (continuous_const.prodMk continuous_id)

end
end Low77
