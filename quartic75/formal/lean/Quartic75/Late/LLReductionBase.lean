import Quartic75.Center.WCPotential

/-!
# The reduced primitive on a central level

After the common base term is removed, the remaining primitive is
a sum of two single-variable functions. This yields continuity
even at a turning point of either parametrized coordinate.
-/

namespace LateChord.Reduction
open Quartic75 Dyadic
open Cap75.Nominal.Oval (potential potential_deriv potential_cont)
open WideChord (base)
noncomputable section
set_option autoImplicit false

def reduced (f u w : ℝ) := base u w - potential f u w

theorem split (f u w u₀ w₀ : ℝ) :
    reduced f u w = reduced f u w₀ + reduced f u₀ w - reduced f u₀ w₀ := by
  unfold reduced potential base
  ring

variable {f t i j : ℝ} {U W : ℝ → ℝ}

private theorem along_cont (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t)) :
    ContinuousAt (fun s => reduced f (U s) (W s)) t := by
  have h₁ := (ChordForm.primitive_deriv 0 hu hw hz.ne' hk.ne').continuousAt
  have h₂ := (ChordForm.Q_deriv hu hw).continuousAt
  exact (h₁.sub (continuousAt_const.div h₂ hz.ne')).sub (potential_cont hu hw hz hk)

theorem cont (hu : ContinuousAt U t) (hw : ContinuousAt W t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t)) :
    ContinuousAt (fun s => reduced f (U s) (W s)) t := by
  have h₁ : ContinuousAt (fun s => reduced f s (W t)) (U t) :=
    along_cont (hasDerivAt_id' _) (hasDerivAt_const _ _) hz hk
  have h₂ : ContinuousAt (fun s => reduced f (U t) s) (W t) :=
    along_cont (hasDerivAt_const _ _) (hasDerivAt_id' _) hz hk
  rw [show (fun s => reduced f (U s) (W s)) =
    (fun s => reduced f (U s) (W t) + reduced f (U t) (W s) - reduced f (U t) (W t))
    from funext (fun s => split f (U s) (W s) (U t) (W t))]
  exact ((h₁.comp hu).add (h₂.comp hw)).sub continuousAt_const

theorem along (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : 0 < Aux.Q (U t) (W t)) (hk : 0 < Aux.K (U t) (W t))
    (hf : ChordForm.height (U t) (W t) = f) (hd : ChordForm.df (U t) (W t) i j = 0) :
    HasDerivAt (fun s => reduced f (U s) (W s))
      ((ChordForm.H₁ (Aux.Q (U t) (W t)) * W t - ChordForm.H₂ (Aux.Q (U t) (W t)) * U t) *
        Aux.dQ (U t) (W t) i j / (Aux.Q (U t) (W t)^2 * Aux.K (U t) (W t))) t := by
  have h₁ := potential_deriv 0 hu hw hz hk hf hd
  have h₂ := ChordForm.primitive_deriv 0 hu hw hz.ne' hk.ne'
  have h₃ := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (ChordForm.Q_deriv hu hw) hz.ne'
  apply ((h₂.sub h₃).sub h₁).congr_deriv
  rw [hd]
  unfold ChordForm.dzCoeff
  ring

#print axioms along
end
end LateChord.Reduction

