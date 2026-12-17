import Quartic75.Low.LOPotential
import Quartic75.Low.LOLeibniz
import Quartic75.Late.LLWallPanel

/-!
# Differentiating the low central test

Motion of each contact cancels the derivative of the cut primitive at
that contact, leaving one explicit term in g and two regular integrals.
-/
namespace LowChord
open Quartic75 Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

private theorem axis_der (i : Bool) {y : ℝ → ℝ} {v : ℝ} (hy : HasDerivAt y v F) :
    HasDerivAt (fun f => ∫ s in 0..y f, P i (Z i f s))
      (weight F*Chart.m*(∫ s in 0..y F, A i F s) + P i (Z i F (y F))*v) F := by
  have hc : Continuous (Function.uncurry (fun f s => P i (Z i f s))) :=
    (P_cont i).comp (Z_cont i)
  have hd : Continuous (Function.uncurry (fun f s => weight f*Chart.m*A i f s)) :=
    ((weight_cont.comp continuous_fst).mul continuous_const).mul (A_cont i)
  have h := moving_der hc hd (PF_der i) hy
  rwa [intervalIntegral.integral_const_mul] at h

private theorem endpoint_rate (hq : 0 < Q t) (hk : 0 < K t) :
    (Q t)^(Chart.m-2:ℝ)*((Chart.m-1)*Q' t*core t + Q t*core' t)
      + P true (Q t)*(Data.c:ℝ) - P false (Q t)*(Data.e:ℝ) =
    -(Q t)^Chart.m*(K t*R t + (Data.g:ℝ)/Q t*slope t) := by
  rw [P,P,powers₁ hq,powers₂ hq,R,LateChord.num,LateChord.omega_eq,slope]
  simp only [core,core',a,b,c,beta,Bool.false_eq_true,if_false,if_true,Aux.A1,Aux.A2]
  have hm := Chart.m_pos
  field_simp
  ring

theorem Good.E_der (hf : Good F) (j : Bool) :
    HasDerivAt (fun f => E f (x j f)) (weight F *
      (Chart.m*mass A F (x j F)-R (x j F)*vel j F-Chart.m*(Data.g:ℝ)/Q (x j F))) F := by
  have hd := hf.x_has j
  have hm := (core_weighted_der (hf.pos j).1).comp F hd
  have hu : HasDerivAt (fun f => X true (x j f)) ((Data.c:ℝ)*vel j F) F :=
    (Dyadic.ChordForm.wallU_deriv (x j F)).comp F hd
  have hw : HasDerivAt (fun f => X false (x j f)) ((Data.e:ℝ)*vel j F) F :=
    (Dyadic.ChordForm.wallW_deriv (x j F)).comp F hd
  have hz := (axis_der true hu).sub (axis_der false hw)
  rw [(hf.end_axes true j).1,(hf.end_axes false j).1] at hz
  have he := endpoint_rate (hf.pos j).1 (hf.pos j).2
  have hv : vel j F * slope (x j F) = Chart.m*K (x j F) :=
    div_mul_cancel₀ _ (hf.slope_ne j)
  apply (hm.add hz).congr_deriv
  unfold mass
  rw [← hf.weight_at j]
  linear_combination vel j F*he - (Q (x j F))^Chart.m*(Data.g:ℝ)/Q (x j F)*hv

private def piece (j : Bool) (F : ℝ) := cut (x j F) + E F (x j F)/weight F

private theorem Good.piece_eq (hf : Good F) : test F = piece true F - piece false F := by
  rw [hf.test_eq]
  unfold piece diff
  ring

private theorem Good.piece_der (hf : Good F) (j : Bool) :
    HasDerivAt (piece j) (Chart.m*(cut (x j F)-(Data.g:ℝ)/Q (x j F)+
      mass A F (x j F)-piece j F)) F := by
  have hn := (weight_pos F).ne'
  have hd := (hf.cut_der j).comp F (hf.x_has j)
  have he := (hf.E_der j).div (weight_der F) hn
  apply (hd.add he).congr_deriv
  unfold piece
  field_simp [(hf.pos j).1.ne']
  ring

theorem Good.test_has (hf : Good F) :
    HasDerivAt test (Chart.m*(diff cut F - diff (fun t => (Data.g:ℝ)/Q t) F +
      diff (mass A F) F - test F)) F := by
  have he : test =ᶠ[𝓝 F] (fun f => piece true f - piece false f) :=
    hf.eventually.mono (fun _ hg => hg.piece_eq)
  apply (((hf.piece_der true).sub (hf.piece_der false)).congr_of_eventuallyEq he).congr_deriv
  rw [hf.piece_eq]
  unfold diff
  ring

theorem Good.slope_eq (hf : Good F) :
    deriv test F = Chart.m*(diff cut F - diff (fun t => (Data.g:ℝ)/Q t) F +
      diff (mass A F) F - test F) := hf.test_has.deriv

#print axioms Good.value
#print axioms Good.slope_eq
end
end LowChord

