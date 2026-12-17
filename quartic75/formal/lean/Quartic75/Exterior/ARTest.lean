import Quartic75.Exterior.ARValue
import Quartic75.Exterior.ARDeriv
import Quartic75.Exterior.ARCut
import Quartic75.Late.LLWallPanel
import Quartic75.Low.LOAxisBase

/-! # Movement of the four contacts and derivative of both level terms -/
namespace RingChord
open Quartic75 Set
open LowChord (Q' K' slope core' a b c beta powers₁ powers₂)
open LateChord (R)
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

private theorem endpoint_rate (hq : 0 < Q t) (hk : K t < 0) :
    (Q t)^(Chart.m-2:ℝ)*((Chart.m-1)*Q' t*core t + Q t*core' t)
      + P true (Q t)*(Data.c:ℝ) - P false (Q t)*(Data.e:ℝ) =
    -(Q t)^Chart.m*(K t*R t + (Data.g:ℝ)/Q t*slope t) := by
  rw [P,P,powers₁ hq,powers₂ hq,R,LateChord.num,LateChord.omega_eq,LateChord.slope]
  simp only [core,core',a,b,c,beta,Bool.false_eq_true,if_false,if_true,Aux.A1,Aux.A2]
  have hm := Chart.m_pos
  field_simp [hk.ne]
  ring

private def vel (b j : Bool) (F : ℝ) := deriv (x b j) F

private theorem point_der (b j : Bool) (hf : F ∈ band) :
    HasDerivAt (fun f => (Q (x b j f))^(Chart.m-1:ℝ)*core (x b j f))
      (weight F*(R (x b j F)*vel b j F+Chart.m*(Data.g:ℝ)/Q (x b j F)) -
        (P true (Q (x b j F))*(Data.c:ℝ)-P false (Q (x b j F))*(Data.e:ℝ))*vel b j F) F := by
  have ht := hit b j hf
  have hx := ht.x_der.differentiableAt.hasDerivAt
  have hv : vel b j F * slope (x b j F) = Chart.m*K (x b j F) := by
    rw [vel,ht.x_der.deriv,div_mul_cancel₀ _ ht.slope_ne]
  apply ((LowChord.core_weighted_der ht.pos).comp F hx).congr_deriv
  have he := endpoint_rate ht.pos ht.neg
  rw [← ht.power]
  unfold vel at hv ⊢
  linear_combination deriv (x b j) F*he - (Q (x b j F))^Chart.m*(Data.g:ℝ)/Q (x b j F)*hv

private def changeCut (b : Bool) (F : ℝ) :=
  R (x b true F)*vel b true F - R (x b false F)*vel b false F

private theorem cut_der (b : Bool) (hf : F ∈ band) :
    HasDerivAt (diff b cut) (changeCut b F) F := by
  have hh (j : Bool) := (LowChord.Fractions.exterior_der (hit b j hf).pos (hit b j hf).neg).comp
    F (hit b j hf).x_der.differentiableAt.hasDerivAt
  exact (hh true).sub (hh false)

private theorem E_der (b : Bool) (hf : F ∈ band) :
    HasDerivAt (E b) (weight F*(changeCut b F + Chart.m*(diff b (fun s => (Data.g:ℝ)/Q s) F
      - mass b (A b) F))) F := by
  have hc := (point_der b true hf).sub (point_der b false hf)
  have hm := (axis_der b true hf).sub (axis_der b false hf)
  apply (hc.add hm).congr_deriv
  simp only [vel,diff,changeCut,mass,Bool.false_eq_true,if_false,if_true]
  ring

theorem piece_has (b : Bool) (hf : F ∈ band) :
    HasDerivAt (piece b) (Chart.m*(-diff b (fun s => (Data.g:ℝ)/Q s) F +
       mass b (A b) F + E b F / weight F)) F := by
  have hn := (LowChord.weight_pos F).ne'
  apply ((cut_der b hf).sub ((E_der b hf).div (LowChord.weight_der F) hn)).congr_deriv
  field_simp
  ring

theorem test_der (hf : F ∈ band) :
    HasDerivAt test (deriv (piece true) F - deriv (piece false) F) F :=
  (piece_has true hf).differentiableAt.hasDerivAt.sub (piece_has false hf).differentiableAt.hasDerivAt

#print axioms piece_has
#print axioms test_der
end
end RingChord

