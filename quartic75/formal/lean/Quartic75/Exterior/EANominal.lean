import Quartic75.Exterior.EANominalContour
import Quartic75.Exterior.EATheta
import Quartic75.Exterior.EAScalar

/-! # The annular period equals the signed difference of level integrals -/
namespace Annular75.Nominal
open Quartic75 Set Filter
open Dyadic.ChordForm (psi)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ}

private theorem pull (v u α β : ℝ) :
    theta false (xCoord j v u) (yCoord j v u)
      (d1 (xCoord j) v u*α+d2 (xCoord j) v u*β)
      (d1 (yCoord j) v u*α+d2 (yCoord j) v u*β) =
      P j false v u*α + T j false v u*β := by
  simp only [P,T,theta,Bool.false_eq_true,if_false]
  have hu (a b c d : ℝ) : Aux.U (a*α+b*β) (c*α+d*β) = α*Aux.U a c + β*Aux.U b d := by
    unfold Aux.U; ring
  have hw (a b c d : ℝ) : Aux.W (a*α+b*β) (c*α+d*β) = α*Aux.W a c + β*Aux.W b d := by
    unfold Aux.W; ring
  rw [hu,hw,Cap75.psi_linear]
  ring

theorem Graph.pull_eq (G : Graph j h) (s : ℝ) :
    G.curve.pull s = rad j false s (G.r s)*deriv G.r s + ang j false s (G.r s) := by
  have hr := (G.smooth s).differentiableAt_one.hasDerivAt
  have hv : HasDerivAt G.v (G.r s*Real.sin s-Real.cos s*deriv G.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_cos s)).const_sub w0).congr_deriv
    ring
  have hu : HasDerivAt G.u (Xs j false s (G.r s)+Xr j false s (G.r s)*deriv G.r s) s := by
    apply ((Fan.der false (G.y s)).comp s (hr.mul (Real.hasDerivAt_sin s))).congr_deriv
    unfold Xs Xr Graph.y
    ring
  have hx := along ((Physical.x_smooth (G.tile_at s)).differentiableAt (by norm_num)) hv hu
  have hy := along ((Physical.y_smooth (G.tile_at s)).differentiableAt (by norm_num)) hv hu
  have hX : HasDerivAt G.curve.u (Aux.U (deriv G.x s) (deriv G.t s)) s :=
    (hx.differentiableAt.hasDerivAt.const_mul c).sub (hy.differentiableAt.hasDerivAt.const_mul e)
  have hY : HasDerivAt G.curve.w (Aux.W (deriv G.x s) (deriv G.t s)) s :=
    (hx.differentiableAt.hasDerivAt.const_mul e).add (hy.differentiableAt.hasDerivAt.const_mul c)
  unfold Peak75.Nominal.Curve.pull
  rw [hX.deriv,hY.deriv]
  change theta false (G.x s) (G.t s) (deriv G.x s) (deriv G.t s) = _
  have hh := hx.deriv
  have ht := hy.deriv
  change deriv G.x s = _ at hh
  change deriv G.t s = _ at ht
  rw [hh,ht,Graph.x,Graph.t,pull]
  unfold rad ang Graph.v Graph.u Graph.y X
  ring

private theorem H_curve (hh : h ∈ Scalar.strip j) (s : ℝ) :
    H j false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  rfl

theorem period (hh : h ∈ Scalar.strip j) : (∫ s in 0..2*π, H j false s h) = test j h := by
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).integral

theorem slope (hh : h ∈ Scalar.strip j) :
    deriv (fun t => ∫ s in 0..2*π, H j false s t) h = deriv (test j) h := by
  have he : (fun t => ∫ s in 0..2*π, H j false s t) =ᶠ[𝓝 h] test j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => period hx)
  exact he.deriv_eq

#print axioms period
end
end Annular75.Nominal


