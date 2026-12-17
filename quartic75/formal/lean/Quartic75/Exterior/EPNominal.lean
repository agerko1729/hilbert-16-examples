import Quartic75.Exterior.EPNominalContour
import Quartic75.Exterior.EPTheta
import Quartic75.Exterior.EPScalar

/-! # Equality between the angular displacement test and the two peak contours -/

namespace Peak75.Nominal
open Quartic75 Set Filter
open Dyadic.ChordForm (psi)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ}

private theorem theta_pull (v u α β : ℝ) :
    theta false (point j v u).1 (point j v u).2 (c*α+e*β) (-e*α+c*β) =
      psi (point j v u).1 u (W j v u) α β := by
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  have h₁ : Aux.U (c*α+e*β) (-e*α+c*β) = α := by
    change c*(c*α+e*β)-e*(-e*α+c*β)=α
    linear_combination α*hr
  have h₂ : Aux.W (c*α+e*β) (-e*α+c*β) = β := by
    change e*(c*α+e*β)+c*(-e*α+c*β)=β
    linear_combination β*hr
  simp only [theta,Bool.false_eq_true,if_false,Coords.Uid,Coords.Wid,h₁,h₂]

private theorem pull (v u α β : ℝ) :
    psi (point j v u).1 u (W j v u) β (Wv j v u*α+Wu j v u*β) =
      P j false v u*α + T j false v u*β := by
  have hp := theta_pull (j:=j) v u 0 (Wv j v u)
  have ht := theta_pull (j:=j) v u 1 (Wu j v u)
  simp only [mul_zero,zero_add,mul_one] at hp ht
  rw [P,T,hp,ht]
  have he := Cap75.psi_linear (point j v u).1 u (W j v u) 0 (Wv j v u) 1 (Wu j v u) α β
  simpa only [mul_zero,mul_one,zero_add,mul_comm] using he

theorem Graph.pull_eq (D : Graph j h) (s : ℝ) :
    D.curve.pull s = rad j false s (D.r s)*deriv D.r s + ang j false s (D.r s) := by
  have hr := (D.smooth s).differentiableAt_one.hasDerivAt
  have hv : HasDerivAt D.v (-D.r s*Real.sin s+Real.cos s*deriv D.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_cos s)).const_add v0).congr_deriv
    ring
  have hy : HasDerivAt D.y (D.r s*Real.cos s+Real.sin s*deriv D.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_sin s)).const_add 1).congr_deriv
    ring
  have hu : HasDerivAt D.u (Xs j false s (D.r s)+Xr j false s (D.r s)*deriv D.r s) s := by
    apply (Polar.U_der j false hv hy).congr_deriv
    unfold Xs Xr Graph.v Graph.y
    ring
  have hw : HasDerivAt D.w
      (Wv j (D.v s) (D.u s)*deriv D.v s+Wu j (D.v s) (D.u s)*deriv D.u s) s :=
    along ((Coords.W_smooth (D.tile_at s)).differentiableAt (by norm_num))
      hv.differentiableAt.hasDerivAt hu.differentiableAt.hasDerivAt
  change psi (point j (D.v s) (D.u s)).1 (D.u s) (W j (D.v s) (D.u s))
    (deriv D.u s) (deriv D.w s) = _
  rw [hw.deriv,pull,hv.deriv,hu.deriv]
  unfold rad ang Graph.v Graph.u
  ring

def graph (hh : h ∈ Scalar.strip j) : Graph j h where
  r s := R j false s h
  smooth s := (R_smooth (j:=j) (b:=false) (s:=s) hh).comp
    (f:=fun t => (t,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem hh).1
  closed := by simpa only [zero_add] using R_period (j:=j) (b:=false) (s:=0) hh
  tile' _ := R_tile hh
  level _ := A_R hh

theorem turns_spec (hh : h ∈ Scalar.strip j) :
    Turns (F0-h) (turns (F0-h)).1 (turns (F0-h)).2 := by
  have ht := (graph hh).turns
  rw [ht.eq]
  exact ht

theorem contacts_spec (hh : h ∈ Scalar.strip false) :
    Contacts (F0-h) (contacts (F0-h)).1 (contacts (F0-h)).2 := by
  obtain ⟨s,t,ht⟩ := (graph hh).slices (lt_trans (by norm_num) hh.1)
  rw [ht.contacts.eq]
  exact ht.contacts

private theorem H_curve (hh : h ∈ Scalar.strip j) (s : ℝ) :
    H j false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  rfl

theorem period (hh : h ∈ Scalar.strip j) : (∫ s in 0..2*π, H j false s h) = test j h := by
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).integral (lt_trans (by norm_num) hh.1)

theorem slope (hh : h ∈ Scalar.strip j) :
    deriv (fun t => ∫ s in 0..2*π, H j false s t) h = deriv (test j) h := by
  have he : (fun t => ∫ s in 0..2*π, H j false s t) =ᶠ[𝓝 h] test j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => period hx)
  exact he.deriv_eq

#print axioms turns_spec
#print axioms contacts_spec
#print axioms period
end
end Peak75.Nominal

