import Quartic77.Exterior.RingValue
import Quartic77.Macro.LOAxisBase
import Quartic75.Late.LLLeibniz

/- Adapted from Quartic75.Exterior.ARDerivBase, ARDeriv, ARTest and ARInnerCut. -/

/-! # Local Leibniz rule for an annular axis integral -/
namespace Ring77
open Quartic77.Fixed Function Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {inner i : Bool} {F s : ℝ}

private theorem P_smooth (i : Bool) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 1 (P i) z := by
  unfold P
  have hr : ContDiffAt ℝ 1 (fun t : ℝ => t^(Chart.m-1:ℝ)) z := by
    have he : ContDiffAt ℝ 1 (fun t : ℝ => Real.exp (Real.log t*(Chart.m-1))) z :=
      ((contDiffAt_id.log hz.ne').mul contDiffAt_const).exp
    exact he.congr_of_eventuallyEq ((lt_mem_nhds hz).mono fun _ ht => Real.rpow_def_of_pos ht _)
  exact hr.mul (by fun_prop)

theorem Root.PF_der (ht : Root inner i F s (Z inner i F s)) :
    HasDerivAt (fun f => P i (Z inner i f s)) (-(Chart.m*weight F)*A inner i F s) F := by
  apply ((Low77.P_der i ht.pos).comp F ht.zF_der).congr_deriv
  rw [A,k,← power F ht.pos,Low77.powers₂ ht.pos]
  field_simp [ht.nonzero,ht.pos.ne']

private def tip (b i j : Bool) (F : ℝ) := X i (x b j F)

private theorem tip_smooth {j : Bool} (hc : ContDiffAt ℝ 1 (x inner j) F) :
    ContDiffAt ℝ 1 (tip inner i j) F := by
  have hd : ContDiff ℝ 1 (X i) := by
    cases i
    · change ContDiff ℝ 1 Quartic77.Fixed.Dyadic.ChordForm.wallW
      unfold Quartic77.Fixed.Dyadic.ChordForm.wallW Aux.W
      fun_prop
    · change ContDiff ℝ 1 Quartic77.Fixed.Dyadic.ChordForm.wallU
      unfold Quartic77.Fixed.Dyadic.ChordForm.wallU Aux.U
      fun_prop
  exact hd.contDiffAt.comp F hc

private theorem tip_der {j : Bool} (hc : ContDiffAt ℝ 1 (x inner j) F) :
    deriv (tip inner i j) F = (if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner j) F := by
  have hd := hc.differentiableAt_one.hasDerivAt
  cases i
  · exact ((Quartic77.Fixed.Dyadic.ChordForm.wallW_deriv _).comp F hd).deriv
  · exact ((Quartic77.Fixed.Dyadic.ChordForm.wallU_deriv _).comp F hd).deriv

/-- Only regularity on the swept intervals and a neighborhood of
each of their points is needed. The selected root outside them is immaterial. -/
theorem axis_has (hh : ∀ j, Hit inner j F (x inner j F))
    (hc : ∀ᶠ f in 𝓝 F, (∀ j, ContDiffAt ℝ 1 (x inner j) f) ∧
      X i (x inner false f) ≤ X i (x inner true f) ∧
      ∀ t ∈ interval inner i f, Root inner i f t (Z inner i f t)) :
    HasDerivAt (axisMass inner (fun i f s => P i (Z inner i f s)) i)
      (-(Chart.m*weight F)*axisMass inner (A inner) i F +
        P i (Q (x inner true F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner true) F) -
        P i (Q (x inner false F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner false) F)) F := by
  let g := fun f s => P i (Z inner i f s)
  have he : ∀ᶠ f in 𝓝 F, LateChord.Leibniz.Regular (tip inner i false) (tip inner i true) g f := by
    filter_upwards [hc] with f hf
    refine ⟨tip_smooth (hf.1 false),tip_smooth (hf.1 true),hf.2.1,?_⟩
    intro s hs
    have ht := hf.2.2 s hs
    exact (P_smooth i ht.pos).comp (f:=uncurry (Z inner i)) (f,s) ht.smooth
  have hu := hc.self_of_nhds
  have hI : LateChord.Leibniz.integral (tip inner i false) (tip inner i true) (Cap75.d1 g) F =
      -(Chart.m*weight F)*axisMass inner (A inner) i F := by
    unfold LateChord.Leibniz.integral tip axisMass
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.2.1]
    exact fun s hs => (hu.2.2 s hs).PF_der.deriv
  have hend (j : Bool) : g F (tip inner i j F) = P i (Q (x inner j F)) :=
    congrArg (P i) ((hh j).root i).eq
  apply (LateChord.Leibniz.hasDerivAt he).congr_deriv
  rw [hI,hend,hend,tip_der (hu.1 true),tip_der (hu.1 false)]
  ring


end
end Ring77

/-! # Derivatives of the axis integrals throughout the annular band -/
namespace Ring77
open Quartic77.Fixed Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem axis_der (inner i : Bool) {F : ℝ} (hf : F ∈ band) :
    HasDerivAt (axisMass inner (fun i f s => P i (Z inner i f s)) i)
      (-(Chart.m*weight F)*axisMass inner (A inner) i F +
        P i (Q (x inner true F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner true) F) -
        P i (Q (x inner false F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner false) F)) F := by
  apply axis_has (fun j => hit inner j hf)
  have he : band ∈ 𝓝 F := isOpen_Ioo.mem_nhds hf
  filter_upwards [he] with f h
  exact ⟨fun j => (hit inner j h).smooth,(interval_order inner i h).le,
    fun _ hs => (axis inner i h hs).1⟩


end
end Ring77

/-! # Movement of the four contacts and derivative of both level terms -/
namespace Ring77
open Quartic77.Fixed Set
open Low77 (Q' K' slope core' a b c beta powers₁ powers₂)
open Late77 (R)
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

private theorem endpoint_rate (hq : 0 < Q t) (hk : K t < 0) :
    (Q t)^(Chart.m-2:ℝ)*((Chart.m-1)*Q' t*core t + Q t*core' t)
      + P true (Q t)*(Data.c:ℝ) - P false (Q t)*(Data.e:ℝ) =
    -(Q t)^Chart.m*(K t*R t + (Data.g:ℝ)/Q t*slope t) := by
  rw [P,P,powers₁ hq,powers₂ hq,R,Late77.num,Late77.omega_eq,Late77.slope]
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
  apply ((Low77.core_weighted_der ht.pos).comp F hx).congr_deriv
  have he := endpoint_rate ht.pos ht.neg
  rw [← ht.power]
  unfold vel at hv ⊢
  linear_combination deriv (x b j) F*he - (Q (x b j F))^Chart.m*(Data.g:ℝ)/Q (x b j F)*hv

private def changeCut (b : Bool) (F : ℝ) :=
  R (x b true F)*vel b true F - R (x b false F)*vel b false F

private theorem cut_der (b : Bool) (hf : F ∈ band) :
    HasDerivAt (diff b cut) (changeCut b F) F := by
  have hh (j : Bool) := (Low77.Fractions.exterior_der (hit b j hf).pos (hit b j hf).neg).comp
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
  have hn := (Low77.weight_pos F).ne'
  apply ((cut_der b hf).sub ((E_der b hf).div (Low77.weight_der F) hn)).congr_deriv
  field_simp
  ring

theorem test_der (hf : F ∈ band) :
    HasDerivAt test (deriv (piece true) F - deriv (piece false) F) F :=
  (piece_has true hf).differentiableAt.hasDerivAt.sub (piece_has false hf).differentiableAt.hasDerivAt



end
end Ring77

/-! # The inner cut after eliminating the two large logarithms -/
namespace Ring77.InnerCut
open Quartic77.Fixed Low77.Bounds Low77.Fractions.Bound
open Low77 (epX LogOK)
open Low77.Fractions (sr sl root alpha regular)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F t : ℝ} {j : Bool}

def cross (F : ℝ) := Quartic77.Fixed.Dyadic.Contact.a*(x true true F-epX false)*(epX true-x true false F)
def offset (F : ℝ) := diff true regular F - (sr-sl)*Real.log (cross F) -
  Chart.m*(sr*Real.log (Q (x true true F))-sl*Real.log (Q (x true false F)))

private theorem gaps (hf : F ∈ band) (j : Bool) :
    x true j F-epX false ≠ 0 ∧ epX true-x true j F ≠ 0 := by
  have h := (hit true j hf).neg.ne
  rw [Low77.K_split] at h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h),right_ne_zero_of_mul h⟩

private theorem logs (hf : F ∈ band) (j : Bool) :
    Chart.m*(F-Real.log (Q (x true j F))) = Real.log Quartic77.Fixed.Dyadic.Contact.a +
      Real.log (x true j F-epX false) + Real.log (epX true-x true j F) := by
  obtain ⟨hl,hr⟩ := gaps hf j
  have he : Real.log (Q (x true j F))+Real.log (K (x true j F))/Chart.m = F :=
    (hit true j hf).level
  rw [Low77.K_split,Real.log_mul (mul_ne_zero Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl) hr,
    Real.log_mul Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

theorem cut_eq (hf : F ∈ band) : diff true cut F = alpha*F + offset F := by
  have hl := (gaps hf true).1
  have hr := (gaps hf false).2
  unfold alpha offset diff cut Low77.Fractions.primitive cross
  rw [Real.log_mul (mul_ne_zero Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl) hr,
    Real.log_mul Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl]
  linear_combination sl*(logs hf false)-sr*(logs hf true)

theorem cut_bounds (hf : F ∈ band) :
    |diff true cut F - (-534122-185764*F)| ≤ 20 := by
  rw [cut_eq hf]
  refine Low77.Fractions.Bound.affine_error (y:=fun j => x true j F)
    (by linarith only [hf.1]) (by linarith only [hf.2]) ?_
  intro j
  exact (hit true j hf).inner_dist.trans (by norm_num)

end
end Ring77.InnerCut
