import Quartic75.Exterior.ARAxis
import Quartic75.Exterior.ARRoot
import Quartic75.Late.LLLeibniz
import Quartic75.Low.LOPower

/-! # Local Leibniz rule for an annular axis integral -/
namespace RingChord
open Quartic75 Function Set Filter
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
  apply ((LowChord.P_der i ht.pos).comp F ht.zF_der).congr_deriv
  rw [A,k,← power F ht.pos,LowChord.powers₂ ht.pos]
  field_simp [ht.nonzero,ht.pos.ne']

private def tip (b i j : Bool) (F : ℝ) := X i (x b j F)

private theorem tip_smooth {j : Bool} (hc : ContDiffAt ℝ 1 (x inner j) F) :
    ContDiffAt ℝ 1 (tip inner i j) F := by
  have hd : ContDiff ℝ 1 (X i) := by
    cases i
    · change ContDiff ℝ 1 Dyadic.ChordForm.wallW
      unfold Dyadic.ChordForm.wallW Aux.W
      fun_prop
    · change ContDiff ℝ 1 Dyadic.ChordForm.wallU
      unfold Dyadic.ChordForm.wallU Aux.U
      fun_prop
  exact hd.contDiffAt.comp F hc

private theorem tip_der {j : Bool} (hc : ContDiffAt ℝ 1 (x inner j) F) :
    deriv (tip inner i j) F = (if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner j) F := by
  have hd := hc.differentiableAt_one.hasDerivAt
  cases i
  · exact ((Dyadic.ChordForm.wallW_deriv _).comp F hd).deriv
  · exact ((Dyadic.ChordForm.wallU_deriv _).comp F hd).deriv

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

#print axioms axis_has
end
end RingChord
