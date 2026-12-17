import Quartic75.Exterior.PEBodyLow
import Quartic75.Low.LOAxisBase

/-! # Height derivatives of normalized ellipse integrals -/
namespace PeakEarly.Body
open Quartic75 LateChord.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

def flux (x : ℝ) := (H₂ (Z x)*ue (Z x)+H₁ (Z x)*we (Z x))/((Z x)^2*kAt x (Z x))

theorem flux_eq (ht : Good F) : flux F = (eU (Z F)+eW (Z F))/weight F := by
  have hz := ht.Zp
  have hk := Peak75.Nominal.kAt_pos F (Z F)
  rw [flux,eU,eW,←weight_eq F hz,Real.rpow_sub hz,Real.rpow_two]
  field_simp

theorem flux_step (ht : Good F) : Step flux F (10^7) (10^16) := by
  have h := (axis_Z ht).track
  have hu := (ht.patch_u ⟨le_rfl,(ht.ZY.trans ht.yr_gt).le⟩).trans (u_le_e F (Z F))
  have ha := (h.poly a3_size a4_size a5_size).step.mul (h.uejet ht hu).step
  have hb := (h.poly a0_size a1_size a2_size).step.mul (h.wejet ht).step
  have hv := ((ha.add hb).mul (h.inv ht).step.sq).mul (h.kinv ht le_rfl).step
  rw [show flux = (fun x => (H₂ (Z x)*ue (Z x)+H₁ (Z x)*we (Z x))*
    ((Z x)⁻¹)^2*(kAt x (Z x))⁻¹) by
      funext x; simp only [flux,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hv.mono (by norm_num) (by norm_num)

theorem base_has (ht : Good F) : HasDerivAt base (flux F*deriv Z F-Chart.m*base F) F := by
  have hc : Continuous (fun z => eU z+eW z) := eU_cont.add eW_cont
  have hv := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) L (Z F))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz := ((axis_Z ht).smooth.differentiableAt (by norm_num)).hasDerivAt
  have hp := LowChord.weight_pos F
  apply ((hv.comp F hz).div (LowChord.weight_der F) hp.ne').congr_deriv
  rw [flux_eq ht,base]
  dsimp only [Function.comp_apply]
  field_simp

theorem jump_has (F : ℝ) : HasDerivAt jump (-Chart.m*jump F) F := by
  have hp := LowChord.weight_pos F
  apply ((hasDerivAt_const F Sp).div (LowChord.weight_der F) hp.ne').congr_deriv
  unfold jump
  field_simp
  ring

theorem derive_step {f : ℝ → ℝ} {a' b' c' : ℝ} (h : Jet f F a' b' c') : Step (deriv f) F b' c' := by
  obtain ⟨g,hg,hd⟩ := h.der
  have he : deriv f =ᶠ[𝓝 F] g := hd.mono fun _ hv => hv.deriv
  obtain ⟨v,hv,h'⟩ := hg.der
  exact ⟨he.self_of_nhds.symm ▸ hg.val, v, hv, h'.congr_of_eventuallyEq he⟩

end
end PeakEarly.Body
