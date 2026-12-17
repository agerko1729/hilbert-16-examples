import Quartic75.Exterior.PEBodyFlux
import Quartic75.Exterior.PEBodyRef
import Quartic75.Exterior.PEBodyPatch
import Quartic75.Exterior.PEContact

/-! # Curvature bound for the normalized peak body -/
namespace PeakEarly
open Quartic75 LateChord.ArcSize Body Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem Good.base_size (h : Good F) : |base F| ≤ 10^9 := by
  have hb := ref_mass (show L ≤ Z F by linarith only [h.small,h.lower,L_range.2])
    (axis_Z h).hi (z_power h) (fun z => abs_add_le (eU z) (eW z))
  rw [base,abs_div,abs_of_pos (LowChord.weight_pos F),div_le_iff₀ (LowChord.weight_pos F)]
  exact hb

theorem Good.base_jet (h : Good F) : Jet base F (10^9) (10^14) (10^19) := by
  have hz := derive_step (axis_Z h).jet
  have hv := (flux_step h).mul hz
  have hu : Step base F (10^9) (10^14) :=
    ⟨h.base_size,_,(minus hv.val (prod m_size h.base_size)).trans (by norm_num),base_has h⟩
  have hh := hv.sub (hu.scale m_size)
  exact ⟨hu.val,_,hh.mono (by norm_num) (by norm_num),h.eventually.mono (fun _ ht => base_has ht)⟩

theorem Window.jump_size (h : Window F) : |jump F| ≤ 10^23 := by
  have hz : 0 ≤ Yp := by linarith only [Yp_bounds.1]
  have hl : L ≤ Yp := by linarith only [L_range.2,Yp_bounds.1]
  have hu : Yp ≤ 1 := by linarith only [Yp_bounds.2]
  have hp := yp_power h
  have hU := ref_mass (f:=eU) hl hu hp (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  have hW := ref_mass (f:=eW) hl hu hp (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  have hb : |eu (epX true)| ≤ (10^13*weight F)*10^5 :=
    prod ((abs_of_nonneg (Real.rpow_nonneg hz _)).le.trans hp) B_right
  have he := minus (plus hb hU) hW
  have hw := LowChord.weight_pos F
  rw [jump,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact he.trans (by linarith only [hw])

theorem Window.jump_jet (h : Window F) : Jet jump F (10^23) (10^26) (10^29) := by
  have hn := (abs_neg Chart.m).le.trans m_size
  have hh : Step jump F (10^23) (10^26) :=
    ⟨h.jump_size,_,(prod hn h.jump_size).trans (by norm_num),jump_has F⟩
  exact ⟨hh.val,_,(hh.scale hn).mono (by norm_num) (by norm_num),Eventually.of_forall jump_has⟩

theorem Window.body_jet (h : Window F) : Jet body F (10^32) (10^32) (10^32) := by
  have ht := h.good
  have hh := ((h.jump_jet.add (low_jet ht)).sub ht.base_jet).add (patch_jet ht)
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

theorem Window.body_diff (h : Window F) : DifferentiableAt ℝ body F :=
  h.body_jet.step.der.choose_spec.2.differentiableAt

theorem Window.body_der_diff (h : Window F) : DifferentiableAt ℝ (deriv body) F :=
  (derive_step h.body_jet).der.choose_spec.2.differentiableAt

theorem Window.body_bound (h : Window F) : |deriv (deriv body) F| ≤ 10^32 :=
  h.body_jet.second

end
end PeakEarly
