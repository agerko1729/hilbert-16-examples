import Quartic75.Exterior.PEPanel
import Quartic75.Exterior.PEPatchSpan
import Quartic75.Exterior.PEPatchPoint

/-! # Certified integral error for the middle correction -/
namespace PeakEarly.Verify
open Set
noncomputable section
set_option autoImplicit false
variable {F v jf : ℝ}

theorem Middle.estimate (ht : Good F) : Estimate (patchC F) (Middle.unit F) (2/10^85) := by
  intro s hs d _ j w hj hw
  rw [Middle.phase ht hs] at hj
  obtain ⟨e,b,u,W,f,g,hp,he⟩ := hw
  obtain ⟨hf,hg⟩ := hp.errors ht (Middle.mem ht hs) hj
  rw [he,Middle.unit,Middle.integrand,←mul_assoc,mul_sub,
    show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (LateChord.ArcSize.minus hg hf).trans (by norm_num)

theorem Sum.patch_error (p : Sum (patchC F) jf v) (ht : Good F) :
    |v - patch F| ≤ 1/10^49 := by
  have ha := p.error (Middle.ordered ht) (Middle.unit_cont ht) (Middle.estimate ht) (by norm_num)
  have hb := Middle.endpoint_error ht
  exact (abs_sub_le v (∫ s in (0:ℝ)..1, Middle.unit F s) (patch F)).trans
    ((add_le_add ha hb).trans (by norm_num))

end
end PeakEarly.Verify
