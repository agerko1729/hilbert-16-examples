import Quartic77.Lower
import Quartic77.Macro.CertFamily
import Quartic77.Macro.Wave5V
import Quartic77.Macro.Wave5S
import Quartic77.Macro.Wave6V
import Quartic77.Macro.Wave6S
import Quartic77.Macro.Wave7V
import Quartic77.Macro.Wave7S
import Quartic77.Macro.Wave8V
import Quartic77.Macro.Wave8S
import Quartic77.Macro.Wave9V
import Quartic77.Macro.Wave9S
import Quartic77.Macro.Wave10V
import Quartic77.Macro.Wave10S
import Quartic77.Macro.Wave11V
import Quartic77.Macro.Wave11S

/-! # The forty-two clipped cycles of the fixed field -/
namespace Low77
open Quartic75.Dynamics Set

open Packed.Data Cert in
theorem arc_checks (i : Fin 7) : (sample i).done true ∧ (sample i).done false := by
  fin_cases i
  · exact ⟨mid5v,mid5s⟩
  · exact ⟨mid6v,mid6s⟩
  · exact ⟨mid7v,mid7s⟩
  · exact ⟨mid8v,mid8s⟩
  · exact ⟨mid9v,mid9s⟩
  · exact ⟨mid10v,mid10s⟩
  · exact ⟨mid11v,mid11s⟩

theorem eleven :
    ∃ s : Center77.SignedWindows 11, ∀ i, 1/10000 ≤ (s.window i).left :=
  Cert.signed_eleven arc_checks

theorem forty_two_images :
    ∃ f : Bool × Fin 21 → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Center77.Region i.1 (f i) := by
  obtain ⟨s,h⟩ := eleven
  exact Center77.extendTen s h

end Low77

namespace Quartic77.Concrete

theorem clipped_42 : (42 : ℕ∞) ≤ clipped.encard := by
  obtain ⟨_,hf,hm⟩ := Low77.forty_two_images
  exact clipped_lower hf hm

end Quartic77.Concrete
