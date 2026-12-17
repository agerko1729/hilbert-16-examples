import Quartic75.Full.FOCount
import Quartic75.Full.FOReal

/-!
# The full central cycles from the polynomial panel certificate

Only the validity of the panels and two polynomial identities enter
here. No panel coefficient tables or earlier cycle counts are imported.
-/
namespace Full75
open Quartic75 Dynamics
set_option autoImplicit false

namespace Rescale
open CertReal
open MidChord.Poly (ev)

theorem from_valid {T : Tree} {k : Label} (h : Valid T k)
    (hp : ∀ w, T.score w = ev pCoeffs w/(2^2240:ℝ))
    (hv : ∀ w, k.V w = ev vCoeffs w/(2^2240:ℝ)) : Evidence := by
  have he : value T k = curve pCoeffs vCoeffs (2^2240) := by
    funext w
    simp only [value,curve,hp,hv,Int.cast_pow,Int.cast_ofNat]
  refine ⟨pCoeffs,vCoeffs,2^2240,comparison,?_⟩
  rw [← he]
  exact fun _ hw => h.correct hw

theorem Claim.evidence (h : Claim) : Evidence := by
  obtain ⟨T,k,hk,hp,hv⟩ := h
  exact from_valid hk hp hv
end Rescale

theorem sixteen_images_of_claim (h : Rescale.Claim) :
    ∃ v : Fin 16 → Set Plane, Function.Injective v ∧ ∀ i, Image i (v i) :=
  sixteen_images_of_evidence h.evidence

theorem sixteen_of_claim (h : Rescale.Claim) : (16 : ℕ∞) ≤ central.encard :=
  sixteen_of_evidence h.evidence

theorem seventy_five_of_claim (hp : (59 : ℕ∞) ≤ previous.encard) (h : Rescale.Claim) :
    (75 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hh := add_counts hp (sixteen_of_claim h)
  simpa only [show (59:ℕ∞)+16 = 75 by norm_num] using hh

#print axioms sixteen_images_of_claim
#print axioms sixteen_of_claim
#print axioms seventy_five_of_claim
end Full75
