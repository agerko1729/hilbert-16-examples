import Quartic75.Medium.MCIntegrandSmooth
import Quartic75.Medium.MCIntegrandField

/-! # Uniform bounds on the reduced medium-chord integrand -/
namespace MidChord
noncomputable section
open Quartic75 Function
set_option autoImplicit false
variable {x b : ℝ}

namespace Dens

theorem Rjet : Two (uncurry R) (10^12) (10^20) (10^32) := by
  have h := dz ((wallK true).mono le_rfl (by norm_num) (by norm_num)) (k_low true)
    ((wallU true).mono le_rfl (by norm_num) (by norm_num))
    ((wallW true).mono le_rfl (by norm_num) (by norm_num))
  have g := dz kjet klow ujet wjet
  exact ((wallF.mul dfjet).add ((h.sub g).mul ((coord true).scale neg2))).mono
    (by norm_num) (by norm_num) (by norm_num)

end Dens

theorem H1_bound (hx : x ∈ domain) : |Dyadic.ChordForm.H₁ (Q x)| ≤ 10^5 :=
  (Dens.Hjet Dens.a0_size Dens.a1_size Dens.a2_size).val (x,6/1000) ⟨hx,by norm_num [right]⟩

theorem H2_bound (hx : x ∈ domain) : |Dyadic.ChordForm.H₂ (Q x)| ≤ 10^5 :=
  (Dens.Hjet Dens.a3_size Dens.a4_size Dens.a5_size).val (x,6/1000) ⟨hx,by norm_num [right]⟩

theorem R_bound (hx : x ∈ domain) (hb : b ∈ right) : |R x b| ≤ 10^12 :=
  Dens.Rjet.val (x,b) ⟨hx,hb⟩

theorem Rx_bound (hx : x ∈ domain) (hb : b ∈ right) :
    |deriv (fun z => R z b) x| ≤ 10^20 :=
  Dens.Rjet.first true (x,b) ⟨hx,hb⟩

theorem Rb_bound (hx : x ∈ domain) (hb : b ∈ right) : |deriv (R x) b| ≤ 10^20 :=
  Dens.Rjet.first false (x,b) ⟨hx,hb⟩

theorem Rxx_bound (hx : x ∈ domain) (hb : b ∈ right) :
    |deriv (deriv (fun z => R z b)) x| ≤ 10^32 :=
  Dens.Rjet.second true true (x,b) ⟨hx,hb⟩

theorem Rxb_bound (hx : x ∈ domain) (hb : b ∈ right) :
    |deriv (fun t => deriv (fun z => R z t) x) b| ≤ 10^32 :=
  Dens.Rjet.second true false (x,b) ⟨hx,hb⟩

theorem Rbx_bound (hx : x ∈ domain) (hb : b ∈ right) :
    |deriv (fun z => deriv (R z) b) x| ≤ 10^32 :=
  Dens.Rjet.second false true (x,b) ⟨hx,hb⟩

theorem Rbb_bound (hx : x ∈ domain) (hb : b ∈ right) :
    |deriv (deriv (R x)) b| ≤ 10^32 :=
  Dens.Rjet.second false false (x,b) ⟨hx,hb⟩

end
end MidChord
