import Quartic75.Deep.DPArcTurn

/-! # Log-scale derivative estimates on the full arc -/
namespace DeepChord
noncomputable section
open Quartic75 LateChord.ArcSize ArcSize
open Dyadic.ChordForm (H)
set_option autoImplicit false

namespace ArcSize
variable {l s : ℝ} (h : Inside l s)
include h

private theorem Hjet {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Jet (fun t => H a b c (z t s)) l 18000 (18000*k l s) (30000*k l s) := by
  have hz := zjet h
  have hh := ((Jet.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add
    (hz.sq.scale (prod m2 hc))
  exact hh.mono (by norm_num) (by linarith) (by linarith only [k_sq h])

theorem Fjet : Jet (fun t => F t s) l (10^6 * J s) (10^14 * tau l) (10^14 * tau l) := by
  have h₁ := Hjet h a0_size a1_size a2_size
  have h₂ := Hjet h a3_size a4_size a5_size
  have hh := (h₂.mul (ujet h)).sub (h₁.mul (wjet h))
  have hp := ((((rjet h).scale (show |(2:ℝ)| ≤ 2 by norm_num)).mul (Jet.const h.s_abs)).mul
    (Jet.const (abs_of_pos (J_pos s)).le)).mul hh
  have hi := ((zjet h).inv h.z_pos.ne' h.z_inv).sq
  unfold F
  simp only [div_eq_mul_inv,←inv_pow]
  have hkk := mul_le_mul_of_nonneg_right (k_sq h) (J_pos s).le
  have hk := mul_nonneg h.k_pos.le (J_pos s).le
  rw [tau_eq l s]
  exact (hp.mul hi).mono (by linarith only [J_pos s]) (by linarith only [hk])
    (by linarith only [hk,hkk])
end ArcSize

namespace Inside
variable {l s : ℝ} (h : Inside l s)
include h

theorem Fl_bound : |Cap75.d1 F l s| ≤ 10^14 * tau l := (Fjet h).step.first

theorem Fll_bound : |Cap75.d1 (Cap75.d1 F) l s| ≤ 10^14 * tau l := (Fjet h).second

end Inside
end
end DeepChord
