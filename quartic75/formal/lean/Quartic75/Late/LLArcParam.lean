import Quartic75.Late.LLArcTurn

/-! # Log-scale derivative estimates on the full arc -/
namespace LateChord
noncomputable section
open Quartic75 ArcSize
open Dyadic.ChordForm (H)
set_option autoImplicit false

namespace ArcSize
variable {l s : ℝ} (h : Inside l s)
include h

private theorem Hjet {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Jet (fun t => H a b c (z t s)) l 18000 18000 30000 := by
  have hz := zjet h
  have hh := ((Jet.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add
    (hz.sq.scale (prod m2 hc))
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

theorem Fjet : Jet (fun t => F t s) l (10^9) (10^9) (10^9) := by
  have h₁ := Hjet h a0_size a1_size a2_size
  have h₂ := Hjet h a3_size a4_size a5_size
  have hh := (h₂.mul (ujet h)).sub (h₁.mul (wjet h))
  have hp := ((((rjet h).scale (show |(2:ℝ)| ≤ 2 by norm_num)).mul (Jet.const h.s_abs)).mul
    (Jet.const h.J_abs)).mul hh
  have hi := ((zjet h).inv h.z_pos.ne' h.z_inv).sq
  unfold F
  simp only [div_eq_mul_inv,←inv_pow]
  exact (hp.mul hi).mono (by norm_num) (by norm_num) (by norm_num)
end ArcSize

namespace Inside
variable {l s : ℝ} (h : Inside l s)
include h

theorem Fl_bound : |Cap75.d1 F l s| ≤ 10^9 := (Fjet h).step.first

theorem Fll_bound : |Cap75.d1 (Cap75.d1 F) l s| ≤ 10^9 := (Fjet h).second

end Inside
end
end LateChord
