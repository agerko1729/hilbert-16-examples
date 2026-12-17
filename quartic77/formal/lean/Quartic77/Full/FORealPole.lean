import Quartic77.Full.FORealRate
import Quartic77.Full.FORealRooted
import Quartic77.Full.FOKernel

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Full77.ArcSize
variable {k : Label} {w t : ℝ}

def Label.left (k : Label) (t z : ℝ) := Coeff.D1 t z (k.β z) (k.ρ z)
def Label.right (k : Label) (t z : ℝ) := Coeff.D2 t z (k.β z) (k.ρ z)
def Label.sqR (k : Label) (z : ℝ) := z*(k.ρ z*k.ρ z)

lemma dom_pos (hw : w∈dom) : 0 < w := lt_of_lt_of_le (by positivity) hw.1

namespace Label.Valid
variable (h : k.Valid) (hw : w∈dom)
include h hw

lemma rho_pos : 0 < k.ρ w := lt_of_lt_of_le (by positivity) (h.ρ_pos w hw)
lemma beta_small : |k.β w| < 1 := (h.β_size w hw).val.trans_lt (by norm_num)
lemma sqR_range : 1/10^41 ≤ k.sqR w ∧ k.sqR w ≤ 1 := by
  have hf := h.rho_pos hw
  have hv := h.ρ_pos w hw
  have hu : k.ρ w ≤ 1 := (le_abs_self _).trans ((h.ρ_size w hw).val.trans (by norm_num))
  constructor
  · exact le_trans (by norm_num) (mul_le_mul hw.1 (mul_le_mul hv hv (by positivity) hf.le)
      (by positivity) (dom_pos hw).le)
  · exact mul_le_one₀ hw.2 (mul_nonneg hf.le hf.le) (mul_le_one₀ hu hf.le hu)

lemma sqRdiff : DifferentiableAt ℝ k.sqR w ∧ |deriv k.sqR w| ≤ 1/10^29 := by
  have a := (h.ρ_smooth.differentiable (by norm_num) w).hasDerivAt
  have b := (hasDerivAt_id' w).mul (a.mul a)
  change HasDerivAt k.sqR _ w at b
  refine ⟨b.differentiableAt,?_⟩
  rw [b.deriv]
  have hu := h.ρ_size w hw
  have hv := plus (prod hu.der hu.val) (prod hu.val hu.der)
  have hw' : |w| ≤ 1 := (abs_of_pos (dom_pos hw)).le.trans hw.2
  exact (plus (prod (by norm_num : |(1:ℝ)| ≤ 1) (prod hu.val hu.val)) (prod hw' hv)).trans (by norm_num)

variable (ht : t∈span)
include ht

lemma left : Den (10^41) (10^14) (k.left t) w ∧ Size 5 (k.left t) w := by
  have a := ((h.β_smooth.differentiable (by norm_num) w).hasDerivAt.const_sub t)
  have b := (a.mul a).add (h.sqRdiff hw).1.hasDerivAt
  change HasDerivAt (k.left t) _ w at b
  have hi : |t-k.β w| ≤ 2 := (minus (abs_le.mpr ht) (h.beta_small hw).le).trans (by norm_num)
  have hl : 1/10^41 ≤ k.left t w := by
    change _ ≤ (t-k.β w)*(t-k.β w)+k.sqR w
    linarith only [(h.sqR_range hw).1,sq_nonneg (t-k.β w)]
  have hu : |k.left t w| ≤ 5 := by
    have hs : |k.sqR w| ≤ 1 := abs_le.mpr ⟨by linarith only [(h.sqR_range hw).1],(h.sqR_range hw).2⟩
    exact (plus (prod hi hi) hs).trans (by norm_num)
  have hd : |deriv (k.left t) w| ≤ 1/10^27 := by
    rw [b.deriv]
    have hv : |-deriv k.β w| ≤ 1/10^31 := (abs_neg _).le.trans (h.β_size w hw).der
    exact (plus (plus (prod hv hi) (prod hi hv)) (h.sqRdiff hw).2).trans (by norm_num)
  exact ⟨Den.of_bounds (by positivity) (by positivity) b.differentiableAt hl (hd.trans (by norm_num)),
    hu,hd.trans (by norm_num)⟩

lemma right : Den 4 1 (k.right t) w ∧ Size 5 (k.right t) w := by
  have a := (((h.β_smooth.differentiable (by norm_num) w).hasDerivAt.mul_const t).const_add 1)
  have b := (a.mul a).add ((h.sqRdiff hw).1.hasDerivAt.mul_const (t*t))
  change HasDerivAt (k.right t) _ w at b
  have hm : |k.β w*t| ≤ 1/2 := (prod (h.β_size w hw).val (abs_le.mpr ht)).trans (by norm_num)
  have hi : |1+k.β w*t| ≤ 2 := (plus (by norm_num : |(1:ℝ)| ≤ 1) hm).trans (by norm_num)
  have hz : |t*t| ≤ 1 := (prod (abs_le.mpr ht) (abs_le.mpr ht)).trans (by norm_num)
  have hsq := h.sqR_range hw
  have hl : 1/4 ≤ k.right t w := by
    change _ ≤ (1+k.β w*t)*(1+k.β w*t)+k.sqR w*(t*t)
    have h₁ : 1/2 ≤ 1+k.β w*t := by linarith only [(abs_le.mp hm).1]
    have h₂ := mul_nonneg (le_trans (by positivity) hsq.1) (mul_self_nonneg t)
    nlinarith only [h₁,h₂]
  have hu : |k.right t w| ≤ 5 := by
    have hs : |k.sqR w| ≤ 1 := abs_le.mpr ⟨by linarith only [hsq.1],hsq.2⟩
    exact (plus (prod hi hi) (prod hs hz)).trans (by norm_num)
  have hd : |deriv (k.right t) w| ≤ 1/4 := by
    rw [b.deriv]
    have hv := prod (h.β_size w hw).der (abs_le.mpr ht)
    exact (plus (plus (prod hv hi) (prod hi hv)) (prod (h.sqRdiff hw).2 hz)).trans (by norm_num)
  exact ⟨Den.of_bounds (by positivity) (by positivity) b.differentiableAt hl hd,hu,hd.trans (by norm_num)⟩

end Label.Valid
end CertReal

end
end Full77
