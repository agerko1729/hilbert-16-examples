import Quartic75.Late.LLTotalBase
import Quartic75.Deep.DPPanel
import Quartic75.Deep.DPWallCheck
import Quartic75.Deep.DPReduction

/-! # A signed bound for the scaled central return test at a probe -/
namespace DeepChord.Cert
open LateChord.Cert (WallData estimate score tauR ell signed_estimate)
open MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false

variable {r0 sa sb ja jb symTot singleTot i : ℤ} {wd : WallData} {digits mag n m : ℕ}

theorem estimate_error
    (h : Anchor (ell r0) (val wd.a) (val wd.b) (val sa) (val sb) (1/10^digits))
    (hw : wd.Valid digits)
    (hp : ASum (ell r0) (1/10^digits) true n 0 (val sa) 1 (val ja) (val symTot))
    (hq : ASum (ell r0) (1/10^digits) false m (val sa) (val sb) (val ja) (val jb) (val singleTot))
    (hc : n+m ≤ 1000) :
    |estimate r0 wd ja jb symTot singleTot - N (ell r0)| ≤ 2*10^11*(1/10^digits) := by
  have hm := panel_markers hp hq hc h.tol_pos.le (by linarith only [h.upper.2])
  have he := panel_error hp hq hc h
  have hf := wall_error h (wd.panel hw) hm.1 hm.2
  rw [mul_assoc, wd.int_eq] at hf
  rw [estimate, N_eq h.good, abs_le]
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  constructor <;> linarith only [he₁,he₂,hf₁,hf₂]

private theorem budget (hg : mag+12 ≤ digits) : 2*10^11*(1/10^digits:ℝ) ≤ 1/10^mag := by
  have he : (10:ℝ)^(mag+12) ≤ 10^digits := pow_le_pow_right₀ (by norm_num) hg
  rw [pow_add] at he
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he, show 0 ≤ (10:ℝ)^mag by positivity]

/-- A probe and its two panel sums determine the sign of N once
the integer score is positive. Twelve extra decimal places suffice
to absorb the analytic error of both contour pieces. -/
theorem signed (ht : 0 < tauR r0)
    (h : Anchor (ell r0) (val wd.a) (val wd.b) (val sa) (val sb) (1/10^digits))
    (hw : wd.Valid digits)
    (hp : ASum (ell r0) (1/10^digits) true n 0 (val sa) 1 (val ja) (val symTot))
    (hq : ASum (ell r0) (1/10^digits) false m (val sa) (val sb) (val ja) (val jb) (val singleTot))
    (hc : n+m ≤ 1000) (hi : |i| = 1) (hg : mag+12 ≤ digits)
    (hs : 0 < score r0 wd ja jb symTot singleTot i mag) :
    1/10^mag < (i:ℝ)*N (ell r0) := by
  have ha : 0 < Q (val wd.a) :=
    lt_of_lt_of_le (by norm_num) (Q_both (h.left_box (Anchor.box_mem h.tol_pos _)).2.1).1
  have hb : 0 < Q (val wd.b) :=
    lt_of_lt_of_le (by norm_num) (Q_both (h.right_box (Anchor.box_mem h.tol_pos _)).2.1).1
  have he := signed_estimate ht ha hb hi hs
  have hu : |(i:ℝ)| = 1 := by exact_mod_cast hi
  have hv : |(i:ℝ)*estimate r0 wd ja jb symTot singleTot - (i:ℝ)*N (ell r0)| ≤ 1/10^mag := by
    rw [← mul_sub, abs_mul, hu, one_mul]
    exact (estimate_error h hw hp hq hc).trans (budget hg)
  rw [show 2/(10:ℝ)^mag = 2*(1/10^mag) by ring] at he
  linarith only [he,(abs_le.mp hv).2]

#print axioms estimate_error
#print axioms signed

end
end DeepChord.Cert
