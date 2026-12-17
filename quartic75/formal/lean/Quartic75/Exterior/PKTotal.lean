import Quartic75.Exterior.PKEvidence
import Quartic75.Exterior.PKCollect
import Quartic75.Exterior.PKTotalBase
import Quartic75.Exterior.PKPanel
import Quartic75.Exterior.PKWallCheck
import Quartic75.Exterior.PKReduction

/-! # Certifying a probe from the three panel sums and its integer score -/
namespace PKChord.Cert
open MidChord.Poly MidChord.Poly.Model
open LateChord.Cert (WallData)
noncomputable section
set_option autoImplicit false

variable {full : Bool} {wd : WallData} {b0 a0 sr0 sl0 jr0 jl0 j10 x y z i : ℤ}
  {digits mag n m k : ℕ}

private theorem budget (hg : mag+20 ≤ digits) : 4*10^19*(1/10^digits:ℝ) ≤ (1/2)/10^mag := by
  have he : (10:ℝ)^(mag+20) ≤ 10^digits := pow_le_pow_right₀ (by norm_num) hg
  rw [pow_add] at he
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he,show 0 ≤ (10:ℝ)^mag by positivity]

variable
  (P : Probe b0 a0 wd.a wd.b sr0 sl0 jr0 jl0 j10 digits)
  (hw : full = false → wd.Valid digits)
  (hp : Sum b0 a0 digits true n 0 sr0 S jr0 x)
  (hq : Sum b0 a0 digits full m sr0 sl0 jr0 jl0 y)
  (hr : Sum b0 a0 digits true k sl0 S jl0 j10 z)
  (hc : n+m+k ≤ 1000)
include P hw hp hq hr hc

theorem estimate_error :
    Anchor (ell b0) (val a0) (val wd.a) (val wd.b) (val sr0) (val sl0) (1/10^digits) ∧
    |estimate full b0 wd jr0 jl0 x y z - N full (ell b0)| ≤ 4*10^19*(1/10^digits) := by
  have hp' := hp.initial
  unfold Sum at hq hr
  rw [show val S = 1 from div_self Sp.ne'] at hr
  have hm := Panel.markers P.initial hp' hq hr hc
  have h := P.anchor hm.1 hm.2.1 hm.2.2
  refine ⟨h,?_⟩
  have he := Panel.error h hp' hq hr hc
  rw [N_eq full h.good]
  cases full
  · have hf := wall_error h (wd.panel (hw rfl)) hm.1 hm.2.1
    rw [mul_assoc,wd.int_eq] at hf
    simp only [estimate,Bool.false_eq_true,if_false] at he ⊢
    rw [add_sub_add_comm]
    exact (Cap75.Geom.plus he hf).trans_eq (by ring)
  · simp only [estimate,if_true,add_zero] at he ⊢
    linarith only [he,h.tol_pos]

/-- The three endpoint checks first establish the anchor and the
nearby genuine contacts. The positive score exceeds three halves of the
requested margin, enough to absorb all analytic errors. -/
theorem checked (hi : |i| = 1) (hg : mag+20 ≤ digits)
    (hs : 0 < score full b0 wd jr0 jl0 x y z i mag) :
    Evidence full b0 a0 wd.a wd.b sr0 sl0 digits mag i := by
  obtain ⟨h,he⟩ := estimate_error P hw hp hq hr hc
  have ha : 0 < Q (val wd.a) := Qp ⟨by linarith only [h.left.1],by linarith only [h.left.2]⟩
  have hb : 0 < Q (val wd.b) := Qp ⟨by linarith only [h.right.1],by linarith only [h.right.2]⟩
  have ht := signed_estimate P.ht ha hb hi hs
  have hu : |(i:ℝ)| = 1 := by exact_mod_cast hi
  have hv : |(i:ℝ)*estimate full b0 wd jr0 jl0 x y z - (i:ℝ)*N full (ell b0)| ≤ (1/2)/10^mag := by
    rw [← mul_sub,abs_mul,hu,one_mul]
    exact he.trans (budget hg)
  rw [show (3/2)/(10:ℝ)^mag = (3/2)*(1/10^mag) by ring] at ht
  rw [show (1/2)/(10:ℝ)^mag = (1/2)*(1/10^mag) by ring] at hv
  exact ⟨h,by linarith only [ht,(abs_le.mp hv).2]⟩

theorem signed (hi : |i| = 1) (hg : mag+20 ≤ digits)
    (hs : 0 < score full b0 wd jr0 jl0 x y z i mag) :
    1/10^mag < (i:ℝ)*N full (ell b0) :=
  (checked P hw hp hq hr hc hi hg hs).signed

#print axioms checked
end
end PKChord.Cert
