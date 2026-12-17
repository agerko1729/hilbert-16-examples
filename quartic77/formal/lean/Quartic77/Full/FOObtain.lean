import Quartic77.Full.FOReal
import Quartic77.Full.FOCount
import Quartic77.Full.FOCompare

namespace Full77.Rescale
open CertReal Filter Set
open scoped Topology
open MidChord.Poly (ev ev_der)
set_option autoImplicit false
noncomputable section

def curve (w : ℝ) := ev pCoeffs w/(bits:ℝ) + Real.pi*(Real.sqrt w*(ev vCoeffs w/(bits:ℝ)))
def pull (f : ℝ → ℝ) (x : ℝ) := f (x^2) / size
variable {x w : ℝ}

theorem curve_diff (hw : 0 < w) : DifferentiableAt ℝ curve w := by
  have hp := (ev_der pCoeffs w).differentiableAt
  have hv := (ev_der vCoeffs w).differentiableAt
  exact (hp.div_const _).add (((Real.hasDerivAt_sqrt hw.ne').differentiableAt.mul
    (hv.div_const _)).const_mul _)

theorem curve_eq (hx : 0 < x) : pull curve =ᶠ[𝓝 x] model := by
  filter_upwards [Ioi_mem_nhds hx] with u hu
  unfold pull curve model
  rw [Real.sqrt_sq (show 0 < u from hu).le]
  ring

theorem pull_has {f : ℝ → ℝ} (h : DifferentiableAt ℝ f (x^2)) :
    HasDerivAt (pull f) (deriv f (x^2)*(2*x)/size) x :=
  (h.hasDerivAt.comp (h := fun t : ℝ => t^2) x (square_has x)).div_const size

theorem rescaled {f g : ℝ → ℝ} (hx : x ∈ interval)
    (hf : DifferentiableAt ℝ f (x^2)) (hg : DifferentiableAt ℝ g (x^2))
    (h : Close (1/10^350) f g (x^2)) : Close (1/10^20) (pull f) (pull g) x := by
  constructor
  · simpa only [pull,mul_one] using scaled_gap h.val (by norm_num : |(1:ℝ)| ≤ 2)
  · rw [(pull_has hf).deriv,(pull_has hg).deriv]
    exact scaled_gap h.der (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)

theorem claim_evidence (c : Claim) : Evidence := by
  obtain ⟨T,k,h,hp,hv⟩ := c
  have he : value T k = curve := by
    funext w
    simp only [value,curve,bits,Int.cast_pow,Int.cast_ofNat,hp,hv]
  intro x hx
  have hs := h.correct (w_dom hx)
  rw [he] at hs
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hg := (rescale_control.period_diff (label_mem hx)).comp (x^2) (H_has _).differentiableAt
  obtain ⟨ha,hb⟩ := rescaled hx (curve_diff (sq_pos_of_pos hx')) hg hs
  rw [(curve_eq hx').self_of_nhds,abs_sub_comm] at ha
  rw [(curve_eq hx').deriv_eq,abs_sub_comm] at hb
  change |normalized period x - model x| ≤ _ at ha
  change |deriv (normalized period) x - deriv model x| ≤ _ at hb
  obtain ⟨h₁,h₂⟩ := model_gap hx
  have hn : 0 ≤ x^20 := by positivity
  constructor
  · linarith only [ha,h₁,hn,abs_sub_le (normalized period x) (model x)
      (Quartic77.Tangency.ordinary weight x)]
  · linarith only [hb,h₂,hn,abs_sub_le (deriv (normalized period) x) (deriv model x)
      (deriv (Quartic77.Tangency.ordinary weight) x)]

end
end Full77.Rescale
