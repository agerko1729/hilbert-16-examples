import Quartic77.Full.FORealPanel
import Quartic77.Full.FOScalar
import Quartic77.Model.Checks
import Quartic77.Model.Transfer

/-! Unshifted positive square-root coordinate for the twenty ordinary windows. -/
namespace Full77.Rescale
open Quartic77.Fixed CertReal Set
open Quartic77.Tangency (ordinary ordinaryWindow ordinary_domain)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

def interval := Icc (1/25:ℝ) 1
def label (x : ℝ) := H (x^2)
def size : ℝ := 1/10^320
def weight : ℝ := 1927451932986928812524068515392928 / 10^26
def normalized (f : ℝ → ℝ) (x : ℝ) := f (label x) / size
def Evidence : Prop := ∀ x ∈ interval,
  Close (1/10^10 + 1/10^6*x^20) (normalized period) (ordinary weight) x

theorem size_pos : 0 < size := by unfold size; positivity
theorem weight_lower : 3060000 ≤ weight := by norm_num [weight]
theorem scale_eq : 4*a^2 = 1/10^32 := by norm_num [a]

theorem range_window (i : Fin 20) :
    Icc (ordinaryWindow i).left (ordinaryWindow i).right ⊆ interval :=
  fun _ hx => ⟨(ordinary_domain i).1.le.trans hx.1,hx.2.trans (ordinary_domain i).2.le⟩

variable {x y z : ℝ}

theorem w_dom (hz : z ∈ interval) : z^2 ∈ dom := by
  obtain ⟨ha,hb⟩ := hz
  constructor <;> nlinarith only [ha,hb]

theorem H_has (u : ℝ) : HasDerivAt H (4*a^2) u := by
  simpa only [mul_one] using (hasDerivAt_id' u).const_mul (4*a^2)

theorem square_has (z : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by
  simpa using (hasDerivAt_id' z).pow 2

theorem label_has (z : ℝ) : HasDerivAt label (4*a^2*(2*z)) z :=
  (H_has (z^2)).comp z (square_has z)

theorem H_mem (hu : x ∈ dom) : H x ∈ Scalar.launch := by
  unfold H
  rw [scale_eq]
  constructor <;> linarith only [hu.1,hu.2]

theorem label_mem (hz : z ∈ interval) : label z ∈ Scalar.launch := H_mem (w_dom hz)

theorem label_lt (hx : x ∈ interval) (he : x < y) : label x < label y := by
  have hh : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  unfold label H
  exact mul_lt_mul_of_pos_left (by nlinarith only [hh,he])
    (mul_pos (by norm_num) (sq_pos_of_pos a_pos))

theorem label_coeff (hz : z ∈ interval) : |4*a^2*(2*z)| ≤ 2 := by
  rw [scale_eq,abs_le]
  constructor <;> linarith only [hz.1,hz.2]

theorem normalized_has {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (label z)) :
    HasDerivAt (normalized f) (deriv f (label z)*(4*a^2*(2*z))/size) z :=
  (hf.hasDerivAt.comp z (label_has z)).div_const size

theorem scaled_gap {u v k : ℝ} (h : |u-v| ≤ 1/10^350) (hk : |k| ≤ 2) :
    |(u*k)/size-(v*k)/size| ≤ 1/10^20 := by
  rw [show u*k/size-v*k/size = ((u-v)*k)/size by ring,
    abs_div,abs_mul,abs_of_pos size_pos]
  apply (div_le_iff₀ size_pos).mpr
  exact (mul_le_mul h hk (abs_nonneg k) (by positivity)).trans (by
    unfold size
    rw [show 350 = 30 + 320 by rfl,pow_add,← one_div_mul_one_div]
    have hm : (1:ℝ)/10^30*2 ≤ 1/10^20 := by norm_num
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hm (by positivity))

end
end Full77.Rescale
