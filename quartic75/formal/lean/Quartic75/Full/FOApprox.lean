import Quartic75.Full.FOChebValues
import Quartic75.Full.FOScalar

/-! # Rescaling the nominal full-oval period and its derivative -/
namespace Full75.Rescale
open Quartic75 CertReal Set Filter
open scoped Topology
open MidChord.Poly (P ev ev_der)
set_option autoImplicit false
noncomputable section

def Claim : Prop :=
  ∃ (T : Tree) (k : Label), Valid T k ∧
    (∀ w, T.score w = ev pCoeffs w/(2^2240:ℝ)) ∧ (∀ w, k.V w = ev vCoeffs w/(2^2240:ℝ))

def curve (p v : P) (d : ℤ) (w : ℝ) :=
  ev p w/(d:ℝ) + Real.pi*(Real.sqrt w*(ev v w/(d:ℝ)))

def Evidence : Prop :=
  ∃ (p v : P) (d : ℤ), OK p v d ∧ ∀ w ∈ dom,
    Close (1/10^350) (curve p v d) (fun w => period (H w)) w

def w (z : ℝ) := (shift z)^2
def label (z : ℝ) := H (w z)
def reparam (f : ℝ → ℝ) (z : ℝ) := -f (w z)/size
def normalized (f : ℝ → ℝ) (z : ℝ) := -f (label z)/size

variable {p v : P} {d : ℤ} {z u : ℝ}

theorem w_has (z : ℝ) : HasDerivAt w (shift z) z := by
  apply ((shift_has z).pow 2).congr_deriv
  norm_num
  ring

theorem w_dom (hz : |z| ≤ 999/1000) : w z ∈ dom := by
  obtain ⟨ha,hb⟩ := shift_range hz
  unfold dom w
  constructor <;> nlinarith only [ha,hb]

theorem H_has (u : ℝ) : HasDerivAt H (4*a^2) u := by
  simpa only [mul_one] using (hasDerivAt_id' u).const_mul (4*a^2)

theorem label_has (z : ℝ) : HasDerivAt label (4*a^2*shift z) z := (H_has (w z)).comp z (w_has z)

theorem H_mem (hu : u ∈ dom) : H u ∈ Scalar.launch := by
  have hl : 4/10^44 ≤ 4*a^2 := by nlinarith only [a_bounds.1]
  have hr : 4*a^2 ≤ 36/10^44 := by nlinarith only [a_bounds.1,a_bounds.2]
  have he : 0 ≤ u := (le_trans (by norm_num) hu.1)
  have hp := mul_le_mul hl hu.1 (by norm_num) (show 0 ≤ 4*a^2 by positivity)
  have hq := mul_le_mul hr hu.2 he (by norm_num)
  unfold H
  constructor <;> linarith only [hp,hq]

theorem label_mem (hz : |z| ≤ 999/1000) : label z ∈ Scalar.launch := H_mem (w_dom hz)

theorem label_lt {y : ℝ} (hz : |z| ≤ 999/1000) (he : z < y) : label z < label y := by
  have h : 0 < shift z := lt_of_lt_of_le (by norm_num) (shift_range hz).1
  have k : shift z < shift y := by unfold shift; linarith only [he]
  unfold label H w
  exact mul_lt_mul_of_pos_left (by nlinarith only [h,k]) (mul_pos (by norm_num) (sq_pos_of_pos a_pos))

private theorem scaled_error : (1/10^350:ℝ)/size ≤ 1/1000000 := by
  apply (div_le_iff₀ size_pos).mpr
  rw [show 350 = 6+344 by rfl,pow_add,← one_div_mul_one_div,
    show (10:ℝ)^6 = 1000000 by norm_num]
  exact mul_le_mul_of_nonneg_left size_lower.le (by norm_num)

theorem reparam_has {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (w z)) :
    HasDerivAt (reparam f) (-(deriv f (w z)*shift z)/size) z :=
  (((hf.hasDerivAt.comp z (w_has z)).neg).div_const size)

theorem normalized_has {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (label z)) :
    HasDerivAt (normalized f) (-(deriv f (label z)*(4*a^2*shift z))/size) z :=
  (((hf.hasDerivAt.comp z (label_has z)).neg).div_const size)

theorem scaled_gap {u v a : ℝ} (h : |u-v| ≤ 1/10^350) (ha : |a| ≤ 1) :
    |-(u*a)/size - (-(v*a)/size)| ≤ 1/1000000 := by
  rw [show -(u*a)/size - (-(v*a)/size) = -((u-v)*a)/size by ring,
    abs_div,abs_neg,abs_mul,abs_of_pos size_pos]
  exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) ha).trans h)
    size_pos.le).trans scaled_error

theorem shift_abs (hz : |z| ≤ 999/1000) : |shift z| ≤ 1 := by
  rw [abs_of_nonneg ((le_trans (by norm_num) (shift_range hz).1))]
  exact (shift_range hz).2

private theorem reparam_gap {f g : ℝ → ℝ} (hz : |z| ≤ 999/1000)
    (hf : DifferentiableAt ℝ f (w z)) (hg : DifferentiableAt ℝ g (w z))
    (h : Close (1/10^350) f g (w z)) : Close (1/1000000) (reparam f) (reparam g) z := by
  constructor
  · simpa only [reparam,mul_one] using scaled_gap h.val (by norm_num : |(1:ℝ)| ≤ 1)
  · rw [(reparam_has hf).deriv,(reparam_has hg).deriv]
    exact scaled_gap h.der (shift_abs hz)

private theorem curve_diff (hu : 0 < u) : DifferentiableAt ℝ (curve p v d) u := by
  have hp := (ev_der p u).differentiableAt
  have hv := (ev_der v u).differentiableAt
  exact (hp.div_const _).add (((Real.hasDerivAt_sqrt hu.ne').differentiableAt.mul
    (hv.div_const _)).const_mul _)

private theorem curve_match (hz : |z| ≤ 999/1000) :
    reparam (curve p v d) =ᶠ[𝓝 z] model p v d := by
  have hu : 0 < shift z := lt_of_lt_of_le (by norm_num) (shift_range hz).1
  filter_upwards [(shift_has z).continuousAt.eventually (lt_mem_nhds hu)] with y hy
  unfold reparam curve w model raw
  rw [Real.sqrt_sq hy.le]
  ring

theorem Evidence.close (h : Evidence) (hz : |z| ≤ 999/1000)
    (hd : DifferentiableAt ℝ period (label z)) :
    Close (1/500000) (normalized period) Cheb.T16 z := by
  obtain ⟨p,v,d,ok,hp⟩ := h
  have hw := w_dom hz
  have hu : 0 < w z := lt_of_lt_of_le (by norm_num) hw.1
  have hg := hd.comp (w z) (H_has (w z)).differentiableAt
  obtain ⟨ha,hb⟩ := reparam_gap hz (curve_diff hu) hg (hp _ hw)
  have he := curve_match (p:=p) (v:=v) (d:=d) hz
  rw [he.self_of_nhds,abs_sub_comm] at ha
  rw [he.deriv_eq,abs_sub_comm] at hb
  change |normalized period z-model p v d z| ≤ _ at ha
  change |deriv (normalized period) z-deriv (model p v d) z| ≤ _ at hb
  have hc := ok.close hz
  constructor
  · linarith only [ha,hc.val,abs_sub_le (normalized period z) (model p v d z) (Cheb.T16 z)]
  · linarith only [hb,hc.der,abs_sub_le (deriv (normalized period) z) (deriv (model p v d) z) (deriv Cheb.T16 z)]

#print axioms Evidence.close
end
end Full75.Rescale
