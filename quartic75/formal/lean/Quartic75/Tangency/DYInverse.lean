import Quartic75.Tangency.DYContract
import Quartic75.Tangency.DYComplexWall
import Quartic75.Tangency.DYChange

/-!
# Quantitative inversion at the fixed quartic's wall tangency

On the disk of radius 0.0002 we invert the complex height parameter.
The real restriction gives the signed abscissas of the contacts and
a change of variables in the real contour integral on this whole disk's
real diameter. The local inverse used for the Taylor calculation has
the same germ.
-/

namespace ChordFormula.ComplexInverse
open Dyadic Quartic75 Filter Set MeasureTheory
open scoped Topology
noncomputable section

private theorem wall_bounds : Bounds ComplexWall.F := by
  refine ⟨fun {_} h => ComplexWall.F_diff h, fun {_} h => ComplexWall.F_bound h, ?_, ?_⟩
  · have h := ComplexWall.F_real (y := 0) (by norm_num)
    rw [Complex.ofReal_zero] at h
    rw [h]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (RealWall.root_pos 0).ne')
  · intro x hx
    rw [ComplexWall.F_real hx, Complex.ofReal_im]

def Y := wall_bounds.solution
def realY (r : ℝ) := (Y (r:ℂ)).re

variable {z : ℂ} {r v : ℝ}

theorem Y_equation (hz : ‖z‖ < 2/10000) : Y z = z * ComplexWall.F (Y z) :=
  wall_bounds.equation hz

theorem Y_unique (hz : ‖z‖ < 2/10000) {y : ℂ} (hy : ‖y‖ ≤ 5/10000)
    (he : y = z * ComplexWall.F y) : y = Y z :=
  wall_bounds.unique hz hy he

theorem Y_zero : Y 0 = 0 := by rw [Y_equation (by norm_num), zero_mul]

theorem Y_bound (hz : ‖z‖ < 2/10000) : ‖Y z‖ ≤ 2*‖z‖ :=
  wall_bounds.sol_bound hz

theorem Y_diff (hz : ‖z‖ < 2/10000) : DifferentiableAt ℂ Y z :=
  wall_bounds.sol_diff hz

theorem Y_analytic (hz : ‖z‖ < 2/10000) : AnalyticAt ℂ Y z :=
  wall_bounds.sol_analytic hz

theorem Y_deriv_bound_four (hz : ‖z‖ < 2/10000) : ‖deriv Y z‖ ≤ 4 :=
  wall_bounds.sol_deriv_bound hz

theorem Y_deriv_bound (hz : ‖z‖ < 2/10000) : ‖deriv Y z‖ ≤ 10 :=
  (Y_deriv_bound_four hz).trans (by norm_num)

theorem Y_deriv_equation (hz : ‖z‖ < 2/10000) :
    deriv Y z * (1 - z * deriv ComplexWall.F (Y z)) = ComplexWall.F (Y z) := by
  have hy : ‖Y z‖ < 2/1000 := by linarith only [Y_bound hz,hz]
  have hc : ∀ᶠ s in 𝓝 z, ‖s‖ < 2/10000 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
  have he : Y =ᶠ[𝓝 z] fun s => s*ComplexWall.F (Y s) := hc.mono fun _ hs => Y_equation hs
  have hd := (Y_diff hz).hasDerivAt
  have hf := (ComplexWall.F_diff hy).hasDerivAt.comp z hd
  have h := hd.unique (((hasDerivAt_id' z).mul hf).congr_of_eventuallyEq he)
  simp only [Function.comp_apply] at h
  linear_combination h

private theorem norm_real (hr : |r| < 2/10000) : ‖(r:ℂ)‖ < 2/10000 := by simpa using hr

private theorem near_real (hr : |r| < 2/10000) : ∀ᶠ x in 𝓝 r, |x| < 2/10000 :=
  continuous_abs.continuousAt.eventually (gt_mem_nhds hr)

theorem Y_real (hr : |r| < 2/10000) : Y (r:ℂ) = (realY r:ℂ) :=
  Complex.ext rfl (wall_bounds.sol_real hr)

theorem realY_zero : realY 0 = 0 := by simp [realY, Y_zero]

theorem realY_bound (hr : |r| < 2/10000) : |realY r| ≤ 2*|r| := by
  simpa only [Y_real hr, Complex.norm_real, Real.norm_eq_abs] using Y_bound (norm_real hr)

theorem realY_small (hr : |r| < 2/10000) : |realY r| < 2/1000 := by
  linarith only [realY_bound hr,hr]

theorem realY_deriv (hr : |r| < 2/10000) :
    HasDerivAt realY (deriv Y (r:ℂ)).re r :=
  (Y_diff (norm_real hr)).hasDerivAt.real_of_complex

theorem Y_deriv_real (hr : |r| < 2/10000) : deriv Y (r:ℂ) = ((deriv realY r:ℝ):ℂ) := by
  have hi : (fun s : ℝ => Y (s:ℂ)) =ᶠ[𝓝 r] fun s => (realY s:ℂ) :=
    (near_real hr).mono (fun _ hs => Y_real hs)
  exact (Y_diff (norm_real hr)).hasDerivAt.comp_ofReal.unique
    (((realY_deriv hr).differentiableAt.hasDerivAt.ofReal_comp).congr_of_eventuallyEq hi)

theorem realY_analytic (hr : |r| < 2/10000) : AnalyticAt ℝ realY r := by
  have hy : AnalyticAt ℝ Y (r:ℂ) := (Y_analytic (norm_real hr)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hy.comp (Complex.ofRealCLM.analyticAt r))

theorem realY_equation (hr : |r| < 2/10000) :
    realY r = r * (RealWall.root (realY r))⁻¹ := by
  have h := Y_equation (norm_real hr)
  rw [Y_real hr, ComplexWall.F_real (realY_small hr), ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem parameter_realY (hr : |r| < 2/10000) : RealWall.parameter (realY r) = r := by
  have h := realY_equation hr
  rw [← div_eq_mul_inv] at h
  exact (eq_div_iff (RealWall.root_pos _).ne').mp h

theorem realY_parameter {y : ℝ} (hy : |y| ≤ 5/10000) (hr : |RealWall.parameter y| < 2/10000) :
    realY (RealWall.parameter y) = y := by
  have he : (y:ℂ) = (RealWall.parameter y:ℂ) * ComplexWall.F (y:ℂ) := by
    rw [ComplexWall.F_real (lt_of_le_of_lt hy (by norm_num)), ← Complex.ofReal_mul,
      RealWall.parameter, _root_.mul_assoc, mul_inv_cancel₀ (RealWall.root_pos _).ne',
      _root_.mul_one]
  have hd : ‖(y:ℂ)‖ ≤ 5/10000 := by simpa using hy
  have hh := Y_unique (norm_real hr) hd he
  rw [Y_real hr] at hh
  exact Complex.ofReal_injective hh.symm

theorem realY_deriv_pos (hr : |r| < 2/10000) : 0 < deriv realY r := by
  have hz := norm_real hr
  have hy : ‖Y (r:ℂ)‖ ≤ 5/10000 := by linarith only [Y_bound hz,hz]
  let d := 1 - (r:ℂ) * deriv ComplexWall.F (Y r)
  have hd : 0 < d.re := by
    have hn : ‖(r:ℂ) * deriv ComplexWall.F (Y r)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul hz.le (wall_bounds.derivative hy) (norm_nonneg _) (by norm_num)).trans_lt
        (by norm_num)
    unfold d
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    exact (Complex.re_le_norm _).trans_lt hn
  have he : deriv Y (r:ℂ) * d = ComplexWall.F (Y (r:ℂ)) := Y_deriv_equation hz
  rw [Y_deriv_real hr, Y_real hr, ComplexWall.F_real (realY_small hr)] at he
  have hh := congrArg Complex.re he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  apply pos_of_mul_pos_left _ hd.le
  rw [hh]
  exact inv_pos.mpr (RealWall.root_pos _)

theorem height_realY (hr : |r| < 2/10000) : RealWall.height (realY r) = Chart.T - r^2 := by
  have hs := realY_small hr
  rw [ComplexWall.F_height hs, ComplexWall.F_real hs, Complex.ofReal_re, div_inv_eq_mul,
    ← RealWall.parameter, parameter_realY hr]

theorem realY_near : realY =ᶠ[𝓝 0] RealWall.inverse := by
  have h0 : |(0:ℝ)| < 2/10000 := by norm_num
  have hc : Tendsto realY (𝓝 0) (𝓝 0) := by
    simpa only [realY_zero] using (realY_deriv h0).continuousAt.tendsto
  filter_upwards [near_real h0, hc.eventually RealWall.left_inverse] with r hr h
  rw [parameter_realY hr] at h
  exact h.symm

/-! ## Change of variables on the real diameter -/

def point (r : ℝ) := Contact.xi + realY r
def I (r s : ℝ) := ChordForm.integrand (point r) s * deriv realY r

theorem I_near : ∀ᶠ r in 𝓝 (0:ℝ), ∀ s, I r s = ChordForm.I r s := by
  filter_upwards [realY_near, realY_near.deriv] with r h hd s
  simp only [I, point, ChordForm.I, ChordForm.wallPoint, h, hd]

theorem point_range (hr : |r| < 2/10000) : point r ∈ Ioo (0:ℝ) (1/100) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (realY_bound hr)
  unfold point
  constructor <;> linarith only [hl,hu,hr,ChordForm.xi_range.1,ChordForm.xi_range.2]

theorem point_deriv (hr : |r| < 2/10000) : HasDerivAt point (deriv realY r) r :=
  (realY_deriv hr).differentiableAt.hasDerivAt.const_add _

theorem point_height (hr : |r| < 2/10000) :
    Contact.height (point r) = Chart.T - r^2 := height_realY hr

theorem point_offset (hr : |r| < 2/10000) (v : ℝ) :
    ChordForm.offset v (point r) = v^2 - r^2 := by
  rw [ChordForm.offset, point_height hr, Chord.energy]
  ring

theorem contacts (hv : 0 < v) (hv' : v < 2/10000) :
    ChordForm.Contacts v (point (-v)) (point v) := by
  have hr : |v| < 2/10000 := by rwa [abs_of_pos hv]
  have hl : |-v| < 2/10000 := by rwa [abs_neg]
  refine ⟨(point_range hl).1, ?_, ?_, (point_range hr).2, ?_, point_height hr⟩
  · apply add_lt_of_neg_right
    rw [realY_equation hl]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hv) (inv_pos.mpr (RealWall.root_pos _))
  · apply lt_add_of_pos_right
    rw [realY_equation hr]
    exact mul_pos hv (inv_pos.mpr (RealWall.root_pos _))
  · simpa only [Chord.energy, neg_sq] using point_height hl

private theorem segment (hv : |v| < 2/10000) (hr : r ∈ uIcc (-v) v) : |r| < 2/10000 := by
  apply lt_of_le_of_lt _ hv
  apply abs_le.mpr
  rcases mem_uIcc.mp hr with h | h <;>
    constructor <;> linarith only [h.1,h.2,le_abs_self v,neg_le_abs v]

private theorem positive_change (hv : 0 < v) (hv' : v < 2/10000) :
    ChordForm.chord v = ∫ r in -v..v, I r (v^2-r^2) := by
  have h : |v| < 2/10000 := by rwa [abs_of_pos hv]
  rw [ChordForm.chord_reduced hv (by linarith only [hv']) (contacts hv hv')]
  have hd : ContinuousOn (deriv realY) (uIcc (-v) v) :=
    fun _ hr => (realY_analytic (segment h hr)).deriv.continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x => ChordForm.integrand x (ChordForm.offset v x))
      (point '' uIcc (-v) v) := by
    rintro _ ⟨r,hr,rfl⟩
    exact (ChordForm.wall_cont (v := v)
      (Ioo_subset_Icc_self (point_range (segment h hr)))).2.continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun r hr => point_deriv (segment h hr)) hd hg]
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [Function.comp_apply, I, point_offset (segment h hr)]

theorem chord_change (hv : |v| < 2/10000) :
    ChordForm.chord v = ∫ r in -v..v, I r (v^2-r^2) := by
  rcases lt_trichotomy v 0 with hn | rfl | hp
  · have he := positive_change (neg_pos.mpr hn) ((neg_le_abs v).trans_lt hv)
    rw [ChordForm.chord_neg, neg_neg, neg_sq, intervalIntegral.integral_symm (-v) v] at he
    exact neg_inj.mp he
  · simp [ChordForm.chord_zero]
  · exact positive_change hp ((le_abs_self v).trans_lt hv)

theorem change_continuous (hv : |v| < 2/10000) :
    ContinuousOn (fun r => I r (v^2-r^2)) (uIcc (-v) v) := by
  have hc : ContinuousOn
      (fun r => ChordForm.integrand (point r) (ChordForm.offset v (point r)) * deriv realY r)
      (uIcc (-v) v) := by
    intro r hr
    have h := segment hv hr
    have hg := (ChordForm.wall_cont (v := v) (Ioo_subset_Icc_self (point_range h))).2
    exact ((hg.comp (point_deriv h).continuousAt).mul
      (realY_analytic h).deriv.continuousAt).continuousWithinAt
  apply hc.congr
  intro r hr
  simp only [I, point_offset (segment hv hr)]


end
end ChordFormula.ComplexInverse
