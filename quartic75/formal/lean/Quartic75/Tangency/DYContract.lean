import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Solving Y(r) = r F(Y(r)) on an explicit complex disk

Cauchy's estimate and the contraction theorem give existence, uniqueness
and a uniform Lipschitz bound. Differentiability follows by inverting
the map z ↦ z / F(z) locally at each solution.
-/

namespace ChordFormula.ComplexInverse
open Filter Set Metric
open scoped Topology
noncomputable section

structure Bounds (F : ℂ → ℂ) : Prop where
  diff : ∀ {z : ℂ}, ‖z‖ < 2/1000 → DifferentiableAt ℂ F z
  bound : ∀ {z : ℂ}, ‖z‖ < 2/1000 → ‖F z‖ ≤ 2
  nonzero : F 0 ≠ 0
  real : ∀ {x : ℝ}, |x| < 2/1000 → (F (x:ℂ)).im = 0

namespace Bounds
variable {F : ℂ → ℂ} (h : Bounds F) {r z x y : ℂ}

private def disk := closedBall (0:ℂ) (5/10000)
private theorem in_disk : z ∈ disk ↔ ‖z‖ ≤ 5/10000 := by simp [disk]
private theorem disk_small (hz : z ∈ disk) : ‖z‖ < 2/1000 :=
  lt_of_le_of_lt (in_disk.mp hz) (by norm_num)

theorem derivative (h : Bounds F) (hz : ‖z‖ ≤ 5/10000) : ‖deriv F z‖ ≤ 2000 := by
  have hb {u : ℂ} (hu : u ∈ closedBall z (1/1000)) : ‖u‖ < 2/1000 := by
    rw [mem_closedBall, dist_eq_norm] at hu
    linarith only [hz, hu, norm_sub_norm_le u z]
  have hd : DifferentiableOn ℂ F (closedBall z (1/1000)) :=
    fun _ hu => (h.diff (hb hu)).differentiableWithinAt
  have hm : ∀ u ∈ sphere z (1/1000), ‖F u‖ ≤ 2 :=
    fun _ hu => h.bound (hb (sphere_subset_closedBall hu))
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (hd.diffContOnCl_ball subset_rfl) hm).trans (by norm_num)

private theorem contract (h : Bounds F) (hr : ‖r‖ < 2/10000)
    (hx : x ∈ disk) (hy : y ∈ disk) :
    ‖r*F x - r*F y‖ ≤ (1/2) * ‖x-y‖ := by
  have hc : Convex ℝ disk := convex_closedBall _ _
  have he := hc.norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => h.diff (disk_small hz)) (fun _ hz => h.derivative (in_disk.mp hz)) hy hx
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ (2/10000) * (2000 * ‖x-y‖) := mul_le_mul hr.le he (norm_nonneg _) (by norm_num)
    _ ≤ _ := by linarith only [norm_nonneg (x-y)]

private theorem maps (h : Bounds F) (hr : ‖r‖ < 2/10000) :
    MapsTo (fun x => r*F x) disk disk := by
  intro u hu
  rw [in_disk, norm_mul]
  exact (mul_le_mul hr.le (h.bound (disk_small hu)) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

/-- The same proof applies on the real diameter, to obtain reality
of the complex solution without any Schwarz reflection argument. -/
private theorem fixed (h : Bounds F) (hr : ‖r‖ < 2/10000) {s : Set ℂ}
    (hs : IsClosed s) (h0 : (0:ℂ) ∈ s) (hd : s ⊆ disk)
    (hm : MapsTo (fun x => r*F x) s s) : ∃ y ∈ s, y = r*F y := by
  have hc : ContractingWith (1/2) (hm.restrict _ s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (r*F x) (r*F y) ≤ (↑(1/2:NNReal):ℝ) * dist (x:ℂ) (y:ℂ)
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      using h.contract hr (hd x.2) (hd y.2)
  obtain ⟨y,hy,he,_⟩ := ContractingWith.exists_fixedPoint' hs.isComplete hm hc h0 (edist_ne_top _ _)
  exact ⟨y,hy,he.symm⟩

private theorem exists_sol (h : Bounds F) (hr : ‖r‖ < 2/10000) : ∃ y ∈ disk, y = r*F y :=
  h.fixed hr isClosed_closedBall (in_disk.mpr (by norm_num)) subset_rfl (h.maps hr)

def solution (r : ℂ) : ℂ :=
  if hr : ‖r‖ < 2/10000 then (h.exists_sol hr).choose else 0

private theorem spec (hr : ‖r‖ < 2/10000) :
    h.solution r ∈ disk ∧ h.solution r = r*F (h.solution r) := by
  rw [solution, dif_pos hr]
  exact (h.exists_sol hr).choose_spec

theorem equation (hr : ‖r‖ < 2/10000) : h.solution r = r*F (h.solution r) := (h.spec hr).2

theorem sol_bound (hr : ‖r‖ < 2/10000) : ‖h.solution r‖ ≤ 2*‖r‖ := by
  rw [h.equation hr, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bound (disk_small (h.spec hr).1)) (norm_nonneg _)

theorem unique (hr : ‖r‖ < 2/10000) (hy : ‖y‖ ≤ 5/10000) (he : y = r*F y) :
    y = h.solution r := by
  have ht := h.contract hr (in_disk.mpr hy) (h.spec hr).1
  rw [← he, ← h.equation hr] at ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith only [ht, norm_nonneg (y-h.solution r)]

theorem sol_real {r : ℝ} (hr : |r| < 2/10000) : (h.solution r).im = 0 := by
  have hr' : ‖(r:ℂ)‖ < 2/10000 := by simpa using hr
  let s := disk ∩ {y : ℂ | y.im = 0}
  have hc : IsClosed s := isClosed_closedBall.inter
    (isClosed_eq Complex.continuous_im continuous_const)
  have hm : MapsTo (fun x => (r:ℂ)*F x) s s := by
    rintro y ⟨hy,hi⟩
    have he : y = (y.re:ℂ) := Complex.ext rfl hi
    have hsm := (Complex.abs_re_le_norm y).trans_lt (disk_small hy)
    refine ⟨h.maps hr' hy, ?_⟩
    change ((r:ℂ)*F y).im = 0
    rw [he, Complex.mul_im, Complex.ofReal_im, h.real hsm]
    ring
  obtain ⟨y,hy,he⟩ := h.fixed hr' hc ⟨in_disk.mpr (by norm_num), rfl⟩ inter_subset_left hm
  rw [← h.unique hr' (in_disk.mp hy.1) he]
  exact hy.2

private theorem sol_lip (hx : ‖x‖ < 2/10000) (hy : ‖y‖ < 2/10000) :
    ‖h.solution x - h.solution y‖ ≤ 4 * ‖x-y‖ := by
  have h1 := h.contract hx (h.spec hx).1 (h.spec hy).1
  have h2 : ‖x*F (h.solution y) - y*F (h.solution y)‖ ≤ 2*‖x-y‖ := by
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.bound (disk_small (h.spec hy).1)) (norm_nonneg _)
  have h3 := dist_triangle (h.solution x) (x*F (h.solution y)) (h.solution y)
  simp only [dist_eq_norm] at h3
  rw [← h.equation hx] at h1
  rw [← h.equation hy] at h2
  linarith only [h1,h2,h3]

private theorem local_radius (hr : ‖r‖ < 2/10000) : ∀ᶠ z in 𝓝 r, ‖z‖ < 2/10000 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hr)

private theorem sol_cont (hr : ‖r‖ < 2/10000) : ContinuousAt h.solution r := by
  have hl : LipschitzOnWith 4 h.solution {z | ‖z‖ < 2/10000} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using h.sol_lip hx hy
  exact (hl.continuousOn r hr).continuousAt (local_radius hr)

private theorem nonzero_at (hr : ‖r‖ < 2/10000) : F (h.solution r) ≠ 0 := by
  intro he
  have hz := h.equation hr
  rw [he, mul_zero] at hz
  exact h.nonzero (hz ▸ he)

theorem sol_diff (hr : ‖r‖ < 2/10000) : DifferentiableAt ℂ h.solution r := by
  let g := fun y : ℂ => y/F y
  have hi : ∀ᶠ z in 𝓝 r, g (h.solution z) = z := by
    filter_upwards [local_radius hr] with z hz
    exact (div_eq_iff (h.nonzero_at hz)).mpr (h.equation hz)
  let y := h.solution r
  have hy : y ∈ disk := (h.spec hr).1
  have hf : F y ≠ 0 := h.nonzero_at hr
  have hd := (h.diff (disk_small hy)).hasDerivAt
  have hg : HasDerivAt g ((1 * F y - y * deriv F y) / (F y)^2) (h.solution r) :=
    (hasDerivAt_id' y).div hd hf
  have hm : ‖r * deriv F y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul hr.le (h.derivative (in_disk.mp hy)) (norm_nonneg _) (by norm_num)).trans_lt
      (by norm_num)
  have hs : 1 - r * deriv F y ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hm
    exact (lt_irrefl _ hm)
  have he : 1 * F y - y * deriv F y = F y * (1 - r * deriv F y) := by
    have hy' : y = r * F y := h.equation hr
    linear_combination -deriv F y * hy'
  have hn : (1 * F y - y * deriv F y) / (F y)^2 ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hf hs) (pow_ne_zero _ hf)
  exact (HasDerivAt.of_local_left_inverse (h.sol_cont hr) hg hn hi).differentiableAt

theorem sol_analytic (hr : ‖r‖ < 2/10000) : AnalyticAt ℂ h.solution r :=
  DifferentiableOn.analyticAt (s := {z | ‖z‖ < 2/10000})
    (fun _ hz => (h.sol_diff hz).differentiableWithinAt) (local_radius hr)

theorem sol_deriv_bound (hr : ‖r‖ < 2/10000) : ‖deriv h.solution r‖ ≤ 4 :=
  norm_deriv_le_of_lip' (by norm_num) ((local_radius hr).mono fun _ hz => h.sol_lip hz hr)

end Bounds
end
end ChordFormula.ComplexInverse
