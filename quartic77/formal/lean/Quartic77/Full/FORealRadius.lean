import Quartic77.Full.FORealPropagate

/-! # Recovery of the radius and its level derivative from the energy error -/
namespace Full77.CertReal
open Quartic77.Fixed Set Filter Function Full77.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600
variable {T : Tree} {P : Box} {k : Label} {t j w : ℝ}

private theorem truth (ht : t ∈ span) (hw : w ∈ dom) :
    -radial t (lam t w)*deriv (lam t) w = 4*a^2 := by
  have he : (fun z => potential t (lam t z)) =ᶠ[𝓝 w] (fun z => Chart.T+H z) := by
    filter_upwards [H_event (H_strip hw)] with z hz
    exact potential_true t (strip_band hz)
  have hd : DifferentiableAt ℝ (lam t) w :=
    diffH ((rat_good.lam_smooth t (H_band (dom_wide hw))).of_le (by norm_num))
  exact ((true_safe ht (dom_wide hw)).val_der.comp w hd.hasDerivAt).unique
    (((H_der w).const_add Chart.T).congr_of_eventuallyEq he)

private theorem recover {x y u v d : ℝ} (hy : 1/25 ≤ y) (hu : |u| ≤ 1)
    (hs : |x-y| ≤ 5*10^7*tol) (hd : |d| ≤ 10^5*tol) (he : d = -x*u+y*v) :
    |u-v| ≤ 1/10^550 := by
  have hl : y*|u-v| ≤ 10^5*tol+5*10^7*tol := by
    rw [← abs_of_nonneg (show 0 ≤ y by linarith only [hy]),← abs_mul,
      show y*(u-v)=-(d+(x-y)*u) by rw [he]; ring,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add hd ((prod hs hu).trans_eq (mul_one _)))
  have ha := mul_le_mul_of_nonneg_right hy (abs_nonneg (u-v))
  unfold tol at hl
  linarith only [hl,ha]

theorem Valid.radius_close (h : Valid T k) (hp : T.Has P) (hj : j ∈ span) (hw : w ∈ dom) :
    Close (1/10^550) (P.lam j) (trueLam P j) w := by
  have b := h.panel P hp
  have ht := b.order.t_mem hj
  have hv := b.safe hj (dom_wide hw)
  have hu := true_safe ht (dom_wide hw)
  have hd := hv.dist hu
  have he := h.energy hp hj hw
  have hm : |P.lam j w - trueLam P j w| ≤ 25*(10^5*tol) := by
    have hx : |P.lam j w-lam (P.t j) w| ≤ 25*|potential (P.t j) (P.lam j w)-potential (P.t j) (lam (P.t j) w)| := hd.2.2
    rw [potential_true _ (H_band (dom_wide hw))] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left he.val (by norm_num))
  have hs : |radial (P.t j) (P.lam j w)-radial (P.t j) (trueLam P j w)| ≤ 5*10^7*tol :=
    (hd.2.1.trans (mul_le_mul_of_nonneg_left hm (by norm_num))).trans_eq (by ring)
  have hz : -radial (P.t j) (trueLam P j w)*deriv (trueLam P j) w = 4*a^2 := truth ht hw
  have hl : |deriv (P.lam j) w| ≤ 1 := (b.lw_size _ hj _ (dom_wide hw)).trans (by norm_num)
  refine ⟨hm.trans (by norm_num [tol]),recover hu.speed_bounds.1 hl hs he.der ?_⟩
  change d2 P.energyErr j w = -radial (P.t j) (P.lam j w)*d2 P.lam j w+
    radial (P.t j) (trueLam P j w)*deriv (trueLam P j) w
  rw [b.energy_w hj (dom_wide hw),← hz]
  ring

theorem Valid.radius_match (h : Valid T k) (hp : T.Has P) (hj : j ∈ span) (hw : w ∈ dom) :
    Reach (1/10^550) (P.t j) P.i w (P.lam j) (trueLam P j) := by
  have b := h.panel P hp
  have hd : DifferentiableAt ℝ (trueLam P j) w :=
    diffH ((rat_good.lam_smooth (P.t j) (H_band (dom_wide hw))).of_le (by norm_num))
  exact ⟨b.order.t_mem hj,b.order.i_mem,
    (Match.of_close (diffW b.lam_smooth) hd (b.lam_bound hj hw)
      (h.radius_close hp hj hw) (by norm_num)).mono (by norm_num)⟩

#print axioms Valid.radius_close
end
end Full77.CertReal
