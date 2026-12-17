import Quartic77.Upper.Low.Thresholds
import Quartic77.Upper.Detect.Trace

/-! # Both Q extrema lie in the cut strip when the ray is missed -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "m" => Chart.m
namespace Narrow
variable {Γ : Set Plane} {l : ChartLoop Γ} {F x y t : ℝ} {i j k : Bool}

theorem decade {n k : ℕ} (h : n ≤ k) : Clear.dec k ≤ 1/10^n := by
  rw [←dec_inv];exact Clear.dec_le h

def v (x y : ℝ) := U x y*aw x y-W x y*au x y

theorem grad (l : ChartLoop Γ) (t : ℝ) :
    HasDerivAt (𝒬 l) (2*v (l.x t) (l.y t)/L (l.y t)^2) t := by
  apply (dq l t).congr_deriv
  change -2*(U (l.x t) (l.y t)*U (l.V t).1 (l.V t).2+W (l.x t) (l.y t)*W (l.V t).1 (l.V t).2) = _
  rw [(velocities l t).1,(velocities l t).2,v]
  ring

theorem motion (h : Spot F x y) (hg : clip ≤ |L y|) (hu : 1/10^120 ≤ |U x y|)
    (hw : 1/10^30 ≤ |W x y|) : v x y ≠ 0 := by
  intro hn
  let u := U x y
  let w := W x y
  have he : (2*(q-p)/m)*Q x y*(u*w) = u*(aw x y-gw x y)-w*(au x y-gu x y) := by
    unfold u w gu gw
    unfold v at hn
    linear_combination -hn
  have hb : |u*(aw x y-gw x y)-w*(au x y-gu x y)| ≤ 1/10^190 := by
    have ht := decade (by decide : 200 ≤ 79000000)
    exact (Cap77.Geom.minus (Cap77.Geom.prod h.disk.rot.left ((h.awB hg).trans ht))
      (Cap77.Geom.prod h.disk.rot.right ((h.auB hg).trans ht))).trans (by norm_num)
  have hq : 1/10^20 ≤ Q x y := by rw [←dec_inv];exact h.area.lowerQ
  have ha : 1/10^4 ≤ 2*(q-p)/m := by
    rw [Chart.m_eq];linarith only [Chart.q_bounds.1,Chart.p_bounds.2]
  have hh : 1/10^24 ≤ (2*(q-p)/m)*Q x y := by
    linarith only [mul_le_mul ha hq (by norm_num) (by linarith only [ha])]
  have hv : 1/10^150 ≤ |u*w| := by
    rw [abs_mul];change _ ≤ |U x y| * |W x y|
    linarith only [mul_le_mul hu hw (by norm_num) (abs_nonneg _)]
  rw [←he,abs_mul,abs_of_nonneg (by linarith only [hh] : 0 ≤ (2*(q-p)/m)*Q x y)] at hb
  linarith only [hb,mul_le_mul hh hv (by norm_num) (by linarith only [hh])]

theorem extreme (h : Track l F) (hn : ∀ t, 𝒰 l t ≠ 0) (hh : 130/10000 < Real.exp F) :
    ∃ a b, |L (l.y a)| ≤ clip ∧ |L (l.y b)| ≤ clip ∧ ∀ t, 𝒬 l a ≤ 𝒬 l t ∧ 𝒬 l t ≤ 𝒬 l b := by
  have hc : Continuous (fun v : Plane => Q v.1 v.2) := by
    simp only [show ∀ x y,Q x y = 1-x^2-y^2 from Chart.Q_formula]
    fun_prop
  obtain ⟨a,ha⟩ := minimum l hc
  obtain ⟨b,hb⟩ := maximum l hc
  have hg (t : ℝ) (ht : 2*v (l.x t) (l.y t)/L (l.y t)^2=0) : |L (l.y t)| ≤ clip := by
    by_contra! hp
    have he := motion (h.point t) hp.le (h.avoiding hn t) (h.above_saddle hh t)
    exact (div_ne_zero (mul_ne_zero (by norm_num) he) (pow_ne_zero _ (l.off t))) ht
  have hl : IsLocalMin (𝒬 l) a := Eventually.of_forall ha
  have hu : IsLocalMax (𝒬 l) b := Eventually.of_forall hb
  exact ⟨a,b,hg _ (hl.hasDerivAt_eq_zero (grad l a)),hg _ (hu.hasDerivAt_eq_zero (grad l b)),
    fun t => ⟨ha t,hb t⟩⟩

theorem match_gate (h : Spot F x y) (hg : |L y| ≤ clip)
    (hw : 0 < sign j*W x y) : 0 < sign j*x := by
  obtain ⟨b,hb⟩ := h.side hg
  have ht := (h.full hg hb).2
  cases b <;> cases j <;> simp only [sign,Bool.false_eq_true,if_true,if_false] at hb hw ht ⊢ <;>
    linarith only [hb,ht,hw]

end Narrow
end
end Quartic77.Upper.Detect
