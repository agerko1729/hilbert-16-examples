import Quartic75.Late.LLWallSize

/-! # Variation of the endpoint factors -/
namespace LateChord
noncomputable section
open Quartic75 Set Filter ArcSize
open scoped Topology
set_option autoImplicit false

namespace ArcSize
variable {f g : ℝ → ℝ} {l a b c d e u : ℝ}

theorem Step.d_at (h : Step f l a b) : DifferentiableAt ℝ f l :=
  h.der.choose_spec.2.differentiableAt

theorem Jet.d2_at (h : Jet f l a b c) : DifferentiableAt ℝ (deriv f) l := by
  obtain ⟨v,hv,hd⟩ := h.der
  exact hv.d_at.congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)

theorem Step.chain (h : Step f (g l) a b) (k : Step g l d e) :
    Step (fun t => f (g t)) l a (b*e) := by
  obtain ⟨u,hu,hd⟩ := h.der
  obtain ⟨v,hv,kd⟩ := k.der
  exact ⟨h.val,_,prod hu hv,hd.comp l kd⟩

theorem Jet.chain (h : Jet f (g l) a b c) (k : Jet g l d e u) :
    Jet (fun t => f (g t)) l a (b*e) (c*e*e+b*u) := by
  obtain ⟨v,hv,hd⟩ := h.der
  obtain ⟨w,hw,kd⟩ := k.der
  refine ⟨h.val,_,(hv.chain k.step).mul hw,?_⟩
  filter_upwards [k.step.d_at.continuousAt.eventually hd,kd] with t ht kt
  exact ht.comp t kt

theorem Step.dist {x y : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ t ∈ s, Step f t a b) (hx : x ∈ s) (hy : y ∈ s) :
    |f x-f y| ≤ b*|x-y| := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).d_at.hasDerivAt.hasDerivWithinAt)
    (fun t ht => (h t ht).first) hs hy hx

end ArcSize

namespace WallSize
variable {s : ℝ}
abbrev turns := Icc (0:ℝ) (32/100)

theorem Jjet (hs : s ∈ turns) : Jet J s 1 1000 (10^7) := by
  have hr : |s| ≤ 32/100 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have he : |s| < 1 := hr.trans_lt (by norm_num)
  have hy : 8/10 ≤ 1-s^2 := by linarith only [pow_le_pow_left₀ hs.1 hs.2 2]
  have hv : |J s| ≤ 1 := by rw [abs_of_pos (J_pos s)]; exact J_le_one he
  let g := fun s => -2*Chart.m*s*J s/(1-s^2)
  have h2 := prod (show |(-2:ℝ)| ≤ 2 by norm_num) m_size
  have hg : |g s| ≤ 1000 := by
    unfold g
    exact (Cap75.Geom.divide (prod (prod h2 hr) hv) hy (by norm_num)).trans (by norm_num)
  have hs' : Step (fun t => t) s (32/100) 1 := ⟨hr,_,by norm_num,hasDerivAt_id' s⟩
  have hj : Step J s 1 1000 := ⟨hv,_,hg,J_der he⟩
  have hb := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub hs'.sq
  have hp : 0 < 1-s^2 := shape_pos he
  have hi : |(1-s^2)⁻¹| ≤ 5/4 := by
    rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
    linarith only [hy]
  have hgd : Step g s 1000 (10^7) := by
    unfold g
    simp only [div_eq_mul_inv]
    exact (((hs'.scale h2).mul hj).mul (hb.inv hp.ne' hi)).mono (by norm_num) (by norm_num)
  refine ⟨hv,g,hgd,?_⟩
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds he)] with t ht
  exact J_der ht

theorem marker_error {a b u v j tol : ℝ} (ha : a ∈ band) (hb : b ∈ band)
    (hu : u ∈ turns) (hv : v ∈ turns) (h1 : |a-b| ≤ 100*tol)
    (h2 : |u-v| ≤ 10^5*tol) (h3 : |j-J u| ≤ tol) :
    |j*B a-J v*B b| ≤ 2*10^10*tol := by
  have ht : 0 ≤ tol := (abs_nonneg _).trans h3
  have hx := Step.dist (convex_Icc _ _) (fun t ht => (Bjet ht).step) ha hb
  have hs := Step.dist (convex_Icc _ _) (fun t ht => (Jjet ht).step) hu hv
  have he := (abs_sub_le j (J u) (J v)).trans (add_le_add h3 hs)
  rw [show j*B a-J v*B b = (j-J v)*B a+J v*(B a-B b) by ring]
  exact (plus (prod he (Bjet ha).val) (prod (Jjet hv).val hx)).trans
    (by linarith only [ht,h1,h2])

end WallSize
end
end LateChord
