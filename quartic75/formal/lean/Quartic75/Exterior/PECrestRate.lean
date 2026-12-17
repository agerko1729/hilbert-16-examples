import Quartic75.Exterior.PECrestMap
import Quartic75.Exterior.PECrestInt
import Quartic75.Late.LLWallMarker

/-! # Error and derivative of the secant near the ellipse -/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set LateChord.ArcSize
set_option autoImplicit false
variable {x : ℝ}

private theorem step_der (hx : x ∈ band) : Step (deriv J) x (10^40) (10^40) :=
  ⟨der_bound hx,_,der2_bound hx,(der2 hx).hasDerivAt⟩

private theorem seg (hx : x ∈ band) {y : ℝ} (hy : y ∈ Icc x A) : y ∈ band :=
  ⟨hx.1.trans_le hy.1,hy.2.trans_lt A_band.2⟩

private theorem slope (hx : x ∈ band) (hn : x < A) :
    ∃ y ∈ Icc x A, deriv J y = diff x := by
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope J hn
    (fun _ h => (der (seg hx h)).continuousAt.continuousWithinAt)
    (fun _ h => (der (seg hx (Ioo_subset_Icc_self h))).differentiableAt.differentiableWithinAt)
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  rw [he,diff,show x-A = -(A-x) by ring,show J x-J A = -(J A-J x) by ring,neg_div_neg_eq]

theorem diff_error (hx : x ∈ band) (hn : x < A) {v : ℝ} (hv : v ∈ Icc x A) :
    |diff x-deriv J v| ≤ 10^40*(A-x) := by
  obtain ⟨y,hy,he⟩ := slope hx hn
  rw [← he]
  have hh := Step.dist (convex_Icc _ _) (fun _ h => step_der (seg hx h)) hy hv
  have hey : |y-v| ≤ A-x := abs_le.mpr
    ⟨by linarith only [hy.1,hv.2],by linarith only [hy.2,hv.1]⟩
  exact hh.trans (mul_le_mul_of_nonneg_left hey (by norm_num))

private theorem diff_step (hx : x ∈ band) (hn : x < A) : Step diff x (10^40) (10^40) := by
  obtain ⟨y,hy,he⟩ := slope hx hn
  have hd : HasDerivAt diff ((deriv J x-diff x)/(x-A)) x := by
    have hj := (der hx).differentiableAt.hasDerivAt
    apply ((hj.sub_const (J A)).div ((hasDerivAt_id' x).sub_const A)
      (sub_neg.mpr hn).ne).congr_deriv
    unfold diff
    field_simp [(sub_neg.mpr hn).ne]
  refine ⟨he ▸ der_bound (seg hx hy),_,?_,hd⟩
  rw [abs_div,abs_of_neg (sub_neg.mpr hn),neg_sub,abs_sub_comm,
    div_le_iff₀ (sub_pos.mpr hn)]
  exact diff_error hx hn ⟨le_rfl,hn.le⟩

private theorem P_step (hx : x ∈ band) : Step P x 30 (10^5) := by
  have hg := P_bound (x_mem hx)
  have hp : |P x| ≤ 30 := by rw [abs_of_pos (P_pos x)]; exact hg.2
  have hx' := box_pos (x_mem hx)
  have hm : |Chart.m/x| ≤ 2000 := by
    rw [abs_of_pos (div_pos Chart.m_pos hx'),div_le_iff₀ hx']
    linarith only [(x_mem hx).1,Chart.m_bounds.2]
  exact ⟨hp,_,(prod hp hm).trans (by norm_num),P_der hx'⟩

private theorem inv_P (hx : x ∈ band) : |(P x)⁻¹| ≤ 30 := by
  rw [abs_of_pos (inv_pos.mpr (P_pos x)),← one_div,div_le_iff₀ (P_pos x)]
  linarith only [(P_bound (x_mem hx)).1]

private theorem coeff : |-2/q| ≤ 1 := by
  rw [abs_div,abs_of_pos Peak75.Coords.q_pos,div_le_iff₀ Peak75.Coords.q_pos]
  norm_num
  linarith only [Peak75.q_bounds.1]

theorem err (hx : x ∈ band) (hn : x < A) :
    |reduced x - (-2/q * deriv J A)| ≤ 10^50*(A-x) := by
  have he := diff_error hx hn ⟨hn.le,le_rfl⟩
  have hf := Step.dist (convex_Ioo _ _) (fun _ h => P_step h) hx A_band
  rw [show P A = 1 by simp [P],abs_of_neg (sub_neg.mpr hn),neg_sub] at hf
  have hg := prod (prod coeff (minus he (prod (der_bound A_band) hf))) (inv_P hx)
  rw [show reduced x - (-2/q * deriv J A) =
    -2/q*((diff x-deriv J A)-deriv J A*(P x-1))*(P x)⁻¹ by
      unfold reduced
      field_simp [(P_pos x).ne']
      ring]
  exact hg.trans (by linarith only [hn])

theorem rate (hx : x ∈ band) (hn : x < A) :
    DifferentiableAt ℝ reduced x ∧ |deriv reduced x| ≤ 10^80 := by
  have he := ((diff_step hx hn).mul ((P_step hx).inv (P_pos x).ne' (inv_P hx))).scale coeff
  exact ⟨he.d_at,he.first.trans (by norm_num)⟩

#print axioms err
#print axioms rate
end
end PeakEarly.Crest
