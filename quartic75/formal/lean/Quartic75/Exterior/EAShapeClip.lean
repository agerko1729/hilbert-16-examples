import Quartic75.Exterior.EAShapeLog
import Quartic75.Exterior.EAShapeSize

/-! # The common tile for the actual and nominal annular charts -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma clip_strip (w : ℝ) : clip w ∈ Icc 0 M :=
  ⟨le_max_left _ _,max_le (by norm_num [M]) (min_le_left _ _)⟩

lemma logK (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    Real.log (max (1/G^2) (K j b w u))/Chart.m ≤ 1/10 := by
  have h₁ : 1/G^2 ≤ 1 := (div_le_one (pow_pos G_pos _)).mpr (one_le_pow₀ G_one)
  have h₂ : 1/(2*G) ≤ 1 := (div_le_one (by linarith only [G_pos])).mpr (by linarith only [G_one])
  have h₃ : K j b w u ≤ 14 := by
    have h := (abs_le.mp (Coords.perturbation (j:=j) (b:=b) hw hu)).1
    unfold K
    linarith only [h,h₂,(Coords.k_bounds (j:=j) (u:=u) hw).2]
  have hp := lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ (K j b w u))
  have hu : max (1/G^2) (K j b w u) ≤ 14 := max_le (by linarith only [h₁]) h₃
  rw [div_le_iff₀ Chart.m_pos]
  linarith only [hu,Real.log_le_sub_one_of_pos hp,Chart.m_bounds.1]

lemma logZ (hw : w ∈ Icc 0 M) : Real.log (max (1/G^2) (Z j w u)) ≤ 0 :=
  Real.log_nonpos ((Coords.Z_bounds hw).1.trans (le_max_right _ _))
    (max_le ((div_le_one (pow_pos G_pos _)).mpr (one_le_pow₀ G_one)) (Coords.Z_bounds hw).2)

lemma B_floor (hu : |u| ≤ 1) : -1 ≤ B j b w u := by
  have h₁ := logK (j:=j) (b:=b) (clip_strip w) hu
  have h₂ := logZ (j:=j) (u:=u) (clip_strip w)
  have h₃ := le_of_abs_le (Coords.regular (j:=j) (b:=b) (clip_strip w) hu)
  unfold B
  linarith only [h₁,h₂,h₃]

lemma floor_both (hu : |u| ≤ 1) (hb : B j b w u ≤ 525/10) :
    10^10/G ≤ Z j (clip w) u ∧ 10^9/G ≤ k j (clip w) u := by
  let z := clip w
  have ht : z ∈ Icc 0 M := clip_strip w
  have he := le_of_abs_le (Coords.regular (j:=j) (b:=b) ht hu)
  change -Real.log (max (1/G^2) (Z j z u)) - Real.log (max (1/G^2) (K j b z u))/Chart.m -
    ep b*Real.log (max (1/10^6) (Jlog j z u)) ≤ _ at hb
  change 10^10/G ≤ Z j z u ∧ 10^9/G ≤ k j z u
  constructor
  · exact floor_log (by linarith only [he,hb,logK (j:=j) (b:=b) ht hu])
  · have hl : -53 ≤ Real.log (max (1/G^2) (K j b z u))/Chart.m := by
      linarith only [he,hb,logZ (j:=j) (u:=u) ht]
    have hk := floor_log (h:=K j b z u) (by linarith only [(le_div_iff₀ Chart.m_pos).mp hl,Chart.m_bounds.2])
    have hh := (abs_le.mp (Coords.perturbation (j:=j) (b:=b) ht hu)).1
    unfold K at hk
    rw [show 1/(2*G) = (1/2:ℝ)/G by ring] at hh
    simp only [div_eq_mul_inv] at hh hk ⊢
    linarith only [hh,hk,inv_pos.mpr G_pos]

lemma to_strip (hw : w ∈ Icc 0 M) (hz : 10^10/G ≤ Z j w u) (hk : 10^9/G ≤ k j w u) :
    100/G ≤ w ∧ 100/G ≤ M-w := by
  have hl : 100/G ≤ 1/1000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 5 (by decide)])
  rcases le_total w cut with h|h
  · rw [Coords.Z_small h] at hz
    exact ⟨(div_le_div_of_nonneg_right (by norm_num) G_pos.le).trans hz,
      by unfold M;unfold cut at h;linarith only [h,hl]⟩
  · have ha := Coords.coeff_bounds (j:=j) (u:=u) hw h
    have hb := Coords.J_bounds (j:=j) (u:=u) hw
    have he : k j w u ≤ (M-w)*(220*200) := by
      rw [Coords.k_factored hw h,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha.2 hb.2 (by linarith only [hb.1]) (by norm_num))
        (sub_nonneg.mpr hw.2)
    unfold cut at h
    refine ⟨by linarith only [h,hl],?_⟩
    simp only [div_eq_mul_inv] at hk ⊢
    linarith only [he,hk,inv_pos.mpr G_pos]

lemma unclipped (hu : |u| ≤ 1) (hb : B j b w u ≤ 525/10) : tile j w u := by
  obtain ⟨hz,hk⟩ := floor_both hu hb
  obtain ⟨ha,hc⟩ := to_strip (clip_strip w) hz hk
  have ht : tile j (clip w) u := ⟨ha,hc,hu⟩
  have h := tile_open ht
  have he : clip w=w := by
    unfold clip at h ⊢
    have h₁ := (lt_max_iff.mp h.1).resolve_left (lt_irrefl 0)
    rw [max_eq_right h₁.le] at h ⊢
    exact min_eq_right ((min_lt_iff.mp h.2).resolve_left (lt_irrefl M)).le
  rw [he] at ht
  exact ht

end Shape

variable {j b : Bool} {s r : ℝ}
theorem A_tile (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) : tile j (V s r) (X j b s r) := by
  refine Shape.unclipped (b:=b) (Fan.bound ..) ?_
  unfold A hi at ha
  linarith only [ha,Fan.depth_pos (Y s r),(abs_le.mp (Shape.depth_error b (Shape.y_size s hr))).1]

theorem A_tile' (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) (b' : Bool) :
    tile j (V s r) (X j b' s r) :=
  ⟨(A_tile hr ha).1,(A_tile hr ha).2.1,Fan.bound ..⟩

end
end Annular75
