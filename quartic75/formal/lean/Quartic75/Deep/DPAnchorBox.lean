import Quartic75.Deep.DPAnchorBase
import Quartic75.Deep.DPContactBase

/-! # Local brackets and the two radical errors -/
namespace DeepChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false

variable {l a b u v tol t s : ℝ}
local notation "D" => Icc (-117/1000:ℝ) (541/1000)

def box (t tol : ℝ) := Icc (t-100*tol) (t+100*tol)

theorem box_dist (ht : s ∈ box t tol) : |t-s| ≤ 100*tol :=
  abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

theorem box_mem (htol : 0 < tol) (t : ℝ) : t ∈ box t tol :=
  ⟨by linarith only [htol], by linarith only [htol]⟩

theorem left_box (P : Anchor l a b u v tol) (ht : t ∈ box a tol) :
    (-117/1000 < t ∧ t < -105/1000) ∧ t ∈ D ∧ 0 < K t := by
  have hh : -117/1000 < t ∧ t < -105/1000 :=
    ⟨by linarith only [P.left.1, P.tol_le, ht.1], by linarith only [P.left.2, P.tol_le, ht.2]⟩
  have hm : t ∈ D := ⟨hh.1.le, by linarith only [hh.2]⟩
  have ha : a ∈ D := ⟨by linarith only [P.left.1], by linarith only [P.left.2]⟩
  refine ⟨hh,hm,?_⟩
  linarith only [(abs_le.mp (K_dist ha hm)).2, box_dist ht, P.leftK, P.tol_le]

theorem right_box (P : Anchor l a b u v tol) (ht : t ∈ box b tol) :
    (537/1000 < t ∧ t < 541/1000) ∧ t ∈ D ∧ (4/10 < K t ∧ K t < 615/1000) := by
  have hh : 537/1000 < t ∧ t < 541/1000 :=
    ⟨by linarith only [P.right.1, P.tol_le, ht.1], by linarith only [P.right.2, P.tol_le, ht.2]⟩
  have hm : t ∈ D := ⟨by linarith only [hh.1], hh.2.le⟩
  have hb : b ∈ D := ⟨by linarith only [P.right.1], by linarith only [P.right.2]⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (K_dist hb hm)
  refine ⟨hh,hm,?_⟩
  constructor <;> linarith only [hl,hu,box_dist ht,P.rightK.1,P.rightK.2,P.tol_le]

theorem bracket {F : ℝ → ℝ} {H : ℝ} (htol : 0 < tol) (he : |F t - H| ≤ 4*tol)
    (hf : ∀ q ∈ box t tol, DifferentiableAt ℝ F q)
    (hd : ∀ q ∈ box t tol, 1/10 ≤ deriv F q) :
    ∃ q ∈ box t tol, F q = H := by
  have hm := box_mem htol t
  have hh : t-100*tol ≤ t+100*tol := hm.1.trans hm.2
  have hc : ContinuousOn F (box t tol) := fun q hq => (hf q hq).continuousAt.continuousWithinAt
  have hi : DifferentiableOn ℝ F (interior (box t tol)) :=
    fun q hq => (hf q (interior_subset hq)).differentiableWithinAt
  have hv := (convex_Icc (t-100*tol) (t+100*tol)).mul_sub_le_image_sub_of_le_deriv
    hc hi (fun q hq => hd q (interior_subset hq))
  have hl := hv _ (left_mem_Icc.mpr hh) _ hm hm.1
  have hr := hv _ hm _ (right_mem_Icc.mpr hh) hm.2
  have hH : H ∈ Icc (F (t-100*tol)) (F (t+100*tol)) :=
    ⟨by linarith only [hl,htol,(abs_le.mp he).2], by linarith only [hr,htol,(abs_le.mp he).1]⟩
  exact intermediate_value_Icc hh hc hH

theorem y_error (P : Anchor l a b u v tol) {i : Bool} (ht : t ∈ D) (hx : x i l ∈ D)
    (he : x i l ∈ box t tol) (hs : 25/10000 ≤ s) (hq : |Q t - z l s| ≤ tol) :
    |s - y i l| ≤ 10^5*tol := by
  have hr : 0 < r l := by linarith only [P.turn.1]
  have hd : |Q (x i l) - z l s| ≤ 201*tol := by
    have hh := Q_dist ht hx
    rw [abs_sub_comm (Q t)] at hh
    linarith only [abs_sub_le (Q (x i l)) (Q t) (z l s), hh, box_dist he, hq]
  let c := 1 - Q (x i l) / r l
  have he' : |s^2 - c| ≤ 225*tol := by
    have hh : s^2 - c = (Q (x i l) - z l s) / r l := by
      unfold c z
      field_simp
      ring
    rw [hh, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    linarith only [hd, P.tol_pos, mul_le_mul_of_nonneg_right P.turn.1.le P.tol_pos.le]
  have hc : 0 ≤ c := by
    have hl := pow_le_pow_left₀ (by norm_num) hs 2
    linarith only [hl, (abs_le.mp he').2, P.tol_le]
  have hy : 0 ≤ y i l := Real.sqrt_nonneg _
  have hy' : (y i l)^2 = c := Real.sq_sqrt hc
  have hh : 25/10000 ≤ s + y i l := by linarith only [hs,hy]
  rw [← hy', show s^2 - (y i l)^2 = (s+y i l)*(s-y i l) by ring,
    abs_mul, abs_of_nonneg (le_trans (by norm_num) hh)] at he'
  linarith only [he', mul_le_mul_of_nonneg_right hh (abs_nonneg (s-y i l)), P.tol_pos]

#print axioms bracket
#print axioms y_error

end
end DeepChord.Anchor
