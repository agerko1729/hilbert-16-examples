import Quartic75.Medium.MCWallContact
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Derivative bounds for the left endpoint of a medium chord

On the left interval the wall height has slope at least 0.001.
Matching heights therefore gives a continuous endpoint map. Its
derivative is the ratio of the two wall slopes.
-/
namespace MidChord
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {b c : ℝ}

private theorem right_abs (hb : b ∈ right) : |df b| ≤ 1/100 := by
  obtain ⟨hl,hu⟩ := Wall.right_slope hb
  exact abs_le.mpr ⟨hl,by linarith only [hu]⟩

theorem a_dist (hb : b ∈ right) (hc : c ∈ right) : |A b-A c| ≤ 10*|b-c| := by
  have h := left_inverse (av hb) (av hc)
  rw [a_eq hb,a_eq hc] at h
  have ht : Convex ℝ right := convex_Ioo _ _
  have he : |f b-f c| ≤ (1/100)*|b-c| :=
    ht.norm_image_sub_le_of_norm_deriv_le
      (fun _ hx => (f_der (right_sub hx)).differentiableAt)
      (fun _ hx => by rw [Real.norm_eq_abs,(f_der (right_sub hx)).deriv]; exact right_abs hx) hc hb
  linarith only [h,he]

private theorem a_cont (hb : b ∈ right) : ContinuousAt A b := by
  have hi : LipschitzOnWith 10 A right := LipschitzOnWith.of_dist_le_mul (by
    intro x hx y hy
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using a_dist hx hy)
  exact (hi.continuousOn b hb).continuousAt (isOpen_Ioo.mem_nhds hb)

private theorem left_pos (hb : b ∈ right) : 0 < df (A b) :=
  lt_of_lt_of_le (by norm_num) (left_slope (av hb))

theorem a_ratio (hb : b ∈ right) : HasDerivAt A (df b / df (A b)) b := by
  have he : f ∘ A =ᶠ[𝓝 b] f := mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun _ hc => a_eq hc)
  exact HasDerivAt.of_comp_left (a_cont hb) (f_der (left_sub (av hb))) (f_der (right_sub hb))
    (left_pos hb).ne' he

theorem a_der (hb : b ∈ right) : HasDerivAt A (deriv A b) b :=
  (a_ratio hb).differentiableAt.hasDerivAt

theorem a_slope (hb : b ∈ right) : |deriv A b| ≤ 10 := by
  rw [(a_ratio hb).deriv,abs_div,abs_of_pos (left_pos hb),div_le_iff₀ (left_pos hb)]
  linarith only [left_slope (av hb),right_abs hb]

theorem a_lip (hb : b ∈ right) (hc : c ∈ right) :
    |deriv A b-deriv A c| ≤ 10^8*|b-c| := by
  have he : (deriv A b-deriv A c)*df (A b) =
      (df b-df c) - deriv A c*(df (A b)-df (A c)) := by
    have hb' := (eq_div_iff (left_pos hb).ne').mp (a_ratio hb).deriv
    have hc' := (eq_div_iff (left_pos hc).ne').mp (a_ratio hc).deriv
    linear_combination hb'-hc'
  have hd := Wall.df_lip (right_sub hb) (right_sub hc)
  have ha := Wall.df_lip (left_sub (av hb)) (left_sub (av hc))
  have hl := mul_le_mul_of_nonneg_left (left_slope (av hb)) (abs_nonneg (deriv A b-deriv A c))
  have hu := mul_le_mul_of_nonneg_right (a_slope hc) (abs_nonneg (df (A b)-df (A c)))
  have hm := abs_sub (df b-df c) (deriv A c*(df (A b)-df (A c)))
  rw [← he,abs_mul,abs_of_pos (left_pos hb),abs_mul] at hm
  linarith only [hd,ha,hl,hu,hm,a_dist hb hc,abs_nonneg (b-c)]

#print axioms contacts
#print axioms h_bounds
#print axioms h_slope
#print axioms a_slope
#print axioms a_lip

end
end MidChord
