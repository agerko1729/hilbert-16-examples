import Quartic75.Exterior.EAShapeSupport
import Quartic75.Exterior.EAShapeClip

/-! # The annular height band lies between the two endpoint radii -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := by
  by_contra! ha
  have hr : 6 ∈ rr := by norm_num
  have ht := A_tile hr ha
  have hv := tile_strip ht
  have hy : 5 ≤ |Y s 6| := by
    unfold V w0 M at hv
    unfold Y
    by_contra! hn
    rw [abs_lt] at hn
    nlinarith only [hv.1,hv.2,hn.1,hn.2,Real.sin_sq_add_cos_sq s]
  have he := (Fan.outside (le_trans (by norm_num) hy)).1
  have hh := pow_le_pow_left₀ (show (0:ℝ)≤4 by norm_num) (show 4 ≤ |Y s 6|-1 by linarith only [hy]) 3
  have hp := (abs_le.mp (depth_error b (y_size s hr))).1
  have hq := B_floor (j:=j) (b:=b) (w:=V s 6) ht.2.2
  unfold A hi at ha
  linarith only [ha,hq,hp,he,hh]

lemma start_B (hw : w ∈ Icc (17/1000:ℝ) (19/1000)) (hu : |u| ≤ 1) :
    B j b w u ≤ 54/10 := by
  have hm : 1/1000 ≤ M-w := by unfold M; linarith only [hw.2]
  have hc : cut ≤ w := by unfold cut; linarith only [hw.1]
  have he : 100/G ≤ 1/1000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 5 (by decide)])
  have ht : tile j w u := ⟨by linarith only [he,hw.1],he.trans hm,hu⟩
  have hx := tile_strip ht
  have hk : 1/10^5 ≤ k j w u := by
    rw [Coords.k_factored hx hc]
    have hq := hm.trans (le_mul_of_one_le_right (sub_nonneg.mpr hx.2)
      (Coords.coeff_bounds (j:=j) (u:=u) hx hc).1)
    linarith only [mul_le_mul hq (Coords.J_bounds (j:=j) (u:=u) hx).1 (by norm_num)
      (le_trans (by norm_num) hq)]
  have hp := le_of_abs_le (Coords.perturbation (j:=j) (b:=b) hx hu)
  have h₁ : 1/(2*G) ≤ 1/10^6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [G_ge 6 (by decide)])
  have h₂ : 1/10^30 ≤ K j b w u := by unfold K; linarith only [hk,hp,h₁]
  have hz := mid_band (hc.trans (Coords.Z_strip (j:=j) (u:=u) hx).1) h₂
  have hl := (abs_le.mp (Coords.regular (j:=j) (b:=b) hx hu)).1
  rw [max_eq_right (Coords.inside (b:=b) ht).2.2.le] at hl
  rw [Coords.B_eq ht]
  linarith only [hl,hz]

local notation "r₀" => (1/10^6:ℝ)

lemma bottom (j b : Bool) (s : ℝ) : A j b s r₀ < 565/100 := by
  have hv : V s r₀ ∈ Icc (17/1000:ℝ) (19/1000) := by
    have h := abs_le.mp (Real.abs_cos_le_one s)
    unfold V w0
    constructor <;> linarith only [h.1,h.2]
  have hy : |Y s r₀| ≤ 1 := by
    rw [Y,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<r₀)]
    linarith only [Real.abs_sin_le_one s]
  have hb := start_B (j:=j) (b:=b) (u:=X j b s r₀) hv (Fan.bound ..)
  have hd := le_of_abs_le (depth_error b (hy.trans (by norm_num)))
  unfold A
  linarith only [hb,hd,(Fan.middle hy).1]

end Shape
end
end Annular75
