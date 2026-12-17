import Quartic77.Upper.Chord.Access
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Every central point below the tangent energy has polar coordinates -/
namespace Center77.Access
open Quartic77.Fixed Quartic75.Dynamics Set
open Center77.Physical (cart deficit)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {q : Plane}
local notation "D" => 2*Real.pi

theorem polar (X Z : ℝ) (hx : |X| ≤ 2) (hy : |Z| ≤ 5) :
    ∃ s ∈ Icc 0 D, ∃ r ∈ Icc (0:ℝ) 6, r*Real.sin s = X ∧ r*Real.cos s = Z := by
  let z : ℂ := ⟨Z,X⟩
  have ht := abs_le.mp (Complex.abs_arg_le_pi z)
  have hu : ‖z‖ ≤ 6 := by
    have h := Complex.sq_norm z
    change ‖z‖^2 = Z*Z + X*X at h
    have ha := pow_le_pow_left₀ (abs_nonneg X) hx 2
    have hb := pow_le_pow_left₀ (abs_nonneg Z) hy 2
    rw [sq_abs] at ha hb
    nlinarith only [h,ha,hb]
  have hh : ‖z‖ ∈ Icc (0:ℝ) 6 := ⟨norm_nonneg _,hu⟩
  have a : ‖z‖*Real.sin z.arg = X := Complex.norm_mul_sin_arg z
  have b : ‖z‖*Real.cos z.arg = Z := Complex.norm_mul_cos_arg z
  rcases le_total 0 z.arg with he|he
  · exact ⟨z.arg,⟨he,by linarith only [ht.2,Real.pi_pos]⟩,‖z‖,hh,a,b⟩
  · refine ⟨z.arg+2*Real.pi,⟨by linarith only [ht.1,Real.pi_pos],by linarith only [he]⟩,
      ‖z‖,hh,?_⟩
    rw [Real.sin_add_two_pi,Real.cos_add_two_pi]
    exact ⟨a,b⟩

theorem Data.polar (h : Data j q) :
    ∃ s ∈ Icc 0 D, ∃ r ∈ Icc (0:ℝ) 6, cart j s r = q ∧ A j true s r = deficit q := by
  obtain ⟨Y,hY,hEq⟩ := h.Y
  have hv := Shape.offset_size j
  have hZ : |Y-offset j| ≤ 5 := by
    rw [abs_le];constructor <;>linarith only [hY.1,hY.2,hv.1,le_of_abs_le hv.2]
  obtain ⟨s,hs,r,hr,ha,hb⟩ := Access.polar (offsetX q) (Y-offset j) (coords h.tile).1 hZ
  have he : cart j s r = q := by
    rw [cart,ha,hb,add_sub_cancel,hEq]
    exact h.rep
  have ht : Physical.clear q := by
    have ht : Physical.clear (point j (offsetX q) (distY q)) := Geom.inside (b:=true) h.tile
    rwa [h.rep] at ht
  have hu := Physical.deficit_eq (j:=j) (s:=s) (r:=r) (he.symm ▸ ht)
  rw [he] at hu
  exact ⟨s,hs,r,hr,he,hu.symm⟩

end
end Center77.Access
