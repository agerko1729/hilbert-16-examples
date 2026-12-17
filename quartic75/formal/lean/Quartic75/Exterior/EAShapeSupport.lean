import Quartic75.Exterior.EAPathOuter
import Quartic75.Exterior.EAPathInner
import Quartic75.Exterior.EAPathFrozen
import Quartic75.Exterior.EAShapeLog
import Quartic75.Exterior.EAFanNominal
import Quartic75.Exterior.EAPolarDeriv

/-! # Three cases giving uniform radial growth on each nominal half annulus -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

variable {j b : Bool} {s r : ℝ}

theorem A_r_of_tile (ht : tile j (V s r) (X j b s r)) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-Real.cos s) +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*Real.sin s :=
  Polar.radial ((Energy.smooth ht).differentiableAt (by norm_num))

theorem A_s_of_tile (ht : tile j (V s r) (X j b s r)) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(r*Real.sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*Real.cos s) :=
  Polar.angular ((Energy.smooth ht).differentiableAt (by norm_num))


namespace Shape

lemma affine {w u y : ℝ} (ht : tile j w u) (hy : |y| ≤ 3) :
    ∃ (f g : ℝ → ℝ), f 0=w ∧ g 0=u ∧ Path j f g 0 y := by
  let f := fun t => w+(w-w0)*t
  let g := fun t => u+y*t
  have he : f 0=w := by simp [f]
  have hf : g 0=u := by simp [g]
  refine ⟨f,g,he,hf,⟨by rw [he,hf];exact ht,?_,?_,hy⟩⟩
  · rw [he]; exact (hasDerivAt_const_mul (w-w0)).const_add w
  · exact (hasDerivAt_const_mul y).const_add u

lemma thrust_lower {w u y : ℝ} (ht : tile j w u)
    (ha : 56/10 ≤ B j false w u+depth false y) :
    1 ≤ thrust j w u (y*fanY false y) + y*depthY false y := by
  obtain ⟨f,g,hf,hg,h⟩ := affine ht (Fan.turn y)
  have hp := Fan.depth_slope y
  rcases le_or_gt w cut with hw|hw
  · have hl := h.outer (by rw [hf];exact hw)
    rw [hf,hg] at hl
    linarith only [hl,hp]
  rcases le_or_gt (k j w u) (1/10^30) with hk|hk
  · have hl := h.inner (by rw [hf];exact hw) (by rw [hf,hg];exact hk)
    rw [hf,hg] at hl
    linarith only [hl,hp]
  have hz := mid_band ((hw.le).trans (Coords.Z_strip (j:=j) (u:=u) (tile_strip ht)).1) hk.le
  rw [Coords.B_nominal ht] at ha
  obtain ⟨hd,he⟩ := Fan.strong (v:=y) (by linarith only [ha,hz])
  have hl := h.frozen (by rw [he,mul_zero]) (by rw [hf];exact hw.le)
  rw [hf,hg] at hl
  linarith only [hl,hd]

theorem grow (ht : tile j (V s r) (X j false s r)) (ha : 56/10 ≤ A j false s r) :
    1 ≤ r*d2 (A j false) s r := by
  have hg := thrust_lower (y:=Y s r) ht ha
  rw [A_r_of_tile ht]
  refine hg.trans_eq ?_
  unfold thrust V Xr Y
  ring

end Shape
end
end Annular75
