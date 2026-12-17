import Quartic77.Flow.CCShapeTile
import Quartic77.Upper.Chord.BShapeBase

/-! # Extension of Flow.CCShapeTile down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
open Quartic77.Fixed Real Set
set_option autoImplicit false

variable {j b : Bool} {s r : ℝ}
local notation "J" => Icc (1/10^4042:ℝ) 6
local notation "X" => r*sin s
local notation "Y" => offset j+r*cos s

private theorem A_sublevel (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    99/G ≤ Chart.K (point j X (stretch b Y)).1 (point j X (stretch b Y)).2 := by
  have hy := Shape.Y_bound (j := j) (s := s) hr
  have hf : -35 ≤ F j b X (stretch b Y) := by
    change Chart.T - F j b X (stretch b Y) + stretch b Y - (Y^3 + et b*Y) ≤ 34 at ha
    linarith only [ha,Shape.correction b hy,tiny_small,Shape.T_floor]
  have hq : Geom.Z j X (stretch b Y) ≤ 1 := by
    rw [Geom.Qid]
    linarith only [sq_nonneg (point j X (stretch b Y)).1,sq_nonneg (point j X (stretch b Y)).2]
  have hs := Geom.perturbation (b := b) (j := j) (Shape.X_bound (s := s) hr) (Shape.t_bound b hy)
  exact Shape.unclip_K hq hs hf

theorem A_tile_small' (hr : r ∈ J) (ha : A j b s r ≤ 34) (b' : Bool) :
    50/G ≤ Chart.K (point j X (stretch b' Y)).1 (point j X (stretch b' Y)).2 := by
  have hy := Shape.Y_bound (j := j) (s := s) hr
  exact Shape.tile_margin (Shape.X_bound hr) (Shape.t_bound b hy) (Shape.t_bound b' hy)
    (Shape.stretch_diff b b' (hy.trans (by norm_num))) (A_sublevel hr ha)

theorem A_tile_small (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    50/G ≤ Chart.K (point j X (stretch b Y)).1 (point j X (stretch b Y)).2 :=
  A_tile_small' hr ha b

theorem A_tile' (hr : r ∈ J) (ha : A j b s r ≤ 34) (b' : Bool) : tile j X (stretch b' Y) :=
  le_trans (div_le_div_of_nonneg_right (by norm_num) G_pos.le) (A_tile_small' hr ha b')

theorem A_tile (hr : r ∈ J) (ha : A j b s r ≤ 34) : tile j X (stretch b Y) :=
  A_tile' hr ha b

end
end Center77.Wider
