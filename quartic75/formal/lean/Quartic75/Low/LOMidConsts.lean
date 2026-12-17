import Quartic75.Low.LOMidPrimitive

/-! # Numerical enclosures for the coefficients of the primitive -/
namespace LowChord.Mid.Prim
open Quartic75
noncomputable section
set_option autoImplicit false

structure Box (x lo hi : ℝ) : Prop where
  nonneg : 0 ≤ lo
  lower : lo ≤ x
  upper : x ≤ hi

namespace Box
variable {x y l u L U : ℝ}

theorem point (hx : 0 ≤ x) : Box x x x := ⟨hx,le_rfl,le_rfl⟩
theorem pos (hx : Box x l u) : 0 ≤ x := hx.nonneg.trans hx.lower

theorem widen (hx : Box x l u) (hp : 0 ≤ L) (hl : L ≤ l) (hu : u ≤ U) : Box x L U :=
  ⟨hp,hl.trans hx.lower,hx.upper.trans hu⟩

theorem add (hx : Box x l u) (hy : Box y L U) : Box (x+y) (l+L) (u+U) :=
  ⟨add_nonneg hx.nonneg hy.nonneg,add_le_add hx.lower hy.lower,add_le_add hx.upper hy.upper⟩

theorem sub (hx : Box x l u) (hy : Box y L U) (hp : U ≤ l) : Box (x-y) (l-U) (u-L) :=
  ⟨sub_nonneg.mpr hp,sub_le_sub hx.lower hy.upper,sub_le_sub hx.upper hy.lower⟩

theorem mul (hx : Box x l u) (hy : Box y L U) : Box (x*y) (l*L) (u*U) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg,mul_le_mul hx.lower hy.lower hy.nonneg hx.pos,
    mul_le_mul hx.upper hy.upper hy.pos (hx.pos.trans hx.upper)⟩

theorem sq (hx : Box x l u) : Box (x^2) (l^2) (u^2) :=
  ⟨sq_nonneg _,pow_le_pow_left₀ hx.nonneg hx.lower _,pow_le_pow_left₀ hx.pos hx.upper _⟩

theorem div (hx : Box x l u) (hy : Box y L U) (hp : 0 < L) : Box (x/y) (l/U) (u/L) :=
  ⟨div_nonneg hx.nonneg (hy.pos.trans hy.upper),
    div_le_div₀ hx.pos hx.lower (hp.trans_le hy.lower) hy.upper,
    div_le_div₀ (hx.pos.trans hx.upper) hx.upper hp hy.lower⟩

end Box

private lemma cast {x y z : ℚ} (hh : x ≤ y ∧ y ≤ z) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ z := ⟨Rat.cast_le.mpr hh.1,Rat.cast_le.mpr hh.2⟩

private theorem ph : Box (Data.p:ℝ) (102575234800910/10^14) (102575234800911/10^14) := by
  have h := cast Data.p_bounds
  push_cast at h
  exact ⟨by norm_num,by linarith only [h.1],by linarith only [h.2]⟩

private theorem qh : Box (Data.q:ℝ) (1253180008666885/10^14) (1253180008666886/10^14) := by
  have h := cast Data.q_bounds
  push_cast at h
  exact ⟨by norm_num,by linarith only [h.1],by linarith only [h.2]⟩

private theorem mh : Box Chart.m (73505548893572257/10^14) (73505548893572258/10^14) := by
  have h := cast Data.m_bounds
  push_cast at h
  unfold Chart.m
  exact ⟨by norm_num,by linarith only [h.1],by linarith only [h.2]⟩

private theorem ah : Box (Data.a0:ℝ) (48892090124476/10^14) (48892090124477/10^14) := by
  have h := cast Data.a0_bounds
  push_cast at h
  exact ⟨by norm_num,by linarith only [h.1],by linarith only [h.2]⟩

private theorem bh : Box (Data.a1:ℝ) (460071785696980/10^14) (460071785696981/10^14) := by
  have h := cast Data.a1_bounds
  push_cast at h
  exact ⟨by norm_num,by linarith only [h.1],by linarith only [h.2]⟩

theorem scale_bound : Box scale (211375509/10^7) (211375512/10^7) := by
  have pm := ph.sub (Box.point (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num)
  have hh := (qh.sub ph (by norm_num)).div pm (by norm_num)
  rw [←scale_sq] at hh
  refine ⟨by norm_num,?_,?_⟩
  · apply (sq_le_sq₀ (by norm_num) scale_pos.le).mp
    exact le_trans (by norm_num) hh.lower
  · apply (sq_le_sq₀ scale_pos.le (by norm_num)).mp
    exact le_trans hh.upper (by norm_num)

theorem a_bound : Box a (27755327/100) (27755328/100) := by
  have t := Box.point (show (0:ℝ) ≤ 1 by norm_num)
  have u := Box.point (show (0:ℝ) ≤ 2 by norm_num)
  have hh := (((mh.sub t (by norm_num)).mul ah).mul ph).div
    (u.mul (ph.sub t (by norm_num)).sq) (by norm_num)
  exact hh.widen (by norm_num) (by norm_num) (by norm_num)

theorem b_bound : Box b (19343426/1000) (19343428/1000) := by
  have pm := ph.sub (Box.point (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num)
  have hh := (a_bound.add ((mh.mul bh).div pm (by norm_num))).div scale_bound (by norm_num)
  exact hh.widen (by norm_num) (by norm_num) (by norm_num)

theorem c_bound : Box c (71806/100) (71807/100) := by
  have hh := (mh.add (Box.point (show (0:ℝ) ≤ 3/2 by norm_num))).div ph (by norm_num)
  rw [c,Data.a2,Rat.cast_one,mul_one]
  exact hh.widen (by norm_num) (by norm_num) (by norm_num)

end
end LowChord.Mid.Prim
