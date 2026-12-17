import Quartic75.Exterior.EPCoords

/-! # Differentiation on either sheet of the peak chart -/
namespace Peak75.Coords
open Quartic75 Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j : Bool}

theorem wSq_smooth : ContDiff ℝ 2 (uncurry wSq) := by
  unfold uncurry wSq k
  fun_prop

theorem w_open (hs : 1/1000 < wSq v u) : ∀ᶠ z in 𝓝 (v,u), 1/1000 < wSq z.1 z.2 :=
  wSq_smooth.continuous.continuousAt.eventually (lt_mem_nhds hs)

theorem w_near (hs : 1/1000 < wSq v u) :
    uncurry w =ᶠ[𝓝 (v,u)] (fun z => Real.sqrt (wSq z.1 z.2)) := by
  filter_upwards [w_open hs] with z hz
  change w z.1 z.2 = _
  rw [w,max_eq_right hz.le]

theorem w_smooth₀ (hs : 1/1000 < wSq v u) : ContDiffAt ℝ 2 (uncurry w) (v,u) := by
  have hn : uncurry wSq (v,u) ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  exact (wSq_smooth.contDiffAt.sqrt hn).congr_of_eventuallyEq (w_near hs)

theorem w_margin (ht : tile j v u) : 1/1000 < wSq v u :=
  lt_of_lt_of_le (by norm_num) (wSq_lower ht)

theorem W_smooth (ht : tile j v u) : ContDiffAt ℝ 2 (uncurry (W j)) (v,u) :=
  contDiffAt_const.mul (w_smooth₀ (w_margin ht))

theorem wv (hs : 1/1000 < wSq v u) : d1 w v u = a/q*v*(w v u)⁻¹ := by
  have hn : wSq v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  have ht : HasDerivAt (fun t => wSq t u) (2*a*v/q) v := by
    apply ((((((hasDerivAt_id' v).pow 2).const_mul a).sub_const k0).const_add
      (1-p*u^2)).div_const q).congr_deriv
    norm_num
    ring
  have he := (w_near hs).comp_tendsto (show ContinuousAt (fun t => (t,u)) v by fun_prop)
  refine ((ht.sqrt hn).congr_of_eventuallyEq he).deriv.trans ?_
  rw [w,max_eq_right hs.le]
  ring

theorem wu (hs : 1/1000 < wSq v u) : d2 w v u = -p/q*u*(w v u)⁻¹ := by
  have hn : wSq v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  have ht : HasDerivAt (wSq v) (-2*p*u/q) u := by
    apply ((((((hasDerivAt_id' u).pow 2).const_mul p).const_sub 1).add_const
      (k v)).div_const q).congr_deriv
    norm_num
    ring
  have he := (w_near hs).comp_tendsto (show ContinuousAt (fun t => (v,t)) u by fun_prop)
  refine ((ht.sqrt hn).congr_of_eventuallyEq he).deriv.trans ?_
  rw [w,max_eq_right hs.le]
  ring

theorem Wv (ht : tile j v u) : d1 (W j) v u = a*v/(q*W j v u) := by
  have hh := (w_smooth₀ (w_margin ht)).differentiableAt (by norm_num)
  refine ((d1_has hh).const_mul (sgn j)).deriv.trans ?_
  rw [wv (w_margin ht)]
  cases j <;> simp only [W,sgn,Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem Wu (ht : tile j v u) : d2 (W j) v u = -p*u/(q*W j v u) := by
  have hh := (w_smooth₀ (w_margin ht)).differentiableAt (by norm_num)
  refine ((d2_has hh).const_mul (sgn j)).deriv.trans ?_
  rw [wu (w_margin ht)]
  cases j <;> simp only [W,sgn,Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,mul_inv_rev] <;> ring

end
end Peak75.Coords
