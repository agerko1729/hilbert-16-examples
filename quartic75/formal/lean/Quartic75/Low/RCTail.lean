import Quartic75.Low.RCInv

/-! # Certificate for the full scalar residual -/
namespace EllipseRef
set_option autoImplicit false
variable {u v x y t : ℝ} {s : State}

structure Range (u v x y : ℝ) : Prop where
  u : |u| ≤ 2
  v : |v| ≤ 2
  x : |x| ≤ 4000
  y : |y| ≤ 4000

private theorem tail_le (h : Range u v x y) (ht : |t| ≤ 1) :
    |tail u v x y s t| ≤ (4*(s.n:ℝ)+10000)*(|(s.prev:ℝ)|+|(s.cur:ℝ)|) := by
  have hn : |(s.n:ℝ)| ≤ s.n := by simp
  have hn' : |(s.n:ℝ)+1| ≤ s.n+1 := le_of_eq (abs_of_nonneg (by positivity))
  have ht' (i : ℕ) : |t^i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have hc : |(s.cur:ℝ)| ≤ |(s.cur:ℝ)| := le_rfl
  have hp : |(s.prev:ℝ)| ≤ |(s.prev:ℝ)| := le_rfl
  have h₁ := prod (minus h.x (prod hn h.u)) hc
  have h₂ := prod (minus h.y (prod hn h.v)) hp
  have h₃ := prod (minus h.y (prod hn' h.v)) hc
  refine (plus (prod (plus h₁ h₂) (ht' s.n)) (prod h₃ (ht' (s.n+1)))).trans ?_
  linarith only [abs_nonneg (s.prev:ℝ),abs_nonneg (s.cur:ℝ),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.n) (abs_nonneg (s.prev:ℝ))]

theorem Inv.bound {f g : ℝ → ℝ} (h : Inv u v x y s f g) (hr : Range u v x y)
    (he : s.Accepted) (t : ℝ) (ht : |t| ≤ 1) :
    |op u v x y t (f t) (g t)| ≤ (budget:ℝ) := by
  have hb := minus (h.ode t ht) (tail_le (s:=s) hr ht)
  rw [add_sub_cancel_right] at hb
  refine hb.trans ?_
  have hc : (s.error:ℝ) ≤ (S:ℝ)*budget := by exact_mod_cast he.1
  simp only [State.error,Int.natCast_natAbs,Int.cast_add,Int.cast_pow,Int.cast_mul,
    Int.cast_natCast,Int.cast_abs,Int.cast_ofNat] at hc
  apply (mul_le_mul_iff_of_pos_left Sp).mp
  convert hc using 1
  unfold cost guard val
  field_simp [Sp.ne']

#print axioms Inv.bound
end EllipseRef

