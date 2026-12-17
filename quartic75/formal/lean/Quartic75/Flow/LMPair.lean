import Quartic75.Flow.LMData

namespace Cap75
noncomputable section

/-- A simultaneous bound on two values and on their difference. -/
structure PairBound (e C u v : ℝ) : Prop where
  left : |u| ≤ C
  right : |v| ≤ C
  close : |u-v| ≤ C * e

namespace PairBound
variable {C D E e k u v x y : ℝ}

theorem nonneg (h : PairBound e C u v) : 0 ≤ C := (abs_nonneg u).trans h.left

theorem mono (h : PairBound e C u v) (he : 0 ≤ e) (hh : C ≤ D) : PairBound e D u v :=
  ⟨h.left.trans hh, h.right.trans hh, h.close.trans (mul_le_mul_of_nonneg_right hh he)⟩

theorem enlarge (h : PairBound e C u v) (hh : e ≤ E) : PairBound E C u v :=
  ⟨h.left,h.right,h.close.trans (mul_le_mul_of_nonneg_left hh h.nonneg)⟩

theorem equal (he : 0 ≤ e) (h : |u| ≤ C) : PairBound e C u u :=
  ⟨h,h, by rw [sub_self, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans h) he⟩

theorem neg (h : PairBound e C u v) : PairBound e C (-u) (-v) :=
  ⟨by simpa using h.left, by simpa using h.right,
    by rw [show -u-(-v)=-(u-v) by ring, abs_neg]; exact h.close⟩

theorem add (h : PairBound e C u v) (g : PairBound e D x y) :
    PairBound e (C+D) (u+x) (v+y) :=
  ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
   (abs_add_le _ _).trans (add_le_add h.right g.right),
   by rw [show u+x-(v+y)=(u-v)+(x-y) by ring,add_mul]
      exact (abs_add_le _ _).trans (add_le_add h.close g.close)⟩

theorem sub (h : PairBound e C u v) (g : PairBound e D x y) :
    PairBound e (C+D) (u-x) (v-y) := by simpa [sub_eq_add_neg] using h.add g.neg

theorem mul (h : PairBound e C u v) (g : PairBound e D x y) :
    PairBound e (2*C*D) (u*x) (v*y) := by
  have hn := h.nonneg
  have gn := g.nonneg
  have hcn : 0 ≤ C*e := (abs_nonneg _).trans h.close
  have hmul : C*D ≤ 2*C*D := by gcongr; linarith
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) hn).trans hmul
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) hn).trans hmul
  · rw [show u*x-v*y = u*(x-y)+(u-v)*y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ C*(D*e)+(C*e)*D := add_le_add
        (mul_le_mul h.left g.close (abs_nonneg _) hn)
        (mul_le_mul h.close g.right (abs_nonneg _) hcn)
      _ = _ := by ring

theorem inv_bounds (h : PairBound e C u v) (hk : 0 < k) (hu : 1/k ≤ u) (hv : 1/k ≤ v) :
    |u⁻¹| ≤ k ∧ |v⁻¹| ≤ k ∧ |u⁻¹-v⁻¹| ≤ k^2*(C*e) := by
  have u₀ : 0 < u := (one_div_pos.mpr hk).trans_le hu
  have v₀ : 0 < v := (one_div_pos.mpr hk).trans_le hv
  have hb {z : ℝ} (h : 1/k ≤ z) : |z⁻¹| ≤ k := by
    have z₀ : 0 < z := (one_div_pos.mpr hk).trans_le h
    rw [abs_of_pos (inv_pos.mpr z₀), ← one_div, div_le_iff₀ z₀, mul_comm]
    exact (div_le_iff₀ hk).mp h
  refine ⟨hb hu,hb hv,?_⟩
  rw [show u⁻¹-v⁻¹ = (u⁻¹*v⁻¹)*(v-u) by field_simp,abs_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul (by rw [pow_two]; exact mul_le_mul (hb hu) (hb hv) (abs_nonneg _) hk.le)
    h.close (abs_nonneg _) (sq_nonneg _)

theorem inv (h : PairBound e C u v) (he : 0 ≤ e) (hk : 0 < k)
    (hu : 1/k ≤ u) (hv : 1/k ≤ v) : PairBound e (k+k^2*C) u⁻¹ v⁻¹ := by
  obtain ⟨hu',hv',hh⟩ := h.inv_bounds hk hu hv
  have hp := h.nonneg
  have hc : k ≤ k+k^2*C := le_add_of_nonneg_right (by positivity)
  refine ⟨hu'.trans hc,hv'.trans hc,hh.trans ?_⟩
  rw [← mul_assoc]
  gcongr
  linarith

theorem inverseDerivative (h : PairBound e C u v) (g : PairBound e C x y)
    (he : 0 ≤ e) (hk : 0 < k) (hu : 1/k ≤ u) (hv : 1/k ≤ v) :
    PairBound e (4*(k+1)^3*(C+1)^2) (-x/u^2) (-y/v^2) := by
  obtain ⟨hu',hv',hh⟩ := h.inv_bounds hk hu hv
  have hn := h.nonneg
  have hm : C*k^2 + 2*k^3*C^2 ≤ 4*(k+1)^3*(C+1)^2 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hl : C*k^2 ≤ 4*(k+1)^3*(C+1)^2 :=
    (le_add_of_nonneg_right (by positivity)).trans hm
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  constructor
  · rw [abs_mul,abs_neg,abs_pow]
    exact (mul_le_mul g.left (pow_le_pow_left₀ (abs_nonneg _) hu' _) (by positivity) hn).trans hl
  · rw [abs_mul,abs_neg,abs_pow]
    exact (mul_le_mul g.right (pow_le_pow_left₀ (abs_nonneg _) hv' _) (by positivity) hn).trans hl
  · rw [show -x*u⁻¹^2 - -y*v⁻¹^2 = (y-x)*u⁻¹^2 - y*(u⁻¹+v⁻¹)*(u⁻¹-v⁻¹) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_sub_comm y x]
    have hb := (abs_add_le u⁻¹ v⁻¹).trans (add_le_add hu' hv')
    calc
      _ ≤ C*e*k^2 + C*(k+k)*(k^2*(C*e)) := by gcongr <;> first | exact g.close | exact g.right
      _ = (C*k^2 + 2*k^3*C^2)*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm he

end PairBound
end
end Cap75
