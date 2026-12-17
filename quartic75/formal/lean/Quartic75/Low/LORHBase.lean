import Quartic75.Low.LORHPow

/-! # Integer comparisons for the high powers in the lowest window -/
namespace LowChord.RH
noncomputable section
set_option autoImplicit false
local notation "a" => EllipseRef.A

def base (n : ℕ) : ℝ := a^734*10^2373 / (n:ℝ)^735
def center := -(EllipseRef.reference)*10^16002

private theorem scale : ((10:ℝ)^25)^735 = 10^2373*10^16002 := by
  rw [← pow_mul,← pow_add]

private theorem algebra (x y z w u g : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    -(x / (y/(z*w)) * u * g) = (-g*w)*u*(x*z / y) := by
  field_simp

theorem base_eq (n : ℕ) (hn : 0 < n) :
    -ref (Real.log (n/10^25)) = center * extra (n/10^25) * base n := by
  have ht : (0:ℝ) < n/10^25 := by positivity
  unfold ref
  rw [mul_div_right_comm, ratio ht, div_pow, scale]
  exact algebra _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)

private theorem below (n c : ℕ) (hn : 0 < n)
    (hh : c*n^735*(10^5)^734 ≤ 92020^734*10^2373) : (c:ℝ) ≤ base n := by
  have he : (c:ℝ)*n^735*((10:ℝ)^5)^734 ≤ 92020^734*10^2373 := by exact_mod_cast hh
  unfold base
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (92020/10^5:ℝ)^734 * 10^2373 := by
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact he
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a_bounds.1 _) (by positivity)

private theorem above (n c d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hh : 92021^734*10^2373*d ≤ c*n^735*(10^5)^734) : base n ≤ (c:ℝ)/d := by
  have he : (92021:ℝ)^734*10^2373*d ≤ (c:ℝ)*n^735*((10:ℝ)^5)^734 := by exact_mod_cast hh
  unfold base
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (92021/10^5:ℝ)^734 * 10^2373 * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ EllipseRef.A_pos.le a_bounds.2 _) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact he

theorem at44 : 680 ≤ base 1544 :=
  below 1544 680 (by decide) (by decide +kernel)

theorem at46 : 200 ≤ base 1546 ∧ base 1546 ≤ 280 :=
  ⟨below 1546 200 (by decide) (by decide +kernel),
    by simpa only [Nat.cast_one,div_one,Nat.cast_ofNat] using
      above 1546 280 1 (by decide) (by decide) (by decide +kernel)⟩

theorem at20 : base 2000 ≤ 1/10000 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using
    above 2000 1 10000 (by decide) (by decide) (by decide +kernel)

#print axioms at46
end
end LowChord.RH
