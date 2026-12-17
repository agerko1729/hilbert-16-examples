import Quartic75.Low.RCChain

/-!
# Recovering the two moments from the chains

One solution starts at one and ends at the wall. The other starts
at the wall and ends at the smaller of the two axis values. Both
are traversed in the decreasing direction.
-/
namespace EllipseRef
open Quartic75
set_option autoImplicit false

private theorem FF_one (α C R : ℝ) : FF α C R 1 = (S:ℝ)*R^α := by
  unfold FF Q
  rw [show C+(R-C)*1^2 = R by ring]

private theorem FF_area (C R : ℝ) :
    (∫ t in (0:ℝ)..1, FF (Chart.m-1) C R t) = (S:ℝ)*moment C R := by
  unfold FF Q moment
  rw [intervalIntegral.integral_const_mul]

private theorem area_box {x : ℝ} {y z : ℤ} {n : ℕ} (hn : n ≤ 6)
    (hz : |(z:ℝ)-32*((S:ℝ)*x)| ≤ 32*(n:ℝ)*1212*budget)
    (hy : |32*y-z| ≤ 32*budget) : Within (Box.around y (9000*budget)) x := by
  have hy' : |32*(y:ℝ)-z| ≤ 32*(budget:ℝ) := by exact_mod_cast hy
  rw [abs_le] at hz hy'
  have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast hn
  apply Within.around
  rw [abs_le,Int.cast_mul,Int.cast_ofNat]
  constructor <;> linarith only [hz.1,hz.2,hy'.1,hy'.2,
    mul_le_mul_of_nonneg_right hn' budget_nn,budget_nn]

theorem assemble {a c r : Box} {R : ℝ} {n m : ℕ} {x y z w q1 q2 q3 : ℤ}
    (ha : Within a (Chart.m-1)) (hc : Within c (L/A)) (hr : Within r R)
    (u : Chain a (Box.num 1) r n 0 32 S x z) (v : Chain a c r m 32 0 x y w)
    (hs : n+m ≤ 6) (h1 : |32*q1-z| ≤ 32*budget) (h2 : |32*q2-(-w)| ≤ 32*budget)
    (h3 : q3 = x) :
    Within (Box.around q1 (9000*budget)) (moment 1 R) ∧
    Within (Box.around q2 (9000*budget)) (moment (L/A) R) ∧
    Within (Box.around q3 (9000*budget)) (R^(Chart.m-1:ℝ)) := by
  have hun : n ≤ 6 := by omega
  have hvn : m ≤ 6 := by omega
  obtain ⟨he,hu⟩ := u.enclose ha Within.one hr 0 (by omega) (by simp [FF,Q])
  have heq : (↑(32:ℤ):ℝ)/32 = 1 := by norm_num
  simp only [Nat.zero_add,heq,FF_one] at he
  obtain ⟨_,hv⟩ := v.enclose ha hc hr n hs (by simpa only [heq,FF_one] using he)
  simp only [heq,Int.cast_zero,zero_div] at hu hv
  rw [FF_area] at hu
  rw [intervalIntegral.integral_symm,FF_area] at hv
  have hw : |(↑(-w):ℝ)-32*((S:ℝ)*moment (L/A) R)| ≤ 32*(m:ℝ)*1212*budget := by
    rw [Int.cast_neg,show -(w:ℝ)-32*((S:ℝ)*moment (L/A) R) =
      -((w:ℝ)-32*(-((S:ℝ)*moment (L/A) R))) by ring,abs_neg]
    exact hv
  refine ⟨area_box hun hu h1,area_box hvn hw h2,?_⟩
  rw [h3]
  apply Within.around
  rw [abs_sub_comm,Int.cast_mul,Int.cast_ofNat]
  have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast hun
  linarith only [he,mul_le_mul_of_nonneg_right hn' budget_nn,budget_nn]

#print axioms assemble
end EllipseRef
