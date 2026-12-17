import Quartic77.Upper.Slice
import Quartic77.Upper.Lift
import Mathlib.Tactic.ComputeDegree

/-! Both denominators clear to line polynomials of degree at most five. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace LinePoly
open Polynomial Fixed
abbrev D (a : ℚ) := C (a:ℝ)

def P (x y : Polynomial ℝ) (a b : ℝ) :=
  let u := D Data.c*x-D Data.e*y
  let w := D Data.e*x+D Data.c*y
  let i := C (Fixed.Aux.U a b)
  let j := C (Fixed.Aux.W a b)
  let z := 1-u^2-w^2
  let K := 1-D Data.p*u^2-D Data.q*w^2
  let f := D Data.eps
  let S := C Fixed.Aux.sigma
  let K' := K+f*(D Data.uU*u+D Data.uW*w)
  let U := C (-2:ℝ)*(u*i+w*j)
  let V := C (-2:ℝ)*(D Data.p*u*i+D Data.q*w*j)
  let W := V+f*C (Fixed.Aux.shift (Fixed.Aux.U a b) (Fixed.Aux.W a b))
  let R := (D Data.a0+D Data.a1*z+D Data.a2*z^2)*j-
    (D Data.a3+D Data.a4*z+D Data.a5*z^2)*i-
      C (1/2:ℝ)*z*(D Data.a2*w-D Data.a5*u)*U-D Data.g*V
  let R' := R+f*(w*(D Data.r0+D Data.r1*z+D Data.r2*K)*i+u*(D Data.s0+D Data.s1*z+D Data.s2*K)*j)
  let T := D Data.t0+D Data.t1*x+D Data.t3*x^3+D Data.t5*x^5
  (y+D Data.d)*(K'*U+D Data.nu*z*W-S*(R'+f*(-D Data.t5*x^4)*C a)) +
    f*C b*(z*K'-S*T)

set_option maxHeartbeats 2000000 in
theorem degreeX (t a b : ℝ) : (P (C t) X a b).natDegree ≤ 5 := by
  simp only [P,D]
  compute_degree!

set_option maxHeartbeats 2000000 in
theorem degreeY (t a b : ℝ) : (P X (C t) a b).natDegree ≤ 5 := by
  simp only [P,D]
  compute_degree!

set_option maxHeartbeats 1000000 in
theorem value {x y : Polynomial ℝ} (t a b : ℝ) (hl : Fixed.Aux.L (y.eval t) ≠ 0) :
    (P x y a b).eval t = Fixed.Aux.L (y.eval t)*Fixed.Aux.alpha (x.eval t) (y.eval t) a b := by
  rw [regular_split]
  have eq (u w : ℝ) : Fixed.Aux.L (y.eval t)*(u + Cap77.eps*(b/Fixed.Aux.L (y.eval t))*w) =
      Fixed.Aux.L (y.eval t)*u + Cap77.eps*b*w := by field_simp
  rw [eq]
  simp only [P,D,eval_sub,eval_add,eval_mul,eval_pow,eval_neg,eval_C,eval_one]
  rfl

end LinePoly

namespace ChartLoop
open Polynomial Fixed
variable {Γ : Set Plane} (l : ChartLoop Γ)

theorem one_side : ∃ s : ℝ, ∀ t, 0 < s*Fixed.Aux.L (l.z t).2 := by
  let g := fun t => Fixed.Aux.L (l.z t).2
  have hz := l.toLoop.continuous
  have hc : Continuous g := by unfold g Fixed.Aux.L;fun_prop
  refine ⟨g 0,fun t => ?_⟩
  by_contra! hh
  have he : Continuous (fun r => g 0 * g r) := continuous_const.mul hc
  obtain ⟨u,hu⟩ := intermediate_value_univ t 0 he ⟨hh,mul_self_nonneg _⟩
  exact mul_ne_zero (l.off 0) (l.off u) hu

theorem few_x : Loop.few l.T (fun t => (l.z t).1) (fun t => (l.V t).1) 6 := by
  obtain ⟨s,hs⟩ := l.one_side
  apply l.toLoop.few_of_slice
  intro a
  refine ⟨C (-s)*LinePoly.P (C a) X 0 1,?_,?_⟩
  · intro t ht
    have hu := l.off t
    have hi := hs t
    let u := Fixed.Aux.L (l.z t).2
    refine ⟨s*u*u^2,mul_pos hi (sq_pos_of_ne_zero hu),?_⟩
    rw [eval_mul,eval_C,LinePoly.value _ _ _ (by simpa using hu),eval_C,eval_X,←ht,l.speed t]
    change -s * (u * Fixed.Aux.alphaY _ _) = s*u*u^2*(1/u^2*(-Fixed.Aux.alphaY _ _))
    field_simp
  · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (LinePoly.degreeX _ _ _)) (by norm_num)

theorem few_y : Loop.few l.T (fun t => (l.z t).2) (fun t => (l.V t).2) 6 := by
  obtain ⟨s,hs⟩ := l.one_side
  apply l.toLoop.swap.few_of_slice
  intro a
  refine ⟨C s*LinePoly.P X (C a) 1 0,?_,?_⟩
  · intro t ht
    change (l.z t).2 = a at ht
    change ∃ β : ℝ, 0 < β ∧ (C s*LinePoly.P X (C a) 1 0).eval (l.z t).1 = β*(l.V t).2
    have hu := l.off t
    have hi := hs t
    let u := Fixed.Aux.L (l.z t).2
    refine ⟨s*u*u^2,mul_pos hi (sq_pos_of_ne_zero hu),?_⟩
    rw [eval_mul,eval_C,LinePoly.value _ _ _ (by simpa [←ht] using hu),eval_C,eval_X,←ht,l.speed t]
    change s * (u * Fixed.Aux.alphaX _ _) = s*u*u^2*(1/u^2*Fixed.Aux.alphaX _ _)
    field_simp
  · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (LinePoly.degreeY _ _ _)) (by norm_num)
end ChartLoop

end
end Quartic77.Upper
