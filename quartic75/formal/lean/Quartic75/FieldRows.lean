import Quartic75.FieldChart
import Quartic75.FieldCorrection

/-!
# Shift and correction for the two axes

The identities below check the polynomial numerator after integration
by parts. They do not assume the existence of a family of ovals and
do not differentiate the moving contour integrals.
-/
namespace Quartic75.Rows
noncomputable section
open Data

def energyWeight (a b f : ℚ) (Q : ℝ) : ℝ :=
  ((m:ℝ)-1)*a + (m:ℝ)*b*Q + ((m:ℝ)+3/2)*f*Q^2

def A (k u b f : ℚ) (Q : ℝ) : ℝ := axisA k u b f + axisD k u f * Q
def B (k u b f : ℚ) (Q : ℝ) : ℝ := axisB k u b f - axisD k u f * Q

/-- Numerator from one row after adding the shift and the period correction. -/
def numerator (k u a b f : ℚ) (Q K : ℝ) : ℝ :=
  (u:ℝ)*energyWeight a b f Q + (k*Q+m*K)*(B k u b f Q - A k u b f Q)
    - 2*((k:ℝ)-1-k*Q+K)*(((m:ℝ)-1)*B k u b f Q - Q*axisD k u f)

private theorem row (k u a b f : ℚ) (Q K : ℝ) (hk : 1 < k) :
    numerator k u a b f Q K = (u:ℝ)*axisE k a b f := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by linarith)
  have hm : (m:ℝ) > 1 := by exact_mod_cast (show m > 1 by linarith [m_bounds.1])
  have h1 : (m:ℝ)-1 ≠ 0 := by linarith
  have h2 : (m:ℝ)+1 ≠ 0 := by linarith
  unfold numerator A B axisA axisB axisC axisD energyWeight axisE axisT
  push_cast
  field_simp
  ring

theorem axis_numerators (Q K : ℝ) :
    numerator p uU a0 a1 a2 Q K = ((m:ℝ)-1)*y5 ∧
    numerator q uW a3 a4 a5 Q K = ((m:ℝ)-1)*y6 := by
  obtain ⟨hp,hpq,_⟩ := parameters
  have hU : axisE p a0 a1 a2 ≠ 0 := by linarith [axisU_pos]
  have hW : axisE q a3 a4 a5 ≠ 0 := by linarith [axisW_neg]
  constructor
  · rw [row _ _ _ _ _ _ _ hp, ← Rat.cast_mul, uU, div_mul_cancel₀ _ hU]
    push_cast; ring
  · rw [row _ _ _ _ _ _ _ (hp.trans hpq), ← Rat.cast_mul, uW, div_mul_cancel₀ _ hW]
    push_cast; ring

def chi (Q K : ℝ) : ℝ := y1*K + y2 + y3*(1-Q)

theorem correction_eq (u w i j : ℝ) :
    let Q := Aux.Q u w
    Aux.correction u w i j =
      chi Q (Aux.K u w)*(u*j - w*i) + y4*u*j
        + (u*A p uU a1 a2 Q*j + w*B p uU a1 a2 Q*i)
        - (w*A q uW a4 a5 Q*i + u*B q uW a4 a5 Q*j) := by
  simp only [Aux.correction,chi,A,B,r0,r1,r2,s0,s1,s2]
  push_cast
  ring

end
end Quartic75.Rows
