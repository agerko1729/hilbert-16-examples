import Quartic75.FieldSizes

/-! # Exact degree and change in coefficients under perturbation -/

namespace Quartic75
noncomputable section
open Model Data

private theorem perturbation {t a b : ℚ} (ht : 0 < t) (ht' : t < (1/10:ℚ)^30)
    (ha : |a| ≤ 10^9) (hb : |b| ≤ 10^9) : |t*a+t^2*b| ≤ 2*10^9*t := by
  have h : t ≤ 1 := by linarith
  calc
    _ ≤ |t*a| + |t^2*b| := abs_add_le _ _
    _ = t*|a| + t^2*|b| := by rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (pow_pos ht _)]
    _ ≤ t*10^9 + t^2*10^9 := add_le_add
          (mul_le_mul_of_nonneg_left ha ht.le) (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    _ ≤ 2*10^9*t := by nlinarith

private theorem assembled_bound (A B C : Form 4) (i : Fin 2 →₀ ℕ)
    (hb : |B.poly.coeff i| ≤ 10^9) (hc : |C.poly.coeff i| ≤ 10^9) :
    |(assemble A B C).poly.coeff i - A.poly.coeff i| ≤ 2*10^9*eps := by
  simp only [assemble, Form.poly, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  rw [add_assoc, add_sub_cancel_left]
  exact perturbation eps_pos eps_small hb hc

theorem coefficient_perturbation (i : Fin 2 →₀ ℕ) :
    |polyX.coeff i - P0.poly.coeff i| ≤ 2*10^9*eps ∧
    |polyZ.coeff i - H0.poly.coeff i| ≤ 2*10^9*eps := by
  obtain ⟨_,hp,hp',_,hh,hh'⟩ := coefficient_bounds i
  exact ⟨assembled_bound P0 P1 P2 i hp hp', assembled_bound H0 H1 H2 i hh hh'⟩

theorem x_lead_unperturbed :
    P0.lead = -2*(1+nu)*(c^2+e^2)*(p*c^2+q*e^2) := by
  simp only [P0,K,DQ,Q,DK,U,W,DU,DW,Z2,Form.sub,Form.neg,Form.lead]
  ring

private theorem weighted_positive : 1 < p*c^2 + q*e^2 := by
  obtain ⟨hp,hq,_⟩ := parameters
  have := mul_le_mul_of_nonneg_right hq.le (sq_nonneg e)
  calc
    1 < p := hp
    _ = p*c^2 + p*e^2 := by rw [← mul_add, unit_rotation, mul_one]
    _ ≤ p*c^2 + q*e^2 := add_le_add_right this _

theorem x_lead_neg : P.lead < 0 := by
  have ha : P0.lead < -2 := by
    rw [x_lead_unperturbed, unit_rotation]
    nlinarith only [nu_pos, weighted_positive, mul_pos nu_pos (lt_trans zero_lt_one weighted_positive)]
  have hb := (coefficient_perturbation (Finsupp.single 0 4)).1
  rw [polyX, Form.coeff_lead, Form.coeff_lead, abs_le] at hb
  linarith only [hb.2, eps_small, ha]

/-- In the second component the first two powers of ε cancel along the X-axis. -/
theorem z_lead : H.lead = -(eps^2*gamma*t5) := by
  have h0 : H0.lead = 0 := by simp [H0,Form.lead,Form.neg]
  have h1 : H1.lead = 0 := by
    simp only [H1,omegaX,Z2,Z3,Q,Qx,U,W,Model.B,Form.lead,Form.sub,Form.neg]
    ring
  have h2 : H2.lead = -(gamma*t5) := by
    simp only [H2,X4,X2,Form.lead,Form.sub,Form.neg]
    ring
  change H0.lead + eps*H1.lead + eps^2*H2.lead = _
  rw [h0,h1,h2]
  ring

theorem z_lead_pos : 0 < H.lead := by
  have ht5 : t5 < 0 := by linarith [t5_bounds.2]
  obtain ⟨_,_,_,_,_,_,_,hg,_⟩ := parameters
  rw [z_lead]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (pow_pos eps_pos _) hg) ht5)

theorem degrees : polyX.totalDegree = 4 ∧ polyZ.totalDegree = 4 :=
  ⟨P.exact_degree x_lead_neg.ne, H.exact_degree z_lead_pos.ne'⟩

theorem degree_four : polyX.totalDegree = 4 ∧ polyZ.totalDegree ≤ 4 :=
  ⟨degrees.1, degrees.2.le⟩

end
end Quartic75
