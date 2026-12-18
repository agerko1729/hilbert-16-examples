import Quartic77.Field

/-!
# Exact degree from the coefficients of X⁴

Neither coefficient depends on the six ordinary controls. The U and W
axis shifts are already accounted for in the homogeneous model.
-/
namespace Quartic77
noncomputable section
open Quartic75 Model
variable (cfg : Params)

def weighted : ℚ := cfg.p * cfg.c^2 + cfg.q * cfg.e^2

theorem x_lead_unperturbed :
    (P0 cfg).lead = -2*(1+cfg.nu)*weighted cfg := by
  calc
    (P0 cfg).lead = -2*(1+cfg.nu)*(cfg.c^2+cfg.e^2)*weighted cfg := by
      simp only [P0, K, DQ, Q, DK, U, W, DU, DW, Z2, Model.sub, Model.neg, Form.lead, weighted]
      ring
    _ = _ := by rw [cfg.unit_rotation, mul_one]

theorem x_lead :
    (P cfg).lead = -2*(1+cfg.nu)*weighted cfg +
      cfg.eps*(-weighted cfg + cfg.gamma*cfg.d*(cfg.c*cfg.a2+cfg.e*cfg.a5)) := by
  have h₁ : (P1 cfg).lead =
      -weighted cfg + cfg.gamma*cfg.d*(cfg.c*cfg.a2+cfg.e*cfg.a5) := by
    calc
      (P1 cfg).lead = -(cfg.c^2+cfg.e^2)*weighted cfg +
        cfg.gamma*cfg.d*(cfg.c*cfg.a2+cfg.e*cfg.a5)*(cfg.c^2+cfg.e^2)^2 := by
        simp only [P1, K, Q, omegaD, B, U, W, Z2, Model.sub, Model.neg, Form.lead, weighted]
        ring
      _ = _ := by rw [cfg.unit_rotation]; ring
  have h₂ : (P2 cfg).lead = 0 := by
    simp only [P2, correctionD, Model.residual, R, S, U, W, DU, DW, Z2, Z3, Z4,
      Model.sub, Model.neg, Form.lead]
    ring
  change (P0 cfg).lead + cfg.eps*(P1 cfg).lead + cfg.eps^2*(P2 cfg).lead = _
  rw [x_lead_unperturbed, h₁, h₂, mul_zero, add_zero]

theorem z_lead : (H cfg).lead = -(cfg.eps^2*cfg.gamma*cfg.t5) := by
  have h₀ : (H0 cfg).lead = 0 := by simp [H0, Form.lead, Model.neg]
  have h₁ : (H1 cfg).lead = 0 := by
    simp only [H1, omegaX, Z2, Z3, Q, Qx, U, W, B, Form.lead, Model.sub, Model.neg]
    ring
  have h₂ : (H2 cfg).lead = -(cfg.gamma*cfg.t5) := by
    simp only [H2, X4, X2, Form.lead, Model.sub, Model.neg]
    ring
  change (H0 cfg).lead + cfg.eps*(H1 cfg).lead + cfg.eps^2*(H2 cfg).lead = _
  rw [h₀, h₁, h₂]
  ring

private theorem weighted_lower (h : DegreeBounds cfg) : 1 < weighted cfg := by
  calc
    1 < cfg.p := h.p_lower
    _ = cfg.p*cfg.c^2 + cfg.p*cfg.e^2 := by rw [← mul_add, cfg.unit_rotation, mul_one]
    _ ≤ weighted cfg := add_le_add le_rfl (mul_le_mul_of_nonneg_right h.pq (sq_nonneg _))

private theorem factor_le_one {a b : ℚ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : a*b ≤ 1 := by
  calc
    a*b ≤ |a*b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := mul_one _

theorem x_lead_neg (h : DegreeBounds cfg) : (P cfg).lead < 0 := by
  have hw := weighted_lower cfg h
  have hn : 0 < cfg.nu := one_div_pos.mpr h.m_pos
  have hA : cfg.c*cfg.a2+cfg.e*cfg.a5 ≤ 2 := by
    linarith only [factor_le_one cfg.c_size h.a2_size, factor_le_one cfg.e_size h.a5_size]
  have hD : cfg.gamma*cfg.d ≤ 1/2 := by
    calc
      _ ≤ 1 * (1/2) := mul_le_mul h.gamma_upper h.d_upper h.d_pos.le zero_le_one
      _ = 1/2 := one_mul _
  have hE : cfg.gamma*cfg.d*(cfg.c*cfg.a2+cfg.e*cfg.a5) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hA (mul_nonneg h.gamma_pos.le h.d_pos.le)
    linarith only [hh, hD]
  rw [x_lead]
  exact add_neg
    (mul_neg_of_neg_of_pos (by linarith only [hn]) (lt_trans zero_lt_one hw))
    (mul_neg_of_pos_of_neg h.eps_pos (by linarith only [hw, hE]))

theorem z_lead_pos (h : DegreeBounds cfg) : 0 < (H cfg).lead := by
  rw [z_lead]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (pow_pos h.eps_pos _) h.gamma_pos) h.t5_neg)

theorem degrees (h : DegreeBounds cfg) :
    (polyX cfg).totalDegree = 4 ∧ (polyZ cfg).totalDegree = 4 :=
  ⟨(P cfg).exact_degree (x_lead_neg cfg h).ne, (H cfg).exact_degree (z_lead_pos cfg h).ne'⟩

end
end Quartic77
