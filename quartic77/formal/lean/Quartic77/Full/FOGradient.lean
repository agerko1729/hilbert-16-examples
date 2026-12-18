import Quartic77.Full.FODeriv

/-! # Conditioning of the implicit radius as a function of energy -/
namespace Full77
open Quartic77.Fixed Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Radial
def val (J L v : ℝ) := Real.log (1-J*v^2)+Real.log (1-L*v^2)/Chart.m
def speed (J L v : ℝ) := 2*v*(J/(1-J*v^2)+L/(Chart.m*(1-L*v^2)))
def acc (J L v : ℝ) := 2*J*(1+J*v^2)/(1-J*v^2)^2 +
    2*L*(1+L*v^2)/(Chart.m*(1-L*v^2)^2)

structure Safe (J L v : ℝ) : Prop where
  Jlo : 6/100 ≤ J
  Jhi : J ≤ 1
  Llo : 0 ≤ L
  Lhi : L ≤ 4
  vlo : 4/10 ≤ v
  vhi : v ≤ 11/10
  Qlo : 9/10 ≤ 1-J*v^2
  Klo : 5/100 ≤ 1-L*v^2

namespace Safe
variable {J L v : ℝ} (S : Safe J L v)
include S

theorem J_pos : 0 < J := lt_of_lt_of_le (by norm_num) S.Jlo
theorem v_pos : 0 < v := lt_of_lt_of_le (by norm_num) S.vlo
theorem Q_pos : 0 < 1-J*v^2 := lt_of_lt_of_le (by norm_num) S.Qlo
theorem K_pos : 0 < 1-L*v^2 := lt_of_lt_of_le (by norm_num) S.Klo
theorem Qhi : 1-J*v^2 ≤ 1 := sub_le_self _ (mul_nonneg S.J_pos.le (sq_nonneg _))
theorem Khi : 1-L*v^2 ≤ 1 := sub_le_self _ (mul_nonneg S.Llo (sq_nonneg _))

theorem val_der : HasDerivAt (val J L) (-speed J L v) v := by
  have hd (s : ℝ) (hs : 0 < 1-s*v^2) :=
    (((hasDerivAt_id v).pow 2).const_mul s |>.const_sub 1).log hs.ne'
  refine ((hd J S.Q_pos).add ((hd L S.K_pos).div_const Chart.m)).congr_deriv ?_
  dsimp only [Pi.pow_apply,id_eq,speed]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem speed_der : HasDerivAt (speed J L) (acc J L v) v := by
  have hd (s : ℝ) := (((hasDerivAt_id v).pow 2).const_mul s).const_sub 1
  have hq := (hasDerivAt_const v J).div (hd J) S.Q_pos.ne'
  have hk := (hasDerivAt_const v L).div ((hd L).const_mul Chart.m)
    (mul_pos Chart.m_pos S.K_pos).ne'
  refine (((hasDerivAt_id v).const_mul 2).mul (hq.add hk)).congr_deriv ?_
  dsimp only [Pi.pow_apply,id_eq,Pi.div_apply,Pi.add_apply,acc]
  have hk' : 1-v^2*L ≠ 0 := by rw [mul_comm]; exact S.K_pos.ne'
  field_simp [Chart.m_pos.ne',S.Q_pos.ne',S.K_pos.ne',hk']
  ring

theorem speed_bounds : 1/25 ≤ speed J L v ∧ speed J L v ≤ 4 := by
  have h₁ : 6/100 ≤ J/(1-J*v^2) := (le_div_iff₀ S.Q_pos).mpr (by linarith only [S.Jlo,S.Qhi])
  have h₂ : J/(1-J*v^2) ≤ 12/10 := (div_le_iff₀ S.Q_pos).mpr (by linarith only [S.Jhi,S.Qlo])
  have h₃ := div_nonneg S.Llo (mul_pos Chart.m_pos S.K_pos).le
  have h₄ : L/(Chart.m*(1-L*v^2)) ≤ 2/10 := (div_le_iff₀ (mul_pos Chart.m_pos S.K_pos)).mpr (by
    have h := mul_le_mul Chart.m_bounds.1.le S.Klo (by norm_num) Chart.m_pos.le
    linarith only [h,S.Lhi])
  have hl := mul_le_mul S.vlo (add_le_add h₁ h₃) (by norm_num) S.v_pos.le
  have hu := mul_le_mul S.vhi (add_le_add h₂ h₄) (by linarith only [h₁,h₃]) (by norm_num)
  unfold speed
  constructor <;> linarith only [hl,hu]

theorem speed_pos : 0 < speed J L v := lt_of_lt_of_le (by norm_num) S.speed_bounds.1

theorem acc_bounds : 0 ≤ acc J L v ∧ acc J L v ≤ 20 := by
  have hj := S.J_pos
  have hl := S.Llo
  have hm := Chart.m_pos
  have hq := S.Q_pos
  have hk := S.K_pos
  unfold acc
  refine ⟨by positivity,?_⟩
  have hq' := mul_le_mul S.Qlo S.Qlo (by norm_num) hq.le
  have hk' := mul_le_mul S.Klo S.Klo (by norm_num) hk.le
  have hd := mul_le_mul Chart.m_bounds.1.le hk' (by norm_num) hm.le
  have ha := mul_le_mul S.Jhi (show 1+J*v^2 ≤ 2 by linarith only [hq]) (by positivity) (by norm_num)
  have hb := mul_le_mul S.Lhi (show 1+L*v^2 ≤ 2 by linarith only [hk]) (by positivity) (by norm_num)
  have ht : 2*J*(1+J*v^2)/(1-J*v^2)^2 ≤ 10 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ha,hq'])
  have hu : 2*L*(1+L*v^2)/(Chart.m*(1-L*v^2)^2) ≤ 10 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hb,hd])
  linarith only [ht,hu]

end Safe
end Radial

theorem Rays.Regular.lam_inv {r : Rays} (G : r.Regular) (t : ℝ) {h : ℝ} (hh : h ∈ band) :
    d2 r.lam t h = -(Radial.speed (r.J t) (r.L t) (r.lam t h))⁻¹ := by
  rw [G.lam_2 t hh, Radial.speed, ← r.Q_eq, ← r.K_eq]
  have he : r.J t/r.Q t h + r.L t/(Chart.m*r.K t h) =
      r.den t h/(Chart.m*r.K t h*r.Q t h) := by
    unfold Rays.den
    field_simp [Chart.m_pos.ne',(G.Q_pos t hh).ne',(G.K_pos t hh).ne']
  rw [he]
  field_simp [Chart.m_pos.ne',(G.lam_pos t hh).ne',(G.den_pos t hh).ne',
    (G.Q_pos t hh).ne',(G.K_pos t hh).ne']

end
end Full77
