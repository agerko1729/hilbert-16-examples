import Quartic77.Full.FORealRay
import Quartic77.Full.FOArcSize

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal
open Full77.ArcSize
variable {t i : ℝ}
theorem B0_abs : |U0| ≤ 1/2 ∧ |W0| ≤ 1/2 := by
  have h := J0_bounds.2
  unfold J0 at h
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [h,sq_nonneg U0,sq_nonneg W0]
theorem J_range (ht : t∈span) : 8/100 ≤ coeff.J t ∧ coeff.J t ≤ 35/100 := by
  have h : 1 ≤ 1+t^2 ∧ 1+t^2 ≤ 2 := by
    constructor <;> nlinarith only [ht.1,ht.2,sq_nonneg t]
  rw [J_eq,rat_J]
  have hu := mul_le_mul_of_nonneg_left (show (1+t^2)^2 ≤ 4 by nlinarith only [h.1,h.2]) J0_pos.le
  have hv := mul_le_mul_of_nonneg_left (show 1 ≤ (1+t^2)^2 by nlinarith only [h.1]) J0_pos.le
  constructor <;> linarith only [J0_bounds.1,J0_bounds.2,hu,hv]
theorem L_range (ht : t∈span) : 0 ≤ coeff.L t ∧ coeff.L t ≤ 4 := by
  have hi := (rat_good.C_bounds t).2
  have hz := (J_range ht).2
  rw [L_eq]
  rw [J_eq] at hz
  rw [Rays.C,div_lt_iff₀ (rat_good.pos t)] at hi
  exact ⟨(rat_good.L_pos t).le,by linarith only [hz,hi]⟩
theorem J_abs (ht : t∈span) : |coeff.J t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [(J_range ht).1,(J_range ht).2]
theorem L_abs (ht : t∈span) : |coeff.L t| ≤ 4 := by
  rw [abs_of_nonneg (L_range ht).1]
  exact (L_range ht).2
theorem B_abs (ht : t∈span) : |coeff.B1 t| ≤ 1 ∧ |coeff.B2 t| ≤ 1 := by
  have hz := (J_range ht).2
  unfold Coeff.J Coeff.sq at hz
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [hz,sq_nonneg (coeff.B1 t),sq_nonneg (coeff.B2 t)]
theorem Bd_abs (ht : t∈span) (hi : i∈wide) : |coeff.B1d t i| ≤ 2 ∧ |coeff.B2d t i| ≤ 2 := by
  have hu := prod B0_abs.1 (abs_le.mpr ht)
  have hw := prod B0_abs.2 (abs_le.mpr ht)
  have hv : |2*i| ≤ 2 := abs_le.mpr ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  have hf : |0-2*i| ≤ 2 := by rwa [zero_sub,abs_neg]
  exact ⟨(prod (plus hu B0_abs.2) hf).trans (by norm_num),
         (prod (minus B0_abs.1 hw) hv).trans (by norm_num)⟩
theorem p_abs : |coeff.p| ≤ 2 := by
  change |p| ≤ 2
  rw [abs_le]; constructor <;> linarith only [p_bounds.1,p_bounds.2]
theorem q_abs : |coeff.q| ≤ 13 := by
  change |q| ≤ 13
  rw [abs_le]; constructor <;> linarith only [q_bounds.1,q_bounds.2]
theorem Jd_abs (ht : t∈span) (hi : i∈wide) : |coeff.Jd t i| ≤ 10 := by
  obtain ⟨ha,hb⟩ := B_abs ht
  obtain ⟨hu,hv⟩ := Bd_abs ht hi
  exact (prod (show |(2:ℝ)| ≤ 2 by norm_num) (plus (prod ha hu) (prod hb hv))).trans (by norm_num)
theorem Ld_abs (ht : t∈span) (hi : i∈wide) : |coeff.Ld t i| ≤ 200 := by
  obtain ⟨ha,hb⟩ := B_abs ht
  obtain ⟨hu,hv⟩ := Bd_abs ht hi
  exact (prod (show |(2:ℝ)| ≤ 2 by norm_num)
    (plus (prod (prod p_abs ha) hu) (prod (prod q_abs hb) hv))).trans (by norm_num)

end CertReal

end
end Full77
