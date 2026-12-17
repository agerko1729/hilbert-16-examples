import Quartic77.Flow.Definitions
import Quartic77.ConcreteBounds

/-! # Geometry and sizes used by the clipped central flow -/

namespace Quartic77.Fixed
noncomputable section

set_option exponentiation.threshold 512

theorem field_lipschitz : LocallyLipschitz field := Concrete.system_lipschitz

namespace Data

theorem p_bounds : 10132/10000 ≤ p ∧ p ≤ 10133/10000 := Concrete.p_bounds
theorem q_bounds : 104915/10000 ≤ q ∧ q ≤ 104916/10000 := Concrete.q_bounds
theorem d_bounds : 28/100 < d ∧ d < 29/100 := Concrete.d_bounds
theorem gamma_bounds : 1/2 < gamma ∧ gamma < 1 := Concrete.gamma_bounds
theorem unit_rotation : c^2 + e^2 = 1 := Concrete.unit_rotation
theorem c_bounds : 93/100 < c ∧ c < 94/100 := by
  change 93/100 < Concrete.c ∧ Concrete.c < 94/100
  norm_num [Concrete.c,Input.approx,Params.c,Input.w0,Input.scale]
theorem e_bounds : 35/100 < e ∧ e < 36/100 := by
  change 35/100 < Concrete.e ∧ Concrete.e < 36/100
  norm_num [Concrete.e,Input.approx,Params.e,Input.w0,Input.scale]
theorem c_size : |c| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [c_bounds.1,c_bounds.2]
theorem e_size : |e| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [e_bounds.1,e_bounds.2]
theorem gamma_size : |gamma| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith only [gamma_bounds.1,gamma_bounds.2]
theorem p_size : |p| ≤ 13 := by rw [abs_le]; constructor <;> linarith only [p_bounds.1,p_bounds.2]
theorem q_size : |q| ≤ 13 := by rw [abs_le]; constructor <;> linarith only [q_bounds.1,q_bounds.2]
theorem uU_size : |uU| ≤ 100 := Concrete.raw_sizes.2.2.2.2.1.trans (by norm_num)
theorem uW_size : |uW| ≤ 100 := Concrete.raw_sizes.2.2.2.2.2.trans (by norm_num)

theorem correction_sizes :
    |r0| ≤ 20000 ∧ |r1| ≤ 20000 ∧ |r2| ≤ 20000 ∧
    |s0| ≤ 20000 ∧ |s1| ≤ 20000 ∧ |s2| ≤ 20000 := by
  rcases Concrete.raw_sizes with ⟨h₁,h₂,h₃,h₄,_⟩
  simp only [r0,r1,r2,s0,s1,s2,abs_le] at *
  repeat' constructor
  all_goals linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
theorem a0_size : |a0| ≤ 6 := Concrete.pressure_bounds.1
theorem a1_size : |a1| ≤ 6 := Concrete.pressure_bounds.2.1
theorem a2_size : |a2| ≤ 6 := Concrete.pressure_bounds.2.2.1
theorem a3_size : |a3| ≤ 6 := Concrete.pressure_bounds.2.2.2.1
theorem a4_size : |a4| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.1
theorem a5_size : |a5| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.1
theorem g_size : |g| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.2.1
theorem t0_size : |t0| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.2.2.1
theorem t1_size : |t1| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.2.2.2.1
theorem t3_size : |t3| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.2.2.2.2.1
theorem t5_size : |t5| ≤ 6 := Concrete.pressure_bounds.2.2.2.2.2.2.2.2.2.2
end Data

namespace Chart

theorem m_eq : m = 2789 := by change ((2789:ℚ):ℝ) = 2789; norm_num
theorem m_bounds : 2788 < m ∧ m < 2790 := by rw [m_eq]; norm_num
theorem m_pos : 0 < m := by linarith only [m_bounds.1]

private theorem real_bounds {x y z : ℚ} (h : x < y ∧ y < z) :
    (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < (z : ℝ) := ⟨Rat.cast_lt.mpr h.1, Rat.cast_lt.mpr h.2⟩

theorem p_bounds : (101/100 : ℝ) < Data.p ∧ (Data.p : ℝ) < 11/10 := by
  have h : (101/100 : ℚ) < Data.p ∧ Data.p < 11/10 := by
    constructor <;> linarith only [Data.p_bounds.1,Data.p_bounds.2]
  have hr := real_bounds h
  push_cast at hr
  exact hr

theorem q_bounds : (104/10 : ℝ) < Data.q ∧ (Data.q : ℝ) < 105/10 := by
  have h : (104/10 : ℚ) < Data.q ∧ Data.q < 105/10 := by
    constructor <;> linarith only [Data.q_bounds.1,Data.q_bounds.2]
  have hr := real_bounds h
  push_cast at hr
  exact hr

theorem d_bounds : (28/100 : ℝ) < Data.d ∧ (Data.d : ℝ) < 29/100 := by
  have hr := real_bounds Data.d_bounds
  push_cast at hr
  exact hr

theorem rotation_bounds : (93/100:ℝ) < Data.c ∧ (Data.c:ℝ) < 94/100 ∧
    (35/100:ℝ) < Data.e ∧ (Data.e:ℝ) < 36/100 := by
  have hc := real_bounds Data.c_bounds
  have he := real_bounds Data.e_bounds
  push_cast at hc he
  exact ⟨hc.1,hc.2,he⟩

theorem unit_rotation : (Data.c:ℝ)^2 + (Data.e:ℝ)^2 = 1 := by
  exact_mod_cast Data.unit_rotation

theorem Q_formula (x y : ℝ) : Q x y = 1 - x^2 - y^2 := by
  unfold Q Aux.Q Aux.U Aux.W
  linear_combination -(x^2+y^2)*unit_rotation

end Chart

theorem Dyadic.ChordForm.xi_range : 1/1000 < Dyadic.Contact.xi ∧ Dyadic.Contact.xi < 1/200 := by
  norm_num [Dyadic.Contact.xi,Input.xi,Input.scale]

namespace Dyadic.Contact

theorem xi_height : Real.log (Q xi) + Real.log (K xi)/Chart.m = Chart.T := rfl

theorem wallU (x : ℚ) : (Concrete.U x : ℝ) = Aux.U x (-Data.d) := by
  change ((Data.c*x + Data.e*Data.d : ℚ) : ℝ) = (Data.c:ℝ)*x - Data.e*(-(Data.d:ℝ))
  push_cast
  ring

theorem wallW (x : ℚ) : (Concrete.W x : ℝ) = Aux.W x (-Data.d) := by
  change ((Data.e*x - Data.c*Data.d : ℚ) : ℝ) = (Data.e:ℝ)*x + Data.c*(-(Data.d:ℝ))
  push_cast
  ring

theorem wallQ (x : ℚ) : (Concrete.Q x : ℝ) = Q x := by
  rw [Concrete.wallQ]
  push_cast
  rw [wallU, wallW]
  rfl

theorem wallK (x : ℚ) : (Concrete.K x : ℝ) = K x := by
  unfold Concrete.K
  push_cast
  rw [wallU, wallW]
  rfl

theorem xi_stationary :
    Chart.m*xi*K xi + Q xi*((Data.p:ℝ)*Data.c*Aux.U xi (-Data.d) +
      (Data.q:ℝ)*Data.e*Aux.W xi (-Data.d)) = 0 := by
  have h := congrArg (fun z : ℚ => (z:ℝ)) Concrete.tangency
  push_cast at h
  rw [wallK,wallQ,wallU,wallW] at h
  rw [Chart.m_eq]
  exact h

theorem xi_Q : 9/10 ≤ Q xi ∧ Q xi ≤ 93/100 := by
  unfold Q
  rw [Chart.Q_formula]
  have h := ChordForm.xi_range
  have hd := Chart.d_bounds
  constructor <;> nlinarith only [h.1,h.2,hd.1,hd.2]

theorem xi_K : 1/10 ≤ K xi ∧ K xi ≤ 1 := by
  have hq := Chart.q_bounds
  have hp := Chart.p_bounds
  let u := Aux.U xi (-Data.d)
  let w := Aux.W xi (-Data.d)
  have h : u^2 + w^2 < 85/1000 := by
    have he := Chart.Q_formula xi (-Data.d)
    change 1-u^2-w^2 = _ at he
    have hx := ChordForm.xi_range
    have hd := Chart.d_bounds
    nlinarith only [hx.1,hx.2,hd.1,hd.2,he]
  have h₁ := mul_le_mul_of_nonneg_right hp.2.le (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right hq.2.le (sq_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_right hp.1.le (sq_nonneg u)
  have h₄ := mul_le_mul_of_nonneg_right hq.1.le (sq_nonneg w)
  change 1/10 ≤ 1-(Data.p:ℝ)*u^2-(Data.q:ℝ)*w^2 ∧ 1-(Data.p:ℝ)*u^2-(Data.q:ℝ)*w^2 ≤ 1
  constructor <;> linarith only [h,h₁,h₂,h₃,h₄,sq_nonneg u,sq_nonneg w]
end Dyadic.Contact

open Dyadic.Contact in
theorem Chart.T_ceiling : Chart.T ≤ -7/100 := by
  have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/10) xi_Q.1)
  have k := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by linarith only [xi_K.1]) xi_K.2) Chart.m_pos.le
  rw [← xi_height]
  linarith only [h,k,xi_Q.2]

end
end Quartic77.Fixed
