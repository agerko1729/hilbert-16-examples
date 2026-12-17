import Quartic77.Full.FOCtrl
import Quartic77.Full.FOForm
import Quartic77.Flow.Bounds

/-! # Coefficient bounds for the angular forms -/
namespace Full77.Coeff
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

private lemma bound {x n : ℚ} {C : ℝ} (h : |x| ≤ n) (hn : (n:ℝ) ≤ C) :
    Ctrl (fun _ _ _ => (x:ℝ)) C := by
  have hv : |(x:ℝ)| ≤ (n:ℝ) := by exact_mod_cast h
  exact Ctrl.const (hv.trans hn)

theorem g : Ctrl (fun _ _ _ => (Data.g:ℝ)) 10 := bound Data.g_size (by norm_num)
theorem a0 : Ctrl (fun _ _ _ => (Data.a0:ℝ)) 10 := bound Data.a0_size (by norm_num)
theorem a1 : Ctrl (fun _ _ _ => (Data.a1:ℝ)) 10 := bound Data.a1_size (by norm_num)
theorem a2 : Ctrl (fun _ _ _ => (Data.a2:ℝ)) 10 := bound Data.a2_size (by norm_num)
theorem a3 : Ctrl (fun _ _ _ => (Data.a3:ℝ)) 10 := bound Data.a3_size (by norm_num)
theorem a4 : Ctrl (fun _ _ _ => (Data.a4:ℝ)) 10 := bound Data.a4_size (by norm_num)
theorem a5 : Ctrl (fun _ _ _ => (Data.a5:ℝ)) 10 := bound Data.a5_size (by norm_num)
theorem t0 : Ctrl (fun _ _ _ => (Data.t0:ℝ)) 10 := bound Data.t0_size (by norm_num)
theorem t1 : Ctrl (fun _ _ _ => (Data.t1:ℝ)) 10 := bound Data.t1_size (by norm_num)
theorem t3 : Ctrl (fun _ _ _ => (Data.t3:ℝ)) 10 := bound Data.t3_size (by norm_num)
theorem t5 : Ctrl (fun _ _ _ => (Data.t5:ℝ)) 10 := bound Data.t5_size (by norm_num)
theorem gamma : Ctrl (fun _ _ _ => (Data.gamma:ℝ)) 10 := bound Data.gamma_size (by norm_num)
theorem c : Ctrl (fun _ _ _ => (Data.c:ℝ)) 10 := bound Data.c_size (by norm_num)
theorem e : Ctrl (fun _ _ _ => (Data.e:ℝ)) 10 := bound Data.e_size (by norm_num)
theorem d : Ctrl (fun _ _ _ => (Data.d:ℝ)) 10 := Ctrl.const (by rw [abs_le]; constructor <;> linarith only [d_bounds.1,d_bounds.2])
theorem p : Ctrl (fun _ _ _ => (Data.p:ℝ)) 20 := bound Data.p_size (by norm_num)
theorem q : Ctrl (fun _ _ _ => (Data.q:ℝ)) 20 := bound Data.q_size (by norm_num)
theorem uU : Ctrl (fun _ _ _ => (Data.uU:ℝ)) 100 := bound Data.uU_size (by norm_num)
theorem uW : Ctrl (fun _ _ _ => (Data.uW:ℝ)) 100 := bound Data.uW_size (by norm_num)

theorem m : Ctrl (fun _ _ _ => Chart.m) 3000 := Ctrl.const
  ((abs_of_pos Chart.m_pos).le.trans (by linarith only [Chart.m_bounds.2]))

theorem im : Ctrl (fun _ _ _ => Chart.m⁻¹) 1 := Ctrl.const (by
  rw [abs_of_pos (inv_pos.mpr Chart.m_pos),←one_div,div_le_iff₀ Chart.m_pos]
  linarith only [Chart.m_bounds.1])

theorem one : Ctrl (fun _ _ _ => 1) 1 := Ctrl.const (by norm_num)
theorem two : Ctrl (fun _ _ _ => 2) 2 := Ctrl.const (by norm_num)

theorem eps_ctrl : Ctrl (fun b _ _ => step b) 1 := by
  have h : eps ≤ tiny := by
    have hv := pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide : 1 ≤ 10)
    rw [pow_one] at hv
    exact eps_small.le.trans hv
  have hc : Cap75.PairBound tiny 1 (step true) (step false) := by
    refine ⟨?_,by norm_num [step],?_⟩
    · change |eps| ≤ 1
      rw [abs_of_pos eps_pos]
      linarith only [h,tiny_small]
    · change |eps-0| ≤ 1*tiny
      simpa only [sub_zero,abs_of_pos eps_pos,one_mul] using h
  exact Ctrl.of_twin (fun _ _ _ _ => contDiffAt_const)
    (fun _ _ _ _ _ _ => Cap75.Twin.constant tiny_pos.le hc)

end
end Full77.Coeff
