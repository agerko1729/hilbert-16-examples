import Quartic75.Deep.DPContactX
import Quartic75.Deep.DPGeometry

/-! # Bounds on the velocities and accelerations of the ordinates -/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}
local notation "q" => (Data.q:ℝ)

namespace Wall

theorem radial (ht : Good l) (i : Bool) : r l*(1-(y i l)^2) = Q (x i l) := by
  have hp : 0 < 1-Q (x i l)/r l := Real.sqrt_pos.mp (ht.y_pos i)
  rw [y,Real.sq_sqrt hp.le]
  field_simp [ht.r_pos.ne']
  ring

theorem y_speed (ht : Good l) (i : Bool) :
    2*r l*y i l*deriv (y i) l = (tau l/q)*(1-(y i l)^2) - Q' (x i l)*deriv (x i) l := by
  have he : (fun z => r z*(1-(y i z)^2)) =ᶠ[𝓝 l] (fun z => Q (x i z)) :=
    ht.eventually.mono fun _ hz => radial hz i
  have ha := (r_der l).mul ((((ht.y_der i).hasDerivAt.pow 2).const_sub 1))
  have hb := (qd (x i l)).comp l (ht.x_der i).hasDerivAt
  have hc := ha.unique (hb.congr_of_eventuallyEq he)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hc
  linarith only [hc]

theorem y_denom (ht : Good l) (i : Bool) : 1/1000 ≤ 2*r l*y i l := by
  linarith only [mul_le_mul ht.turn.1.le (ht.y_mem i).1.le (by norm_num) ht.r_pos.le]

theorem y_one (ht : Good l) (i : Bool) : |1-(y i l)^2| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith only [(ht.y_mem i).1,(ht.y_mem i).2],by nlinarith only [sq_nonneg (y i l)]⟩

export LateChord.Wall (yVel)

theorem y_rate (ht : Good l) (i : Bool) : deriv (y i) l = yVel i l := by
  unfold yVel
  apply (eq_div_iff (show 2*r l*y i l ≠ 0 by linarith only [y_denom ht i])).mpr
  exact (_root_.mul_comm _ _).trans (y_speed ht i)

end Wall

theorem Good.y_bound (ht : Good l) (i : Bool) : |deriv (y i) l| ≤ 100 := by
  rw [Wall.y_rate ht i,Wall.yVel]
  have hp := Wall.rp ht
  have h1 := Wall.bm ((abs_of_pos hp.1).le.trans hp.2) (Wall.y_one ht i)
  have h2 := Wall.bm (Wall.qsmall (ht.x_mem i)) (ht.x_small i)
  exact (Wall.bd (Wall.bs h1 h2) (Wall.y_denom ht i) (by norm_num)).trans (by norm_num)

theorem Good.y_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (y i)) l := by
  have dy := ht.y_der i
  have dp := (Wall.qd2 (x i l)).differentiableAt.comp l (ht.x_der i)
  have da := (Wall.rdp l).differentiableAt.mul ((dy.pow 2).const_sub 1)
  have db := ((r_der l).differentiableAt.const_mul 2).mul dy
  have hn : 2*r l*y i l ≠ 0 := by linarith only [Wall.y_denom ht i]
  have dv : DifferentiableAt ℝ (Wall.yVel i) l := (da.sub (dp.mul (ht.x_der2 i))).div db hn
  exact dv.congr_of_eventuallyEq (ht.eventually.mono fun _ hz => Wall.y_rate hz i)

private theorem accel (ht : Good l) (i : Bool) :
    2*r l*y i l*deriv (deriv (y i)) l =
      (tau l/q)*(1-(y i l)^2) - 4*(tau l/q)*y i l*deriv (y i) l -
      2*r l*deriv (y i) l*deriv (y i) l + 2*deriv (x i) l*deriv (x i) l -
      Q' (x i l)*deriv (deriv (x i)) l := by
  have he : (fun z => 2*r z*y i z*deriv (y i) z) =ᶠ[𝓝 l]
      (fun z => (tau z/q)*(1-(y i z)^2) - Q' (x i z)*deriv (x i) z) :=
    ht.eventually.mono fun _ hz => Wall.y_speed hz i
  have dx := (ht.x_der i).hasDerivAt
  have dy := (ht.y_der i).hasDerivAt
  have ha := (((r_der l).const_mul 2).mul dy).mul (ht.y_der2 i).hasDerivAt
  have hb := (Wall.rdp l).mul ((dy.pow 2).const_sub 1)
  have hc := ((Wall.qd2 (x i l)).comp l dx).mul (ht.x_der2 i).hasDerivAt
  have hd := ha.unique ((hb.sub hc).congr_of_eventuallyEq he)
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
  linarith only [hd]

theorem Good.y2_bound (ht : Good l) (i : Bool) : |deriv (deriv (y i)) l| ≤ 10^8 := by
  have hp := Wall.rp ht
  have hr : |r l| ≤ 1 := by rw [abs_of_pos ht.r_pos]; linarith only [ht.turn.2]
  have hq := (abs_of_pos hp.1).le.trans hp.2
  have hy : |y i l| ≤ 1 := by rw [abs_of_pos (ht.y_pos i)]; linarith only [(ht.y_mem i).2]
  have ha : |(2:ℝ)| ≤ 2 := by norm_num
  have hb : |(4:ℝ)| ≤ 4 := by norm_num
  have dy := ht.y_bound i
  have dx := ht.x_bound i
  have h1 := Wall.bm hq (Wall.y_one ht i)
  have h2 := Wall.bm (Wall.bm (Wall.bm hb hq) hy) dy
  have h3 := Wall.bm (Wall.bm (Wall.bm ha hr) dy) dy
  have h4 := Wall.bm (Wall.bm ha dx) dx
  have h5 := Wall.bm (Wall.qsmall (ht.x_mem i)) (ht.x2_bound i)
  have hu : |2*r l*y i l*deriv (deriv (y i)) l| ≤ 10^5 := by
    rw [accel ht i]
    exact (Wall.bs (Wall.ba (Wall.bs (Wall.bs h1 h2) h3) h4) h5).trans (by norm_num)
  have hl := Wall.y_denom ht i
  rw [abs_mul,abs_of_pos (show 0 < 2*r l*y i l by linarith only [hl])] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hl (abs_nonneg (deriv (deriv (y i)) l))]

/-- The height equation relates the cutoff at each endpoint to the common scale. -/
theorem Good.JK (ht : Good l) (i : Bool) : J (y i l) * K (x i l) = tau l := by
  rw [← ht.k_end,k,mul_div_cancel₀ _ (J_pos _).ne']

theorem Good.tau_le_K (ht : Good l) (i : Bool) : tau l ≤ K (x i l) := by
  rw [← ht.JK i]
  have hs : |y i l| < 1 := by rw [abs_of_pos (ht.y_pos i)]; linarith only [(ht.y_mem i).2]
  exact mul_le_of_le_one_left (ht.K_bounds i).1.le (J_le_one hs)

private lemma turn_velocity (ht : Good l) (i : Bool) : |tau l/q| ≤ K (x i l) := by
  rw [abs_of_pos (Wall.rp ht).1]
  exact le_trans (div_le_self (tau_pos l).le (by linarith only [Chart.q_bounds.1])) (ht.tau_le_K i)

theorem Good.yK_bound (ht : Good l) (i : Bool) :
    |deriv (y i) l| ≤ 10^6 * K (x i l) := by
  rw [Wall.y_rate ht i,Wall.yVel]
  have h1 := Wall.bm (turn_velocity ht i) (Wall.y_one ht i)
  have h2 := Wall.bm (Wall.qsmall (ht.x_mem i)) (ht.xK_bound i)
  exact (Wall.bd (Wall.bs h1 h2) (Wall.y_denom ht i) (by norm_num)).trans
    (by linarith only [(ht.K_bounds i).1])

theorem Good.y2K_bound (ht : Good l) (i : Bool) :
    |deriv (deriv (y i)) l| ≤ 10^14 * K (x i l) := by
  have hr : |r l| ≤ 1 := by rw [abs_of_pos ht.r_pos]; linarith only [ht.turn.2]
  have hq := turn_velocity ht i
  have hy : |y i l| ≤ 1 := by rw [abs_of_pos (ht.y_pos i)]; linarith only [(ht.y_mem i).2]
  have ha : |(2:ℝ)| ≤ 2 := by norm_num
  have hb : |(4:ℝ)| ≤ 4 := by norm_num
  have h1 := Wall.bm hq (Wall.y_one ht i)
  have h2 := Wall.bm (Wall.bm (Wall.bm hb hq) hy) (ht.y_bound i)
  have h3 := Wall.bm (Wall.bm (Wall.bm ha hr) (ht.y_bound i)) (ht.yK_bound i)
  have h4 := Wall.bm (Wall.bm ha (ht.x_bound i)) (ht.xK_bound i)
  have h5 := Wall.bm (Wall.qsmall (ht.x_mem i)) (ht.x2K_bound i)
  have hu : |2*r l*y i l*deriv (deriv (y i)) l| ≤ 10^10 * K (x i l) := by
    rw [accel ht i]
    exact (Wall.bs (Wall.ba (Wall.bs (Wall.bs h1 h2) h3) h4) h5).trans
      (by linarith only [(ht.K_bounds i).1])
  have hl := Wall.y_denom ht i
  rw [abs_mul,abs_of_pos (show 0 < 2*r l*y i l by linarith only [hl])] at hu
  linarith only [hu,(ht.K_bounds i).1,mul_le_mul_of_nonneg_right hl (abs_nonneg (deriv (deriv (y i)) l))]

end
end DeepChord
