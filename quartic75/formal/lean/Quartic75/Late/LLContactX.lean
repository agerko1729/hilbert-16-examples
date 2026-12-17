import Quartic75.Late.LLContactOpen

/-! # Bounds on the velocities and accelerations of the abscissas -/
namespace LateChord
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}
local notation "q" => (Data.q:ℝ)

namespace Wall
variable {a b A B : ℝ}
theorem bm (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem ba (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem bs (ha : |a| ≤ A) (hb : |b| ≤ B) : |a-b| ≤ A+B :=
  (abs_sub _ _).trans (add_le_add ha hb)

theorem bd (ha : |a| ≤ A) (hb : B ≤ b) (hp : 0 < B) : |a/b| ≤ A/B := by
  rw [abs_div,abs_of_pos (hp.trans_le hb)]
  exact div_le_div₀ ((abs_nonneg _).trans ha) ha hp hb

theorem qd2 (t : ℝ) : HasDerivAt Q' (-2) t := by
  apply ((hasDerivAt_id' t).const_mul (-2)).congr_deriv
  ring

theorem kd2 (t : ℝ) : HasDerivAt K' (-2*Contact.a) t := by
  apply ((((hasDerivAt_id' t).const_mul Contact.a).const_sub Contact.b).const_mul 2).congr_deriv
  ring

theorem slope_der {t : ℝ} (hq : 0 < Q t) :
    HasDerivAt slope (Chart.m*((-2*K t + Q' t*K' t)/Q t - Q' t*Q' t*K t/(Q t*Q t))
      - 2*Contact.a) t := by
  apply (((((qd2 t).const_mul Chart.m).mul (kd t)).div (qd t) hq.ne').add (kd2 t)).congr_deriv
  dsimp only [Pi.mul_apply]
  field_simp
  ring

theorem slope_bound (ht : Good l) (i : Bool) : |deriv slope (x i l)| ≤ 10000 := by
  have hh := ht.x_mem i
  have hk : |K (x i l)| ≤ 1 := le_trans (abs_of_pos (ht.K_bounds i).1).le (ht.K_bounds i).2
  have hq := (Q_both hh).1
  have ha : |2*Contact.a| ≤ 6 := by
    rw [abs_of_pos (mul_pos (by norm_num) Contact.a_pos)]
    linarith only [MidChord.Wall.a_bound]
  have hm : |Chart.m| ≤ 736 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  have hp := qsmall hh
  have h1 := bd (ba (bm (show |(-2:ℝ)| ≤ 2 by norm_num) hk) (bm hp (ksmall hh))) hq (by norm_num)
  have h2 := bd (bm (bm hp hp) hk) (mul_le_mul hq hq (by norm_num) (Qp hh).le) (by norm_num)
  rw [(slope_der (Qp hh)).deriv]
  exact (bs (bm hm (bs h1 h2)) ha).trans (by norm_num)

theorem rp (ht : Good l) : 0 < tau l / q ∧ tau l / q ≤ 1/100 := by
  have hq : 0 < q := by linarith only [Chart.q_bounds.1]
  exact ⟨div_pos (tau_pos l) hq,(div_le_iff₀ hq).mpr (by linarith only [ht.scale,Chart.q_bounds.1])⟩

theorem rdp (l : ℝ) : HasDerivAt (fun z => tau z / q) (tau l / q) l :=
  (Real.hasDerivAt_exp l).div_const q

theorem speed_der (ht : Good l) :
    HasDerivAt speed ((speed l-1)*(1-tau l/q/r l)) l := by
  apply (((((rdp l).div (r_der l) ht.r_pos.ne').const_mul Chart.m).const_add 1)).congr_deriv
  unfold speed
  field_simp [ht.r_pos.ne',show q ≠ 0 by linarith only [Chart.q_bounds.1]]
  ring

theorem speed_bound (ht : Good l) : |deriv speed l| ≤ 2 := by
  have hp := speed_range ht
  have hu := rp ht
  have h1 := div_pos hu.1 ht.r_pos
  have h2 : tau l/q/r l ≤ 1 := (div_le_one ht.r_pos).mpr (by linarith only [hu.2,ht.turn.1])
  rw [(speed_der ht).deriv,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h2))]
  nlinarith only [hp.1,hp.2,h1]

end Wall

theorem Good.x_small (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 3/100 := by
  have hp := Wall.speed_range ht
  have hk := (ht.K_bounds i).1
  rw [(ht.x_has i).deriv,Wall.vel,abs_div,abs_mul,abs_of_pos hk,
    abs_of_pos (show 0 < Wall.speed l by linarith only [hp.1]),div_le_iff₀ (abs_pos.mpr (ht.slope_ne i))]
  linarith only [ht.sl i,mul_le_mul_of_nonneg_left hp.2 hk.le]

theorem Good.x_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 1 :=
  (ht.x_small i).trans (by norm_num)

theorem Good.xK_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 5*K (x i l) := by
  have hp := Wall.speed_range ht
  have hk := (ht.K_bounds i).1
  rw [(ht.x_has i).deriv,Wall.vel,abs_div,abs_mul,abs_of_pos hk,
    abs_of_pos (show 0 < Wall.speed l by linarith only [hp.1]),div_le_iff₀ (abs_pos.mpr (ht.slope_ne i))]
  linarith only [mul_le_mul_of_nonneg_left hp.2 hk.le,hk,
    mul_le_mul_of_nonneg_left (show 1 ≤ |slope (x i l)| by linarith only [ht.sl i,hk]) hk.le]

theorem Good.x_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (x i)) l := by
  have dx := ht.x_der i
  have ds := (Wall.slope_der (Wall.Qp (ht.x_mem i))).differentiableAt.comp l dx
  have dk := (Wall.kd (x i l)).differentiableAt.comp l dx
  have dv : DifferentiableAt ℝ (Wall.vel i) l :=
    (dk.mul (Wall.speed_der ht).differentiableAt).div ds (ht.slope_ne i)
  exact dv.congr_of_eventuallyEq (ht.eventually.mono fun _ hz => (hz.x_has i).deriv)

theorem Good.x2_bound (ht : Good l) (i : Bool) : |deriv (deriv (x i)) l| ≤ 100 := by
  have dx := (ht.x_der i).hasDerivAt
  have ds := (Wall.slope_der (Wall.Qp (ht.x_mem i))).differentiableAt.hasDerivAt.comp l dx
  have dk := (Wall.kd (x i l)).comp l dx
  have de : (fun z => deriv (x i) z * slope (x i z)) =ᶠ[𝓝 l]
      (fun z => K (x i z)*Wall.speed z) := by
    filter_upwards [ht.eventually] with z hz
    rw [(hz.x_has i).deriv,Wall.vel,div_mul_cancel₀ _ (hz.slope_ne i)]
  have da := (ht.x_der2 i).hasDerivAt.mul ds
  have db := dk.mul (Wall.speed_der ht).differentiableAt.hasDerivAt
  have he := da.unique (db.congr_of_eventuallyEq de)
  dsimp only [Function.comp_apply] at he
  have hc : deriv (deriv (x i)) l * slope (x i l) =
      K' (x i l)*deriv (x i) l * Wall.speed l + K (x i l)*deriv Wall.speed l -
      deriv (x i) l * (deriv slope (x i l) * deriv (x i) l) := by linarith only [he]
  have hv := ht.x_small i
  have hk := ht.K_bounds i
  have hb := Wall.speed_range ht
  have h0 : |Wall.speed l| ≤ 3 := abs_le.mpr ⟨by linarith only [hb.1],hb.2⟩
  have h1 := Wall.bm (Wall.bm (Wall.ksmall (ht.x_mem i)) hv) h0
  have h2 := Wall.bm ((abs_of_pos hk.1).le.trans hk.2) (Wall.speed_bound ht)
  have h3 := Wall.bm hv (Wall.bm (Wall.slope_bound ht i) hv)
  calc
    _ ≤ |deriv (deriv (x i)) l * slope (x i l)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [ht.sl i,hk.1])
    _ ≤ 100 := by rw [hc]; exact (Wall.bs (Wall.ba h1 h2) h3).trans (by norm_num)

end
end LateChord
