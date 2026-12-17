import Quartic75.Exterior.EAPolarBase
import Quartic75.Exterior.EPCoordsBase

/-! # A monotone angular coordinate for the rays of each half annulus -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Fan

lemma nonneg (b : Bool) (v : ℝ) : 0 ≤ stretch b v := by
  cases b
  · rw [stretch_nominal]; positivity
  · exact (stretch_pos _).le

lemma above (b : Bool) {v : ℝ} (hv : 1 ≤ v) : 1/2 ≤ stretch b v := by
  cases b
  · rw [stretch_nominal,max_eq_left (zero_le_one.trans hv)]
    exact le_trans (by norm_num) (one_le_pow₀ hv)
  · exact (Peak75.Coords.stretch_one true).1.trans (stretch_mono.monotone hv)

theorem sum_lower (b : Bool) (v : ℝ) : 1/2 ≤ plus b v + minus b v := by
  unfold plus minus
  rcases le_total 0 v with h | h
  · linarith only [above b (v:=1+v) (by linarith only [h]),nonneg b (1-v)]
  · linarith only [above b (v:=1-v) (by linarith only [h]),nonneg b (1+v)]

theorem sum_pos (b : Bool) (v : ℝ) : 0 < plus b v+minus b v :=
  lt_of_lt_of_le (by norm_num) (sum_lower ..)

theorem bound (b : Bool) (v : ℝ) : |fan b v| ≤ 1 := by
  unfold fan
  rw [abs_div,abs_of_pos (sum_pos ..),div_le_one (sum_pos ..)]
  unfold plus minus
  rw [abs_le]
  constructor <;> linarith only [nonneg b (1+v),nonneg b (1-v)]

theorem bound_true (v : ℝ) : |fan true v| < 1 := by
  unfold fan
  rw [abs_div,abs_of_pos (sum_pos ..),div_lt_one (sum_pos ..)]
  unfold plus minus
  rw [abs_lt]
  constructor <;> linarith only [stretch_pos (1+v),stretch_pos (1-v)]

theorem zero (b : Bool) : fan b 0 = 0 := by simp [fan,plus,minus]

theorem plus_smooth (b : Bool) : ContDiff ℝ 2 (plus b) :=
  (stretch_smooth b).comp (contDiff_const.add contDiff_id)
theorem minus_smooth (b : Bool) : ContDiff ℝ 2 (minus b) :=
  (stretch_smooth b).comp (contDiff_const.sub contDiff_id)

theorem smooth (b : Bool) : ContDiff ℝ 2 (fan b) :=
  ((plus_smooth b).sub (minus_smooth b)).div ((plus_smooth b).add (minus_smooth b))
    (fun v => (sum_pos b v).ne')

theorem depth_smooth (b : Bool) : ContDiff ℝ 2 (depth b) := by
  have hp := (plus_smooth b).add (minus_smooth b)
  have hh : ContDiff ℝ 2 (fun v : ℝ => (1+v)^3+(1-v)^3+2*ep b) := by fun_prop
  exact (hp.sub hh).add (contDiff_const.mul (hp.log (fun v => (sum_pos b v).ne')))

theorem plus_der (b : Bool) (v : ℝ) : HasDerivAt (plus b) (plusY b v) v := by
  have h := ((stretch_smooth b).differentiable (by norm_num) (1+v)).hasDerivAt
  exact (h.comp v ((hasDerivAt_id' v).const_add 1)).congr_deriv (by rw [mul_one];rfl)

theorem minus_der (b : Bool) (v : ℝ) : HasDerivAt (minus b) (minusY b v) v := by
  have h := ((stretch_smooth b).differentiable (by norm_num) (1-v)).hasDerivAt
  exact (h.comp v ((hasDerivAt_id' v).const_sub 1)).congr_deriv (by rw [mul_neg_one];rfl)

theorem der (b : Bool) (v : ℝ) : HasDerivAt (fan b) (fanY b v) v := by
  have h := plus_der b v
  have g := minus_der b v
  apply ((h.sub g).div (h.add g) (sum_pos b v).ne').congr_deriv
  simp only [fanY,Pi.add_apply,Pi.sub_apply]
  ring

theorem depth_der (b : Bool) (v : ℝ) : HasDerivAt (depth b) (depthY b v) v := by
  have h := (plus_der b v).add (minus_der b v)
  have hv := hasDerivAt_id' v
  have g := (((hv.const_add 1).pow 3).add ((hv.const_sub 1).pow 3)).add_const (2*ep b)
  apply ((h.sub g).add ((h.log (sum_pos b v).ne').const_mul (2*ep b))).congr_deriv
  simp only [depthY,Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem pos (v : ℝ) : 0 < fanY true v := by
  have hh := sum_pos true v
  have hp : 0 < plus true v := stretch_pos _
  have hm : 0 < minus true v := stretch_pos _
  have hu : 0 < plusY true v := stretch_deriv_pos _
  have hv : minusY true v < 0 := neg_neg_of_pos (stretch_deriv_pos _)
  unfold fanY
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ((mul_neg_of_pos_of_neg hp hv).trans
    (mul_pos hu hm)))) (sq_pos_of_pos hh)

theorem mono : StrictMono (fan true) := strictMono_of_deriv_pos (by
  intro v
  rw [(der true v).deriv]
  exact pos _)

end Fan

end
end Annular75
