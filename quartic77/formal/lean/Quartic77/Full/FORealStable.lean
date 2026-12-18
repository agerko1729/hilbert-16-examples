import Quartic77.Full.FOLamControl
import Quartic77.Full.FORealBound
import Quartic77.Full.FORealPanel
import Quartic77.Full.FORealScale

/-! # Conditioning of the proposed and exact projective radii -/
namespace Full77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false

namespace Radial.Safe
variable {J L u v : ℝ}

theorem between (a : Safe J L u) (b : Safe J L v) {x : ℝ} (hx : x ∈ Icc u v) : Safe J L x := by
  have hs : x^2 ≤ v^2 := pow_le_pow_left₀ (a.v_pos.le.trans hx.1) hx.2 2
  exact ⟨a.Jlo,a.Jhi,a.Llo,a.Lhi,a.vlo.trans hx.1,hx.2.trans b.vhi,
    b.Qlo.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs a.J_pos.le) _),
    b.Klo.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs a.Llo) _)⟩

theorem dist (a : Safe J L u) (b : Safe J L v) :
    |val J L u-val J L v| ≤ 4*|u-v| ∧
    |speed J L u-speed J L v| ≤ 20*|u-v| ∧
    |u-v| ≤ 25*|val J L u-val J L v| := by
  wlog huv : u ≤ v generalizing u v
  · have hr := this b a (le_of_not_ge huv)
    rwa [abs_sub_comm u,abs_sub_comm (val J L u),abs_sub_comm (speed J L u)]
  have ha : u ∈ Icc u v := ⟨le_rfl,huv⟩
  have hb : v ∈ Icc u v := ⟨huv,le_rfl⟩
  have hs (x : ℝ) (hx : x ∈ Icc u v) := a.between b hx
  have h₁ (x : ℝ) (hx : x ∈ Icc u v) : |deriv (val J L) x| ≤ 4 := by
    rw [(hs x hx).val_der.deriv,abs_neg,abs_of_pos (hs x hx).speed_pos]
    exact (hs x hx).speed_bounds.2
  have h₂ (x : ℝ) (hx : x ∈ Icc u v) : |deriv (speed J L) x| ≤ 20 := by
    rw [(hs x hx).speed_der.deriv,abs_of_nonneg (hs x hx).acc_bounds.1]
    exact (hs x hx).acc_bounds.2
  have hc : Convex ℝ (Icc u v) := convex_Icc u v
  refine ⟨Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hs x hx).val_der.differentiableAt) h₁ hc hb ha,
    Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hs x hx).speed_der.differentiableAt) h₂ hc hb ha,?_⟩
  have hd (x : ℝ) (hx : x ∈ Icc u v) : HasDerivAt (-val J L) (speed J L x) x := by
    simpa only [neg_neg] using (hs x hx).val_der.neg
  have he := hc.mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hs x (interior_subset hx)).speed_bounds.1.trans_eq
      (hd x (interior_subset hx)).deriv.symm) u ha v hb huv
  simp only [Pi.neg_apply] at he
  rw [abs_of_nonpos (sub_nonpos.mpr huv)]
  linarith only [he,le_abs_self (val J L u-val J L v)]

end Radial.Safe

namespace CertReal
open Radial
variable {t v w j : ℝ} {P : Box} {k : Label}
abbrev SafeAt (t v : ℝ) := Safe (rat.J t) (rat.L t) v

theorem proposed_safe (ht : t ∈ span) (hv : v*(1+t^2) ∈ Icc (97/100:ℝ) (103/100)) : SafeAt t v := by
  have hg : 0 < 1+t^2 := by positivity
  have hvp : 0 < v := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hv.1) hg.le
  have hj := J_range ht
  have hl := L_range ht
  rw [J_eq] at hj
  rw [L_eq] at hl
  have hz : rat.J t*v^2 ≤ 86/1000 := by
    rw [rat_J,show J0*(1+t^2)^2*v^2 = J0*(v*(1+t^2))^2 by ring]
    have hu := mul_le_mul J0_bounds.2.le (pow_le_pow_left₀ (mul_pos hvp hg).le hv.2 2)
      (sq_nonneg _) (by norm_num)
    linarith only [hu]
  have hk := mul_le_mul_of_nonneg_right
    ((div_lt_iff₀ (rat_good.pos t)).mp (rat_good.C_bounds t).2).le (sq_nonneg v)
  have ha : 1+t^2 ≤ 2 := by nlinarith only [ht.1,ht.2]
  refine ⟨(le_trans (by norm_num) hj.1),hj.2.trans (by norm_num),hl.1,hl.2,?_,?_,?_,?_⟩
  · linarith only [hv.1,mul_le_mul_of_nonneg_left ha hvp.le]
  · linarith only [hv.2,mul_nonneg hvp.le (sq_nonneg t)]
  · linarith only [hz]
  · linarith only [hk,hz]

theorem Box.Valid.safe (b : P.Valid k) (hj : j ∈ span) (hw : w ∈ wide) :
    SafeAt (P.t j) (P.lam j w) :=
  proposed_safe (b.order.t_mem hj) (b.lam_size j hj w hw)

theorem true_safe (ht : t ∈ span) (hw : w ∈ wide) : SafeAt t (lam t w) := by
  have h := H_band hw
  have h₀ := rat_good.QK_bounds t h
  have hu := (Radius.spec (rat_good.C_bounds t) h).1
  have hj := J_range ht
  have hl := L_range ht
  rw [J_eq] at hj
  rw [L_eq] at hl
  have hv : 0 < lam t w := rat_good.lam_pos t h
  have ha : 2/10 ≤ (lam t w)^2 := by
    rw [lam,rat_good.lam_sq t h,le_div_iff₀ (rat_good.pos t)]
    linarith only [hu.1,hj.2]
  have hb : (lam t w)^2 ≤ 12/10 := by
    rw [lam,rat_good.lam_sq t h,div_le_iff₀ (rat_good.pos t)]
    linarith only [hu.2,hj.1]
  refine ⟨(le_trans (by norm_num) hj.1),hj.2.trans (by norm_num),hl.1,hl.2,?_,?_,?_,?_⟩
  · nlinarith only [ha,hv]
  · nlinarith only [hb]
  · rw [lam,← rat.Q_eq]; linarith only [h₀.1]
  · rw [lam,← rat.K_eq]; linarith only [h₀.2.2.1]

abbrev potential (t v : ℝ) := Radial.val (rat.J t) (rat.L t) v
abbrev radial (t v : ℝ) := Radial.speed (rat.J t) (rat.L t) v

theorem potential_true (t : ℝ) (hw : H w ∈ band) : potential t (lam t w) = Chart.T+H w := by
  unfold potential Radial.val lam
  rw [← rat.Q_eq, ← rat.K_eq]
  exact rat_good.height t hw

theorem potential_zero : potential 0 1 = Chart.T := by
  simp only [potential,Radial.val,Rays.J,Rays.L,rat,zero_pow (by decide : 2 ≠ 0),
    sub_zero,mul_zero,add_zero,mul_one,one_pow,sub_add_eq_sub_sub]
  exact Quartic77.Fixed.Dyadic.Contact.xi_height

end CertReal
end
end Full77
