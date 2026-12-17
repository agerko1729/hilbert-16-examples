import Quartic75.Low.RCPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The decreasing solution on one ellipse panel -/
namespace EllipseRef
open Set
noncomputable section
set_option autoImplicit false
variable {α C R : ℝ} {i j : ℤ}
local notation "I" => Icc (-1:ℝ) 1

theorem Good.T_mem (h : Good α C R i j) {t : ℝ} (ht : t ∈ I) :
    T i j t ∈ Icc (0:ℝ) 1 := by
  have hi : 0 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 32 := by exact_mod_cast h.i
  have hj : 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 32 := by exact_mod_cast h.j
  have h₁ : 0 ≤ 1+t := by linarith only [ht.1]
  have h₂ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  unfold T mid step
  constructor
  · linarith only [mul_nonneg hi.1 h₂, mul_nonneg hj.1 h₁]
  · linarith only [mul_nonneg (sub_nonneg.mpr hi.2) h₂, mul_nonneg (sub_nonneg.mpr hj.2) h₁]

theorem Good.Q_mem (h : Good α C R i j) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Q C R t ∈ Icc (1/100:ℝ) 1 := by
  have h₁ := sq_nonneg t
  have h₂ : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  unfold Q
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.C.1) h₂, mul_nonneg (sub_nonneg.mpr h.R.1) h₁]
  · linarith only [mul_nonneg (sub_nonneg.mpr h.C.2) h₂, mul_nonneg (sub_nonneg.mpr h.R.2) h₁]

theorem Good.Q_pos (h : Good α C R i j) {t : ℝ} (ht : t ∈ I) :
    0 < Q C R (T i j t) :=
  lt_of_lt_of_le (by norm_num) (h.Q_mem (h.T_mem ht)).1

theorem Good.Q_mid (h : Good α C R i j) :
    0 < Q C R (mid i j) ∧ Q C R (mid i j) ≤ 1 := by
  have ht : (0:ℝ) ∈ I := by norm_num
  simpa only [T, mul_zero, add_zero] using And.intro (h.Q_pos ht) (h.Q_mem (h.T_mem ht)).2

theorem Good.D_eq (h : Good α C R i j) (t : ℝ) :
    1 + u C R i j*t + v C R i j*t^2 = Q C R (T i j t) / Q C R (mid i j) := by
  unfold u v
  field_simp [h.Q_mid.1.ne']
  unfold Q T
  ring

theorem Good.FF_anti (h : Good α C R i j) :
    AntitoneOn (fun t => FF α C R (T i j t)) I := by
  intro x hx y hy hxy
  apply mul_le_mul_of_nonneg_left _ Sp.le
  apply Real.rpow_le_rpow (h.Q_pos hy).le _ h.alpha.le
  have he : Q C R (T i j y) - Q C R (T i j x) =
      (R-C)*step i j * ((y-x)*(T i j y+T i j x)) := by unfold Q T; ring
  apply sub_nonpos.mp
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg h.anti
    (mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (h.T_mem hy).1 (h.T_mem hx).1))

private def slope (α C R : ℝ) (i j : ℤ) (t : ℝ) :=
  (S:ℝ)*(2*(R-C)*step i j*T i j t*α*(Q C R (T i j t))^(α-1:ℝ))

private theorem panel_der (h : Good α C R i j) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun x => FF α C R (T i j x)) (slope α C R i j t) t := by
  have hd : HasDerivAt (T i j) (step i j) t := by
    apply (((hasDerivAt_id' t).const_mul (step i j)).const_add (mid i j)).congr_deriv
    simp
  have hq : HasDerivAt (fun x => Q C R (T i j x)) (2*(R-C)*step i j*T i j t) t := by
    apply (((hd.pow 2).const_mul (R-C)).const_add C).congr_deriv
    simp
    ring
  exact (hq.rpow_const (p:=α) (Or.inl (h.Q_pos ht).ne')).const_mul (S:ℝ)

private theorem panel_op (h : Good α C R i j) (t : ℝ) (ht : t ∈ I) :
    op (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j)
      t (FF α C R (T i j t)) (slope α C R i j t) = 0 := by
  unfold op FF slope
  rw [h.D_eq, Real.rpow_sub_one (h.Q_pos ht).ne']
  unfold u v
  field_simp [(h.Q_pos ht).ne', h.Q_mid.1.ne']
  unfold T
  ring

theorem Inv.solve {s : State} {f g : ℝ → ℝ}
    (h : Inv (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j) s f g)
    (hr : Range (u C R i j) (v C R i j) (α*u C R i j) ((2*α+1)*v C R i j))
    (hs : s.Accepted) (hg : Good α C R i j) (t : ℝ) (ht : t ∈ I) :
    |f t - FF α C R (T i j t)| ≤ |(s.lo:ℝ) - FF α C R ((i:ℝ)/32)| + 200*(budget:ℝ) := by
  have hp (x : ℝ) (hx : x ∈ I) : 0 < FF α C R (T i j x) :=
    mul_pos Sp (Real.rpow_pos_of_pos (hg.Q_pos hx) _)
  have hl (x : ℝ) (hx : x ∈ I) : 1/100 ≤ 1+u C R i j*x+v C R i j*x^2 := by
    rw [hg.D_eq, le_div_iff₀ hg.Q_mid.1]
    linarith only [hg.Q_mid.2, (hg.Q_mem (hg.T_mem hx)).1]
  rw [← T_lo i j]
  exact h.stable (h.bound hr hs) hp hg.FF_anti (panel_der hg) (panel_op hg) hl ht

#print axioms Inv.solve

end
end EllipseRef
