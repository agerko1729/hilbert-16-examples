import Quartic77.Full.FOPotential
import Quartic77.Full.FOFormCtrl

/-! # Cancellation of the first-order displacement on the full ovals -/
namespace Full77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false

theorem E_vertical (t : ℝ) {h : ℝ} (hh : h ∈ strip) : 0 < deriv (E t) h := by
  change 0 < part true E t h
  rw [E_part t hh (factor_pos t hh).ne' true,show tag true = 1 from rfl,mul_one]
  exact sec_pos t hh

theorem E_has {t : ℝ} {h : ℝ → ℝ} (hh : h t ∈ strip)
    (he : HasDerivAt h (eps*D true t (h t)) t) :
    HasDerivAt (fun s => E s (h s)) (sigma*eps*F true t (h t)) t := by
  have hp := (factor_pos t hh).ne'
  have hd : D true t (h t)*denom true t (h t) = drive false true t (h t) :=
    div_mul_cancel₀ _ (denom_pos t hh).ne'
  apply (along (x:=fun s => s) (E_one t hh hp).differentiableAt_one (hasDerivAt_id' t) he).congr_deriv
  change part false E t (h t)*1+part true E t (h t)*(eps*D true t (h t))=_
  rw [E_part t hh hp false,E_part t hh hp true,show sigma = eps*gamma from rfl]
  simp only [F,denom,drive,step,tag,Bool.false_eq_true,if_false,if_true] at hd ⊢
  linear_combination eps*hd

end
end Full77
