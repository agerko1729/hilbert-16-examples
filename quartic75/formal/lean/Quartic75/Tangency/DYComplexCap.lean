import Quartic75.Tangency.DYHolomorphic
import Quartic75.Tangency.DYInverse
import Quartic75.Tangency.DYComplexForm

/-!
# A holomorphic extension of the signed short chord

Fix the integration segment and use the complex variable only in
the integrand and the scaling factor. The radius is 0.00015.
-/
namespace Dyadic.ComplexCap

noncomputable section
open Set MeasureTheory
open scoped Interval
set_option autoImplicit false

private lemma coordinate {v : ℂ} {x : ℝ} (hv : ‖v‖ < 3/20000) (hx : |x| ≤ 1) :
    ‖v*(x:ℂ)‖ < 2/10000 := calc
  _ = ‖v‖ * |x| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  _ < _ := by linarith

private lemma excess {v : ℂ} {x : ℝ} (hv : ‖v‖ < 3/20000) (hx : |x| ≤ 1) :
    ‖v^2 * (1-(x:ℂ)^2)‖ < 1/10^7 := by
  have hx' : ‖(x:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx
  have hb : ‖(1:ℂ)-(x:ℂ)^2‖ ≤ 2 := calc
    _ ≤ ‖(1:ℂ)‖ + ‖(x:ℂ)^2‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one, norm_pow]; nlinarith [norm_nonneg (x:ℂ)]
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (3/20000:ℝ)^2*2 := by gcongr
    _ < _ := by norm_num

section Kernel
variable (a : ℝ) (Y : ℂ → ℂ) (g : ℂ → ℂ → ℂ)

private def kernel (w : ℂ × ℂ) :=
  g ((a:ℂ)+Y (w.1*w.2)) (w.1^2*(1-w.2^2)) * deriv Y (w.1*w.2)

private lemma kernel_analytic {w : ℂ × ℂ}
    (hY : AnalyticAt ℂ Y (w.1*w.2))
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ => g p.1 p.2)
      ((a:ℂ)+Y (w.1*w.2), w.1^2*(1-w.2^2))) :
    AnalyticAt ℂ (kernel a Y g) w := by
  let r := fun p : ℂ × ℂ => p.1*p.2
  let s := fun p : ℂ × ℂ => p.1^2*(1-p.2^2)
  let f := fun p : ℂ × ℂ => ((a:ℂ)+Y (r p), s p)
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) w := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) w := analyticAt_snd
  have hr : AnalyticAt ℂ r w := h₁.mul h₂
  have hs : AnalyticAt ℂ s w := (h₁.pow 2).mul (analyticAt_const.sub (h₂.pow 2))
  have hp : AnalyticAt ℂ f w :=
    (analyticAt_const.add (hY.comp (f := r) (x := w) hr)).prod hs
  exact (hF.comp (f := f) (x := w) hp).mul (hY.deriv.comp (f := r) (x := w) hr)

private lemma real_excess (v x : ℝ) :
    (v:ℂ)^2*(1-(x:ℂ)^2) = ((v^2-(v*x)^2 : ℝ):ℂ) := by push_cast; ring

end Kernel

open ChordFormula.ComplexInverse

/-- Holomorphic continuation of the signed chord. -/
def cap := Holomorphic.scaled (kernel Contact.xi Y ComplexForm.integrand)

private lemma abscissa {v : ℂ} {x : ℝ} (hv : ‖v‖ < 3/20000) (hx : |x| ≤ 1) :
    ‖(Contact.xi:ℂ) + Y (v*x) - (Contact.xi:ℂ)‖ < 5/10000 := by
  have hr := coordinate hv hx
  rw [add_sub_cancel_left]
  linarith only [Y_bound hr,hr]

theorem analytic {v : ℂ} (hv : ‖v‖ < 3/20000) : AnalyticAt ℂ cap v := by
  apply Holomorphic.scaled_analytic _ hv
  intro z hz x hx
  exact kernel_analytic Contact.xi Y ComplexForm.integrand (w := (z,(x:ℂ)))
    (Y_analytic (coordinate hz hx)) (ComplexForm.analytic (abscissa hz hx) (excess hz hx))

theorem bound {v : ℂ} (hv : ‖v‖ < 3/20000) : ‖cap v‖ ≤ 10^9 := by
  have hb (x : ℝ) (hx : |x| ≤ 1) :
      ‖kernel Contact.xi Y ComplexForm.integrand (v,(x:ℂ))‖ ≤ 10^11 * 10 := by
    rw [kernel,norm_mul]
    exact mul_le_mul (ComplexForm.bound (abscissa hv hx) (excess hv hx)).le
      (Y_deriv_bound (coordinate hv hx)) (norm_nonneg _) (by positivity)
  calc
    ‖cap v‖ ≤ ‖v‖ * (2*(10^11 * 10)) := Holomorphic.scaled_bound hb
    _ ≤ (3/20000:ℝ) * (2*(10^11 * 10)) := by gcongr
    _ ≤ 10^9 := by norm_num

private lemma kernel_real {v x : ℝ} (hv : |v| < 3/20000) (hx : |x| ≤ 1) :
    kernel Contact.xi Y ComplexForm.integrand ((v:ℂ),(x:ℂ)) =
      (I (v*x) (v^2-(v*x)^2) : ℂ) := by
  have hv' : ‖(v:ℂ)‖ < 3/20000 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv
  have hr : |v*x| < 2/10000 := by
    simpa only [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] using coordinate hv' hx
  have h₁ : |Contact.xi+realY (v*x)-Contact.xi| < 5/10000 := by
    rw [add_sub_cancel_left]
    linarith only [realY_bound hr,hr]
  have h₂ : |v^2-(v*x)^2| < 1/10^7 := by
    simpa only [real_excess,Complex.norm_real,Real.norm_eq_abs] using excess hv' hx
  change ComplexForm.integrand ((Contact.xi:ℂ)+Y ((v:ℂ)*(x:ℂ))) ((v:ℂ)^2*(1-(x:ℂ)^2)) *
    deriv Y ((v:ℂ)*(x:ℂ)) = _
  rw [real_excess,← Complex.ofReal_mul,Y_real hr,Y_deriv_real hr,← Complex.ofReal_add,
    ComplexForm.real_eq h₁ h₂,← Complex.ofReal_mul]
  rfl

theorem real_eq {v : ℝ} (hv : |v| < 3/20000) : cap v = (ChordForm.chord v : ℂ) := by
  rw [chord_change (by linarith only [hv] : |v| < 2/10000)]
  exact Holomorphic.scaled_real (f := fun r : ℝ => I r (v^2-r^2)) (fun _ hx => kernel_real hv hx)


end
end Dyadic.ComplexCap
