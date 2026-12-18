import Quartic77.Flow.CCStretch
import Quartic75.Flow.LMPolarDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The central angular deficit and its radial inverse -/
namespace Center77
noncomputable section
open Set Function Real
export Cap75 (along d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth)
set_option autoImplicit false

def A (j b : Bool) (s r : ℝ) :=
  let X := r*sin s
  let Y := offset j+r*cos s
  let t := stretch b Y
  B j b X t + t - (Y^3 + et b*Y)

/-- Used only for heights strictly between 0.001 and 33. -/
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Ioo (1/10^42) 6 ∧ A j b s r = h)

theorem A_period (j b : Bool) (s r : ℝ) : A j b (s+2*Real.pi) r = A j b s r := by
  simp only [A, sin_add_two_pi, cos_add_two_pi]

theorem R_period {j b : Bool} {s h : ℝ} (_hh : h ∈ Ioo (1/10^37:ℝ) 33) :
    R j b (s+2*Real.pi) h = R j b s h := by
  simp only [R,A_period]

namespace Polar

variable {j b : Bool} {s r : ℝ}
local notation "X" => r * Real.sin s
local notation "Y" => offset j + r * Real.cos s
local notation "t₀" => stretch b Y

theorem smooth (hb : ContDiffAt ℝ 2 (uncurry (B j b)) (X,t₀)) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) := by
  let x := fun p : ℝ × ℝ => p.2 * sin p.1
  let y := fun p : ℝ × ℝ => offset j + p.2 * cos p.1
  have hx : ContDiffAt ℝ 2 x (s,r) := by unfold x; fun_prop
  have hy : ContDiffAt ℝ 2 y (s,r) := by unfold y; fun_prop
  have ht : ContDiffAt ℝ 2 (fun p => stretch b (y p)) (s,r) :=
    (stretch_smooth b).contDiffAt.comp (s,r) hy
  have hbt := hb.comp (f := fun p => (x p,stretch b (y p))) (s,r) (hx.prodMk ht)
  exact (hbt.add ht).sub ((hy.pow 3).add (contDiffAt_const.mul hy))

private theorem path {x y : ℝ → ℝ} {u v w : ℝ}
    (hb : DifferentiableAt ℝ (uncurry (B j b)) (x w,stretch b (y w)))
    (hx : HasDerivAt x u w) (hy : HasDerivAt y v w) :
    HasDerivAt (fun z => B j b (x z) (stretch b (y z)) + stretch b (y z) -
      ((y z)^3 + et b*y z))
      (d1 (B j b) (x w) (stretch b (y w))*u +
        ((d2 (B j b) (x w) (stretch b (y w))+1)*deriv (stretch b) (y w) -
          (3*(y w)^2+et b))*v) w := by
  have ht : HasDerivAt (fun z => stretch b (y z)) (deriv (stretch b) (y w)*v) w :=
    ((stretch_smooth b).differentiable (by norm_num) (y w)).hasDerivAt.comp w hy
  have h := ((along hb hx ht).add ht).sub ((hy.pow 3).add (hy.const_mul (et b)))
  convert h using 1
  ring

theorem radial (hb : DifferentiableAt ℝ (uncurry (B j b)) (X,t₀)) :
    d2 (A j b) s r =
      d1 (B j b) X t₀*sin s + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s := by
  have hx : HasDerivAt (fun z => z*sin s) (sin s) r := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id r).mul_const (sin s)
  have hy : HasDerivAt (fun z => z*cos s) (cos s) r := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id r).mul_const (cos s)
  exact (path (x := fun z => z * sin s) (y := fun z => offset j + z * cos s)
    hb hx (hy.const_add (offset j))).deriv

theorem angular (hb : DifferentiableAt ℝ (uncurry (B j b)) (X,t₀)) :
    d1 (A j b) s r =
      d1 (B j b) X t₀*(r*cos s) + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) := by
  have hx := (hasDerivAt_sin s).const_mul r
  have hy : HasDerivAt (fun z => r*cos z) (-r*sin s) s := by
    rw [neg_mul,← mul_neg]
    exact (hasDerivAt_cos s).const_mul r
  exact (path (x := fun z => r*sin z) (y := fun z => offset j + r*cos z)
    hb hx (hy.const_add (offset j))).deriv

end Polar

end
end Center77
