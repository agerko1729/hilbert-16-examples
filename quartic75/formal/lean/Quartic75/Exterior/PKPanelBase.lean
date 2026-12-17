import Quartic75.Exterior.PKResidual
import Quartic75.Exterior.PKInitial
import Quartic75.Center.WCDensityBase

/-! # Polynomial panels on the exterior peaks -/
namespace PKChord.Panel
open Quartic75 Set
open Dyadic.ChordForm (delta H₁ H₂)
noncomputable section
set_option autoImplicit false
export MidChord (X X_left X_right X_der)
export WideChord (d X_mem)

def jtol (l tol : ℝ) := tau l * tol / 100000

local notation "I" => Icc (-1:ℝ) 1

structure ArcPanel (l A tol : ℝ) (sym : Bool) (a b ji jf : ℝ) (pj pv pw pr : ℝ → ℝ) : Prop where
  le : a ≤ b
  dj : Differentiable ℝ pj
  cr : Continuous pr
  ini : |pj (-1) - ji| ≤ 2*jtol l tol
  term : |pj 1 - jf| ≤ 2*jtol l tol
  ode : ∀ u ∈ I, |zz (PKChord.b l) A (X a b u)*deriv pj u +
      6*Chart.m*d a b*(PKChord.b l-A)*t (X a b u)*pj u| ≤ jtol l tol
  res : ∀ u ∈ I, Residual l A tol sym (X a b u) (d a b) (pj u) (pv u) (pw u) (pr u)

/-- Ordered panels. Neighbors use a common marker for J at their meeting point. -/
inductive ASum (l A tol : ℝ) (sym : Bool) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | one {a b ji jf : ℝ} {pj pv pw pr : ℝ → ℝ} (p : ArcPanel l A tol sym a b ji jf pj pv pw pr) :
      ASum l A tol sym 1 a b ji jf (∫ t in (-1:ℝ)..1, pr t)
  | add {n m : ℕ} {a b c ji jc jf v w : ℝ}
      (p : ASum l A tol sym n a c ji jc v) (q : ASum l A tol sym m c b jc jf w) :
      ASum l A tol sym (n+m) a b ji jf (v+w)

theorem ASum.le {l A tol : ℝ} {sym : Bool} {n : ℕ} {a b ji jf v : ℝ}
    (p : ASum l A tol sym n a b ji jf v) : a ≤ b := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

end
end PKChord.Panel
