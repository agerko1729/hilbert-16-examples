import Quartic75.Late.LLData
import Quartic75.Center.WCDensityBase

/-!
# Polynomial panels along the level arc

Both middle pieces on [-u,u] are integrated on [0,u]. Their odd
terms cancel, so that the symmetric panel density has just one term.
The density residual includes the Jacobian of the affine substitution.
-/

namespace LateChord
open Quartic75 Set
open Dyadic.ChordForm (delta H₁ H₂)
noncomputable section
set_option autoImplicit false
export MidChord (X X_left X_right X_der)
export WideChord (d X_mem)

def jtol (l tol : ℝ) := tau l * tol / 100000

def parts (sym : Bool) (z s v w : ℝ) :=
  if sym then 2*(H₂ z*s^2*v) else H₂ z*s^2*v + H₁ z*s*w

def both (l : ℝ) (sym : Bool) (s : ℝ) :=
  if sym then F l s + F l (-s) else F l s

local notation "I" => Icc (-1:ℝ) 1

structure ArcPanel (l tol : ℝ) (sym : Bool) (a b ji jf : ℝ) (pj pv pw pr : ℝ → ℝ) : Prop where
  le : a ≤ b
  dj : Differentiable ℝ pj
  cr : Continuous pr
  v_pos : ∀ t ∈ I, 0 ≤ pv t
  v_bound : ∀ t ∈ I, pv t ≤ 10
  w_pos : ∀ t ∈ I, 0 ≤ pw t
  w_bound : ∀ t ∈ I, pw t ≤ 1
  ini : |pj (-1) - ji| ≤ 2*jtol l tol
  term : |pj 1 - jf| ≤ 2*jtol l tol
  ode : ∀ t ∈ I, |(1-(X a b t)^2)*deriv pj t + 2*Chart.m*d a b*X a b t*pj t| ≤ jtol l tol
  v_res : ∀ t ∈ I,
    |pj t*(delta*(X a b t)^2*(pv t)^2 - (Data.q:ℝ)*r l*(X a b t)^2 + tau l) - tau l| ≤ tol
  w_res : ∀ t ∈ I,
    |pj t*(delta*(pw t)^2 - 1 + (Data.p:ℝ) - (Data.p:ℝ)*z l (X a b t)) + tau l| ≤ tol
  r_res : ∀ t ∈ I, |(z l (X a b t))^2*pr t -
    d a b*2*r l*pj t*parts sym (z l (X a b t)) (X a b t) (pv t) (pw t)| ≤ tol

/-- Ordered panels. Neighbors use a common marker for J at their meeting point. -/
inductive ASum (l tol : ℝ) (sym : Bool) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | one {a b ji jf : ℝ} {pj pv pw pr : ℝ → ℝ} (p : ArcPanel l tol sym a b ji jf pj pv pw pr) :
      ASum l tol sym 1 a b ji jf (∫ t in (-1:ℝ)..1, pr t)
  | add {n m : ℕ} {a b c ji jc jf v w : ℝ}
      (p : ASum l tol sym n a c ji jc v) (q : ASum l tol sym m c b jc jf w) :
      ASum l tol sym (n+m) a b ji jf (v+w)

theorem ASum.le {l tol : ℝ} {sym : Bool} {n : ℕ} {a b ji jf v : ℝ}
    (p : ASum l tol sym n a b ji jf v) : a ≤ b := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

end
end LateChord
