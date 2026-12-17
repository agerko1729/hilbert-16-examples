import Quartic75.Center.WCData

/-!
# Polynomial approximations on panels

The polynomial density includes the Jacobian of the affine change
of variables. Adjacent arc panels need to agree only on a marker
for the value of the solution of the scalar ODE.
-/
namespace WideChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

def tol : ℝ := 1/10^150
def d (l r : ℝ) := (r-l)/2

local notation "J" => Icc (-1:ℝ) 1

structure WallPanel (l r : ℝ) (pr : ℝ → ℝ) : Prop where
  le : l ≤ r
  cr : Continuous pr
  r_res : ∀ t ∈ J, |den (X l r t)*pr t - d l r*num (X l r t)| ≤ tol

structure ArcPanel (l r ki kf : ℝ) (pk pu pw pr : ℝ → ℝ) : Prop where
  le : l ≤ r
  dk : Differentiable ℝ pk
  cr : Continuous pr
  u_pos : ∀ t ∈ J, 0 ≤ pu t
  w_neg : ∀ t ∈ J, pw t ≤ 0
  ini : |pk (-1) - ki| ≤ tol
  term : |pk 1 - kf| ≤ tol
  ode : ∀ t ∈ J, |X l r t*deriv pk t + Chart.m*d l r*pk t| ≤ tol
  u_res : ∀ t ∈ J,
    |Dyadic.ChordForm.delta*(pu t)^2 - ((Data.q:ℝ)*(1-X l r t)-1+pk t)| ≤ tol
  w_res : ∀ t ∈ J,
    |Dyadic.ChordForm.delta*(pw t)^2 - (1-(Data.p:ℝ)*(1-X l r t)-pk t)| ≤ tol
  r_res : ∀ t ∈ J, |(X l r t)^2*pk t*pr t -
    d l r*(Dyadic.ChordForm.H₂ (X l r t)*pu t - Dyadic.ChordForm.H₁ (X l r t)*pw t)| ≤ tol

/-- Ordered adjacent panels with the sum of their integrals. -/
inductive WSum : ℕ → ℝ → ℝ → ℝ → Prop where
  | one {l r : ℝ} {pr : ℝ → ℝ} (p : WallPanel l r pr) :
      WSum 1 l r (∫ t in (-1:ℝ)..1, pr t)
  | add {n m : ℕ} {l c r v w : ℝ} (p : WSum n l c v) (q : WSum m c r w) :
      WSum (n+m) l r (v+w)

/-- In addition to the interval and integral, record the two ODE
markers. At a common endpoint the marker is shared. -/
inductive ASum : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | one {l r ki kf : ℝ} {pk pu pw pr : ℝ → ℝ} (p : ArcPanel l r ki kf pk pu pw pr) :
      ASum 1 l r ki kf (∫ t in (-1:ℝ)..1, pr t)
  | add {n m : ℕ} {l c r ki kc kf v w : ℝ}
      (p : ASum n l c ki kc v) (q : ASum m c r kc kf w) :
      ASum (n+m) l r ki kf (v+w)

theorem tol_pos : 0 < tol := by unfold tol; positivity

theorem WSum.le {n : ℕ} {l r v : ℝ} (p : WSum n l r v) : l ≤ r := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

theorem ASum.le {n : ℕ} {l r ki kf v : ℝ} (p : ASum n l r ki kf v) : l ≤ r := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

theorem X_mem {l r t : ℝ} (hlr : l ≤ r) (ht : t ∈ J) : X l r t ∈ Icc l r := by
  have hl := sub_nonneg.mpr hlr
  unfold X
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht.1 hl],
    by linarith only [mul_le_mul_of_nonneg_left ht.2 hl]⟩

end
end WideChord
