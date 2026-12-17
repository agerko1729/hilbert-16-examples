import Quartic75.Exterior.PEPoly

/-! # Integer checks on the residuals of a polynomial panel -/
namespace PeakEarly.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Kind)
set_option autoImplicit false

def small (v : Model) : Prop := v.absSize*10^105 ≤ Dyadic.S
def tighter (v : Model) : Prop := v.absSize*10^110 ≤ Dyadic.S
def nonneg (v : P) : Prop := wt v.tail ≤ v.headD 0
def bounded (v : P) : Prop := wt (diff v) ≤ 10^6*Dyadic.S
instance (v : Model) : Decidable (small v) := by unfold small; infer_instance
instance (v : Model) : Decidable (tighter v) := by unfold tighter; infer_instance
instance (v : P) : Decidable (nonneg v) := by unfold nonneg; infer_instance
instance (v : P) : Decidable (bounded v) := by unfold bounded; infer_instance

namespace Arc
variable (x : Arc) (s : Limits)

def roots : Prop := nonneg x.e ∧ nonneg x.v ∧ small (er (x.line s) x.e) ∧ small (wr (x.line s) x.v)
instance : Decidable (x.roots s) := by unfold roots; infer_instance

def check (k : Kind) : Prop := match k with
  | .low => nonneg x.u ∧ small (x.turnU s) ∧ small (x.turnF s) ∧ bounded x.f
  | .patch => x.roots s ∧ nonneg x.u ∧ nonneg x.w ∧
      small (er (x.line s) x.u+exactP x.j) ∧ small (wr (x.line s) x.w-exactP x.j) ∧
      small (x.patchF s) ∧ small (x.patchG s) ∧ bounded x.f ∧ bounded x.g
  | .jump => x.roots s ∧ small (x.ellipseF s true)
  | .base => x.roots s ∧ small (x.ellipseF s false)
  | .ratio => True
  | .top => small (x.topF s)
  | .wall => small (x.wallF s)
instance (k : Kind) : Decidable (x.check s k) := by cases k <;> unfold check <;> infer_instance

structure Valid (k : Kind) : Prop where
  le : x.a ≤ x.b
  ini : |atZ x.j (-1)-x.ji| * 10^110 ≤ Dyadic.S
  term : |atZ x.j 1-x.jf| * 10^110 ≤ Dyadic.S
  ode : tighter (x.ode k s)
  res : x.check s k
end Arc
end PeakEarly.Cert
