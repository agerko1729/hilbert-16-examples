import Quartic77.Upper.TauTerm

/-! Straight-line formulas for the unperturbed and perturbed regular period forms. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed
open Chord (Slot)
open Term (extra int)
local infixl:65 " +ₜ " => Term.add
local infixl:65 " -ₜ " => Term.sub
local infixl:70 " *ₜ " => Term.mul

abbrev base (j : Slot) := extra (.base j)
def square (u : Term) := u *ₜ u
def U (v₁ v₂ : Term) := base .c *ₜ v₁ -ₜ base .e *ₜ v₂
def W (v₁ v₂ : Term) := base .e *ₜ v₁ +ₜ base .c *ₜ v₂
def u := U Term.x Term.y
def w := W Term.x Term.y
def Q := int 1 -ₜ square u -ₜ square w
def K := int 1 -ₜ base .p *ₜ square u -ₜ base .q *ₜ square w
def shift (i j : Term) := extra .uU *ₜ i +ₜ extra .uW *ₜ j
def dq (i j : Term) := int (-2) *ₜ (u *ₜ i +ₜ w *ₜ j)
def dk (i j : Term) := int (-2) *ₜ (base .p *ₜ u *ₜ i +ₜ base .q *ₜ w *ₜ j)
def T := base .t0 +ₜ base .t1 *ₜ Term.x +ₜ
  base .t3 *ₜ (square Term.x *ₜ Term.x) +ₜ base .t5 *ₜ (square (square Term.x) *ₜ Term.x)
def om (i j : Term) :=
  (base .a0 +ₜ base .a1 *ₜ Q +ₜ int 1 *ₜ square Q) *ₜ j -ₜ
    (base .a3 +ₜ base .a4 *ₜ Q +ₜ base .a5 *ₜ square Q) *ₜ i -ₜ
    extra .half *ₜ Q *ₜ (int 1 *ₜ w -ₜ base .a5 *ₜ u) *ₜ dq i j -ₜ base .g *ₜ dk i j
def corr (i j : Term) :=
    w *ₜ (extra .r0 +ₜ extra .r1 *ₜ Q +ₜ extra .r2 *ₜ K) *ₜ i +ₜ
    u *ₜ (extra .s0 +ₜ extra .s1 *ₜ Q +ₜ extra .s2 *ₜ K) *ₜ j
def KS := K +ₜ extra .eps *ₜ shift u w
def D := Q *ₜ KS
def H := D -ₜ extra .sig *ₜ T
def den := D *ₜ H
def pristine (v₁ v₂ : Term) :=
  let i := U v₁ v₂
  let j := W v₁ v₂
  KS *ₜ dq i j +ₜ extra .nu *ₜ Q *ₜ (dk i j +ₜ extra .eps *ₜ shift i j)
def perturb (v₁ v₂ : Term) :=
  let i := U v₁ v₂
  let j := W v₁ v₂
  om i j +ₜ extra .eps *ₜ corr i j +ₜ
    extra .eps *ₜ ((int 0 -ₜ base .t5) *ₜ square (square Term.x)) *ₜ v₁
def nume (v₁ v₂ : Term) := D *ₜ perturb v₁ v₂ -ₜ T *ₜ pristine v₁ v₂
def first := pristine (int 1) (int 0) -ₜ extra .sig *ₜ perturb (int 1) (int 0)
def nx := nume (int 1) (int 0)
def ny := nume (int 0) (int 1)
def numer (b : Bool) (n : Term) := n.part b *ₜ den -ₜ n *ₜ den.part b
def curl := numer true ny -ₜ numer false nx

end Tau

end
end Quartic77.Upper
