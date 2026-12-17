import Quartic75.Exterior.EPNominalArc
import Quartic75.Low.LOWallCoeff
import Quartic75.Low.LOContact

/-! # Period data for the two annular components -/

namespace RingChord
open Quartic75
export Peak75.Nominal (kAt kAt_pos kAt_eq)
export LowChord (Q K C d X H P B weight core E0 ref)
noncomputable section
set_option autoImplicit false

def Edge (inner : Bool) (z k : ℝ) : Prop :=
  if inner then 6/1000 < z ∧ k < 1/10^30 else z < 6/1000 ∧ 18/1000 < k

structure Hit (inner right : Bool) (F t : ℝ) : Prop where
  side : if right then 0 < t else t < 0
  pos : 0 < Q t
  neg : K t < 0
  level : Dyadic.Contact.height t = F
  edge : Edge inner (Q t) (-K t)

def x (inner right : Bool) (F : ℝ) := Classical.epsilon (Hit inner right F)

structure Root (inner i : Bool) (F s z : ℝ) : Prop where
  pos : 0 < z
  eqn : C i*z+kAt F z = C i-1+d i*s^2
  sign : if inner then 0 < C i*z-Chart.m*kAt F z else C i*z-Chart.m*kAt F z < 0

def Z (inner i : Bool) (F s : ℝ) := Classical.epsilon (Root inner i F s)
def k (inner i : Bool) (F s : ℝ) := kAt F (Z inner i F s)
def interval (inner i : Bool) (F : ℝ) := Set.Icc (X i (x inner false F)) (X i (x inner true F))
def band : Set ℝ := Set.Ioo (-52) (-57/10)

def cut := LowChord.Fractions.primitive
def diff (inner : Bool) (v : ℝ → ℝ) (F : ℝ) := v (x inner true F) - v (x inner false F)
def axisMass (inner : Bool) (g : Bool → ℝ → ℝ → ℝ) (i : Bool) (F : ℝ) :=
  ∫ s in X i (x inner false F)..X i (x inner true F), g i F s
def mass (inner : Bool) (g : Bool → ℝ → ℝ → ℝ) (F : ℝ) :=
  axisMass inner g true F - axisMass inner g false F

def A (inner i : Bool) (F s : ℝ) := H i (Z inner i F s) /
  (Z inner i F s*(C i*Z inner i F s-Chart.m*k inner i F s))
def D (i : Bool) (F s : ℝ) := (P i (B i s)-P i (Z true i F s))/weight F
def outer (i : Bool) (F s : ℝ) := P i (Z false i F s)/weight F
def shift (j : Bool) (F : ℝ) := (E0 (EllipseRef.epX j)-E0 (x true j F))/weight F

def E (inner : Bool) (F : ℝ) := diff inner (fun t => (Q t)^(Chart.m-1:ℝ)*core t) F +
  mass inner (fun i f s => P i (Z inner i f s)) F
def piece (inner : Bool) (F : ℝ) := diff inner cut F - E inner F / weight F
def test (F : ℝ) := piece true F - piece false F

end
end RingChord

namespace Annular75.Nominal

noncomputable def test (j : Bool) (h : ℝ) := if j then RingChord.test (-h) else -RingChord.test (-h)

end Annular75.Nominal

