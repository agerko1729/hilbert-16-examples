import Quartic75.Center.CCStretch
import Quartic75.Flow.LMPolarDeriv

/-! # Peak coordinates on the two negative-level components -/
namespace Peak75
noncomputable section
open Quartic75
set_option autoImplicit false

export Cap75 (eps sigma ep theta d1 d2 FN FN₁ PairBound Twin eps_pos sigma_pos sigma_le
  eps_power along d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth)
export Center75 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small stretch stretch_pos stretch_eq stretch_smooth
  stretch_mono stretch_deriv_pos stretch_nominal stretch_deriv_nominal stretch_second_nominal
  sgn rate)

abbrev p : ℝ := Data.p
abbrev q : ℝ := Data.q
abbrev d : ℝ := Data.d
abbrev c : ℝ := Data.c
abbrev e : ℝ := Data.e
def a := p + q*e^2/c^2
def u0 := q*e*d/(a*c^2)
def k0 := 1-p*q*d^2/(a*c^2)
def vmin := Real.sqrt (k0/a)
def v0 : ℝ := 48/100
def l := v0-u0
def k (v : ℝ) := a*v^2-k0
def Z (v u : ℝ) := 1-(1+k v)/q-(1-p/q)*u^2
def F0 := Real.log (Z v0 l) + Real.log (k v0)/Chart.m

def wSq (v u : ℝ) := (1-p*u^2+k v)/q
def w (v u : ℝ) := Real.sqrt (max (1/1000) (wSq v u))
def W (j : Bool) (v u : ℝ) := sgn j*w v u
def point (j : Bool) (v u : ℝ) : ℝ × ℝ := (c*u+e*W j v u, -e*u+c*W j v u)
def wall (j : Bool) (v u : ℝ) := (point j v u).2+d
def w0 (v : ℝ) := (d+e*(v-u0))/c
def g (v u : ℝ) := e-(c*p/q)*(u-(v-u0))/(w v u+w0 v)
def Jlog (j b : Bool) (v u : ℝ) :=
  if j then wall true v u else (v-u0)*g v u/stretch b 1
def K (j b : Bool) (v u : ℝ) := k v-ep b*Aux.shift u (W j v u)

def zmin (j : Bool) : ℝ := if j then 875/1000 else 75/1000
def tile (j : Bool) (v u : ℝ) : Prop := vmin < v ∧ 1/G ≤ k v ∧ zmin j ≤ Z v u
def B (j b : Bool) (v u : ℝ) :=
  let t := max vmin v
  F0 - Real.log (max (1/1000) (Z t u)) -
    Real.log (max (1/G^2) (K j b t u))/Chart.m - ep b*Real.log (max (1/10^6) (Jlog j b t u))

def V (s r : ℝ) := v0+r*Real.cos s
def Y (s r : ℝ) := 1+r*Real.sin s
def z (b : Bool) (y : ℝ) := stretch b y/stretch b 1
def U (j b : Bool) (v y : ℝ) := if j then 1-y else (v-u0)*(z b y-1)
def X (j b : Bool) (s r : ℝ) := U j b (V s r) (Y s r)
def depth (j b : Bool) (y : ℝ) := if j then 0 else stretch b y-(y^3+ep b*y)
def A (j b : Bool) (s r : ℝ) := B j b (V s r) (X j b s r) + depth j b (Y s r)
def hi (j : Bool) : ℝ := if j then 1/1000 else 22/10
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Set.Ioo (1/10^6) 6 ∧ A j b s r = h)

end
end Peak75
