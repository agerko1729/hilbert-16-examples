import Quartic75.Exterior.EPConstants

/-! # A fan of rays covering either half of an exterior annulus -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

export Cap75 (eps sigma ep theta d1 d2 FN FN₁ PairBound Twin eps_pos sigma_pos sigma_le
  eps_power along d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth)
export Center75 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small stretch stretch_pos stretch_eq stretch_smooth
  stretch_mono stretch_deriv_pos stretch_nominal stretch_deriv_nominal stretch_second_nominal
  sgn rate)
export Peak75 (p q d c e p_bounds q_bounds d_bounds c_bounds e_bounds p_sharp q_sharp d_sharp c_sharp e_sharp)

def M : ℝ := 20/1000
def cut : ℝ := 6/1000
def w0 : ℝ := 18/1000
def plus (b : Bool) (v : ℝ) := stretch b (1+v)
def minus (b : Bool) (v : ℝ) := stretch b (1-v)
def fan (b : Bool) (v : ℝ) := (plus b v-minus b v)/(plus b v+minus b v)
def nx (j : Bool) (u : ℝ) := sgn j*(-2*u)/(1+u^2)
def ny (j : Bool) (u : ℝ) := sgn j*(1-u^2)/(1+u^2)
def nu (j : Bool) (u : ℝ) := c*nx j u-e*ny j u
def nw (j : Bool) (u : ℝ) := e*nx j u+c*ny j u

def a (j : Bool) (u : ℝ) := p*(nu j u)^2+q*(nw j u)^2
def t (j : Bool) (u : ℝ) := d*(q*c*nw j u-p*e*nu j u)
def k0 := 1-(p*e^2+q*c^2)*d^2
def root (j : Bool) (u : ℝ) := Real.sqrt ((t j u)^2+a j u*k0)
def lam0 (j : Bool) (u : ℝ) := (root j u+t j u)/a j u
def lam1 (j : Bool) (u : ℝ) := (root j u-t j u)/a j u
def D0 (j : Bool) (u : ℝ) := lam0 j u-d*ny j u
def R0 (j : Bool) (u : ℝ) := 1-d^2+2*d*ny j u*lam0 j u-(lam0 j u)^2

def step (w : ℝ) := (w-cut)/(M-cut)
def Z (j : Bool) (w u : ℝ) := w+(R0 j u-M)*stretch false (step w)
def D (j : Bool) (w u : ℝ) := Real.sqrt (1-d^2+d^2*(ny j u)^2-Z j w u)
def lam (j : Bool) (w u : ℝ) := d*ny j u+D j w u
def k (j : Bool) (w u : ℝ) := a j u*(lam j w u-lam0 j u)*(lam j w u+lam1 j u)
def J (j : Bool) (w u : ℝ) := a j u*(lam j w u+lam1 j u)/(D j w u+D0 j u)
def coeff (j : Bool) (w u : ℝ) := 1+(R0 j u-M)*(1+step w+(step w)^2)/(M-cut)

def point (j : Bool) (w u : ℝ) : ℝ×ℝ := (lam j w u*nx j u,-d+lam j w u*ny j u)
def U (j : Bool) (w u : ℝ) := d*e+lam j w u*nu j u
def W (j : Bool) (w u : ℝ) := -(d*c)+lam j w u*nw j u
def K (j b : Bool) (w u : ℝ) := k j w u-ep b*Aux.shift (U j w u) (W j w u)
def Jlog (j : Bool) (w u : ℝ) := 4*lam j w u/(1+u^2)
def tile (_j : Bool) (w u : ℝ) : Prop := 100/G ≤ w ∧ 100/G ≤ M-w ∧ |u| ≤ 1
def clip (w : ℝ) := max 0 (min M w)
def B (j b : Bool) (w u : ℝ) :=
  let z := clip w;
  -Real.log (max (1/G^2) (Z j z u)) - Real.log (max (1/G^2) (K j b z u))/Chart.m -
    ep b*Real.log (max (1/10^6) (Jlog j z u))

def V (s r : ℝ) := w0-r*Real.cos s
def Y (s r : ℝ) := r*Real.sin s
def X (_j b : Bool) (s r : ℝ) := fan b (Y s r)
def depth (b : Bool) (v : ℝ) :=
  plus b v+minus b v-((1+v)^3+(1-v)^3+2*ep b) + 2*ep b*Real.log (plus b v+minus b v)
def A (j b : Bool) (s r : ℝ) := B j b (V s r) (X j b s r)+depth b (Y s r)
def hi (_j : Bool) : ℝ := 52
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Set.Ioo (1/10^6) 6 ∧ A j b s r = h)

end
end Annular75
