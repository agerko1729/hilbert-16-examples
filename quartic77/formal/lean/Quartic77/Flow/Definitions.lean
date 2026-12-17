import Quartic77.Concrete
import Quartic77.Projective

/-!
# Fixed auxiliary chart for the rational quartic
The flow proofs use the expanded correction in the coordinates of
Quartic75.FieldChart. Its equality to the correction for the raw
controls is proved below.
-/

namespace Quartic77.Fixed
noncomputable section

abbrev field := Concrete.system

namespace Data
def m : ℚ := Concrete.raw.m
def c : ℚ := Concrete.raw.c
def e : ℚ := Concrete.raw.e
def d : ℚ := Concrete.raw.d
def p : ℚ := Concrete.raw.p
def q : ℚ := Concrete.raw.q
def eps : ℚ := Concrete.raw.eps
def gamma : ℚ := Concrete.raw.gamma
def a0 : ℚ := Concrete.raw.a0
def a1 : ℚ := Concrete.raw.a1
def a2 : ℚ := Concrete.raw.a2
def a3 : ℚ := Concrete.raw.a3
def a4 : ℚ := Concrete.raw.a4
def a5 : ℚ := Concrete.raw.a5
def g : ℚ := Concrete.raw.g
def t0 : ℚ := Concrete.raw.t0
def t1 : ℚ := Concrete.raw.t1
def t3 : ℚ := Concrete.raw.t3
def t5 : ℚ := Concrete.raw.t5

def nu : ℚ := 1/m
def uU : ℚ := Concrete.raw.y5
def uW : ℚ := Concrete.raw.y6
def r0 : ℚ := -Concrete.raw.y2-Concrete.raw.y3
def r1 : ℚ := Concrete.raw.y3
def r2 : ℚ := -Concrete.raw.y1
def s0 : ℚ := Concrete.raw.y2+Concrete.raw.y3+Concrete.raw.y4
def s1 : ℚ := -Concrete.raw.y3
def s2 : ℚ := Concrete.raw.y1
end Data

namespace Aux
open Data

def U (x y : ℝ) : ℝ := c*x - e*y
def W (x y : ℝ) : ℝ := e*x + c*y
def L (y : ℝ) : ℝ := y + d
def Q (u w : ℝ) : ℝ := 1 - u^2 - w^2
def K (u w : ℝ) : ℝ := 1 - p*u^2 - q*w^2
def shift (u w : ℝ) : ℝ := uU*u + uW*w
def Kstar (u w : ℝ) : ℝ := K u w + eps*shift u w

def dQ (u w i j : ℝ) : ℝ := -2*(u*i + w*j)
def dK (u w i j : ℝ) : ℝ := -2*(p*u*i + q*w*j)
def dKstar (u w i j : ℝ) : ℝ := dK u w i j + eps*shift i j

def A1 (z : ℝ) : ℝ := a0 + a1*z + a2*z^2
def A2 (z : ℝ) : ℝ := a3 + a4*z + a5*z^2

def omega (u w i j : ℝ) : ℝ :=
  A1 (Q u w)*j - A2 (Q u w)*i - (1/2)*Q u w*(a2*w-a5*u)*dQ u w i j - g*dK u w i j

def correction (u w i j : ℝ) : ℝ :=
  w*(r0+r1*Q u w+r2*K u w)*i + u*(s0+s1*Q u w+s2*K u w)*j

def omegaStar (u w i j : ℝ) : ℝ := omega u w i j + eps*correction u w i j

def T (x : ℝ) : ℝ := t0 + t1*x + t3*x^3 + t5*x^5
def b (x : ℝ) : ℝ := -(t5:ℝ)*x^4
def sigma : ℝ := (eps:ℝ)*(gamma:ℝ)

/-- Value of α at (x,y) in the direction (dx,dy). -/
def alpha (x y dx dy : ℝ) : ℝ :=
  let u := U x y
  let w := W x y
  let i := U dx dy
  let j := W dx dy
  Kstar u w*dQ u w i j + nu*Q u w*dKstar u w i j + eps*Q u w*Kstar u w*(dy/L y)
    - sigma*(omegaStar u w i j + eps*b x*dx + eps*T x*(dy/L y))

def alphaX (x y : ℝ) : ℝ := alpha x y 1 0
def alphaY (x y : ℝ) : ℝ := alpha x y 0 1

theorem alpha_linear (x y a h : ℝ) :
    alpha x y a h = a*alphaX x y + h*alphaY x y := by
  unfold alphaX alphaY alpha
  generalize U x y = u, W x y = w
  simp only [U, W, dKstar, omegaStar, correction, omega, dQ, dK, shift]
  ring

theorem correction_raw (u w i j : ℝ) :
    correction u w i j = Quartic77.Aux.correction Concrete.raw u w i j := by
  simp only [correction, r0, r1, r2, s0, s1, s2, Quartic77.Aux.correction,
    Quartic77.Aux.chi, Rat.cast_sub, Rat.cast_add, Rat.cast_neg]
  change _ = ((Concrete.raw.y1:ℝ)*K u w + Concrete.raw.y2 +
    Concrete.raw.y3*(1-Q u w))*(u*j-w*i) + Concrete.raw.y4*u*j
  ring

theorem alpha_raw (x y dx dy : ℝ) :
    alpha x y dx dy = Quartic77.Aux.alpha Concrete.raw x y dx dy := by
  simp only [alpha, omegaStar, correction_raw]
  rfl

def toPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/w.2, 1/w.2 - d)
/-- Auxiliary coordinates to physical coordinates. -/
def fromPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/L w.2, 1/L w.2)

theorem L_toPlane (w : ℝ × ℝ) : L (toPlane w).2 = 1/w.2 := by
  simp [L,toPlane]

theorem from_to (w : ℝ × ℝ) (h : w.2 ≠ 0) : fromPlane (toPlane w) = w := by
  ext <;> simp [fromPlane,toPlane,L,h]

theorem to_from (w : ℝ × ℝ) (h : L w.2 ≠ 0) : toPlane (fromPlane w) = w := by
  ext
  · simp [fromPlane,toPlane,h]
  · simp [fromPlane,toPlane,L]

def fstar (x y : ℝ) : ℝ :=
  Real.log (Q (U x y) (W x y)) + nu * Real.log |Kstar (U x y) (W x y)|

def energy (w : ℝ × ℝ) : ℝ :=
  fstar (toPlane w).1 (toPlane w).2 + eps * Real.log |L (toPlane w).2|

def dfstar (x y dx dy : ℝ) : ℝ :=
  let u := U x y
  let w := W x y
  let i := U dx dy
  let j := W dx dy
  dQ u w i j / Q u w + nu * (dKstar u w i j / Kstar u w)

def thetaDen (x y : ℝ) : ℝ :=
  Q (U x y) (W x y) * Kstar (U x y) (W x y) - sigma*T x

def theta (x y dx dy : ℝ) : ℝ :=
  (omegaStar (U x y) (W x y) (U dx dy) (W dx dy)
    + eps*b x*dx - T x*dfstar x y dx dy) / thetaDen x y

theorem fstar_derivative {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hq : Q (U (x t) (y t)) (W (x t) (y t)) ≠ 0)
    (hk : Kstar (U (x t) (y t)) (W (x t) (y t)) ≠ 0) :
    HasDerivAt (fun s => fstar (x s) (y s)) (dfstar (x t) (y t) dx dy) t := by
  let u := fun s => U (x s) (y s)
  let w := fun s => W (x s) (y s)
  let i := U dx dy
  let j := W dx dy
  have hu : HasDerivAt u i t := (hx.const_mul (c:ℝ)).sub (hy.const_mul (e:ℝ))
  have hw : HasDerivAt w j t := (hx.const_mul (e:ℝ)).add (hy.const_mul (c:ℝ))
  have hs : HasDerivAt (fun s => shift (u s) (w s)) (shift i j) t :=
    (hu.const_mul (uU:ℝ)).add (hw.const_mul (uW:ℝ))
  have hdq : HasDerivAt (fun s => Q (u s) (w s)) (dQ (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub (hu.pow 2)).sub (hw.pow 2)) using 1
    simp [dQ]; ring
  have hdk : HasDerivAt (fun s => K (u s) (w s)) (dK (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub ((hu.pow 2).const_mul (p:ℝ))).sub
      ((hw.pow 2).const_mul (q:ℝ))) using 1
    simp [dK]; ring
  have hdk' : HasDerivAt (fun s => Kstar (u s) (w s)) (dKstar (u t) (w t) i j) t :=
    hdk.add (hs.const_mul (eps:ℝ))
  simp only [fstar,Real.log_abs]
  exact (hdq.log hq).add ((hdk'.log hk).const_mul (nu:ℝ))

end Aux

theorem field_projective (X Z : ℝ) (hz : Z ≠ 0) :
    let x := X/Z
    let y := 1/Z-(Data.d:ℝ)
    field (X,Z) =
      (Z^4*(-x*Aux.alphaX x y - Aux.L y*Aux.alphaY x y), Z^4*(-Aux.alphaX x y)) := by
  simp only [Aux.alphaX, Aux.alphaY, Aux.alpha_raw]
  exact Quartic77.field_projective Concrete.raw X Z hz

namespace Chart
def m : ℝ := (Data.m : ℝ)
def Q (x y : ℝ) := Aux.Q (Aux.U x y) (Aux.W x y)
def K (x y : ℝ) := Aux.K (Aux.U x y) (Aux.W x y)
def Kstar (x y : ℝ) := Aux.Kstar (Aux.U x y) (Aux.W x y)
def T : ℝ := Real.log (Q Input.xi (-Data.d)) + Real.log (K Input.xi (-Data.d))/m
def ellipse (q : ℝ × ℝ) := K (Aux.toPlane q).1 (Aux.toPlane q).2
def L (q : ℝ × ℝ) := 1 / q.2
def energy := Aux.energy
end Chart

namespace Dyadic.Contact
def xi : ℝ := Input.xi
def a : ℝ := (Data.p:ℝ)*(Data.c:ℝ)^2 + (Data.q:ℝ)*(Data.e:ℝ)^2
def Q (x : ℝ) := Chart.Q x (-Data.d)
def K (x : ℝ) := Chart.K x (-Data.d)
end Dyadic.Contact

namespace Dyadic.ChordForm

def height (u w : ℝ) := Real.log (Aux.Q u w) + Real.log (Aux.K u w) / Chart.m

def df (u w i j : ℝ) :=
  Aux.dQ u w i j / Aux.Q u w + (Aux.dK u w i j / Aux.K u w) / Chart.m

def psi (x u w i j : ℝ) :=
  (Aux.omega u w i j - Aux.T x * df u w i j) / (Aux.Q u w * Aux.K u w)

variable {U W : ℝ → ℝ} {t i j : ℝ}

theorem Q_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t) :
    HasDerivAt (fun s => Aux.Q (U s) (W s)) (Aux.dQ (U t) (W t) i j) t := by
  convert (((hasDerivAt_const t (1:ℝ)).sub (hu.pow 2)).sub (hw.pow 2)) using 1
  simp [Aux.dQ]
  ring

theorem K_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t) :
    HasDerivAt (fun s => Aux.K (U s) (W s)) (Aux.dK (U t) (W t) i j) t := by
  convert (((hasDerivAt_const t (1:ℝ)).sub ((hu.pow 2).const_mul (Data.p:ℝ))).sub
    ((hw.pow 2).const_mul (Data.q:ℝ))) using 1
  simp [Aux.dK]
  ring

theorem height_deriv (hu : HasDerivAt U i t) (hw : HasDerivAt W j t)
    (hz : Aux.Q (U t) (W t) ≠ 0) (hk : Aux.K (U t) (W t) ≠ 0) :
    HasDerivAt (fun s => height (U s) (W s)) (df (U t) (W t) i j) t :=
  ((Q_deriv hu hw).log hz).add (((K_deriv hu hw).log hk).div_const Chart.m)


end Dyadic.ChordForm
end
end Quartic77.Fixed
