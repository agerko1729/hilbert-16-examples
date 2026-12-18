import Quartic77.Input
import Quartic77.Field

/-!
# A second coefficient formula using an integer exponent
The input approximations to p,q are replaced by the solution of two
linear equations. Both intersection abscissas and the tangency are
rational. The recurrence for the ellipse moments uses only ring
operations and division. It determines the constant of the wall polynomial.
-/
namespace Quartic77.Concrete

def c : ℚ := Input.approx.c
def e : ℚ := Input.approx.e
def V : ℚ := 1 - Input.d ^ 2
def U (x : ℚ) : ℚ := c*x + e*Input.d
def W (x : ℚ) : ℚ := e*x - c*Input.d
def Q (x : ℚ) : ℚ := V - x^2

def bP : ℚ := 2789*Input.xi*(U Input.xi)^2 - Q Input.xi*c*U Input.xi
def bQ : ℚ := 2789*Input.xi*(W Input.xi)^2 - Q Input.xi*e*W Input.xi

def det : ℚ := (U Input.xm)^2*bQ - (W Input.xm)^2*bP
def p : ℚ := (bQ - (W Input.xm)^2*(2789*Input.xi)) / det
def q : ℚ := ((U Input.xm)^2*(2789*Input.xi) - bP) / det

def xp : ℚ := 2*c*e*Input.d*(q-p)/(p*c^2+q*e^2) - Input.xm
def ell : ℚ := 1 - 1/p
def A : ℚ := 1 - 1/q
def r (x : ℚ) : ℚ := Q x / A

/-- Integral from 0 to 1 of the n-th power of k + (v-k)u². -/
def moment (k v : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (v^(n+1) + 2*(n+1 : ℕ)*k*moment k v n) / (2*(n+1 : ℕ)+1)

def base (x : ℚ) : ℚ :=
  - W x * (Input.a0 * moment (ell/A) (r x) 2788 +
    (Input.a1 + ell*Input.a2)*A * moment (ell/A) (r x) 2789) +
    U x * (Input.a3 * moment 1 (r x) 2788 +
    (Input.a4 + A*Input.a5)*A * moment 1 (r x) 2789) +
    (r x)^2788 * (Input.t1*x + Input.t3*x^3 + Input.t5*x^5) / 2789

def coeff : ℚ := ((r xp)^2788 - (r Input.xm)^2788) / 2789
def target : ℚ := -(1 / 10 ^ 30000)

def calibrated : ℚ := (target - (base xp - base Input.xm)) / coeff

/-- Restrict the constant to its prescribed interval. -/
def tolerance : ℚ := 1 / 10 ^ 390
def t0 : ℚ := max (Input.t0 - tolerance) (min (Input.t0 + tolerance) calibrated)

def normalized : Params := Input.configured p q t0
def raw : Params := normalized.toRaw
noncomputable def system := Quartic77.field raw

theorem t0_lower : Input.t0 - tolerance ≤ t0 := le_max_left _ _

theorem t0_upper : t0 ≤ Input.t0 + tolerance := by
  have h : 0 ≤ tolerance := by unfold tolerance; positivity
  unfold t0
  exact max_le (by linarith only [h]) (min_le_left _ _)

theorem t0_near : |t0 - Input.t0| ≤ tolerance := by
  rw [abs_le]
  constructor <;> linarith only [t0_lower, t0_upper]

end Quartic77.Concrete
