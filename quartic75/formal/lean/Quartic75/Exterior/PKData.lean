import Quartic75.Exterior.EPNominalRoots
import Quartic75.Late.LLData

/-!
# Cubic parametrization of the exterior peaks

The parameter is the logarithm of the absolute value of K at
the turn with largest Q. The cubic in s runs between the two
turns and has a stationary point at each one.
-/
namespace PKChord
noncomputable section
open Quartic75
open Dyadic.ChordForm (delta H₁ H₂)
set_option autoImplicit false

abbrev q := Peak75.q
abbrev p := Peak75.p
abbrev Q := Dyadic.Contact.Q
abbrev K := Dyadic.Contact.K
abbrev tau := LateChord.tau
def b (l : ℝ) := (q-1-tau l)/q
def F (l : ℝ) := Real.log (b l)+l/Chart.m
def h (l : ℝ) := Peak75.F0-F l
def a (l : ℝ) := (Peak75.Nominal.turns (F l)).1
def kappa (l : ℝ) := q*(1-a l)-1
def x (i : Bool) (l : ℝ) := if i then (Peak75.Nominal.contacts (F l)).2
  else (Peak75.Nominal.contacts (F l)).1

def H (s : ℝ) := s^2*(3-2*s)
def t (s : ℝ) := s*(1-s)
def zz (b a s : ℝ) := b-(b-a)*H s
def z (l s : ℝ) := zz (b l) (a l) s
def y (i : Bool) (l : ℝ) := Classical.epsilon
  (fun s : ℝ => s ∈ Set.Icc 0 1 ∧ z l s = Q (x i l))
def den (x : ℝ) := Q x*LateChord.K' x+Chart.m*K x*LateChord.Q' x

structure Good (l : ℝ) : Prop where
  turns : Peak75.Nominal.Turns (F l) (a l) (b l)
  contacts : Peak75.Nominal.Contacts (F l) (x false l) (x true l)
  scale : tau l < 7/1000
  turn : 9196/10000 < b l ∧ b l < 921/1000
  low : 82/100 < a l ∧ a l < 918/1000
  kleft : 3/100 < kappa l ∧ kappa l < 13/10
  left : -34/100 < x false l ∧ x false l < -1223/10000
  right : -1215/10000 < x true l ∧ x true l < -116/1000
  dl : den (x false l) < -1/10
  dr : 1/10 < den (x true l)
  lower : 2/100 < y true l
  order : y true l < y false l
  upper : y false l < 97/100
  marks : ∀ i, z l (y i l) = Q (x i l)

def JJ (b a s : ℝ) := Real.exp (Chart.m*(Real.log (zz b a s)-Real.log b))
def J (l s : ℝ) := JJ (b l) (a l) s
def k (l s : ℝ) := tau l / J l s
def D (l s : ℝ) := q*(1-z l s)-1-k l s
def U (l s : ℝ) := Real.sqrt (D l s / delta)
def W (l s : ℝ) := Real.sqrt ((1-p+p*z l s+k l s)/delta)

def weight (l s : ℝ) := 6*(b l-a l)*t s * J l s / (z l s)^2
def uTerm (l s : ℝ) := weight l s * H₂ (z l s) * U l s
def wTerm (l s : ℝ) := weight l s * H₁ (z l s) * W l s
def density (sym : Bool) (l s : ℝ) := if sym then 2*uTerm l s else uTerm l s+wTerm l s

def whole (l : ℝ) := ∫ s in (0:ℝ)..1, density true l s
def patch (l : ℝ) := ∫ s in y true l..y false l, (wTerm l s-uTerm l s)
def arc (full : Bool) (l : ℝ) := if full then -whole l else whole l+patch l
def wall (l : ℝ) := tau l*(∫ x in x false l..x true l, LateChord.R x) +
  J l (y true l)*LateChord.B (x true l)-J l (y false l)*LateChord.B (x false l)
def N (full : Bool) (l : ℝ) := tau l*Peak75.Nominal.test full (h l)

theorem tau_pos (l : ℝ) : 0 < tau l := Real.exp_pos _
theorem J_pos (l s : ℝ) : 0 < J l s := Real.exp_pos _
theorem k_pos (l s : ℝ) : 0 < k l s := div_pos (tau_pos l) (J_pos l s)
theorem qb (l : ℝ) : q*(1-b l)-1 = tau l := by
  unfold b
  have hq : q ≠ 0 := ne_of_gt (by linarith only [Chart.q_bounds.1])
  field_simp
  ring

end
end PKChord
