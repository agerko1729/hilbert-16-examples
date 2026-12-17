import Quartic75.Medium.UNPolar

/-!
# Angular differential equation for the energy deficit

The factor rho is kept outside H. At zero perturbation H is minus
the angular density of the one-form on the clipped contour.
-/
namespace Mid75.Upper
noncomputable section
open Set Real

def p (b : Bool) (s r : ℝ) :=
  P b (r*sin s) (stretch b (63/100+r*cos s)) * sin s +
    V b (r*sin s) (stretch b (63/100+r*cos s)) * deriv (stretch b) (63/100+r*cos s) * cos s
def w (b : Bool) (s r : ℝ) :=
  P b (r*sin s) (stretch b (63/100+r*cos s)) * r*cos s -
    V b (r*sin s) (stretch b (63/100+r*cos s)) * deriv (stretch b) (63/100+r*cos s) * r*sin s

def Denom (b : Bool) (s r : ℝ) := d2 (A b) s r + rate b * p b s r
def Num (b : Bool) (s r : ℝ) := p b s r * d1 (A b) s r - w b s r * d2 (A b) s r
def H (b : Bool) (s h : ℝ) := Num b s (R b s h) / Denom b s (R b s h)

theorem H_false {h : ℝ} (hh : h ∈ Ioo (1/1000:ℝ) 40) (s : ℝ) :
    H false s h = -(p false s (R false s h) * d1 (R false) s h + w false s (R false s h)) := by
  have hr := R_lower (b := false) (s := s) hh
  have hn : d2 (A false) s (R false s h) ≠ 0 := by linarith
  have hd := (R_s (b := false) (s := s) hh).deriv
  change d1 (R false) s h = _ at hd
  rw [hd]
  unfold H Num Denom
  rw [show rate false = 0 from rfl,zero_mul,add_zero]
  field_simp
  ring

end
end Mid75.Upper
