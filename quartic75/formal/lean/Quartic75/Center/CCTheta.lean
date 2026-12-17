import Quartic75.Center.CCPolar

/-!
# Angular differential equation for the energy deficit

The factor rho is kept outside H. At zero perturbation H is minus
the angular density of the one-form on the clipped contour.
-/
namespace Center75
noncomputable section
open Set Real

def p (j b : Bool) (s r : ℝ) :=
  P j b (r*sin s) (stretch b (offset j+r*cos s)) * sin s +
    V j b (r*sin s) (stretch b (offset j+r*cos s)) * deriv (stretch b) (offset j+r*cos s) * cos s
def w (j b : Bool) (s r : ℝ) :=
  P j b (r*sin s) (stretch b (offset j+r*cos s)) * r*cos s -
    V j b (r*sin s) (stretch b (offset j+r*cos s)) * deriv (stretch b) (offset j+r*cos s) * r*sin s

def Denom (j b : Bool) (s r : ℝ) := d2 (A j b) s r + rate b * p j b s r
def Num (j b : Bool) (s r : ℝ) := p j b s r * d1 (A j b) s r - w j b s r * d2 (A j b) s r
def H (j b : Bool) (s h : ℝ) := Num j b s (R j b s h) / Denom j b s (R j b s h)

theorem H_false {j : Bool} {h : ℝ} (hh : h ∈ Ioo (1/1000:ℝ) 52) (s : ℝ) :
    H j false s h = -(p j false s (R j false s h) * d1 (R j false) s h + w j false s (R j false s h)) := by
  have hr := R_lower (j:=j) (b := false) (s := s) hh
  have hn : d2 (A j false) s (R j false s h) ≠ 0 := by linarith
  have hd := (R_s (j:=j) (b := false) (s := s) hh).deriv
  change d1 (R j false) s h = _ at hd
  rw [hd]
  unfold H Num Denom
  rw [show rate false = 0 from rfl,zero_mul,add_zero]
  field_simp
  ring

end
end Center75
