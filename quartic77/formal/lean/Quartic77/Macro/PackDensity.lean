import Quartic77.Macro.PackPower
import Quartic77.Macro.PackInv
import Quartic77.Macro.TurnRange

/-! # Polynomial enclosures of the two regularized arc densities -/
namespace Low77.Packed
open Turn Model Quartic77.Fixed
set_option autoImplicit false

structure Coeff where
  C : Bool → Model
  invC : Bool → Model
  invD : Model
  a : Bool → Model
  b : Bool → Model
  c : Bool → Model

structure Coeff.Fit (w : Coeff) (t : ℝ) : Prop where
  C : ∀ i, Fits t (w.C i) (Low77.C i)
  invC : ∀ i, Fits t (w.invC i) (1/Low77.C i)
  invD : Fits t w.invD (1/d false)
  a : ∀ i, Fits t (w.a i) (Low77.a i)
  b : ∀ i, Fits t (w.b i) (Low77.b i)
  c : ∀ i, Fits t (w.c i) (Low77.c i+beta i)

def polyN (w : Coeff) (i : Bool) (z : Model) := w.a i+w.b i*z+w.c i*(z*z)
def polyH (w : Coeff) (i : Bool) (z : Model) :=
  2788*w.a i+2789*w.b i*z+2790*w.c i*(z*z)
def polyM (w : Coeff) (i : Bool) (z u : Model) :=
  let r := (1-u).localize
  let s := sum r n2788
  let b := 1+r*s
  (w.a i*s + w.b i*z*b + w.c i*(z*z)*(1+r*b))*(1+2789*u)

noncomputable section
variable {w : Coeff} {t : ℝ} {z u : Model} {y v : ℝ}

theorem num2788 : Fits t 2788 2788 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 2788
theorem num2789 : Fits t 2789 2789 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 2789
theorem num2790 : Fits t 2790 2790 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 2790

theorem Coeff.Fit.polyN (h : w.Fit t) (ht : |t| ≤ 1) (i : Bool) (hz : Fits t z y) :
    Fits t (Packed.polyN w i z) (num i y) := by
  rw [num,pow_two]
  exact ((h.a i).add ((h.b i).mul hz ht)).add ((h.c i).mul (hz.mul hz ht) ht)

theorem Coeff.Fit.polyH (h : w.Fit t) (ht : |t| ≤ 1) (i : Bool) (hz : Fits t z y) :
    Fits t (Packed.polyH w i z) (H i y) := by
  have he : H i y = 2788*Low77.a i+2789*Low77.b i*y+2790*(Low77.c i+beta i)*(y*y) := by
    rw [H_eq,beta,Chart.m_eq]; ring
  rw [he]
  exact ((num2788.mul (h.a i) ht).add ((num2789.mul (h.b i) ht).mul hz ht)).add
    ((num2790.mul (h.c i) ht).mul (hz.mul hz ht) ht)

theorem Coeff.Fit.polyM (h : w.Fit t) (ht : |t| ≤ 1) (i : Bool)
    (hz : Fits t z y) (hu : Fits t u v) :
    Fits t (Packed.polyM w i z u) (M i y (1-v)*(1+Chart.m*v)) := by
  have hr := (Fits.one.sub hu).localize
  have hs := hr.sum ht n2788
  rw [e2788] at hs
  have hb := Fits.one.add (hr.mul hs ht)
  have h₂ := Fits.one.add (hr.mul hb ht)
  have ha := ((h.a i).mul hs ht).add (((h.b i).mul hz ht).mul hb ht)
  have hc := ((h.c i).mul (hz.mul hz ht) ht).mul h₂ ht
  rw [M,pow_two,Chart.m_eq]
  exact (ha.add hc).mul (Fits.one.add (num2789.mul hu ht)) ht

end
end Low77.Packed
