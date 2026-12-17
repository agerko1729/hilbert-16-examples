import Quartic77.Upper.Transverse

/-! Changes of linear coordinates for the transverse section theorem. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
variable (l : Loop)
def mat (a b c d : ℝ) (P : Plane) : Plane := (a*P.1+b*P.2,c*P.1+d*P.2)

theorem mat_inj {a b c d : ℝ} (h : a*d-b*c ≠ 0) : Injective (mat a b c d) := by
  intro p q he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [mat] at hx hy
  apply Prod.ext <;> apply mul_left_cancel₀ h
  · linear_combination d*hx-b*hy
  · linear_combination a*hy-c*hx

def linear (a b c d : ℝ) (h : a*d-b*c ≠ 0) : Loop where
  z t := mat a b c d (l.z t)
  V t := mat a b c d (l.V t)
  T := l.T
  pos := l.pos
  repeatZ t := congrArg _ (l.repeatZ t)
  der t := by
    have hx := first_der (l.der t)
    have hy := second_der (l.der t)
    exact ((hx.const_mul a).add (hy.const_mul b)).prodMk ((hx.const_mul c).add (hy.const_mul d))
  cont := by have hv := l.cont; unfold mat;fun_prop
  nonzero t := fun hh => l.nonzero t (mat_inj h (hh.trans (by simp [mat];rfl)))
  simple u t hu ht := (mat_inj h).ne (l.simple u t hu ht)

def coord (c e : ℝ) (h : c^2+e^2 = 1) : Loop :=
  l.linear c e (-e) c (by nlinarith only [h])

def swap : Loop where
  z t := (l.z t).swap
  V t := (l.V t).swap
  T := l.T
  pos := l.pos
  repeatZ t := congrArg _ (l.repeatZ t)
  der t := (second_der (l.der t)).prodMk (first_der (l.der t))
  cont := l.cont.snd.prodMk l.cont.fst
  nonzero t := fun hh => l.nonzero t (congrArg Prod.swap hh)
  simple u t hu ht := fun hh => l.simple u t hu ht (congrArg Prod.swap hh)
end Loop

end
end Quartic77.Upper
