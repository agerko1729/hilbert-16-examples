import Quartic77.Full.FOLevel

/-! # Converting integer tables to polynomials in the arc and height variables -/
namespace Full77.Table
set_option autoImplicit false

structure Box where
  lo : ℤ
  hi : ℤ
  L : Level.Rows
  A : Level.Rows
  F : Level.Rows

structure Label where
  b : Level.Rows
  V : Level.Rows
  ρ : Level.Rows
  β : Level.Rows

noncomputable section
def Box.real (T : Box) : CertReal.Box :=
  ⟨(T.lo:ℝ)/128,(T.hi:ℝ)/128,Level.val T.L,Level.val T.A,Level.val T.F⟩
def Label.real (T : Label) : CertReal.Label :=
  ⟨Level.val T.b 0,Level.val T.V 0,Level.val T.ρ 0,Level.val T.β 0⟩
end
end Full77.Table
