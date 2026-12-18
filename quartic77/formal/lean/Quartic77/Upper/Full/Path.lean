import Quartic77.Upper.Full.Degree
import Quartic77.Upper.Full.Centring

/-! A one-variable polynomial for the desingularized numerator. -/
namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def nModel (j w : ℝ) :=
  numerator coeff (mid.t j) mid.i (lift j w) (d1 mid.lam j w) (mid.A j w) (d1 mid.A j w)
    (shifted.b w) w (shifted.V w) (shifted.ρ w) (shifted.β w) (d1 mid.F j w)

def dModel (j w : ℝ) := coeff.D (mid.t j) (lift j w)
def yModel (j w : ℝ) := normal coeff (mid.t j) mid.i (lift j w)
def onPath (a b : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) := f (a*x) (b*x^2)

theorem path_origin (a b : ℝ) (f : ℝ → ℝ → ℝ) : onPath a b f 0 = f 0 0 := by
  simp [onPath]

theorem dModel_zero : dModel 0 0 = 0 := by rw [dModel,mid_t,mul_zero,lift_origin,contact_D]
theorem yModel_zero : yModel 0 0 = 0 := by rw [yModel,mid_t,mul_zero,lift_origin,contact_N]

namespace Path
variable (a b : ℝ)

private theorem line : Poly 1 (fun x => mid.t (a*x)) := by
  simp only [mid_t,←mul_assoc]
  exact Poly.linear _

private theorem arc : Poly 4000 (onPath a b lift) := by
  have h : Poly.order Tab3.box.L ≤ 4000 := by decide +kernel
  exact (Poly.val _ a b h).add (Poly.const (1-mid.lam 0 0))

private theorem amp : Poly 4000 (onPath a b mid.A) := by
  have h : Poly.order Tab3.box.A ≤ 4000 := by decide +kernel
  exact Poly.val _ a b h

private theorem dot (r : Level.Rows) (h : Poly.order (Level.dx r) ≤ 4000) :
    Poly 4000 (onPath a b (d1 (Level.val r))) := by
  rw [Level.d1_val]
  exact Poly.val _ a b h

private theorem lab (r : Level.Rows) (h : Poly.order r ≤ 100) :
    Poly 100 (fun x => Level.val r 0 (b*x^2)) := by
  have h := Poly.val r 0 b h
  simpa only [zero_mul] using h

private lemma cadd (x y : Degree) : (x+y).cost=max x.cost y.cost := rfl
private lemma csub (x y : Degree) : (x-y).cost=max x.cost y.cost := rfl
private lemma cmul (x y : Degree) : (x*y).cost=x.cost+y.cost := rfl
private lemma ofcost {f : ℝ→ℝ} {n : ℕ} (h : Poly n f) : (Degree.of h).cost=n := rfl
private lemma c0 : (0:Degree).cost=0 := rfl
private lemma c1 : (1:Degree).cost=0 := rfl
private lemma c2 : (2:Degree).cost=0 := rfl

set_option linter.unusedSimpArgs false
theorem D : Poly 100000 (onPath a b dModel) := by
  let f := Degree.fields.D (Degree.of (line a)) (Degree.of (arc a b))
  exact f.result (by
    simp only [f,
      normal,Coeff.sq,Coeff.D,Coeff.den,Coeff.J,Coeff.L,Coeff.Jd,Coeff.Ld,Coeff.K,Coeff.Q,
      Coeff.B1,Coeff.B2,Coeff.B1d,Coeff.B2d,Coeff.Y,Coeff.U,Coeff.W,Coeff.Yd,Coeff.Ud,Coeff.Wd,
      Coeff.turn,cadd,csub,cmul,ofcost,c0,c1,c2,Degree.fields,Degree.const]
    decide +kernel)

theorem Y : Poly 100000 (onPath a b yModel) := by
  let f := normal Degree.fields (Degree.of (line a)) (Degree.const mid.i) (Degree.of (arc a b))
  exact f.result (by
    simp only [f,
      normal,Coeff.sq,Coeff.D,Coeff.den,Coeff.J,Coeff.L,Coeff.Jd,Coeff.Ld,Coeff.K,Coeff.Q,
      Coeff.B1,Coeff.B2,Coeff.B1d,Coeff.B2d,Coeff.Y,Coeff.U,Coeff.W,Coeff.Yd,Coeff.Ud,Coeff.Wd,
      Coeff.turn,cadd,csub,cmul,ofcost,c0,c1,c2,Degree.fields,Degree.const]
    decide +kernel)

theorem N : Poly 100000 (onPath a b nModel) := by
  let t := Degree.of (line a)
  let i := Degree.const mid.i
  let v := Degree.of (arc a b)
  let vd := Degree.of (dot a b Tab3.box.L (by decide +kernel))
  let A := Degree.of (amp a b)
  let Ad := Degree.of (dot a b Tab3.box.A (by decide +kernel))
  let Fd := Degree.of (dot a b Tab3.box.F (by decide +kernel))
  let h := Degree.of (lab b Tab.label.b (by decide +kernel))
  let w := Degree.of (Poly.quadratic b)
  let V := Degree.of (lab b Tab.label.V (by decide +kernel))
  let ρ := Degree.of (lab b Tab.label.ρ (by decide +kernel))
  let β := Degree.of (lab b Tab.label.β (by decide +kernel))-Degree.const (Tab.label.real.β 0)
  let f := numerator Degree.fields t i v vd A Ad h w V ρ β Fd
  exact f.result (by
    simp only [f,t,i,v,vd,A,Ad,Fd,h,w,V,ρ,β,
      numerator,folded,normal,Coeff.sq,Coeff.B1,Coeff.B2,Coeff.B1d,Coeff.B2d,Coeff.J,Coeff.L,Coeff.Jd,
      Coeff.Ld,Coeff.Q,Coeff.K,Coeff.den,Coeff.U,Coeff.W,Coeff.X,Coeff.Y,
      Coeff.Ud,Coeff.Wd,Coeff.Yd,Coeff.shift,Coeff.os,Coeff.ou,Coeff.ow,
      Coeff.n0,Coeff.omega,Coeff.todd,Coeff.D,Coeff.D1,Coeff.D2,Coeff.turn,
      Coeff.pole,Coeff.common,
      cadd,csub,cmul,ofcost,c0,c1,c2,Degree.fields,Degree.const]
    decide +kernel)

end Path
end
end Full77.Upper
