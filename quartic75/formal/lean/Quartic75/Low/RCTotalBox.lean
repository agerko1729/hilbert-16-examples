import Quartic75.Low.RCTotalBase
import Quartic75.Low.RCGeo
import Quartic75.Low.RCInput
import Quartic75.Low.RCFinalBox

/-! # Reconstruction at one endpoint of the ellipse -/
namespace EllipseRef
open Quartic75
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Total

def coeff (n : ℤ) : Box := Box.around n 1
def m : Box := coeff Input.m
def T (x : Box) : Box :=
  polyBox (coeff Input.t0) (coeff Input.t1) (coeff Input.t3) (coeff Input.t5) x

theorem mWithin : Within m Chart.m := Within.fit Input.m Input.m_fit

private theorem m_pos : 0 < m.lo := by decide +kernel
private theorem denominator_pos : 0 < (Box.num 2*m + Box.num 1).lo := by decide +kernel

theorem TWithin {x : Box} {X : ℝ} (hx : Within x X) : Within (T x) (Aux.T X) :=
  polyWithin (Within.fit Input.t0 Input.t0_fit) (Within.fit Input.t1 Input.t1_fit)
    (Within.fit Input.t3 Input.t3_fit) (Within.fit Input.t5 Input.t5_fit) hx

def endpoint (i : Bool) (u w finish : Box) : Box :=
  let h := moment2Box m (Box.num 1) (rBox i) u finish
  let k := moment2Box m cBox (rBox i) w finish
  uCoordBox i * (coeff Input.a3*u + bigABox*(coeff Input.a4 + coeff Input.a5*bigABox)*h) -
    wCoordBox i * (coeff Input.a0*w + bigABox*(coeff Input.a1 + coeff Input.a2*littleLBox)*k) +
    finish*T (xBox i) / m

theorem endpointWithin (i : Bool) {u w finish : Box}
    (hu : Within u (moment 1 (rho i)))
    (hw : Within w (moment (L/A) (rho i)))
    (hf : Within finish ((rho i)^(Chart.m-1:ℝ))) :
    Within (endpoint i u w finish) (ep i) := by
  have h := moment2Within mWithin Within.one (rWithin i) hu hf denominator_pos
  have k := moment2Within mWithin cWithin (rWithin i) hw hf denominator_pos
  have a0 := Within.fit Input.a0 Input.a0_fit
  have a1 := Within.fit Input.a1 Input.a1_fit
  have a2 := Within.fit Input.a2 Input.a2_fit
  have a3 := Within.fit Input.a3 Input.a3_fit
  have a4 := Within.fit Input.a4 Input.a4_fit
  have a5 := Within.fit Input.a5 Input.a5_fit
  have U := (uCoordWithin i).mul ((a3.mul hu).add ((bigAWithin.mul
    (a4.add (a5.mul bigAWithin))).mul h))
  have W := (wCoordWithin i).mul ((a0.mul hw).add ((bigAWithin.mul
    (a1.add (a2.mul littleLWithin))).mul k))
  exact (U.sub W).add ((hf.mul (TWithin (xWithin i))).div mWithin m_pos)

def difference (u w finish : Bool → Box) : Box :=
  endpoint true (u true) (w true) (finish true) -
    endpoint false (u false) (w false) (finish false)

theorem differenceWithin {u w finish : Bool → Box}
    (h : ∀ i : Bool, Within (u i) (moment 1 (rho i)) ∧
      Within (w i) (moment (L/A) (rho i)) ∧
      Within (finish i) ((rho i)^(Chart.m-1:ℝ))) :
    Within (difference u w finish) reference := by
  have hi (i : Bool) := endpointWithin i (h i).1 (h i).2.1 (h i).2.2
  exact (hi true).sub (hi false)

end Total

def referenceBox : Box := Total.difference uBox wBox endBox

theorem referenceChecked : referenceOK referenceBox := by decide +kernel

#print axioms referenceChecked
#print axioms Total.differenceWithin

end EllipseRef
