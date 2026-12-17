import Quartic75.Center.CCNominalAngles
import Quartic75.Center.CCNominalPath
import Quartic75.Center.CCStretch
import Quartic75.Flow.LMFormBase

/-! # Nominal central contours as radial graphs on both sides of the cut -/

noncomputable section
namespace Center75.Nominal
open Quartic75 Dyadic Set
open Dyadic.ChordForm (wallU wallW height psi)
open Cap75.Nominal (Curve)
set_option autoImplicit false
local notation "π" => Real.pi
local notation "c" => (Data.c : ℝ)
local notation "e" => (Data.e : ℝ)

def t (k : Bool) (r : ℝ → ℝ) (s : ℝ) := stretch false (Y k r s)
def x (k : Bool) (r : ℝ → ℝ) (s : ℝ) := (point k (X r s) (t k r s)).1
def y (k : Bool) (r : ℝ → ℝ) (s : ℝ) := (point k (X r s) (t k r s)).2
def u (k : Bool) (r : ℝ → ℝ) (s : ℝ) := Aux.U (x k r s) (y k r s)
def w (k : Bool) (r : ℝ → ℝ) (s : ℝ) := Aux.W (x k r s) (y k r s)

structure Graph (k : Bool) (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  closed : r (2*π) = r 0
  mid : Y k r π < 0
  pos : ∀ s, 0 < Aux.Q (u k r s) (w k r s) ∧ 0 < Aux.K (u k r s) (w k r s)
  level : ∀ s, (Chart.T - height (u k r s) (w k r s)) + t k r s - (Y k r s)^3 = h

namespace Graph
variable {k : Bool} {h : ℝ} (d : Graph k h)

private theorem smooth_g (z : ℝ) : ContDiffAt ℝ 1 (stretch false) z :=
  ((stretch_smooth false).of_le (by norm_num)).contDiffAt

theorem X_smooth (s : ℝ) : ContDiffAt ℝ 1 (X d.r) s :=
  (d.smooth s).mul Real.contDiff_sin.contDiffAt
theorem Y_smooth (s : ℝ) : ContDiffAt ℝ 1 (Y k d.r) s :=
  contDiffAt_const.add ((d.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem t_smooth (s : ℝ) : ContDiffAt ℝ 1 (t k d.r) s :=
  (smooth_g (Y k d.r s)).comp s (d.Y_smooth s)
theorem x_smooth (s : ℝ) : ContDiffAt ℝ 1 (x k d.r) s :=
  contDiffAt_const.add (d.X_smooth s)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 (y k d.r) s :=
  contDiffAt_const.add (contDiffAt_const.mul (d.t_smooth s))

def curve : Curve where
  x := x k d.r
  u := u k d.r
  w := w k d.r
  x_smooth := d.x_smooth
  u_smooth s :=
    (contDiffAt_const.mul (d.x_smooth s)).sub (contDiffAt_const.mul (d.y_smooth s))
  w_smooth s :=
    (contDiffAt_const.mul (d.x_smooth s)).add (contDiffAt_const.mul (d.y_smooth s))
  pos := d.pos

theorem ends : d.curve.u (2*π) = d.curve.u 0 ∧ d.curve.w (2*π) = d.curve.w 0 := by
  simp only [curve,u,w,x,y,X,Y,t,d.closed,Real.sin_two_pi,Real.cos_two_pi,
    Real.sin_zero,Real.cos_zero,and_self]

theorem arc {s : ℝ} (hy : 0 ≤ Y k d.r s) :
    height (u k d.r s) (w k d.r s) = Chart.T - h := by
  have ht : t k d.r s = (Y k d.r s)^3 := by rw [t,stretch_nominal,max_eq_left hy]
  linarith only [d.level s,ht]

theorem wall {s : ℝ} (hy : Y k d.r s ≤ 0) :
    u k d.r s = wallU (x k d.r s) ∧ w k d.r s = wallW (x k d.r s) := by
  have ht : t k d.r s = 0 := by rw [t,stretch_nominal,max_eq_right hy]; norm_num
  have he : y k d.r s = -(Data.d:ℝ) := by simp only [y,point,ht,mul_zero,add_zero]
  exact ⟨by rw [u,he]; rfl,by rw [w,he]; rfl⟩

theorem contact {s : ℝ} (hy : Y k d.r s = 0) :
    (0 < Contact.Q (xi+X d.r s) ∧ 0 < Contact.K (xi+X d.r s)) ∧
    Contact.height (xi+X d.r s) = Chart.T-h := by
  have ha := d.pos s
  have hb := d.arc hy.ge
  obtain ⟨hu,hw⟩ := d.wall hy.le
  rw [hu,hw] at ha hb
  exact ⟨ha,hb⟩

theorem r_cont : Continuous d.r := continuous_iff_continuousAt.mpr (fun s => (d.smooth s).continuousAt)

include d in
theorem contacts : ∃ a b, Contacts h a b :=
  angle_contacts d.r_cont d.positive d.mid (fun _ hy => d.contact hy)

theorem period : (∫ s in 0..2*π, -d.curve.pull s) = test h := by
  obtain ⟨l,z,hz⟩ := d.contacts
  have he (s) (hy : Y k d.r s = 0) : xi+X d.r s = l ∨ xi+X d.r s = z :=
    (hz.roots (d.contact hy).1).mp (d.contact hy).2
  obtain ⟨i,j,hi,hij,hj,ei,ej,h₁,h₂,h₃⟩ := angles hz.a_lt hz.b_gt d.r_cont d.positive d.mid he
  have contact : Contacts h (d.curve.x j) (d.curve.x i) := by
    change Contacts h (xi+X d.r j) (xi+X d.r i)
    rw [ei,ej]
    exact hz
  exact curve_integral d.curve hi.le hij.le hj.le contact d.ends.1 d.ends.2
    (fun s hs => d.arc (h₁ s hs)) (fun s hs => d.wall (h₂ s hs))
    (fun s hs => d.arc (h₃ s hs))

theorem pull_eq (s : ℝ) : d.curve.pull s =
    P k false (X d.r s) (t k d.r s) * (deriv d.r s * Real.sin s + d.r s * Real.cos s) +
    V k false (X d.r s) (t k d.r s) * deriv (stretch false) (Y k d.r s) *
      (deriv d.r s * Real.cos s - d.r s * Real.sin s) := by
  let i := deriv d.r s * Real.sin s + d.r s * Real.cos s
  let j := deriv (stretch false) (Y k d.r s) * (deriv d.r s * Real.cos s - d.r s * Real.sin s)
  have hr := (d.smooth s).differentiableAt_one.hasDerivAt
  have hX : HasDerivAt (X d.r) i s := hr.mul (Real.hasDerivAt_sin s)
  have hY : HasDerivAt (Y k d.r) (deriv d.r s * Real.cos s - d.r s * Real.sin s) s :=
    ((hr.mul (Real.hasDerivAt_cos s)).const_add (offset k)).congr_deriv (by ring)
  have ht : HasDerivAt (t k d.r) j s :=
    (smooth_g (Y k d.r s)).differentiableAt_one.hasDerivAt.comp s hY
  have hx : HasDerivAt (x k d.r) i s := hX.const_add xi
  have hy : HasDerivAt (y k d.r) (sgn k * j) s := (ht.const_mul (sgn k)).const_add (-(Data.d:ℝ))
  have hu : HasDerivAt (u k d.r) (i*Aux.U 1 0 + j*Aux.U 0 (sgn k)) s := by
    apply ((hx.const_mul c).sub (hy.const_mul e)).congr_deriv
    unfold Aux.U
    ring
  have hw : HasDerivAt (w k d.r) (i*Aux.W 1 0 + j*Aux.W 0 (sgn k)) s := by
    apply ((hx.const_mul e).add (hy.const_mul c)).congr_deriv
    unfold Aux.W
    ring
  change psi (x k d.r s) (u k d.r s) (w k d.r s) (deriv (u k d.r) s) (deriv (w k d.r) s) = _
  rw [hu.deriv,hw.deriv,Cap75.psi_linear]
  change i * P k false (X d.r s) (t k d.r s) + j * V k false (X d.r s) (t k d.r s) = _
  dsimp only [i,j]
  ring

#print axioms period
#print axioms pull_eq
end Graph
end Center75.Nominal


