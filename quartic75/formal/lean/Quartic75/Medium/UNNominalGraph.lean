import Quartic75.Medium.UNData
import Quartic75.Medium.UNNominalAngles
import Quartic75.Medium.LNFormBase
import Quartic75.Medium.LNStretchBase
import Quartic75.Medium.LNNominalPath

/-! # The nominal upper contour as a radial graph -/

noncomputable section
namespace Mid75.Upper.Nominal
open Quartic75 Dyadic Dyadic.ChordForm Set
open Mid75.Nominal (Curve)
set_option autoImplicit false
local notation "π" => Real.pi
local notation "c" => (Data.c : ℝ)
local notation "e" => (Data.e : ℝ)

def t (r : ℝ → ℝ) (s : ℝ) := stretch false (Y r s)
def x (r : ℝ → ℝ) (s : ℝ) := (point (X r s) (t r s)).1
def y (r : ℝ → ℝ) (s : ℝ) := (point (X r s) (t r s)).2
def u (r : ℝ → ℝ) (s : ℝ) := Aux.U (x r s) (y r s)
def w (r : ℝ → ℝ) (s : ℝ) := Aux.W (x r s) (y r s)

structure Graph (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  closed : r (2*π) = r 0
  mid : Y r π < 0
  pos : ∀ s, 0 < Aux.Q (u r s) (w r s) ∧ 0 < Aux.K (u r s) (w r s)
  level : ∀ s, (Chart.T - height (u r s) (w r s)) / a^2 + t r s - (Y r s)^3 = h

namespace Graph
variable {h : ℝ} (d : Graph h)

private theorem smooth_g (z : ℝ) : ContDiffAt ℝ 1 (stretch false) z :=
  ((stretch_smooth false).of_le (by norm_num)).contDiffAt

theorem X_smooth (s : ℝ) : ContDiffAt ℝ 1 (X d.r) s :=
  (d.smooth s).mul Real.contDiff_sin.contDiffAt
theorem Y_smooth (s : ℝ) : ContDiffAt ℝ 1 (Y d.r) s :=
  contDiffAt_const.add ((d.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem t_smooth (s : ℝ) : ContDiffAt ℝ 1 (t d.r) s :=
  (smooth_g (Y d.r s)).comp s (d.Y_smooth s)
theorem x_smooth (s : ℝ) : ContDiffAt ℝ 1 (x d.r) s :=
  contDiffAt_const.add (d.X_smooth s)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 (y d.r) s :=
  contDiffAt_const.add (d.t_smooth s)

def curve : Curve where
  x := x d.r
  u := u d.r
  w := w d.r
  x_smooth := d.x_smooth
  u_smooth s :=
    (contDiffAt_const.mul (d.x_smooth s)).sub (contDiffAt_const.mul (d.y_smooth s))
  w_smooth s :=
    (contDiffAt_const.mul (d.x_smooth s)).add (contDiffAt_const.mul (d.y_smooth s))
  pos := d.pos

theorem ends : d.curve.u (2*π) = d.curve.u 0 ∧ d.curve.w (2*π) = d.curve.w 0 := by
  simp only [curve,u,w,x,y,X,Y,t,d.closed,Real.sin_two_pi,Real.cos_two_pi,
    Real.sin_zero,Real.cos_zero,and_self]

theorem arc {s : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ Y d.r s) :
    height (u d.r s) (w d.r s) = Chord.energy Chart.T (a * Real.sqrt h) := by
  have ht : t d.r s = (Y d.r s)^3 := by rw [t,stretch_nominal,max_eq_left hy]
  have he := d.level s
  rw [← ht,add_sub_cancel_right] at he
  rw [Chord.energy,mul_pow,Real.sq_sqrt hh]
  linarith only [(div_eq_iff (pow_ne_zero 2 a_pos.ne')).mp he]

theorem wall {s : ℝ} (hh : 0 ≤ h) (hy : Y d.r s ≤ 0) :
    u d.r s = wallU (x d.r s) ∧ w d.r s = wallW (x d.r s) ∧
      Chord.energy Chart.T (a * Real.sqrt h) ≤ Contact.height (x d.r s) := by
  have ht : t d.r s = 0 := by rw [t,stretch_nominal,max_eq_right hy]; norm_num
  have he : y d.r s = -(Data.d:ℝ) := by simp only [y,point,ht,add_zero]
  have hu : u d.r s = wallU (x d.r s) := by rw [u,he]; rfl
  have hw : w d.r s = wallW (x d.r s) := by rw [w,he]; rfl
  refine ⟨hu,hw,?_⟩
  have hf := d.level s
  rw [hu,hw,ht,add_zero] at hf
  change (Chart.T - Contact.height (x d.r s)) / a^2 - (Y d.r s)^3 = h at hf
  have hneg : (Y d.r s)^3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy
  have H : (Chart.T - Contact.height (x d.r s)) / a^2 ≤ h := by linarith only [hf,hneg]
  rw [Chord.energy,mul_pow,Real.sq_sqrt hh]
  linarith only [(div_le_iff₀ (pow_pos a_pos _)).mp H]

theorem partition (hh : 0 ≤ h) {l z : ℝ} (hz : Contacts (a * Real.sqrt h) l z) :
    ∃ i j : ℝ, 0 ≤ i ∧ i ≤ j ∧ j ≤ 2*π ∧
      Contacts (a * Real.sqrt h) (d.curve.x j) (d.curve.x i) ∧
      (∀ s ∈ Icc 0 i, height (d.curve.u s) (d.curve.w s) = Chord.energy Chart.T (a*Real.sqrt h)) ∧
      (∀ s ∈ Icc i j, d.curve.u s = wallU (d.curve.x s) ∧ d.curve.w s = wallW (d.curve.x s) ∧
        d.curve.x s ∈ Icc 0 (1/100)) ∧
      ∀ s ∈ Icc j (2*π), height (d.curve.u s) (d.curve.w s) = Chord.energy Chart.T (a*Real.sqrt h) := by
  have hp {s} (hy : Y d.r s ≤ 0) : 0 < Contact.Q (x d.r s) ∧ 0 < Contact.K (x d.r s) := by
    have ha := d.pos s
    rw [(d.wall hh hy).1,(d.wall hh hy).2.1] at ha
    exact ha
  have he (s) (hy : Y d.r s = 0) : xi+X d.r s = l ∨ xi+X d.r s = z := by
    apply (hz.roots (hp hy.le)).mp
    have ha := d.arc hh hy.ge
    rw [(d.wall hh hy.le).1,(d.wall hh hy.le).2.1] at ha
    exact ha
  have hc : Continuous d.r := continuous_iff_continuousAt.mpr (fun s => (d.smooth s).continuousAt)
  obtain ⟨i,j,hi,hij,hj,ei,ej,h₁,h₂,h₃⟩ := angles hz.a_lt hz.b_gt hc d.positive d.mid he
  refine ⟨i,j,hi.le,hij.le,hj.le,?_,fun s hs => d.arc hh (h₁ s hs),?_,fun s hs => d.arc hh (h₃ s hs)⟩
  · change Contacts _ (xi+X d.r j) (xi+X d.r i)
    rw [ei,ej]
    exact hz
  · intro s hs
    obtain ⟨hu,hw,hf⟩ := d.wall hh (h₂ s hs)
    exact ⟨hu,hw,hz.range (hz.inside (hp (h₂ s hs)) hf)⟩

theorem pull_eq (s : ℝ) : d.curve.pull s =
    P false (X d.r s) (t d.r s) * (deriv d.r s * Real.sin s + d.r s * Real.cos s) +
    V false (X d.r s) (t d.r s) * deriv (stretch false) (Y d.r s) *
      (deriv d.r s * Real.cos s - d.r s * Real.sin s) := by
  let i := deriv d.r s * Real.sin s + d.r s * Real.cos s
  let j := deriv (stretch false) (Y d.r s) * (deriv d.r s * Real.cos s - d.r s * Real.sin s)
  have hr := (d.smooth s).differentiableAt_one.hasDerivAt
  have hX : HasDerivAt (X d.r) i s := hr.mul (Real.hasDerivAt_sin s)
  have hY : HasDerivAt (Y d.r) (deriv d.r s * Real.cos s - d.r s * Real.sin s) s :=
    ((hr.mul (Real.hasDerivAt_cos s)).const_add (63/100)).congr_deriv (by ring)
  have ht : HasDerivAt (t d.r) j s :=
    (smooth_g (Y d.r s)).differentiableAt_one.hasDerivAt.comp s hY
  have hx : HasDerivAt (x d.r) i s := hX.const_add xi
  have hy : HasDerivAt (y d.r) j s := ht.const_add (-(Data.d:ℝ))
  have hu : HasDerivAt (u d.r) (i*Aux.U 1 0 + j*Aux.U 0 1) s := by
    apply ((hx.const_mul c).sub (hy.const_mul e)).congr_deriv
    unfold Aux.U
    ring
  have hw : HasDerivAt (w d.r) (i*Aux.W 1 0 + j*Aux.W 0 1) s := by
    apply ((hx.const_mul e).add (hy.const_mul c)).congr_deriv
    unfold Aux.W
    ring
  change psi (x d.r s) (u d.r s) (w d.r s) (deriv (u d.r) s) (deriv (w d.r) s) = _
  rw [hu.deriv,hw.deriv,psi_linear]
  change i * P false (X d.r s) (t d.r s) + j * V false (X d.r s) (t d.r s) = _
  dsimp only [i,j]
  ring

#print axioms partition
#print axioms pull_eq
end Graph
end Mid75.Upper.Nominal

