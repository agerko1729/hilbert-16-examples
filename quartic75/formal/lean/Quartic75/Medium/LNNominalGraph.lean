import Quartic75.Medium.LNNominalPath
import Quartic75.Medium.LNEnergyData
import Quartic75.Medium.LNFormBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The lower cap traced by a radial graph -/

noncomputable section
namespace Mid75.Nominal
open Quartic75 Dyadic Dyadic.ChordForm Set
set_option autoImplicit false

local notation "π" => Real.pi
local notation "c" => (Data.c : ℝ)
local notation "e" => (Data.e : ℝ)

variable {h : ℝ}

/-- Properties of the radius and wall stretch needed for substitution. -/
structure Graph (h : ℝ) where
  r : ℝ → ℝ
  g : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  smooth_g : ∀ y, ContDiffAt ℝ 1 g y
  mem : ∀ s, 0 < r s ∧ r s ≤ 19
  closed : r (2*π) = r 0
  cube : ∀ y, g y = (max y 0)^3
  level : ∀ s, B false (r s * Real.sin s) (g (r s * Real.cos s)) +
    g (r s * Real.cos s) - (r s * Real.cos s)^3 = h

namespace Graph
variable (d : Graph h)

def X (s : ℝ) := d.r s * Real.sin s
def Y (s : ℝ) := d.r s * Real.cos s
def t (s : ℝ) := d.g (d.Y s)
def x (s : ℝ) := (point (d.X s) (d.t s)).1
def y (s : ℝ) := (point (d.X s) (d.t s)).2
def u (s : ℝ) := Aux.U (d.x s) (d.y s)
def w (s : ℝ) := Aux.W (d.x s) (d.y s)

theorem X_smooth (s : ℝ) : ContDiffAt ℝ 1 d.X s :=
  (d.smooth s).mul Real.contDiff_sin.contDiffAt
theorem Y_smooth (s : ℝ) : ContDiffAt ℝ 1 d.Y s :=
  (d.smooth s).mul Real.contDiff_cos.contDiffAt
theorem t_smooth (s : ℝ) : ContDiffAt ℝ 1 d.t s :=
  (d.smooth_g (d.Y s)).comp s (d.Y_smooth s)
theorem x_smooth (s : ℝ) : ContDiffAt ℝ 1 d.x s :=
  contDiffAt_const.add (contDiffAt_const.mul (d.X_smooth s))
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 d.y s :=
  contDiffAt_const.sub (contDiffAt_const.mul (d.t_smooth s))
theorem u_smooth (s : ℝ) : ContDiffAt ℝ 1 d.u s :=
  (contDiffAt_const.mul (d.x_smooth s)).sub (contDiffAt_const.mul (d.y_smooth s))
theorem w_smooth (s : ℝ) : ContDiffAt ℝ 1 d.w s :=
  (contDiffAt_const.mul (d.x_smooth s)).add (contDiffAt_const.mul (d.y_smooth s))

theorem on_tile (s : ℝ) : tile (d.X s) (d.t s) := by
  have bound (b : ℝ) (hb : |b| ≤ 1) : |d.r s * b| ≤ 20 := by
    rw [abs_mul,abs_of_pos (d.mem s).1]
    exact (mul_le_mul (d.mem s).2 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨bound _ (Real.abs_sin_le_one s),?_⟩
  have hy : d.Y s ≤ 20 := le_trans (le_abs_self _) (bound _ (Real.abs_cos_le_one s))
  have hz : 0 ≤ max (d.Y s) 0 := le_max_right _ _
  rw [t,d.cube,abs_of_nonneg (pow_nonneg hz _)]
  exact (pow_le_pow_left₀ hz (max_le hy (by norm_num)) 3).trans (by norm_num)

def curve : Curve where
  x := d.x
  u := d.u
  w := d.w
  x_smooth := d.x_smooth
  u_smooth := d.u_smooth
  w_smooth := d.w_smooth
  pos s := by
    refine ⟨Geom.Zpos (d.on_tile s),?_⟩
    have hp := Geom.Lpos (b := false) (d.on_tile s)
    simp only [Geom.L,Geom.sl,ep,Bool.false_eq_true,if_false,zero_mul,add_zero] at hp
    exact hp

theorem closed_z : d.curve.z (2*π) = d.curve.z 0 := by
  change Aux.Q (d.u (2*π)) (d.w (2*π)) = Aux.Q (d.u 0) (d.w 0)
  simp only [u,w,x,y,X,Y,t,d.closed,Real.sin_two_pi,Real.cos_two_pi,
    Real.sin_zero,Real.cos_zero]

theorem cut_eq (s : ℝ) : cut (d.u s) (d.w s) = -a^2*d.t s := by
  have hj : -e*d.u s + c*d.w s = d.y s := by
    unfold u w Aux.U Aux.W
    linear_combination d.y s * Chart.unit_rotation
  rw [cut,hj]
  unfold y point Aux.L
  ring

theorem arc {s : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ Real.cos s) :
    height (d.u s) (d.w s) = Chord.energy Chart.T (a * Real.sqrt h) ∧
      cut (d.u s) (d.w s) ≤ 0 := by
  have hy : 0 ≤ d.Y s := mul_nonneg (d.mem s).1.le hc
  have ht : d.t s = (d.Y s)^3 := by rw [t,d.cube,max_eq_left hy]
  have he := d.level s
  change B false (d.X s) (d.t s) + d.t s - (d.Y s)^3 = h at he
  rw [← ht,add_sub_cancel_right] at he
  change (Chart.T - height (d.u s) (d.w s)) / a^2 = h at he
  constructor
  · rw [Chord.energy,mul_pow,Real.sq_sqrt hh]
    linarith only [(div_eq_iff (pow_ne_zero 2 a_pos.ne')).mp he]
  · rw [d.cut_eq,ht]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a)) (pow_nonneg hy 3)

private theorem valid_scale (hh : h ∈ Ioo 0 40) :
    0 < a * Real.sqrt h ∧ a * Real.sqrt h ≤ 3/1000 := by
  have hs : Real.sqrt h ≤ 7 := by nlinarith only [Real.sq_sqrt hh.1.le,hh.2]
  refine ⟨mul_pos a_pos (Real.sqrt_pos.mpr hh.1),?_⟩
  exact (mul_le_mul a_bounds.2.le hs (Real.sqrt_nonneg _) (by positivity)).trans (by norm_num)

/-- At scale 1/3000 the full tile extends across x = 0. On the wall,
    the height inequality confines x between the two central contacts. -/
theorem wall {s : ℝ} (hh : h ∈ Ioo 0 40) (hc : Real.cos s ≤ 0) :
    d.u s = wallU (d.x s) ∧ d.w s = wallW (d.x s) ∧ d.x s ∈ Ioo 0 (1/100) := by
  have hy : d.Y s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (d.mem s).1.le hc
  have ht : d.t s = 0 := by rw [t,d.cube,max_eq_right hy]; norm_num
  have he : d.y s = -(Data.d:ℝ) := by simp only [y,point,ht,mul_zero,sub_zero]
  have hu : d.u s = wallU (d.x s) := by rw [u,he]; rfl
  have hw : d.w s = wallW (d.x s) := by rw [w,he]; rfl
  refine ⟨hu,hw,?_⟩
  have hp : 0 < Aux.Q (d.u s) (d.w s) ∧ 0 < Aux.K (d.u s) (d.w s) := d.curve.pos s
  rw [hu,hw] at hp
  have hf := d.level s
  change (Chart.T - height (d.u s) (d.w s)) / a^2 + d.t s - (d.Y s)^3 = h at hf
  rw [hu,hw,ht,add_zero] at hf
  change (Chart.T - Contact.height (d.x s)) / a^2 - (d.Y s)^3 = h at hf
  have hneg : (d.Y s)^3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy
  have H : (Chart.T - Contact.height (d.x s)) / a^2 ≤ h := by linarith only [hf,hneg]
  have ha : Chord.energy Chart.T (a * Real.sqrt h) ≤ Contact.height (d.x s) := by
    rw [Chord.energy,mul_pow,Real.sq_sqrt hh.1.le]
    linarith only [(div_le_iff₀ (pow_pos a_pos _)).mp H]
  obtain ⟨_,_,hz⟩ := contacts_exist (valid_scale hh).1 (valid_scale hh).2
  obtain ⟨hl,hr⟩ := hz.inside hp ha
  exact ⟨hz.a_pos.trans_le hl,hr.trans_lt hz.b_lt⟩

private theorem right_cos : Real.cos (π/2) = 0 := Real.cos_pi_div_two
private theorem left_cos : Real.cos (π + π/2) = 0 := by
  rw [Real.cos_add,Real.sin_pi,right_cos]
  ring
private theorem left_sin : Real.sin (π + π/2) = -1 := by
  rw [Real.sin_add,Real.sin_pi,Real.cos_pi,Real.sin_pi_div_two]
  ring

theorem contacts (hh : h ∈ Ioo 0 40) :
    Contacts (a * Real.sqrt h) (d.x (π + π/2)) (d.x (π/2)) := by
  have at_wall (s : ℝ) (hc : Real.cos s = 0) :
      Contact.height (d.x s) = Chord.energy Chart.T (a * Real.sqrt h) := by
    have hf := (d.arc hh.1.le hc.ge).1
    rw [(d.wall hh hc.le).1,(d.wall hh hc.le).2.1] at hf
    exact hf
  refine ⟨(d.wall hh left_cos.le).2.2.1,?_,?_,(d.wall hh right_cos.le).2.2.2,at_wall _ left_cos,at_wall _ right_cos⟩
  · change xi+a*(d.r _ * Real.sin (π + π/2)) < xi
    rw [left_sin]
    linarith only [mul_pos a_pos (d.mem (π + π/2)).1]
  · change xi < xi+a*(d.r _ * Real.sin (π/2))
    rw [Real.sin_pi_div_two]
    linarith only [mul_pos a_pos (d.mem (π/2)).1]

theorem period (hh : h ∈ Ioo 0 40) :
    (∫ s in 0..2*π, -d.curve.pull s) = chord (a * Real.sqrt h) := by
  obtain ⟨hv,hv'⟩ := valid_scale hh
  refine d.curve.integral (i:=π/2) (j:=π+π/2) (by positivity)
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    hv hv' (d.contacts hh) d.closed_z ?_ ?_ ?_
  · intro s ht
    exact d.arc hh.1.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith only [Real.pi_pos,ht.1]) ht.2)
  · intro s ht
    obtain ⟨hu,hw,hx⟩ := d.wall hh (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 ht.2)
    exact ⟨hu,hw,Ioo_subset_Icc_self hx⟩
  · intro s ht
    apply d.arc hh.1.le
    rw [← Real.cos_sub_two_pi s]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [ht.1])
      (by linarith only [ht.2,Real.pi_pos])

theorem pull_eq (s : ℝ) : d.curve.pull s =
    P false (d.X s) (d.t s) * (deriv d.r s * Real.sin s + d.r s * Real.cos s) +
    V false (d.X s) (d.t s) * deriv d.g (d.Y s) *
      (deriv d.r s * Real.cos s - d.r s * Real.sin s) := by
  let i := deriv d.r s * Real.sin s + d.r s * Real.cos s
  let j := deriv d.g (d.Y s) * (deriv d.r s * Real.cos s - d.r s * Real.sin s)
  have hr := (d.smooth s).differentiableAt_one.hasDerivAt
  have hX : HasDerivAt d.X i s := hr.mul (Real.hasDerivAt_sin s)
  have hY : HasDerivAt d.Y (deriv d.r s * Real.cos s - d.r s * Real.sin s) s :=
    (hr.mul (Real.hasDerivAt_cos s)).congr_deriv (by ring)
  have ht : HasDerivAt d.t j s :=
    (d.smooth_g (d.Y s)).differentiableAt_one.hasDerivAt.comp s hY
  have hx : HasDerivAt d.x (a*i) s := (hX.const_mul a).const_add xi
  have hy : HasDerivAt d.y (-(a^2*j)) s := (ht.const_mul (a^2)).const_sub (-(Data.d:ℝ))
  have hu : HasDerivAt d.u (i*Aux.U a 0 + j*Aux.U 0 (-a^2)) s := by
    apply ((hx.const_mul c).sub (hy.const_mul e)).congr_deriv
    unfold Aux.U
    ring
  have hw : HasDerivAt d.w (i*Aux.W a 0 + j*Aux.W 0 (-a^2)) s := by
    apply ((hx.const_mul e).add (hy.const_mul c)).congr_deriv
    unfold Aux.W
    ring
  change psi (d.x s) (d.u s) (d.w s) (deriv d.u s) (deriv d.w s) = _
  rw [hu.deriv,hw.deriv,psi_linear]
  change i * P false (d.X s) (d.t s) + j * V false (d.X s) (d.t s) = _
  dsimp only [i,j]
  ring

#print axioms period
#print axioms pull_eq
end Graph
end Mid75.Nominal

