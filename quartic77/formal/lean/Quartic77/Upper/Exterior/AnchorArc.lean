import Quartic77.Upper.Exterior.DividedRad

/-!
# Smooth square-root coordinates at either turn

Writing Q = x+(y−x)s², with x a turning abscissa, removes the
square root in U. The divided radicand is a polynomial in x/Q
times a smooth prefactor. Its value at s=0 is positive by
transversality of the turn.
-/
namespace Lower77.Arc
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set Filter
open ChordForm (delta_pos)
open PK77.Move (gap det)
open Peak77.Whole (k_eq)
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
local notation "m" => Chart.m
variable {t : Bool} {F x y s : ℝ} {g : ℝ → ℝ}
local notation "I" => Icc (0:ℝ) 1

def endpt (t : Bool) (F : ℝ) := if t then a F else b F
def Z (x y s : ℝ) := x+(y-x)*s^2
def S (u : ℝ) := ∑ j ∈ Finset.range 2789, u^j
def R (x y s : ℝ) := (y-x)*(gap x*S (x/Z x y s)/Z x y s-q)/delta
def U (x y s : ℝ) := Real.sqrt (R x y s)
def A (x y s : ℝ) := (y-x)*H₂ (Z x y s)/(delta*(Z x y s)^2*U x y s)
def J (x y : ℝ) := ∫ s in (0:ℝ)..1, A x y s

theorem endpt_pos (h : Good F) (t : Bool) : 0 < endpt t F := by
  cases t
  · exact h.turns.pos.trans h.turns.order
  · exact h.turns.pos

theorem endpt_mem (h : Good F) (t : Bool) : endpt t F ∈ Icc (a F) (b F) := by
  cases t
  · exact ⟨h.turns.order.le,le_rfl⟩
  · exact ⟨le_rfl,h.turns.order.le⟩

theorem endpt_smooth (h : Good F) (t : Bool) : ContDiffAt ℝ 2 (endpt t) F := by
  cases t
  · exact h.axis.second
  · exact h.axis.first

theorem endpt_eq (h : Good F) (t : Bool) : gap (endpt t F) = kAt F (endpt t F) := by
  cases t
  · exact h.turns.hi
  · exact h.turns.lo

theorem Z_zero (x y : ℝ) : Z x y 0 = x := by simp [Z]
theorem Z_one (x y : ℝ) : Z x y 1 = y := by simp [Z]
theorem Z_der (x y s : ℝ) : HasDerivAt (Z x y) (2*(y-x)*s) s := by
  apply ((((hasDerivAt_id' s).pow 2).const_mul (y-x)).const_add x).congr_deriv
  norm_num; ring

theorem Z_mem (h : Good F) (t : Bool) (hy : y ∈ Ioo (a F) (b F)) (hs : s ∈ Ioc 0 1) :
    Z (endpt t F) y s ∈ Ioo (a F) (b F) := by
  have he := endpt_mem h t
  have ha := sq_pos_of_pos hs.1
  have hb : 0 ≤ 1-s^2 := by nlinarith only [hs.1,hs.2]
  unfold Z
  constructor
  · linarith only [mul_le_mul_of_nonneg_right he.1 hb,mul_lt_mul_of_pos_right hy.1 ha]
  · linarith only [mul_le_mul_of_nonneg_right he.2 hb,mul_lt_mul_of_pos_right hy.2 ha]

theorem Z_pos (h : Good F) (t : Bool) (hy : y ∈ Ioo (a F) (b F)) (hs : s ∈ I) :
    0 < Z (endpt t F) y s := by
  rcases hs.1.eq_or_lt with rfl|hs'
  · rw [Z_zero]; exact endpt_pos h t
  · exact h.turns.pos.trans (Z_mem h t hy ⟨hs',hs.2⟩).1

theorem rad_eq (hx : 0 < x) (he : gap x = kAt F x) (hz : 0 < Z x y s) :
    rad true F (Z x y s) = s^2*R x y s := by
  let z := Z x y s
  have hp : 0 < z := hz
  have hj : kAt F z = gap x*(x/z)^2789 := by
    rw [he,k_eq hp,k_eq hx,div_pow]
    field_simp
  have hr : S (x/z)*(x/z-1) = (x/z)^2789-1 := geom_sum_mul _ _
  have hd : (y-x)*s^2=z-x := by unfold z Z; ring
  change (q*(1-z)-1-kAt F z)/delta = s^2*((y-x)*(gap x*S (x/z)/z-q)/delta)
  rw [hj,show (x/z)^2789=1+S (x/z)*(x/z-1) by linarith only [hr]]
  rw [show s^2*((y-x)*(gap x*S (x/z)/z-q)/delta) =
    (z-x)*(gap x*S (x/z)/z-q)/delta by rw [←hd];ring]
  unfold gap
  change _ = (z-x)*((q*(1-x)-1)*S (x/z)/z-q)/delta
  field_simp [hp.ne',delta_pos.ne']
  ring

theorem R_zero (hx : 0 < x) : R x y 0 = (y-x)*det x/(x*delta) := by
  rw [R,Z_zero,div_self hx.ne',S,one_geom_sum,det,Chart.m_eq]
  push_cast
  field_simp [hx.ne',delta_pos.ne']

theorem R_pos (h : Good F) (t : Bool) (hy : y ∈ Ioo (a F) (b F)) (hs : s ∈ I) :
    0 < R (endpt t F) y s := by
  have hp := endpt_pos h t
  rcases hs.1.eq_or_lt with rfl|hs'
  · rw [R_zero hp]
    apply div_pos _ (mul_pos hp delta_pos)
    cases t
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) h.det_hi
    · exact mul_pos (sub_pos.mpr hy.1) h.det_lo
  have hh := Z_pos h t hy hs
  have hr := (h.positive hh).mpr (Z_mem h t hy ⟨hs',hs.2⟩)
  rw [rad_eq hp (endpt_eq h t) hh] at hr
  exact pos_of_mul_pos_right hr (sq_nonneg _)

theorem U_eq (hx : 0 < x) (he : gap x = kAt F x) (hz : 0 < Z x y s) (hs : 0 ≤ s) :
    root true F (Z x y s) = s*U x y s := by
  rw [root,rad_eq hx he hz,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
  rfl

def value (F x y s : ℝ) := H₂ (Z x y s)*(s*U x y s)/((Z x y s)^2*kAt F (Z x y s))
def pull (t : Bool) (g : ℝ → ℝ) (F s : ℝ) :=
  2*(g F-endpt t F)*s*value F (endpt t F) (g F) s

theorem value_eq (h : Good F) (t : Bool) (hz : 0 < Z (endpt t F) y s) (hs : 0 ≤ s) :
    value F (endpt t F) y s = f true F (Z (endpt t F) y s) := by
  rw [f,U_eq (endpt_pos h t) (endpt_eq h t) hz hs]
  rfl

structure Mark (g : ℝ → ℝ) (F : ℝ) : Prop where
  good : Good F
  inside : g F ∈ Ioo (a F) (b F)
  smooth : ContDiffAt ℝ 2 g F

theorem Mark.near (ht : Mark g F) : ∀ᶠ x in 𝓝 F, Mark g x := by
  have h := ht.good
  filter_upwards [h.near,ht.smooth.eventually (by simp),
    h.axis.first.continuousAt.eventually_lt ht.smooth.continuousAt ht.inside.1,
    ht.smooth.continuousAt.eventually_lt h.axis.second.continuousAt ht.inside.2] with x hx hg hl hr
  exact ⟨hx,⟨hl,hr⟩,hg⟩

namespace Mark
variable (ht : Mark g F) (t : Bool)
include ht

theorem z_smooth (s : ℝ) :
    ContDiffAt ℝ 2 (fun w : ℝ×ℝ => Z (endpt t w.1) (g w.1) w.2) (F,s) := by
  have hx := (endpt_smooth ht.good t).comp (F,s) contDiffAt_fst
  exact hx.add (((ht.smooth.comp (F,s) contDiffAt_fst).sub hx).mul (contDiffAt_snd.pow 2))

omit ht in
private theorem S_smooth : ContDiff ℝ 2 S := by unfold S; fun_prop

theorem U_smooth (hs : s ∈ I) :
    ContDiffAt ℝ 2 (fun w : ℝ×ℝ => U (endpt t w.1) (g w.1) w.2) (F,s) := by
  have hx := (endpt_smooth ht.good t).comp (F,s) contDiffAt_fst
  have hy := ht.smooth.comp (F,s) contDiffAt_fst
  have hz := ht.z_smooth t s
  have hp := (Z_pos ht.good t ht.inside hs).ne'
  have hv := S_smooth.contDiffAt.comp (F,s) (hx.div hz hp)
  have hc : ContDiffAt ℝ 2 (fun w : ℝ×ℝ => gap (endpt t w.1)) (F,s) :=
    (contDiffAt_const.mul (contDiffAt_const.sub hx)).sub contDiffAt_const
  exact ((((hy.sub hx).mul (((hc.mul hv).div hz hp).sub contDiffAt_const)).div_const delta).sqrt
    (R_pos ht.good t ht.inside hs).ne')

theorem value_smooth (hs : s ∈ I) :
    ContDiffAt ℝ 2 (fun w : ℝ×ℝ => value w.1 (endpt t w.1) (g w.1) w.2) (F,s) := by
  have hz := ht.z_smooth t s
  have hp := Z_pos ht.good t ht.inside hs
  have hv := (E_smooth true).contDiffAt.comp (F,s) hz
  have hk := (k_smooth (F:=F) hp).comp (F,s) (contDiffAt_fst.prodMk hz)
  exact (hv.mul (contDiffAt_snd.mul (ht.U_smooth t hs))).div ((hz.pow 2).mul hk)
    (mul_ne_zero (pow_ne_zero 2 hp.ne') (Peak77.Nominal.kAt_pos _ _).ne')

theorem A_smooth (hs : s ∈ I) :
    ContDiffAt ℝ 2 (fun w : ℝ×ℝ => A (endpt t w.1) (g w.1) w.2) (F,s) := by
  have hx := (endpt_smooth ht.good t).comp (F,s) contDiffAt_fst
  have hy := ht.smooth.comp (F,s) contDiffAt_fst
  have hz := ht.z_smooth t s
  have hp := Z_pos ht.good t ht.inside hs
  have hu := Real.sqrt_pos.mpr (R_pos ht.good t ht.inside hs)
  exact ((hy.sub hx).mul ((E_smooth true).contDiffAt.comp (F,s) hz)).div
    ((contDiffAt_const.mul (hz.pow 2)).mul (ht.U_smooth t hs))
    (mul_ne_zero (mul_ne_zero delta_pos.ne' (pow_ne_zero 2 hp.ne')) hu.ne')

theorem pull_smooth (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry (pull t g)) (F,s) := by
  have hx := (endpt_smooth ht.good t).comp (F,s) contDiffAt_fst
  have hy := ht.smooth.comp (F,s) contDiffAt_fst
  exact ((contDiffAt_const.mul (hy.sub hx)).mul contDiffAt_snd).mul (ht.value_smooth t hs)

end Mark
end
end Lower77.Arc
