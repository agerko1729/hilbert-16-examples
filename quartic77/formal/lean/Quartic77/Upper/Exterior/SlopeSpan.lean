import Quartic77.Upper.Exterior.SlopeArea

/-! # Affine subpanels of the wall and middle arcs -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff Set MeasureTheory
set_option autoImplicit false
variable {F u v x y z r : ℝ} {g : Grid} {s : Shape}

structure Span where
  l : ℤ
  r : ℤ

namespace Span
variable {w : Span}

noncomputable def time := real 24
noncomputable def dist (w : Span) := (time w.r-time w.l)/2
noncomputable def atV (w : Span) (v : ℝ) := time w.l+w.dist*(1+v)
def cd (w : Span) (g : Grid) := (atom g 24 w.r-atom g 24 w.l).half
def cv (w : Span) (g : Grid) := atom g 24 w.l+w.cd g*(cOne g+varV g)
def Check (w : Span) := 0 ≤ w.l ∧ w.l < w.r ∧ w.r ≤ 2^24
  deriving Decidable

theorem d_fit (w : Span) (g : Grid) (u v : ℝ) : Fits u v (w.cd g) w.dist :=
  ((Fits.atom g 24 w.r _ _).sub (Fits.atom _ _ _ _ _)).half

theorem v_fit (w : Span) (g : Grid) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (w.cv g) (w.atV v) :=
  (Fits.atom g 24 w.l u v).add ((w.d_fit g u v).mul (fOne.add (Fits.varV g u v)) hu hv)

theorem left (w : Span) : w.atV (-1) = time w.l := by unfold atV; ring
theorem right (w : Span) : w.atV 1 = time w.r := by unfold atV dist; ring
theorem v_der (w : Span) (v : ℝ) : HasDerivAt w.atV w.dist v := by
  apply ((((hasDerivAt_id' v).const_add 1).const_mul w.dist).const_add (time w.l)).congr_deriv
  ring

theorem Check.lpos (h : w.Check) : 0 ≤ time w.l := div_nonneg (Int.cast_nonneg h.1) (by positivity)
theorem Check.rone (h : w.Check) : time w.r ≤ 1 := by
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast h.2.2)
theorem Check.order (h : w.Check) : time w.l < time w.r :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h.2.1) (by positivity)
theorem Check.pos (h : w.Check) : 0 < w.dist := div_pos (sub_pos.mpr h.order) (by norm_num)
theorem Check.inc (h : w.Check) : Monotone w.atV := by
  intro x y he
  unfold atV
  linarith only [mul_le_mul_of_nonneg_left he h.pos.le]
theorem Check.mem (h : w.Check) (hv : v ∈ Flow.unit) : w.atV v ∈ I := by
  have hl := h.inc hv.1
  have hr := h.inc hv.2
  rw [left] at hl
  rw [right] at hr
  exact ⟨h.lpos.trans hl,hr.trans h.rone⟩

noncomputable def path (w : Span) (x y v : ℝ) := blend x y (w.atV v)
noncomputable def size (w : Span) (x y : ℝ) := (y-x)*w.dist
noncomputable def mass (f : ℝ → ℝ) (x y : ℝ) (t : ℤ) := ∫ z in x..blend x y (time t), f z

theorem path_der (w : Span) (x y v : ℝ) : HasDerivAt (w.path x y) (w.size x y) v :=
  ((w.v_der v).const_mul (y-x)).const_add x

theorem Check.path_inc (h : w.Check) (hx : x ≤ y) : Monotone (w.path x y) := by
  intro t s he
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.inc he) (sub_nonneg.mpr hx)) _

theorem Check.path_mem (h : w.Check) (hx : x ≤ y) (hv : v ∈ Flow.unit) :
    w.path x y v ∈ Icc x y := between hx (h.mem hv)

theorem Check.piece {f : ℝ → ℝ} (h : w.Check) (hx : x ≤ y) (hc : ContinuousOn f (Icc x y)) :
    (∫ t in (-1:ℝ)..1, w.size x y*f (w.path x y t)) = mass f x y w.r-mass f x y w.l := by
  let a := w.path x y (-1)
  let b := w.path x y 1
  have hl : a ∈ Icc x y := h.path_mem hx ⟨le_rfl,by norm_num⟩
  have hr : b ∈ Icc x y := h.path_mem hx ⟨by norm_num,le_rfl⟩
  have hab : a ≤ b := h.path_inc hx (by norm_num)
  have he (t : ℝ) : w.path x y 0+w.size x y*t = w.path x y t := by
    unfold path size atV blend; ring
  have hf := intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) f (w.size x y) (w.path x y 0)
  simp only [smul_eq_mul,he] at hf
  have ha : IntervalIntegrable f volume x a :=
    (hc.mono (Icc_subset_Icc_right hl.2)).intervalIntegrable_of_Icc hl.1
  have hb : IntervalIntegrable f volume a b :=
    (hc.mono (Icc_subset_Icc hl.1 hr.2)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_const_mul,hf,mass,mass,←w.left,←w.right]
  change (∫ t in a..b,f t) = (∫ t in x..b,f t)-(∫ t in x..a,f t)
  rw [←intervalIntegral.integral_add_adjacent_intervals ha hb]; ring

theorem Check.area {f : ℝ → ℝ} {p : Proposal} (h : w.Check) (hx : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (he : ∀ v ∈ Flow.unit, |deriv (p.fn u) v-w.size x y*f (w.path x y v)| ≤ r) :
    |p.area u-(mass f x y w.r-mass f x y w.l)| ≤ 2*r := by
  rw [←h.piece hx hc]
  exact Proposal.area_error (continuousOn_const.mul (hc.comp
    (fun _ _ => (w.path_der x y _).continuousAt.continuousWithinAt)
    (fun _ hv => h.path_mem hx hv))) he

theorem full (f : ℝ → ℝ) (x y : ℝ) :
    mass f x y (2^24)-mass f x y 0 = ∫ t in x..y, f t := by
  norm_num [mass,time,real,blend]

def pathM (w : Span) (a b : Code g) := cBlend a b (w.cv g)
def sizeM (w : Span) (a b : Code g) := (b-a)*w.cd g

theorem fitPath (w : Span) {a b : Code g} (ha : Fits u v a x) (hb : Fits u v b y)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : Fits u v (w.pathM a b) (w.path x y v) :=
  fBlend hu hv ha hb (w.v_fit g hu hv)

theorem fitSize (w : Span) {a b : Code g} (ha : Fits u v a x) (hb : Fits u v b y)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : Fits u v (w.sizeM a b) (w.size x y) :=
  (hb.sub ha).mul (w.d_fit g u v) hu hv

end Span
end Lower77.Box
