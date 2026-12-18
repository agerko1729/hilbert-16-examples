import Quartic77.Upper.Exterior.AnchorArc

/-!
# The signed height derivative along a turned arc

In the pulled-back integral the part due to the velocity of the
coordinate change is an exact derivative. It contributes only at
the far endpoint. The remaining integral is nonsingular even when
one end of the original arc lies on the axis.
-/
namespace Lower77.Arc
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set Filter MeasureTheory
open Cap75 (d1 d2)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1
variable {F s : ℝ} {g : ℝ → ℝ}

def arc (t : Bool) (g : ℝ → ℝ) (F : ℝ) := ∫ z in endpt t F..g F, f true F z
def coord (t : Bool) (g : ℝ → ℝ) (F s : ℝ) := Z (endpt t F) (g F) s
def val (t : Bool) (g : ℝ → ℝ) (F s : ℝ) := value F (endpt t F) (g F) s
def speed (t : Bool) (g : ℝ → ℝ) (F s : ℝ) := deriv (endpt t) F+(deriv g F-deriv (endpt t) F)*s^2
def push (t : Bool) (g : ℝ → ℝ) (F s : ℝ) := speed t g F s*val t g F s

namespace Mark
variable (ht : Mark g F) (t : Bool)
include ht
local notation "xx" => endpt t F
local notation "yy" => g F
local notation "zz" => coord t g F s

theorem substitute : (∫ s in (0:ℝ)..1, pull t g F s) = arc t g F := by
  have he : ContinuousOn (f true F) (Z xx yy '' uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨s,hs,rfl⟩
    exact (Peak77.Nominal.uD_cont F (Z_pos ht.good t ht.inside hs)).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (fun s _ => Z_der xx yy s)
    (continuous_const.mul continuous_id).continuousOn he
  rw [Z_zero,Z_one] at h
  refine Eq.trans ?_ h
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  unfold pull
  rw [value_eq ht.good t (Z_pos ht.good t ht.inside hs) hs.1]
  exact mul_comm _ _

private theorem pull_der :
    HasDerivAt (arc t g) (∫ s in (0:ℝ)..1, d1 (pull t g) F s) F := by
  have hu : ∀ᶠ u in 𝓝 F, LateChord.Leibniz.Regular (fun _ => 0) (fun _ => 1) (pull t g) u :=
    ht.near.mono (fun _ h => ⟨contDiffAt_const,contDiffAt_const,zero_le_one,
      fun _ hs => (h.pull_smooth t hs).of_le (by norm_num)⟩)
  have hd := LateChord.Leibniz.hasDerivAt hu
  simp only [deriv_const,zero_mul,sub_zero,zero_add] at hd
  exact hd.congr_of_eventuallyEq (ht.near.mono (fun _ h => (h.substitute t).symm))

private theorem dcoord (s : ℝ) : HasDerivAt (fun u => coord t g u s) (speed t g F s) F := by
  have ha := (endpt_smooth ht.good t).differentiableAt (by norm_num)
  have hb := ht.smooth.differentiableAt (by norm_num)
  exact ha.hasDerivAt.add ((hb.hasDerivAt.sub ha.hasDerivAt).mul_const (s^2))

private theorem dval (hs : s ∈ Ioc 0 1) :
    HasDerivAt (fun u => val t g u s)
      (d1 (f true) F zz + d2 (f true) F zz*speed t g F s) F ∧
    HasDerivAt (val t g F) (d2 (f true) F zz*(2*(yy-xx)*s)) s := by
  have hz := Z_pos ht.good t ht.inside (Ioc_subset_Icc_self hs)
  have hr := (ht.good.positive hz).mpr (Z_mem ht.good t ht.inside hs)
  have he : DifferentiableAt ℝ (uncurry (f true)) (F,zz) :=
    (f_smooth hz hr).differentiableAt (by norm_num)
  constructor
  · have hd := Cap75.along (x:=fun u => u) (y:=fun u => coord t g u s) he
      (hasDerivAt_id' F) (ht.dcoord t s)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.near] with u hu
    exact value_eq hu.good t (Z_pos hu.good t hu.inside (Ioc_subset_Icc_self hs)) hs.1.le
  · have hz' : HasDerivAt (coord t g F) (2*(yy-xx)*s) s := Z_der xx yy s
    have hd := (Cap75.d2_has he).comp _ hz'
    apply hd.congr_of_eventuallyEq
    filter_upwards [hz'.continuousAt.eventually (lt_mem_nhds hz),lt_mem_nhds hs.1] with v hv hp
    exact value_eq ht.good t hv hp.le

private theorem transport (hs : s ∈ Ioc 0 1) :
    d1 (pull t g) F s = deriv (push t g F) s-m*(pull t g F s+A xx yy s) := by
  have hd := ht.dval t hs
  have ha := (endpt_smooth ht.good t).differentiableAt (by norm_num)
  have hb := ht.smooth.differentiableAt (by norm_num)
  have he := ((((hb.hasDerivAt.sub ha.hasDerivAt).const_mul 2).mul_const s).mul hd.1)
  have hp := (ht.pull_smooth t (Ioc_subset_Icc_self hs)).differentiableAt (by norm_num)
  have hd' := (Cap75.d1_has hp).unique he
  have hv : HasDerivAt (speed t g F) (2*(deriv g F-deriv (endpt t) F)*s) s := by
    apply ((((hasDerivAt_id' s).pow 2).const_mul (deriv g F-deriv (endpt t) F)).const_add
      (deriv (endpt t) F)).congr_deriv
    norm_num; ring
  have hk := (hv.mul hd.2).deriv
  change deriv (push t g F) s = _ at hk
  have hz : 0 < zz := Z_pos ht.good t ht.inside (Ioc_subset_Icc_self hs)
  have hr := (ht.good.positive hz).mpr (Z_mem ht.good t ht.inside hs)
  have hw : val t g F s = f true F zz := value_eq ht.good t hz hs.1.le
  have hu : 2*(yy-xx)*s*D true F zz = A xx yy s := by
    have h₁ : root true F zz = s*U xx yy s := U_eq (endpt_pos ht.good t) (endpt_eq ht.good t) hz hs.1.le
    rw [D,h₁]
    change 2*(yy-xx)*s*(H₂ zz/(2*delta*zz^2*(s*U xx yy s))) = (yy-xx)*H₂ zz/(delta*zz^2*U xx yy s)
    field_simp [hs.1.ne']
  change _ = deriv (push t g F) s-m*(2*(yy-xx)*s*val t g F s+A xx yy s)
  rw [hd',hk,←hu,f_der hz hr,←hw]
  simp only [sign,if_true,Pi.sub_apply]
  ring

private theorem push_smooth (hs : s ∈ I) : ContDiffAt ℝ 2 (push t g F) s := by
  have hu : ContDiffAt ℝ 2 (val t g F) s :=
    (ht.value_smooth t hs).comp (f:=fun u => (F,u)) s (contDiffAt_const.prodMk contDiffAt_id)
  exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).mul hu

private theorem end_push : push t g F 1 - push t g F 0 = deriv g F*f true F yy := by
  have h₁ : val t g F 1 = f true F yy := by
    unfold val
    rw [value_eq ht.good t (Z_pos ht.good t ht.inside ⟨zero_le_one,le_rfl⟩) zero_le_one,Z_one]
  have h₀ : val t g F 0 = 0 := by simp [val,value]
  rw [push,h₁,push,h₀,speed]
  ring

theorem arc_der : HasDerivAt (arc t g)
    (deriv g F*f true F yy - m*(arc t g F + J xx yy)) F := by
  apply (ht.pull_der t).congr_deriv
  have hp : ContinuousOn (pull t g F) I := fun _ hs =>
    ((ht.pull_smooth t hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hv : ContinuousOn (A xx yy) I := fun _ hs =>
    ((ht.A_smooth t hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd : ContinuousOn (deriv (push t g F)) I :=
    fun _ hs => ((ht.push_smooth t hs).derivWithin («m»:=1) (by norm_num)).continuousAt.continuousWithinAt
  have hc : IntervalIntegrable (deriv (push t g F)) volume 0 1 := hd.intervalIntegrable_of_Icc zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=push t g F) (by
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => ((ht.push_smooth t hs).differentiableAt (by norm_num)).hasDerivAt) hc
  have hu : IntervalIntegrable (pull t g F) volume 0 1 := hp.intervalIntegrable_of_Icc zero_le_one
  have hw : IntervalIntegrable (A xx yy) volume 0 1 := hv.intervalIntegrable_of_Icc zero_le_one
  calc
    _ = (∫ s in (0:ℝ)..1, deriv (push t g F) s-m*(pull t g F s+A xx yy s)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => ht.transport t hs)
    _ = _ := by rw [intervalIntegral.integral_sub hc ((hu.add hw).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add hu hw,he,ht.end_push,ht.substitute]; rfl

end Mark
end
end Lower77.Arc
