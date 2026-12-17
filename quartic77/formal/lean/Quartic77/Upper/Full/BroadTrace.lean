import Quartic77.Upper.Full.BroadShape
import Quartic77.Upper.Full.BroadPole

/-! Piecewise smooth primitive data for one complete oval. -/
namespace Whole77.Broad
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {h t v δ : ℝ}

structure Trace where
  val : ℝ → ℝ
  speed : ℝ → ℝ

def Trace.sub (v w : Trace) := Trace.mk (v.val-w.val) (v.speed-w.speed)
def Trace.OK (v : Trace) (a b : ℝ) : Prop :=
  ContinuousOn v.val (Icc a b) ∧ ∀ t∈Icc a b, HasDerivWithinAt v.val (v.speed t) (Ici t) t
abbrev Trace.All (v : Trace) := v.OK (-1) 1

theorem Trace.OK.sub {v w : Trace} {a b : ℝ} (hv : v.OK a b) (hw : w.OK a b) : (v.sub w).OK a b :=
  ⟨hv.1.sub hw.1,fun t ht => (hv.2 t ht).sub (hw.2 t ht)⟩
theorem Trace.global {v : Trace} (hd : ∀ t, HasDerivAt v.val (v.speed t) t) : v.All :=
  ⟨fun t _ => (hd t).continuousAt.continuousWithinAt,fun t _ => (hd t).hasDerivWithinAt⟩

theorem Trace.OK.drift {v : Trace} (hv : v.All) (hd : ∀ t∈span, |v.speed t| ≤ δ)
    {x y : ℝ} (hx : x ∈ span) (hy : y∈span) : |v.val x-v.val y| ≤ 2*δ := by
  have hs (x y : ℝ) (hx : x∈span) (hy : y∈span) (he : x≤y) : |v.val y-v.val x| ≤ 2*δ := by
    have hf : Icc x y ⊆ span := Icc_subset_Icc hx.1 hy.2
    have hm := norm_image_sub_le_of_norm_deriv_right_le_segment (hf':=fun t ht => hv.2 t (hf (Ico_subset_Icc_self ht)))
      (hv.1.mono hf) (fun t ht => (Real.norm_eq_abs _).le.trans (hd t (hf (Ico_subset_Icc_self ht)))) y ⟨he,le_rfl⟩
    rw [Real.norm_eq_abs] at hm
    exact hm.trans (by
      have hk := (abs_nonneg _).trans (hd x hx)
      have hv' := mul_le_mul_of_nonneg_left (show y-x ≤ 2 by linarith only [hx.1,hy.2]) hk
      linarith only [hv'])
  rcases le_total x y with he|he
  · rw [abs_sub_comm];exact hs x y hx hy he
  · exact hs y x hy hx he

structure Proposal where
  v : Trace
  a : Trace
  z : Trace

structure Proposed (p : Proposal) (L : Label) (h t δ : ℝ) : Prop where
  shape : |(1+t^2)*p.v.val t-1| ≤ 1/100
  velocity : |p.v.speed t| ≤ 10
  gauge : |p.a.val t| ≤ 10^6
  guide : |p.a.speed t| ≤ 10^6
  score : |p.z.speed t| ≤ 10^6
  turned : |(k h).turn t 1 (p.v.val t) (p.v.speed t)| ≤ δ
  guided : |(k h).gauge t 1 (p.v.val t) (p.a.speed t)| ≤ δ
  tested : |L.test h t (p.v.val t) (p.v.speed t) (p.a.val t) (p.a.speed t) (p.z.speed t)| ≤ δ

structure Track (p : Proposal) (L : Label) (h δ : ℝ) : Prop where
  domain : h∈strip
  v : p.v.All
  a : p.a.All
  z : p.z.All
  initial : p.v.val 0 = 1
  closed : p.a.val 1 = -p.a.val (-1)
  est : ∀ t∈span, Proposed p L h t δ

def eTrace (p : Proposal) (h : ℝ) : Trace := ⟨fun t => level h t (p.v.val t),fun t =>
  -(p.v.val t*(k h).turn t 1 (p.v.val t) (p.v.speed t))/(Chart.m*(k h).Q t (p.v.val t)*(k h).K t (p.v.val t))⟩

namespace Track
variable {p : Proposal} {L : Label} (H : Track p L h δ)
include H
theorem chart (ht : t∈span) : Shape h t (p.v.val t) := Broad.shape H.domain ht (H.est t ht).shape
theorem nn : 0 ≤ δ := (abs_nonneg _).trans (H.est 0 (by norm_num [span])).turned

theorem energy : (eTrace p h).All := by
  have hd (t : ℝ) (v : ℝ) : level h t v =
      (Real.log (1-l h^2*(v^2*rat.J t))+Real.log (1-l h^2*(v^2*rat.L t))/Chart.m-(Chart.T+h))/l h^2 := by
    rw [level_eq,Coeff.Q,Coeff.K,kscale,cJ,cL]
    simp only [Coeff.sq,pow_two,mul_assoc]
  have hq (t : ℝ) (ht : t∈span) : 1-l h^2*(p.v.val t^2*rat.J t) ≠ 0 := by
    have he := (H.chart ht).qpos.ne'
    rw [Qs] at he
    exact he
  have hk (t : ℝ) (ht : t∈span) : 1-l h^2*(p.v.val t^2*rat.L t) ≠ 0 := by
    have he := (H.chart ht).kpos.ne'
    rw [Coeff.K,kscale,cL,Coeff.sq,←pow_two,mul_assoc] at he
    exact he
  have he : (eTrace p h).val=fun t =>
      (Real.log (1-l h^2*(p.v.val t^2*rat.J t))+Real.log (1-l h^2*(p.v.val t^2*rat.L t))/Chart.m-(Chart.T+h))/l h^2 :=
    funext fun t => hd _ _
  constructor
  · rw [he]
    have cJ : ContinuousOn rat.J span := rat_good.J_smooth.continuous.continuousOn
    have cL : ContinuousOn rat.L span := rat_good.L_smooth.continuous.continuousOn
    have cV : ContinuousOn p.v.val span := H.v.1
    have x := ((continuousOn_const (c:=(1:ℝ))).sub
      ((continuousOn_const (c:=l h^2)).mul ((cV.pow 2).mul cJ))).log hq
    have y := ((continuousOn_const (c:=(1:ℝ))).sub
      ((continuousOn_const (c:=l h^2)).mul ((cV.pow 2).mul cL))).log hk
    exact ((x.add (y.div_const _)).sub continuousOn_const).div_const _
  · intro t ht
    rw [he]
    have dV := H.v.2 t ht
    have dJ := (rat_good.J_smooth.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt (s:=Ici t)
    have dL := (rat_good.L_smooth.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt (s:=Ici t)
    have dQ := (((((dV.pow 2).mul dJ).const_mul (l h^2)).const_sub 1).log (hq t ht))
    have dK := (((((dV.pow 2).mul dL).const_mul (l h^2)).const_sub 1).log (hk t ht))
    apply (((dQ.add (dK.div_const Chart.m)).sub_const (Chart.T+h)).div_const (l h^2)).congr_deriv
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,eTrace,Coeff.turn,Coeff.den,
      cJd,cLd,cJ,cL,show (k h).m=Chart.m from rfl]
    have h₁ : (k h).Q t (p.v.val t)=1-l h^2*(p.v.val t^2*rat.J t) := Qs _ _ _
    have h₂ : (k h).K t (p.v.val t)=1-l h^2*(p.v.val t^2*rat.L t) := by
      rw [Coeff.K,kscale,cL,Coeff.sq,←pow_two,mul_assoc]
    rw [←h₁,←h₂]
    field_simp [Chart.m_pos.ne',(l_pos H.domain).ne',(H.chart ht).qpos.ne',(H.chart ht).kpos.ne']
    ring

theorem radius_fit (ht : t∈span) : |p.v.val t-m t h| ≤ δ := by
  have hs (u : ℝ) (hu : u∈span) : |(eTrace p h).speed u| ≤ δ/50 := by
    have hy := H.chart hu
    have hp := (H.est u hu).turned
    have hg : 100 ≤ Chart.m*(k h).Q u (p.v.val u)*(k h).K u (p.v.val u) := by
      have hz := mul_le_mul Chart.m_bounds.1.le hy.ab (by norm_num) Chart.m_pos.le
      linarith only [hz]
    have he : |p.v.val u| ≤ 2 := by rw [abs_le];constructor <;> linarith only [hy.vlo,hy.vhi]
    change |-(p.v.val u*_)/_| ≤ _
    rw [abs_div,abs_of_pos (lt_of_lt_of_le (by norm_num) hg),abs_neg]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hg)).mpr
    linarith only [Full77.ArcSize.prod he hp,mul_le_mul_of_nonneg_left hg H.nn]
  have hx := H.energy.drift hs ht (show (0:ℝ)∈span by norm_num [span])
  change |level h t (p.v.val t)-level h 0 (p.v.val 0)| ≤ _ at hx
  rw [H.initial,←anchor H.domain,native_zero H.domain,sub_zero] at hx
  linarith only [hx,(H.chart ht).cost]

end Track
end
end Whole77.Broad
