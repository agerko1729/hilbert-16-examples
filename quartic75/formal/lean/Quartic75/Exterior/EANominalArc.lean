import Quartic75.Exterior.ARValue
import Quartic75.Exterior.ARCut

/-! # Integrating the one-form on either component of a negative level -/
namespace RingChord
open Quartic75 Dyadic Set Filter MeasureTheory
open Peak75.Nominal (Curve base)
open ChordForm (height wallU wallW)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F a b s t : ℝ}

def arcPot (F u w : ℝ) :=
  (u*P true (Aux.Q u w)-w*P false (Aux.Q u w))/weight F - base u w
def flux (p : Curve) (i : Bool) (s : ℝ) := P i (p.z s) * deriv (coord p i) s

theorem flux_cont (p : Curve) (i : Bool) : Continuous (flux p i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ((LowChord.P_cont i).continuousAt.comp (p.z_smooth s).continuousAt).mul
    ((coord_smooth p i s).derivWithin (m:=0) (by simp)).continuousAt

theorem arcPot_cont (F : ℝ) (p : Curve) : Continuous (fun s => arcPot F (p.u s) (p.w s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hu := (p.u_smooth s).differentiableAt_one.hasDerivAt
  have hw := (p.w_smooth s).differentiableAt_one.hasDerivAt
  have hz := ChordForm.Q_deriv hu hw
  have hp := ChordForm.primitive_deriv (p.x s) hu hw (p.pos s).1.ne' (p.pos s).2.ne
  exact ((((hu.continuousAt.mul ((LowChord.P_cont true).continuousAt.comp hz.continuousAt)).sub
    (hw.continuousAt.mul ((LowChord.P_cont false).continuousAt.comp hz.continuousAt))).div_const _).sub
    (hp.continuousAt.sub (continuousAt_const.div hz.continuousAt (p.pos s).1.ne')))

private theorem arcPot_der (p : Curve) (he : ∀ᶠ t in 𝓝 s, height (p.u t) (p.w t) = F) :
    HasDerivAt (fun t => arcPot F (p.u t) (p.w t))
      (-p.pull s + (flux p true s-flux p false s)/weight F) s := by
  have hu := (p.u_smooth s).differentiableAt_one.hasDerivAt
  have hw := (p.w_smooth s).differentiableAt_one.hasDerivAt
  obtain ⟨hq,hk⟩ := p.pos s
  have hz := ChordForm.Q_deriv hu hw
  have hp := ChordForm.primitive_deriv (p.x s) hu hw hq.ne' hk.ne
  have h0 := (ChordForm.height_deriv hu hw hq.ne' hk.ne).unique
    ((hasDerivAt_const s F).congr_of_eventuallyEq he)
  have hr := (hasDerivAt_const s ((Data.g:ℝ)*Chart.m)).div hz hq.ne'
  have ht := hu.mul ((LowChord.P_der true hq).comp s hz)
  have hf := hw.mul ((LowChord.P_der false hq).comp s hz)
  apply (((ht.sub hf).div_const (weight F)).sub (hp.sub hr)).congr_deriv
  rw [h0,← power F hq,kAt_eq hk he.self_of_nhds,LowChord.powers₂ hq]
  simp only [flux,show coord p true = p.u from rfl,show coord p false = p.w from rfl,
    Curve.z,Curve.pull,H,Bool.false_eq_true,if_false,if_true,ChordForm.dzCoeff,
    Function.comp_apply]
  field_simp [hq.ne',hk.ne,(Real.rpow_pos_of_pos hq (Chart.m-2)).ne']
  ring

theorem arcPot_integral (p : Curve) (ho : a ≤ b) (he : ∀ s ∈ Icc a b, height (p.u s) (p.w s) = F) :
    (∫ s in a..b, -p.pull s) = arcPot F (p.u b) (p.w b)-arcPot F (p.u a) (p.w a) -
      ((∫ s in a..b, flux p true s)-(∫ s in a..b, flux p false s))/weight F := by
  have h (i : Bool) : IntervalIntegrable (flux p i) volume a b := (flux_cont p i).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun s => (flux p true s-flux p false s)/weight F) volume a b :=
    ((h true).sub (h false)).div_const _
  have hp : IntervalIntegrable (fun s => -p.pull s) volume a b := p.pull_cont.neg.intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ho (arcPot_cont F p).continuousOn
    (fun s hs => arcPot_der p (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) he)) (hp.add hd)
  rw [intervalIntegral.integral_add hp hd,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (h true) (h false)] at hh
  linarith only [hh]

theorem Hit.combine {inner j : Bool} (ht : Hit inner j F t) :
    wallPot t + arcPot F (wallU t) (wallW t) = cut t-(Q t)^(Chart.m-1:ℝ)*core t/weight F := by
  have hb : LowChord.adjust t - base (wallU t) (wallW t) = -LateChord.B t/K t := by
    unfold LowChord.adjust base LateChord.B
    change _ - (ChordForm.E (Q t) _ _ / (Q t*K t) - (Data.g:ℝ)*Chart.m/Q t) = _
    field_simp [ht.pos.ne',ht.neg.ne,Chart.m_pos.ne']
    ring
  have he : weight F*(LowChord.adjust t - base (wallU t) (wallW t)) = (Q t)^Chart.m*LateChord.B t := by
    rw [hb,← ht.power]
    field_simp [ht.neg.ne]
  unfold wallPot arcPot
  change _ + ((wallU t*P true (Q t)-wallW t*P false (Q t))/weight F - _) = _
  field_simp [(LowChord.weight_pos F).ne']
  linear_combination he - LowChord.endpoint_core ht.pos

end
end RingChord

