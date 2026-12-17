import Quartic77.Macro.LOBase
import Quartic77.Macro.RCFormula

/-! # Subtracting the value on the ellipse -/

namespace Low77
open Quartic77.Fixed Set MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW)
noncomputable section
set_option autoImplicit false

/-- Integrating by parts lets the two signed endpoint terms combine
    with the endpoint in the wall primitive. -/
theorem endpoint_core {t : ℝ} (hq : 0 < Q t) :
    wallW t*P false (Q t)-wallU t*P true (Q t)-(Q t)^Chart.m*Late77.B t =
      (Q t)^(Chart.m-1:ℝ)*core t := by
  unfold P core Late77.B Quartic77.Fixed.Dyadic.ChordForm.E Aux.A1 Aux.A2
  change wallW t*((Q t)^(Chart.m-1:ℝ)*((Data.a0:ℝ)+(Data.a1:ℝ)*Q t+(Data.a2:ℝ)*(Q t)^2+
    beta false*(Q t)^2)) - wallU t*((Q t)^(Chart.m-1:ℝ)*((Data.a3:ℝ)+(Data.a4:ℝ)*Q t+
    (Data.a5:ℝ)*(Q t)^2+beta true*(Q t)^2)) - _ = _
  rw [powers₁ hq,powers₂ hq]
  field_simp [Chart.m_pos.ne',hq.ne']
  ring

theorem axis_parts (i : Bool) {V g : ℝ → ℝ} {t : ℝ}
    (hc : Continuous V) (hg : Continuous g)
    (h : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => P i (V s)) (g s) s) :
    (∫ s in 0..t, s*g s) = t*P i (V t)-(∫ s in 0..t, P i (V s)) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => s*P i (V s))
      (P i (V s)+s*g s) s := by
    intro s hs
    exact ((hasDerivAt_id' s).mul (h s hs)).congr_deriv (by rw [one_mul])
  have hv : IntervalIntegrable (fun s => P i (V s)) volume 0 t :=
    ((P_cont i).comp hc).intervalIntegrable _ _
  have ht : IntervalIntegrable (fun s => s*g s) volume 0 t :=
    (continuous_id.mul hg).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hv.add ht)
  rw [intervalIntegral.integral_add hv ht,zero_mul,sub_zero] at hh
  linarith only [hh]

private theorem raw_parts (i : Bool) {t : ℝ} (hp : ∀ s ∈ uIcc 0 t, 0 < B i s) :
    (∫ s in 0..t, EllipseRef77.raw (B i) (H i) s) =
      t*P i (B i t) - (∫ s in 0..t, P i (B i s)) := by
  let g := fun s => (B i s)^(Chart.m-2:ℝ)*H i (B i s)*(2*d i*s/C i)
  have hg : Continuous g := by
    have hr := Real.continuous_rpow_const (q:=Chart.m-2) (by linarith only [Chart.m_bounds.1])
    exact (((hr.comp (B_cont i)).mul ((H_cont i).comp (B_cont i))).mul (by fun_prop))
  have he : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => P i (B i s)) (g s) s :=
    fun s hs => (P_der i (hp s hs)).comp s (B_der i s)
  rw [← axis_parts i (B_cont i) hg he]
  apply intervalIntegral.integral_congr
  intro s _
  rw [EllipseRef77.raw,(B_der i s).deriv]
  unfold g
  ring

theorem endpoint_reference (j : Bool) :
    E0 (EllipseRef77.epX j) = EllipseRef77.A^(Chart.m-1:ℝ)*EllipseRef77.ep j := by
  let t := EllipseRef77.epX j
  have hu := raw_parts true (t:=X true t) (fun _ hs => EllipseRef77.zu_pos j hs)
  have hw := raw_parts false (t:=X false t) (fun s _ => EllipseRef77.zw_pos s)
  have hq : 0 < Q t := EllipseRef77.epX_Q_pos j
  have hA := EllipseRef77.A_pos
  have hq₁ : B true (X true t) = Q t := (EllipseRef77.epX_Q j).1.symm
  have hq₂ : B false (X false t) = Q t := (EllipseRef77.epX_Q j).2.symm
  rw [hq₁] at hu
  rw [hq₂] at hw
  rw [EllipseRef77.ep_eq_raw]
  change E0 t = EllipseRef77.A^(Chart.m-1:ℝ)*(EllipseRef77.A*
    (-((Q t/EllipseRef77.A)^Chart.m*Late77.B t) -
    (1/EllipseRef77.A)^Chart.m*(∫ u in 0..X true t, EllipseRef77.raw (B true) (H true) u) +
    (1/EllipseRef77.A)^Chart.m*(∫ w in 0..X false t, EllipseRef77.raw (B false) (H false) w)))
  rw [hu,hw,Real.div_rpow hq.le hA.le,Real.div_rpow zero_le_one hA.le,Real.one_rpow,
    ← mul_assoc,Real.rpow_sub_one hA.ne',div_mul_cancel₀ _ hA.ne']
  unfold E0 mass
  rw [← endpoint_core hq]
  change _ = EllipseRef77.A^Chart.m *
    (-((Q t)^Chart.m / EllipseRef77.A^Chart.m * Late77.B t) -
      1/EllipseRef77.A^Chart.m*(wallU t*P true (Q t) - _) +
      1/EllipseRef77.A^Chart.m*(wallW t*P false (Q t) - _))
  field_simp [(Real.rpow_pos_of_pos hA Chart.m).ne']
  ring

theorem reference_eq (F : ℝ) : diff E0 F / weight F = ref F+shift true F-shift false F := by
  unfold diff ref EllipseRef77.reference shift
  rw [endpoint_reference true,endpoint_reference false]
  ring

end
end Low77
