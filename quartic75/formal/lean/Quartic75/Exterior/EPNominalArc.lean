import Quartic75.Exterior.EPNominalPath

/-! # Integrating an arc of fixed signs on a negative level -/
namespace Peak75.Nominal
open Quartic75 Dyadic Set Filter MeasureTheory
open Dyadic.ChordForm (delta H₁ H₂ height)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {x y u w F : ℝ}

theorem kAt_eq (hk : Aux.K u w < 0) (he : height u w = F) :
    kAt F (Aux.Q u w) = -Aux.K u w := by
  rw [kAt,← he,height,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',
    ← Real.log_neg_eq_log (Aux.K u w),Real.exp_log (neg_pos.mpr hk)]

theorem axis_eq (hk : Aux.K u w < 0) (he : height u w = F) :
    uAbs F (Aux.Q u w) = |u| ∧ wAbs F (Aux.Q u w) = |w| := by
  have hd := ChordForm.delta_pos.ne'
  have hu : (q*(1-Aux.Q u w)-1+Aux.K u w)/delta = u^2 := by
    rw [div_eq_iff hd]
    unfold Aux.Q Aux.K q delta
    ring
  have hw : (1-p+p*Aux.Q u w-Aux.K u w)/delta = w^2 := by
    rw [div_eq_iff hd]
    unfold Aux.Q Aux.K p delta
    ring
  rw [uAbs,wAbs,kAt_eq hk he,sub_neg_eq_add,← sub_eq_add_neg,hu,hw,
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  exact ⟨rfl,rfl⟩

theorem uD_cont (F : ℝ) (hx : 0 < x) : ContinuousAt (uD F) x := by
  have hd := ChordForm.delta_pos
  unfold uD H₂ ChordForm.H uAbs kAt
  fun_prop (disch := positivity)

theorem wD_cont (F : ℝ) (hx : 0 < x) : ContinuousAt (wD F) x := by
  have hd := ChordForm.delta_pos
  unfold wD H₁ ChordForm.H wAbs kAt
  fun_prop (disch := positivity)

private theorem pos_int {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable f volume x y :=
  ContinuousOn.intervalIntegrable (fun _ hs => (hc ((lt_min hx hy).trans_le hs.1)).continuousWithinAt)

def prim (f : ℝ → ℝ) (z : ℝ) := ∫ s in 1..z, f s

private theorem prim_der {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) : HasDerivAt (prim f) (f x) x := by
  have h : ContinuousOn f (Ioi 0) := fun _ hs => (hc hs).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (pos_int hc zero_lt_one hx)
    ⟨Ioi 0,Ioi_mem_nhds hx,h.aestronglyMeasurable measurableSet_Ioi⟩ (hc hx)

theorem prim_diff {f : ℝ → ℝ} (hc : ∀ {s}, 0 < s → ContinuousAt f s)
    (hx : 0 < x) (hy : 0 < y) : (∫ s in x..y, f s) = prim f y - prim f x := by
  have h := intervalIntegral.integral_add_adjacent_intervals (pos_int hc zero_lt_one hx)
    (pos_int hc hx hy)
  unfold prim
  linarith only [h]

namespace Curve
variable (P : Curve)

def pot (F a b s : ℝ) := a*prim (uD F) (P.z s) - b*prim (wD F) (P.z s) - base (P.u s) (P.w s)

structure Part (F a b s : ℝ) : Prop where
  level : height (P.u s) (P.w s) = F
  usign : a*|P.u s| = P.u s
  wsign : b*|P.w s| = P.w s

theorem arc {i j a b : ℝ} (hij : i ≤ j) (h : ∀ s ∈ Icc i j, P.Part F a b s) :
    (∫ s in i..j, -P.pull s) = P.pot F a b j - P.pot F a b i := by
  have hd (s : ℝ) := (P.u_smooth s).differentiableAt_one.hasDerivAt
  have he (s : ℝ) := (P.w_smooth s).differentiableAt_one.hasDerivAt
  have hz (s : ℝ) := ChordForm.Q_deriv (hd s) (he s)
  have hp (s : ℝ) := ChordForm.primitive_deriv (P.x s) (hd s) (he s) (P.pos s).1.ne' (P.pos s).2.ne
  have ht (s : ℝ) := (hasDerivAt_const s ((Data.g:ℝ)*Chart.m)).div (hz s) (P.pos s).1.ne'
  have hU (s : ℝ) := ((prim_der (uD_cont F) (P.pos s).1).comp s (hz s)).const_mul a
  have hW (s : ℝ) := ((prim_der (wD_cont F) (P.pos s).1).comp s (hz s)).const_mul b
  have hD (s : ℝ) := ((hU s).sub (hW s)).sub ((hp s).sub (ht s))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hij
    (fun s _ => (hD s).continuousAt.continuousWithinAt) _ (P.pull_cont.neg.intervalIntegrable _ _)
  intro s hs
  have hm := h s (Ioo_subset_Icc_self hs)
  have hk := (P.pos s).2
  have hn : ∀ᶠ t in 𝓝 s, height (P.u t) (P.w t) = F :=
    Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) (fun t ht => (h t ht).level)
  have hf := (ChordForm.height_deriv (hd s) (he s) (P.pos s).1.ne' hk.ne).unique
    ((hasDerivAt_const s F).congr_of_eventuallyEq hn)
  obtain ⟨hu,hw⟩ := axis_eq hk hm.level
  apply (hD s).congr_deriv
  rw [hf,uD,wD,hu,hw,kAt_eq hk hm.level,ChordForm.dzCoeff]
  unfold pull
  field_simp [(P.pos s).1.ne',hk.ne]
  linear_combination -H₂ (Aux.Q (P.u s) (P.w s)) *
    Aux.dQ (P.u s) (P.w s) (deriv P.u s) (deriv P.w s) * hm.usign +
    H₁ (Aux.Q (P.u s) (P.w s)) *
    Aux.dQ (P.u s) (P.w s) (deriv P.u s) (deriv P.w s) * hm.wsign

end Curve
end
end Peak75.Nominal

