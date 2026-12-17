import Quartic75.Exterior.PEShiftStep
import Quartic75.Low.LOAxisBase

/-! # The endpoint shift and its derivative after division by the level weight -/
namespace PeakEarly
open Quartic75 Set Filter
open Shift (push ratio load_lower S_der)
open LowChord (load heightW heightW_der weight_pos weight_der)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

private theorem level (h : Good F) : heightW (r F) = -weight F := by
  have he := weight_eq F h.Y_pos
  rw [h.kAt_Y] at he
  unfold heightW Y at *
  linarith only [he]

/-- Cauchy's mean value theorem cancels the small common power of Q
before estimating the displacement. -/
theorem Good.shift_mean (h : Good F) : ∃ t ∈ Locate.right, shift F = ratio t := by
  have hi : Icc (r F) (epX false) ⊆ Locate.right := Icc_subset_Icc h.right.1.le le_rfl
  have hp {s : ℝ} (hs : s ∈ Icc (r F) (epX false)) : 0 < Q s :=
    (by norm_num : (0:ℝ)<919/1000).trans (Locate.qr (hi hs)).1
  have hc : ContinuousOn S (Icc (r F) (epX false)) :=
    fun _ hs => (S_der (hp hs)).continuousAt.continuousWithinAt
  have hd : ContinuousOn heightW (Icc (r F) (epX false)) :=
    fun _ hs => (heightW_der (hp hs)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope S
    (fun t => (Q t)^(Chart.m-2:ℝ)*push t) h.right.2 hc
    (fun _ hs => S_der (hp (Ioo_subset_Icc_self hs))) heightW
    (fun t => (Q t)^(Chart.m-2:ℝ)*load t) hd
    (fun _ hs => heightW_der (hp (Ioo_subset_Icc_self hs)))
  have hx := Ioo_subset_Icc_self ht
  have hl : 0 < load t := (by norm_num : (0:ℝ)<1/2).trans_le (load_lower (hi hx))
  have hz : heightW (epX false) = 0 := by
    rw [heightW,show K (epX false) = 0 from EllipseRef.epX_K false,mul_zero]
  rw [level h,hz] at he
  refine ⟨t,hi hx,?_⟩
  rw [shift,ratio,div_eq_div_iff (weight_pos F).ne' hl.ne']
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos (hp hx) (Chart.m-2)).ne'
  linear_combination he

theorem Good.shift_der (h : Good F) :
    HasDerivAt shift (Chart.m*(ratio (r F)-shift F)) F := by
  have hr := h.r_der
  have hh : 0 < Q (r F) := h.Y_pos
  have he : (fun t => heightW (r t)) =ᶠ[𝓝 F] (fun t => -weight t) :=
    h.eventually.mono fun _ ht => level ht
  have hw := weight_der F
  have hv := ((heightW_der hh).comp F hr).unique (hw.neg.congr_of_eventuallyEq he)
  have hu := (((S_der hh).comp F hr).sub_const (S (epX false))).div hw (weight_pos F).ne'
  have hl : 0 < load (r F) :=
    (by norm_num : (0:ℝ)<1/2).trans_le (load_lower (Ioo_subset_Icc_self h.right))
  apply hu.congr_deriv
  simp only [Function.comp_apply,ratio,shift]
  field_simp [(weight_pos F).ne',hl.ne']
  linear_combination push (r F) * hv

theorem Window.shift_diff (ht : Window F) : DifferentiableAt ℝ shift F :=
  ht.good.shift_der.differentiableAt

theorem Window.shift_err (ht : Window F) :
    |shift F + LowChord.Fractions.sl + (Data.g:ℝ)/Ym| ≤ 1/10^51 := by
  obtain ⟨t,h,he⟩ := ht.good.shift_mean
  have hd := Shift.close h Shift.edge
  rw [Shift.edge_ratio,← he] at hd
  rw [show shift F + LowChord.Fractions.sl + (Data.g:ℝ)/Ym =
    shift F - (-LowChord.Fractions.sl - (Data.g:ℝ)/Ym) by ring]
  exact hd.trans (by norm_num)

theorem Window.shift_der_err (ht : Window F) : |deriv shift F| ≤ 1/10^9 := by
  obtain ⟨t,h,he⟩ := ht.good.shift_mean
  rw [ht.good.shift_der.deriv,he]
  exact (LateChord.ArcSize.prod LateChord.ArcSize.m_size
    (Shift.close (Ioo_subset_Icc_self ht.good.right) h)).trans (by norm_num)

#print axioms Window.shift_err
#print axioms Window.shift_der_err
end
end PeakEarly
