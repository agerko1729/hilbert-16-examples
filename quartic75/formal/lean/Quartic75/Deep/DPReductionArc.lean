import Quartic75.Late.LLReductionBase
import Quartic75.Deep.DPArcRad
import Quartic75.Deep.DPGeometry

/-!
# A signed arc parameter through the turn U = 0

The arc parameter is negative to the left of the turn. The increasing
parameter gives the level contribution from left to right. The reduced
potential with the opposite sign gives the density in the test.
-/

namespace DeepChord
open Quartic75 Dyadic Set Filter MeasureTheory
open Dyadic.ChordForm (wallU wallW height delta)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}

namespace Reduction
export LateChord.Reduction (reduced cont along)

theorem conics (ht : Inside l s) :
    Aux.Q (U l s) (W l s) = z l s ∧ Aux.K (U l s) (W l s) = k l s := by
  have hd := ChordForm.delta_pos.ne'
  unfold Aux.Q Aux.K
  rw [ht.U_sq,ht.W_sq]
  constructor <;> field_simp <;> unfold delta <;> ring

theorem level (ht : Inside l s) : height (U l s) (W l s) = Chart.T - h l := by
  have hr : 0 < r l := lt_trans (by norm_num) ht.turn.1
  have hs : 0 < 1-s^2 := pos_of_mul_pos_right ht.z_pos hr.le
  rw [height,(conics ht).1,(conics ht).2,z,k,
    Real.log_mul hr.ne' hs.ne',Real.log_div (tau_pos l).ne' (J_pos s).ne',tau,J,
    Real.log_exp,Real.log_exp,h]
  have hm := Chart.m_pos.ne'
  field_simp
  ring

theorem on_arc (ht : Good l) (hs : s ∈ Icc (-(y false l)) (y true l)) : Inside l s :=
  ht.inside (abs_le.mpr ⟨(neg_le_neg ht.order.le).trans hs.1,hs.2⟩)

theorem endpoints (ht : Good l) (i : Bool) :
    z l (endS i l) = Q (x i l) ∧ k l (endS i l) = K (x i l) := by
  have he : (endS i l)^2 = (y i l)^2 := by cases i <;> simp [endS]
  exact ⟨(show z l (endS i l) = z l (y i l) by rw [z,z,he]).trans (ht.z_end i),
    (show k l (endS i l) = k l (y i l) by rw [k,k,J,J,he]).trans (ht.k_end i)⟩

private theorem end_mem (ht : Good l) (i : Bool) : Inside l (endS i l) := by
  have ha : -y false l ≤ y true l := by linarith only [ht.lower,ht.order]
  cases i
  · exact on_arc ht ⟨le_rfl,ha⟩
  · exact on_arc ht ⟨ha,le_rfl⟩

end Reduction

/-- Both square roots recover the rotated wall point, including the
    negative U branch at the left end. -/
theorem arc_end (ht : Good l) (i : Bool) :
    U l (endS i l) = wallU (x i l) ∧ W l (endS i l) = wallW (x i l) := by
  have hpos : Inside l (endS i l) := Reduction.end_mem ht i
  obtain ⟨hq,hk⟩ := Reduction.conics hpos
  rw [(Reduction.endpoints ht i).1] at hq
  rw [(Reduction.endpoints ht i).2] at hk
  change Aux.Q _ _ = Aux.Q (wallU (x i l)) (wallW (x i l)) at hq
  change Aux.K _ _ = Aux.K (wallU (x i l)) (wallW (x i l)) at hk
  obtain ⟨hu,hw⟩ := ChordForm.conic_differences hq
  rw [hk,sub_self] at hu hw
  have hu' := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ChordForm.delta_pos.ne')
  have hw' := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left
    (neg_ne_zero.mpr ChordForm.delta_pos.ne'))
  constructor
  · cases i
    · have hL : U l (endS false l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      nlinarith only [hu',hL,ht.wallU_L]
    · have hR : 0 ≤ U l (endS true l) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hu',hR,ht.wallU_R]
  · have hW : W l (endS i l) ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
    nlinarith only [hw',hW,ht.wallW_neg i]

namespace Reduction

def prim (l s : ℝ) := tau l * reduced (Chart.T-h l) (U l s) (W l s)

theorem prim_deriv (ht : Good l) (hs : s ∈ Ioo (-(y false l)) (y true l)) :
    HasDerivAt (prim l) (F l s) s := by
  have hh := on_arc ht (Ioo_subset_Icc_self hs)
  have hu := hh.U_diff.hasDerivAt
  have hw := hh.W_diff.hasDerivAt
  obtain ⟨eq,ek⟩ := conics hh
  have hq : 0 < Aux.Q (U l s) (W l s) := eq.symm ▸ hh.z_pos
  have hk : 0 < Aux.K (U l s) (W l s) := ek.symm ▸ hh.k_pos
  have hn : ∀ᶠ t in 𝓝 s, Inside l t :=
    Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) (fun _ h' => on_arc ht h')
  have hd := (ChordForm.height_deriv hu hw hq.ne' hk.ne').unique
    ((hasDerivAt_const s (Chart.T-h l)).congr_of_eventuallyEq
      (hn.mono (fun _ h' => level h')))
  have hz : HasDerivAt (z l) (-2*r l*s) s := by
    apply ((((hasDerivAt_id' s).pow 2).const_sub 1).const_mul (r l)).congr_deriv
    ring
  have hdz := (ChordForm.Q_deriv hu hw).unique
    (hz.congr_of_eventuallyEq (hn.mono (fun _ h' => (conics h').1)))
  apply ((along hu hw hq hk (level hh) hd).const_mul (tau l)).congr_deriv
  rw [eq,ek,hdz,k,F]
  have hz' := hh.z_pos.ne'
  have ht' := (tau_pos l).ne'
  have hj := (J_pos s).ne'
  field_simp
  ring

theorem integral (ht : Good l) : arc l = prim l (endS true l) - prim l (endS false l) := by
  have hle : -y false l ≤ y true l := by linarith only [ht.lower,ht.order]
  have hc : ContinuousOn (prim l) (Icc (-(y false l)) (y true l)) := by
    intro s hs
    have hi := on_arc ht hs
    obtain ⟨hq,hk⟩ := conics hi
    exact (continuousAt_const.mul (cont hi.U_diff.continuousAt hi.W_diff.continuousAt
      (hq.symm ▸ hi.z_pos) (hk.symm ▸ hi.k_pos))).continuousWithinAt
  have hF : ContinuousOn (F l) (Icc (-(y false l)) (y true l)) := by
    intro s hs
    exact ((on_arc ht hs).F_smooth.continuousAt.comp
      (f:=fun t => (l,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc (fun _ hs => prim_deriv ht hs)
    (hF.intervalIntegrable_of_Icc hle)

end Reduction
#print axioms arc_end
#print axioms Reduction.integral
end
end DeepChord


