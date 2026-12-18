import Quartic77.Full.FORadiusBand
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Joint smoothness of the squared radius -/
namespace Full77.Radius
open Quartic77.Fixed Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {C h : ℝ}

theorem smooth (hc : C ∈ Ioo 1 11) (hh : h ∈ band) :
    ContDiffAt ℝ 4 (uncurry z) (C,h) := by
  let r := z C h
  let p := (C,h)
  let f := fun x : (ℝ × ℝ) × ℝ => energy x.1.1 x.2 - (Chart.T+x.1.2)
  have hr := spec hc hh
  have hk := conics hc (Ioo_subset_Icc_self hr.1)
  have hq : 0 < 1-r := lt_trans (by norm_num) hk.1
  have hy : 0 < 1-C*r := lt_trans (by norm_num) hk.2.2.1
  have hf : ContDiffAt ℝ 4 f (p,r) :=
    (((contDiffAt_const.sub contDiffAt_snd).log hq.ne').add
      (((contDiffAt_const.sub (contDiffAt_fst.fst.mul contDiffAt_snd)).log hy.ne').div_const Chart.m)).sub
      (contDiffAt_const.add contDiffAt_fst.snd)
  have pn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p r)
    have hd := ((deriv hc (Ioo_subset_Icc_self hr.1)).sub_const (Chart.T+h)).hasFDerivAt_equiv
      (negative hc (Ioo_subset_Icc_self hr.1)).ne
    exact ⟨_,hd.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 4 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = r := hf.implicitFunction_apply_self pn hinv
  have hu : radii ∈ 𝓝 (g p) := by rw [eg]; exact isOpen_Ioo.mem_nhds hr.1
  apply hg.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually hu,
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hc),
    continuousAt_snd.eventually (show band ∈ 𝓝 h from isOpen_Ioo.mem_nhds hh),
    hf.eventually_apply_implicitFunction pn hinv] with t ht ha hb he
  apply unique ha hb ht
  change energy t.1 (g t) - (Chart.T+t.2) = energy C (z C h) - (Chart.T+h) at he
  rw [hr.2,sub_self,sub_eq_zero] at he
  exact he

#print axioms smooth
end
end Full77.Radius
