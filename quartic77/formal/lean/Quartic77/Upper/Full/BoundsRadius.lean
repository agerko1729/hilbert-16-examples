import Quartic77.Upper.Full.Fit
import Quartic77.Upper.Full.WideGauge

/-! Uniform estimates for the inverse radius before reaching the center. -/
namespace Whole77
open Set Quartic77.Fixed
noncomputable section
set_option autoImplicit false
namespace Radius
variable {C a b : ℝ}

theorem change (hc : C ∈ Ioo 1 11) (ha : a ∈ Icc 0 (84/1000)) (hb : b ∈ Icc 0 (84/1000)) (h : b ≤ a) :
    a-b ≤ energy C b-energy C a ∧ energy C b-energy C a ≤ 2*(a-b) := by
  let v := fun r : ℝ => -1/(1-r)-C/(1-C*r)/Chart.m
  have hd (r : ℝ) (hr : r ∈ Icc 0 (84/1000)) : HasDerivAt (energy C) (v r) r := deriv hc hr
  have hr (r : ℝ) (hs : r ∈ Icc 0 (84/1000)) : -2 ≤ v r ∧ v r ≤ -1 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := conics hc hs
    have hx : 0 < 1-r := by linarith only [h₁]
    have hy : 0 < 1-C*r := by linarith only [h₃]
    have hl : -(3/2:ℝ) ≤ -1/(1-r) := (le_div_iff₀ hx).mpr (by linarith only [h₁])
    have hu : -1/(1-r) ≤ -1 := (div_le_iff₀ hx).mpr (by linarith only [h₂])
    have hh : C/(1-C*r) ≤ 200 := (div_le_iff₀ hy).mpr (by linarith only [hc.2,h₃])
    have hg : C/(1-C*r)/Chart.m ≤ 1/2 := (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hh,Chart.m_bounds.1])
    have hz := div_pos (div_pos (zero_lt_one.trans hc.1) hy) Chart.m_pos
    unfold v
    constructor <;> linarith only [hl,hu,hg,hz]
  have hs : ContinuousOn (energy C) (Icc 0 (84/1000)) := fun r h => (hd r h).continuousAt.continuousWithinAt
  have hg : DifferentiableOn ℝ (energy C) (interior (Icc 0 (84/1000))) :=
    fun r h => (hd r (interior_subset h)).differentiableAt.differentiableWithinAt
  have hm := (convex_Icc (𝕜:=ℝ) (0:ℝ) (84/1000)).mul_sub_le_image_sub_of_le_deriv hs hg
    (fun r h => (hr r (interior_subset h)).1.trans_eq (hd r (interior_subset h)).deriv.symm) b hb a ha h
  have hp := (convex_Icc (𝕜:=ℝ) (0:ℝ) (84/1000)).image_sub_le_mul_sub_of_deriv_le hs hg
    (fun r h => (hd r (interior_subset h)).deriv.le.trans (hr r (interior_subset h)).2) b hb a ha h
  constructor <;> linarith only [hm,hp]

theorem cost (hc : C ∈ Ioo 1 11) (ha : a ∈ Icc 0 (84/1000)) :
    a ≤ - energy C a ∧ - energy C a ≤ 2*a := by
  have hg := change hc ha (by norm_num) ha.1
  simpa only [energy,sub_zero,mul_zero,Real.log_one,zero_div,zero_add,zero_sub] using hg

theorem contract (hc : C ∈ Ioo 1 11) (ha : a∈band) (hb : b∈band) :
    |z C a-z C b| ≤ |a-b| := by
  obtain ⟨⟨ha1,ha2⟩,he⟩ := spec hc ha
  obtain ⟨⟨hb1,hb2⟩,hf⟩ := spec hc hb
  rcases le_total (z C a) (z C b) with hl | hl
  · have h := (change hc ⟨hb1.le,hb2.le⟩ ⟨ha1.le,ha2.le⟩ hl).1
    rw [he,hf] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [h,le_abs_self (a-b)]
  · have h := (change hc ⟨ha1.le,ha2.le⟩ ⟨hb1.le,hb2.le⟩ hl).1
    rw [he,hf] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [h,neg_le_abs (a-b)]

end Radius

structure Safe (h : ℝ) : Prop where
  left : 1/G ≤ h
  right : scale 1402 ≤ -Chart.T-h

namespace Safe
variable {h : ℝ} (hh : Safe h)
include hh

theorem mem : h∈strip := ⟨(one_div_pos.mpr G_pos).trans_le hh.left,by linarith only [hh.right,scale_pos 1402]⟩
theorem band_mem : h∈band := strip_band hh.mem
theorem lam_eq (t : ℝ) : (ang.lam t h)^2*J0=z (ang.C t) h := by
  rw [ang_good.lam_sq t hh.band_mem,ang_J,div_mul_cancel₀ _ J0_pos.ne']
theorem bounds (t : ℝ) : scale 701 ≤ ang.lam t h ∧ ang.lam t h ≤ 2 := by
  have ht := ang_good.C_bounds t
  obtain ⟨⟨hl,hu⟩,he⟩ := Radius.spec ht hh.band_mem
  have hk := (Radius.cost ht ⟨hl.le,hu.le⟩).2
  rw [he,←hh.lam_eq t] at hk
  rw [←hh.lam_eq t] at hu
  have hs := sq_nonneg (ang.lam t h)
  have h₁ := mul_le_mul_of_nonneg_left J0_bounds.1.le hs
  have h₂ := mul_le_mul_of_nonneg_left J0_bounds.2.le hs
  have h₃ : scale 701 * scale 701 = scale 1402 := scale_prod 701 701
  have hp := ang_good.lam_pos t hh.band_mem
  constructor
  · nlinarith only [hh.right,h₃,h₂,hk,hp]
  · nlinarith only [h₁,hu,hp]

end Safe

structure Adjacent (h k : ℝ) : Prop where
  first : Safe h
  second : Safe k
  close : |h-k| ≤ G^2*eps

theorem smallG : 1/G ≤ 1/100 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [G_huge])

theorem separated_scale (n : ℕ) : 100*scale (n+1) ≤ scale n := by
  have hl : (100:ℝ) ≤ G := by linarith only [G_huge]
  have hm := shrink (m:=1) (n:=n) (k:=n+1) (by omega)
  rw [pow_one] at hm
  exact (mul_le_mul_of_nonneg_right hl (scale_pos _).le).trans hm

theorem Adjacent.lam {h k : ℝ} (hm : Adjacent h k) (t : ℝ) : Fit 1 (ang.lam t h) (ang.lam t k) := by
  have hl := hm.first.bounds t
  have hr := hm.second.bounds t
  have hp := (scale_pos 701).trans_le hl.1
  have hq := (scale_pos 701).trans_le hr.1
  have hu := Radius.contract (ang_good.C_bounds t) hm.first.band_mem hm.second.band_mem
  have hv := hu.trans (hm.close.trans (shrink_eps (n:=2402) (by decide)))
  rw [←hm.first.lam_eq t,←hm.second.lam_eq t,show (ang.lam t h)^2*J0-(ang.lam t k)^2*J0 =
    (ang.lam t h-ang.lam t k)*((ang.lam t h+ang.lam t k)*J0) by ring,abs_mul,
    abs_of_pos (mul_pos (add_pos hp hq) J0_pos)] at hv
  have hs : scale 702 ≤ (ang.lam t h + ang.lam t k)*J0 := by
    have hh := mul_le_mul_of_nonneg_left J0_bounds.1.le (add_pos hp hq).le
    have he : 100*scale 702 ≤ scale 701 := separated_scale 701
    linarith only [hh,he,hl.1,hp,hq]
  have hd : |ang.lam t h-ang.lam t k| ≤ gap := by
    apply le_of_mul_le_mul_right _ (scale_pos 702)
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (hv.trans_eq (scale_prod 1700 702).symm)
  refine ⟨?_⟩
  rw [pow_one]
  refine ⟨?_,?_,hd.trans (le_mul_of_one_le_left gap_pos.le G_one)⟩
  · rw [abs_of_pos hp]; linarith only [hl.2,G_ten]
  · rw [abs_of_pos hq]; linarith only [hr.2,G_ten]

end
end Whole77
