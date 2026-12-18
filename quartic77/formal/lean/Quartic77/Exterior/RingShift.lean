import Quartic77.Exterior.RingOuterEnd

/- Adapted from Quartic75.Exterior.ARShiftBase and ARShift. -/

/-! # The endpoint shift at the ellipse on a negative level -/
namespace Ring77
open Quartic77.Fixed Set
open Low77 (epX heightW heightW_der weight_pos powers₁ factor push load z0 z0_eq ratio E0_der)
noncomputable section
set_option autoImplicit false
variable {t F : ℝ} {b j : Bool}

def strip (j : Bool) := Icc (epX j-1/10^30) (epX j+1/10^30)

theorem mem_strip (hf : F ∈ band) (j : Bool) : x true j F ∈ strip j := by
  obtain ⟨hl,hr⟩ := abs_le.mp (hit true j hf).inner_dist
  constructor <;> linarith only [hl,hr]

theorem strip_dist (ht : t ∈ strip j) : |t-epX j| ≤ 1/10^30 :=
  abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

theorem stripF (ht : t ∈ strip j) : Low77.Bounds.Fit (Low77.Bounds.stripI j) t :=
  innerFit (strip_dist ht)

theorem strip_Q (ht : t ∈ strip j) : 1/25 ≤ Q t := by
  have h := (Low77.Bounds.QF (stripF ht)).range 1 25 25 (by cases j <;> decide +kernel)
  simpa only [Int.cast_one,Int.cast_ofNat] using h.1

theorem strip_Qp (ht : t ∈ strip j) : 0 < Q t := lt_of_lt_of_le (by norm_num) (strip_Q ht)

theorem strip_K (ht : t ∈ strip j) : |K t| ≤ 1/10^20 := by
  have hp (i : Bool) : |epX i| ≤ 1 := by
    cases i
    · rw [abs_le]; constructor <;> linarith only [Low77.ep_left.1,Low77.ep_left.2]
    · rw [abs_le]; constructor <;> linarith only [Low77.ep_right.1,Low77.ep_right.2]
  have hd := strip_dist ht
  have hz : |t| ≤ 2 := by linarith only [hd,abs_sub_abs_le_abs_sub t (epX j),hp j]
  have hq (i : Bool) : |t-epX i| ≤ 3 := by linarith only [hz,hp i,abs_sub t (epX i)]
  have ha : |Quartic77.Fixed.Dyadic.Contact.a| ≤ 3 := by
    rw [abs_of_pos Quartic77.Fixed.Dyadic.Contact.a_pos]
    linarith only [Low77.a_range.2]
  rw [Low77.K_split,abs_mul,abs_mul,abs_sub_comm (epX true)]
  cases j
  · exact (mul_le_mul (mul_le_mul ha hd (abs_nonneg _) (by norm_num)) (hq true)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · exact (mul_le_mul (mul_le_mul ha (hq false) (abs_nonneg _) (by norm_num)) hd
      (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem ratio_range (ht : t ∈ strip j) (i : Bool) : 999/1000 ≤ ratio i t ∧ ratio i t ≤ 1001/1000 := by
  let y := z0 i t/Q t
  have hq := strip_Qp ht
  have hc : 1 ≤ C i := by
    cases i
    · exact le_trans (by norm_num) Chart.p_bounds.1.le
    · exact le_trans (by norm_num) Chart.q_bounds.1.le
  have hk : |K t/C i| ≤ 1/10^20 := by
    rw [abs_div,abs_of_pos (Low77.C_pos i)]
    exact (div_le_self (abs_nonneg _) hc).trans (strip_K ht)
  have hy : 99999999/10^8 ≤ y ∧ y ≤ 100000001/10^8 := by
    unfold y z0
    rw [le_div_iff₀ hq,div_le_iff₀ hq]
    constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,strip_Q ht]
  have hp : 0 < y := by linarith only [hy.1]
  have hv : |Real.log y| ≤ 1/10^7 := by
    rw [abs_le]
    have h := Real.log_le_sub_one_of_pos hp
    have h' := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<99999999/10^8)).trans
      (Real.log_le_log (by norm_num) hy.1)
    constructor <;> linarith only [h,h',hy.2]
  have hm : |Chart.m-1| ≤ 3000 := by
    rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
  have hw : |Real.log y*(Chart.m-1)| ≤ (1/10^7)*3000 := by
    rw [abs_mul]
    exact mul_le_mul hv hm (abs_nonneg _) (by norm_num)
  change 999/1000 ≤ y^(Chart.m-1:ℝ) ∧ y^(Chart.m-1:ℝ) ≤ 1001/1000
  rw [Real.rpow_def_of_pos hp]
  have hf := Real.abs_exp_sub_one_le (hw.trans (by norm_num))
  constructor <;> linarith only [hw,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem Hit.weight (hf : Hit b j F t) : heightW t = -weight F := by
  rw [← hf.level]
  change Q t ^ Chart.m * K t = -Real.exp (Chart.m*(Real.log (Q t)+Real.log (K t)/Chart.m))
  rw [Real.rpow_def_of_pos hf.pos,mul_add,mul_div_cancel₀ _ Chart.m_pos.ne',
    Real.exp_add,← Real.log_neg_eq_log (K t),Real.exp_log (neg_pos.mpr hf.neg),mul_comm (Real.log _)]
  ring

private theorem scaled_P (ht : t ∈ strip j) (i : Bool) :
    P i (B i (X i t)) = (Q t)^(Chart.m-2:ℝ)*factor i t := by
  have hq := strip_Qp ht
  have hc : 1 ≤ C i := by
    cases i
    · exact le_trans (by norm_num) Chart.p_bounds.1.le
    · exact le_trans (by norm_num) Chart.q_bounds.1.le
  have hz : 0 < z0 i t := by
    unfold z0
    have hd : K t/C i ≤ 1/10^20 := (div_le_iff₀ (Low77.C_pos i)).mpr
      (by linarith only [le_of_abs_le (strip_K ht),hc])
    linarith only [hd,strip_Q ht]
  have he : (Q t)^(Chart.m-2:ℝ)*Q t*ratio i t = (z0 i t)^(Chart.m-1:ℝ) := by
    rw [← powers₁ hq,ratio,Real.div_rpow hz.le hq.le,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hq _).ne']
  rw [← z0_eq,P,← he,factor]
  ring

theorem E0_push (ht : t ∈ strip j) : HasDerivAt E0 ((Q t)^(Chart.m-2:ℝ)*push t) t := by
  apply (E0_der (strip_Qp ht)).congr_deriv
  rw [scaled_P ht true,scaled_P ht false,push]
  ring

private theorem mean_strip {u v : ℝ} (hu : u ∈ strip j) (hv : v ∈ strip j) (hw : u < v) :
    ∃ t ∈ strip j, (heightW v-heightW u)*push t = (E0 v-E0 u)*load t := by
  have hh : Icc u v ⊆ strip j := ordConnected_Icc.out hu hv
  have hc : ContinuousOn E0 (Icc u v) := fun _ h => (E0_push (hh h)).continuousAt.continuousWithinAt
  have hd : ContinuousOn heightW (Icc u v) :=
    fun _ h => (heightW_der (strip_Qp (hh h))).continuousAt.continuousWithinAt
  obtain ⟨t,h,h'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope E0
    (fun t => (Q t)^(Chart.m-2:ℝ)*push t) hw hc
    (fun _ h => E0_push (hh (Ioo_subset_Icc_self h))) heightW
    (fun t => (Q t)^(Chart.m-2:ℝ)*load t) hd
    (fun _ h => heightW_der (strip_Qp (hh (Ioo_subset_Icc_self h))))
  have ht := hh (Ioo_subset_Icc_self h)
  refine ⟨t,ht,mul_left_cancel₀ (Real.rpow_pos_of_pos (strip_Qp ht) (Chart.m-2)).ne' ?_⟩
  linear_combination h'

theorem shift_mean (hf : F ∈ band) (j : Bool) :
    ∃ t ∈ strip j, shift j F * load t = push t := by
  have hu : epX j ∈ strip j := ⟨by linarith,by linarith⟩
  have hv := mem_strip hf j
  have hu' : heightW (epX j) = 0 := by rw [heightW,show K _ = 0 from EllipseRef77.epX_K j,mul_zero]
  have hv' := (hit true j hf).weight
  have hne : epX j ≠ x true j F := by intro he; rw [he,hv'] at hu'; linarith only [weight_pos F, hu']
  have hh : ∃ t ∈ strip j, weight F*push t = (E0 (epX j)-E0 (x true j F))*load t := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨t,ht,h'⟩ := mean_strip hu hv h
      rw [hv',hu',sub_zero] at h'
      exact ⟨t,ht,by linear_combination -h'⟩
    · obtain ⟨t,ht,h'⟩ := mean_strip hv hu h
      rw [hv',hu'] at h'
      exact ⟨t,ht,by linear_combination h'⟩
  obtain ⟨t,ht,h⟩ := hh
  refine ⟨t,ht,?_⟩
  rw [shift,div_mul_eq_mul_div,div_eq_iff (weight_pos F).ne',mul_comm (push t)]
  exact h.symm


end
end Ring77

/-! # Bounds on the two inner endpoint corrections -/
namespace Ring77
open Quartic77.Fixed Low77.Bounds
open Low77 (push load ratio)
open _root_.Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {j : Bool} {F t : ℝ}

namespace Inner
def KI := intI (-1) 1 (10^20)
def RI := intI 999 1001 1000
def factorI (t a b c d : Box) :=
  let z := subI (QI t) (divI KI d)
  ((QI t).mul RI).mul (((a.add (b.mul z)).add (c.mul (sqI z))).add ((betaI c).mul (sqI z)))
def pushI (t : Box) :=
  let v := (((subI mI (numI 1)).mul (QdI t)).mul (coreI t)).add ((QI t).mul (coredI t))
  subI (v.add ((factorI t a3I a4I a5I qI).mul cI)) ((factorI t a0I a1I a2I pI).mul eI)
def loadI (t : Box) := ((sqI (QI t)).mul (KdI t)).add (((mI.mul (QdI t)).mul (QI t)).mul KI)

theorem KF (h : t ∈ strip j) : Fit KI (K t) := intF _ _ _ (by norm_num)
  (by push_cast; constructor <;> linarith only [(abs_le.mp (strip_K h)).1,(abs_le.mp (strip_K h)).2])
theorem RF (h : t ∈ strip j) (i : Bool) : Fit RI (ratio i t) :=
  intF _ _ _ (by norm_num) (by push_cast; exact ratio_range h i)

theorem pushF (ht : t ∈ strip j) : Fit (pushI (stripI j)) (push t) := by
  have h := stripF ht
  have hu := (QF h).sub ((KF ht).div qF (by decide +kernel))
  have hw := (QF h).sub ((KF ht).div pF (by decide +kernel))
  have u := ((QF h).mul (RF ht true)).mul
    (((a3F.add (a4F.mul hu)).add (a5F.mul hu.sq)).add (betat.mul hu.sq))
  have w := ((QF h).mul (RF ht false)).mul
    (((a0F.add (a1F.mul hw)).add (a2F.mul hw.sq)).add (betaf.mul hw.sq))
  have v := (((mF.sub oneF).mul (QdF h)).mul (coreF h)).add ((QF h).mul (coredF h))
  exact (v.add (u.mul cF)).sub (w.mul eF)

theorem loadF (ht : t ∈ strip j) : Fit (loadI (stripI j)) (load t) := by
  have h := stripF ht
  exact ((QF h).sq.mul (KdF h)).add (((mF.mul (QdF h)).mul (QF h)).mul (KF ht))

end Inner

theorem shift_bounds (hf : F ∈ band) :
    575/10 ≤ shift true F - shift false F ∧ shift true F - shift false F ≤ 605/10 := by
  obtain ⟨u,hu,hu'⟩ := shift_mean hf false
  obtain ⟨v,hv,hv'⟩ := shift_mean hf true
  have ha := Inner.loadF hu
  have hb := (Inner.loadF hv).neg
  have hp : 0 < (Inner.loadI (stripI false)).lo := by decide +kernel
  have hq : 0 < (Inner.loadI (stripI true)).neg.lo := by decide +kernel
  have he : shift false F = push u / load u := (eq_div_iff (ha.pos hp).ne').mpr hu'
  have he' : shift true F = -push v / -load v :=
    (eq_div_iff (hb.pos hq).ne').mpr (by rw [mul_neg,hv'])
  rw [he,he']
  have h := (((Inner.pushF hv).neg.div hb hq).sub ((Inner.pushF hu).div ha hp)).range 575 605 10
    (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

theorem slope_bounds (hf : F ∈ band) :
    64 ≤ shift true F - shift false F + diff true (fun t => (Data.g:ℝ)/Q t) F ∧
    shift true F - shift false F + diff true (fun t => (Data.g:ℝ)/Q t) F ≤ 69 := by
  have h₁ := gF.div (QF (stripF (mem_strip hf true))) (by decide +kernel)
  have h₂ := gF.div (QF (stripF (mem_strip hf false))) (by decide +kernel)
  have h := (h₁.sub h₂).range 70 80 10 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2,(shift_bounds hf).1,(shift_bounds hf).2]



end
end Ring77
