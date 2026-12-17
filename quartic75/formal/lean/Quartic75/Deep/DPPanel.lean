import Quartic75.Deep.DPPanelPoint
import Quartic75.Deep.DPAnchorRoot
import Quartic75.Center.WCDensityRule

/-! # Adding the panel integrals and changing to the true endpoints -/
namespace DeepChord
noncomputable section
open Set MeasureTheory
set_option autoImplicit false
variable {l a b u v tol i j ji jf x₁ x₂ : ℝ} {n m : ℕ} {sym : Bool}

namespace Anchor
variable (h : Anchor l a b u v tol)
local notation "L" => max v (y true l)
include h

private theorem F_at {s : ℝ} (hs : |s| ≤ L) : ContinuousAt (F l) s :=
  ((h.inside_max hs).F_smooth.comp (f:=fun z => (l,z)) s (by fun_prop)).continuousAt

private theorem F_on : ContinuousOn (F l) (Icc (-L) L) :=
  fun _ hs => (h.F_at (abs_le.mpr hs)).continuousWithinAt

theorem both_on (hi : 0 ≤ i) (hj : j ≤ v) : ContinuousOn (both l sym) (Icc i j) := by
  intro t ht
  have hh : |t| ≤ L := by
    rw [abs_of_nonneg (hi.trans ht.1)]
    exact ht.2.trans (hj.trans (le_max_left _ _))
  have hp := h.F_at hh
  have hn := h.F_at (show |-t| ≤ L by rwa [abs_neg])
  cases sym
  · exact hp.continuousWithinAt
  · exact (hp.add (hn.comp (f:=fun z => -z) continuousAt_id.neg)).continuousWithinAt

private theorem split :
    (∫ s in 0..u, both l true s) + (∫ s in u..v, both l false s) =
      ∫ s in -u..v, F l s := by
  have hu : 0 ≤ u := by linarith only [h.lower.1]
  have hv : u ≤ v := by linarith only [h.lower.2,h.upper.1]
  have hw := le_max_left v (y true l)
  have hc : ContinuousOn (F l) (Icc (-u) v) := h.F_on.mono
    (Icc_subset_Icc (by linarith only [hv,hw]) hw)
  have ha := hc.mono (Icc_subset_Icc (neg_nonpos.mpr hu) hv)
  have hb : ContinuousOn (fun s => F l (-s)) (Icc 0 u) :=
    hc.comp continuousOn_id.neg (fun _ hs => ⟨neg_le_neg hs.2,(neg_nonpos.mpr hs.1).trans (hu.trans hv)⟩)
  have hi : IntervalIntegrable (F l) volume (-u) 0 :=
    (hc.mono (Icc_subset_Icc le_rfl (hu.trans hv))).intervalIntegrable_of_Icc (neg_nonpos.mpr hu)
  have hj : IntervalIntegrable (F l) volume u v :=
    (hc.mono (Icc_subset_Icc ((neg_nonpos.mpr hu).trans hu) le_rfl)).intervalIntegrable_of_Icc hv
  change (∫ s in 0..u, F l s + F l (-s)) + (∫ s in u..v, F l s) = _
  rw [intervalIntegral.integral_add (ha.intervalIntegrable_of_Icc hu)
    (hb.intervalIntegrable_of_Icc hu),intervalIntegral.integral_comp_neg,neg_zero,
    add_comm (∫ s in 0..u, F l s),intervalIntegral.integral_add_adjacent_intervals hi
    (ha.intervalIntegrable_of_Icc hu),intervalIntegral.integral_add_adjacent_intervals
    (hi.trans (ha.intervalIntegrable_of_Icc hu)) hj]

private theorem shift : |(∫ s in -u..v, F l s) - arc l| ≤ 6*10^10*tol := by
  have hgu := h.good.lower
  have hgv := h.good.order
  have hv := le_max_left v (y true l)
  have hy := le_max_right v (y true l)
  have hu' : -u ∈ Icc (-L) L := by constructor <;> linarith only [h.lower.1,h.lower.2,h.upper.1,hv]
  have hv' : v ∈ Icc (-L) L := ⟨by linarith only [h.upper.1,hv],hv⟩
  have hy' : y true l ∈ Icc (-L) L := ⟨by linarith only [hgu,hgv,hy],hy⟩
  have hx' : -(y false l) ∈ Icc (-L) L := by constructor <;> linarith only [hgu,hgv,hy]
  have int {x z : ℝ} (hx : x ∈ Icc (-L) L) (hz : z ∈ Icc (-L) L) :
      IntervalIntegrable (F l) volume x z :=
    (h.F_on.mono (ordConnected_Icc.uIcc_subset hx hz)).intervalIntegrable
  have size {x z : ℝ} (hx : x ∈ Icc (-L) L) (hz : z ∈ Icc (-L) L) :
      |∫ t in x..z, F l t| ≤ 3*10^5*|z-x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=F l) fun _ ht =>
      (h.inside_max (abs_le.mpr (ordConnected_Icc.uIcc_subset hx hz (uIoc_subset_uIcc ht)))).F_small
  have hu := size hu' hx'
  rw [show -(y false l)-(-u) = u-y false l by ring] at hu
  unfold arc
  rw [← intervalIntegral.integral_add_adjacent_intervals (int hu' hx') (int hx' hv'),
    ← intervalIntegral.integral_add_adjacent_intervals (int hx' hy') (int hy' hv'),
    show ∀ x y z : ℝ, x+(y+z)-y = x+z by intros; ring]
  exact (abs_add_le _ _).trans (by linarith only [hu,size hy' hv',h.u_close,h.v_close])

end Anchor

/-- The error charged per panel is small. The larger coefficient
    multiplies the total length, independently of the partition. -/
theorem asum_error (p : ASum l tol sym n i j ji jf x₁) (h : Anchor l a b u v tol)
    (hi : 0 ≤ i) (hj : j ≤ v) (hbudget : |ji-J i|+(n:ℝ)*8*jtol l tol ≤ tol) :
    |(∫ s in i..j, both l sym s)-x₁| ≤ (n:ℝ)*8*tol + (j-i)*(16*10^9*tol) := by
  have hv : v < 55/100 := by linarith only [h.upper.2]
  have ht := jtol_nn (l:=l) h.tol_pos.le
  induction p with
  | @one i j ji jf pj pv pw pr p =>
    have he (t : ℝ) (hs : t ∈ Icc (-1:ℝ) 1) :
        |pr t - d i j * both l sym (X i j t)| ≤ 4*tol+d i j*(16*10^9*tol) := by
      have hx := X_mem p.le hs
      have hx' : |X i j t| ≤ v := by rw [abs_of_nonneg (hi.trans hx.1)]; exact hx.2.trans hj
      have hz := arcPanel_j_error p hi (hj.trans_lt hv) h.tol_pos.le hs
      simp only [Nat.cast_one] at hbudget
      exact arcPanel_point_error p hs (h.inside hx') (by linarith only [hz,hbudget,ht]) h.tol_pos.le
    exact (WideChord.panel_error p.le p.cr (h.both_on hi hj) he).trans_eq (by
      unfold d
      push_cast
      ring)
  | @add n m i j c ji jc jf w z p q ih ih' =>
    have h₁ := q.le.trans hj
    have h₂ := hi.trans p.le
    rw [Nat.cast_add] at hbudget ⊢
    have hp := ih hi h₁ (by
      linarith only [hbudget,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht])
    have hq := ih' h₂ hj (by linarith only [hbudget,asum_j_error p hi (h₁.trans_lt hv) h.tol_pos.le])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((h.both_on (sym:=sym) hi h₁).intervalIntegrable_of_Icc p.le)
      ((h.both_on (sym:=sym) h₂ hj).intervalIntegrable_of_Icc q.le),add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add hp hq)).trans_eq (by ring)

theorem panel_error {ja jb : ℝ}
    (p : ASum l tol true n 0 u 1 ja x₁) (q : ASum l tol false m u v ja jb x₂)
    (hc : n+m ≤ 1000) (h : Anchor l a b u v tol) :
    |x₁+x₂-arc l| ≤ 10^11*tol := by
  have ht := h.tol_pos.le
  have hj : 0 ≤ jtol l tol := jtol_nn ht
  have hw : jtol l tol ≤ tol/100000 := by
    unfold jtol
    linarith only [mul_le_mul_of_nonneg_right h.scale.le ht,ht]
  have hc' : (n:ℝ)+(m:ℝ) ≤ 1000 := by exact_mod_cast hc
  have he : |1-J 0|+((n:ℝ)+(m:ℝ))*8*jtol l tol ≤ tol := by
    rw [show J 0 = 1 by simp [J],sub_self,abs_zero]
    linarith only [mul_le_mul_of_nonneg_right hc' hj,hw,ht]
  have hp := asum_error p h le_rfl q.le (by
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj])
  have hq := asum_error q h p.le le_rfl (by
    have hp' := asum_j_error p le_rfl (show u < 55/100 by linarith only [h.lower.2]) ht
    linarith only [hp',he])
  have ha := Cap75.Geom.plus hp hq
  rw [← add_sub_add_comm,h.split,abs_sub_comm] at ha
  exact (abs_sub_le (x₁+x₂) (∫ s in -u..v, F l s) (arc l)).trans
    (by linarith only [ha,h.shift,mul_le_mul_of_nonneg_right hc' ht,
      mul_le_mul_of_nonneg_right h.upper.2.le ht,ht])

#print axioms panel_error
end
end DeepChord
