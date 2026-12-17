import Quartic75.Center.CCEnergyCtrl

/-!
# Lower deficit at the inner radius

Separate tangent estimates for the two logarithms bound the
change from the contact. The nominal quadratic conic needs an
upper bound on its horizontal slope only on this small rectangle.
-/
namespace Center75.Energy
noncomputable section
open Quartic75 Center75.Geom
open Cap75.Geom (prod plus minus pc cc ec n2 sq)
variable {b : Bool} {X t : ℝ}

private theorem d_size : |(Data.d:ℝ)| ≤ 258/1000 := by
  rw [abs_of_pos (by linarith only [Chart.d_bounds.1])]
  exact Chart.d_bounds.2.le

private theorem q_size : |(Data.q:ℝ)| ≤ 1254/100 := by
  rw [abs_of_pos (by linarith only [Chart.q_bounds.1])]
  exact Chart.q_bounds.2.le

private theorem xi_size : |xi| ≤ 1/200 := by
  have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
  rw [abs_of_pos (by linarith only [hi.1])]
  exact hi.2.le

private theorem near_conics (hx : |X| ≤ 1/100) (ht : |t| ≤ 2/10^6) :
    92/100 ≤ Z false X t ∧ 21/100 ≤ L false false X t ∧
    |Li false false true X t| ≤ 26/10 ∧ |Li false false false X t| ≤ 7 := by
  have hi : |(point false X t).1| ≤ 15/1000 := (plus xi_size hx).trans (by norm_num)
  have hd : |(point false X t).2| ≤ 258002/10^6 := by
    simp only [point,sgn,Bool.false_eq_true,if_false,neg_one_mul,← neg_add,abs_neg]
    exact (plus d_size ht).trans (by norm_num)
  have hu : |u false X t| ≤ 11/100 :=
    (minus (prod cc hi) (prod ec hd)).trans (by norm_num)
  have hw : |w false X t| ≤ 2481/10000 :=
    (plus (prod ec hi) (prod cc hd)).trans (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Qid]
    linarith only [(le_abs_self _).trans (plus (sq hi) (sq hd))]
  · simp only [L,Cap75.Geom.sl,ep,Bool.false_eq_true,if_false,zero_mul,add_zero,Aux.K]
    linarith only [(le_abs_self _).trans (plus (prod pc (sq hu)) (prod q_size (sq hw)))]
  · simp only [Li,Cap75.Geom.li,ep,Bool.false_eq_true,if_false,zero_mul,add_zero]
    exact (prod n2 (plus (prod (prod pc hu) cc) (prod (prod q_size hw) ec))).trans (by norm_num)
  · exact Cap75.Geom.li_size hu (hw.trans (by norm_num)) (Cap75.Geom.ep_size false) false

private theorem near_nominal (hx : |X| ≤ 1/100) (ht : |t| ≤ 2/10^6) :
    tile false X t ∧ B false false X t ≤ 39/10^5 := by
  obtain ⟨hq,hk,hkx,hky⟩ := near_conics hx ht
  have h : tile false X t := by
    unfold tile
    rw [← Lid]
    exact (one_div_le_one_div_of_le (by norm_num) G_ten).trans
      ((show (1:ℝ)/10 ≤ 21/100 by norm_num).trans hk)
  have hqgap : Z false 0 0-Z false X t ≤ 202/10^6 := by
    have hh := plus (plus (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) xi_size) hx) (sq hx))
      (plus (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) d_size) ht) (sq ht))
    simp only [Qid,point,sgn,Bool.false_eq_true,if_false]
    linarith only [(le_abs_self _).trans hh]
  have hkgap : L false false 0 0-L false false X t ≤ 261/10000 := by
    have hh := deltaL false false X t 0 0
    simp only [sgn,Bool.false_eq_true,if_false,sub_zero] at hh
    linarith only [hh,(abs_le.mp (prod hx hkx)).1,(abs_le.mp (prod ht hky)).2]
  have hq' : Real.log (Z false 0 0)-Real.log (Z false X t) ≤ 22/10^5 :=
    (tangent (Zpos h) (Zpos (tile_zero false))).trans
      ((div_le_iff₀ (Zpos h)).mpr (by linarith only [hqgap,hq]))
  have hk' : Real.log (L false false 0 0)-Real.log (L false false X t) ≤ 1245/10000 :=
    (tangent (Lpos (b:=false) h) (Lpos (b:=false) (tile_zero false))).trans
      ((div_le_iff₀ (Lpos (b:=false) h)).mpr (by linarith only [hkgap,hk]))
  have hm : (Real.log (L false false 0 0)-Real.log (L false false X t))/Chart.m ≤ 17/10^5 :=
    (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hk',Chart.m_bounds.1])
  refine ⟨h,?_⟩
  have h0 := B0 false
  rw [B,F_eq (tile_zero false)] at h0
  rw [B,F_eq h]
  rw [sub_div] at hm
  linarith only [h0,hq',hm]

theorem B_bottom_below (h : |X| ≤ 1/100) (l : 0 ≤ t) (v : t ≤ 2/10^6) :
    B false b X t ≤ 4/10000 := by
  obtain ⟨ht,hn⟩ := near_nominal h (by rwa [abs_of_nonneg l])
  have hc := B_lip (b:=b) (b':=false) ht ht
  simp only [sub_self,abs_zero,add_zero] at hc
  have he : G^6*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=6) (n:=1) (by decide)
  have hd : 1/G ≤ 1/10^5 := one_div_le_one_div_of_le (by norm_num) (G_ge 5 (by decide))
  linarith only [hn,(abs_le.mp hc).2,he,hd]

#print axioms B_bottom_above
#print axioms B_bottom_below
end
end Center75.Energy
