import Quartic77.Flow.CCEnergy

/-! # Extension of Flow.CCEnergy down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Energy
noncomputable section
open Center77.Energy
open Quartic77.Fixed Center77.Geom
open Cap77.Geom (prod plus minus pc cc ec n2 sq)
variable {b : Bool} {X t : ℝ}

theorem B_bottom_above (h : |X| ≤ 1/10^4042) (l : 23/100 ≤ t) (v : t ≤ 27/100) :
    B true b X t ≤ 0 :=
  Center77.Energy.B_bottom_above (h.trans (by norm_num)) l v

private theorem d_size : |(Data.d:ℝ)| ≤ 29/100 := by
  rw [abs_of_pos (by linarith only [Chart.d_bounds.1])]
  exact Chart.d_bounds.2.le

private theorem q_size : |(Data.q:ℝ)| ≤ 105/10 := by
  rw [abs_of_pos (by linarith only [Chart.q_bounds.1])]
  exact Chart.q_bounds.2.le

private theorem xi_size : |xi| ≤ 1/200 := by
  have hi : 1/1000 < xi ∧ xi < 1/200 := Quartic77.Fixed.Dyadic.ChordForm.xi_range
  rw [abs_of_pos (by linarith only [hi.1])]
  exact hi.2.le

private theorem near_conics (hx : |X| ≤ 1/10^4042) (ht : |t| ≤ 2/10^12126) :
    9/10 ≤ Z false X t ∧ 1/10 ≤ L false false X t ∧
    |Li false false true X t| ≤ 26/10 ∧ |Li false false false X t| ≤ 7 := by
  have hi : |(point false X t).1| ≤ 6/1000 := (plus xi_size hx).trans (by norm_num)
  have hd : |(point false X t).2| ≤ 291/1000 := by
    simp only [point,sgn,Bool.false_eq_true,if_false,neg_one_mul,← neg_add,abs_neg]
    exact (plus d_size ht).trans (by norm_num)
  have hu : |u false X t| ≤ 12/100 :=
    (minus (prod cc hi) (prod ec hd)).trans (by norm_num)
  have hw : |w false X t| ≤ 28/100 :=
    (plus (prod ec hi) (prod cc hd)).trans (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Qid]
    linarith only [(le_abs_self _).trans (plus (sq hi) (sq hd))]
  · simp only [L,Cap77.Geom.sl,ep,Bool.false_eq_true,if_false,zero_mul,add_zero,Aux.K]
    linarith only [(le_abs_self _).trans (plus (prod pc (sq hu)) (prod q_size (sq hw)))]
  · simp only [Li,Cap77.Geom.li,ep,Bool.false_eq_true,if_false,zero_mul,add_zero]
    exact (prod n2 (plus (prod (prod pc hu) cc) (prod (prod q_size hw) ec))).trans (by norm_num)
  · simp only [Li,Cap77.Geom.li,ep,Bool.false_eq_true,if_false,zero_mul,add_zero]
    exact (prod n2 (plus (prod (prod pc hu) (Cap77.Geom.vi_size false))
      (prod (prod q_size hw) (Cap77.Geom.vj_size false)))).trans (by norm_num)

private theorem near_nominal (hx : |X| ≤ 1/10^4042) (ht : |t| ≤ 2/10^12126) :
    tile false X t ∧ B false false X t ≤ 39/10^4039 := by
  obtain ⟨hq,hk,hkx,hky⟩ := near_conics hx ht
  have h : tile false X t := by
    unfold tile
    rw [← Lid]
    exact (one_div_le_one_div_of_le (by norm_num) G_ten).trans
      ((show (1:ℝ)/10 ≤ 1/10 by norm_num).trans hk)
  have hqgap : Z false 0 0-Z false X t ≤ 1/10^4042 := by
    have hh := plus (plus (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) xi_size) hx) (sq hx))
      (plus (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) d_size) ht) (sq ht))
    simp only [Qid,point,sgn,Bool.false_eq_true,if_false]
    linarith only [(le_abs_self _).trans hh]
  have hkgap : L false false 0 0-L false false X t ≤ 3/10^4042 := by
    have hh := deltaL false false X t 0 0
    simp only [sgn,Bool.false_eq_true,if_false,sub_zero] at hh
    linarith only [hh,(abs_le.mp (prod hx hkx)).1,(abs_le.mp (prod ht hky)).2]
  have hq' : Real.log (Z false 0 0)-Real.log (Z false X t) ≤ 22/10^4039 :=
    (tangent (Zpos h) (Zpos (tile_zero false))).trans
      ((div_le_iff₀ (Zpos h)).mpr (by linarith only [hqgap,hq]))
  have hk' : Real.log (L false false 0 0)-Real.log (L false false X t) ≤ 30/10^4042 :=
    (tangent (Lpos (b:=false) h) (Lpos (b:=false) (tile_zero false))).trans
      ((div_le_iff₀ (Lpos (b:=false) h)).mpr (by linarith only [hkgap,hk]))
  have hm : (Real.log (L false false 0 0)-Real.log (L false false X t))/Chart.m ≤ 17/10^4039 :=
    (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hk',Chart.m_bounds.1])
  refine ⟨h,?_⟩
  have h0 := B0 false
  rw [B,F_eq (tile_zero false)] at h0
  rw [B,F_eq h]
  rw [sub_div] at hm
  linarith only [h0,hq',hm]

theorem B_bottom_below (h : |X| ≤ 1/10^4042) (l : 0 ≤ t) (v : t ≤ 2/10^12126) :
    B false b X t ≤ 4/10^4038 := by
  obtain ⟨ht,hn⟩ := near_nominal h (by rwa [abs_of_nonneg l])
  have hc := B_lip (b:=b) (b':=false) ht ht
  simp only [sub_self,abs_zero,add_zero] at hc
  have he : G^6*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=6) (n:=1) (by decide)
  have hd : 1/G ≤ 1/10^4039 := one_div_le_one_div_of_le (by norm_num) (G_ge 4039 (by decide))
  linarith only [hn,(abs_le.mp hc).2,he,hd]

end
end Center77.Wider.Energy
