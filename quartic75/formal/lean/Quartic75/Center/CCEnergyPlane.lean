import Quartic75.Center.CCEnergyDiff
import Quartic75.Flow.UMEnergyHeight

/-!
# Supporting planes for the two central deficits

The tangent estimate for a logarithm applies separately to both
conics. Two points with nonpositive nominal deficit on the
vertical through the contact suffice for all intermediate offsets.
-/
namespace Center75.Energy
noncomputable section
open Quartic75 Center75.Geom
open Cap75.Geom (plus sq)
variable {j b : Bool} {X t Y s : ℝ}

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y-Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

private theorem deltaZ (j : Bool) (X t Y s : ℝ) :
    Z j Y s-Z j X t = -(X-Y)*Zi j true X t - (t-s)*sgn j*Zi j false X t -
      ((X-Y)^2+(sgn j*(t-s))^2) := by
  simp only [Qid,Zi,u,w,Cap75.Geom.zi_true,Cap75.Geom.zi_false,point]
  ring

theorem deltaL (j b : Bool) (X t Y s : ℝ) :
    L j b Y s-L j b X t ≤ -(X-Y)*Li j b true X t - (t-s)*sgn j*Li j b false X t := by
  have eq : L j b Y s-L j b X t =
      -(X-Y)*Li j b true X t - (t-s)*sgn j*Li j b false X t -
      ((Data.p:ℝ)*(u j Y s-u j X t)^2 + (Data.q:ℝ)*(w j Y s-w j X t)^2) := by
    simp only [L,Li,u,w,point,Aux.U,Aux.W,Cap75.Geom.sl,Cap75.Geom.li,Cap75.Geom.vi,
      Cap75.Geom.vj,Aux.K,Aux.dK,Aux.shift,if_true,Bool.false_eq_true,if_false]
    ring
  have hp : (0:ℝ) ≤ Data.p := by linarith only [Chart.p_bounds.1]
  have hq : (0:ℝ) ≤ Data.q := by linarith only [Chart.q_bounds.1]
  rw [eq]
  exact sub_le_self _ (by positivity)

theorem support (h : tile j X t) (h' : tile j Y s) :
    B j b X t - B j b Y s ≤ (X-Y)*d1 (B j b) X t + (t-s)*d2 (B j b) X t := by
  have hz := tangent (Zpos h) (Zpos h')
  rw [deltaZ] at hz
  have hz' : Real.log (Z j Y s)-Real.log (Z j X t) ≤
      (-(X-Y)*Zi j true X t - (t-s)*sgn j*Zi j false X t)/Z j X t :=
    hz.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Zpos h).le)
  have hl := tangent (Lpos (b:=b) h) (Lpos (b:=b) h')
  have hl' := div_le_div_of_nonneg_right
    (hl.trans (div_le_div_of_nonneg_right (deltaL j b X t Y s) (Lpos (b:=b) h).le))
    Chart.m_pos.le
  change _ ≤ (X-Y)*D true (B j b) X t + (t-s)*D false (B j b) X t
  rw [D_B_tile h,D_B_tile h,grad,grad,Cap75.Geom.nu_eq,B,B,F_eq h,F_eq h']
  simp only [tau,if_true,Bool.false_eq_true,if_false]
  convert add_le_add hz' hl' using 1 <;> ring

theorem B_wall (h : tile j X 0) : 0 ≤ B j false X 0 := by
  have ⟨hq,hk,hf⟩ := unclip h
  simp only [point,mul_zero,add_zero] at hq hk hf
  have hh := Dyadic.Contact.majorant Dyadic.Contact.xi_Q Dyadic.Contact.xi_K
    Dyadic.Contact.xi_stationary hq hk
  have hp : 0 < 1/Dyadic.Contact.Q xi +
      Dyadic.Contact.a/(Dyadic.Contact.K xi * Chart.m) :=
    add_pos (one_div_pos.mpr Dyadic.Contact.xi_Q)
      (div_pos Dyadic.Contact.a_pos (mul_pos Dyadic.Contact.xi_K Chart.m_pos))
  rw [Dyadic.Contact.xi_height] at hh
  rw [B,hf,sub_nonneg]
  exact hh.trans (sub_le_self _ (mul_nonneg (sq_nonneg _) hp.le))

private theorem log_floor {x s : ℝ} (hs : 0 < s) (h : s ≤ x) :
    1-1/s ≤ Real.log x := by
  have hp := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  simp only [one_div,Real.log_inv] at hp ⊢
  linarith only [hp,Real.log_le_log hs h]

theorem B_core (hx : |(point j X t).1| ≤ 2/100) (hy : |(point j X t).2| ≤ 18/100) :
    tile j X t ∧ B j b X t ≤ 0 := by
  have hq : 96/100 ≤ Z j X t := by
    rw [Qid]
    linarith only [(le_abs_self _).trans (plus (sq hx) (sq hy))]
  have hk0 : 48/100 ≤ Aux.K (u j X t) (w j X t) := by
    have hp := mul_le_mul_of_nonneg_right
      (show (Data.p:ℝ) ≤ 13 by linarith only [Chart.p_bounds.2]) (sq_nonneg (u j X t))
    have hh := mul_le_mul_of_nonneg_right
      (show (Data.q:ℝ) ≤ 13 by linarith only [Chart.q_bounds.2]) (sq_nonneg (w j X t))
    unfold Z Aux.Q at hq
    unfold Aux.K
    linarith only [hp,hh,hq]
  have hg : 1/G ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) G_ten
  have ht : tile j X t := hg.trans (le_trans (by norm_num) hk0)
  have hk : 4/10 ≤ L j b X t := by
    have hh := perturbation (j:=j) (b:=b) ((coords ht).1.trans (by norm_num))
      ((coords ht).2.trans (by norm_num))
    unfold L Cap75.Geom.sl
    linarith only [hk0,(abs_le.mp hh).1,hg,show 1/(2*G)=(1/G)/2 by ring]
  have hk' : -3/1000 ≤ Real.log (L j b X t)/Chart.m := by
    apply (le_div_iff₀ Chart.m_pos).mpr
    linarith only [log_floor (by norm_num) hk,Chart.m_bounds.1]
  refine ⟨ht,?_⟩
  rw [B,F_eq ht]
  linarith only [Cap75.Upper.Energy.T_ceiling,log_floor (by norm_num) hq,hk']

theorem B_bottom_above (h : |X| ≤ 1/100) (l : 23/100 ≤ t) (v : t ≤ 27/100) :
    B true b X t ≤ 0 := by
  have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
  have hx : |(point true X t).1| ≤ 2/100 := by
    simp only [point,abs_le]
    constructor <;> linarith only [hi.1,hi.2,(abs_le.mp h).1,(abs_le.mp h).2]
  have hy : |(point true X t).2| ≤ 18/100 := by
    simp only [point,sgn,if_true,abs_le]
    constructor <;> linarith only [l,v,Chart.d_bounds.1,Chart.d_bounds.2]
  exact (B_core hx hy).2

private theorem far (j : Bool) :
    tile j 0 (sgn j*(43/100)) ∧ B j false 0 (sgn j*(43/100)) ≤ 0 := by
  apply B_core
  · have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
    simp only [point,abs_le]
    constructor <;> linarith only [hi.1,hi.2]
  · cases j <;> simp only [point,sgn,if_true,Bool.false_eq_true,if_false,abs_le] <;>
      constructor <;> linarith only [Chart.d_bounds.1,Chart.d_bounds.2]

theorem B_support (ht : tile j X t) {u : ℝ}
    (hu0 : 0 ≤ sgn j*u) (hu1 : sgn j*u ≤ 43/100) :
    B j false X t ≤ X*d1 (B j false) X t + (t-u)*d2 (B j false) X t := by
  have base {v : ℝ} (ht' : tile j 0 v) (hneg : B j false 0 v ≤ 0) :
      B j false X t ≤ X*d1 (B j false) X t + (t-v)*d2 (B j false) X t := by
    have gap := support (b:=false) ht ht'
    rw [sub_zero] at gap
    linarith only [gap,hneg]
  have he : (sgn j*u)*(sgn j*d2 (B j false) X t) = u*d2 (B j false) X t := by
    cases j <;> simp [sgn]
  rcases le_total (sgn j*d2 (B j false) X t) 0 with hl|hr
  · linarith only [base (tile_zero j) (B0 j).le,he,mul_nonpos_of_nonneg_of_nonpos hu0 hl]
  · linarith only [base (far j).1 (far j).2,he,mul_le_mul_of_nonneg_right hu1 hr]

#print axioms B_support
#print axioms B_wall
end
end Center75.Energy
