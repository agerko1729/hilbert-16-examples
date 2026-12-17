import Quartic75.Center.CCData
import Quartic75.Flow.LMEnergyData

/-! # Domain of the two central charts -/
namespace Center75
noncomputable section
open Quartic75
set_option autoImplicit false
variable {j b : Bool} {X t : ℝ}

theorem tile_zero (j : Bool) : tile j 0 0 := by
  have h := (Cap75.Geom.conic_range (b:=false) (X:=0) (t:=0)
    (by norm_num [Cap75.tile])).2.2.1
  simp only [Cap75.Geom.L,Cap75.Geom.u,Cap75.Geom.w,Cap75.Geom.sl,Cap75.point,
    ep,Bool.false_eq_true,if_false,mul_zero,add_zero,sub_zero,zero_mul] at h
  simp only [tile,point,mul_zero,add_zero]
  exact (one_div_le_one_div_of_le (by norm_num) G_ten).trans
    ((show (1:ℝ)/10 ≤ 15/100 by norm_num).trans h)

namespace Geom
def u (j : Bool) (X t : ℝ) := Aux.U (point j X t).1 (point j X t).2
def w (j : Bool) (X t : ℝ) := Aux.W (point j X t).1 (point j X t).2
def Z (j : Bool) (X t : ℝ) := Aux.Q (u j X t) (w j X t)
def L (j b : Bool) (X t : ℝ) := Cap75.Geom.sl (u j X t) (w j X t) (ep b)
def Zi (j i : Bool) (X t : ℝ) := Cap75.Geom.zi i (u j X t) (w j X t)
def Li (j b i : Bool) (X t : ℝ) := Cap75.Geom.li i (u j X t) (w j X t) (ep b)

theorem Qid (j : Bool) (X t : ℝ) : Z j X t = 1 - (point j X t).1^2 - (point j X t).2^2 :=
  Chart.Q_formula _ _

theorem Lid (j : Bool) (X t : ℝ) : L j false X t = Chart.K (point j X t).1 (point j X t).2 := by
  simp only [L,Cap75.Geom.sl,ep,Bool.false_eq_true,if_false,zero_mul,add_zero]
  rfl

private theorem p_lower : (102/100:ℝ) ≤ Data.p := by
  have hp : (102/100:ℚ) ≤ Data.p := by linarith only [Data.p_bounds.1]
  have hr := (Rat.cast_le (K:=ℝ)).mpr hp
  push_cast at hr
  exact hr

theorem ellipse (h : tile j X t) :
    102/100*u j X t^2 + 12*w j X t^2 ≤ 1 := by
  have hp := mul_le_mul_of_nonneg_right p_lower (sq_nonneg (u j X t))
  have hq := mul_le_mul_of_nonneg_right Chart.q_bounds.1.le (sq_nonneg (w j X t))
  have hk := (one_div_pos.mpr G_pos).le.trans h
  change 0 ≤ Aux.K (u j X t) (w j X t) at hk
  unfold Aux.K at hk
  linarith only [hp,hq,hk,sq_nonneg (w j X t)]

theorem Z_lower (h : tile j X t) : 1/100 ≤ Z j X t := by
  unfold Z Aux.Q
  linarith only [ellipse h,sq_nonneg (w j X t)]

theorem Zpos (h : tile j X t) : 0 < Z j X t := lt_of_lt_of_le (by norm_num) (Z_lower h)

end Geom
open Geom

theorem tile_pos (h : tile j X t) :
    0 < Chart.Q (point j X t).1 (point j X t).2 ∧
    0 < Chart.K (point j X t).1 (point j X t).2 :=
  ⟨Zpos h,lt_of_lt_of_le (one_div_pos.mpr G_pos) h⟩

theorem y_abs (h : tile j X t) : |(point j X t).2| ≤ 46/100 := by
  have he : (point j X t).2 = (Data.c:ℝ)*w j X t - (Data.e:ℝ)*u j X t := by
    unfold u w Aux.U Aux.W
    linear_combination -(point j X t).2*Chart.unit_rotation
  have hh : |(point j X t).2| ≤ 94/100*|w j X t|+37/100*|u j X t| := by
    rw [he]
    exact Cap75.Geom.minus (Cap75.Geom.prod Cap75.Geom.cc (le_refl _))
      (Cap75.Geom.prod Cap75.Geom.ec (le_refl _))
  have ha : |u j X t|^2+12*|w j X t|^2 ≤ 1 := by
    rw [sq_abs,sq_abs]
    linarith only [ellipse h,sq_nonneg (u j X t)]
  have hr := sq_nonneg (94*|u j X t| - 12*37*|w j X t|)
  have hm : (94/100*|w j X t|+37/100*|u j X t|)^2 ≤ (46/100:ℝ)^2 := by
    linarith only [ha,hr]
  exact hh.trans ((sq_le_sq₀ (by positivity) (by norm_num)).mp hm)

theorem coords (h : tile j X t) : |X| ≤ 2 ∧ |t| ≤ 1 := by
  have hz := Zpos h
  rw [Qid] at hz
  have hx : |(point j X t).1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hz,sq_nonneg (point j X t).2]
  have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
  have hy := y_abs h
  simp only [point,abs_le] at hx hy
  rw [abs_le,abs_le]
  constructor
  · constructor <;> linarith only [hx.1,hx.2,hi.1,hi.2]
  · cases j <;> simp only [sgn,Bool.false_eq_true,if_false,if_true] at hy <;>
      constructor <;> linarith only [hy.1,hy.2,Chart.d_bounds.1,Chart.d_bounds.2]
namespace Geom
open Cap75.Geom (prod plus minus)

theorem ep_tiny (b : Bool) : |ep b| ≤ tiny := by
  cases b
  · simpa only [ep,Bool.false_eq_true,if_false,abs_zero] using tiny_pos.le
  · change |eps| ≤ _
    rw [abs_of_pos eps_pos]
    refine eps_small.le.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (show (1/100:ℝ) ≤ 1 by norm_num)) (show 1 ≤ 10 by decide)

theorem perturbation (hx : |X| ≤ 7) (ht : |t| ≤ 500) :
    |ep b * Aux.shift (u j X t) (w j X t)| ≤ 1/(2*G) := by
  have hi : |xi| ≤ 1 := by
    have h : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  have hd : |-(Data.d:ℝ)| ≤ 1 := by
    rw [abs_neg,abs_le]
    constructor <;> linarith only [Chart.d_bounds.1,Chart.d_bounds.2]
  have hj : |sgn j| ≤ 1 := by cases j <;> norm_num [sgn]
  have hX := plus hi hx
  have hY := plus hd (prod hj ht)
  have hu : |u j X t| ≤ 1000 :=
    (minus (prod Cap75.Geom.cc hX) (prod Cap75.Geom.ec hY)).trans (by norm_num)
  have hw : |w j X t| ≤ 1000 :=
    (plus (prod Cap75.Geom.ec hX) (prod Cap75.Geom.cc hY)).trans (by norm_num)
  have ha : |Aux.shift (u j X t) (w j X t)| ≤ 200000 :=
    (plus (prod Cap75.Geom.uU hu) (prod Cap75.Geom.uW hw)).trans (by norm_num)
  have hg : (400000:ℝ) ≤ G := le_trans (by norm_num) (G_ge 6 (by decide))
  have hs : G*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
  have he : 1/(2*G) = (1/G)/2 := by ring
  rw [he]
  linarith only [prod (ep_tiny b) ha,mul_le_mul_of_nonneg_right hg tiny_pos.le,hs]

theorem L_upper (j b : Bool) (X t : ℝ) : L j b X t ≤ 1+1/1000 := by
  have h (A P x : ℝ) (hA : |A| ≤ 100) (hP : 1 ≤ P) : ep b * A*x - P*x^2 ≤ 1/2000 := by
    have hh := (le_abs_self _).trans (Cap75.Geom.sq (Cap75.Geom.prod (Cap75.Geom.ep_size b) hA))
    nlinarith only [hh,sq_nonneg (2*x-ep b*A),
      mul_le_mul_of_nonneg_right hP (sq_nonneg x)]
  have h1 := h _ _ (u j X t) Cap75.Geom.uU (show (1:ℝ) ≤ Data.p by linarith only [Chart.p_bounds.1])
  have h2 := h _ _ (w j X t) Cap75.Geom.uW (show (1:ℝ) ≤ Data.q by linarith only [Chart.q_bounds.1])
  unfold L Cap75.Geom.sl Aux.K Aux.shift
  linarith only [h1,h2]

theorem range (h : tile j X t) :
    1/100 ≤ Z j X t ∧ Z j X t ≤ 1 ∧ 1/(2*G) ≤ L j b X t ∧ L j b X t ≤ 2 := by
  refine ⟨Z_lower h,?_,?_,(L_upper j b X t).trans (by norm_num)⟩
  · rw [Qid]
    linarith only [sq_nonneg (point j X t).1,sq_nonneg (point j X t).2]
  · have hs := perturbation (j:=j) (b:=b)
      ((coords h).1.trans (by norm_num)) ((coords h).2.trans (by norm_num))
    have he : 1/G = 2*(1/(2*G)) := by ring
    change 1/G ≤ Aux.K (u j X t) (w j X t) at h
    unfold L Cap75.Geom.sl
    linarith only [h,he,(abs_le.mp hs).1]

theorem Lpos (h : tile j X t) : 0 < L j b X t :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) G_pos)) (range h).2.2.1

theorem inside (h : tile j X t) : 1/1000 < Z j X t ∧ 1/G^2 < L j b X t := by
  have hg : 2*G < G^2 := by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) G_ten) G_pos
  exact ⟨lt_of_lt_of_le (by norm_num) (Z_lower h),
    (one_div_lt_one_div_of_lt (mul_pos (by norm_num) G_pos) hg).trans_le (range h).2.2.1⟩

theorem F_formula (j b : Bool) (X t : ℝ) :
    F j b X t = Real.log (max (1/1000) (Z j X t)) + Real.log (max (1/G^2) (L j b X t))/Chart.m := rfl

theorem F_eq (h : tile j X t) :
    F j b X t = Real.log (Z j X t) + Real.log (L j b X t)/Chart.m := by
  rw [F_formula,max_eq_right (inside (b:=b) h).1.le,max_eq_right (inside (b:=b) h).2.le]

theorem unclip (h : tile j X t) :
    0 < Chart.Q (point j X t).1 (point j X t).2 ∧
    0 < Chart.K (point j X t).1 (point j X t).2 ∧
    F j false X t = Dyadic.ChordForm.height (Aux.U (point j X t).1 (point j X t).2)
      (Aux.W (point j X t).1 (point j X t).2) := by
  refine ⟨Zpos h,Lid j X t ▸ Lpos (b:=false) h,?_⟩
  rw [F_eq h,Lid]
  rfl

theorem unclip_true (h : tile j X t) :
    0 < Chart.Q (point j X t).1 (point j X t).2 ∧
    0 < Chart.Kstar (point j X t).1 (point j X t).2 ∧
    F j true X t = Aux.fstar (point j X t).1 (point j X t).2 := by
  refine ⟨Zpos h,Lpos (b:=true) h,?_⟩
  rw [F_eq h,Aux.fstar,Real.log_abs,Cap75.Geom.nu_eq]
  change _ = Real.log (Z j X t) + 1/Chart.m * Real.log (L j true X t)
  ring

end Geom
end
end Center75
