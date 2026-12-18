import Quartic77.Upper.Low.Coordinates
import Quartic77.Upper.Exterior.Minor

/-! # Differences between the actual and zero-mass radicals -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (H B C weight)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
open Peak77.Nominal (uD_cont wD_cont kAt_pos)
noncomputable section
set_option autoImplicit false
variable {F z s : ℝ}

def density (i : Bool) (z : ℝ) := H i z/(C i*z^2)
def U (F z : ℝ) := (mean true z)/weight F - uD F z
def W (F z : ℝ) := wD F z - (mean false z)/weight F

theorem U_cont (F : ℝ) (hz : 0 < z) : ContinuousAt (U F) z :=
  (((mean_c true).continuousAt.div_const _).sub (uD_cont F hz))

theorem W_cont (F : ℝ) (hz : 0 < z) : ContinuousAt (W F) z :=
  (wD_cont F hz).sub ((mean_c false).continuousAt.div_const _)

theorem W_eq (hz : 0 < z) :
    W F z = (wAbs F z-radic false z)*H false z/(z^2*kAt F z) := by
  unfold W mean
  rw [←flux_eq (F:=F) false hz]
  change H false z*_/(z^2*kAt F z)-_ = _
  field_simp [hz.ne',(kAt_pos F z).ne',(Low77.weight_pos F).ne']

theorem U_eq (hz : 0 < z) :
    U F z = (radic true z-uAbs F z)*H true z/(z^2*kAt F z) := by
  unfold U mean
  rw [←flux_eq (F:=F) true hz]
  change _ - H true z*_/(z^2*kAt F z) = _
  field_simp [hz.ne',(kAt_pos F z).ne',(Low77.weight_pos F).ne']

theorem U_rad (F z : ℝ) : uAbs F z = Real.sqrt (rad0 true z-kAt F z/delta) := by
  unfold uAbs rad0
  rw [if_pos rfl,sub_div]

theorem W_rad (F z : ℝ) : wAbs F z = Real.sqrt (rad0 false z+kAt F z/delta) := by
  unfold wAbs rad0
  rw [if_neg Bool.false_ne_true,add_div]

theorem U_le (F z : ℝ) : uAbs F z ≤ radic true z := by
  rw [U_rad]
  exact Real.sqrt_le_sqrt (sub_le_self _ (div_nonneg (kAt_pos F z).le delta_pos.le))

theorem W_le (F z : ℝ) : radic false z ≤ wAbs F z := by
  rw [W_rad]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (kAt_pos F z).le delta_pos.le))

theorem W_pos (F : ℝ) (hp : 0 < z) (hz : z ≤ 1) : 0 ≤ W F z := by
  rw [W_eq hp]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (W_le F z)) (HW ⟨hp.le,hz⟩).1)
    (mul_nonneg (sq_nonneg _) (kAt_pos F z).le)

theorem radic_le (i : Bool) (hz : z ∈ Icc (0:ℝ) 1) : radic i z ≤ 2 := by
  unfold radic rad0
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  cases i <;> simp only [Bool.false_eq_true,if_true,if_false] <;>rw [div_le_iff₀ delta_pos]
  · linarith only [gap.1,mul_le_of_le_one_right (by linarith only [pq.1] : 0 ≤ p) hz.2]
  · linarith only [gap.1,pq.2.2.2,mul_nonneg Peak77.Coords.q_pos.le hz.1]

def rate (i : Bool) (s : ℝ) := 2*delta*s/C i
theorem rate_pos (i : Bool) (hs : 0 ≤ s) : 0 ≤ rate i s :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) delta_pos.le) hs) (Low77.C_pos i).le

theorem rate_eq (i : Bool) (s : ℝ) : 2*Low77.d i*s/C i = if i then -rate i s else rate i s := by
  cases i <;> simp only [Low77.d,Bool.false_eq_true,if_true,if_false,rate];ring

theorem Usmall (F : ℝ) (hs : 0 ≤ s) (hz : 49/1000 ≤ B true s) (hb : B true s ≤ 1) :
    |U F (B true s)*rate true s| ≤ 3400 := by
  let z := B true s
  have hp : 0 < z := by linarith only [hz]
  have hk := kAt_pos F z
  let u := uAbs F z
  have hu : u ≤ s := (U_le F z).trans_eq (at_B true hs)
  have hw : 0 ≤ u := Real.sqrt_nonneg _
  have ht : (s-u)*s ≤ kAt F z/delta := by
    have he : s^2-kAt F z/delta ≤ u^2 := by
      unfold u z;rw [U_rad,radB]
      rcases le_total 0 (s^2-kAt F (B true s)/delta) with h|h
      · rw [Real.sq_sqrt h]
      · exact h.trans (sq_nonneg _)
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) hw]
  have ha : 0 ≤ (s-u)*s*delta / kAt F z :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hs) delta_pos.le) hk.le
  have ha' : (s-u)*s*delta / kAt F z ≤ 1 :=
    (div_le_one hk).mpr ((le_div_iff₀ delta_pos).mp ht)
  have hd : |2*density true z| ≤ 3400 := by
    change |2*(H true z/(q*z^2))| ≤ _
    rw [←mul_div_assoc,abs_div,abs_of_pos (mul_pos Peak77.Coords.q_pos (sq_pos_of_pos hp)),
      div_le_iff₀ (mul_pos Peak77.Coords.q_pos (sq_pos_of_pos hp)),abs_le]
    have hh := HU ⟨hp.le,hb⟩
    have hq := mul_le_mul pq.2.2.1 (pow_le_pow_left₀ (show (0:ℝ) ≤ 49/1000 by norm_num) hz 2)
      (by norm_num) Peak77.Coords.q_pos.le
    change _ ≤ q*z^2 at hq
    constructor <;>linarith only [hh.1,hh.2,hb,hq]
  change |U F z*rate true s| ≤ _
  rw [U_eq hp,show radic true z=s from at_B true hs]
  rw [show (s-uAbs F z)*H true z/(z^2*kAt F z)*rate true s =
      ((s-u)*s*delta/kAt F z)*(2*density true z) by unfold u density rate;ring,abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hd

end
end Lower77.Low
