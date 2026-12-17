import Quartic77.Upper.Low.Ends
import Quartic77.Upper.Low.Ellipse

/-! # Axis coordinates of the contacts and of the neighboring ellipse -/
namespace Lower77.Low
open Quartic77.Fixed Set Low77.Fine
open Low77 (epX C X B)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F i o x : ℝ} {j : Bool}

def sg (j : Bool) : ℝ := if j then 1 else -1

theorem sg_sq (j : Bool) : sg j ^ 2 = 1 := by cases j <;> norm_num [sg]
theorem sg_abs (j : Bool) : |sg j| = 1 := by cases j <;> norm_num [sg]

theorem close_ep (j : Bool) : nearby j (epX j) := by simp [nearby]

theorem nearby.Qrange (h : nearby j x) : 49/1000 ≤ Q x ∧ Q x ≤ 9045/10000 := by
  have hv := (QF h.fit).range 490 9045 10000 (by cases j <;>decide +kernel)
  push_cast at hv
  exact ⟨by linarith only [hv.1],hv.2⟩

theorem nearby.right (h : nearby true x) : Q x ≤ 1/20 := by
  have hv := (QF h.fit).range 0 1 20 (by decide +kernel)
  push_cast at hv
  exact hv.2

theorem nearby.left (h : nearby false x) : 9/10 ≤ Q x := by
  have hv := (QF h.fit).range 9 10 10 (by decide +kernel)
  push_cast at hv
  exact hv.1

theorem nearby.Ksmall (h : nearby j x) : |K x| ≤ 1/10^17 := by
  have hv := (KF h.fit).range (-1) 1 (10^17) (by cases j <;>decide +kernel)
  push_cast at hv
  rw [abs_le];constructor <;>linarith only [hv.1,hv.2]

theorem nearby.coord (h : nearby j x) (i : Bool) :
    1/100 ≤ sg j*X i x ∧ sg j*X i x ≤ 1 := by
  cases j
  · have he := (XF i h.fit).range (-100) (-1) 100 (by cases i <;>decide +kernel)
    push_cast at he
    simp only [sg,Bool.false_eq_true,if_false]
    constructor <;>linarith only [he.1,he.2]
  · have he := (XF i h.fit).range 1 100 100 (by cases i <;>decide +kernel)
    push_cast at he
    simp only [sg,if_true]
    constructor <;>linarith only [he.1,he.2]

theorem rad_contact (i : Bool) (x : ℝ) :
    rad0 i (Q x) = (X i x)^2 + K x/Low77.d i := by
  have e := Low77.wall_conic i x
  rw [rad_zero,Low77.B_eq]
  have hp := (Low77.C_pos i).ne'
  have hd : Low77.d i ≠ 0 := by
    cases i
    · exact delta_pos.ne'
    · exact neg_ne_zero.mpr delta_pos.ne'
  field_simp
  linarith only [e]

theorem nearby.error (h : nearby j x) (i : Bool) :
    |radic i (Q x)-sg j*X i x| ≤ 1/10^8 := by
  have hk : |K x/Low77.d i| ≤ 1/10^17 := by
    have he : 1 ≤ |Low77.d i| := by
      cases i
      · change 1 ≤ |delta|
        rw [abs_of_pos delta_pos]
        linarith only [gap.1]
      · change 1 ≤ |-delta|;rw [abs_neg,abs_of_pos delta_pos];linarith only [gap.1]
    rw [abs_div]
    exact (div_le_self (abs_nonneg _) he).trans h.Ksmall
  let y := sg j*X i x
  have hu : 1/100 ≤ y := (h.coord i).1
  have hv : (X i x)^2 = y^2 := by unfold y;rw [mul_pow,sg_sq,one_mul]
  let w := radic i (Q x)
  have hx : w^2 = y^2+K x/Low77.d i := by
    unfold w radic;rw [rad_contact,hv,Real.sq_sqrt (by nlinarith only [hu,(abs_le.mp hk).1])]
  have hp : 0 ≤ w := Real.sqrt_nonneg _
  have hm : |w-y|/100 ≤ 1/10^17 := by
    have h₁ := mul_le_mul_of_nonneg_left (show 1/100 ≤ w+y by linarith only [hp,hu]) (abs_nonneg (w-y))
    have e : (w-y)*(w+y)=K x/Low77.d i := by linarith only [hx]
    rw [←abs_of_nonneg (by linarith only [hu,hp] : 0 ≤ w+y),←abs_mul,e] at h₁
    linarith only [h₁,hk]
  change |w-y| ≤ _
  linarith only [hm]

theorem nearby.span (h : nearby j x) :
    (if j then 62/1000 else 308/1000) ≤ radic false (Q x) ∧
    radic true (Q x) ≤ (if j then 1 else 2/100) := by
  have ha := abs_le.mp (h.error true)
  have hb := abs_le.mp (h.error false)
  cases j
  · have he := (XF true h.fit).range (-19) 0 1000 (by decide +kernel)
    have hf := (XF false h.fit).range (-3200) (-3081) 10000 (by decide +kernel)
    push_cast at he hf
    simp only [sg,Bool.false_eq_true,if_false] at ha hb ⊢
    constructor <;>linarith only [ha.2,hb.1,he.1,hf.2]
  · have he := (XF true h.fit).range 970 990 1000 (by decide +kernel)
    have hf := (XF false h.fit).range 621 700 10000 (by decide +kernel)
    push_cast at he hf
    simp only [sg,if_true] at ha hb ⊢
    constructor <;>linarith only [ha.2,hb.1,he.2,hf.1]

end
end Lower77.Low
