import Quartic75.Medium.LNPolarChart
import Quartic75.Medium.LNEnergyCtrl

/-!
# Growth of the angular deficit

The horizontal contribution is essentially quadratic. The cubic
term controls the two nearly vertical directions on opposite sides
of the flattened wall.
-/
namespace Mid75.Polar
noncomputable section
open Set Real
set_option autoImplicit false
variable {s r : ℝ}

theorem A_close (hr : |r| ≤ 20) : |A true s r - A false s r| ≤ 10^121 * tiny := by
  let x := r*sin s
  let y := r*cos s
  have hy : |y| ≤ 20 := component hr (abs_cos_le_one _)
  have ht := stretch_close hy
  have h := Energy.ctrl0.lip true false x (stretch true y) x (stretch false y)
    (polar_tile hr) (polar_tile hr)
  rw [sub_self,abs_zero,add_zero] at h
  have he : |et true * y| ≤ tiny*20 := by
    rw [abs_mul]
    exact mul_le_mul (et_small true) hy (abs_nonneg _) tiny_pos.le
  change |(B true x (stretch true y) + stretch true y - (y^3 + et true*y)) -
    (B false x (stretch false y) + stretch false y - (y^3 + 0*y))| ≤ _
  rw [abs_le] at h ht he ⊢
  constructor <;> linarith only [h.1,h.2,ht.1,ht.2,he.1,he.2,stretch_close hy,tiny_pos]

theorem origin (b : Bool) (s : ℝ) : |A b s 0| ≤ 1/10000 := by
  have he : A false s 0 = 0 := by simp [A,stretch_nominal,Energy.B0]
  cases b
  · rw [he]; norm_num
  · have h := A_close (s := s) (r := 0) (by norm_num)
    rw [he,sub_zero] at h
    linarith only [h,tiny_le 130 (by decide)]

private lemma model {d r S C : ℝ} (hd : 3/10 ≤ d ∧ d ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 19) (hs : S^2+C^2=1) (hc : |C| ≤ 1) :
    7/100*r^2 ≤ 2*r*S^2 + 3*d*r^2*|C|^3 ∧
    3*r*S^2 + 3*d*r^2*|C|^3 ≤ 3*r + 3*r^2 := by
  have hr0 := hr.1
  have hd0 : 0 ≤ d := by linarith only [hd.1]
  have hs2 : S^2 ≤ 1 := by linarith only [hs,sq_nonneg C]
  constructor
  · by_cases hy : 1/2 ≤ |C|
    · have hY : 3*(3/10:ℝ)*r^2*(1/2)^3 ≤ 3*d*r^2*|C|^3 := by gcongr; exact hd.1
      have hX : 0 ≤ 2*r*S^2 := by positivity
      linarith only [hX,hY,sq_nonneg r]
    · have hC2 := pow_le_pow_left₀ (abs_nonneg C) (le_of_not_ge hy) 2
      rw [sq_abs] at hC2
      have hS2 : 3/4 ≤ S^2 := by linarith only [hs,hC2]
      have hX := mul_le_mul_of_nonneg_left hS2 hr0
      have hY : 0 ≤ 3*d*r^2*|C|^3 := by positivity
      linarith only [hX,hY,mul_le_mul_of_nonneg_left hr.2 hr.1,hr.1]
  · have hX := mul_le_mul_of_nonneg_left hs2 hr0
    have hY : 3*d*r^2*|C|^3 ≤ 3*1*r^2*1^3 := by gcongr; exact hd.2
    linarith only [hX,hY]

private lemma mixed_error {t : ℝ} (hr : r ∈ Icc (0:ℝ) 19)
    (ht : |t - (max (r*cos s) 0)^3| ≤ tiny) :
    3*a*|t| ≤ r^2/50 + tiny := by
  have hr0 := hr.1
  have hy0 : 0 ≤ max (r*cos s) 0 := le_max_right _ _
  have hy : max (r*cos s) 0 ≤ r := max_le (mul_le_of_le_one_right hr.1 (cos_le_one s)) hr.1
  have ht' : |t| ≤ r^3 + tiny := by
    rw [abs_le] at ht ⊢
    constructor <;> linarith only [ht.1,ht.2,pow_nonneg hy0 3,pow_le_pow_left₀ hy0 hy 3]
  unfold a
  linarith only [ht',tiny_pos,mul_le_mul_of_nonneg_right hr.2 (sq_nonneg r),sq_nonneg r]

theorem slope {b₁ b₂ t dt e : ℝ} (hr : r ∈ Icc (0:ℝ) 19)
    (hb₁ : |b₁ - (5/2)*(r*sin s)| ≤ 1/10^12 + 3*a*|t| + |r*sin s|/2)
    (hb₂ : 3/10 ≤ b₂ ∧ b₂ ≤ 1)
    (ht : |t - (max (r*cos s) 0)^3| ≤ tiny)
    (hd : |dt - 3*(max (r*cos s) 0)^2| ≤ tiny) (he : |e| ≤ tiny) :
    let z := b₁*sin s + ((b₂+1)*dt -(3*(r*cos s)^2+e))*cos s
    r^2/20 - 1/10^6 ≤ z ∧ z ≤ 4*r + 3*r^2 + 1/10^6 := by
  let d := if 0 ≤ cos s then b₂ else 1
  have hd' : 3/10 ≤ d ∧ d ≤ 1 := by
    unfold d
    split
    · exact hb₂
    · norm_num
  let w := (5/2)*r*sin s^2 + 3*d*r^2*|cos s|^3
  have hw := model hd' hr (sin_sq_add_cos_sq s) (abs_cos_le_one s)
  let y := 3*(max (r*cos s) 0)^2
  have hm : ((5/2)*(r*sin s))*sin s + ((b₂+1)*y-3*(r*cos s)^2)*cos s = w := by
    unfold y w d
    by_cases hp : 0 ≤ cos s
    · rw [if_pos hp,abs_of_nonneg hp,max_eq_left (mul_nonneg hr.1 hp)]
      ring
    · have hn := le_of_not_ge hp
      rw [if_neg hp,abs_of_nonpos hn,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.1 hn)]
      ring
  have hu : |(b₁-(5/2)*(r*sin s))*sin s| ≤ 1/10^12 + tiny + r^2/50 + r*(sin s)^2/2 := by
    rw [abs_mul]
    calc
      _ ≤ (1/10^12 + 3*a*|t| + |r*sin s|/2)*|sin s| :=
        mul_le_mul_of_nonneg_right hb₁ (abs_nonneg _)
      _ = (1/10^12 + 3*a*|t|)*|sin s| + r*(sin s)^2/2 := by
        rw [abs_mul,abs_of_nonneg hr.1,← sq_abs (sin s)]
        ring
      _ ≤ _ := by
        have ha := a_pos
        have hp : 0 ≤ 1/10^12 + 3*a*|t| := by positivity
        linarith only [mul_le_of_le_one_right hp (abs_sin_le_one s),mixed_error hr ht]
  have hv : |((b₂+1)*(dt-y)-e)*cos s| ≤ 3*tiny := calc
    _ ≤ |(b₂+1)*(dt-y)-e| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    _ ≤ |(b₂+1)*(dt-y)| + |e| := abs_sub _ _
    _ ≤ 2*tiny + tiny := by
      rw [abs_mul,abs_of_nonneg (by linarith only [hb₂.1] : 0 ≤ b₂+1)]
      exact add_le_add (mul_le_mul (by linarith only [hb₂.2]) hd (abs_nonneg _) (by norm_num)) he
    _ = _ := by ring
  dsimp only
  rw [abs_le] at hu hv
  unfold w at hm
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hm,hw.1,hw.2,tiny_le 8 (by decide),
    mul_le_mul_of_nonneg_right hr.2 hr.1,hr.1]

end
end Mid75.Polar
