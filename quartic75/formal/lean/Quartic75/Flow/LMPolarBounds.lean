import Quartic75.Flow.LMPolarChart
import Quartic75.Flow.LMEnergyCtrl

/-!
# Growth of the angular deficit

The horizontal contribution is essentially quadratic. The cubic
term controls the two nearly vertical directions on opposite sides
of the flattened wall.
-/
namespace Cap75.Polar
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

private lemma model {a d r S C : ℝ}
    (ha : 8/10 < a ∧ a < 2) (hd : 3/10 ≤ d ∧ d ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 19) (hs : S^2+C^2=1) (hc : |C| ≤ 1) :
    let z := 2*a*r*S^2 + 3*d*r^2*|C|^3
    r^2/20 ≤ z ∧ z ≤ 4*r + 3*r^2 := by
  dsimp only
  have hr0 := hr.1
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have hd0 : 0 ≤ d := by linarith only [hd.1]
  have hs2 : S^2 ≤ 1 := by linarith only [hs,sq_nonneg C]
  constructor
  · by_cases hy : 1/2 ≤ |C|
    · have hY : 3*(3/10:ℝ)*r^2*(1/2)^3 ≤ 3*d*r^2*|C|^3 := by gcongr; exact hd.1
      have hX : 0 ≤ 2*a*r*S^2 := by positivity
      linarith only [hX,hY,sq_nonneg r]
    · have hC2 := pow_le_pow_left₀ (abs_nonneg C) (le_of_not_ge hy) 2
      rw [sq_abs] at hC2
      have hS2 : 3/4 ≤ S^2 := by linarith only [hs,hC2]
      have hX : 2*(8/10:ℝ)*r*(3/4) ≤ 2*a*r*S^2 := by gcongr; exact ha.1.le
      have hY : 0 ≤ 3*d*r^2*|C|^3 := by positivity
      linarith only [hX,hY,mul_le_mul_of_nonneg_left hr.2 hr.1,hr.1]
  · have hX : 2*a*r*S^2 ≤ 2*2*r*1 := by gcongr; exact ha.2.le
    have hY : 3*d*r^2*|C|^3 ≤ 3*1*r^2*1^3 := by gcongr; exact hd.2
    linarith only [hX,hY]

theorem slope {a b₁ b₂ dt e : ℝ} (ha : 8/10 < a ∧ a < 2)
    (hr : r ∈ Icc (0:ℝ) 19) (hb₁ : |b₁ - 2*a*(r*sin s)| ≤ 1/10^7)
    (hb₂ : 3/10 ≤ b₂ ∧ b₂ ≤ 1)
    (hd : |dt - 3*(max (r*cos s) 0)^2| ≤ tiny) (he : |e| ≤ tiny) :
    let z := b₁*sin s + ((b₂+1)*dt -(3*(r*cos s)^2+e))*cos s
    r^2/20 - 1/10^6 ≤ z ∧ z ≤ 4*r + 3*r^2 + 1/10^6 := by
  let d := if 0 ≤ cos s then b₂ else 1
  have hd' : 3/10 ≤ d ∧ d ≤ 1 := by
    unfold d
    split
    · exact hb₂
    · norm_num
  let w := 2*a*r*sin s^2 + 3*d*r^2*|cos s|^3
  have hw : r^2/20 ≤ w ∧ w ≤ 4*r+3*r^2 :=
    model ha hd' hr (sin_sq_add_cos_sq _) (abs_cos_le_one _)
  let y := 3*(max (r*cos s) 0)^2
  have hm : (2*a*(r*sin s))*sin s + ((b₂+1)*y-3*(r*cos s)^2)*cos s = w := by
    unfold y w d
    by_cases hp : 0 ≤ cos s
    · rw [if_pos hp,abs_of_nonneg hp,max_eq_left (mul_nonneg hr.1 hp)]
      ring
    · have hn := le_of_not_ge hp
      rw [if_neg hp,abs_of_nonpos hn,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.1 hn)]
      ring
  have hu : |(b₁-2*a*(r*sin s))*sin s| ≤ 1/10^7 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hb₁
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
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hm,hw.1,hw.2,tiny_le 8 (by decide)]

end
end Cap75.Polar
