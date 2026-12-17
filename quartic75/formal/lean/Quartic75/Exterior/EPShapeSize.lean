import Quartic75.Exterior.EPPolarBase
import Quartic75.Exterior.EPConstants
import Quartic75.Exterior.EPCoordsBase
import Quartic75.Center.CCTile

/-! # Size and comparison of the chart coordinates -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma vy (s : ℝ) (hr : r ∈ rr) : |V s r| ≤ 7 ∧ |Y s r| ≤ 7 := by
  have hp : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/10^6).trans hr.1
  have h (x : ℝ) (hx : |x| ≤ 1) : |r*x| ≤ 6 := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp hx).trans hr.2
  have hv := h _ (Real.abs_cos_le_one s)
  have hy := h _ (Real.abs_sin_le_one s)
  unfold V Y v0
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<48/100)]
    linarith only [hv]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hy]

lemma vl (h : |v| ≤ 7) : |v-u0| ≤ 8 := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,u0_bounds.1,u0_bounds.2]

lemma pair_of {x y : ℝ} (hy : |y| ≤ 350) (he : |x-y| ≤ tiny) : PairBound tiny 400 x y :=
  ⟨by linarith only [abs_sub_abs_le_abs_sub x y,he,hy,tiny_small],by linarith only [hy],
    by linarith only [tiny_pos,he]⟩

lemma st {y : ℝ} (hy : |y| ≤ 7) : PairBound tiny 400 (stretch true y) (stretch false y) := by
  apply pair_of _ (Center75.stretch_close (hy.trans (by norm_num)))
  have h₁ : 0 ≤ max y 0 := le_max_right _ _
  have h₂ : max y 0 ≤ 7 := max_le (le_of_abs_le hy) (by norm_num)
  rw [stretch_nominal,abs_of_nonneg (pow_nonneg h₁ _)]
  exact (pow_le_pow_left₀ h₁ h₂ 3).trans (by norm_num)

lemma st' {y : ℝ} (hy : |y| ≤ 7) :
    PairBound tiny 400 (deriv (stretch true) y) (deriv (stretch false) y) := by
  apply pair_of _ (Center75.stretch_deriv_close (hy.trans (by norm_num)))
  have h₁ : 0 ≤ max y 0 := le_max_right _ _
  have h₂ : max y 0 ≤ 7 := max_le (le_of_abs_le hy) (by norm_num)
  rw [stretch_deriv_nominal,abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ h₁ h₂ 2]

lemma st_inv : PairBound tiny 10 (stretch true 1)⁻¹ (stretch false 1)⁻¹ := by
  have h (b : Bool) : |stretch b 1| ≤ 2 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (Coords.stretch_one b).1)]
    exact (Coords.stretch_one b).2
  have h' : PairBound tiny 2 (stretch true 1) (stretch false 1) :=
    ⟨h _,h _,by linarith only [Center75.stretch_close (Y:=1) (by norm_num),tiny_pos]⟩
  exact (h'.inv tiny_pos.le (by norm_num) (Coords.stretch_one true).1
    (Coords.stretch_one false).1).mono tiny_pos.le (by norm_num)

lemma epair : PairBound tiny 1 (ep true) (ep false) := by
  have he := Center75.Geom.ep_tiny true
  change PairBound tiny 1 (ep true) 0
  exact ⟨le_trans he (by linarith only [tiny_small]),by norm_num,by simpa only [sub_zero,one_mul] using he⟩

lemma uvpair (j : Bool) (hy : |y| ≤ 7) : PairBound tiny (10^4) (Uv j true y) (Uv j false y) := by
  cases j
  · simp only [Uv,Bool.false_eq_true,if_false,z,div_eq_mul_inv]
    exact (((st hy).mul st_inv).sub (Cap75.PairBound.equal tiny_pos.le
      (show |(1:ℝ)| ≤ 1 by norm_num))).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 10^4 by norm_num)

lemma uypair (j : Bool) (hv : |v| ≤ 7) (hy : |y| ≤ 7) :
    PairBound tiny (10^6) (Uy j true v y) (Uy j false v y) := by
  cases j
  · simp only [Uy,Bool.false_eq_true,if_false,div_eq_mul_inv]
    exact ((Cap75.PairBound.equal tiny_pos.le (vl hv)).mul ((st' hy).mul st_inv)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(-1:ℝ)| ≤ 10^6 by norm_num)

lemma upair (j : Bool) (hv : |v| ≤ 7) (hy : |y| ≤ 7) :
    PairBound tiny (10^6) (U j true v y) (U j false v y) := by
  cases j
  · exact ((Cap75.PairBound.equal tiny_pos.le (vl hv)).mul (uvpair false hy)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |1-y| ≤ 10^6 by
      rw [abs_le] at hy ⊢
      constructor <;> linarith only [hy.1,hy.2])

lemma dpair (j : Bool) (hy : |y| ≤ 7) :
    PairBound tiny 1000 (depth j true y) (depth j false y) := by
  cases j
  · have hc : |y^3| ≤ 350 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hy 3).trans (by norm_num)
    have h := epair.mul (Cap75.PairBound.equal tiny_pos.le hy)
    exact ((st hy).sub ((Cap75.PairBound.equal tiny_pos.le hc).add h)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 1000 by norm_num)

lemma dypair (j : Bool) (hy : |y| ≤ 7) :
    PairBound tiny 1000 (depthY j true y) (depthY j false y) := by
  cases j
  · have hc : |3*y^2| ≤ 150 := by
      rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hy 2]
    exact ((st' hy).sub ((Cap75.PairBound.equal tiny_pos.le hc).add epair)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 1000 by norm_num)

lemma Xpair (j : Bool) (s : ℝ) (hr : r ∈ rr) : PairBound tiny (10^6) (X j true s r) (X j false s r) :=
  upair j (vy s hr).1 (vy s hr).2

lemma Xrpair (j : Bool) (s : ℝ) (hr : r ∈ rr) :
    PairBound tiny (10^7) (Xr j true s r) (Xr j false s r) := by
  obtain ⟨hv,hy⟩ := vy s hr
  have h := (uvpair j hy).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_cos_le_one s))
  have g := (uypair j hv hy).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s))
  exact (h.add g).mono tiny_pos.le (by norm_num)

lemma zN (y : ℝ) : z false y = (max y 0)^3 := by norm_num [z,stretch_nominal]
lemma depthN (y : ℝ) : depth false false y = (max y 0)^3-y^3 := by simp [depth,stretch_nominal,ep]
lemma depthN_pos (j : Bool) (y : ℝ) : 0 ≤ depth j false y := by
  cases j
  · rw [depthN]
    rcases le_total 0 y with h | h
    · rw [max_eq_left h,sub_self]
    · rw [max_eq_right h,sub_nonneg]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) h]
  · exact le_rfl

lemma X_error (j b : Bool) (s : ℝ) (hr : r ∈ rr) : |X j b s r-X j false s r| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · linarith only [(Xpair j s hr).close,tiny_le 18 (by decide)]

lemma depth_error (j b : Bool) (hy : |y| ≤ 7) : |depth j b y-depth j false y| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · linarith only [(dpair j hy).close,tiny_le 15 (by decide)]

lemma X_size (j b : Bool) (s : ℝ) (hr : r ∈ rr) : |X j b s r| ≤ 5000 := by
  have hh : |X j false s r| ≤ 4000 := by
    have hy := (vy s hr).2
    cases j
    · change |(V s r-u0)*(z false (Y s r)-1)| ≤ _
      rw [zN,abs_mul]
      have ha : |(max (Y s r) 0)^3-1| ≤ 401 := by
        have hp := (st hy).right
        rw [stretch_nominal] at hp
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [hp])
      exact (mul_le_mul (vl (vy s hr).1) ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · change |1-Y s r| ≤ _
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [hy])
  linarith only [abs_sub_abs_le_abs_sub (X j b s r) (X j false s r),X_error j b s hr,hh]

end Shape

end
end Peak75
