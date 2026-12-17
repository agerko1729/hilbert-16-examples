import Quartic77.Full.FORefinedInputs
import Quartic77.Reference

/-! # The rational ellipse calibration hits its specified target -/
namespace Quartic77.Concrete

def approxWall : ℚ := (-42938460504819700316664028273312419509719900642450500044032790167569250957503593152248311825446507854174260304701081228685166048463800174495108657414724418700892314521750661677573324584381222078926420103668130973784858380677528027561014300682572478581969514918216187786708509742424047027433195614586966063977494574188858006671040992184217840024608506844395187210628606809598218905497295836299900353268289641571010427326523301361588917615769564963925746338428622706055738719954112472432964157622180881911762877699179626689254527304514009775977333539813618406503288513936726864804898522705330753475852250717952610238080477143878367006652792269283922907171442859480093188741362148917568391981796894074934201661403)/10^710

def wallError : ℚ := 1/10^690

namespace Refined
open Grid
set_option exponentiation.threshold 800

/-- A common error for each of the gridded powers and moments. -/
def δ : ℚ := 1/10^700

private theorem grid_err : 2*2789/(S:ℚ) ≤ δ := by norm_num [S,δ]

private theorem to_abs {x y : ℚ} {n : ℕ} (hn : n ≤ 2789)
    (h : Approx x y (2*n/S)) : |x-y| ≤ δ := by
  rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
  have h₁ : 2*(n:ℚ)/S ≤ 2*2789/(S:ℚ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)
  linarith only [h.err, h₁, grid_err]

/-- The coefficients of the five approximated terms after adding the input T₀. -/
def D1 (x : ℚ) := -W x * Input.a0
def D2 (x : ℚ) := -W x * (Input.a1 + ell*Input.a2)*A
def D3 (x : ℚ) := U x * Input.a3
def D4 (x : ℚ) := U x * (Input.a4+A*Input.a5)*A
def D5 (x : ℚ) := (approxWall + Input.t1*x + Input.t3*x^3 + Input.t5*x^5)/2789

def approxBase (x : ℚ) (a b c d t : ℕ) :=
  D1 x * val S a + D2 x * val S b + D3 x * val S c + D4 x * val S d + D5 x * val S t

private theorem base_eq (x : ℚ) :
    base x + (r x)^2788*approxWall/2789 =
      D1 x * moment (ell/A) (r x) 2788 + D2 x * moment (ell/A) (r x) 2789
        + D3 x * moment 1 (r x) 2788 + D4 x * moment 1 (r x) 2789
        + D5 x * (r x)^2788 := by
  unfold base D1 D2 D3 D4 D5
  ring

private theorem scaled {x a b : ℚ} (hx : |x| ≤ 10) (ha : |a-b| ≤ δ) :
    |x*a - x*b| ≤ 10*δ := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hx ha (abs_nonneg _) (by norm_num)

private theorem five_terms {a b c d t u v w x y : ℚ}
    (h₁ : |a-u| ≤ 10*δ) (h₂ : |b-v| ≤ 10*δ) (h₃ : |c-w| ≤ 10*δ)
    (h₄ : |d-x| ≤ 10*δ) (h₅ : |t-y| ≤ 10*δ) :
    |(a+b+c+d+t) - (u+v+w+x+y)| ≤ 50*δ := by
  rw [abs_le] at *
  constructor <;> linarith

theorem base_err (x : ℚ) (v t t' a b c d : ℕ) (hv : Approx (r x) (val S v) (1/S))
    (hu : state S k v 2788 = (t,a)) (hu' : state S k v 2789 = (t',b))
    (hw : state S S v 2788 = (t,c)) (hw' : state S S v 2789 = (t',d))
    (h₁ : |D1 x| ≤ 10) (h₂ : |D2 x| ≤ 10) (h₃ : |D3 x| ≤ 10)
    (h₄ : |D4 x| ≤ 10) (h₅ : |D5 x| ≤ 10) :
    |base x + (r x)^2788*approxWall/2789 - approxBase x a b c d t| ≤ 50*δ := by
  have hu₁ := state_est S_pos k_approx hv 2788
  have hu₂ := state_est S_pos k_approx hv 2789
  have hw₁ := state_est S_pos S_approx hv 2788
  have hw₂ := state_est S_pos S_approx hv 2789
  rw [hu] at hu₁
  rw [hu'] at hu₂
  rw [hw] at hw₁
  rw [hw'] at hw₂
  rw [base_eq, approxBase]
  have hh : 2788 ≤ 2789 := by decide
  exact five_terms (scaled h₁ (to_abs hh hu₁.2)) (scaled h₂ (to_abs le_rfl hu₂.2))
    (scaled h₃ (to_abs hh hw₁.2)) (scaled h₄ (to_abs le_rfl hw₂.2)) (scaled h₅ (to_abs hh hu₁.1))

def plus := approxBase xp Uap Ubp Wap Wbp Bp
def minus := approxBase Input.xm Uam Ubm Wam Wbm Bm

set_option maxRecDepth 65536 in
theorem plus_err : |base xp + (r xp)^2788*approxWall/2789 - plus| ≤ 50*δ := by
  apply base_err xp vp Bp B1p Uap Ubp Wap Wbp vp_approx Up_state Up_next Wp_state Wp_next
  all_goals decide +kernel

set_option maxRecDepth 65536 in
theorem minus_err : |base Input.xm + (r Input.xm)^2788*approxWall/2789 - minus| ≤ 50*δ := by
  apply base_err Input.xm vm Bm B1m Uam Ubm Wam Wbm vm_approx Um_state Um_next Wm_state Wm_next
  all_goals decide +kernel

set_option maxRecDepth 65536 in
theorem approx_err : |plus - minus| ≤ δ := by decide +kernel

theorem coeff_upper : coeff ≤ -1/10000 := by
  have hp := (state_est S_pos k_approx vp_approx 2788).1
  have hm := (state_est S_pos k_approx vm_approx 2788).1
  rw [Up_state] at hp
  rw [Um_state] at hm
  have hv : val S Bp + 2*2788/(S:ℚ) - val S Bm < -3/10 := by norm_num [val,S,Bp,Bm]
  unfold coeff
  linarith only [hp.err, hm.le, hv]

theorem target_bound : |target| ≤ δ := by
  unfold target δ
  rw [abs_neg, abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem true_err : |target - (base xp - base Input.xm) - coeff * approxWall| ≤ 102*δ := by
  have h₁ := abs_le.mp plus_err
  have h₂ := abs_le.mp minus_err
  have h₃ := abs_le.mp approx_err
  have h₄ := abs_le.mp target_bound
  rw [abs_le,coeff]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

end Refined

set_option exponentiation.threshold 800 in
theorem calibration_refined : |calibrated - approxWall| ≤ wallError := by
  have htol : 0 ≤ wallError := by unfold wallError; positivity
  have h₁ : 102*Refined.δ ≤ wallError * (1/10000) := by norm_num [Refined.δ,wallError]
  have h₂ : 1/10000 ≤ |coeff| := by rw [abs_of_neg coeff_neg]; linarith only [Refined.coeff_upper]
  have hn := coeff_neg.ne
  have he : calibrated - approxWall =
      (target - (base xp - base Input.xm) - coeff*approxWall) / coeff := by
    unfold calibrated
    field_simp
  rw [he, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  exact Refined.true_err.trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ htol))

theorem t0_refined : |t0 - approxWall| ≤ wallError := by
  rw [t0_eq_calibrated]
  exact calibration_refined

end Quartic77.Concrete
