import Quartic77.Flow.CCShapeEst
import Quartic77.Upper.Chord.BShapeTile
import Quartic77.Upper.Chord.BPolarChart

/-! # Extension of Flow.CCShapeEst down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Shape
noncomputable section
open Center77.Shape
open Function Real Set
set_option autoImplicit false

structure Est : Prop where
  above : ∀ {b X t}, |X| ≤ 1/10^4042 → 23/100 ≤ t → t ≤ 27/100 → B true b X t ≤ 0
  below : ∀ {b X t}, |X| ≤ 1/10^4042 → 0 ≤ t → t ≤ 2/10^12126 → B false b X t ≤ 4/10^4038
  wall : ∀ {j X}, tile j X 0 → 0 ≤ B j false X 0
  support : ∀ {j X t u}, tile j X t → 0 ≤ sgn j*u → sgn j*u ≤ 43/100 →
    B j false X t ≤ X*d1 (B j false) X t + (t-u)*d2 (B j false) X t
  val : ∀ j, Val j (B j) (G^12)
  fst : ∀ j, Val j (fun b => d1 (B j b)) (G^12)
  snd : ∀ j, Val j (fun b => d2 (B j b)) (G^12)

theorem small : G^16*tiny ≤ 1/10^4040 := by
  have h := suppressed (m:=16) (n:=1) (by decide)
  rw [pow_one] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 4040 (by decide)))

private theorem margin : (10000*G^12+10000)*tiny ≤ G^16*tiny := by
  apply mul_le_mul_of_nonneg_right _ tiny_pos.le
  have h₁ := G_step (G_ge 5 (by decide)) 12
  have h₂ := G_mono (m:=13) (n:=16) (by decide)
  have h₃ := G_mono (m:=0) (n:=12) (by decide)
  rw [pow_zero] at h₃
  rw [show 12+1=13 by rfl] at h₁
  linarith only [h₁,h₂,h₃]

namespace Est
variable (w : Est) {j b : Bool} {s r : ℝ}
local notation "J" => Icc (1/10^4042:ℝ) 6
local notation "X" => r * sin s
local notation "Y" => offset j+r*cos s
local notation "t₀" => stretch false Y
local notation "t₁" => stretch true Y
private theorem pair {f : FN} (h : Val j f (G^12)) (hr : r ∈ J)
    (ha : A j b s r ≤ 34) : PairBound (2*tiny) (G^12) (f true X t₁) (f false X t₀) := by
  apply (h.pair true false (A_tile' hr ha true) (A_tile' hr ha false)).enlarge
  rw [sub_self,abs_zero,add_zero]
  linarith only [stretch_close ((Y_bound (j := j) (s := s) hr).trans (by norm_num : (7:ℝ) ≤ 20))]

include w

theorem A_close (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    |A j true s r - A j false s r| ≤ G^16*tiny := by
  have h := abs_le.mp (pair (w.val j) hr ha).close
  have g := abs_le.mp (wall_error true (Y_bound (j := j) (s := s) hr))
  change |(B j true X t₁ + t₁ - (Y^3 + et true*Y)) -
      (B j false X t₀ + t₀ - (Y^3 + 0*Y))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2,tiny_pos,margin,mul_nonneg (pow_nonneg G_pos.le 12) tiny_pos.le]

theorem A_deriv_close (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^16*tiny := by
  have hp := pair (w.fst j) hr ha
  have hq := pair (w.snd j) hr ha
  have hs := stretch_d_pair (Y_bound (j := j) (s := s) hr)
  have he : 0 ≤ 2*tiny := mul_nonneg (by norm_num) tiny_pos.le
  have hone := Cap75.PairBound.equal he (show |(1:ℝ)| ≤ 1 by norm_num)
  have het : PairBound (2*tiny) 1 (et true) (et false) := by
    have h₁ := et_small true
    have h₂ := et_small false
    refine ⟨by linarith only [h₁,tiny_small], by linarith only [h₂,tiny_small], ?_⟩
    linarith only [h₁,h₂,abs_sub (et true) (et false)]
  have hY2 : |3*Y^2| ≤ 200 := by
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (Y_bound (j := j) (s := s) hr) 2
    rw [sq_abs] at h
    linarith
  have hy := ((hq.add hone).mul hs).sub ((Cap75.PairBound.equal he hY2).add het)
  have k := (hp.mul (Cap75.PairBound.equal he (abs_sin_le_one s))).add
    (hy.mul (Cap75.PairBound.equal he (abs_cos_le_one s)))
  rw [Polar.radial ((Energy.smooth (b := true) (A_tile' hr ha true)).differentiableAt (by norm_num)),
      Polar.radial ((Energy.smooth (b := false) (A_tile' hr ha false)).differentiableAt (by norm_num))]
  exact k.close.trans (by linarith only [tiny_pos,margin,mul_nonneg (pow_nonneg G_pos.le 12) tiny_pos.le])

theorem nominal_growth (ht : tile j X t₀) : A j false s r ≤ r*d2 (A j false) s r := by
  rw [Polar.radial ((Energy.smooth (b := false) ht).differentiableAt (by norm_num))]
  change B j false X t₀ + t₀ - (Y^3 + 0*Y) ≤ r *
    (d1 (B j false) X t₀*sin s + ((d2 (B j false) X t₀+1)*deriv (stretch false) Y -
        (3*Y^2 + 0))*cos s)
  rw [stretch_deriv_nominal]
  rcases le_total 0 Y with hp | hn
  · have hh := intercept hp ht
    have h := w.support ht hh.1 hh.2
    rw [stretch_nominal, max_eq_left hp] at h ⊢
    linear_combination h
  · have h := w.support (u := 0) ht (by norm_num) (by norm_num)
    have hk : 0 ≤ Y^2 * (3*offset j - 2*Y) := mul_nonneg (sq_nonneg _) (by linarith only [hn,(offset_size j).1])
    rw [stretch_nominal, max_eq_right hn] at h ⊢
    linear_combination h + hk

theorem A_lower (hr : r ∈ J) (ha : A j b s r ∈ Icc (1/(2*10^4037):ℝ) 34) :
    1/10^4040 ≤ d2 (A j b) s r := by
  have ht := A_tile' hr ha.2 false
  have h := w.nominal_growth ht
  have h₀ := abs_le.mp ((w.A_close hr ha.2).trans small)
  have h₁ := abs_le.mp ((w.A_deriv_close hr ha.2).trans small)
  have ha' : 1/(3*10^4037) ≤ A j false s r := by cases b <;> linarith only [h₀.2,ha.1]
  have hh : 2/10^4040 ≤ d2 (A j false) s r := by
    by_contra! hd
    have hu := mul_le_mul_of_nonneg_left hd.le (show 0 ≤ r by linarith only [hr.1])
    linarith only [h,hu,hr.2,ha']
  cases b <;> linarith only [hh,h₁.1]

theorem A_bottom (j b : Bool) (s : ℝ) : A j b s (1/10^4042) < 1/(2*10^4037) := by
  cases j
  · obtain ⟨hx,hl,hu,hh⟩ := start_below b s
    have hc := w.below (b := b) hx hl hu
    simp only [A,offset,Bool.false_eq_true,if_false]
    linarith only [hc,hh]
  · obtain ⟨hx,hl,hu,hh⟩ := start_above b s
    have hc := w.above (b := b) hx hl hu
    simp only [A,offset,if_true]
    linarith only [hc,hh]

theorem A_top (j b : Bool) (s : ℝ) : 34 < A j b s 6 := by
  by_contra! ha
  have hr : (6:ℝ) ∈ J := by norm_num
  have ht := A_tile' hr ha false
  have hy := far_end ht
  have ht' : stretch false (offset j+6*cos s) = 0 := by
    rw [stretch_nominal, max_eq_right (by linarith only [hy]), zero_pow (by decide)]
  rw [ht'] at ht
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
    (show 4 ≤ -(offset j+6*cos s) by linarith only [hy]) 3
  have h : 64 ≤ A j false s 6 := by
    unfold A
    dsimp only
    rw [ht', show et false = 0 from rfl]
    linarith only [h₃,w.wall ht]
  have he := abs_le.mp ((w.A_close hr ha).trans small)
  cases b <;> linarith only [h,ha,he.1]

end Est
end
end Center77.Wider.Shape
