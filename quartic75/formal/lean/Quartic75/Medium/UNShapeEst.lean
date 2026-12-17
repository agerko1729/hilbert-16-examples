import Quartic75.Medium.UNShapeBase
import Quartic75.Medium.UNPolarBase
import Quartic75.Medium.UNVal

/-!
# Estimates for the upper radial deficit

The radial derivative is positive throughout the specified height band.
The proof uses convexity only on the tile, with a strict margin in the
radius of the physical point to allow comparison of the two charts.
-/
namespace Mid75.Upper.Shape
noncomputable section
open Function Real Set
set_option autoImplicit false

structure Est : Prop where
  smooth : ∀ {b X t}, tile X t → ContDiffAt ℝ 2 (uncurry (B b)) (X,t)
  continuous : ∀ b, Continuous (uncurry (B b))
  sublevel : ∀ {b X t}, B b X t ≤ 42 → (point X t).1^2 + (point X t).2^2 ≤ 74/1000
  center : ∀ {b X t}, |X| ≤ 1/100 → 23/100 ≤ t → t ≤ 27/100 → B b X t ≤ -1
  wall : ∀ {X}, tile X 0 → 0 ≤ B false X 0
  support : ∀ {X t u}, tile X t → 0 ≤ u → u ≤ 26/100 →
    B false X t ≤ X*d1 (B false) X t + (t-u)*d2 (B false) X t
  val : Val B (10^120)
  fst : Val (fun b => d1 (B b)) (10^120)
  snd : Val (fun b => d2 (B b)) (10^120)

private theorem small : 10^140*tiny ≤ 1/10^6 := by
  linarith only [tiny_le 146 (by decide)]

private theorem stretch_d_pair {y : ℝ} (hy : |y| ≤ 7) :
    PairBound (2*tiny) 200 (deriv (stretch true) y) (deriv (stretch false) y) := by
  have hc := stretch_deriv_close (hy.trans (by norm_num : (7:ℝ) ≤ 20))
  have hh : |deriv (stretch false) y| ≤ 147 := by
    rw [stretch_deriv_nominal, abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (le_max_right y 0) (max_le (le_of_abs_le hy) (by norm_num)) 2
    linarith
  refine ⟨?_, by linarith only [hh], by linarith only [hc,tiny_pos]⟩
  linarith only [hc,hh,tiny_small,abs_sub_abs_le_abs_sub (deriv (stretch true) y) (deriv (stretch false) y)]

namespace Est
variable (w : Est) {b : Bool} {s r : ℝ}
local notation "J" => Icc (1/100:ℝ) 6
local notation "X" => r * sin s
local notation "Y" => 63/100+r*cos s
local notation "t₀" => stretch false Y
local notation "t₁" => stretch true Y
include w

theorem A_tile_small (hr : r ∈ J) (ha : A b s r ≤ 41) :
    (point X (stretch b Y)).1^2 + (point X (stretch b Y)).2^2 ≤ 74/1000 := by
  apply w.sublevel (b := b)
  have h := correction b (Y_bound (s := s) hr)
  change B b X (stretch b Y) + stretch b Y - (Y^3 + et b*Y) ≤ 41 at ha
  linarith only [h,ha,tiny_small]

theorem A_tile' (hr : r ∈ J) (ha : A b s r ≤ 41) (c : Bool) :
    tile X (stretch c Y) :=
  tile_expand (w.A_tile_small hr ha) (stretch_diff c b ((Y_bound hr).trans (by norm_num)))

theorem A_tile (hr : r ∈ J) (ha : A b s r ≤ 41) : tile X (stretch b Y) :=
  w.A_tile' hr ha b

private theorem pair {f : FN} (h : Val f (10^120)) (hr : r ∈ J)
    (ha : A b s r ≤ 41) : PairBound (2*tiny) (10^120) (f true X t₁) (f false X t₀) := by
  apply (h.pair true false (w.A_tile' hr ha true) (w.A_tile' hr ha false)).enlarge
  rw [sub_self,abs_zero,add_zero]
  linarith only [stretch_close ((Y_bound (s := s) hr).trans (by norm_num : (7:ℝ) ≤ 20))]

theorem A_close (hr : r ∈ J) (ha : A b s r ≤ 41) :
    |A true s r - A false s r| ≤ 10^140*tiny := by
  have h := abs_le.mp (w.pair w.val hr ha).close
  have g := abs_le.mp (wall_error true (Y_bound (s := s) hr))
  change |(B true X t₁ + t₁ - (Y^3 + et true*Y)) -
      (B false X t₀ + t₀ - (Y^3 + 0*Y))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2,tiny_pos]

theorem A_deriv_close (hr : r ∈ J) (ha : A b s r ≤ 41) :
    |d2 (A true) s r - d2 (A false) s r| ≤ 10^140*tiny := by
  have hp := w.pair w.fst hr ha
  have hq := w.pair w.snd hr ha
  have hs := stretch_d_pair (Y_bound (s := s) hr)
  have he : 0 ≤ 2*tiny := mul_nonneg (by norm_num) tiny_pos.le
  have hone := PairBound.equal he (show |(1:ℝ)| ≤ 1 by norm_num)
  have het : PairBound (2*tiny) 1 (et true) (et false) := by
    have h₁ := et_small true
    have h₂ := et_small false
    refine ⟨by linarith only [h₁,tiny_small], by linarith only [h₂,tiny_small], ?_⟩
    linarith only [h₁,h₂,abs_sub (et true) (et false)]
  have hY2 : |3*Y^2| ≤ 200 := by
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (Y_bound (s := s) hr) 2
    rw [sq_abs] at h
    linarith
  have hy := ((hq.add hone).mul hs).sub ((PairBound.equal he hY2).add het)
  have k := (hp.mul (PairBound.equal he (abs_sin_le_one s))).add
    (hy.mul (PairBound.equal he (abs_cos_le_one s)))
  rw [Polar.radial ((w.smooth (b := true) (w.A_tile' hr ha true)).differentiableAt (by norm_num)),
      Polar.radial ((w.smooth (b := false) (w.A_tile' hr ha false)).differentiableAt (by norm_num))]
  exact k.close.trans (by linarith only [tiny_pos])

theorem nominal_growth (ht : tile X t₀) : A false s r ≤ r*d2 (A false) s r := by
  rw [Polar.radial ((w.smooth (b := false) ht).differentiableAt (by norm_num))]
  change B false X t₀ + t₀ - (Y^3 + 0*Y) ≤ r *
    (d1 (B false) X t₀*sin s + ((d2 (B false) X t₀+1)*deriv (stretch false) Y -
        (3*Y^2 + 0))*cos s)
  rw [stretch_deriv_nominal]
  rcases le_total 0 Y with hp | hn
  · have hh := intercept hp (Y_top ht)
    have h := w.support ht hh.1 hh.2
    rw [stretch_nominal, max_eq_left hp] at h ⊢
    linarith only [h]
  · have h := w.support (u := 0) ht (by norm_num) (by norm_num)
    have hk : 0 ≤ Y^2 * (189/100 - 2*Y) := mul_nonneg (sq_nonneg _) (by linarith only [hn])
    rw [stretch_nominal, max_eq_right hn] at h ⊢
    linear_combination h + hk

theorem A_lower (hr : r ∈ J) (ha : A b s r ∈ Icc (1/2000:ℝ) 41) :
    1/10^6 ≤ d2 (A b) s r := by
  have ht := w.A_tile' hr ha.2 false
  have h := w.nominal_growth ht
  have h₀ := abs_le.mp ((w.A_close hr ha.2).trans small)
  have h₁ := abs_le.mp ((w.A_deriv_close hr ha.2).trans small)
  have ha' : 1/3000 ≤ A false s r := by cases b <;> linarith only [h₀.2,ha.1]
  have hh : 2/10^6 ≤ d2 (A false) s r := by
    by_contra! hd
    have hu := mul_le_mul_of_nonneg_left hd.le (show 0 ≤ r by linarith only [hr.1])
    linarith only [h,hu,hr.2,ha']
  cases b <;> linarith only [hh,h₁.1]

theorem A_bottom (b : Bool) (s : ℝ) : A b s (1/100) < 0 := by
  obtain ⟨hx,hl,hu,hh⟩ := near_start b s
  have hc := w.center (b := b) hx hl hu
  unfold A
  dsimp only
  linarith only [hc,hh]

theorem A_top (b : Bool) (s : ℝ) : 41 < A b s 6 := by
  by_contra! ha
  have hr : (6:ℝ) ∈ J := by norm_num
  have ht := w.A_tile' hr ha false
  have hy := far_end ht
  have ht' : stretch false (63/100+6*cos s) = 0 := by
    rw [stretch_nominal, max_eq_right (by linarith only [hy]), zero_pow (by decide)]
  rw [ht'] at ht
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
    (show 4 ≤ -(63/100+6*cos s) by linarith only [hy]) 3
  have h : 64 ≤ A false s 6 := by
    unfold A
    dsimp only
    rw [ht', show et false = 0 from rfl]
    linarith only [h₃,w.wall ht]
  have he := abs_le.mp ((w.A_close hr ha).trans small)
  cases b <;> linarith only [h,ha,he.1]

end Est
end
end Mid75.Upper.Shape
