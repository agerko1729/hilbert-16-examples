import Quartic77.Macro.LOWIdentity
import Quartic77.Macro.LOWSize

/-! # Two comparison principles for the derivative correction -/

namespace Low77.West
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m
local notation "p" => C false
local notation "δ" => d false
local notation "a₀" => a false
local notation "b₀" => b false
local notation "B₀" => B false
local notation "Z₀" => Z false
local notation "k₀" => k false
variable {s F : ℝ}

lemma B_even (s : ℝ) : B₀ (-s) = B₀ s := by rw [B_eq,B_eq,neg_sq]
lemma Z_even (F s : ℝ) : Z₀ F (-s) = Z₀ F s := by
  unfold Z Source.Z Source.logQ
  rw [neg_sq]
lemma k_even (F s : ℝ) : k₀ F (-s) = k₀ F s := by rw [keq,keq,Z_even,B_even]
lemma D_even (F s : ℝ) : D false F (-s) = D false F s := by rw [D,D,Z_even,B_even]
lemma A_even (F s : ℝ) : A false F (-s) = A false F s := by rw [A,A,Z_even,k_even]
lemma gap_even (F s : ℝ) : gap F (-s) = gap F s := by rw [gap,gap,A_even,D_even]
lemma w_even (s : ℝ) : Mid.W₀ (-s) = Mid.W₀ s := by rw [Mid.W₀,Mid.W₀,B_even]
lemma w_pos (s : ℝ) : 0 < Mid.W₀ s :=
  div_pos (Hpos (bp _)) (mul_pos pp (pow_pos (bp _) _))
lemma w_cont : Continuous Mid.W₀ := by
  unfold Mid.W₀ Mid.density
  exact ((H_cont false).comp (B_cont false)).div (continuous_const.mul ((B_cont false).pow 2))
    (fun s => (mul_pos pp (pow_pos (bp s) _)).ne')

lemma split {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ s, f (-s) = f s) (L R : ℝ) :
    (∫ s in L..R, f s) = (∫ s in 0..R, f s) + (∫ s in 0..-L, f s) := by
  have hh := intervalIntegral.integral_comp_neg (a:=L) (b:=0) f
  simp only [he,neg_zero] at hh
  rw [←hh,add_comm,intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

lemma enlarge {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ s, 0 ≤ f s)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (he : c ≤ d) :
    (∫ s in b..c, f s) ≤ ∫ s in a..d, f s :=
  intervalIntegral.integral_mono_interval ha hb he (Filter.Eventually.of_forall hf) (hc.intervalIntegrable _ _)

lemma track_cont (a b F : ℝ) : Continuous (track a b F) :=
  continuous_iff_continuousAt.mpr (fun s => (track_der a b F s).continuousAt)

lemma track_lower {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ U (ratio F s)) :
    (a+b)*u ≤ track a b F s := by
  rw [track,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left (hu.trans (UVbounds (ratio_gt ..)).2.1) hb)

lemma track_upper {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : V (ratio F s) ≤ u) :
    track a b F s ≤ (a+b)*u := by
  rw [track,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((UVbounds (ratio_gt ..)).2.1.trans hu) ha)
    (mul_le_mul_of_nonneg_left hu hb)

lemma tail_lower {a b x y K r u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : x ≤ y) (hr : y ≤ r) (hK : 2*δ*(m+1)*y ≤ K)
    (hu : V (ratio F x) ≤ u) (hv : v ≤ U (ratio F y))
    (hc : a * B₀ y ≤ a₀) (hd : b ≤ b₀) :
    (a+b)*(v-u) ≤ K * (∫ s in 0..r, gap F s) := by
  have hp := dp
  have hm := Chart.m_pos
  have hz : 0 ≤ 2*δ*(m+1) := by positivity
  have he := (mul_nonneg hz (hx.trans hy)).trans hK
  have hq := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hy (track_cont a b F).continuousOn
    (fun s _ => (track_der a b F s).hasDerivWithinAt)
    (show IntegrableOn (fun s => K * gap F s) (Icc x y) from
      (continuous_const.mul (gap_cont F)).continuousOn.integrableOn_Icc)
    (by
      intro s hs
      have ht := hx.trans hs.1.le
      have ha' := (le_div_iff₀ (bp s)).mpr ((mul_le_mul_of_nonneg_left (bMono ht hs.2.le) ha).trans hc)
      have hb' := hd.trans (le_add_of_nonneg_right (mul_nonneg cp.le (bp s).le))
      refine (rate_mono (F:=F) ht ha' hb').trans ?_
      rw [rate_eq]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hs.2.le hz).trans hK) (gap_pos F s))
  rw [intervalIntegral.integral_const_mul] at hq
  calc
    _ ≤ track a b F y - track a b F x := by
      rw [mul_sub]
      exact sub_le_sub (track_lower ha hb hv) (track_upper ha hb hu)
    _ ≤ _ := hq.trans (mul_le_mul_of_nonneg_left (enlarge (gap_cont F) (gap_pos F) hx hy hr) he)

lemma tail_upper {a b x y K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : x ≤ y) (hK : K ≤ 2*δ*(m+1)*x)
    (hc : a₀ ≤ a*B₀ x) (hd : b₀+c₀*B₀ y ≤ b) :
    K*(∫ s in x..y, gap F s) ≤ (a+b)*2789 := by
  have hp := dp
  have hm := Chart.m_pos
  have hz : 0 ≤ 2*δ*(m+1) := by positivity
  have hq := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hy (track_cont a b F).continuousOn
    (fun s _ => (track_der a b F s).hasDerivWithinAt)
    (show IntegrableOn (fun s => K * gap F s) (Icc x y) from
      (continuous_const.mul (gap_cont F)).continuousOn.integrableOn_Icc)
    (by
      intro s hs
      have ht := hx.trans hs.1.le
      have ha' := (div_le_iff₀ (bp s)).mpr (hc.trans (mul_le_mul_of_nonneg_left (bMono hx hs.1.le) ha))
      have hb' := (add_le_add_right (mul_le_mul_of_nonneg_left (bMono ht hs.2.le) cp.le) _).trans hd
      refine le_trans ?_ (rate_mono (F:=F) ht ha' hb')
      rw [rate_eq]
      exact mul_le_mul_of_nonneg_right (hK.trans (mul_le_mul_of_nonneg_left hs.1.le hz)) (gap_pos F s))
  rw [intervalIntegral.integral_const_mul] at hq
  have hl := track_lower ha hb (UVbounds (ratio_gt F x)).1
  have hu := track_upper ha hb ((UVbounds (ratio_gt F y)).2.2.trans mBounds.2)
  linarith only [hl,hu,hq]

lemma dmBounds : 52880 ≤ 2*δ*(m+1) ∧ 2*δ*(m+1) ≤ 52900 := by
  have hl := mul_le_mul dBounds.1 (add_le_add_left mBounds.1 1) (by norm_num) dp.le
  have hr := mul_le_mul dBounds.2 (add_le_add_left mBounds.2 1)
    (show 0 ≤ m+1 by linarith only [mBounds.1]) (by norm_num)
  constructor <;> linarith only [hl,hr]

end
end Low77.West
