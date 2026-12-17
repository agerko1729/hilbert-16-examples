import Quartic75.Exterior.PKResidual
import Quartic75.Exterior.PKChange
import Quartic75.Late.LLArcBase

/-! # Stability of the model when the lower turning point moves -/
namespace PKChord
noncomputable section
open Quartic75 Set LateChord.ArcSize
open Dyadic.ChordForm (H₁ H₂)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

def power (b x : ℝ) := Real.exp (Chart.m*(Real.log x-Real.log b))

theorem power_dist {b x y : ℝ} (hx : x ∈ Icc (8/10:ℝ) b) (hy : y ∈ Icc (8/10:ℝ) b) :
    |power b x-power b y| ≤ 2000*|x-y| := by
  have hD (z : ℝ) (h : z ∈ Icc (8/10:ℝ) b) :
      HasDerivWithinAt (power b) (power b z * (Chart.m / z)) (Icc (8/10:ℝ) b) z := by
    have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.1
    apply HasDerivAt.hasDerivWithinAt
    apply (((Real.hasDerivAt_log hz.ne').sub_const (Real.log b)).const_mul Chart.m).exp.congr_deriv
    rfl
  have hL (z : ℝ) (h : z ∈ Icc (8/10:ℝ) b) : ‖power b z * (Chart.m / z)‖ ≤ 2000 := by
    have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.1
    have he : power b z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      Chart.m_pos.le (sub_nonpos.mpr (Real.log_le_log hz h.2)))
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (show 0 < power b z from Real.exp_pos _) (div_pos Chart.m_pos hz))]
    exact (mul_le_of_le_one_left (div_pos Chart.m_pos hz).le he).trans
      ((div_le_iff₀ hz).mpr (by linarith only [h.1,Chart.m_bounds.2]))
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hL (convex_Icc _ _) hy hx

theorem H_diff {a b c x y : ℝ} (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |Dyadic.ChordForm.H a b c x-Dyadic.ChordForm.H a b c y| ≤ 18000*|x-y| := by
  unfold Dyadic.ChordForm.H
  have hm := plus (prod m_size hb) (prod (prod m2 hc) (plus hx hy))
  have hd := prod hm (show |x-y| ≤ |x-y| from le_rfl)
  convert hd using 1
  · congr 1
    ring
  · ring

theorem density_eq (sym : Bool) (l s : ℝ) :
    density sym l s = 6*(b l-a l)*(t s*J l s*M sym (z l s) (U l s) (W l s)) / (z l s)^2 := by
  cases sym <;> simp only [density,Bool.false_eq_true,if_false,if_true,uTerm,wTerm,weight,M] <;> ring

theorem square_half {x : ℝ} (h : 8/10 ≤ x) : 1/2 ≤ x^2 := by nlinarith only [h]

theorem Good.M_size (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |M sym (z l s) (U l s) (W l s)| ≤ 36000 := by
  have hz : |z l s| ≤ 1 := by rw [abs_of_pos (ht.z_pos hs)]; linarith only [(ht.z_bounds hs).2]
  have hu : |U l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ U l s from Real.sqrt_nonneg _)]; exact ht.U_upper hs
  have hw : |W l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ W l s from Real.sqrt_nonneg _)]; exact (ht.W_bounds hs).2
  have h1 := prod (H_size a3_size a4_size a5_size hz) hu
  have h2 := prod (H_size a0_size a1_size a2_size hz) hw
  cases sym
  · exact (plus h1 h2).trans (by norm_num)
  · exact (prod (by norm_num : |(2:ℝ)| ≤ 2) h1).trans (by norm_num)

theorem Good.M_weight (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |t s*J l s*M sym (z l s) (U l s) (W l s)| ≤ 36000 := by
  have hu : |t s| ≤ 1 := by rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]
  have hw : |J l s| ≤ 1 := by rw [abs_of_pos (J_pos l s)]; exact ht.J_le_one hs
  exact (prod (prod hu hw) (ht.M_size sym hs)).trans (by norm_num)

theorem Good.density_size (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |density sym l s| ≤ 10^6 := by
  have hq := square_half (show 8/10 ≤ z l s by linarith only [(ht.z_bounds hs).1])
  have hv : |6*(b l-a l)| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.turns.order],
    by linarith only [ht.turn.2,ht.low.1]⟩
  rw [density_eq,abs_div,abs_of_nonneg (sq_nonneg (z l s)),div_le_iff₀ (sq_pos_of_pos (ht.z_pos hs))]
  exact (prod hv (ht.M_weight sym hs)).trans (by linarith only [hq])

structure Near (l a₀ tol s j : ℝ) : Prop where
  nn : 0 ≤ tol
  zmem : zz (b l) a₀ s ∈ Icc (8/10:ℝ) (b l)
  zerr : |zz (b l) a₀ s-z l s| ≤ 10^4*tol
  jerr : |j-J l s| ≤ 10^8*tol
  jsize : |j| ≤ 2
  width : |6*(b l-a₀)| ≤ 1

theorem near {a₀ tol j : ℝ} (ht : Good l) (hs : s ∈ I)
    (htol : tol ≤ 1/10^80) (ha : |a₀-a l| ≤ 10^4*tol)
    (hj : |j-JJ (b l) a₀ s| ≤ tol) : Near l a₀ tol s j := by
  have hp := (abs_nonneg _).trans hj
  have hl : 8/10 ≤ a₀ := by linarith only [(abs_le.mp ha).1,htol,ht.low.1]
  have hu : a₀ ≤ b l := by linarith only [(abs_le.mp ha).2,htol,ht.turn.1,ht.low.2]
  have h0 := zz_mem hu hs
  have h1 : zz (b l) a₀ s ∈ Icc (8/10:ℝ) (b l) := ⟨hl.trans h0.1,h0.2⟩
  have h2 : z l s ∈ Icc (8/10:ℝ) (b l) := ⟨by linarith only [(ht.z_bounds hs).1],(ht.z_mem hs).2⟩
  have hd : |zz (b l) a₀ s-z l s| ≤ 10^4*tol := by
    rw [show zz (b l) a₀ s-z l s = (a₀-a l)*H s by unfold z zz; ring,
      abs_mul,abs_of_nonneg (H_mem hs).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (H_mem hs).2).trans ha
  have hf : |JJ (b l) a₀ s-J l s| ≤ 2000*|zz (b l) a₀ s-z l s| := power_dist h1 h2
  have hv : |j-J l s| ≤ 10^8*tol := by
    linarith only [abs_sub_le j (JJ (b l) a₀ s) (J l s),hj,hd,hf,hp]
  refine ⟨hp,h1,hd,hv,?_,?_⟩
  · rw [abs_le] at hv ⊢
    constructor <;> linarith only [hv.1,hv.2,htol,J_pos l s,ht.J_le_one hs]
  · exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl,ht.turn.2]⟩

end
end PKChord
