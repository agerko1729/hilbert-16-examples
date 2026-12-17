import Quartic75.Exterior.PKWallSafe
import Quartic75.Exterior.PKAnchor
import Quartic75.Center.WCDensityRule

/-! # The weighted wall integral with approximate endpoints -/
namespace PKChord
noncomputable section
open Quartic75 Set WallSize LateChord.ArcSize
open LateChord (R B corrected wr WallPanel)
open MidChord (X)
open WideChord (d X_mem)
set_option autoImplicit false
variable {l A a b u v c tol : ℝ} {pw : ℝ → ℝ}

theorem Anchor.safe_at (q : Anchor l A a b u v tol) (i : Bool) {s : ℝ} (hs : s ∈ band)
    (hx : |s-x i l| ≤ 10^4*tol) : Safe l s := by
  refine ⟨hs,?_⟩
  have hk := Step.dist (convex_Icc _ _) (fun t ht => (kjet ht).step) hs (q.good.x_mem i)
  have hl := (q.good.k_mem (q.good.y_mem i)).1
  rw [q.good.k_end] at hl
  linarith only [q.tol_le,q.scale.1,hx,(abs_le.mp hk).2,hl]

theorem Anchor.safe_a (q : Anchor l A a b u v tol) : Safe l a :=
  q.safe_at false ⟨by linarith only [q.left.1],by linarith only [q.left.2]⟩ q.l_close

theorem Anchor.safe_b (q : Anchor l A a b u v tol) : Safe l b :=
  q.safe_at true ⟨by linarith only [q.right.1],by linarith only [q.right.2]⟩ q.r_close

theorem wr_eq {t : ℝ} (hq : 0 < Q t) (hk : K t < 0) (c w : ℝ) :
    wr t c w = (w-corrected c t)*(Chart.m*Q t^2*K t) := by
  unfold wr corrected R
  field_simp [Chart.m_pos.ne',hk.ne,show LateChord.K t ≠ 0 from hk.ne]
  ring

theorem wall_shift (q : Anchor l A a b u v tol) (hc : |c| ≤ 10) :
    |(∫ t in a..b, tau l*corrected c t)-tau l*(∫ t in x false l..x true l, R t)| ≤
      2*10^11*tol := by
  have hl : tau l ≤ 1 := by linarith only [q.scale.2]
  have hx := q.good.endpoint_safe false
  have hy := q.good.endpoint_safe true
  have ha := q.safe_a.corrected_bound hx hl hc
  rw [abs_sub_comm] at ha
  have hb := hy.corrected_bound q.safe_b hl hc
  rw [← q.good.corrected_eq c,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (q.safe_a.corrected_int c hx)
      (hx.corrected_int c q.safe_b),
    ← intervalIntegral.integral_add_adjacent_intervals (hx.corrected_int c hy)
      (hy.corrected_int c q.safe_b),
    show ∀ x y z : ℝ, x+(y+z)-y=x+z by intros; ring]
  exact (plus ha hb).trans (by linarith only [q.l_close,q.r_close])

theorem wall_model (q : Anchor l A a b u v tol) (p : WallPanel tol a b c pw) :
    |tau l*d a b*(∫ t in (-1:ℝ)..1, pw t)-(∫ t in a..b, tau l*corrected c t)| ≤ 2*tol := by
  have hab : a ≤ b := by linarith only [q.left.2,q.right.1]
  have hc : |d a b| ≤ 1 := by
    rw [abs_le]
    unfold d
    constructor <;> linarith only [q.left.1,q.right.2,hab]
  have hf : ContinuousOn (fun t => tau l*corrected c t) (Icc a b) := by
    intro t ht
    have hs := q.safe_a.seg q.safe_b ht
    exact ((corrected_cont c (Qp hs.1) hs.kn).const_mul _).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      |tau l*d a b*pw t-d a b*(tau l*corrected c (X a b t))| ≤ tol := by
    let s := X a b t
    have hs := q.safe_a.seg q.safe_b (X_mem hab ht)
    have hr := p.res t ht
    rw [wr_eq (Qp hs.1) hs.kn] at hr
    have hk : 2 ≤ Chart.m*Q s^2 := by
      have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 8/10 by norm_num) (Q_both hs.1).1 2
      exact le_trans (by norm_num) (mul_le_mul Chart.m_bounds.1.le hsq (by norm_num) Chart.m_pos.le)
    have hd : tau l ≤ -(Chart.m*Q s^2*K s) := by
      have hm := mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hs.kn.le)
      linarith only [hs.2,hm]
    have hk' : Chart.m*Q s^2*K s ≤ 0 := neg_nonneg.mp ((tau_pos _).le.trans hd)
    rw [abs_mul,abs_of_nonpos hk'] at hr
    rw [show tau l*d a b*pw t-d a b*(tau l*corrected c s) =
      d a b*((pw t-corrected c s)*tau l) by ring,abs_mul,abs_mul,abs_of_pos (tau_pos _)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (tau_pos _).le) hc).trans
      ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hr)
  have hh := WideChord.panel_error hab (p.cont.const_mul (tau l*d a b)) hf he
  rw [← intervalIntegral.integral_const_mul,abs_sub_comm]
  exact hh

end
end PKChord
