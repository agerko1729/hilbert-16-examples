import Quartic75.Deep.DPWallSafe
import Quartic75.Deep.DPPanelBase
import Quartic75.Deep.DPAnchorRoot
import Quartic75.Center.WCDensityRule

/-! # Accuracy of the weighted wall certificate -/
namespace DeepChord
noncomputable section
open Quartic75 Set WallSize LateChord.ArcSize
set_option autoImplicit false
variable {l a b u v c tol ja jb : ℝ} {pw : ℝ → ℝ}

theorem Anchor.safe_a (q : Anchor l a b u v tol) : Safe l a :=
  ⟨⟨by linarith only [q.left.1],by linarith only [q.left.2]⟩,q.K_left⟩

theorem Anchor.safe_b (q : Anchor l a b u v tol) : Safe l b :=
  ⟨⟨by linarith only [q.right.1],by linarith only [q.right.2]⟩,by linarith only [q.rightK.1,q.scale]⟩

private theorem wall_shift (q : Anchor l a b u v tol) (hc : |c| ≤ 10) :
    |(∫ t in a..b, tau l*corrected c t)-tau l*(∫ t in x false l..x true l, R t)| ≤
      2*10^9*tol := by
  have hl : tau l ≤ 1 := by linarith only [q.scale]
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
  exact (plus ha hb).trans (by linarith only [q.a_close,q.b_close])

private theorem wall_model (q : Anchor l a b u v tol) (p : WallPanel tol a b c pw) :
    |tau l*d a b*(∫ t in (-1:ℝ)..1, pw t)-(∫ t in a..b, tau l*corrected c t)| ≤ 2*tol := by
  have hab : a ≤ b := by linarith only [q.left.2,q.right.1]
  have hc : |d a b| ≤ 1 := by
    rw [abs_le]
    unfold d
    constructor <;> linarith only [q.left.1,q.right.2,hab]
  have hf : ContinuousOn (fun t => tau l*corrected c t) (Icc a b) := by
    intro t ht
    have hs := q.safe_a.seg q.safe_b ht
    exact ((corrected_cont c (Wall.Qp hs.1) hs.kp).const_mul _).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      |tau l*d a b*pw t-d a b*(tau l*corrected c (X a b t))| ≤ tol := by
    let s := X a b t
    have hs := q.safe_a.seg q.safe_b (X_mem hab ht)
    have hr := p.res t ht
    rw [wr_eq (Wall.Qp hs.1) hs.kp] at hr
    have hk : 2 ≤ Chart.m*Q s^2 := by
      have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 6/10 by norm_num) (Q_both hs.1).1 2
      exact le_trans (by norm_num) (mul_le_mul Chart.m_bounds.1.le hsq (by norm_num) Chart.m_pos.le)
    have hd : tau l ≤ Chart.m*Q s^2*K s := by
      have hm := mul_le_mul_of_nonneg_right hk hs.kp.le
      linarith only [hs.2,hm]
    have hk' : 0 ≤ Chart.m*Q s^2*K s := (tau_pos _).le.trans hd
    rw [abs_mul,abs_of_nonneg hk'] at hr
    rw [show tau l*d a b*pw t-d a b*(tau l*corrected c s) =
      d a b*((pw t-corrected c s)*tau l) by ring,abs_mul,abs_mul,abs_of_pos (tau_pos _)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (tau_pos _).le) hc).trans
      ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hr)
  have hh := WideChord.panel_error hab (p.cont.const_mul (tau l*d a b)) hf he
  rw [← intervalIntegral.integral_const_mul,abs_sub_comm]
  exact hh

theorem wall_error (q : Anchor l a b u v tol) (p : WallPanel tol a b c pw)
    (ha : |ja-J u| ≤ tau l*tol/2) (hb : |jb-J v| ≤ tau l*tol/2) :
    |tau l*d a b*(∫ t in (-1:ℝ)..1, pw t) + ja*B a - jb*B b - wall l| ≤ 10^11*tol := by
  have ht : tau l*tol/2 ≤ tol := by
    linarith only [mul_le_mul_of_nonneg_right q.scale.le q.tol_pos.le,q.tol_pos]
  have hu : u ∈ turns := ⟨by linarith only [q.lower.1],by linarith only [q.lower.2]⟩
  have hv : v ∈ turns := ⟨by linarith only [q.upper.1],by linarith only [q.upper.2]⟩
  have hy (i : Bool) : y i l ∈ turns :=
    ⟨le_trans (by norm_num) (q.good.y_size i).1.le,(q.good.y_size i).2.le⟩
  have hA := marker_error q.safe_a.1 (q.good.x_mem false) hu (hy false)
    q.a_close q.u_close (ha.trans ht)
  have hB := marker_error q.safe_b.1 (q.good.x_mem true) hv (hy true)
    q.b_close q.v_close (hb.trans ht)
  have hC := wall_model q p
  have hD := wall_shift q p.magnitude
  unfold wall
  rw [abs_le] at hA hB hC hD ⊢
  constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hC.1,hC.2,hD.1,hD.2,q.tol_pos]

#print axioms wall_error
end
end DeepChord
