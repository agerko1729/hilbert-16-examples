import Quartic75.Exterior.PKContactOpen

/-! # Velocity and acceleration estimates for implicit contacts -/
namespace PKChord.Move
noncomputable section
open Quartic75 Dyadic Filter
open scoped Topology
open LateChord.Wall (bm ba bs)
set_option autoImplicit false
variable {l : ℝ}
local notation "m" => Chart.m
theorem qpos : 0 < q := Peak75.Coords.q_pos
theorem qmax : q ≤ 13 := by
  change (Data.q:ℝ) ≤ 13
  linarith only [Chart.q_bounds.2]

def speed (l : ℝ) := 1-m*tau l/(q*b l)
theorem F_rate (ht : Good l) : HasDerivAt F (speed l/m) l := by
  apply (F_der (b_pos_of_scale ht.scale)).congr_deriv
  unfold speed
  field_simp [Chart.m_pos.ne']

theorem speed_range (ht : Good l) : 0 < speed l ∧ speed l ≤ 1 := by
  have hp := (rate_bounds ht.scale).1
  have hr := (F_der (b_pos_of_scale ht.scale)).unique (F_rate ht)
  have ha := (lt_div_iff₀ Chart.m_pos).mp (show 0 < speed l/m by linarith only [hp,hr])
  have hb := mul_pos qpos (b_pos_of_scale ht.scale)
  exact ⟨by linarith only [ha],sub_le_self 1 (div_nonneg (mul_nonneg Chart.m_pos.le (tau_pos l).le) hb.le)⟩

theorem speed_der (ht : Good l) : HasDerivAt speed ((speed l-1)*(1+tau l/(q*b l))) l := by
  have hb := b_pos_of_scale ht.scale
  have he : HasDerivAt tau (tau l) l := Real.hasDerivAt_exp l
  apply ((((he.const_mul m).div ((b_der l).const_mul q) (mul_pos qpos hb).ne').const_sub 1)).congr_deriv
  unfold speed
  field_simp [qpos.ne',hb.ne']
  ring

theorem speed_bound (ht : Good l) : |deriv speed l| ≤ 2 := by
  have hs := speed_range ht
  have ha : |speed l-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hp := mul_pos qpos (b_pos_of_scale ht.scale)
  have hq : 12 < q := by change 12 < (Data.q:ℝ); linarith only [Chart.q_bounds.1]
  have hi := div_pos (tau_pos l) hp
  have hj : tau l/(q*b l) ≤ 1 := (div_le_one hp).mpr (by linarith only [hq,ht.scale,qb l])
  have hb : |1+tau l/(q*b l)| ≤ 2 := abs_le.mpr ⟨by linarith only [hi],by linarith only [hj]⟩
  rw [(speed_der ht).deriv]
  exact (bm ha hb).trans (by norm_num)

structure Branch (v f g D : ℝ → ℝ) (l : ℝ) : Prop where
  dv : DifferentiableAt ℝ v l
  df : DifferentiableAt ℝ f (v l)
  dg : DifferentiableAt ℝ g (v l)
  dd : DifferentiableAt ℝ D (v l)
  ne : D (v l) ≠ 0
  fv : |f (v l)| ≤ 1
  gv : |g (v l)| ≤ 2
  fp : |deriv f (v l)| ≤ 1
  gp : |deriv g (v l)| ≤ 13
  dp : |deriv D (v l)| ≤ 10000
  eqn : deriv v l * D (v l) = f (v l)*g (v l)*speed l

namespace Branch
variable {v f g D : ℝ → ℝ}
variable (h : ∀ {t}, Good t → Branch v f g D t) (ht : Good l)
include h ht

theorem first : |deriv v l| * |D (v l)| ≤ |g (v l)| := by
  have hh := h ht
  rw [← abs_mul,hh.eqn]
  have hs := speed_range ht
  exact (bm (bm hh.fv (le_refl _)) ((abs_of_pos hs.1).le.trans hs.2)).trans (by simp)

theorem diff : DifferentiableAt ℝ (deriv v) l := by
  have w := h ht
  have hf := w.df.comp l w.dv
  have hg := w.dg.comp l w.dv
  have hd := w.dd.comp l w.dv
  have he := ((hf.mul hg).mul (speed_der ht).differentiableAt).div hd w.ne
  apply he.congr_of_eventuallyEq
  filter_upwards [ht.eventually] with s hs
  exact (eq_div_iff (h hs).ne).mpr (h hs).eqn

theorem second : |deriv (deriv v) l| * |D (v l)| ≤
    15*|deriv v l| + 2*|g (v l)| + 10000*|deriv v l|^2 := by
  have w := h ht
  have hv := w.dv.hasDerivAt
  have hf := w.df.hasDerivAt.comp l hv
  have hg := w.dg.hasDerivAt.comp l hv
  have hd := w.dd.hasDerivAt.comp l hv
  have he : (fun t => deriv v t * D (v t)) =ᶠ[𝓝 l] (fun t => f (v t)*g (v t)*speed t) :=
    ht.eventually.mono fun _ hs => (h hs).eqn
  have hx := (diff h ht).hasDerivAt.mul hd
  have hy := (hf.mul hg).mul (speed_der ht).differentiableAt.hasDerivAt
  have hz := hx.unique (hy.congr_of_eventuallyEq he)
  dsimp only [Pi.mul_apply,Function.comp_apply] at hz
  have hk : deriv (deriv v) l * D (v l) =
    (deriv f (v l)*g (v l) + f (v l)*deriv g (v l))*speed l*deriv v l +
    f (v l)*g (v l)*deriv speed l - deriv D (v l)*deriv v l*deriv v l := by linarith only [hz]
  have hs := speed_range ht
  have vv := le_refl |deriv v l|
  have h1 := ba (bm w.fp w.gv) (bm w.fv w.gp)
  have h2 := bm (bm h1 ((abs_of_pos hs.1).le.trans hs.2)) vv
  have h3 := bm (bm w.fv (le_refl |g (v l)|)) (speed_bound ht)
  have h4 := bm (bm w.dp vv) vv
  rw [← abs_mul,hk]
  exact (bs (ba h2 h3) h4).trans (le_of_eq (by ring))

end Branch
end
end PKChord.Move
