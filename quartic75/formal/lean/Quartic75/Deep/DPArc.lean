import Quartic75.Deep.DPArcParam

/-!
# Variation along the signed arc coordinate

Only the moving endpoints need this estimate. Their separation from
s = 0 permits direct implicit differentiation of the squared radicals.
-/
namespace DeepChord
noncomputable section
open Quartic75 LateChord.ArcSize ArcSize Filter
open scoped Topology
open Dyadic.ChordForm (H delta delta_pos)
set_option autoImplicit false

namespace ArcSize
variable {l s : ℝ}

private theorem k_der (h : Inside l s) :
    HasDerivAt (k l) (2*Chart.m*s*k l s / (1-s^2)) s := by
  have hh := J_der (h.range.trans (by norm_num : (55/100:ℝ) < 1))
  apply ((hasDerivAt_const _ (tau l)).div hh (J_pos s).ne').congr_deriv
  unfold k
  field_simp [(J_pos s).ne', show 1-s^2 ≠ 0 by linarith only [h.base]]
  ring

private theorem local_inside (h : Inside l s) : ∀ᶠ t in 𝓝 s, Inside l t := by
  filter_upwards [(continuous_abs.continuousAt.eventually (gt_mem_nhds h.range)),
    (k_der h).continuousAt.eventually (gt_mem_nhds h.kval)] with t ht hk
  exact ⟨h.turn,h.scale,ht,hk⟩

private theorem j_size (h : Inside l s) {a : ℝ} (ha : |a| ≤ 1) :
    |2*Chart.m*s*a / (1-s^2)| ≤ 1600 := by
  have hh := prod (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) m_size) h.range.le) ha
  have hp : 0 < 1-s^2 := by linarith only [h.base]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hh,h.base]

private theorem k_step (h : Inside l s) : Step (k l) s 1 1600 := by
  have hh : |k l s| ≤ 1 := by rw [abs_of_pos h.k_pos]; linarith only [h.kval]
  exact ⟨hh,_,j_size h hh,k_der h⟩

private theorem j_step (h : Inside l s) : Step J s (J s) (1600*J s) := by
  refine ⟨(abs_of_pos (J_pos s)).le,_,?_,J_der (h.range.trans (by norm_num))⟩
  have hh := j_size h (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [show -2*Chart.m*s*J s/(1-s^2) = -(2*Chart.m*s*1/(1-s^2))*J s by ring]
  exact prod (by rwa [abs_neg]) (abs_of_pos (J_pos s)).le

private theorem s_step (h : Inside l s) : Step (fun t => t) s 1 1 :=
  ⟨h.s_abs,1,by norm_num,hasDerivAt_id' _⟩

private theorem z_step (h : Inside l s) : Step (z l) s 1 2 := by
  have hh := ((Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (s_step h).sq).scale h.r_abs
  exact ⟨h.z_abs,(hh.mono le_rfl (show _ ≤ 2 by norm_num)).der⟩

private theorem delta_inv : |delta⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr delta_pos)]
  exact inv_le_one_of_one_le₀ (by linarith only [delta_bounds.1])

private theorem from_sq {f g : ℝ → ℝ} {a b : ℝ} (hd : DifferentiableAt ℝ f s)
    (hl : 1/1000 ≤ |f s|) (hu : |f s| ≤ 1) (hg : Step g s a b) (hb : b ≤ 2000)
    (eq : (fun t => (f t)^2) =ᶠ[𝓝 s] g) : Step f s 1 (10^6) := by
  obtain ⟨d,hd',hh⟩ := hg.der
  have he : 2*f s*deriv f s = d := by
    simpa using (hd.hasDerivAt.pow 2).unique (hh.congr_of_eventuallyEq eq)
  rw [←he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hd'
  refine ⟨hu,_,?_,hd.hasDerivAt⟩
  linarith only [hd',hb,mul_le_mul_of_nonneg_right hl (abs_nonneg (deriv f s))]

private theorem u_step (h : Inside l s) (hs : 2/1000 ≤ |s|) : Step (U l) s 1 (10^6) := by
  have hu : 1/1000 ≤ |U l s| := by
    rw [U,abs_mul,abs_of_nonneg (by linarith only [h.V_lower] : 0 ≤ V l s)]
    linarith only [mul_le_mul hs h.V_lower (by norm_num) (abs_nonneg _)]
  have hq : |(Data.q:ℝ)| ≤ 13 := by exact_mod_cast Data.q_size
  have hh := Step.const (l:=s) (show |(1:ℝ)| ≤ 1 by norm_num)
  have hg := (((((hh.sub (z_step h)).scale hq).sub hh).add (k_step h)).scale delta_inv)
  apply from_sq h.U_diff hu h.coords.1 hg (by norm_num)
  filter_upwards [local_inside h] with t ht
  rw [ht.U_sq,div_eq_inv_mul]

private theorem w_step (h : Inside l s) : Step (W l) s 1 (10^6) := by
  have hw : 1/1000 ≤ |W l s| := by
    rw [W,abs_neg]
    linarith only [h.D_lower,le_abs_self (D l s)]
  have hp : |(Data.p:ℝ)| ≤ 13 := by exact_mod_cast Data.p_size
  have hh := Step.const (l:=s) (show |(1:ℝ)| ≤ 1 by norm_num)
  have hg := ((hh.sub ((hh.sub (z_step h)).scale hp)).sub (k_step h)).scale delta_inv
  apply from_sq h.W_diff hw h.coords.2 hg (by norm_num)
  filter_upwards [local_inside h] with t ht
  rw [ht.W_sq,div_eq_inv_mul]

private theorem Hstep (h : Inside l s) {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Step (fun t => H a b c (z l t)) s 18000 36000 := by
  have hz := z_step h
  have hh := ((Step.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add
    (hz.sq.scale (prod m2 hc))
  exact hh.mono (by norm_num) (by norm_num)

theorem Fstep (h : Inside l s) (hs : 2/1000 ≤ |s|) : Step (F l) s (10^6*J s) (10^14*J s) := by
  have h₁ := Hstep h a0_size a1_size a2_size
  have h₂ := Hstep h a3_size a4_size a5_size
  have hh := (h₂.mul (u_step h hs)).sub (h₁.mul (w_step h))
  have hp := (((s_step h).scale (prod (show |(2:ℝ)| ≤ 2 by norm_num) h.r_abs)).mul
    (j_step h)).mul hh
  have hi := ((z_step h).inv h.z_pos.ne' h.z_inv).sq
  change Step (fun t => F l t) _ _ _
  unfold F
  simp only [div_eq_mul_inv,←inv_pow]
  exact (hp.mul hi).mono (by linarith only [J_pos s]) (by linarith only [J_pos s])
end ArcSize

theorem Inside.Fs_bound {l s : ℝ} (h : Inside l s) (hs : 2/1000 ≤ |s|) :
    |Cap75.d2 F l s| ≤ 10^14 * J s := (Fstep h hs).first

end
end DeepChord
