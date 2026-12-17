import Quartic75.Exterior.PKArcJet

/-!
# Vanishing of the height derivative of the radicand at both turns

A uniform bound on the mixed derivative controls the first height
derivative by distance to either endpoint.
-/
namespace PKChord.Arc
open Quartic75 LateChord.ArcSize Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1

theorem span_size (ht : Good l) : |b l-a l| ≤ 1/5 := by
  rw [abs_of_pos (sub_pos.mpr ht.turns.order)]
  linarith only [ht.low.1,ht.turn.2]

theorem z_speed (ht : Good l) (hs : s ∈ I) : |-6*(b l-a l)*t s| ≤ 1 := by
  have h := (abs_of_nonneg (t_nn hs)).le.trans (t_bound s)
  exact (prod (prod (show |(-6:ℝ)| ≤ 6 by norm_num) (span_size ht)) h).trans (by norm_num)

theorem z_s (ht : Good l) (hs : s ∈ I) : Step (z l) s 1 1 :=
  ⟨z_abs ht hs,_,z_speed ht hs,z_der l s⟩

theorem t_s (hs : s ∈ I) : Step t s 1 1 := by
  refine ⟨t_abs hs,1-2*s,abs_le.mpr ⟨by linarith only [hs.2],by linarith only [hs.1]⟩,?_⟩
  apply ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv
  ring

private def speed (l s : ℝ) := m*(-6*(b l-a l)*t s)/z l s

private lemma speed_size (ht : Good l) (hs : s ∈ I) : |speed l s| ≤ 2000 := by
  rw [speed,div_eq_mul_inv]
  exact (prod (prod m_size (z_speed ht hs)) (iz_abs ht hs)).trans (by norm_num)

private lemma js (ht : Good l) (hs : s ∈ I) : HasDerivAt (J l) (J l s*speed l s) s := by
  apply (JJ_der (ht.z_pos hs)).congr_deriv
  unfold J speed z
  ring

theorem J_s (ht : Good l) (hs : s ∈ I) : Step (J l) s 1 2000 :=
  ⟨J_abs ht hs,_,(prod (J_abs ht hs) (speed_size ht hs)).trans (by norm_num),js ht hs⟩

theorem k_s (ht : Good l) (hs : s ∈ I) : Step (k l) s 2 4000 := by
  refine ⟨k_abs ht hs,-(k l s*speed l s),?_,?_⟩
  · rw [abs_neg]
    exact (prod (k_abs ht hs) (speed_size ht hs)).trans (by norm_num)
  · apply ((hasDerivAt_const s (tau l)).div (js ht hs) (J_pos l s).ne').congr_deriv
    unfold k
    field_simp [(J_pos l s).ne']
    ring

theorem D_s (ht : Good l) (hs : s ∈ I) : Step (D l) s 30 (10^4) := by
  have h := Step.const (l:=s) (show |(1:ℝ)| ≤ 1 by norm_num)
  exact ((((h.sub (z_s ht hs)).scale q_size).sub h).sub (k_s ht hs)).mono (by norm_num) (by norm_num)

private lemma zl_s (ht : Good l) (hs : s ∈ I) : Step (zl l) s 3 12 := by
  have h : Step H s 1 6 := ⟨H_abs hs,_,(prod (show |(6:ℝ)| ≤ 6 by norm_num) (t_abs hs)).trans
    (by norm_num),H_der s⟩
  exact ((Step.const (Move.bp_size ht)).sub (h.scale (minus (Move.bp_size ht) ht.a_bound))).mono
    (by norm_num) (by norm_num)

private lemma rate_s (ht : Good l) (hs : s ∈ I) : Step (rate l) s 8000 (10^5) := by
  have iz := (z_s ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)
  have hh := Step.const (l:=s) (prod (Move.bp_size ht) (ib_abs ht))
  unfold rate
  simp only [div_eq_mul_inv]
  exact ((((zl_s ht hs).mul iz).sub hh).scale m_size).mono (by norm_num) (by norm_num)

private lemma Dl_s (ht : Good l) (hs : s ∈ I) : Step (Dl l) s (10^5) (5*10^7) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_s ht hs)
  exact (((zl_s ht hs).scale q_size).neg.sub ((k_s ht hs).mul h)).mono (by norm_num) (by norm_num)

private lemma D_ends (ht : Good l) : D l 0 = 0 ∧ D l 1 = 0 := by
  constructor
  · simp only [D,z_zero,k,J_zero,div_one,qb,sub_self]
  · simp only [D,z_one,ht.k_one,kappa,sub_self]

private lemma Dl_ends (ht : Good l) : Dl l 0 = 0 ∧ Dl l 1 = 0 := by
  have h (s : ℝ) (hs : s ∈ I) (he : ∀ᶠ z in 𝓝 l, D z s = 0) : Dl l s = 0 :=
    (D_l ht hs).unique ((hasDerivAt_const l 0).congr_of_eventuallyEq he)
  exact ⟨h 0 (by norm_num) (ht.eventually.mono fun _ hx => (D_ends hx).1),
    h 1 (by norm_num) (ht.eventually.mono fun _ hx => (D_ends hx).2)⟩

theorem Dl_bound (ht : Good l) (hs : s ∈ I) : |Dl l s| ≤ 10^8*t s := by
  have hd (u : ℝ) (hu : u ∈ I) : DifferentiableAt ℝ (Dl l) u := (Dl_s ht hu).der.choose_spec.2.differentiableAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖deriv (Dl l) u‖ ≤ 5*10^7 := (Dl_s ht hu).first
  have hh (u : ℝ) (hu : u ∈ I) : |Dl l s-Dl l u| ≤ 5*10^7*|s-u| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _) hu hs
  obtain ⟨h0,h1⟩ := Dl_ends ht
  have hl := hh 0 (by norm_num)
  have hr := hh 1 (by norm_num)
  rw [h0,sub_zero,sub_zero,abs_of_nonneg hs.1] at hl
  rw [h1,sub_zero,abs_of_nonpos (sub_nonpos.mpr hs.2)] at hr
  unfold t
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_right hr hs.1]

end
end PKChord.Arc
