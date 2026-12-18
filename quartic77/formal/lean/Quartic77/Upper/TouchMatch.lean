import Quartic77.Upper.TouchGauge

/-! Degree-free difference bounds on a real strip. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open scoped Topology
structure Duo (δ : ℝ) (n : ℕ) (u v : ℝ) : Prop where
  fst : |u| ≤ 10^n
  snd : |v| ≤ 10^n
  sub : |u-v| ≤ 10^n*δ
namespace Duo
variable {δ r u v w x : ℝ} {m n i : ℕ}
theorem positive (a : Duo δ n u v) : 0 ≤ δ :=
  nonneg_of_mul_nonneg_right ((abs_nonneg _).trans a.sub) (pow_pos (by norm_num) _)
theorem const (h : 0 ≤ δ) (hr : |r| ≤ 10^n) : Duo δ n r r :=
  ⟨hr,hr,by simp [h]⟩
theorem grow (a : Duo δ n u v) (hi : n ≤ i) : Duo δ i u v := by
  have hz : (10:ℝ)^n ≤ 10^i := pow_le_pow_right₀ (by norm_num) hi
  exact ⟨a.fst.trans hz,a.snd.trans hz,a.sub.trans (mul_le_mul_of_nonneg_right hz a.positive)⟩
theorem flip (a : Duo δ n u v) : Duo δ n (-u) (-v) := by
  refine ⟨by rw [abs_neg];exact a.fst,by rw [abs_neg];exact a.snd,?_⟩
  rw [neg_sub_neg,abs_sub_comm];exact a.sub

theorem plus (a : Duo δ n u v) (b : Duo δ m w x) :
    Duo δ (max n m + 1) (u+w) (v+x) := by
  have h : (10:ℝ)^n+10^m ≤ 10^(max n m + 1) := by
    have h₁ := pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (le_max_left n m)
    have h₂ := pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (le_max_right n m)
    rw [pow_succ];linarith only [h₁,h₂,pow_pos (show (0:ℝ)<10 by norm_num) (max n m)]
  refine ⟨(Cap77.Geom.plus a.fst b.fst).trans h,(Cap77.Geom.plus a.snd b.snd).trans h,?_⟩
  rw [show u+w-(v+x)=(u-v)+(w-x) by ring]
  exact (Cap77.Geom.plus a.sub b.sub).trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_right h a.positive)
theorem minus (a : Duo δ n u v) (b : Duo δ m w x) :
    Duo δ (max n m+1) (u-w) (v-x) := by
  simpa only [sub_eq_add_neg] using a.plus b.flip

theorem prod (a : Duo δ n u v) (b : Duo δ m w x) : Duo δ (n+m+1) (u*w) (v*x) := by
  have hj : (10:ℝ)^n*10^m ≤ 10^(n+m+1) := by
    rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨(Cap77.Geom.prod a.fst b.fst).trans hj,(Cap77.Geom.prod a.snd b.snd).trans hj,?_⟩
  rw [show u*w-v*x = u*(w-x)+(u-v)*x by ring,pow_succ,pow_add]
  have hh := Cap77.Geom.plus (Cap77.Geom.prod a.fst b.sub) (Cap77.Geom.prod a.sub b.snd)
  have hg := a.positive
  linarith only [hh,show 0 ≤ (10:ℝ)^n*10^m*δ by positivity]
theorem sq (a : Duo δ n u v) : Duo δ (n+n+1) (u^2) (v^2) := by
  simpa only [pow_two] using a.prod a
theorem inv (a : Duo δ n u v) (hx : 1/10^i ≤ u) (hy : 1/10^i ≤ v) :
    Duo δ (n+i+i) u⁻¹ v⁻¹ := by
  have hp : 0 < (10:ℝ)^i := pow_pos (by norm_num) _
  have hu := (one_div_pos.mpr hp).trans_le hx
  have hv := (one_div_pos.mpr hp).trans_le hy
  have hx' : |u⁻¹| ≤ 10^i := by rw [abs_of_pos (inv_pos.mpr hu),inv_le_comm₀ hu hp,←one_div];exact hx
  have hy' : |v⁻¹| ≤ 10^i := by rw [abs_of_pos (inv_pos.mpr hv),inv_le_comm₀ hv hp,←one_div];exact hy
  have hl : (10:ℝ)^i ≤ 10^(n+i+i) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hx'.trans hl,hy'.trans hl,?_⟩
  rw [show u⁻¹-v⁻¹ = -((u-v)*u⁻¹*v⁻¹) by field_simp;ring,abs_neg,pow_add,pow_add]
  exact (Cap77.Geom.prod (Cap77.Geom.prod a.sub hx') hy').trans_eq (by ring)

theorem slope {n : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ band)
    (hf : ∀ y ∈ band, Duo |y-x| n (f y) (f x)) : |deriv f x| ≤ 10^n := by
  rw [←Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hf y hy).sub
end Duo

end
end Full77.Touch
