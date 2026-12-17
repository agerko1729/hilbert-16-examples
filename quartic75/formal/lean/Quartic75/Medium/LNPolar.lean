import Quartic75.Medium.LNPolarBounds
import Quartic75.Medium.LNPolarInv
import Quartic75.Medium.LNEnergy

/-!
# The polar energy chart for the lower cap

The slope estimate holds down to radius zero. Integrating it
on short and long segments places both endpoints strictly
outside the required height range. The inverse is well defined
and continuously differentiable on the whole open height band.
-/
namespace Mid75
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/100:ℝ) 19
local notation "H" => Ioo (1/1000:ℝ) 40

namespace Polar

private theorem r_bound (hr : r ∈ Icc (0:ℝ) 19) : |r| ≤ 20 :=
  (abs_of_nonneg hr.1).le.trans (hr.2.trans (by norm_num))

theorem diff (hr : r ∈ Icc (0:ℝ) 19) : DifferentiableAt ℝ (A b s) r :=
  (d2_has ((smooth (Energy.smooth (polar_tile (r_bound hr)))).differentiableAt
    (by norm_num))).differentiableAt

theorem range (hr : r ∈ Icc (0:ℝ) 19) :
    r^2/20 - 1/10^6 ≤ d2 (A b) s r ∧ d2 (A b) s r ≤ 4*r + 3*r^2 + 1/10^6 := by
  have ht := polar_tile (b := b) (s := s) (r_bound hr)
  rw [radial ((Energy.smooth ht).differentiableAt (by norm_num))]
  exact slope hr (Energy.first ht) (Energy.second ht)
    (t_error (component (r_bound hr) (abs_cos_le_one _)))
    (dt_error (component (r_bound hr) (abs_cos_le_one _))) (et_small b)

end Polar

theorem A_lower (hr : r ∈ J) : 1/10^6 ≤ d2 (A b) s r := by
  have h₀ : r ∈ Icc (0:ℝ) 19 := ⟨by linarith only [hr.1],hr.2⟩
  have h₁ := (Polar.range (b := b) (s := s) h₀).1
  linarith only [h₁,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hr.1 2]

theorem A_bottom (b : Bool) (s : ℝ) : A b s (1/100) < 1/1000 := by
  have hs : Icc (0:ℝ) (1/100) ⊆ Icc 0 19 := Icc_subset_Icc le_rfl (by norm_num)
  have hd (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/100)) : DifferentiableAt ℝ (A b s) r :=
    Polar.diff (hs hr)
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/100)) : deriv (A b s) r ≤ 1/20 := by
    change d2 (A b) s r ≤ _
    linarith only [(Polar.range (b := b) (s := s) (hs hr)).2,hr.2,pow_le_pow_left₀ hr.1 hr.2 2]
  have hp := (convex_Icc (0:ℝ) (1/100)).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => h x (interior_subset hx))
    0 (by norm_num) (1/100) (by norm_num) (by norm_num)
  linarith only [hp,(abs_le.mp (Polar.origin b s)).2]

theorem A_top (b : Bool) (s : ℝ) : 40 < A b s 19 := by
  have h₁ : Icc (0:ℝ) 12 ⊆ Icc 0 19 := Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : Icc (12:ℝ) 19 ⊆ Icc 0 19 := Icc_subset_Icc (by norm_num) le_rfl
  have h0 : -(1/10^6)*(12-0) ≤ A b s 12 - A b s 0 := by
    refine Polar.growth (by norm_num) (fun x hx => Polar.diff (h₁ hx)) ?_
    intro x hx
    change _ ≤ d2 (A b) s x
    linarith only [(Polar.range (b := b) (s := s) (h₁ hx)).1,sq_nonneg x]
  have h1 : 7*(19-12) ≤ A b s 19 - A b s 12 := by
    refine Polar.growth (by norm_num) (fun x hx => Polar.diff (h₂ hx)) ?_
    intro x hx
    change _ ≤ d2 (A b) s x
    linarith only [(Polar.range (b := b) (s := s) (h₂ hx)).1,
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤12) hx.1 2]
  linarith only [h0,h1,(abs_le.mp (Polar.origin b s)).1]

theorem polarData (b : Bool) : Polar.Data b :=
  ⟨fun h => A_smooth h,fun h => A_lower h,A_bottom b,A_top b⟩

theorem R_mem (hh : h ∈ H) : R b s h ∈ Ioo (1/100:ℝ) 19 :=
  ((polarData b).spec hh).1

theorem A_R (hh : h ∈ H) : A b s (R b s h) = h :=
  ((polarData b).spec hh).2

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A b s r = h) : R b s h = r :=
  (polarData b).unique hh hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R b)) (s,h) :=
  (polarData b).inv_smooth hh

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R b x (h x))
      ((h'-d1 (A b) s (R b s (h s))) / d2 (A b) s (R b s (h s))) s := by
  simpa only [id_eq, mul_one] using (polarData b).deriv_path hh (hasDerivAt_id s) hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R b x h) (-d1 (A b) s (R b s h) / d2 (A b) s (R b s h)) s := by
  simpa only [zero_sub] using R_along (b := b) (h := fun _ => h) hh (hasDerivAt_const s h)

theorem R_h (hh : h ∈ H) : HasDerivAt (R b s) (d2 (A b) s (R b s h))⁻¹ h := by
  simpa only [id_eq, mul_zero, sub_zero, one_div] using
    (polarData b).deriv_path (y := id) hh (hasDerivAt_const h s) (hasDerivAt_id h)

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R b s h - R b s h'| ≤ 10^6 * |h-h'| := by
  have hd := (polarData b).distance (s := s) (Ioo_subset_Icc_self (R_mem (b := b) (s := s) hh))
    (Ioo_subset_Icc_self (R_mem (b := b) (s := s) hh'))
  rwa [A_R hh,A_R hh'] at hd

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R true s h - R false s h'| ≤ 10^160 * tiny := by
  have hr := Ioo_subset_Icc_self (R_mem (b := true) (s := s) hh)
  have hr' := Ioo_subset_Icc_self (R_mem (b := false) (s := s) hh')
  have hdiff := (polarData false).distance (s := s) hr hr'
  have hA := Polar.A_close (s := s) (Polar.rad hr)
  rw [A_R hh,abs_sub_comm] at hA
  rw [A_R hh'] at hdiff
  have he := abs_sub_le (A false s (R true s h)) h h'
  linarith only [he,hdiff,hA,hd,tiny_pos]

#print axioms polarData
#print axioms R_smooth
#print axioms R_s
#print axioms R_h
#print axioms R_close

end
end Mid75
