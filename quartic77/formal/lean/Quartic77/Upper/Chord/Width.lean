import Quartic77.Model.Normalized

/-! # Error proportional to the width even as the wall contacts coalesce -/
namespace Quartic77.Chord.Exact
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open Cap77 (d1 d2)
open scoped Topology
noncomputable section
variable {i : Bool} {h x : ℝ}

private theorem partial_cont (e : Rect i h x) : ContinuousAt (d1 (E i) h) x := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry (E i)) p (1,0)) (h,x) :=
    (e.E_smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hg : ContinuousAt (uncurry (d1 (E i))) (h,x) := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [e.eventually] with p hp
    exact Cap77.d1_eq hp.E_smooth.differentiableAt_one
  exact hg.comp (f := fun t => (h,t)) (continuousAt_const.prodMk continuousAt_id)

theorem slope_radius {C : ℝ} (hh : h ∈ band i)
    (hr : ∀ x ∈ Icc (L h) (R h), |defect x (Y i h x)| ≤ C) :
    |deriv test h + (P (R h) wall - P (L h) wall)| ≤ C*(R h-L h) := by
  have he := endpoints hh
  have hab := he.contacts.ab.le
  let f := d1 (E i) h
  let g := deriv (endpoint i h)
  have hf : IntervalIntegrable f volume (L h) (R h) :=
    ContinuousOn.intervalIntegrable_of_Icc hab (fun _ hx => (partial_cont
      (rect_chord hh hx)).continuousWithinAt)
  have hg : IntervalIntegrable g volume (L h) (R h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    have hc : ContinuousAt (deriv (endpoint i h)) x :=
      ((rect_chord hh hx).ep_smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact hc.continuousWithinAt
  have ht : (∫ x in L h..R h, g x) = endpoint i h (R h) - endpoint i h (L h) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hg
    rw [uIcc_of_le hab]
    exact fun _ hx => (rect_chord hh hx).ep_smooth.differentiableAt_one.hasDerivAt
  have hc : (∫ x in L h..R h, f x-g x) =
      deriv test h + (P (R h) wall - P (L h) wall) := by
    rw [intervalIntegral.integral_sub hf hg,ht,(local_deriv hh).deriv]
    unfold endpoint Leibniz.integral f
    rw [leftwall hh,rightwall hh]
    ring
  have hl (x : ℝ) (hx : x ∈ uIoc (L h) (R h)) : ‖f x-g x‖ ≤ C := by
    rw [uIoc_of_le hab] at hx
    have h' := Ioc_subset_Icc_self hx
    have e := rect_chord hh h'
    have hn := e.patch.near.X
    change |d1 (E i) h x - deriv (endpoint i h) x| ≤ C
    rw [e.identity,abs_div,abs_of_pos (zero_lt_one.trans hn)]
    exact (div_le_self (abs_nonneg _) hn.le).trans (hr _ h')
  have hz := intervalIntegral.norm_integral_le_of_norm_le_const hl
  rw [hc,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hz
  exact hz

theorem slope_width (hh : h ∈ band i) :
    |deriv test h + (P (R h) wall - P (L h) wall)| ≤ err i*(R h-L h) :=
  slope_radius hh (fun _ hx => (rect_chord hh hx).patch.error)

theorem width_floor (hh : h ∈ band i) : h ≤ R h-L h := by
  have he := endpoints hh
  have hx : 0 ≤ R h-ξ := sub_nonneg.mpr he.contacts.b_gt.le
  have hr := (he.small ⟨he.contacts.ab.le,le_rfl⟩).le
  have hw := (abs_le.mp (wall_model hr)).1
  rw [he.contacts.right,abs_of_nonneg hx] at hw
  rw [abs_of_nonneg hx] at hr
  have hc : 1/2 ≤ κ^2 := by nlinarith only [κ_range.1]
  have hd : (rad i)^2 + (R h - ξ) ≤ 1/2 :=
    by nlinarith only [rad_pos i,rad_small i,hr]
  have hp := mul_le_mul_of_nonneg_right hc hh.1.le
  have hq := mul_le_mul_of_nonneg_right hd hx
  have hl : L h < ξ := he.contacts.a_lt
  linarith only [hw,hp,hq,hl]

end
end Quartic77.Chord.Exact
