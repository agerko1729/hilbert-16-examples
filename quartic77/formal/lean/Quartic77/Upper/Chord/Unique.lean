import Quartic77.Upper.Chord.Compare
import Quartic77.Macro.FortyTwo

/-! # At most one crossing in each of the 21 brackets -/
namespace Center77.Upper
open Set Quartic77.Fixed
noncomputable section

theorem contact_unique (j : Bool) (t : Quartic77.Chord.Frame) :
    (zeros (disp j) t.window.closed).Subsingleton := by
  have he : 1/G ≤ 1/10^410 := one_div_le_one_div_of_le (by positivity) (G_ge _ (by decide))
  have hs : t.window.closed ⊆ Scalar.launch := fun _ hx =>
    ⟨t.range.1.trans_le hx.1,hx.2.trans_lt (t.range.2.trans (by norm_num))⟩
  exact ((genuine j).restrict hs).strict ordConnected_Icc (fun _ hx => he.trans_lt (t.slope hx))

variable {D J : ℝ → ℝ} {X : Set ℝ} {a b : ℝ}

/-- Between two crossings the derivative of the weighted return vanishes. -/
theorem Estimate.weighted_pair (h : Estimate D J X) (hl : a < b) (hu : Icc a b ⊆ X)
    (ha : D a = 0) (hb : D b = 0) :
    ∃ x ∈ Ioo a b, |J x + deriv J x/2789| ≤ 2/G := by
  let Y := fun x => Real.exp (2789*x)*D x
  have hd (x : ℝ) (hx : x ∈ X) :
      HasDerivAt Y (Real.exp (2789*x)*(2789*D x+deriv D x)) x := by
    apply ((((hasDerivAt_id' x).const_mul 2789).exp).mul (h.diff x hx).hasDerivAt).congr_deriv
    ring
  have hc : ContinuousOn Y (Icc a b) := fun x hx => (hd x (hu hx)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hz⟩ := exists_deriv_eq_zero hl hc (by simp [Y,ha,hb])
  have hh := hu (Ioo_subset_Icc_self ht)
  rw [(hd t hh).deriv,mul_eq_zero] at hz
  have he := hz.resolve_left (Real.exp_pos _).ne'
  have hv := abs_le.mp (h.value t hh)
  have hs := abs_le.mp (h.slope t hh)
  refine ⟨t,ht,abs_le.mpr ?_⟩
  rw [show 2/G = 2*(1/G) by ring]
  constructor <;> linarith only [he,hv.1,hv.2,hs.1,hs.2]

theorem Estimate.weighted (h : Estimate D J X) (ho : X.OrdConnected)
    (hd : ∀ t ∈ X, 2/G < |J t+deriv J t/2789|) : (zeros D X).Subsingleton := by
  intro a ha b hb
  wlog hw : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hw)).symm
  by_contra hn
  have hu := ho.out ha.1 hb.1
  obtain ⟨t,ht,hz⟩ := h.weighted_pair (lt_of_le_of_ne hw hn) hu ha.2 hb.2
  exact (hd t (hu (Ioo_subset_Icc_self ht))).not_ge hz

open Low77 Low77.Turn
variable {f sign : ℝ}

theorem probe_unique (p : Probe f sign) (j : Bool) :
    (zeros (actual j) (within f)).Subsingleton := by
  have hs : within f ⊆ domain := fun _ hx => (p.regular _ hx).high.span.good.range
  apply ((at_height j).restrict hs).weighted ordConnected_Icc
  intro x hx
  rw [(p.regular x hx).testS,show test x+2789*(testS x-test x)/2789=testS x by ring]
  have hp := (p.slope x hx).trans (le_abs_self _)
  rw [abs_mul,p.direction,one_mul] at hp
  rw [show 2/G = 2*(1/G) by ring]
  linarith only [hp,tolerance]

open Low77.Cert Low77.Packed.Data in
theorem mid_unique (j : Bool) (i : Fin 7) :
    (zeros (actual j) (within (place i).height)).Subsingleton := by
  obtain ⟨hv,hs⟩ := arc_checks i
  fin_cases i
  · exact probe_unique (ready5.probe check5 hv hs) j
  · exact probe_unique (ready6.probe check6 hv hs) j
  · exact probe_unique (ready7.probe check7 hv hs) j
  · exact probe_unique (ready8.probe check8 hv hs) j
  · exact probe_unique (ready9.probe check9 hv hs) j
  · exact probe_unique (ready10.probe check10 hv hs) j
  · exact probe_unique (ready11.probe check11 hv hs) j

theorem reference_mono : Monotone ref := by
  intro a b h
  rw [← neg_le_neg_iff, log_reference,log_reference,Real.exp_le_exp]
  linarith only [h]

theorem first_unique (j : Bool) : (zeros (actual j) (Icc (-30) (-10))).Subsingleton := by
  have hu : Icc (-30) (-10) ⊆ domain := fun _ hx => (first.good _ hx).range
  have h := (at_height j).restrict hu
  intro a ha b hb
  wlog hw : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hw)).symm
  by_contra hn
  obtain ⟨x,hx,he⟩ := h.pair (lt_of_le_of_ne hw hn) (Icc_subset_Icc ha.1.1 hb.1.2) ha.2 hb.2
  have hr := bottom hb.1.1 (by linarith only [hb.1.2])
  have hs := bottom (ha.1.1.trans hx.1.le) (by linarith only [hx.2,hb.1.2])
  linarith only [(abs_le.mp (h.small hb.1 hb.2)).2,hr.1.1,hb.1.2,reference_mono hx.2.le,
    hs.2.1,(abs_le.mp he).2,inverse_tiny]

theorem second_unique (j : Bool) : (zeros (actual j) (Icc (-10) (-5))).Subsingleton := by
  have hu : Icc (-10) (-5) ⊆ domain := fun _ hx => (second.good _ hx).range
  apply ((at_height j).restrict hu).strict ordConnected_Icc
  intro x hx
  have hs := (bottom (F:=x) (by linarith only [hx.1]) hx.2).2.2
  linarith only [hs,ref_small hx.1,inverse_tiny,neg_le_abs (deriv test x)]

theorem third_unique (j : Bool) : (zeros (actual j) (Icc f3 g3)).Subsingleton := by
  have hu : Icc f3 g3 ⊆ domain := fun _ hx => (third.good _ hx).range
  apply ((at_height j).restrict hu).strict ordConnected_Icc
  intro x hx
  have hl := exp_f3.symm.trans_le (Real.exp_le_exp.mpr hx.1)
  have hr := (Real.exp_le_exp.mpr hx.2).trans_eq exp_g3
  have h := low_of (F:=x) (by linarith only [f3_left,hx.1]) (hr.trans (by norm_num))
  linarith only [h.slope_band.1,ref_neg x,West.gap_mid h hl hr,inverse_tiny,le_abs_self (deriv test x)]

theorem fourth_unique (j : Bool) : (zeros (actual j) (Icc f4 g4)).Subsingleton := by
  have hu : Icc f4 g4 ⊆ domain := fun _ hx => (fourth.good _ hx).range
  apply ((at_height j).restrict hu).strict ordConnected_Icc
  intro x hx
  have hl := exp_f4.symm.trans_le (Real.exp_le_exp.mpr hx.1)
  have hr := (Real.exp_le_exp.mpr hx.2).trans_eq exp_g4
  have ht : -10 ≤ x := by linarith only [f3_left,third_width,next_width,hx.1]
  have h := low_of (F:=x) (by linarith only [ht]) hr
  linarith only [h.slope_band.2,ref_small ht,West.gap_high h hl,inverse_tiny,neg_le_abs (deriv test x)]

end
end Center77.Upper
