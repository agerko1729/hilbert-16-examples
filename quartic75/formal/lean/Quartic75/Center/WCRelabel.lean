import Quartic75.Center.CCNominalCount
import Quartic75.Center.WCBracket
import Quartic75.Center.WCNominal
import Quartic75.Center.WCIntegral

/-! # A slope margin from two wide-chord evaluations -/

namespace WideChord
noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem h_mono : StrictMonoOn h right := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun b hb => (h_der hb).continuousAt.continuousWithinAt)
  exact fun b hb => lt_of_lt_of_le (by norm_num) (h_slope (interior_subset hb)).1

theorem dlabel {b : ℝ} (hb : b ∈ right) :
    deriv I b = deriv Center75.Nominal.test (h b) * deriv h b := by
  have hd := (Center75.Nominal.smooth (h_bounds hb)).differentiableAt_one.hasDerivAt
  have he : I =ᶠ[𝓝 b] Center75.Nominal.test ∘ h :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun _ hx => nominal hx)
  exact ((hd.comp b (h_der hb)).congr_of_eventuallyEq he).deriv

namespace Bracket
variable (q : Bracket)

private theorem subset : Icc q.lo q.hi ⊆ right := Icc_subset_Ioo q.mem_lo.1 q.mem_hi.2

/-- The decrease of I exceeds 2e-100 over an interval of width at
    most 1e-79. Its derivative varies there by at most 1e-29. -/
theorem slope_b {b : ℝ} (hb : b ∈ Icc q.lo q.hi) : deriv I b < -(1/10^21) := by
  have hw := q.width
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope I q.ordered
    (fun x hx => (ider (q.subset hx)).continuousAt.continuousWithinAt)
    (fun x hx => (ider (q.subset (Ioo_subset_Icc_self hx))).differentiableWithinAt)
  have hr : deriv I c < -(2/10^21) := by
    rw [he]
    apply (div_lt_iff₀ (sub_pos.mpr q.ordered)).mpr
    linarith only [hw,q.pos,q.neg]
  have ha : |b-c| ≤ 1/10^79 := abs_le.mpr
    ⟨by linarith only [hc.2,hb.1,hw],by linarith only [hc.1,hb.2,hw]⟩
  have hd := (abs_le.mp (ilip (q.subset hb) (q.subset (Ioo_subset_Icc_self hc)))).2
  linarith only [ha,hd,hr]

theorem slope_h {t : ℝ} (ht : t ∈ Icc (h q.lo) (h q.hi)) :
    1/10^22 < |deriv Center75.Nominal.test t| := by
  have hc : ContinuousOn h (Icc q.lo q.hi) :=
    fun b hb => (h_der (q.subset hb)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,rfl⟩ := intermediate_value_Icc q.ordered.le hc ht
  have hb' := q.subset hb
  have hp : 0 ≤ deriv h b := le_trans (by norm_num) (h_slope hb').1
  have hd : 1/10^21 < |deriv I b| := by
    linarith only [q.slope_b hb,neg_le_abs (deriv I b)]
  rw [dlabel hb',abs_mul,abs_of_nonneg hp] at hd
  have hi := mul_le_mul_of_nonneg_left (h_slope hb').2 (abs_nonneg (deriv Center75.Nominal.test (h b)))
  linarith only [hi,hd]

private theorem bound (n : ℕ) (hn : n ≤ 20000) : 1/Center75.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Center75.G_ge n hn)

def toWindows : Center75.WindowData 1 where
  lo _ := h q.lo
  hi _ := h q.hi
  sign _ := -1
  abs_sign _ := by norm_num
  windows _ := ⟨(h_bounds q.mem_lo).1,h_mono q.mem_lo q.mem_hi q.ordered,(h_bounds q.mem_hi).2⟩
  separated := by intro i j hij; omega
  left _ := by
    rw [neg_one_mul, ← nominal q.mem_lo]
    exact neg_lt_neg ((bound 100 (by decide)).trans_lt q.pos)
  right _ := by
    rw [neg_one_mul, ← nominal q.mem_hi]
    exact (bound 100 (by decide)).trans_lt (by linarith only [q.neg])
  slope _ _ ht := (bound 22 (by decide)).trans_lt (q.slope_h ht)

#print axioms toWindows
end Bracket
end
end WideChord

namespace Center75

theorem twenty_four_of_bracket (b : WideChord.Bracket) :
    (24 : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic75.field).encard :=
  count_of_windows b.toWindows

#print axioms twenty_four_of_bracket
end Center75

