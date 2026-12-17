import Quartic75.Exterior.PEBodyMiddle
import Quartic75.Exterior.PEPanelData
import Quartic75.Exterior.PELowPhase

/-! # The fixed upper endpoint of the middle-panel approximation -/
namespace PeakEarly.Verify.Middle
open Quartic75 Set MeasureTheory LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s z : ℝ}

def integrand (F z : ℝ) := EW F z-EU F z
def unit (F s : ℝ) := (patchC F).gap*integrand F ((patchC F).z s)

theorem ordered (ht : Good F) : (patchC F).ordered :=
  ⟨by change 1/20 ≤ Z F; linarith only [ht.lower,ht.small],(ht.ZY.trans ht.yr_gt).le⟩

theorem mem (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) : (patchC F).z s ∈ Icc (Z F) Ym :=
  Body.mix_mem (v:=Z) (w:=fun _ => Ym) (ht.ZY.trans ht.yr_gt).le hs

theorem phase (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) :
    (patchC F).phase s = kAt F ((patchC F).z s) := by
  change -K (l F)*((Z F+(Ym-Z F)*0)/(patchC F).z s)^Chart.m = _
  rw [mul_zero,add_zero,← ht.kAt_Z,LowPhase.kin F ht.Zp (ht.Zp.trans_le (mem ht hs).1)]

theorem int_cont (ht : Good F) (hz : z ∈ Icc (Z F) Ym) : ContinuousAt (integrand F) z :=
  (((Body.EW_smooth ht hz).sub (Body.EU_smooth ht hz)).continuousAt.comp_of_eq
    (continuousAt_const.prodMk continuousAt_id) rfl)

theorem unit_cont (ht : Good F) : ContinuousOn (unit F) (Icc (0:ℝ) 1) := by
  intro s hs
  have hz : ContinuousAt ((patchC F).z) s := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  exact ((int_cont ht (mem ht hs)).comp hz).const_mul _ |>.continuousWithinAt

theorem unit_eq (F : ℝ) : (∫ s in (0:ℝ)..1, unit F s) = ∫ z in Z F..Ym, integrand F z := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (a:=(0:ℝ)) (b:=1) (integrand F) (Ym-Z F) (Z F)
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [show Z F + (Ym-Z F) = Ym by ring] at he
  unfold unit
  rw [intervalIntegral.integral_const_mul]
  exact he

theorem Y_gap (ht : Good F) : |Ym-Y F| ≤ 1/10^80 := by
  rw [Ym,Y,LowChord.Q_eq,LowChord.Q_eq,show
    (1-(Data.d:ℝ)^2-(epX false)^2) - (1-(Data.d:ℝ)^2-(r F)^2) =
      (epX false-r F)*(-epX false-r F) by ring]
  have ha : |epX false-r F| ≤ 1/10^85 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.right.2.le)]
    linarith only [ht.right.1]
  have hb : |-epX false-r F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [LowChord.ep_left.1,LowChord.ep_left.2,ht.right.1,ht.right.2]
  exact (prod ha hb).trans (by norm_num)

private lemma int_size (ht : Good F) (hz : z ∈ Icc (Z F) Ym) :
    |integrand F z| ≤ 10^10 ∧ |EU F z| ≤ 10^10 := by
  have hu : z ≤ 1 := by linarith only [hz.2,Ym_bounds.2]
  have hc : Body.Track (fun _ => z) F :=
    ⟨(Jet.const ((abs_of_pos (ht.Zp.trans_le hz.1)).le.trans hu)).mono
      le_rfl (by norm_num) (by norm_num),ht.lower.le.trans hz.1,hu⟩
  have h₁ := (hc.EUjet ht hz).val
  have h₂ := (hc.EWjet ht).val
  exact ⟨(minus h₂ h₁).trans (by norm_num),h₁.trans (by norm_num)⟩

private lemma tail_size (ht : Good F) {f : ℝ → ℝ}
    (hf : ∀ z ∈ Icc (Z F) Ym, |f z| ≤ 10^10) : |∫ z in Y F..Ym, f z| ≤ 1/10^70 := by
  have hb : |∫ z in Y F..Ym, f z| ≤ 10^10*|Ym-Y F| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    intro t ht'
    have hv := uIoc_subset_uIcc ht'
    rw [uIcc_of_le ht.yr_gt.le] at hv
    exact hf _ ⟨ht.ZY.le.trans hv.1,hv.2⟩
  linarith only [hb,Y_gap ht]

theorem endpoint_error (ht : Good F) :
    |(∫ s in (0:ℝ)..1, unit F s)-patch F| ≤ 3/10^70 := by
  have hi {x y : ℝ} (hx : Z F ≤ x) (ho : x ≤ y) (hy : y ≤ Ym) :
      IntervalIntegrable (integrand F) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ho]
    exact fun _ hz => (int_cont ht ⟨hx.trans hz.1,hz.2.trans hy⟩).continuousWithinAt
  rw [unit_eq,← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl ht.ZY.le ht.yr_gt.le) (hi ht.ZY.le ht.yr_gt.le le_rfl)]
  rw [show patch F = (∫ z in Z F..Y F, integrand F z) - 2*(∫ z in Y F..Ym, EU F z) by rfl,
    show ∀ u v w : ℝ, u+v-(u-2*w) = v+2*w by intros; ring]
  have h₁ := tail_size ht (fun _ hz => (int_size ht hz).1)
  have h₂ := tail_size ht (fun _ hz => (int_size ht hz).2)
  exact (plus h₁ (prod (show |(2:ℝ)| ≤ 2 by norm_num) h₂)).trans (by norm_num)

end
end PeakEarly.Verify.Middle
