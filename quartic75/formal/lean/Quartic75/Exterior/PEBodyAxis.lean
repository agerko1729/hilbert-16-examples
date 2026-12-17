import Quartic75.Exterior.PEBodyJet
import Quartic75.Exterior.PEBodyBand
import Quartic75.Exterior.PEBodyFixed

/-! # Tracking intervals whose endpoints depend on height -/
namespace PeakEarly.Body
open Function Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s : ℝ} {v w : ℝ → ℝ}

structure Axis (v : ℝ → ℝ) (F : ℝ) : Prop where
  lo : a F ≤ v F
  hi : v F ≤ 1
  jet : Jet v F 1 4 (3*10^8)
  smooth : ContDiffAt ℝ 2 v F

def mix (v w : ℝ → ℝ) (F s : ℝ) := v F + (w F-v F)*s

theorem mix_mem (h : v F ≤ w F) (hs : s ∈ Icc (0:ℝ) 1) : mix v w F s ∈ Icc (v F) (w F) := by
  unfold mix
  constructor <;> nlinarith only [h,hs.1,hs.2]

theorem Axis.track (h : Axis v F) : Track v F :=
  ⟨h.jet.mono le_rfl (by norm_num) (by norm_num),h.lo,h.hi⟩

theorem Axis.mix (hv : Axis v F) (hw : Axis w F) (hg : Good F) (ho : v F ≤ w F)
    (hs : s ∈ Icc (0:ℝ) 1) : Track (fun x => Body.mix v w x s) F := by
  have h := mix_mem ho hs
  have hl := hv.lo.trans h.1
  have hu := h.2.trans hw.hi
  have ha : |Body.mix v w F s| ≤ 1 := (abs_of_pos (hg.turns.pos.trans_le hl)).le.trans hu
  have hb := hv.jet.add ((hw.jet.sub hv.jet).mul (Jet.const ((abs_of_nonneg hs.1).le.trans hs.2)))
  refine ⟨⟨ha,?_⟩,hl,hu⟩
  exact (hb.mono le_rfl (by norm_num) (by norm_num)).der

theorem Axis.lift (hv : Axis v F) (s : ℝ) : ContDiffAt ℝ 2 (fun p : ℝ×ℝ => v p.1) (F,s) :=
  hv.smooth.comp (f:=Prod.fst) (F,s) contDiffAt_fst

theorem Axis.smoothMix (hv : Axis v F) (hw : Axis w F) (s : ℝ) :
    ContDiffAt ℝ 2 (uncurry (Body.mix v w)) (F,s) :=
  (hv.lift s).add (((hw.lift s).sub (hv.lift s)).mul contDiffAt_snd)

theorem low_mem (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) : lowZ F s ∈ Icc (a F) (Z F) :=
  mix_mem (v:=a) (w:=Z) ht.lower.le ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩

theorem k_smooth {z : ℝ} (hp : 0 < z) : ContDiffAt ℝ 2 (uncurry kAt) (F,z) :=
  (contDiffAt_const.mul (contDiffAt_fst.sub (contDiffAt_snd.log hp.ne'))).exp

theorem u_smooth {z : ℝ} (hp : 0 < z) (hu : 0 < uAbs F z) : ContDiffAt ℝ 2 (uncurry uAbs) (F,z) := by
  have h := k_smooth (F:=F) hp
  have hv : ContDiffAt ℝ 2 (uncurry rad) (F,z) :=
    (((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).sub contDiffAt_const).sub h).div_const _
  exact hv.sqrt (Real.sqrt_pos.mp hu).ne'

theorem eu_smooth {z : ℝ} (hu : 0 < ue z) : ContDiffAt ℝ 2 ue z := by
  have h : ContDiffAt ℝ 2 (fun z => (q*(1-z)-1)/delta) z := by fun_prop
  exact h.sqrt (Real.sqrt_pos.mp hu).ne'

theorem ew_smooth {z : ℝ} (hw : 0 < we z) : ContDiffAt ℝ 2 we z := by
  have h : ContDiffAt ℝ 2 (fun z => (1-p+p*z)/delta) z := by fun_prop
  exact h.sqrt (Real.sqrt_pos.mp hw).ne'

theorem wa_smooth {z : ℝ} (hp : 0 < z) (hw : 0 < wAbs F z) : ContDiffAt ℝ 2 (uncurry wAbs) (F,z) := by
  have hv : ContDiffAt ℝ 2 (fun v : ℝ×ℝ => (1-p+p*v.2+kAt v.1 v.2)/delta) (F,z) :=
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).add (k_smooth hp)).div_const _
  exact hv.sqrt (Real.sqrt_pos.mp hw).ne'

theorem h1_smooth : ContDiff ℝ 2 H₁ := by unfold H₁ Dyadic.ChordForm.H; fun_prop
theorem h2_smooth : ContDiff ℝ 2 H₂ := by unfold H₂ Dyadic.ChordForm.H; fun_prop

end
end PeakEarly.Body
