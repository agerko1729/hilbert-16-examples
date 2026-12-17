import Quartic75.Exterior.PEBodyMiddle
import Quartic75.Exterior.PEBodyTips

/-! # Moving middle intervals after affine substitution -/
namespace PeakEarly.Body
open Function Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false

private def signD (i : Bool) (x t : ℝ) := if i then EW x t - EU x t else EU x t
private def pull (i : Bool) (v w : ℝ → ℝ) (x s : ℝ) := (w x-v x)*signD i x (mix v w x s)

variable {F s : ℝ} {v w : ℝ → ℝ}

private lemma span (i : Bool) (ht : Good F)
    (hh : ∀ x, Good x → Axis v x ∧ Axis w x ∧ Z x ≤ v x ∧ v x ≤ w x ∧ w x ≤ Ym) :
    Jet (fun x => ∫ z in v x..w x, signD i x z) F (10^31) (10^31) (10^31) := by
  have he : (fun x => ∫ z in v x..w x, signD i x z) = fixed (pull i v w) := by
    funext x
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
      (signD i x) (w x-v x) (v x)
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at h
    unfold fixed pull mix
    rw [intervalIntegral.integral_const_mul,← h]
    simp only [add_comm (v x)]
  rw [he]
  apply fixed_jet ht
  · intro x hx s hs
    obtain ⟨hv,hw,hl,ho,hr⟩ := hh x hx
    have hm := mix_mem ho ⟨hs.1.le,hs.2.le⟩
    have hq : mix v w x s ∈ Icc (Z x) Ym := ⟨hl.trans hm.1,hm.2.trans hr⟩
    have hf : ContDiffAt ℝ 2 (uncurry (signD i)) (x,mix v w x s) := by
      cases i
      · exact EU_smooth hx hq
      · exact (EW_smooth hx hq).sub (EU_smooth hx hq)
    exact ((hw.lift s).sub (hv.lift s)).mul
      (hf.comp (f:=fun p : ℝ×ℝ => (p.1,mix v w p.1 p.2)) (x,s)
        (contDiffAt_fst.prodMk (hv.smoothMix hw s)))
  · intro x hx s hs
    obtain ⟨hv,hw,hl,ho,hr⟩ := hh x hx
    have hm := mix_mem ho ⟨hs.1.le,hs.2.le⟩
    have hq : mix v w x s ∈ Icc (Z x) Ym := ⟨hl.trans hm.1,hm.2.trans hr⟩
    have ht' := hv.mix hw hx ho ⟨hs.1.le,hs.2.le⟩
    have hu := ht'.EUjet hx hq
    have hw' := ht'.EWjet hx
    have he' := hw.jet.sub hv.jet
    cases i
    · exact (he'.mul hu).mono (by norm_num) (by norm_num) (by norm_num)
    · exact (he'.mul (hw'.sub hu)).mono (by norm_num) (by norm_num) (by norm_num)

theorem patch_jet (h : Good F) : Jet patch F (3*10^31) (3*10^31) (3*10^31) := by
  have hl := span (v:=Z) (w:=Y) true h
    (fun _ ht => ⟨axis_Z ht,axis_Y ht,le_rfl,ht.ZY.le,ht.yr_gt.le⟩)
  have hr := span (v:=Y) (w:=fun _ => Ym) false h
    (fun _ ht => ⟨axis_Y ht,axis_M ht,ht.ZY.le,ht.yr_gt.le,le_rfl⟩)
  have hh := hl.sub (hr.scale (show |(2:ℝ)| ≤ 2 by norm_num))
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

end
end PeakEarly.Body
