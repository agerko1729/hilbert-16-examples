import Quartic75.Exterior.PEBodyTips

/-! # Vanishing of the height derivative at the lower turn -/
namespace PeakEarly.Body
open Quartic75 Set Filter LateChord.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}
local notation "I" => Icc (0:ℝ) 1

def lz (F s : ℝ) := deriv a F+(deriv Z F-deriv a F)*s^2
def lr (F s : ℝ) := (-q*lz F s-kAt F (lowZ F s)*(Chart.m*(1-lz F s/lowZ F s)))/delta

theorem low_track (ht : Good F) (hs : s ∈ I) : Track (fun x => lowZ x s) F :=
  (axis_a ht).mix (axis_Z ht) ht ht.lower.le ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩

theorem lz_der (ht : Good F) (s : ℝ) :
    HasDerivAt (fun x => lowZ x s) (lz F s) F := by
  have ha := ht.a_der.differentiableAt.hasDerivAt
  have hz := ((axis_Z ht).smooth.differentiableAt (by norm_num)).hasDerivAt
  exact ha.add ((hz.sub ha).mul_const (s^2))

theorem lr_der (ht : Good F) (hs : s ∈ I) :
    HasDerivAt (fun x => rad x (lowZ x s)) (lr F s) F := by
  have hd := lz_der ht s
  have kh := kder hd ((low_track ht hs).pos ht)
  exact (((((hd.const_sub 1).const_mul q).sub_const 1).sub kh).div_const delta).congr_deriv
    (by unfold lr; ring)

theorem lr_zero (h : Good F) : lr F 0 = 0 := by
  have he : (fun x => rad x (lowZ x 0)) =ᶠ[𝓝 F] fun _ => 0 := by
    filter_upwards [h.eventually] with x hx
    simp only [lowZ,zero_pow two_ne_zero,mul_zero,add_zero,rad,hx.turns.lo,sub_self,zero_div]
  exact (lr_der h (by norm_num)).unique ((hasDerivAt_const F 0).congr_of_eventuallyEq he)

private lemma zs (ht : Good F) (hs : s ∈ I) : Step (lowZ F) s 1 2 := by
  have hv := (low_track ht hs).jet.val
  have hd : HasDerivAt (lowZ F) ((Z F-a F)*(2*s)) s :=
    ((((hasDerivAt_id' s).pow 2).const_mul (Z F-a F)).const_add (a F)).congr_deriv (by ring)
  have h : |Z F-a F| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr ht.lower)]; linarith only [ht.small,ht.zl]
  refine ⟨hv,_,?_,hd⟩
  exact (prod h (prod (show |(2:ℝ)| ≤ 2 by norm_num)
    ((abs_of_nonneg hs.1).le.trans hs.2))).trans (by norm_num)

private lemma ls (ht : Good F) (hs : s ∈ I) : Step (lz F) s 12 16 := by
  have ha := (axis_a ht).jet.step.first
  have hz := (axis_Z ht).jet.step.first
  have hi : Step (fun x => x) s 1 1 :=
    ⟨(abs_of_nonneg hs.1).le.trans hs.2,1,by norm_num,hasDerivAt_id' s⟩
  exact ((Step.const ha).add (hi.sq.scale (minus hz ha))).mono (by norm_num) (by norm_num)

private lemma ks (ht : Good F) (hs : s ∈ I) :
    Step (fun t => kAt F (lowZ F t)) s 13 260000 := by
  obtain ⟨v,hv,hd⟩ := (zs ht hs).der
  have h := low_track ht hs
  have hk := (h.kjet ht).val
  have hu := (h.inv ht).val
  have hh := (((hd.log (h.pos ht).ne').const_sub F).const_mul Chart.m).exp
  refine ⟨hk,_,?_,hh⟩
  change |kAt F (lowZ F s)*(Chart.m*(-(v/lowZ F s)))| ≤ _
  rw [div_eq_mul_inv]
  exact (prod hk (prod m_size ((abs_neg _).le.trans (prod hv hu)))).trans (by norm_num)

private lemma lr_s (ht : Good F) (hs : s ∈ I) : Step (lr F) s (10^6) (10^10) := by
  have h := low_track ht hs
  have hu := (zs ht hs).inv (h.pos ht).ne' (h.inv ht).val
  have hz := ls ht hs
  have ho : |(1:ℝ)| ≤ 1 := by norm_num
  have hv := ((Step.const ho).sub (hz.mul hu)).scale m_size
  have hh := (hz.scale ((abs_neg q).le.trans PKChord.Arc.q_size)).sub ((ks ht hs).mul hv)
  unfold lr
  simp only [div_eq_mul_inv]
  exact (hh.mul (Step.const idelta)).mono (by norm_num) (by norm_num)

theorem lr_bound (ht : Good F) (hs : s ∈ I) : |lr F s| ≤ 10^10*s := by
  have hd (u : ℝ) (hu : u ∈ I) := (lr_s ht hu).der.choose_spec.2.differentiableAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖deriv (lr F) u‖ ≤ 10^10 := (lr_s ht hu).first
  have h : |lr F s-lr F 0| ≤ 10^10*|s-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _) (by norm_num) hs
  simpa only [lr_zero ht,sub_zero,abs_of_nonneg hs.1] using h

end
end PeakEarly.Body
