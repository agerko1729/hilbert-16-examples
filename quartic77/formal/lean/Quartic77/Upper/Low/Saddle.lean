import Quartic77.Upper.Low.Drift

/-! # An exterior periodic orbit must approach the cut or the U axis -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace Saddle
variable {Γ : Set Plane} {l : ChartLoop Γ} {F x y η t : ℝ}

theorem stationary (h : Spot F x y) (hg : clip ≤ |L y|) (hu : 1/10^120 ≤ |U x y|)
    (hv : |η| ≤ 1/10^115) (hd : rate η x y = 0) :
    |W x y| ≤ 1/10^105 ∧ |g x y| ≤ 1/10^105 := by
  have ha := approximation h hg (hv.trans (by norm_num))
  rw [hd,zero_add,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
  have hb : mag η x y ≤ 1/10^235 := by
    have hw := mul_le_mul_of_nonneg_right hu (abs_nonneg (mag η x y))
    linarith only [ha,hw,le_abs_self (mag η x y)]
  have hz := mul_le_mul_of_nonneg_right (coercive h) (sq_nonneg (W x y))
  have hp := pow_le_pow_left₀ (abs_nonneg η) hv 2
  rw [sq_abs] at hp
  have he : (g x y)^2/2+(W x y)^2/10^10 ≤ 1/10^225 := by
    unfold mag at hb
    linarith only [hb,hz,hp,sq_nonneg (g x y+η)]
  exact ⟨by nlinarith only [he,sq_nonneg (g x y),sq_abs (W x y)],
    by nlinarith only [he,sq_nonneg (W x y),sq_abs (g x y)]⟩

theorem pinned (h : Track l F) (hg : ∀ t, clip ≤ |L (l.y t)| ∧ 1/10^120 ≤ |𝒰 l t|)
    (hv : |η| ≤ 1/10^115) (hd : rate η (l.x t) (l.y t)/L (l.y t)^2 = 0) :
    M false-1/10^80 ≤ F ∧ |theta η (l.z t)| ≤ 1/10^209 := by
  have hp := h.point t
  have hn := (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero _ hp.off)
  obtain ⟨ha,hb⟩ := stationary hp (hg t).1 (hg t).2 hv hn
  refine ⟨hp.critical false (hg t).1 (ha.trans (by norm_num)) (hb.trans (by norm_num)),?_⟩
  exact (Cap77.Geom.prod ha (Cap77.Geom.plus hb hv)).trans (by norm_num)

theorem trap (h : Track l F) (hg : ∀ t, clip ≤ |L (l.y t)| ∧ 1/10^120 ≤ |𝒰 l t|)
    (hv : |η| ≤ 1/10^115) :
    M false-1/10^80 ≤ F ∧ ∀ t, |theta η (l.z t)| ≤ 1/10^209 := by
  obtain ⟨a,ha⟩ := minimum l (cont η)
  obtain ⟨b,hb⟩ := maximum l (cont η)
  have hl : IsLocalMin (fun t => theta η (l.z t)) a := Eventually.of_forall ha
  have hu : IsLocalMax (fun t => theta η (l.z t)) b := Eventually.of_forall hb
  obtain ⟨hf,hx⟩ := pinned h hg hv (hl.hasDerivAt_eq_zero (theta_has l η a))
  obtain ⟨_,hy⟩ := pinned h hg hv (hu.hasDerivAt_eq_zero (theta_has l η b))
  exact ⟨hf,fun t => abs_le.mpr ⟨(abs_le.mp hx).1.trans (ha t),(hb t).trans (abs_le.mp hy).2⟩⟩

end Saddle

open Saddle
variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ}

/-- The two auxiliary functions differ by a small fixed multiple of W. -/
theorem Track.approach (h : Track l F) :
    ¬ (∀ t, clip ≤ |L (l.y t)| ∧ 1/10^120 ≤ |𝒰 l t|) := by
  intro hg
  obtain ⟨hf,ha⟩ := trap h hg (η:=0) (by norm_num)
  obtain ⟨_,hb⟩ := trap h hg (η:=1/10^115) (by norm_num)
  refine h.saddle hf ?_
  intro t
  have he : theta (1/10^115) (l.z t) - theta 0 (l.z t) = W (l.x t) (l.y t) / 10^115 := by
    change W (l.x t) (l.y t)*(g (l.x t) (l.y t)+1/10^115)-
      W (l.x t) (l.y t)*(g (l.x t) (l.y t)+0) = _
    ring
  have hm := Cap77.Geom.minus (hb t) (ha t)
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ)<10^115)] at hm
  linarith only [hm]

end
end Quartic77.Upper.Detect
