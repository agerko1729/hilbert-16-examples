import Quartic77.Upper.Chord.WGraph
import Quartic77.Model.Zero

/-! # Radius estimates for a point above the nominal chord -/
namespace Quartic77.Chord.Wide
open Set Fixed Fixed.Dyadic
noncomputable section
variable {x t : ℝ}

structure Radius (t : ℝ) : Prop where
  lo : 99/10^10 ≤ t
  hi : t < rad

theorem Radius.pos (r : Radius t) : 0 < t := by linarith only [r.lo]

theorem Radius.mem (r : Radius t) : t^2 ∈ band :=
  ⟨sq_pos_of_pos r.pos,pow_lt_pow_left₀ r.hi r.pos.le (by decide)⟩

theorem Radius.span (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) : |x-ξ| ≤ t := by
  have e := (endpoints r.mem).contacts
  have h₁ := parabolic e.apos.1 e.apos.2 e.left
  have h₂ := parabolic e.bpos.1 e.bpos.2 e.right
  rw [abs_le]
  constructor
  · have hl : -t ≤ L (t^2)-ξ := by nlinarith only [r.pos,h₁]
    linarith only [hl,hx.1]
  · have hr : R (t^2)-ξ ≤ t := by nlinarith only [r.pos,h₂]
    linarith only [hr,hx.2]

theorem Radius.error (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) :
    |κ^2*(Contact.height x-Chart.T)+(x-ξ)^2| ≤ t^2/30 := by
  have hh := r.span hx
  have he := wall_error (hh.trans r.hi.le)
  have ha : |x-ξ|/40 + 1/10^12 ≤ t/30 := by linarith only [r.lo,hh]
  have hb := mul_le_mul ha hh (abs_nonneg _) (div_nonneg r.pos.le (by norm_num))
  linarith only [he,hb]

theorem curvature_low : 9/10 ≤ κ^2 := by norm_num [κ,kn]

theorem Radius.lower (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2)))
    (hf : Contact.height x = Chart.T-t^2) : 9/10*t ≤ |x-ξ| := by
  have he := (abs_le.mp (r.error hx)).1
  rw [hf,←sq_abs (x-ξ)] at he
  have ha := mul_le_mul_of_nonneg_right curvature_low (sq_nonneg t)
  nlinarith only [he,ha,abs_nonneg (x-ξ)]

theorem Radius.wall (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) :
    Chart.T-2*t^2 ≤ Contact.height x ∧ Contact.height x ≤ Chart.T := by
  have hp := (patch_wall ((r.span hx).trans r.hi.le)).near.chart
  let h := Chart.T-Contact.height x
  have h₁ := parabolic hp.1 hp.2.1 (show Contact.height x = Chart.T-h by unfold h; ring)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (r.span hx) 2
  rw [sq_abs] at h₂
  have h₃ := (abs_le.mp (r.error hx)).1
  have h₄ := mul_le_mul_of_nonneg_right curvature_low ((sq_nonneg _).trans h₁)
  unfold h at h₁ h₄
  constructor <;> linarith only [h₁,h₂,h₃,h₄,sq_nonneg t,sq_nonneg (x-ξ)]

theorem Radius.depth (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) :
    |Y (t^2) x-Chord.wall| ≤ 2*t^2 := by
  let y := Y (t^2) x
  have h := rect_chord r.mem hx
  have p := patch_wall ((r.span hx).trans r.hi.le)
  have he : F x y = Chart.T-t^2 := h.solution.2
  have ha := r.wall hx
  change |y-Chord.wall| ≤ _
  rcases le_total y Chord.wall with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hb : (Chord.wall-y)/2 ≤ F x Chord.wall-F x y := h.patch.growth p hl
    rw [wall_eq,he] at hb
    linarith only [hb,ha.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    have hb : (y-Chord.wall)/2 ≤ F x y-F x Chord.wall := p.growth h.patch hl
    rw [wall_eq,he] at hb
    linarith only [hb,ha.1]

end
end Quartic77.Chord.Wide
