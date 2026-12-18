import Quartic77.Upper.Chord.Width

/-! # Uniform residual estimate on a variable chord radius -/
namespace Quartic77.Chord.Exact
open Set Center77.Nominal Fixed Fixed.Dyadic
noncomputable section
variable {i : Bool} {x t : ℝ}

structure Radius (i : Bool) (t : ℝ) : Prop where
  lo : rad i ^ 2 ≤ t
  hi : t < rad i

theorem Radius.pos (r : Radius i t) : 0 < t := (sq_pos_of_pos (rad_pos i)).trans_le r.lo

theorem Radius.mem (r : Radius i t) : t^2 ∈ band i :=
  ⟨sq_pos_of_pos r.pos,pow_lt_pow_left₀ r.hi r.pos.le (by decide)⟩

theorem Radius.span (r : Radius i t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) : |x-ξ| ≤ t := by
  have e := (endpoints r.mem).contacts
  have h₁ := parabolic e.apos.1 e.apos.2 e.left
  have h₂ := parabolic e.bpos.1 e.bpos.2 e.right
  rw [abs_le]
  constructor
  · have hl : -t ≤ L (t^2)-ξ := by nlinarith only [r.pos,h₁]
    linarith only [hl,hx.1]
  · have hr : R (t^2)-ξ ≤ t := by nlinarith only [r.pos,h₂]
    linarith only [hr,hx.2]

theorem Radius.spanU (r : Radius i t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) :
    |u x| ≤ 10^8*t := by
  change |10^8*(x-ξ)| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 10^8)]
  exact mul_le_mul_of_nonneg_left (r.span hx) (by positivity)

theorem Radius.spanV (r : Radius i t) (hx : x ∈ Icc (L (t^2)) (R (t^2))) :
    |v (Y i (t^2) x)| ≤ (10^8*t)^2 := by
  have hs := r.span hx
  have ha := wall_model (hs.trans r.hi.le)
  have h₁ := mul_le_mul r.lo hs (abs_nonneg _) r.pos.le
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₂
  have h₃ := abs_sub (κ^2*(Contact.height x-Chart.T)+(x-ξ)^2) ((x-ξ)^2)
  rw [add_sub_cancel_right,abs_of_nonneg (sq_nonneg (x-ξ)),abs_mul,abs_of_nonneg (sq_nonneg κ)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right
    (show 4/5 ≤ κ^2 by nlinarith only [κ_range.1]) (abs_nonneg (Contact.height x-Chart.T))
  have h₅ : |Contact.height x-Chart.T| ≤ 3*t^2 := by
    linarith only [ha,h₁,h₂,h₃,h₄,sq_nonneg t]
  let y := Y i (t^2) x
  have h := rect_chord r.mem hx
  have p := patch_wall (hs.trans r.hi.le)
  have he : F x y = Chart.T-t^2 := h.solution.2
  have hq : |y-wall| ≤ 8*t^2 := by
    rcases le_total y wall with hl | hl
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
      have hb : (wall-y)/2 ≤ F x wall-F x y := h.patch.growth p hl
      rw [wall_eq,he] at hb
      linarith only [hb,(abs_le.mp h₅).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      have hb : (y-wall)/2 ≤ F x y-F x wall := p.growth h.patch hl
      rw [wall_eq,he] at hb
      linarith only [hb,(abs_le.mp h₅).1,sq_nonneg t]
  change |v y| ≤ _
  rw [v,show y + (Input.d:ℝ) = y-wall by change _ = y-(-(Input.d:ℝ));ring,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^15)]
  linarith only [hq,sq_nonneg t]

def allowance (d : ℤ) := Bi.weight d Proposal.residual.data + Proposal.residual.err

theorem Radius.error (r : Radius i t) {d : ℤ} (hd : 0 < d) (ht : 10^8*t ≤ 1/(d:ℝ))
    (hx : x ∈ Icc (L (t^2)) (R (t^2))) : |defect x (Y i (t^2) x)| ≤ (allowance d:ℝ)/10^380 := by
  have hu := (r.spanU hx).trans ht
  have hv := (r.spanV hx).trans (pow_le_pow_left₀ (mul_nonneg (by positivity) r.pos.le) ht 2)
  rw [one_div_pow,pow_two (d:ℝ),←Int.cast_mul] at hv
  have h := (rect_chord r.mem hx).patch.near.residual.weighted d hd hu hv
  rw [Mval] at h
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact h)

end
end Quartic77.Chord.Exact
