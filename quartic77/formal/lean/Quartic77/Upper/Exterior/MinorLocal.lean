import Quartic77.Upper.Exterior.MinorModel

/-! # Positive defect at the lower tangency -/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Low77.Fractions (sl sr)
open ChordForm (delta_pos)
open Peak77.Nominal (minor)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {F s l r : ℝ}

theorem Check.size (hs : s ∈ Check.band) :
    4/100 ≤ Q s ∧ s < Low77.epX false ∧ s < 0 := by
  have hd : 0 < (Data.d:ℝ) ∧ (Data.d:ℝ) < 3/10 := by
    change 0 < d ∧ d < 3/10
    constructor <;> linarith only [Peak77.d_sharp.1,Peak77.d_sharp.2]
  have hh : -1/5 < s ∧ s < 0 := by constructor <;> linarith only [hs.1,hs.2]
  refine ⟨?_,by linarith only [hs.2,Low77.ep_left.1],hh.2⟩
  rw [Low77.Q_eq]
  nlinarith only [hd.1,hd.2,hh.1,hh.2]

theorem rate_eq (hs : 0 < Q s) : drift s*Q s=PK77.den s := by
  change (K' s+Chart.m*Q' s/Q s*K s)*Q s=Q s*K' s+Chart.m*K s*Q' s
  field_simp

theorem tame_eq (hs : 0 < Q s) (he : s < Low77.epX false) :
    tame sl s*Q s^2*(Low77.epX true-s) =
      Early77.Nreg s+(Data.g:ℝ)*Q' s*(Low77.epX true-s) := by
  have hp := (sub_pos.mpr (he.trans Low77.ep_order)).ne'
  rw [tame,←Early77.regular_eq hs he,Early77.regular,Early77.Nreg]
  change ((Low77.Fractions.S s-(Data.g:ℝ)*Chart.m*Q' s)/Q s^2 - sl*Chart.m*Q' s/Q s +
    (sl-sr)/(Low77.epX true-s)+(Data.g:ℝ)*Q' s/Q s^2)*Q s^2*(Low77.epX true-s) =
    (Low77.Fractions.S s-(Data.g:ℝ)*Chart.m*Q' s-sl*Chart.m*Q' s*Q s)*(Low77.epX true-s)+
      (sl-sr)*Q s^2+(Data.g:ℝ)*Q' s*(Low77.epX true-s)
  field_simp

theorem Valid.numerators (v : Valid false F s) (hs : s < Low77.epX false) :
    (first s-1/10^6)*(delta*U false s*W false s*(Low77.epX true-s)*Q s^2) = (Check.real s).A ∧
    -second s*(2*delta^2*U false s^3*W false s^3*Q s^2) = (Check.real s).B := by
  have he : Early77.Nreg s=tame sl s*Q s^2*(Low77.epX true-s)-
      (Data.g:ℝ)*Q' s*(Low77.epX true-s) := by linarith only [tame_eq v.dom.1 hs]
  have hu := v.u.ne'
  have hw := v.w.ne'
  have hq := v.dom.1.ne'
  have hd := delta_pos.ne'
  constructor
  · simp only [Check.Vec.A,Check.real,he,←rate_eq v.dom.1,first]
    unfold Q'
    field_simp
    ring
  · simp only [Check.Vec.B,Check.real,second,rate]
    unfold Q'
    field_simp
    ring

theorem Valid.small (v : Valid false F s) (hs : s ∈ Check.band) :
    1/10^6 ≤ lifted F s := by
  obtain ⟨_,he,hn⟩ := Check.size hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Check.local_sign hs
  obtain ⟨hx,hy⟩ := v.numerators he
  rw [←hx] at h₃
  rw [←hy] at h₄
  have hp := sub_pos.mpr (he.trans Low77.ep_order)
  have hu := v.u
  have hw := v.w
  have hd := delta_pos
  have hf := sub_pos.mp (pos_of_mul_pos_left h₃ (by positivity))
  have hg := neg_pos.mp (pos_of_mul_pos_left h₄ (by positivity))
  exact hf.le.trans (v.bound hn.le h₁.le h₂.le hg.le)

theorem lower_cap (h : Contacts F l r) (hl : l ∈ Check.band) (hr : r ∈ Check.band) :
    1/10^6*(r-l)^3/6 ≤ minor F l r := by
  rw [←lo_value h sl,←lift_eq h.left h.lo,←lift_eq h.right h.hi]
  apply growth h.order.le
  intro s hs
  have hh : s ∈ Check.band := ⟨hl.1.trans hs.1,hs.2.trans hr.2⟩
  obtain ⟨hq,he,_⟩ := Check.size hh
  have hv := contacts_in h hs
  have hu : 0 < U false s := by simpa [U,sign] using (signs he).1
  have hw : 0 < W false s := by simpa [W,sign] using (signs he).2
  have v := make_valid hv hs hu hw hq
  refine ⟨_,v.lift_der,?_⟩
  rw [mul_comm (1/10^6:ℝ)]
  exact mul_le_mul hv.2 (v.small hh) (by positivity)
    ((mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)).trans hv.2)

end
end Lower77.Wall
