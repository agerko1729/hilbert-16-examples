import Quartic77.Upper.Chord.ArcSpan
import Quartic77.Macro.CertCut

/-! # The regular part of the wall integral and its polynomial derivative -/
namespace Low77.Arc
open Quartic77.Fixed Set Fractions
noncomputable section
variable {x y : ℝ}

def wall (x : ℝ) := Cert.smooth x - (Data.g:ℝ)/Q x
def v0 := l0
def v1 := l1 - (Data.g:ℝ)
def v2 := l2 - Chart.m*sl
def v3 := 2*root*l3
def v4 := sr-sl

theorem wall_eq : wall = fun x =>
    y4*x + (v0*x+v1)/Q x + v2*Real.log (Q x) +
    l3*(Real.log (root+x) - Real.log (root-x)) + v4*Real.log (epX true-x) := by
  funext x;unfold wall Cert.smooth regular v0 v1 v2 v4;ring

def denW (x : ℝ) := (epX true-x)*Q x^2
def numW (x : ℝ) :=
  (epX true-x) * (y4*Q x^2 + v0*(Z0+x^2)+2*x*v1+(v3-2*x*v2)*Q x) - v4*Q x^2

theorem wall_has (hq : 0 < Q x) (hv : x < epX true) :
    HasDerivAt wall (numW x/denW x) x := by
  obtain ⟨hl,hr⟩ := root_dist hq
  have hp : epX true-x ≠ 0 := (sub_pos.mpr hv).ne'
  have h := hasDerivAt_id' x
  have hz := qd x
  have he := ((h.const_add root).log hl.ne').sub ((h.const_sub root).log hr.ne')
  have h₁ := (h.const_mul y4).add (((h.const_mul v0).add_const v1).div hz hq.ne')
  have h₂ := (h₁.add ((hz.log hq.ne').const_mul v2)).add (he.const_mul l3)
  rw [wall_eq]
  apply (h₂.add (((h.const_sub (epX true)).log hp).const_mul v4)).congr_deriv
  unfold numW denW v3
  field_simp
  rw [Qpoly,←root_sq,Q']
  ring

def leftBand := Icc (-124/1000:ℝ) 0
def wallBand := Icc (-124/1000:ℝ) (93293/100000)

theorem wall_range (h : x ∈ wallBand) : 0 < Q x ∧ x < epX true ∧ 1/10^8 ≤ denW x := by
  have hl := (q_range ⟨h.1,h.2.trans (by norm_num)⟩).1
  have hr : 1/100000 ≤ epX true-x := by linarith only [ep_right.1,h.2]
  refine ⟨by linarith only [hl],by linarith only [hr],?_⟩
  unfold denW
  have ht := mul_le_mul hr (pow_le_pow_left₀ (show (0:ℝ) ≤ 48/1000 by norm_num) hl 2)
    (by norm_num) (by linarith only [hr])
  linarith only [ht]

theorem wall_energy (h : x ∈ wallBand) : 1/25 ≤ Q x :=
  le_trans (by norm_num) (q_range ⟨h.1,h.2.trans (by norm_num)⟩).1

theorem left_subset : leftBand ⊆ wallBand := Icc_subset_Icc le_rfl (by norm_num)

open Fine Fractions.High in
theorem wall_small (h : x ∈ leftBand) : |numW x/denW x| ≤ 1000000 := by
  have e := intF (-124) 0 1000 (by norm_num) (x:=x) (by push_cast; exact ⟨h.1,by linarith only [h.2]⟩)
  have t := twoF.mul e
  have q := QF e
  have f := (EF true).sub e
  have d := f.mul q.sq
  have h₁ := ((y4F.mul q.sq).add (l0F.mul (Z0F.add e.sq))).add (t.mul (l1F.sub gF))
  have h₂ := (((twoF.mul rootF).mul l3F).sub (t.mul (l2F.sub (mF.mul slF)))).mul q
  have hn := (f.mul (h₁.add h₂)).sub ((srF.sub slF).mul q.sq)
  have hd := hn.div d (by decide +kernel)
  have hu := hd.range (-1000000) 1000000 1 (by decide +kernel)
  push_cast at hu
  unfold numW denW v0 v1 v2 v3 v4
  rw [abs_le]
  simpa only [div_one] using hu

theorem wall_diff (hx : x ∈ leftBand) (hy : y ∈ leftBand) :
    |wall x-wall y| ≤ 1000000*|x-y| := by
  have hd (t : ℝ) (ht : t ∈ leftBand) :
      HasDerivWithinAt wall (numW t/denW t) leftBand t :=
    (wall_has (wall_range (left_subset ht)).1 (wall_range (left_subset ht)).2.1).hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ leftBand) : ‖numW t/denW t‖ ≤ 1000000 := wall_small ht
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd he hy hx

end
end Low77.Arc
