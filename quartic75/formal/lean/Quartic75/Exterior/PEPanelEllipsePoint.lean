import Quartic75.Exterior.PEPanelRoots

/-! # Error control for the ellipse panel density -/
namespace PeakEarly.Verify.Ell
noncomputable section
open Quartic75 Set LateChord.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m
variable {x z s : ℝ}

theorem ordered (j : Bool) (hx : x ∈ ends) : (curve j x).ordered := by
  have h : 1/20 ≤ 3*x/4 ∧ 3*x/4 ≤ x := ⟨by linarith only [hx.1], (cut hx).2⟩
  cases j <;> exact h

theorem phase (j : Bool) (hx : 0 < x) (hz : 0 < line x s) :
    (curve j x).phase s = (line x s/x)^m := by
  have he : 1*(line x 0/line x s)^(-m) = (line x s/x)^m := by
    rw [one_mul,show line x 0 = x by simp [line],Real.rpow_neg (div_nonneg hx.le hz.le),
      Real.div_rpow hx.le hz.le,inv_div,Real.div_rpow hz.le hx.le]
  cases j <;> exact he

private theorem parts_err (j : Bool) {e b : ℝ} (hr : Roots z e b) (hl : 8/100 ≤ z) (hu : z ≤ 66/100) :
    |parts j z e b-shape j z| ≤ 10^8*tol := by
  have hh := H_bounds (z := z) ⟨by linarith only [hl],by linarith only [hu]⟩
  have he := hr.errors hl (by linarith only [hu])
  have h1 := prod hh.2 he.1
  have h2 := prod hh.1 he.2
  cases j
  · rw [show parts false z e b-shape false z = H₂ z*(e-ue z)+H₁ z*(b-we z) by
      simp only [parts,shape,Bool.false_eq_true,if_false]; ring]
    exact (plus h1 h2).trans (by norm_num [tol])
  · rw [show parts true z e b-shape true z = H₂ z*(e-ue z)-H₁ z*(b-we z) by
      simp only [parts,shape,if_true]; ring]
    exact (minus h1 h2).trans (by norm_num [tol])

private theorem weighted (j : Bool) {t e b : ℝ} (hx : x ∈ ends) (hz : z ∈ Icc (3*x/4) x)
    (ht : |t-(z/x)^m| ≤ tol) (hr : Roots z e b) :
    |t*parts j z e b-(z/x)^m*shape j z| ≤ 10^9*tol := by
  have hl : 8/100 ≤ z := by linarith only [hx.1,hz.1]
  have hu := hz.2.trans hx.2
  have hp := div_nonneg (show 0 ≤ z by linarith only [hl]) (pos hx).le
  have hb := Real.rpow_le_one hp ((div_le_one (pos hx)).mpr hz.2) Chart.m_pos.le
  have hj : |t| ≤ 2 := abs_le.mpr ⟨by
      linarith only [(abs_le.mp ht).1,Real.rpow_nonneg hp m,show tol ≤ 1 by norm_num [tol]],
    by linarith only [(abs_le.mp ht).2,hb,show tol ≤ 1 by norm_num [tol]]⟩
  have h1 := prod hj (parts_err j hr hl hu)
  have h2 := prod ht (shape_bound j (z:=z) ⟨by linarith only [hl],by linarith only [hu]⟩)
  rw [show t*parts j z e b-(z/x)^m*shape j z =
    t*(parts j z e b-shape j z)+(t-(z/x)^m)*shape j z by ring]
  exact (plus h1 h2).trans (by norm_num [tol])

theorem point (j : Bool) (hx : x ∈ ends) : Estimate (curve j x) (f j x) (1/10^80) := by
  intro s hs d hd t v ht hr
  let z := line x s
  have hz : z ∈ Icc (3*x/4) x := line_mem hx hs
  have hp : 0 < z := by linarith only [hz.1,hx.1]
  have hs2 : 1/1000 ≤ z^2 := by nlinarith only [show 8/100 ≤ z by linarith only [hz.1,hx.1]]
  rw [phase j (pos hx) hp] at ht
  obtain ⟨e,b,he⟩ : ∃ e b, Ellipse j z (d*(3*x/4-x)) t e b v := by cases j <;> exact hr
  have hw := weighted j hx hz ht he.roots
  have dx : |d*(x/4)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hd.1 (show 0 ≤ x/4 by linarith only [hx.1]))]
    linarith only [mul_le_mul_of_nonneg_right hd.2 (pos hx).le,hx.2]
  have hg : z^2*f j x s = x/4*((z/x)^m*shape j z) := by
    change z^2*(x/4*((z/x)^m*shape j z/z^2)) = _
    field_simp
  have hb : |z^2*(v-d*f j x s)| ≤ tol+1*(10^9*tol) := by
    rw [show z^2*(v-d*f j x s) = (z^2*v+d*(3*x/4-x)*t*parts j z e b)+
      d*(x/4)*(t*parts j z e b-(z/x)^m*shape j z) by linear_combination -d*hg]
    exact plus he.res (prod dx hw)
  rw [abs_mul,abs_of_nonneg (sq_nonneg z)] at hb
  have hb' := (mul_le_mul_of_nonneg_right hs2 (abs_nonneg (v-d*f j x s))).trans hb
  unfold tol at hb'
  linarith only [hb']

end
end PeakEarly.Verify.Ell
