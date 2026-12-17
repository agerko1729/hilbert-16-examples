import Quartic75.Exterior.EASpeed

/-! # Variation of the two intersections of the fan with the ellipse -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}

variable {C : ℝ}

lemma qa (j : Bool) (hg : Speed g x C) : Speed (fun y => a j (g y)) x (120*C) := by
  have hu := (au j hg).sq (nu_bound j (g x))
  have hw := (aw j hg).sq (nw_bound j (g x))
  exact ((hu.cmul pb).add (hw.cmul qb)).le (by linarith)

lemma qt (j : Bool) (hg : Speed g x C) : Speed (fun y => t j (g y)) x (20*C) := by
  have hu := (au j hg).cmul (prod pb eb)
  have hw := (aw j hg).cmul (prod qb cb)
  exact ((hw.sub hu).cmul db).le (by linarith only [hg.nn])

lemma tb (j : Bool) (x : ℝ) : |t j x| ≤ 10 := by
  have hw := prod (prod qb cb) (nw_bound j x)
  have hu := prod (prod pb eb) (nu_bound j x)
  exact (prod db ((abs_sub _ _).trans (add_le_add hw hu))).trans (by norm_num)

lemma qroot (j : Bool) (hg : Speed g x C) : Speed (fun y => root j (g y)) x (600*C) := by
  have he := ((qt j hg).sq (tb j (g x))).add ((qa j hg).mulc (small (by norm_num) k0_bounds))
  exact (he.sqrt (by norm_num) (root_lower j (g x))).le (by linarith only [hg.nn])

lemma qleft (j : Bool) (hg : Speed g x C) : Speed (fun y => lam0 j (g y)) x (1000*C) := by
  have he := (qroot j hg).add (qt j hg)
  exact (he.div (qa j hg) (by norm_num) (a_bounds j (g x)).1
    (small (by norm_num) (lam0_bounds j (g x)))).le (by linarith only [hg.nn])

lemma qright (j : Bool) (hg : Speed g x C) : Speed (fun y => lam1 j (g y)) x (1000*C) := by
  have he := (qroot j hg).sub (qt j hg)
  exact (he.div (qa j hg) (by norm_num) (a_bounds j (g x)).1
    (small (by norm_num) (lam1_bounds j (g x)))).le (by linarith only [hg.nn])

lemma qD0 (j : Bool) (hg : Speed g x C) : Speed (fun y => D0 j (g y)) x (1001*C) :=
  ((qleft j hg).sub ((ay j hg).cmul db)).le (by linarith only [hg.nn])

lemma qR0 (j : Bool) (hg : Speed g x C) : Speed (fun y => R0 j (g y)) x (5000*C) := by
  have h₁ := prod (show |(2:ℝ)| ≤ 2 by norm_num) db
  have h₂ := prod h₁ (ny_bound j (g x))
  have hs := small (by norm_num) (lam0_bounds j (g x))
  have h := ((ay j hg).cmul h₁).mul (qleft j hg) h₂ hs
  exact ((h.cadd (1-d^2)).sub ((qleft j hg).sq hs)).le (by linarith only [hg.nn])

lemma idle (h : Speed f x (C*0)) : HasDerivAt f 0 x := by
  rw [mul_zero] at h
  exact h.hd.congr_deriv (abs_nonpos_iff.mp h.bound)

end Speed

end
end Annular75
