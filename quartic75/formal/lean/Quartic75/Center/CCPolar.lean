import Quartic75.Center.CCPolarInv
import Quartic75.Center.CCShape

/-!
# The radial charts of the two central components

On the prescribed height range both inverse radii lie in the tile.
The actual radius is also in the enlarged nominal height band.
Thus the inverse Lipschitz estimate compares the two radii there.
-/
namespace Center75
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {j b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/100:ℝ) 6
local notation "H" => Ioo (1/1000:ℝ) 52

section
local notation "X" => r * Real.sin s
local notation "Y" => offset j + r * Real.cos s
local notation "t₀" => stretch b Y

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ 53) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  A_smooth_of_tile (A_tile hr ha)

theorem A_r (hr : r ∈ J) (ha : A j b s r ≤ 53) :
    d2 (A j b) s r =
      d1 (B j b) X t₀*sin s + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  A_r_of_tile (A_tile hr ha)

theorem A_s (hr : r ∈ J) (ha : A j b s r ≤ 53) :
    d1 (A j b) s r =
      d1 (B j b) X t₀*(r*cos s) + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) :=
  A_s_of_tile (A_tile hr ha)

end

theorem R_mem (hh : h ∈ H) : R j b s h ∈ Ioo (1/100:ℝ) 6 :=
  (shape_est.spec (polar_subset hh)).1

theorem A_R (hh : h ∈ H) : A j b s (R j b s h) = h :=
  (shape_est.spec (polar_subset hh)).2

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  shape_est.unique (polar_subset hh) hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  shape_est.inv_smooth (polar_subset hh)

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s := by
  simpa only [id_eq, mul_one] using
    shape_est.deriv_path (j := j) (b := b) (polar_subset hh) (hasDerivAt_id s) hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s := by
  simpa only [zero_sub] using R_along (j := j) (b := b) (h := fun _ => h) hh (hasDerivAt_const s h)

theorem R_h (hh : h ∈ H) : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h := by
  simpa only [id_eq, mul_zero, sub_zero, one_div] using
    shape_est.deriv_path (j := j) (b := b) (y := id) (polar_subset hh) (hasDerivAt_const h s) (hasDerivAt_id h)

section
local notation "z" => R j b s h
local notation "X" => z * Real.sin s
local notation "Y" => offset j + z * Real.cos s
local notation "t₀" => stretch b Y

theorem R_tile_small (hh : h ∈ H) : 50/G ≤ Quartic75.Chart.K (point j X t₀).1 (point j X t₀).2 :=
  A_tile_small (Ioo_subset_Icc_self (R_mem hh)) ((A_R hh).le.trans (polar_subset hh).2.le)

theorem R_tile' (hh : h ∈ H) (b' : Bool) : tile j X (stretch b' Y) :=
  A_tile' (Ioo_subset_Icc_self (R_mem hh)) ((A_R hh).le.trans (polar_subset hh).2.le) b'

theorem R_tile (hh : h ∈ H) : tile j X t₀ := R_tile' hh b

theorem R_lower (hh : h ∈ H) : 1/10^6 ≤ d2 (A j b) s z :=
  shape_est.R_lower (polar_subset hh)

theorem R_stretch_deriv (hh : h ∈ H) : |deriv (stretch b) Y| ≤ 10000 :=
  A_stretch_deriv (Ioo_subset_Icc_self (R_mem hh))

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,z) :=
  A_smooth_of_tile (R_tile hh)

theorem R_A_r (hh : h ∈ H) :
    d2 (A j b) s z =
      d1 (B j b) X t₀*sin s + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  A_r_of_tile (R_tile hh)

theorem R_A_s (hh : h ∈ H) :
    d1 (A j b) s z =
      d1 (B j b) X t₀*(z*cos s) + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-z*sin s) :=
  A_s_of_tile (R_tile hh)

end

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R j b s h - R j b s h'| ≤ 10^6 * |h-h'| := by
  have hd := shape_est.distance (j := j) (b := b) (s := s)
    (Ioo_subset_Icc_self (R_mem (j := j) (b := b) (s := s) hh))
    (Ioo_subset_Icc_self (R_mem (j := j) (b := b) (s := s) hh'))
    (by rw [A_R hh]; exact polar_subset hh) (by rw [A_R hh']; exact polar_subset hh')
  rwa [A_R hh,A_R hh'] at hd

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^20 * tiny := by
  have hr := Ioo_subset_Icc_self (R_mem (j := j) (b := true) (s := s) hh)
  have hr' := Ioo_subset_Icc_self (R_mem (j := j) (b := false) (s := s) hh')
  have hA := A_close (j := j) (b := true) (s := s) hr ((A_R hh).le.trans (polar_subset hh).2.le)
  rw [A_R hh,abs_sub_comm] at hA
  have hm : A j false s (R j true s h) ∈ Ioo (1/2000:ℝ) 53 := by
    have he := abs_le.mp hA
    have hT := Shape.small
    constructor
    · linarith only [he.1,hh.1,hT]
    · linarith only [he.2,hh.2,hT]
  have hdiff := shape_est.distance hr hr' hm (by rw [A_R hh']; exact polar_subset hh')
  rw [A_R hh'] at hdiff
  have he := abs_sub_le (A j false s (R j true s h)) h h'
  have h₁ := G_step (G_ge 7 (by decide)) 16
  rw [show 16+1=17 by rfl] at h₁
  have h₂ := G_mono (m:=17) (n:=20) (by decide)
  have h₃ := G_mono (m:=0) (n:=16) (by decide)
  rw [pow_zero] at h₃
  have hg : 10^6 * (G^16+1) ≤ G^20 := by linarith only [h₁,h₂,h₃]
  linarith only [he,hdiff,hA,hd,mul_le_mul_of_nonneg_right hg tiny_pos.le]

#print axioms R_unique
#print axioms R_smooth
#print axioms R_s
#print axioms R_h
#print axioms R_close

end
end Center75
