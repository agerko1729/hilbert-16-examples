import Quartic75.Medium.UNPolarInv
import Quartic75.Medium.UNShape

/-!
# The radial chart for the upper cap

On the prescribed height range both inverse radii lie in the tile.
The actual radius is also in the enlarged nominal height band.
Thus the inverse Lipschitz estimate compares the two radii there.
-/
namespace Mid75.Upper
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/100:ℝ) 6
local notation "H" => Ioo (1/1000:ℝ) 40

section
local notation "X" => r * Real.sin s
local notation "Y" => 63/100 + r * Real.cos s
local notation "t₀" => stretch b Y

theorem A_smooth (hr : r ∈ J) (ha : A b s r ≤ 41) : ContDiffAt ℝ 2 (uncurry (A b)) (s,r) :=
  A_smooth_of_tile (A_tile hr ha)

theorem A_r (hr : r ∈ J) (ha : A b s r ≤ 41) :
    d2 (A b) s r =
      d1 (B b) X t₀*sin s + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  A_r_of_tile (A_tile hr ha)

theorem A_s (hr : r ∈ J) (ha : A b s r ≤ 41) :
    d1 (A b) s r =
      d1 (B b) X t₀*(r*cos s) + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) :=
  A_s_of_tile (A_tile hr ha)

end

theorem R_mem (hh : h ∈ H) : R b s h ∈ Ioo (1/100:ℝ) 6 :=
  (shape_est.spec (polar_subset hh)).1

theorem A_R (hh : h ∈ H) : A b s (R b s h) = h :=
  (shape_est.spec (polar_subset hh)).2

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A b s r = h) : R b s h = r :=
  shape_est.unique (polar_subset hh) hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R b)) (s,h) :=
  shape_est.inv_smooth (polar_subset hh)

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R b x (h x))
      ((h'-d1 (A b) s (R b s (h s))) / d2 (A b) s (R b s (h s))) s := by
  simpa only [id_eq, mul_one] using
    shape_est.deriv_path (b := b) (polar_subset hh) (hasDerivAt_id s) hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R b x h) (-d1 (A b) s (R b s h) / d2 (A b) s (R b s h)) s := by
  simpa only [zero_sub] using R_along (b := b) (h := fun _ => h) hh (hasDerivAt_const s h)

theorem R_h (hh : h ∈ H) : HasDerivAt (R b s) (d2 (A b) s (R b s h))⁻¹ h := by
  simpa only [id_eq, mul_zero, sub_zero, one_div] using
    shape_est.deriv_path (b := b) (y := id) (polar_subset hh) (hasDerivAt_const h s) (hasDerivAt_id h)

section
local notation "z" => R b s h
local notation "X" => z * Real.sin s
local notation "Y" => 63/100 + z * Real.cos s
local notation "t₀" => stretch b Y

theorem R_tile_small (hh : h ∈ H) : (point X t₀).1^2 + (point X t₀).2^2 ≤ 74/1000 :=
  A_tile_small (Ioo_subset_Icc_self (R_mem hh)) ((A_R hh).le.trans (polar_subset hh).2.le)

theorem R_tile' (hh : h ∈ H) (b' : Bool) : tile X (stretch b' Y) :=
  A_tile' (Ioo_subset_Icc_self (R_mem hh)) ((A_R hh).le.trans (polar_subset hh).2.le) b'

theorem R_tile (hh : h ∈ H) : tile X t₀ := R_tile' hh b

theorem R_lower (hh : h ∈ H) : 1/10^6 ≤ d2 (A b) s z :=
  shape_est.R_lower (polar_subset hh)

theorem R_stretch_deriv (hh : h ∈ H) : |deriv (stretch b) Y| ≤ 10000 :=
  A_stretch_deriv (Ioo_subset_Icc_self (R_mem hh))

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A b)) (s,z) :=
  A_smooth_of_tile (R_tile hh)

theorem R_A_r (hh : h ∈ H) :
    d2 (A b) s z =
      d1 (B b) X t₀*sin s + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  A_r_of_tile (R_tile hh)

theorem R_A_s (hh : h ∈ H) :
    d1 (A b) s z =
      d1 (B b) X t₀*(z*cos s) + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-z*sin s) :=
  A_s_of_tile (R_tile hh)

end

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R b s h - R b s h'| ≤ 10^6 * |h-h'| := by
  have hd := shape_est.distance (b := b) (s := s)
    (Ioo_subset_Icc_self (R_mem (b := b) (s := s) hh))
    (Ioo_subset_Icc_self (R_mem (b := b) (s := s) hh'))
    (by rw [A_R hh]; exact polar_subset hh) (by rw [A_R hh']; exact polar_subset hh')
  rwa [A_R hh,A_R hh'] at hd

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R true s h - R false s h'| ≤ 10^160 * tiny := by
  have hr := Ioo_subset_Icc_self (R_mem (b := true) (s := s) hh)
  have hr' := Ioo_subset_Icc_self (R_mem (b := false) (s := s) hh')
  have hA := A_close (b := true) (s := s) hr ((A_R hh).le.trans (polar_subset hh).2.le)
  rw [A_R hh,abs_sub_comm] at hA
  have hm : A false s (R true s h) ∈ Ioo (1/2000:ℝ) 41 := by
    have he := abs_le.mp hA
    have hT := tiny_le 146 (by decide)
    constructor
    · linarith only [he.1,hh.1,hT]
    · linarith only [he.2,hh.2,hT]
  have hdiff := shape_est.distance hr hr' hm (by rw [A_R hh']; exact polar_subset hh')
  rw [A_R hh'] at hdiff
  have he := abs_sub_le (A false s (R true s h)) h h'
  linarith only [he,hdiff,hA,hd,tiny_pos]

#print axioms R_unique
#print axioms R_smooth
#print axioms R_s
#print axioms R_h
#print axioms R_close

end
end Mid75.Upper
