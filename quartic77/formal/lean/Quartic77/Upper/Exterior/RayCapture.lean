import Quartic77.Upper.Exterior.RayEnergy
import Quartic77.Upper.Detect.Axis

/-! # Capture through the outer half-axis of either peak -/
namespace Quartic77.Upper.Detect.Ray
open Quartic77.Fixed Quartic75.Dynamics Set
open Peak77 (v0 vmin k0 a)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
local notation "q" => Peak77.q
variable {j : Bool} {F w v x y : ℝ} {Γ : Set Plane} {l : ChartLoop Γ}

def size (w : ℝ) := q*w^2-1
def vertex (w : ℝ) := Real.sqrt ((size w+k0)/a)

theorem size_ge (hs : R true < w) : 32/10000 < size w := by
  have hp : 0 < R true := lt_of_lt_of_le (by norm_num) (rb _).1
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hs.le 2) Peak77.Coords.q_pos.le
  rw [r2] at hh
  have he : 2790*q*Z true=2789*(q-1) := zeq true
  unfold size
  linarith only [he,hh,Peak77.q_sharp.1]

theorem inverse (hs : R true < w) : Peak77.k (vertex w) = size w := by
  have hp : 0 < size w+k0 := by linarith only [size_ge hs,Peak77.k0_bounds.1]
  have hv := Real.sq_sqrt (div_nonneg hp.le Peak77.Coords.a_pos.le)
  unfold Peak77.k vertex
  rw [hv,mul_div_cancel₀ _ Peak77.Coords.a_pos.ne']
  ring

theorem vertex_b (hs : R true < w) (hu : w^2 < 1) : vertex w-v0 ∈ Icc (1/10^6) 6 := by
  have hp : 0 ≤ vertex w := Real.sqrt_nonneg _
  have he := inverse hs
  have h₁ := size_ge hs
  have h₂ : size w ≤ 11 := by
    unfold size
    linarith only [mul_le_of_le_one_right Peak77.Coords.q_pos.le hu.le,Peak77.q_sharp.2]
  unfold Peak77.k at he
  constructor
  · by_contra! hh
    have h₃ := pow_le_pow_left₀ hp (show vertex w ≤ v0+1/10^6 by linarith only [hh]) 2
    have h₄ := mul_le_mul_of_nonneg_left h₃ Peak77.Coords.a_pos.le
    have h₅ := Peak77.kref_bounds.2
    unfold Peak77.k v0 at h₅
    unfold v0 at h₄
    linarith only [he,h₁,h₄,h₅,Peak77.a_sharp.2]
  · have h₃ := mul_le_mul_of_nonneg_right Peak77.a_sharp.1 (sq_nonneg (vertex w))
    unfold v0
    nlinarith only [h₃,he,h₂,Peak77.k0_bounds.2]

theorem vertex_shape (hs : R true < w) :
    Peak77.w (vertex w) 0 = w ∧ Peak77.Z (vertex w) 0 = 1-w^2 := by
  have hp : 1/5 ≤ w := (rb _).1.trans hs.le
  have hv : Peak77.wSq (vertex w) 0=w^2 := by
    rw [Peak77.wSq,inverse hs,size]
    field_simp [Peak77.Coords.q_pos.ne']
    ring
  have he := Peak77.Coords.shape (vertex w) 0
  rw [hv] at he
  refine ⟨?_,by linarith only [he]⟩
  rw [Peak77.w,hv,max_eq_right (by nlinarith only [hp]),Real.sqrt_sq (by linarith only [hp])]

theorem ray_mark (ht : Spot F x y) (hU : U x y = 0) (hW : R true < sign j*W x y)
    (hs : Peak77.F0-F ∈ Peak77.Ray.safe j) :
    ∃ h ∈ Peak77.Scalar.launch j, (Peak77.Physical.line j).mark h = Fixed.Aux.fromPlane (x,y) := by
  let w := sign j*W x y
  let v := vertex w
  let r := v-v0
  have hw : sign j*w = W x y := by cases j <;> simp [w,sign]
  have hq : Q x y = 1-w^2 := by
    change 1-U x y^2-W x y^2 = _
    rw [hU,←hw]
    cases j <;> simp [sign]
  have hp : w^2 < 1 := by linarith only [hq,ht.toSafe.posQ]
  have hr := vertex_b hW hp
  change r ∈ Icc (1/10^6) 6 at hr
  have hv : Peak77.V 0 r = v := by simp [Peak77.V,r]
  have he := vertex_shape hW
  change Peak77.w v 0 = w ∧ Peak77.Z v 0 = 1-w^2 at he
  have hl : Peak77.Physical.On j 0 r := by
    unfold Peak77.Physical.On
    rw [hv,Peak77.Physical.X_zero]
    refine ⟨?_,?_,?_⟩
    · have hz := hr.1
      unfold r v0 at hz
      linarith only [hz,Peak77.vmin_bounds.2]
    · have hh : 1/Peak77.G ≤ 1/10^4 :=
        one_div_le_one_div_of_le (by positivity) (Peak77.G_ge 4 (by decide))
      have hi : Peak77.k v = size w := inverse hW
      have hs' : 32/10000 < size w := size_ge hW
      linarith only [hi,hh,hs']
    · rw [he.2,←hq];exact zmin ht hs
  have hc : Peak77.Physical.cart j 0 r = (x,y) := by
    unfold Peak77.Physical.cart
    rw [hv,Peak77.Physical.X_zero]
    have h₁ : Peak77.W j v 0 = W x y := by
      rw [Peak77.W,he.1]; exact hw
    have h₂ := coords x y
    rw [hU] at h₂
    unfold Peak77.point
    rw [h₁]
    exact Prod.ext h₂.1.symm h₂.2.symm
  let h := Peak77.Physical.deficit j (x,y)
  have hh : h ∈ Peak77.Scalar.launch j := Peak77.Ray.safe.pad hs (deficit ht j)
  have hm := Peak77.Scalar.launch_subset hh
  have hi : Peak77.A j true 0 r = h := by rw [←Peak77.Physical.deficit_eq hl,hc]
  refine ⟨h,hh,?_⟩
  rw [Peak77.Physical.line_mark hm,Peak77.R_unique hm hr hi,Peak77.Physical.location,hc]

theorem capture (ht : Track l F) {t : ℝ} (hU : U (l.x t) (l.y t) = 0)
    (hW : R true < sign j*W (l.x t) (l.y t)) (hs : Peak77.F0-F ∈ Peak77.Ray.safe j) :
    Γ ∈ Peak77.traces j := by
  obtain ⟨h,hh,he⟩ := ray_mark (ht.point t) hU hW hs
  exact Peak77.Ray.capture ht.periodic hh (he.symm ▸ l.back t)

end
end Quartic77.Upper.Detect.Ray
