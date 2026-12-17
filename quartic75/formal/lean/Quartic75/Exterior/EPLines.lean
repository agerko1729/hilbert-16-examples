import Quartic75.Exterior.EPData

/-!
# The radial coordinate and its stretch along two nearby radii

The nominal value and its first two derivatives are Lipschitz on the
wall chart. Combining these bounds with the uniform comparisons at
one point avoids differentiating the actual coordinate a third time.
-/
namespace Peak75
open Center75
noncomputable section
set_option autoImplicit false

namespace CurveStretch

private theorem point_bound {u v x : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) : |v+x*u| ≤ 20 := by
  have hw : |x*u| ≤ 19 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hx
  linarith only [abs_add_le v (x*u),hw,hv]

private theorem point_distance {u v x y : ℝ} (hu : |u| ≤ 1) (hxy : |x-y| ≤ G^26*tiny) :
    |(v+x*u)-(v+y*u)| ≤ G^26*tiny := by
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hxy

private theorem nominal_bound {x : ℝ} (hx : |x| ≤ 20) :
    |stretch false x| ≤ 8000 ∧ |deriv (stretch false) x| ≤ 8000 ∧
      |deriv (deriv (stretch false)) x| ≤ 8000 := by
  have h₀ := le_max_right x 0
  have h₂ : max x 0 ≤ 20 := max_le (le_of_abs_le hx) (by norm_num)
  rw [stretch_nominal, stretch_deriv_nominal, stretch_second_nominal,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · linarith [pow_le_pow_left₀ h₀ h₂ 3]
  · linarith [pow_le_pow_left₀ h₀ h₂ 2]
  · linarith

private theorem nominal_lipschitz {x y : ℝ} (hx : |x| ≤ 20) (hy : |y| ≤ 20) :
    |stretch false x - stretch false y| ≤ 1200*|x-y| ∧
    |deriv (stretch false) x - deriv (stretch false) y| ≤ 1200*|x-y| ∧
    |deriv (deriv (stretch false)) x - deriv (deriv (stretch false)) y| ≤ 1200*|x-y| := by
  let v := max x 0
  let w := max y 0
  have v₀ : 0 ≤ v := le_max_right _ _
  have w₀ : 0 ≤ w := le_max_right _ _
  have v₂ : v ≤ 20 := max_le (le_of_abs_le hx) (by norm_num)
  have w₂ : w ≤ 20 := max_le (le_of_abs_le hy) (by norm_num)
  have hw : |v-w| ≤ |x-y| := abs_max_sub_max_le_abs x y 0
  have scale {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1200) : |a*(v-w)| ≤ 1200*|x-y| := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul ha' hw (abs_nonneg _) (by norm_num)
  simp only [stretch_nominal, stretch_deriv_nominal, stretch_second_nominal]
  change |v^3-w^3| ≤ _ ∧ |3*v^2-3*w^2| ≤ _ ∧ |6*v-6*w| ≤ _
  rw [show v^3-w^3=(v^2+v*w+w^2)*(v-w) by ring,
      show 3*v^2-3*w^2=(3*(v+w))*(v-w) by ring, ← mul_sub]
  refine ⟨scale (by positivity) ?_, scale (by positivity) (by linarith),
    scale (by norm_num) (by norm_num)⟩
  linarith [pow_le_pow_left₀ v₀ v₂ 2, pow_le_pow_left₀ w₀ w₂ 2,
    mul_le_mul v₂ w₂ w₀ (by norm_num : (0:ℝ) ≤ 20)]

private theorem perturbed {v w z e : ℝ} (he : tiny ≤ e)
    (h₀ : |v-w| ≤ tiny) (hw : |w| ≤ 8000) (hz : |z| ≤ 8000)
    (h₁ : |w-z| ≤ 1200*e) : PairBound e (10^4) v z := by
  constructor
  · linarith [abs_sub_abs_le_abs_sub v w, tiny_small]
  · linarith
  · linarith [abs_sub_le v w z, tiny_pos]

private theorem pair {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    PairBound (G^26*tiny) (10^4) (stretch true (v+x*u)) (stretch false (v+y*u)) ∧
    PairBound (G^26*tiny) (10^4) (deriv (stretch true) (v+x*u)) (deriv (stretch false) (v+y*u)) ∧
    PairBound (G^26*tiny) (10^4)
      (deriv (deriv (stretch true)) (v+x*u)) (deriv (deriv (stretch false)) (v+y*u)) := by
  have he : tiny ≤ G^26*tiny := le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one)
  have xx := point_bound hu hv hx
  have yy := point_bound hu hv hy
  have zz := mul_le_mul_of_nonneg_left (point_distance (v:=v) hu hxy) (by norm_num : (0:ℝ) ≤ 1200)
  obtain ⟨v₀,v₁,v₂⟩ := nominal_bound xx
  obtain ⟨w₀,w₁,w₂⟩ := nominal_bound yy
  obtain ⟨p₀,p₁,p₂⟩ := nominal_lipschitz xx yy
  exact ⟨perturbed he (stretch_close xx) v₀ w₀ (p₀.trans zz),
         perturbed he (stretch_deriv_close xx) v₁ w₁ (p₁.trans zz),
         perturbed he (stretch_second_close xx) v₂ w₂ (p₂.trans zz)⟩

private theorem rescale {v w u e C : ℝ} (hu : |u| ≤ 1) (p : PairBound e C v w) :
    PairBound e C (v*u) (w*u) := by
  have h (z : ℝ) : |z*u| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) hu
  exact ⟨(h v).trans p.left, (h w).trans p.right, by rw [← sub_mul]; exact (h _).trans p.close⟩

private theorem coord_D (v u x : ℝ) : HasDerivAt (fun r : ℝ => v+r*u) u x := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id x).mul_const u).const_add v

private theorem compose {u v x y e C : ℝ} {f : Bool → ℝ → ℝ} (hu : |u| ≤ 1)
    (hd : ∀ b, Differentiable ℝ (f b))
    (hv : PairBound e C (f true (v+x*u)) (f false (v+y*u)))
    (hp : PairBound e C (deriv (f true) (v+x*u)) (deriv (f false) (v+y*u))) :
    Twin e C (fun b r => f b (v+r*u)) x y := by
  have h (b : Bool) (r : ℝ) :
      HasDerivAt (fun z => f b (v+z*u)) (deriv (f b) (v+r*u)*u) r :=
    (hd b (v+r*u)).hasDerivAt.comp (h := fun z => v+z*u) r (coord_D v u r)
  refine ⟨(h true x).differentiableAt, (h false y).differentiableAt, hv, ?_⟩
  rw [(h true x).deriv, (h false y).deriv]
  exact rescale hu hp

end CurveStretch
open CurveStretch

theorem coord_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) : Twin (G^26*tiny) (10^2) (fun _ r => v+r*u) x y := by
  have he : 0 ≤ G^26*tiny := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
  refine ⟨(coord_D v u x).differentiableAt, (coord_D v u y).differentiableAt, ?_, ?_⟩
  · exact ⟨(point_bound hu hv hx).trans (by norm_num), (point_bound hu hv hy).trans (by norm_num),
      (point_distance (v:=v) hu hxy).trans (le_mul_of_one_le_left he (by norm_num))⟩
  · rw [(coord_D v u x).deriv, (coord_D v u y).deriv]
    exact Cap75.PairBound.equal he (hu.trans (by norm_num))

theorem stretch_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    Twin (G^26*tiny) (10^4) (fun b r => stretch b (v+r*u)) x y := by
  obtain ⟨h,h',_⟩ := pair hu hv hx hy hxy
  exact compose hu (fun b => (stretch_smooth b).differentiable (by norm_num)) h h'

theorem stretchD_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    Twin (G^26*tiny) (10^4) (fun b r => deriv (stretch b) (v+r*u)) x y := by
  obtain ⟨_,h,h'⟩ := pair hu hv hx hy hxy
  have hd (b : Bool) : ContDiff ℝ 1 (deriv (stretch b)) := (stretch_smooth b).deriv'
  exact compose (f := fun b => deriv (stretch b)) hu
    (fun b => (hd b).differentiable (by norm_num)) h h'

end
end Peak75
