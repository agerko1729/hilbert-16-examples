import Quartic77.Exterior.AnnularTile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Quartic77.Exterior.PeakTile
import Quartic75.Flow.UMPolarBand
import Mathlib.Analysis.Calculus.Deriv.Inverse

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAPolarBase, EAFan, EAFanNominal, EALines, EAFanTwin, EAPolarDeriv, EAThetaBase, EAPolarInv. -/

/-! # The annular angular chart and the radial inverse -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

theorem A_period (j b : Bool) (s r : ℝ) : A j b (s+2*Real.pi) r = A j b s r := by
  simp only [A,X,V,Y,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem R_period {j b : Bool} {s h : ℝ} (_hh : h ∈ Ioo (554/100:ℝ) (hi j)) :
    R j b (s+2*Real.pi) h = R j b s h := by
  simp only [R,A_period]

def plusY (b : Bool) (v : ℝ) := deriv (stretch b) (1+v)
def minusY (b : Bool) (v : ℝ) := -deriv (stretch b) (1-v)
def fanY (b : Bool) (v : ℝ) :=
  2*(plusY b v * minus b v - plus b v * minusY b v)/(plus b v+minus b v)^2
def depthY (b : Bool) (v : ℝ) :=
  plusY b v+minusY b v-12*v + 2*ep b*(plusY b v+minusY b v)/(plus b v+minus b v)
def Xr (_j b : Bool) (s r : ℝ) := fanY b (Y s r)*Real.sin s
def Xs (_j b : Bool) (s r : ℝ) := fanY b (Y s r)*(r*Real.cos s)

structure Shape.Est : Prop where
  continuous : ∀ j b, Continuous (uncurry (A j b))
  smooth : ∀ {j b s r}, tile j (V s r) (X j b s r) → ContDiffAt ℝ 2 (uncurry (A j b)) (s,r)
  A_tile : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j → tile j (V s r) (X j b s r)
  A_tile' : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    ∀ b' : Bool, tile j (V s r) (X j b' s r)
  A_lower : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ∈ Icc (552/100:ℝ) (hi j) →
    1/10^7 ≤ d2 (A j b) s r
  A_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |A j true s r - A j false s r| ≤ G^25*tiny
  A_deriv_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny
  A_bottom : ∀ j b s, A j b s (1/10^6) < 552/100
  A_top : ∀ j b s, hi j < A j b s 6

end
end Annular77

/-! # A monotone angular coordinate for the rays of each half annulus -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Fan

lemma nonneg (b : Bool) (v : ℝ) : 0 ≤ stretch b v := by
  cases b
  · rw [stretch_nominal]; positivity
  · exact (stretch_pos _).le

lemma above (b : Bool) {v : ℝ} (hv : 1 ≤ v) : 1/2 ≤ stretch b v := by
  cases b
  · rw [stretch_nominal,max_eq_left (zero_le_one.trans hv)]
    exact le_trans (by norm_num) (one_le_pow₀ hv)
  · exact (Peak77.Coords.stretch_one true).1.trans (stretch_mono.monotone hv)

theorem sum_lower (b : Bool) (v : ℝ) : 1/2 ≤ plus b v + minus b v := by
  unfold plus minus
  rcases le_total 0 v with h | h
  · linarith only [above b (v:=1+v) (by linarith only [h]),nonneg b (1-v)]
  · linarith only [above b (v:=1-v) (by linarith only [h]),nonneg b (1+v)]

theorem sum_pos (b : Bool) (v : ℝ) : 0 < plus b v+minus b v :=
  lt_of_lt_of_le (by norm_num) (sum_lower ..)

theorem bound (b : Bool) (v : ℝ) : |fan b v| ≤ 1 := by
  unfold fan
  rw [abs_div,abs_of_pos (sum_pos ..),div_le_one (sum_pos ..)]
  unfold plus minus
  rw [abs_le]
  constructor <;> linarith only [nonneg b (1+v),nonneg b (1-v)]

theorem bound_true (v : ℝ) : |fan true v| < 1 := by
  unfold fan
  rw [abs_div,abs_of_pos (sum_pos ..),div_lt_one (sum_pos ..)]
  unfold plus minus
  rw [abs_lt]
  constructor <;> linarith only [stretch_pos (1+v),stretch_pos (1-v)]

theorem zero (b : Bool) : fan b 0 = 0 := by simp [fan,plus,minus]

theorem plus_smooth (b : Bool) : ContDiff ℝ 2 (plus b) :=
  (stretch_smooth b).comp (contDiff_const.add contDiff_id)
theorem minus_smooth (b : Bool) : ContDiff ℝ 2 (minus b) :=
  (stretch_smooth b).comp (contDiff_const.sub contDiff_id)

theorem smooth (b : Bool) : ContDiff ℝ 2 (fan b) :=
  ((plus_smooth b).sub (minus_smooth b)).div ((plus_smooth b).add (minus_smooth b))
    (fun v => (sum_pos b v).ne')

theorem depth_smooth (b : Bool) : ContDiff ℝ 2 (depth b) := by
  have hp := (plus_smooth b).add (minus_smooth b)
  have hh : ContDiff ℝ 2 (fun v : ℝ => (1+v)^3+(1-v)^3+2*ep b) := by fun_prop
  exact (hp.sub hh).add (contDiff_const.mul (hp.log (fun v => (sum_pos b v).ne')))

theorem plus_der (b : Bool) (v : ℝ) : HasDerivAt (plus b) (plusY b v) v := by
  have h := ((stretch_smooth b).differentiable (by norm_num) (1+v)).hasDerivAt
  exact (h.comp v ((hasDerivAt_id' v).const_add 1)).congr_deriv (by rw [mul_one];rfl)

theorem minus_der (b : Bool) (v : ℝ) : HasDerivAt (minus b) (minusY b v) v := by
  have h := ((stretch_smooth b).differentiable (by norm_num) (1-v)).hasDerivAt
  exact (h.comp v ((hasDerivAt_id' v).const_sub 1)).congr_deriv (by rw [mul_neg_one];rfl)

theorem der (b : Bool) (v : ℝ) : HasDerivAt (fan b) (fanY b v) v := by
  have h := plus_der b v
  have g := minus_der b v
  apply ((h.sub g).div (h.add g) (sum_pos b v).ne').congr_deriv
  simp only [fanY,Pi.add_apply,Pi.sub_apply]
  ring

theorem depth_der (b : Bool) (v : ℝ) : HasDerivAt (depth b) (depthY b v) v := by
  have h := (plus_der b v).add (minus_der b v)
  have hv := hasDerivAt_id' v
  have g := (((hv.const_add 1).pow 3).add ((hv.const_sub 1).pow 3)).add_const (2*ep b)
  apply ((h.sub g).add ((h.log (sum_pos b v).ne').const_mul (2*ep b))).congr_deriv
  simp only [depthY,Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem pos (v : ℝ) : 0 < fanY true v := by
  have hh := sum_pos true v
  have hp : 0 < plus true v := stretch_pos _
  have hm : 0 < minus true v := stretch_pos _
  have hu : 0 < plusY true v := stretch_deriv_pos _
  have hv : minusY true v < 0 := neg_neg_of_pos (stretch_deriv_pos _)
  unfold fanY
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ((mul_neg_of_pos_of_neg hp hv).trans
    (mul_pos hu hm)))) (sq_pos_of_pos hh)

theorem mono : StrictMono (fan true) := strictMono_of_deriv_pos (by
  intro v
  rw [(der true v).deriv]
  exact pos _)

end Fan

end
end Annular77

/-! # The fan freezes on the wall portions of the limiting contour -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Fan
variable {v : ℝ}

lemma middle (h : |v| ≤ 1) : depth false v=0 ∧ depthY false v=0 ∧ 0 ≤ fanY false v ∧ fanY false v ≤ 3 := by
  have hp : 0 ≤ 1+v := by linarith only [(abs_le.mp h).1]
  have hm : 0 ≤ 1-v := by linarith only [(abs_le.mp h).2]
  have he : fanY false v = 3*(1-v^2)^2/(1+3*v^2)^2 := by
    simp only [fanY,plus,minus,plusY,minusY,stretch_nominal,stretch_deriv_nominal,
      max_eq_left hp,max_eq_left hm]
    rw [show (1+v)^3+(1-v)^3=2*(1+3*v^2) by ring]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · simp only [depth,ep,Bool.false_eq_true,if_false,plus,minus,stretch_nominal,max_eq_left hp,max_eq_left hm]
    ring
  · simp only [depthY,ep,Bool.false_eq_true,if_false,plusY,minusY,stretch_deriv_nominal,
      max_eq_left hp,max_eq_left hm]
    ring
  · rw [he]; positivity
  · rw [he,div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg v,sq_nonneg (v^2)]

lemma outside (h : 1 ≤ |v|) : depth false v=(|v|-1)^3 ∧
    v*depthY false v=3*|v| *(|v|-1)^2 ∧ fanY false v=0 := by
  simp only [depth,depthY,fanY,ep,Bool.false_eq_true,if_false,plus,minus,plusY,minusY,
    stretch_nominal,stretch_deriv_nominal]
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv] at h ⊢
    rw [max_eq_left (by linarith only [h] : 0 ≤ 1+v),max_eq_right (by linarith only [h] : 1-v ≤ 0)]
    refine ⟨?_,?_,?_⟩ <;> ring
  · rw [abs_of_nonpos hv] at h ⊢
    rw [max_eq_right (by linarith only [h] : 1+v ≤ 0),max_eq_left (by linarith only [h] : 0 ≤ 1-v)]
    refine ⟨?_,?_,?_⟩ <;> ring

lemma depth_pos (v : ℝ) : 0 ≤ depth false v := by
  rcases le_total |v| 1 with h | h
  · rw [(middle h).1]
  · rw [(outside h).1]
    exact pow_nonneg (sub_nonneg.mpr h) _

lemma depth_slope (v : ℝ) : 0 ≤ v*depthY false v := by
  rcases le_total |v| 1 with h | h
  · rw [(middle h).2.1,mul_zero]
  · rw [(outside h).2.1]; positivity

lemma strong (h : 3/10 ≤ depth false v) : 2 ≤ v*depthY false v ∧ fanY false v=0 := by
  have hh : 1 ≤ |v| := by
    by_contra! hn
    linarith only [(middle hn.le).1,h]
  obtain ⟨hd,he,hy⟩ := outside hh
  rw [hd] at h
  have hg : 65/100 ≤ |v|-1 := by
    by_contra! hn
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hh) hn.le 3,h]
  refine ⟨?_,hy⟩
  rw [he]
  nlinarith only [h,hg]

lemma turn (v : ℝ) : |v*fanY false v| ≤ 3 := by
  rcases le_total |v| 1 with h | h
  · rw [abs_mul,abs_of_nonneg (middle h).2.2.1]
    exact (mul_le_of_le_one_left (middle h).2.2.1 h).trans (middle h).2.2.2
  · rw [(outside h).2.2]; norm_num

end Fan

end
end Annular77

/-!
# The radial coordinate and its stretch along two nearby radii

The nominal value and its first two derivatives are Lipschitz on the
wall chart. Combining these bounds with the uniform comparisons at
one point avoids differentiating the actual coordinate a third time.
-/
namespace Annular77
open Center77
variable {δ : ℝ}
noncomputable section
set_option autoImplicit false

namespace CurveStretch

private theorem point_bound {u v x : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) : |v+x*u| ≤ 20 := by
  have hw : |x*u| ≤ 19 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hx
  linarith only [abs_add_le v (x*u),hw,hv]

private theorem point_distance {u v x y : ℝ} (hu : |u| ≤ 1) (hxy : |x-y| ≤ δ) :
    |(v+x*u)-(v+y*u)| ≤ δ := by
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
    (hxy : |x-y| ≤ δ) (he : tiny ≤ δ) :
    PairBound (δ) (10^4) (stretch true (v+x*u)) (stretch false (v+y*u)) ∧
    PairBound (δ) (10^4) (deriv (stretch true) (v+x*u)) (deriv (stretch false) (v+y*u)) ∧
    PairBound (δ) (10^4)
      (deriv (deriv (stretch true)) (v+x*u)) (deriv (deriv (stretch false)) (v+y*u)) := by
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
    (hxy : |x-y| ≤ δ) : Twin (δ) (10^2) (fun _ r => v+r*u) x y := by
  have he : 0 ≤ δ := (abs_nonneg _).trans hxy
  refine ⟨(coord_D v u x).differentiableAt, (coord_D v u y).differentiableAt, ?_, ?_⟩
  · exact ⟨(point_bound hu hv hx).trans (by norm_num), (point_bound hu hv hy).trans (by norm_num),
      (point_distance (v:=v) hu hxy).trans (le_mul_of_one_le_left he (by norm_num))⟩
  · rw [(coord_D v u x).deriv, (coord_D v u y).deriv]
    exact Cap75.PairBound.equal he (hu.trans (by norm_num))

theorem stretch_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ δ) (he : tiny ≤ δ) :
    Twin (δ) (10^4) (fun b r => stretch b (v+r*u)) x y := by
  obtain ⟨h,h',_⟩ := pair hu hv hx hy hxy he
  exact compose hu (fun b => (stretch_smooth b).differentiable (by norm_num)) h h'

theorem stretchD_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ δ) (he : tiny ≤ δ) :
    Twin (δ) (10^4) (fun b r => deriv (stretch b) (v+r*u)) x y := by
  obtain ⟨_,h,h'⟩ := pair hu hv hx hy hxy he
  have hd (b : Bool) : ContDiff ℝ 1 (deriv (stretch b)) := (stretch_smooth b).deriv'
  exact compose (f := fun b => deriv (stretch b)) hu
    (fun b => (hd b).differentiable (by norm_num)) h h'

end
end Annular77

/-! # Comparing the angular coordinate and the wall derivative along rays -/
namespace Annular77.Fan
noncomputable section
open Real
set_option autoImplicit false
variable {δ u x y : ℝ}

theorem ep_pair : PairBound tiny 1 (ep true) (ep false) := by
  have h : eps ≤ tiny := eps_small.le.trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num)) (by decide : 1 ≤ 10))
  simp only [ep,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,by norm_num,?_⟩
  · rw [abs_of_pos eps_pos]
    linarith only [h,tiny_small]
  · simpa only [sub_zero,abs_of_pos eps_pos,one_mul] using h

structure Parts (δ u x y : ℝ) : Prop where
  err : tiny ≤ δ
  v : Twin δ (10^2) (fun _ r => r*u) x y
  p : Twin δ (10^4) (fun b r => plus b (r*u)) x y
  n : Twin δ (10^4) (fun b r => minus b (r*u)) x y
  py : Twin δ (10^4) (fun b r => plusY b (r*u)) x y
  ny : Twin δ (10^4) (fun b r => minusY b (r*u)) x y

theorem parts (hu : |u| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ δ) (he : tiny ≤ δ) : Parts δ u x y := by
  have hn : |-u| ≤ 1 := by rwa [abs_neg]
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  refine ⟨he,?_,stretch_twin hu h1 hx hy hxy he,?_,stretchD_twin hu h1 hx hy hxy he,?_⟩
  · simpa only [zero_add] using coord_twin (v:=0) hu (by norm_num) hx hy hxy
  · simpa only [minus,sub_eq_add_neg,mul_neg] using stretch_twin hn h1 hx hy hxy he
  · simpa only [minusY,sub_eq_add_neg,mul_neg] using (stretchD_twin hn h1 hx hy hxy he).neg

namespace Parts
variable (t : Parts δ u x y)
include t
theorem nonneg : 0 ≤ δ := tiny_pos.le.trans t.err

private theorem recip : Twin δ (10^16) (fun b r => (plus b (r*u)+minus b (r*u))⁻¹) x y := by
  have h := t.p.add t.n
  have hx := sum_lower true (x*u)
  have hy := sum_lower false (y*u)
  have hi := h.val.inv t.nonneg (k:=2) (by norm_num) hx hy
  have dx := h.left.hasDerivAt.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hx))
  have dy := h.right.hasDerivAt.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hy))
  apply Cap75.Twin.of_der dx dy (hi.mono t.nonneg (by norm_num))
  simpa only [div_eq_mul_inv,← inv_pow,pow_two,mul_inv_rev] using
    (h.der.neg.mul (hi.mul hi)).mono t.nonneg (D:=10^16) (by norm_num)

theorem coord : Twin δ (10^45) (fun b r => fan b (r*u)) x y := by
  simp only [fan,div_eq_mul_inv]
  exact ((t.p.sub t.n).mul t.recip t.nonneg).mono t.nonneg (by norm_num)

theorem slope : Twin δ (10^45) (fun b r => fanY b (r*u)) x y := by
  simp only [fanY,div_eq_mul_inv,pow_two,mul_inv_rev]
  have h2 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(2:ℝ)| ≤ 2)
  have h := (t.py.mul t.n t.nonneg).sub (t.p.mul t.ny t.nonneg)
  exact ((h2.mul h t.nonneg).mul (t.recip.mul t.recip t.nonneg) t.nonneg).mono t.nonneg (by norm_num)

theorem wall : Twin δ (10^45) (fun b r => depthY b (r*u)) x y := by
  simp only [depthY,div_eq_mul_inv]
  have h2 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(2:ℝ)| ≤ 2)
  have h12 := Cap75.Twin.const (x:=x) (y:=y) t.nonneg (by norm_num : |(12:ℝ)| ≤ 12)
  have he : Twin δ 1 (fun b _ => ep b) x y := Cap75.Twin.constant t.nonneg (ep_pair.enlarge t.err)
  have h := t.py.add t.ny
  have k := ((h2.mul he t.nonneg).mul h t.nonneg).mul t.recip t.nonneg
  exact ((h.sub (h12.mul t.v t.nonneg)).add k).mono t.nonneg (by norm_num)
end Parts

private theorem same (hy : |y| ≤ 7) : Parts tiny 1 y y := by
  have yy : |y| ≤ 19 := hy.trans (by norm_num)
  exact parts (by norm_num) yy yy (by simpa only [sub_self,abs_zero] using tiny_pos.le) le_rfl

theorem pair (hy : |y| ≤ 7) : PairBound tiny G (fan true y) (fan false y) := by
  simpa only [mul_one] using (same hy).coord.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairY (hy : |y| ≤ 7) : PairBound tiny G (fanY true y) (fanY false y) := by
  simpa only [mul_one] using (same hy).slope.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairDepthY (hy : |y| ≤ 7) : PairBound tiny G (depthY true y) (depthY false y) := by
  simpa only [mul_one] using (same hy).wall.val.mono tiny_pos.le (G_ge 45 (by decide))

theorem pairDepth (hy : |y| ≤ 7) : PairBound tiny G (depth true y) (depth false y) := by
  have p := (same hy).p.val
  have n := (same hy).n.val
  simp only [mul_one] at p n
  have g := p.add n
  have h0 := sum_lower true y
  have hlog : |log (plus true y+minus true y)| ≤ 20000 := by
    have hl := log_le_log (by norm_num) h0
    rw [one_div,log_inv] at hl
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hw := log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h0)
    exact abs_le.mpr ⟨by linarith only [hl,ht],by linarith only [hw,le_of_abs_le g.left]⟩
  have q2 := Cap75.PairBound.equal tiny_pos.le (by norm_num : |(2:ℝ)| ≤ 2)
  have hq := q2.mul ep_pair
  have hp := hq.mul (Cap75.PairBound.equal tiny_pos.le hlog)
  have hm : |(1+y)^3+(1-y)^3| ≤ (1000:ℝ) := by
    rw [show (1+y)^3+(1-y)^3=2+6*y^2 by ring,abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at h
    linarith only [h]
  have hd := (g.sub ((Cap75.PairBound.equal tiny_pos.le hm).add hq)).add hp
  simpa only [depth,show ep false=0 from rfl,mul_zero,zero_mul] using
    (hd.mono tiny_pos.le (D:=10^45) (by norm_num)).mono tiny_pos.le (G_ge 45 (by decide))
end
end Annular77.Fan

/-! # First partial derivatives of the angular annular chart -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Polar

variable {j b : Bool} {s r : ℝ}

theorem V_smooth : ContDiff ℝ 2 (uncurry V) := by unfold V uncurry; fun_prop
theorem Y_smooth : ContDiff ℝ 2 (uncurry Y) := by unfold Y uncurry; fun_prop
theorem X_smooth (j b : Bool) : ContDiff ℝ 2 (uncurry (X j b)) :=
  (Fan.smooth b).comp Y_smooth

theorem continuous (hb : Continuous (uncurry (B j b))) : Continuous (uncurry (A j b)) :=
  (hb.comp ((V_smooth.prodMk (X_smooth j b)).continuous)).add
    (((Fan.depth_smooth b).comp Y_smooth).continuous)

theorem smooth (hb : ContDiffAt ℝ 2 (uncurry (B j b)) (V s r,X j b s r)) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  (hb.comp (f:=fun t : ℝ×ℝ => (V t.1 t.2,X j b t.1 t.2)) (s,r)
    ((V_smooth.prodMk (X_smooth j b)).contDiffAt)).add
    (((Fan.depth_smooth b).comp Y_smooth).contDiffAt)

theorem Vr (s r : ℝ) : HasDerivAt (V s) (-Real.cos s) r := by
  change HasDerivAt (fun t => w0-t*Real.cos s) _ _
  simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (Real.cos s)).const_sub w0)

theorem Yr (s r : ℝ) : HasDerivAt (Y s) (Real.sin s) r := by
  change HasDerivAt (fun t => t*Real.sin s) _ _
  simpa only [one_mul] using ((hasDerivAt_id' r).mul_const (Real.sin s))

theorem Vs (s r : ℝ) : HasDerivAt (fun t => V t r) (r*Real.sin s) s := by
  apply (((Real.hasDerivAt_cos s).const_mul r).const_sub w0).congr_deriv
  ring

theorem Ys (s r : ℝ) : HasDerivAt (fun t => Y t r) (r*Real.cos s) s :=
  (Real.hasDerivAt_sin s).const_mul r

theorem Xr_der (j b : Bool) (s r : ℝ) : HasDerivAt (X j b s) (Xr j b s r) r :=
  (Fan.der b _).comp r (Yr s r)

theorem Xs_der (j b : Bool) (s r : ℝ) : HasDerivAt (fun t => X j b t r) (Xs j b s r) s :=
  (Fan.der b _).comp (h:=fun t => Y t r) s (Ys s r)
theorem radial (hb : DifferentiableAt ℝ (uncurry (B j b)) (V s r,X j b s r)) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-Real.cos s) +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*Real.sin s :=
  ((along hb (Vr s r) (Xr_der j b s r)).add ((Fan.depth_der b (Y s r)).comp r (Yr s r))).deriv

theorem angular (hb : DifferentiableAt ℝ (uncurry (B j b)) (V s r,X j b s r)) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(r*Real.sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*Real.cos s) :=
  ((along (x:=fun t => V t r) (y:=fun t => X j b t r) hb (Vs s r) (Xs_der j b s r)).add
    ((Fan.depth_der b (Y s r)).comp (h:=fun t => Y t r) s (Ys s r))).deriv

end Polar

end
end Annular77

/-! # The regular one-form in coordinates on either exterior half-annulus -/
namespace Annular77
noncomputable section
open Real
set_option autoImplicit false

def xCoord (j : Bool) (w u : ℝ) := (point j w u).1
def yCoord (j : Bool) (w u : ℝ) := (point j w u).2

def P (j b : Bool) (w u : ℝ) :=
  theta b (xCoord j w u) (yCoord j w u) (d1 (xCoord j) w u) (d1 (yCoord j) w u)
def T (j b : Bool) (w u : ℝ) :=
  theta b (xCoord j w u) (yCoord j w u) (d2 (xCoord j) w u) (d2 (yCoord j) w u)

def rad (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * (-cos s) + T j b (V s r) (X j b s r) * Xr j b s r
def ang (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * (r*sin s) + T j b (V s r) (X j b s r) * Xs j b s r

def Denom (j b : Bool) (s r : ℝ) := d2 (A j b) s r + rate b * rad j b s r
def Num (j b : Bool) (s r : ℝ) := rad j b s r * d1 (A j b) s r - ang j b s r * d2 (A j b) s r
def H (j b : Bool) (s h : ℝ) := Num j b s (R j b s h) / Denom j b s (R j b s h)
end
end Annular77

/-! # Regular inverse of the annular energy

Only upward crossings are possible in the admissible band. At its
upper edge, comparison of the two charts uses the smaller radius.
-/
namespace Annular77
noncomputable section
open Set Function Filter Real
open scoped Topology
set_option autoImplicit false

local notation "J" => Icc (1/10^6:ℝ) 6
local notation "J'" => Ioo (1/10^6:ℝ) 6

theorem polar_subset {j : Bool} :
    Ioo (554/100:ℝ) (hi j) ⊆ Ioo (552/100:ℝ) (hi j) :=
  Ioo_subset_Ioo (by norm_num) le_rfl

namespace Shape.Est
variable (W : Shape.Est) {j b : Bool} {s h r : ℝ}
local notation "H" => Ioo (552/100:ℝ) (hi j)
local notation "H'" => Ioo (554/100:ℝ) (hi j)
include W

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  W.smooth (W.A_tile hr ha)

theorem radial_cont (j b : Bool) (s : ℝ) : Continuous (A j b s) := by
  have hh : Continuous (fun t : ℝ => (s,t)) := continuous_const.prodMk continuous_id
  have hk := (W.continuous j b).comp hh
  exact hk

theorem distance {t : ℝ} (hr : r ∈ J) (ht : t ∈ J)
    (ha : A j b s r ∈ H) (hb : A j b s t ∈ H) :
    |r-t| ≤ 10^7 * |A j b s r-A j b s t| := by
  wlog h : t ≤ r generalizing r t
  · rw [abs_sub_comm r, abs_sub_comm (A j b s r)]
    exact this ht hr hb ha (le_of_not_ge h)
  have K : Icc t r ⊆ J := Icc_subset_Icc ht.1 hr.2
  have hd : (1/10^7)*(r-t) ≤ A j b s r - A j b s t :=
    Cap75.Upper.Polar.band_growth (W.radial_cont j b s) h hb ha (by norm_num)
      (fun _ hx hf => W.A_lower (K hx) (Ioo_subset_Icc_self hf))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hd,le_abs_self (A j b s r - A j b s t)]

theorem spec (hh : h ∈ H) : R j b s h ∈ J' ∧ A j b s (R j b s h) = h := by
  unfold R
  apply Classical.epsilon_spec (p := fun r => r ∈ J' ∧ A j b s r = h)
  have hc : ContinuousOn (A j b s) J := (W.radial_cont j b s).continuousOn
  have h₁ := (W.A_bottom j b s).trans hh.1
  have h₂ := hh.2.trans (W.A_top j b s)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1/10^6:ℝ) ≤ 6) hc ⟨h₁.le,h₂.le⟩
  have hp : 1/10^6 < x := lt_of_le_of_ne hx.1 (fun e => by rw [e,he] at h₁; exact lt_irrefl _ h₁)
  have hq : x < 6 := lt_of_le_of_ne hx.2 (fun e => by rw [← e,he] at h₂; exact lt_irrefl _ h₂)
  exact ⟨x,⟨hp,hq⟩,he⟩

theorem unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r := by
  obtain ⟨ha,hb⟩ := W.spec (j := j) (b := b) (s := s) hh
  have hd := W.distance (j := j) (b := b) (s := s) (Ioo_subset_Icc_self ha) hr
    (by rwa [hb]) (by rwa [he])
  rw [he,hb,sub_self,abs_zero,mul_zero] at hd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))

theorem joint (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact W.A_smooth (Ioo_subset_Icc_self hr) (he.le.trans hh.2.le)

theorem lower (hh : h ∈ H) : 1/10^7 ≤ d2 (A j b) s (R j b s h) := by
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  exact W.A_lower (Ioo_subset_Icc_self hr) (he.symm ▸ Ioo_subset_Icc_self hh)

theorem inv_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) := by
  let p := (s,h)
  let r := R j b s h
  let f := fun x : (ℝ × ℝ) × ℝ => A j b x.1.1 x.2 - x.1.2
  obtain ⟨hr,he⟩ := W.spec (j := j) (b := b) (s := s) hh
  have ha : ContDiffAt ℝ 1 (uncurry (A j b)) (s,r) :=
    (W.joint hh).of_le (by norm_num)
  have hf : ContDiffAt ℝ 1 f (p,r) := by
    have hp : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) := by fun_prop
    exact (ha.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.2)) (p,r) hp).sub (by fun_prop)
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,r) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hp := (hf.differentiableAt pn).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p r)
    have hpos : 0 < d2 (A j b) s r :=
      lt_of_lt_of_le (by norm_num) (W.lower hh)
    have hq := ((d2_has (ha.differentiableAt pn)).sub_const h).hasFDerivAt_equiv hpos.ne'
    exact ⟨_,hq.unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hg : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction pn hinv
  have eg : g p = r := hf.implicitFunction_apply_self pn hinv
  have hgr : ∀ᶠ x in 𝓝 p, g x ∈ J' :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [eg]))
  have hgh : ∀ᶠ x in 𝓝 p, x.2 ∈ H :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hh)
  apply hg.congr_of_eventuallyEq
  filter_upwards [hgr,hgh,hf.eventually_apply_implicitFunction pn hinv] with x hx hxh ex
  apply W.unique hxh (Ioo_subset_Icc_self hx)
  change A j b x.1 (g x) - x.2 = A j b s (R j b s h) - h at ex
  rw [he,sub_self] at ex
  exact sub_eq_zero.mp ex

/-- Differentiate the inverse along a path that may vary both coordinates. -/
theorem deriv_path {x y : ℝ → ℝ} {t x' y' : ℝ} (hh : y t ∈ H)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun z => R j b (x z) (y z))
      ((y'-d1 (A j b) (x t) (R j b (x t) (y t))*x') / d2 (A j b) (x t) (R j b (x t) (y t))) t := by
  let u := fun z => R j b (x z) (y z)
  have hu : DifferentiableAt ℝ u t :=
    (along ((W.inv_smooth hh).differentiableAt (by norm_num)) hx hy).differentiableAt
  have he : (fun z => A j b (x z) (u z)) =ᶠ[𝓝 t] y :=
    (hy.continuousAt.eventually (isOpen_Ioo.mem_nhds hh)).mono (fun z hz => (W.spec hz).2)
  have hz := along ((W.joint (j := j) (b := b) (s := x t) hh).differentiableAt (by norm_num)) hx hu.hasDerivAt
  have hval := hz.unique (hy.congr_of_eventuallyEq he)
  have hn : 0 < d2 (A j b) (x t) (u t) := lt_of_lt_of_le (by norm_num) (W.lower hh)
  have hdu : deriv u t = (y'-d1 (A j b) (x t) (u t)*x') / d2 (A j b) (x t) (u t) := by
    apply (eq_div_iff hn.ne').mpr
    linarith only [hval]
  exact hdu ▸ hu.hasDerivAt

/-- Every radius no larger than the selected one has height at most the
selected level, even if its height is outside the admissible band. -/
theorem below (hh : h ∈ H) (hr : r ∈ J) (hle : r ≤ R j b s h) :
    A j b s r ≤ h := by
  by_contra! hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr.1 (W.radial_cont j b s).continuousOn
    ⟨((W.A_bottom j b s).trans hh.1).le,hn.le⟩
  have eq := W.unique hh ⟨ht.1,ht.2.trans hr.2⟩ he
  have htr : t < r := lt_of_le_of_ne ht.2 (fun e => by rw [e] at he; exact hn.ne' he)
  exact (not_lt_of_ge hle) (eq.symm ▸ htr)

private theorem compare {h' : ℝ} (hh : h ∈ H') (hh' : h' ∈ H') (hd : |h-h'| ≤ tiny)
    (hr : r ∈ J) (hle : r ≤ R j b s h') (hc : |A j b s r-h| ≤ G^25*tiny) :
    |r-R j b s h'| ≤ G^26*tiny := by
  have he : G^25*tiny ≤ 1/10^6 := by
    have ht := suppressed (m:=25) (n:=1) (by decide)
    rw [pow_one] at ht
    exact ht.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 6 (by decide)))
  have hv : A j b s r ∈ H :=
    ⟨by linarith only [(abs_le.mp hc).1,hh.1,he],(W.below (polar_subset hh') hr hle).trans_lt hh'.2⟩
  obtain ⟨hr',hhx⟩ := W.spec (b:=b) (s:=s) (polar_subset hh')
  have hdiff := W.distance hr (Ioo_subset_Icc_self hr') hv (hhx.symm ▸ polar_subset hh')
  rw [hhx] at hdiff
  have ha := abs_sub_le (A j b s r) h h'
  have h₁ := G_step (G_ge 8 (by decide)) 25
  rw [show 25+1=26 by rfl] at h₁
  have h₂ := G_mono (m:=0) (n:=25) (by decide)
  rw [pow_zero] at h₂
  have hg : 10^7*(G^25+1) ≤ G^26 := by linarith only [h₁,h₂]
  linarith only [ha,hdiff,hc,hd,mul_le_mul_of_nonneg_right hg tiny_pos.le]

theorem R_close {h' : ℝ} (hh : h ∈ H') (hh' : h' ∈ H') (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^26*tiny := by
  rcases le_total (R j true s h) (R j false s h') with ht | ht
  · obtain ⟨hr,he⟩ := W.spec (s:=s) (b:=true) (polar_subset hh)
    have hc := W.A_close (Ioo_subset_Icc_self hr) (he.le.trans hh.2.le)
    rw [he,abs_sub_comm] at hc
    exact W.compare hh hh' hd (Ioo_subset_Icc_self hr) ht hc
  · obtain ⟨hr,he⟩ := W.spec (s:=s) (b:=false) (polar_subset hh')
    have hc := W.A_close (Ioo_subset_Icc_self hr) (he.le.trans hh'.2.le)
    rw [he] at hc
    rw [abs_sub_comm] at hd ⊢
    exact W.compare hh' hh hd (Ioo_subset_Icc_self hr) ht hc

variable {h' : ℝ}

theorem R_mem (hh : h ∈ H') : R j b s h ∈ Ioo (1/10^6:ℝ) 6 :=
  (W.spec (polar_subset hh)).1

theorem A_R (hh : h ∈ H') : A j b s (R j b s h) = h :=
  (W.spec (polar_subset hh)).2

theorem R_unique (hh : h ∈ H') (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  W.unique (polar_subset hh) hr he

theorem R_smooth (hh : h ∈ H') : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  W.inv_smooth (polar_subset hh)

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H') (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s := by
  simpa only [id_eq, mul_one] using
    W.deriv_path (j := j) (b := b) (polar_subset hh) (hasDerivAt_id s) hd

theorem R_s (hh : h ∈ H') :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s := by
  simpa only [zero_sub] using W.R_along (j := j) (b := b) (h := fun _ => h) hh (hasDerivAt_const s h)

theorem R_h (hh : h ∈ H') : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h := by
  simpa only [id_eq, mul_zero, sub_zero, one_div] using
    W.deriv_path (j := j) (b := b) (y := id) (polar_subset hh) (hasDerivAt_const h s) (hasDerivAt_id h)

theorem R_tile' (hh : h ∈ H') (b' : Bool) : tile j (V s (R j b s h)) (X j b' s (R j b s h)) :=
  W.A_tile' (Ioo_subset_Icc_self (W.R_mem hh)) ((W.A_R hh).le.trans hh.2.le) b'

theorem R_tile (hh : h ∈ H') : tile j (V s (R j b s h)) (X j b s (R j b s h)) := W.R_tile' hh b

theorem R_lower (hh : h ∈ H') : 1/10^7 ≤ d2 (A j b) s (R j b s h) :=
  W.lower (polar_subset hh)

theorem R_A_smooth (hh : h ∈ H') : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) :=
  W.joint (polar_subset hh)

theorem R_lip (hh : h ∈ H') (hh' : h' ∈ H') :
    |R j b s h - R j b s h'| ≤ 10^7 * |h-h'| := by
  have hd := W.distance (j := j) (b := b) (s := s)
    (Ioo_subset_Icc_self (W.R_mem (j := j) (b := b) (s := s) hh))
    (Ioo_subset_Icc_self (W.R_mem (j := j) (b := b) (s := s) hh'))
    (by rw [W.A_R hh]; exact polar_subset hh) (by rw [W.A_R hh']; exact polar_subset hh')
  rwa [W.A_R hh,W.A_R hh'] at hd

end Shape.Est
end
end Annular77
