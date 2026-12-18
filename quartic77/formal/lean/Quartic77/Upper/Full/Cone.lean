import Quartic77.Upper.Full.Path
import Quartic77.Upper.Full.Score

namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 620

structure Cone (j w r : ℝ) : Prop where
  range : r∈wide
  ray : |j| ≤ r
  level : w∈wide
  height : w ≤ r^2

variable {j w r a b x : ℝ}

theorem on_cone (ha : a∈span) (hb : b∈wide) (hx : |x| ≤ 1) : Cone (a*x) (b*x^2) |x| := by
  have h : b*x^2 ≤ |x|^2 := by rw [sq_abs];exact mul_le_of_le_one_left (sq_nonneg _) hb.2
  have hu : |x|^2 ≤ 1 := by nlinarith only [hx,abs_nonneg x]
  refine ⟨⟨abs_nonneg x,hx⟩,?_,⟨mul_nonneg hb.1 (sq_nonneg x),h.trans hu⟩,h⟩
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ha)

theorem Cone.param (h : Cone j w r) (hr : 0 < r) :
    ∃ a ∈ span, ∃ b ∈ wide, a*r=j ∧ b*r^2=w := by
  refine ⟨j/r,abs_le.mp ?_,w/r^2,⟨div_nonneg h.level.1 (sq_nonneg _),?_⟩,
    div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')⟩
  · rw [abs_div,abs_of_pos hr,div_le_one hr]
    exact h.ray
  · exact (div_le_one (sq_pos_of_pos hr)).mpr h.height

theorem Cone.j_mem (h : Cone j w r) : j∈span := abs_le.mp (h.ray.trans h.range.2)

theorem Cone.tight (h : Cone j w r) :
    Near (1/10^543*r) (mid.t j) mid.i (lift j w) (trueLam mid j w) := by
  have hu := (checked h.level).panel mid three_mem
  have hs := hu.safe j h.j_mem
  have hb : |mid.lam j w| ≤ 3/2 := by rw [abs_of_pos hs.v_pos]; linarith only [hs.vhi]
  have hd := lift_shift j w
  have hv : |lift j w| ≤ 2 := by
    unfold tol at hd
    linarith only [hb,hd,abs_sub_abs_le_abs_sub (lift j w) (mid.lam j w)]
  have he : |lift j w-trueLam mid j w| ≤ 1/10^543*r := by
    have hr : w ≤ r := by nlinarith only [h.height,h.range.1,h.range.2]
    linarith only [lift_error h.j_mem h.level, h.ray,hr,h.range.1]
  exact ⟨hu.order.t_mem h.j_mem,hu.order.i_mem,
    (pair hv he (by linarith only [h.range.2])).mono (by norm_num)⟩

theorem Cone.loose (h : Cone j w r) :
    Near (1/10^525) (mid.t j) mid.i (lift j w) (trueLam mid j w) := by
  have ht := h.tight
  have hv : |lift j w| ≤ 2 := by
    have hs := ((checked h.level).panel mid three_mem).safe j h.j_mem
    have he := lift_shift j w
    rw [abs_le,tol] at he
    rw [abs_le]
    constructor <;> linarith only [hs.v_pos,hs.vhi,he.1,he.2]
  have he : |lift j w-trueLam mid j w| ≤ 1/10^525 := by
    have hh : |lift j w-trueLam mid j w| ≤ 3*(1/10^543*r) := ht.radius.val.close
    linarith only [hh,h.range.2]
  exact ⟨ht.x,ht.y,(pair hv he (by norm_num)).mono (by norm_num)⟩

theorem Cone.variation {f : ℝ → ℝ → ℝ} (h : Cone j w r) (hr : 0 < r)
    (hd : ∀ a b, Poly 100000 (onPath a b f)) (hz : f 0 0=0)
    (hb : ∀ j w r, Cone j w r → |f j w| ≤ 10^10) : |f j w| ≤ 10^21*r := by
  obtain ⟨a,ha,b,hb',he,he'⟩ := h.param hr
  have hh : |onPath a b f r| ≤ 2*(100000:ℝ)^2*10^10*|r| :=
    (hd a b).variation (fun x hx => hb _ _ _ (on_cone ha hb' hx))
      (by rw [path_origin,hz]) (Level.wide_abs h.range)
  rw [onPath,he,he',abs_of_pos hr] at hh
  linarith only [hh,hr]

private theorem divided {p q r : ℝ} (hr : 0 < r)
    (hv : |p| ≤ 10^21*r) (hd : |p-q| ≤ 10^10*(1/10^543*r)) :
    Pair (1/10^525) (10^22) (p/r) (q/r) := by
  have hs : |p/r| ≤ 10^21 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr];exact hv
  have he : |p/r-q/r| ≤ 1/10^525 := by
    rw [←sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [hd,hr]
  exact (pair hs he (by norm_num)).mono (by norm_num)

theorem Cone.D (h : Cone j w r) (hr : 0 < r) :
    Pair (1/10^525) (10^22) (dModel j w/r) (coeff.D (mid.t j) (trueLam mid j w)/r) := by
  have he (j w r : ℝ) (h : Cone j w r) : |dModel j w| ≤ 10^10 :=
    h.tight.dm.val.left.trans (by norm_num)
  refine divided hr (h.variation hr Path.D dModel_zero he) ?_
  exact (h.tight.dm.mono (by norm_num : (150:ℝ) ≤ 10^10)).val.close

theorem Cone.Y (h : Cone j w r) (hr : 0 < r) :
    Pair (1/10^525) (10^22) (yModel j w/r) (normal coeff (mid.t j) mid.i (trueLam mid j w)/r) := by
  have he (j w r : ℝ) (h : Cone j w r) : |yModel j w| ≤ 10^10 := (Near.normal h.tight).val.left
  exact divided hr (h.variation hr Path.Y yModel_zero he) (Near.normal h.tight).val.close

theorem Cone.left (h : Cone j w r) (hr : 0 < r) :
    |shifted.left (mid.t j) w/r^2| ≤ 10 := by
  rw [abs_div,abs_of_pos (sq_pos_of_pos hr),div_le_iff₀ (sq_pos_of_pos hr)]
  have ht : |mid.t j| ≤ r := by rw [mid_t,abs_mul,mid_i];norm_num;linarith only [h.ray,hr]
  have hb : |shifted.β w| ≤ r := by
    have he : w ≤ r := by nlinarith only [h.height,h.range.1,h.range.2]
    linarith only [shifted_size h.level,he,hr]
  have hd := ArcSize.minus ht hb
  have hv : |w| ≤ r^2 := by rw [abs_of_nonneg h.level.1];exact h.height
  have hu := (rho_bounds h.level).2
  exact (ArcSize.plus (ArcSize.prod hd hd) (ArcSize.prod hv (ArcSize.prod hu hu))).trans
    (by nlinarith only [sq_nonneg r])

end
end Full77.Upper
