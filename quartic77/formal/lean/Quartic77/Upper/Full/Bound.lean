import Quartic77.Upper.Full.Cubic
import Quartic77.Upper.Full.Denominator
import Quartic77.Upper.Full.Log

/-! The entire inner height interval from an exponentially small gap up
to the twenty full cycles. -/
namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 650
variable {j w : ℝ} {P : Box}

theorem middle (hw : w∈wide) (hp : 0 < w) (hj : j∈span) :
    |scoreDiff mid shifted j w| ≤ (1/10^360)/(|j|+w) := by
  let r := max |j| (Real.sqrt w)
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hp
  have hr : 0 < r := hs.trans_le (le_max_right _ _)
  have hr₁ : r ≤ 1 := max_le (abs_le.mpr hj) (Real.sqrt_le_one.mpr hw.2)
  have hh : Cone j w r := ⟨⟨hr.le,hr₁⟩,le_max_left _ _,hw,
    (Real.sq_sqrt hw.1).symm.le.trans (pow_le_pow_left₀ hs.le (le_max_right _ _) 2)⟩
  have hD : r^4/10^77 ≤ scoreDen mid shifted j w := by
    have hv : r^2/100 ≤ w+(mid.t j)^2 := by
      rcases le_total (Real.sqrt w) |j| with hl|hl
      · rw [show r=|j| from max_eq_left hl,sq_abs,mid_t,mid_i]
        nlinarith only [sq_nonneg j,hp]
      · rw [show r=Real.sqrt w from max_eq_right hl,Real.sq_sqrt hw.1]
        linarith only [sq_nonneg (mid.t j),hp]
    have he := pow_le_pow_left₀ (by positivity) hv 2
    linarith only [he,wide_lower hh.loose.x hw hp]
  have hd : 0 ≤ scoreDen mid shifted j w := (by positivity : 0 ≤ r^4/10^77).trans hD
  have he := hh.vanishing hr
  rw [← (interior hw hp).score_eq,abs_mul,abs_of_nonneg hd] at he
  have hg := (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans he
  have hm : r*|scoreDiff mid shifted j w| ≤ 1/10^361 :=
    le_of_mul_le_mul_right (by linarith only [hg] :
      (r*|scoreDiff mid shifted j w|)*r^3 ≤ (1/10^361)*r^3) (pow_pos hr _)
  have hu : |j|+w ≤ 2*r := by nlinarith only [hh.ray,hh.height,hr,hr₁]
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hm,mul_le_mul_of_nonneg_left hu (abs_nonneg (scoreDiff mid shifted j w))]

theorem all_rays (hw : w∈wide) (hp : 0 < w) (hP : Tab.tree.Has P) (hj : j∈span) :
    |scoreDiff P shifted j w| ≤ (1/10^360)/(|j|+w) := by
  by_cases e : P=mid
  · subst P; exact middle hw hp hj
  have hg := checked hw
  have he := hg.score (coupled hw) hP hj
  have h₁ := pow_le_pow_left₀ (by norm_num) (wide_far hP e hj) 2
  rw [sq_abs] at h₁
  have h₂ : (1:ℝ)/100 ≤ w+(P.t j)^2 := by linarith only [h₁,hp]
  have h₃ := pow_le_pow_left₀ (by norm_num) h₂ 2
  have hd : 1/10^77 ≤ scoreDen P shifted j w := by
    linarith only [h₃,wide_lower ((hg.panel _ hP).order.t_mem hj) hw hp]
  have hn : 0 ≤ scoreDen P shifted j w := (by positivity : (0:ℝ) ≤ 1/10^77).trans hd
  rw [← (interior hw hp).score_eq,abs_mul,abs_of_nonneg hn,tol] at he
  have hu := (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans he
  have hv : |j|+w ≤ 2 := by linarith only [abs_le.mpr hj,hw.2]
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hu,mul_le_mul_of_nonneg_left hv (abs_nonneg (scoreDiff P shifted j w))]

theorem near_tangent (hw : w∈wide) (hL : 1/10^5000 ≤ w) :
    |value Tab.tree Tab.label.real w-Full77.period (H w)| ≤ 1/10^350 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/10^5000) hL
  have hi := interior hw hp
  have hg := checked hw
  have ht (P : Box) (hP : Tab.tree.Has P) : |arc (scoreDiff P shifted) (-1) 1 w| ≤
      100000*(1/10^360) :=
    integral_log (hi.score_cont P (hg.panel P hP).F_smooth) hp hL hw.2 (by positivity)
      (fun _ hj => all_rays hw hp hP hj)
  have hh : (Tab.tree.size:ℝ) ≤ 1000 := by exact_mod_cast hg.count
  exact (hi.error hg ht).trans (by linarith only [hh])

end
end Full77.Upper
