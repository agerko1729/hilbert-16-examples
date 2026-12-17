import Quartic77.Upper.Exterior.SlopeProposals

/-! # Uniform division and quadrature error bounds -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff MeasureTheory Set
noncomputable section
set_option autoImplicit false
variable {F u v e x y z : ℝ} {i : Bool} {s : Shape}

theorem div_error {d t : ℕ} (hp : dy d ≤ x) (he : |z*x-y| ≤ dy (t+d)) :
    |z-y/x| ≤ dy t := by
  have hx := (dy_pos _).trans_le hp
  have hh : z*x-y = (z-y/x)*x := by field_simp
  rw [hh,abs_mul,abs_of_pos hx,dy_add] at he
  exact le_of_mul_le_mul_right (he.trans (mul_le_mul_of_nonneg_left hp (dy_pos _).le)) hx

theorem root_floor (h : Shape.Valid F s u) (hy : 1/128 ≤ y) (he : |y-x| ≤ dy s.rad) :
    1/256 ≤ x := by
  have hb := dy_anti h.rad_ge
  have hm : dy 10 = 1/1024 := by norm_num [dy]
  rw [hm] at hb
  linarith only [hy,hb,(abs_le.mp he).2]

theorem Correct.z_floor (h : Correct F s u) (hz : a F ≤ z) : dy s.min ≤ z :=
  ((div_le_iff₀ (by positivity : (0:ℝ)<2^s.min)).mpr (by rw [mul_comm]; exact h.floor)).trans hz

def Shape.den (s : Shape) := 5+2*s.min

theorem Correct.den_floor (h : Correct F s u) (hz : a F ≤ z) (hx : 1/256 ≤ x) :
    dy s.den ≤ delta*z^2*x := by
  have hf := h.z_floor hz
  have hb := pow_le_pow_left₀ (dy_pos _).le hf 2
  have hd := mul_le_mul delta_big.le hx (by norm_num) (by linarith only [delta_big])
  have he := mul_le_mul (show (1:ℝ)/32 ≤ delta*x by linarith only [hd]) hb (sq_nonneg _)
    (by linarith only [hd])
  rw [Shape.den,show 2*s.min=s.min+s.min by omega,dy_add,dy_add,
    show dy 5=1/32 by norm_num [dy]]
  linarith only [he]

theorem Proposal.dc (a : Proposal) (u : ℝ) : Continuous (deriv (a.fn u)) := by
  have he : deriv (a.fn u) = val a.n (Quartic77.Packed.diff a.coeff) u :=
    funext fun t => (a.has u t).deriv
  rw [he]; exact continuous_iff_continuousAt.mpr fun t => (val_der _ _ _ _).continuousAt

theorem Proposal.area_eq (a : Proposal) (u : ℝ) :
    a.area u = ∫ t in (-1:ℝ)..1, deriv (a.fn u) t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ _ => (a.has _ _).differentiableAt.hasDerivAt) ((a.dc u).intervalIntegrable _ _)).symm

theorem Proposal.area_error {f : ℝ → ℝ} {a : Proposal} (hc : ContinuousOn f Flow.unit)
    (he : ∀ v ∈ Flow.unit, |deriv (a.fn u) v-f v| ≤ e) :
    |a.area u-(∫ t in (-1:ℝ)..1, f t)| ≤ 2*e := by
  have hp : (-1:ℝ) ≤ 1 := by norm_num
  rw [a.area_eq,←intervalIntegral.integral_sub
    ((a.dc u).intervalIntegrable _ _) (hc.intervalIntegrable_of_Icc hp)]
  have hh : |∫ t in (-1:ℝ)..1, deriv (a.fn u) t-f t| ≤ e * |(1:ℝ)-(-1)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => deriv (a.fn u) t-f t) (fun t ht => he t (show t ∈ Icc (-1) 1 from (uIcc_of_le hp) ▸ uIoc_subset_uIcc ht))
  exact hh.trans_eq (by norm_num; ring)

theorem reverse (f : ℝ → ℝ) :
    (∫ t in (-1:ℝ)..1, f (sigma t)) = 2*(∫ t in (0:ℝ)..1, f t) := by
  have hg := intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) f (-1/2) (1/2)
  have hv (t : ℝ) : 1/2 + (-1/2)*t = sigma t := by unfold sigma; ring
  simp only [smul_eq_mul,hv] at hg
  rw [show sigma 1=0 by norm_num [sigma],show sigma (-1)=1 by norm_num [sigma],
    intervalIntegral.integral_symm 0 1] at hg
  linarith only [hg]

theorem curve_cont (ht : Good F) (i : Bool) :
    ContinuousOn (fun v => Arc.A ((frame F).turn i) ((frame F).limit i) (sigma v)) Flow.unit := by
  have hx := ht.mark (mark_mem ht i)
  intro t h
  exact ((hx.A_smooth i (sigma_mem h)).continuousAt.comp (f:=fun w => (F,sigma w)) (x:=t)
    (continuousAt_const.prodMk (sigma_der _).continuousAt)).continuousWithinAt

end
end Lower77.Box
