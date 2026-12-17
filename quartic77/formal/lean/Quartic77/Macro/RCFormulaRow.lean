import Quartic77.Macro.RCFormulaMoment

/-! # Integration of a weighted row on a coordinate axis -/
namespace EllipseRef77
open Quartic77.Fixed Set MeasureTheory
open Quartic77.Fixed.Dyadic.ChordForm (H)
noncomputable section
set_option autoImplicit false

def kernel (Z H : ℝ → ℝ) (s : ℝ) :=
  (Z s/A)^Chart.m * H (Z s) * s * deriv Z s / (Z s)^2

def raw (Z H : ℝ → ℝ) (s : ℝ) :=
  (Z s)^(Chart.m-2:ℝ) * H (Z s) * s * deriv Z s

theorem kernel_raw (Z H : ℝ → ℝ) {s : ℝ} (hz : 0 < Z s) :
    kernel Z H s = (1/A)^Chart.m * raw Z H s := by
  unfold kernel raw
  rw [show Z s/A = (1/A)*Z s by ring, Real.mul_rpow (one_div_pos.mpr A_pos).le hz.le,
    Real.rpow_sub hz, Real.rpow_two]
  ring

theorem kernel_integral (Z H : ℝ → ℝ) (x : ℝ) (hz : ∀ t ∈ uIcc 0 x, 0 < Z t) :
    (∫ t in (0:ℝ)..x, kernel Z H t) = (1/A)^Chart.m * (∫ t in (0:ℝ)..x, raw Z H t) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t ht => kernel_raw Z H (hz t ht))

def prim (Z : ℝ → ℝ) (a b c s : ℝ) :=
  (Z s/A)^Chart.m * (a + b*Z s + c*(Z s)^2) * s / Z s

variable {C d x : ℝ}

/-- The discrepancy between this differentiated primitive and the
weighted row consists of just two consecutive powers. -/
theorem prim_deriv (a b c : ℝ) (hz : 0 < quad C d x) :
    HasDerivAt (prim (quad C d) a b c)
      (kernel (quad C d) (H a b c) x +
        (a/A*(quad C d x/A)^(Chart.m-1:ℝ) + (b+c*C)*(quad C d x/A)^Chart.m)) x := by
  let z := quad C d x
  let dz := 2*d*x
  have hn : 0 < z/A := div_pos hz A_pos
  have hd : HasDerivAt (quad C d) dz x := quad_der C d x
  have he : HasDerivAt (fun t => a + b*quad C d t + c*(quad C d t)^2)
      ((b+2*c*z)*dz) x := by
    apply (((hd.const_mul b).const_add a).add ((hd.pow 2).const_mul c)).congr_deriv
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, z]
    ring
  have hp := (hd.div_const A).rpow_const (p:=Chart.m) (Or.inl hn.ne')
  apply ((((hp.mul he).mul (hasDerivAt_id' x)).div hd hz.ne')).congr_deriv
  rw [kernel, hd.deriv]
  let y := (z/A)^(Chart.m-1:ℝ)
  let w := (z/A)^Chart.m
  let P := a+b*z+c*z^2
  change (((dz/A*Chart.m*y*P + w*((b+2*c*z)*dz))*x + w*P*1)*z -
      (w*P*x)*dz)/z^2 = w*H a b c z*x*dz/z^2 + (a/A*y + (b+c*C)*w)
  have hh : w = y*(z/A) := rpow_pred hn Chart.m
  have hA := A_pos.ne'
  have hZ : z ≠ 0 := hz.ne'
  rw [hh]
  unfold H P
  field_simp
  unfold z dz quad
  ring

theorem kernel_cont (a b c : ℝ) (hz : 0 < quad C d x) :
    ContinuousAt (kernel (quad C d) (H a b c)) x := by
  have hw : ContinuousAt (fun s => (quad C d s/A)^Chart.m) x :=
    (((quad_der C d x).div_const A).rpow_const (Or.inl (div_pos hz A_pos).ne')).continuousAt
  have hZ := (quad_der C d x).continuousAt
  have hH : ContinuousAt (fun s => H a b c (quad C d s)) x := by unfold H; fun_prop
  have hd : ContinuousAt (deriv (quad C d)) x := by
    rw [show deriv (quad C d) = fun s => 2*d*s from funext fun s => (quad_der C d s).deriv]
    fun_prop
  exact (((hw.mul hH).mul continuousAt_id).mul hd).div (hZ.pow 2) (pow_ne_zero _ hz.ne')

/-- Either sign of the end coordinate x is allowed. -/
theorem row (a b c : ℝ) (hc : 0 < C) (hx : 0 < quad C d x) :
    x*(a*moment (C/A) (quad C d x/A) + A*(b+c*C)*moment2 (C/A) (quad C d x/A)) =
      A*(prim (quad C d) a b c x - (∫ t in (0:ℝ)..x, kernel (quad C d) (H a b c) t)) := by
  have hz (t : ℝ) (ht : t ∈ uIcc 0 x) := quad_pos hc hx ht
  have hi (p : ℝ) : IntervalIntegrable (fun s => (quad C d s/A)^p) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (((quad_der C d t).div_const A).rpow_const
      (Or.inl (div_pos (hz t ht) A_pos).ne')).continuousAt.continuousWithinAt
  have hk : IntervalIntegrable (kernel (quad C d) (H a b c)) volume 0 x :=
    ContinuousOn.intervalIntegrable (fun t ht => (kernel_cont a b c (hz t ht)).continuousWithinAt)
  have hm := (hi (Chart.m-1)).const_mul (a/A)
  have hn := (hi Chart.m).const_mul (b+c*C)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => prim_deriv a b c (hz t ht)) (hk.add (hm.add hn))
  rw [intervalIntegral.integral_add hk (hm.add hn), intervalIntegral.integral_add hm hn,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    quad_scale, quad_scale, ← moment2_integral (div_pos hc A_pos) (div_pos hx A_pos),
    show prim (quad C d) a b c 0 = 0 by simp [prim],sub_zero] at he
  change _ + (a/A*(x * moment (C/A) (quad C d x/A)) + _) = _ at he
  rw [← he,add_sub_cancel_left]
  have hA := A_pos.ne'
  field_simp


end
end EllipseRef77
