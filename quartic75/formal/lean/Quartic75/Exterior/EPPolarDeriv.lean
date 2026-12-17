import Quartic75.Exterior.EPPolarBase

/-! # First derivatives of the polar chart -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Polar

variable {j b : Bool} {s r : ℝ}

theorem depth_smooth (j b : Bool) : ContDiff ℝ 2 (depth j b) := by
  cases j
  · exact (stretch_smooth b).sub ((contDiff_id.pow 3).add (contDiff_const.mul contDiff_id))
  · exact contDiff_const

theorem U_smooth (j b : Bool) : ContDiff ℝ 2 (uncurry (U j b)) := by
  cases j
  · exact (contDiff_fst.sub contDiff_const).mul
      ((((stretch_smooth b).comp contDiff_snd).div_const _).sub contDiff_const)
  · exact contDiff_const.sub contDiff_snd

theorem V_smooth : ContDiff ℝ 2 (uncurry V) := by unfold V uncurry; fun_prop
theorem Y_smooth : ContDiff ℝ 2 (uncurry Y) := by unfold Y uncurry; fun_prop
theorem X_smooth (j b : Bool) : ContDiff ℝ 2 (uncurry (X j b)) :=
  (U_smooth j b).comp (V_smooth.prodMk Y_smooth)

theorem continuous (hb : Continuous (uncurry (B j b))) : Continuous (uncurry (A j b)) :=
  (hb.comp ((V_smooth.prodMk (X_smooth j b)).continuous)).add
    (((depth_smooth j b).comp Y_smooth).continuous)

theorem smooth (hb : ContDiffAt ℝ 2 (uncurry (B j b)) (V s r,X j b s r)) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  (hb.comp (f:=fun t : ℝ×ℝ => (V t.1 t.2,X j b t.1 t.2)) (s,r)
    ((V_smooth.prodMk (X_smooth j b)).contDiffAt)).add
    (((depth_smooth j b).comp Y_smooth).contDiffAt)

theorem depth_der (j b : Bool) (y : ℝ) : HasDerivAt (depth j b) (depthY j b y) y := by
  cases j
  · have h := ((stretch_smooth b).differentiable (by norm_num) y).hasDerivAt
    apply (h.sub (((hasDerivAt_id' y).pow 3).add ((hasDerivAt_id' y).const_mul (ep b)))).congr_deriv
    simp only [depthY,Bool.false_eq_true,if_false,mul_one,Nat.cast_ofNat,Nat.reduceSub]
  · exact hasDerivAt_const _ _

theorem U_der (j b : Bool) {v y : ℝ → ℝ} {t dv dy : ℝ}
    (hv : HasDerivAt v dv t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun x => U j b (v x) (y x)) (Uv j b (y t)*dv + Uy j b (v t) (y t)*dy) t := by
  cases j
  · have h := (((stretch_smooth b).differentiable (by norm_num) (y t)).hasDerivAt.comp t hy).div_const
      (stretch b 1)
    apply ((hv.sub_const u0).mul (h.sub_const 1)).congr_deriv
    simp only [Uv,Uy,z,Bool.false_eq_true,if_false,comp_apply]
    ring
  · apply (hy.const_sub 1).congr_deriv
    simp [Uv,Uy]

theorem Vr (s r : ℝ) : HasDerivAt (V s) (Real.cos s) r := by
  change HasDerivAt (fun t => v0+t*Real.cos s) _ _
  simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (Real.cos s)).const_add v0)

theorem Yr (s r : ℝ) : HasDerivAt (Y s) (Real.sin s) r := by
  change HasDerivAt (fun t => 1+t*Real.sin s) _ _
  simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (Real.sin s)).const_add 1)

theorem Vs (s r : ℝ) : HasDerivAt (fun t => V t r) (-r*Real.sin s) s := by
  rw [neg_mul,←mul_neg]
  exact ((Real.hasDerivAt_cos s).const_mul r).const_add v0

theorem Ys (s r : ℝ) : HasDerivAt (fun t => Y t r) (r*Real.cos s) s :=
  ((Real.hasDerivAt_sin s).const_mul r).const_add 1

theorem Xr_der (j b : Bool) (s r : ℝ) : HasDerivAt (X j b s) (Xr j b s r) r :=
  U_der j b (Vr s r) (Yr s r)

theorem Xs_der (j b : Bool) (s r : ℝ) : HasDerivAt (fun t => X j b t r) (Xs j b s r) s :=
  U_der j b (Vs s r) (Ys s r)

theorem radial (hb : DifferentiableAt ℝ (uncurry (B j b)) (V s r,X j b s r)) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*Real.cos s +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY j b (Y s r)*Real.sin s :=
  ((along hb (Vr s r) (Xr_der j b s r)).add ((depth_der j b (Y s r)).comp r (Yr s r))).deriv

theorem angular (hb : DifferentiableAt ℝ (uncurry (B j b)) (V s r,X j b s r)) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-r*Real.sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY j b (Y s r)*(r*Real.cos s) :=
  ((along (x:=fun t => V t r) (y:=fun t => X j b t r) hb (Vs s r) (Xs_der j b s r)).add
    ((depth_der j b (Y s r)).comp (h:=fun t => Y t r) s (Ys s r))).deriv

end Polar

end
end Peak75
