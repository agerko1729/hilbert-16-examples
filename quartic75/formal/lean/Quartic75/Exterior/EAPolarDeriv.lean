import Quartic75.Exterior.EAFan

/-! # First partial derivatives of the angular annular chart -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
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
end Annular75
