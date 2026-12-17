import Quartic75.FieldChart

/-! # Projective change of variables -/

namespace Quartic75
noncomputable section
open Data Aux

set_option maxHeartbeats 900000 in
/-- The two homogenized expressions, evaluated in the auxiliary chart. -/
theorem chart_eval (x y : ℝ) (hL : L y ≠ 0) :
    Model.P.value x (L y) 1 = -(alpha x y x (L y)) ∧
    Model.H.value x (L y) 1 = -(alphaX x y) := by
  let u := U x y
  let w := W x y
  let i := U x (L y)
  let j := W x (L y)
  have hi : i = u-(e:ℝ)*d := by unfold i u U L; ring
  have hj : j = w+(c:ℝ)*d := by unfold j w W L; ring
  have hxU : U 1 0 = c := by simp [U]
  have hxW : W 1 0 = e := by simp [W]
  have hu : Model.U.value x (L y) 1 = u := by
    simp [Model.U,Form.value,Form.sub,Form.neg,u,U,L]; ring
  have hw : Model.W.value x (L y) 1 = w := by
    simp [Model.W,Form.value,Form.sub,Form.neg,w,W,L]
  have hdu : Model.DU.value x (L y) 1 = i := by
    simp [Model.DU,Form.value,Form.sub,Form.neg,i,U,sub_eq_add_neg]
  have hdw : Model.DW.value x (L y) 1 = j := by
    simp [Model.DW,Form.value,j,W]
  have hq : Model.Q.value x (L y) 1 = Q u w := by
    simp [Model.Q,Form.value,Form.sub,Form.neg,Model.Z2,hu,hw,Q]; ring
  have hk : Model.K.value x (L y) 1 = K u w := by
    simp [Model.K,Form.value,Form.sub,Form.neg,Model.Z2,hu,hw,K]; ring
  have hs : Model.shift.value x (L y) 1 = shift u w := by
    simp [Model.shift,Form.value,hu,hw,shift]
  have hdq : Model.DQ.value x (L y) 1 = dQ u w i j := by
    simp [Model.DQ,Form.value,hu,hw,hdu,hdw,dQ]
  have hdk : Model.DK.value x (L y) 1 = dK u w i j := by
    simp [Model.DK,Form.value,hu,hw,hdu,hdw,dK,mul_assoc]
  have hds : Model.DShift.value x (L y) 1 = shift i j := by
    simp [Model.DShift,Form.value,hdu,hdw,shift]
  have hqx : Model.Qx.value x (L y) 1 = dQ u w c e := by
    simp [Model.Qx,Form.value,hu,hw,dQ]; ring
  have hkx : Model.Kx.value x (L y) 1 = dK u w c e := by
    simp [Model.Kx,Form.value,hu,hw,dK]; ring
  have hsx : (Model.shiftX:ℝ) = shift c e := by
    simp [Model.shiftX,shift]; ring
  have hod : Model.omegaD.value x (L y) 1 = omega u w i j := by
    simp [Model.omegaD,Model.A1,Model.A2,Model.B,Model.Z2,Form.value,Form.sub,Form.neg,
      hu,hw,hq,hdk,hdu,hdw,omega,A1,A2,dQ,hi,hj,Q]
    ring
  have hox : Model.omegaX.value x (L y) 1 = omega u w c e := by
    simp [Model.omegaX,Model.A1,Model.A2,Model.B,Model.Z2,Model.Z3,Form.value,Form.sub,
      Form.neg,hu,hw,hq,hkx,hqx,omega,A1,A2]
    ring
  have hcd : Model.correctionD.value x (L y) 1 = correction u w i j := by
    simp [Model.correctionD,Model.R,Model.S,Model.Z2,Form.value,
      hu,hw,hq,hk,hdu,hdw,correction]
  have hcx : Model.correctionX.value x (L y) 1 = correction u w c e := by
    simp [Model.correctionX,Model.R,Model.S,Model.Z2,Form.value,hu,hw,hq,hk,correction]
    ring
  have hr : Model.residual.value x (L y) 1 = x*b x+T x := by
    simp [Model.residual,Model.X3,Model.X2,Model.Z4,Model.Z3,Model.Z2,Form.value,b,T]
    ring
  constructor
  · simp [Model.P,Model.assemble,Model.P0,Model.P1,Model.P2,Form.value,Form.neg,Form.sub,
      hq,hk,hs,hdq,hdk,hds,hod,hcd,hr,alpha,Kstar,dKstar,omegaStar,sigma,div_self hL,u,w,i,j]
    ring
  · simp [Model.H,Model.assemble,Model.H0,Model.H1,Model.H2,Model.X4,Model.X2,Model.Z2,
      Form.value,Form.neg,Form.sub,hq,hk,hs,hqx,hkx,hsx,hox,hcx,
      alphaX,alpha,Kstar,dKstar,omegaStar,sigma,b,hxU,hxW,u,w]
    ring

/-- Off Z = 0 the rational polynomial field is the one given by the projective formula. -/
theorem field_projective (X Z : ℝ) (hz : Z ≠ 0) :
    let x := X/Z
    let y := 1/Z-(d:ℝ)
    field (X,Z) =
      (Z^4*(-x*alphaX x y - L y*alphaY x y), Z^4*(-alphaX x y)) := by
  let x := X/Z
  let y := 1/Z-(d:ℝ)
  have hL : L y = 1/Z := by simp [L,y]
  have hx : Z*x = X := by unfold x; field_simp
  have hy : Z*L y = 1 := by rw [hL]; field_simp
  have h (a : Form 4) : a.value X 1 Z = Z^4 * a.value x (L y) 1 := by
    simpa only [hx,hy,mul_one] using a.homogeneous x (L y) 1 Z
  have hl : L y ≠ 0 := by rw [hL]; exact one_div_ne_zero hz
  obtain ⟨hp,hh⟩ := chart_eval x y hl
  change field (X,Z) = (Z^4*(-x*alphaX x y - L y*alphaY x y), Z^4*(-alphaX x y))
  rw [field_eval, h Model.P, h Model.H, hp, hh, alpha_linear]
  congr 1
  ring

end
end Quartic75
