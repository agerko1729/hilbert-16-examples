import Quartic77.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-! # Projective change of variables -/

namespace Quartic77
noncomputable section
open Quartic75 Aux
variable (cfg : Params)

set_option maxHeartbeats 900000 in
/-- The two homogenized expressions, evaluated in the auxiliary chart. -/
theorem chart_eval (x y : ℝ) (hL : L cfg y ≠ 0) :
    (Model.P cfg).value x (L cfg y) 1 = -(alpha cfg x y x (L cfg y)) ∧
    (Model.H cfg).value x (L cfg y) 1 = -(alphaX cfg x y) := by
  let u := U cfg x y
  let w := W cfg x y
  let i := U cfg x (L cfg y)
  let j := W cfg x (L cfg y)
  have hi : i = u-(cfg.e:ℝ)*cfg.d := by unfold i u U L; ring
  have hj : j = w+(cfg.c:ℝ)*cfg.d := by unfold j w W L; ring
  have hxU : U cfg 1 0 = cfg.c := by simp [U]
  have hxW : W cfg 1 0 = cfg.e := by simp [W]
  have hu : (Model.U cfg).value x (L cfg y) 1 = u := by
    simp [Model.U,Form.value,Model.sub,Model.neg,u,U,L]; ring
  have hw : (Model.W cfg).value x (L cfg y) 1 = w := by
    simp [Model.W,Form.value,Model.sub,Model.neg,w,W,L]
  have hdu : (Model.DU cfg).value x (L cfg y) 1 = i := by
    simp [Model.DU,Form.value,Model.sub,Model.neg,i,U,sub_eq_add_neg]
  have hdw : (Model.DW cfg).value x (L cfg y) 1 = j := by
    simp [Model.DW,Form.value,j,W]
  have hq : (Model.Q cfg).value x (L cfg y) 1 = Q u w := by
    simp [Model.Q,Form.value,Model.sub,Model.neg,Model.Z2,hu,hw,Q]; ring
  have hk : (Model.K cfg).value x (L cfg y) 1 = K cfg u w := by
    simp [Model.K,Form.value,Model.sub,Model.neg,Model.Z2,hu,hw,K]; ring
  have hs : (Model.shift cfg).value x (L cfg y) 1 = shift cfg u w := by
    simp [Model.shift,Form.value,hu,hw,shift]
  have hdq : (Model.DQ cfg).value x (L cfg y) 1 = dQ u w i j := by
    simp [Model.DQ,Form.value,hu,hw,hdu,hdw,dQ]
  have hdk : (Model.DK cfg).value x (L cfg y) 1 = dK cfg u w i j := by
    simp [Model.DK,Form.value,hu,hw,hdu,hdw,dK,mul_assoc]
  have hds : (Model.DShift cfg).value x (L cfg y) 1 = shift cfg i j := by
    simp [Model.DShift,Form.value,hdu,hdw,shift]
  have hqx : (Model.Qx cfg).value x (L cfg y) 1 = dQ u w cfg.c cfg.e := by
    simp [Model.Qx,Form.value,hu,hw,dQ]; ring
  have hkx : (Model.Kx cfg).value x (L cfg y) 1 = dK cfg u w cfg.c cfg.e := by
    simp [Model.Kx,Form.value,hu,hw,dK]; ring
  have hsx : (Model.shiftX cfg:ℝ) = shift cfg cfg.c cfg.e := by
    simp [Model.shiftX,shift]; ring
  have hod : (Model.omegaD cfg).value x (L cfg y) 1 = omega cfg u w i j := by
    simp [Model.omegaD,Model.A1,Model.A2,Model.B,Model.Z2,Form.value,Model.sub,Model.neg,
      hu,hw,hq,hdk,hdu,hdw,omega,A1,A2,dQ,hi,hj,Q]
    ring
  have hox : (Model.omegaX cfg).value x (L cfg y) 1 = omega cfg u w cfg.c cfg.e := by
    simp [Model.omegaX,Model.A1,Model.A2,Model.B,Model.Z2,Model.Z3,Form.value,Model.sub,
      Model.neg,hu,hw,hq,hkx,hqx,omega,A1,A2]
    ring
  have hcd : (Model.correctionD cfg).value x (L cfg y) 1 = correction cfg u w i j := by
    simp [Model.correctionD,Model.R,Model.S,Model.Z2,Model.neg,Model.sub,Model.chi,Form.value,
      hu,hw,hq,hk,hdu,hdw,chi,correction]
    ring
  have hcx : (Model.correctionX cfg).value x (L cfg y) 1 = correction cfg u w cfg.c cfg.e := by
    simp [Model.correctionX,Model.R,Model.S,Model.Z2,Model.neg,Model.sub,Model.chi,Form.value,hu,hw,hq,hk,chi,correction]
    ring
  have hr : (Model.residual cfg).value x (L cfg y) 1 = x*b cfg x+T cfg x := by
    simp [Model.residual,Model.X3,Model.X2,Model.Z4,Model.Z3,Model.Z2,Form.value,b,T]
    ring
  constructor
  · simp [Model.P,Model.assemble,Model.P0,Model.P1,Model.P2,Form.value,Model.neg,Model.sub,
      hq,hk,hs,hdq,hdk,hds,hod,hcd,hr,alpha,Kstar,dKstar,omegaStar,sigma,div_self hL,u,w,i,j]
    ring
  · simp [Model.H,Model.assemble,Model.H0,Model.H1,Model.H2,Model.X4,Model.X2,Model.Z2,
      Form.value,Model.neg,Model.sub,hq,hk,hs,hqx,hkx,hsx,hox,hcx,
      alphaX,alpha,Kstar,dKstar,omegaStar,sigma,b,hxU,hxW,u,w]
    ring

/-- Off Z = 0 the rational polynomial field is the one given by the projective formula. -/
theorem field_projective (X Z : ℝ) (hz : Z ≠ 0) :
    let x := X/Z
    let y := 1/Z-(cfg.d:ℝ)
    field cfg (X,Z) =
      (Z^4*(-x*alphaX cfg x y - L cfg y*alphaY cfg x y), Z^4*(-alphaX cfg x y)) := by
  let x := X/Z
  let y := 1/Z-(cfg.d:ℝ)
  have hL : L cfg y = 1/Z := by simp [L,y]
  have hx : Z*x = X := by unfold x; field_simp
  have hy : Z*L cfg y = 1 := by rw [hL]; field_simp
  have h (a : Form 4) : a.value X 1 Z = Z^4 * a.value x (L cfg y) 1 := by
    simpa only [hx,hy,mul_one] using a.homogeneous x (L cfg y) 1 Z
  have hl : L cfg y ≠ 0 := by rw [hL]; exact one_div_ne_zero hz
  obtain ⟨hp,hh⟩ := chart_eval cfg x y hl
  change field cfg (X,Z) = (Z^4*(-x*alphaX cfg x y - L cfg y*alphaY cfg x y), Z^4*(-alphaX cfg x y))
  rw [field_eval, h (Model.P cfg), h (Model.H cfg), hp, hh, alpha_linear]
  congr 1
  ring

namespace Aux

/-- Physical coordinates to auxiliary coordinates. -/
def toPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/w.2, 1/w.2 - cfg.d)
/-- Auxiliary coordinates to physical coordinates. -/
def fromPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/L cfg w.2, 1/L cfg w.2)

theorem L_toPlane (w : ℝ × ℝ) : L cfg (toPlane cfg w).2 = 1/w.2 := by
  simp [L,toPlane]

theorem from_to (w : ℝ × ℝ) (h : w.2 ≠ 0) : fromPlane cfg (toPlane cfg w) = w := by
  ext <;> simp [fromPlane,toPlane,L,h]

theorem to_from (w : ℝ × ℝ) (h : L cfg w.2 ≠ 0) : toPlane cfg (fromPlane cfg w) = w := by
  ext
  · simp [fromPlane,toPlane,h]
  · simp [fromPlane,toPlane,L]

def velocity (w : ℝ × ℝ) : ℝ × ℝ :=
  let x := (toPlane cfg w).1
  let y := (toPlane cfg w).2
  (w.2^2*(-alphaY cfg x y), w.2^2*alphaX cfg x y)

/-- The scalar factor is positive on both half-planes. -/
theorem velocity_kernel (w : ℝ × ℝ) :
    alpha cfg (toPlane cfg w).1 (toPlane cfg w).2 (velocity cfg w).1 (velocity cfg w).2 = 0 := by
  rw [alpha_linear]
  simp only [velocity]
  ring

/-- Pointwise transformation of an arbitrary differentiable solution. -/
theorem trajectory (f : ℝ → ℝ × ℝ) (t : ℝ) (hz : (f t).2 ≠ 0)
    (hf : HasDerivAt f (field cfg (f t)) t) :
    HasDerivAt (fun s => toPlane cfg (f s)) (velocity cfg (f t)) t := by
  have hX : HasDerivAt (fun s => (f s).1) (field cfg (f t)).1 t := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
    exact h
  have hZ : HasDerivAt (fun s => (f s).2) (field cfg (f t)).2 t := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
    exact h
  have h := (hX.div hZ hz).prodMk (((hasDerivAt_const t (1:ℝ)).div hZ hz).sub_const (cfg.d:ℝ))
  have he : field cfg (f t) = _ := field_projective cfg (f t).1 (f t).2 hz
  rw [he] at h
  convert h using 1
  ext <;> simp only [velocity,toPlane,L] <;> field_simp <;> ring

def fstar (x y : ℝ) : ℝ :=
  Real.log (Q (U cfg x y) (W cfg x y)) + cfg.nu * Real.log |Kstar cfg (U cfg x y) (W cfg x y)|

def energy (w : ℝ × ℝ) : ℝ :=
  fstar cfg (toPlane cfg w).1 (toPlane cfg w).2 + cfg.eps * Real.log |L cfg (toPlane cfg w).2|

def dfstar (x y dx dy : ℝ) : ℝ :=
  let u := U cfg x y
  let w := W cfg x y
  let i := U cfg dx dy
  let j := W cfg dx dy
  dQ u w i j / Q u w + cfg.nu * (dKstar cfg u w i j / Kstar cfg u w)

def thetaDen (x y : ℝ) : ℝ :=
  Q (U cfg x y) (W cfg x y) * Kstar cfg (U cfg x y) (W cfg x y) - sigma cfg*T cfg x

def theta (x y dx dy : ℝ) : ℝ :=
  (omegaStar cfg (U cfg x y) (W cfg x y) (U cfg dx dy) (W cfg dx dy)
    + cfg.eps*b cfg x*dx - T cfg x*dfstar cfg x y dx dy) / thetaDen cfg x y

/-- The exact orbit equation away from the divisors. -/
theorem alpha_eq (x y dx dy : ℝ)
    (hq : Q (U cfg x y) (W cfg x y) ≠ 0) (hk : Kstar cfg (U cfg x y) (W cfg x y) ≠ 0)
    (hd : thetaDen cfg x y ≠ 0) :
    alpha cfg x y dx dy = thetaDen cfg x y *
      (dfstar cfg x y dx dy + cfg.eps*(dy/L cfg y) - sigma cfg * theta cfg x y dx dy) := by
  have h₁ : Q (U cfg x y) (W cfg x y) * Kstar cfg (U cfg x y) (W cfg x y) * dfstar cfg x y dx dy =
      Kstar cfg (U cfg x y) (W cfg x y) * dQ (U cfg x y) (W cfg x y) (U cfg dx dy) (W cfg dx dy) +
      (cfg.nu:ℝ)*Q (U cfg x y) (W cfg x y) *
        dKstar cfg (U cfg x y) (W cfg x y) (U cfg dx dy) (W cfg dx dy) := by
    unfold dfstar
    field_simp
  have h₂ : thetaDen cfg x y * theta cfg x y dx dy =
      omegaStar cfg (U cfg x y) (W cfg x y) (U cfg dx dy) (W cfg dx dy) +
        (cfg.eps:ℝ)*b cfg x*dx - T cfg x*dfstar cfg x y dx dy := by
    rw [theta, mul_div_cancel₀ _ hd]
  dsimp only [alpha,thetaDen] at h₁ h₂ ⊢
  linear_combination -h₁ + sigma cfg * h₂

theorem theta_linear (x y i j k l c d : ℝ) :
    theta cfg x y (c*i+d*k) (c*j+d*l) =
      c * theta cfg x y i j + d * theta cfg x y k l := by
  unfold theta dfstar
  generalize U cfg x y = u, W cfg x y = w
  simp only [U,W,omegaStar,omega,correction,dQ,dKstar,dK,shift]
  ring

theorem energy_identity (x y dx dy : ℝ)
    (hq : Q (U cfg x y) (W cfg x y) ≠ 0) (hk : Kstar cfg (U cfg x y) (W cfg x y) ≠ 0)
    (hd : thetaDen cfg x y ≠ 0) (ha : alpha cfg x y dx dy = 0) :
    dfstar cfg x y dx dy + cfg.eps*(dy/L cfg y) = sigma cfg * theta cfg x y dx dy := by
  rw [alpha_eq cfg x y dx dy hq hk hd] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hd)

theorem fstar_derivative {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hq : Q (U cfg (x t) (y t)) (W cfg (x t) (y t)) ≠ 0)
    (hk : Kstar cfg (U cfg (x t) (y t)) (W cfg (x t) (y t)) ≠ 0) :
    HasDerivAt (fun s => fstar cfg (x s) (y s)) (dfstar cfg (x t) (y t) dx dy) t := by
  let u := fun s => U cfg (x s) (y s)
  let w := fun s => W cfg (x s) (y s)
  let i := U cfg dx dy
  let j := W cfg dx dy
  have hu : HasDerivAt u i t := (hx.const_mul (cfg.c:ℝ)).sub (hy.const_mul (cfg.e:ℝ))
  have hw : HasDerivAt w j t := (hx.const_mul (cfg.e:ℝ)).add (hy.const_mul (cfg.c:ℝ))
  have hs : HasDerivAt (fun s => shift cfg (u s) (w s)) (shift cfg i j) t :=
    (hu.const_mul (cfg.y5:ℝ)).add (hw.const_mul (cfg.y6:ℝ))
  have hdq : HasDerivAt (fun s => Q (u s) (w s)) (dQ (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub (hu.pow 2)).sub (hw.pow 2)) using 1
    simp [dQ]; ring
  have hdk : HasDerivAt (fun s => K cfg (u s) (w s)) (dK cfg (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub ((hu.pow 2).const_mul (cfg.p:ℝ))).sub
      ((hw.pow 2).const_mul (cfg.q:ℝ))) using 1
    simp [dK]; ring
  have hdk' : HasDerivAt (fun s => Kstar cfg (u s) (w s)) (dKstar cfg (u t) (w t) i j) t :=
    hdk.add (hs.const_mul (cfg.eps:ℝ))
  simp only [fstar,Real.log_abs]
  exact (hdq.log hq).add ((hdk'.log hk).const_mul (cfg.nu:ℝ))

/-- Derivative of the starred energy at a nonsingular instant of a physical solution. -/
theorem trajectory_energy (f : ℝ → ℝ × ℝ) (t : ℝ) (hz : (f t).2 ≠ 0)
    (hf : HasDerivAt f (field cfg (f t)) t) :
    let x := (toPlane cfg (f t)).1
    let y := (toPlane cfg (f t)).2
    Q (U cfg x y) (W cfg x y) ≠ 0 → Kstar cfg (U cfg x y) (W cfg x y) ≠ 0 → thetaDen cfg x y ≠ 0 →
    HasDerivAt (fun s => energy cfg (f s)) (sigma cfg * theta cfg x y (velocity cfg (f t)).1 (velocity cfg (f t)).2) t := by
  intro x y hq hk hd
  have hv := trajectory cfg f t hz hf
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := toPlane cfg (f t))).comp_hasDerivAt t hv
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := toPlane cfg (f t))).comp_hasDerivAt t hv
  have hl : L cfg y ≠ 0 := by rw [show L cfg y = 1/(f t).2 from L_toPlane cfg (f t)]; exact one_div_ne_zero hz
  have he := energy_identity cfg x y _ _ hq hk hd (velocity_kernel cfg (f t))
  rw [← he]
  simp only [energy,Real.log_abs]
  exact (fstar_derivative cfg hx hy hq hk).add (((hy.add_const (cfg.d:ℝ)).log hl).const_mul (cfg.eps:ℝ))

def wedge (d v : ℝ × ℝ) : ℝ := d.1*v.2 - d.2*v.1

theorem field_from (q : ℝ × ℝ) (hl : L cfg q.2 ≠ 0) :
    field cfg (fromPlane cfg q) =
      ((1/L cfg q.2)^4 * (-q.1 * alphaX cfg q.1 q.2 - L cfg q.2 * alphaY cfg q.1 q.2),
       (1/L cfg q.2)^4 * (-alphaX cfg q.1 q.2)) := by
  have he := to_from cfg q hl
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [toPlane,fromPlane] at hx hy
  rw [fromPlane, field_projective cfg _ _ (one_div_ne_zero hl)]
  simp only [hx,hy]

def form (q d : ℝ × ℝ) := alpha cfg q.1 q.2 d.1 d.2

theorem form_cont {q d : ℝ → ℝ × ℝ} {s : ℝ} (hq : ContinuousAt q s) (hd : ContinuousAt d s)
    (hL : L cfg (q s).2 ≠ 0) : ContinuousAt (fun z => form cfg (q z) (d z)) s := by
  rw [L] at hL
  dsimp only [form, alpha, dQ, dKstar, omegaStar, omega, A1, A2,
    correction, chi, shift, dK, Kstar, Q, K, U, W, L, T, b]
  fun_prop (disch := assumption)

private theorem kernel_wedge (q d v : ℝ × ℝ) (hz : form cfg q v = 0) :
    form cfg q d * v.1 = -wedge d v * alphaY cfg q.1 q.2 ∧
    form cfg q d * v.2 = wedge d v * alphaX cfg q.1 q.2 := by
  rw [form, alpha_linear] at hz ⊢
  unfold wedge
  constructor
  · linear_combination d.1*hz
  · linear_combination d.2*hz

/-- Here d is any transverse direction. The squared factor of L
is essential when the field is evaluated in physical time. -/
theorem physical_deriv {p : ℝ → ℝ × ℝ} {s : ℝ} {v d : ℝ × ℝ}
    (hp : HasDerivAt p v s) (hl : L cfg (p s).2 ≠ 0) (hd : form cfg (p s) d ≠ 0)
    (hk : form cfg (p s) v = 0) :
    HasDerivAt (fun u => fromPlane cfg (p u))
      ((L cfg (p s).2 ^ 2 * wedge d v / form cfg (p s) d) • field cfg (fromPlane cfg (p s))) s := by
  have hx : HasDerivAt (fun u => (p u).1) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hy : HasDerivAt (fun u => (p u).2) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p s)).comp_hasDerivAt s hp
  have hL : HasDerivAt (fun u => L cfg (p u).2) v.2 s := hy.add_const _
  obtain ⟨hu,hw⟩ := kernel_wedge cfg (p s) d v hk
  apply ((hx.div hL hl).prodMk ((hasDerivAt_const s (1:ℝ)).div hL hl)).congr_deriv
  rw [field_from cfg _ hl]
  ext <;> dsimp
  · field_simp
    linear_combination L cfg (p s).2*hu - (p s).1*hw
  · field_simp
    linear_combination -hw

end Aux
end
end Quartic77
