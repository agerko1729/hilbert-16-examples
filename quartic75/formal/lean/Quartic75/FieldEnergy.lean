import Quartic75.FieldFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-! # Derivative of the logarithmic energy along trajectories -/

namespace Quartic75.Aux
noncomputable section
open Data

def fstar (x y : ℝ) : ℝ :=
  Real.log (Q (U x y) (W x y)) + nu * Real.log |Kstar (U x y) (W x y)|

def energy (w : ℝ × ℝ) : ℝ :=
  fstar (toPlane w).1 (toPlane w).2 + eps * Real.log |L (toPlane w).2|

def dfstar (x y dx dy : ℝ) : ℝ :=
  let u := U x y
  let w := W x y
  let i := U dx dy
  let j := W dx dy
  dQ u w i j / Q u w + nu * (dKstar u w i j / Kstar u w)

def thetaDen (x y : ℝ) : ℝ :=
  Q (U x y) (W x y) * Kstar (U x y) (W x y) - sigma*T x

def theta (x y dx dy : ℝ) : ℝ :=
  (omegaStar (U x y) (W x y) (U dx dy) (W dx dy)
    + eps*b x*dx - T x*dfstar x y dx dy) / thetaDen x y

private theorem energy_id {K Q K' Q' N E S T O J : ℝ} (hk : K ≠ 0) (hq : Q ≠ 0)
    (hd : Q*K-S*T ≠ 0)
    (ha : K*Q' + N*Q*K' + E*Q*K*J - S*(O + E*T*J) = 0) :
    Q'/Q + N*(K'/K) + E*J = S*((O - T*(Q'/Q + N*(K'/K))) / (Q*K-S*T)) := by
  rw [← mul_div_assoc S, eq_div_iff hd]
  have h : (Q'/Q + N*(K'/K))*(Q*K) = K*Q' + N*Q*K' := by field_simp
  linear_combination ha + h

theorem energy_identity (x y dx dy : ℝ)
    (hq : Q (U x y) (W x y) ≠ 0) (hk : Kstar (U x y) (W x y) ≠ 0)
    (hd : thetaDen x y ≠ 0) (ha : alpha x y dx dy = 0) :
    dfstar x y dx dy + eps*(dy/L y) = sigma * theta x y dx dy :=
  energy_id hk hq hd ha

theorem fstar_derivative {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hq : Q (U (x t) (y t)) (W (x t) (y t)) ≠ 0)
    (hk : Kstar (U (x t) (y t)) (W (x t) (y t)) ≠ 0) :
    HasDerivAt (fun s => fstar (x s) (y s)) (dfstar (x t) (y t) dx dy) t := by
  let u := fun s => U (x s) (y s)
  let w := fun s => W (x s) (y s)
  let i := U dx dy
  let j := W dx dy
  have hu : HasDerivAt u i t := (hx.const_mul (c:ℝ)).sub (hy.const_mul (e:ℝ))
  have hw : HasDerivAt w j t := (hx.const_mul (e:ℝ)).add (hy.const_mul (c:ℝ))
  have hs : HasDerivAt (fun s => shift (u s) (w s)) (shift i j) t :=
    (hu.const_mul (uU:ℝ)).add (hw.const_mul (uW:ℝ))
  have hdq : HasDerivAt (fun s => Q (u s) (w s)) (dQ (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub (hu.pow 2)).sub (hw.pow 2)) using 1
    simp [dQ]; ring
  have hdk : HasDerivAt (fun s => K (u s) (w s)) (dK (u t) (w t) i j) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub ((hu.pow 2).const_mul (p:ℝ))).sub
      ((hw.pow 2).const_mul (q:ℝ))) using 1
    simp [dK]; ring
  have hdk' : HasDerivAt (fun s => Kstar (u s) (w s)) (dKstar (u t) (w t) i j) t :=
    hdk.add (hs.const_mul (eps:ℝ))
  simp only [fstar,Real.log_abs]
  exact (hdq.log hq).add ((hdk'.log hk).const_mul (nu:ℝ))

/-- Derivative of the starred energy at a nonsingular instant of a physical solution. -/
theorem trajectory_energy (f : ℝ → ℝ × ℝ) (t : ℝ) (hz : (f t).2 ≠ 0)
    (hf : HasDerivAt f (field (f t)) t) :
    let x := (toPlane (f t)).1
    let y := (toPlane (f t)).2
    Q (U x y) (W x y) ≠ 0 → Kstar (U x y) (W x y) ≠ 0 → thetaDen x y ≠ 0 →
    HasDerivAt (fun s => energy (f s)) (sigma * theta x y (velocity (f t)).1 (velocity (f t)).2) t := by
  intro x y hq hk hd
  have hv := trajectory f t hz hf
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := toPlane (f t))).comp_hasDerivAt t hv
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := toPlane (f t))).comp_hasDerivAt t hv
  have hl : L y ≠ 0 := by rw [show L y = 1/(f t).2 from L_toPlane (f t)]; exact one_div_ne_zero hz
  have he := energy_identity x y _ _ hq hk hd (velocity_kernel (f t))
  rw [← he]
  simp only [energy,Real.log_abs]
  exact (fstar_derivative hx hy hq hk).add (((hy.add_const (d:ℝ)).log hl).const_mul (eps:ℝ))

end
end Quartic75.Aux
